/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Breaks of functions of one real variable

Along a segment of the plane a network is a function of one real variable that is affine near all
but finitely many points. This module defines these exceptional points (`brk`), counts them on
adjacent intervals, and shows how one layer cuts an interval on which its input is affine.
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped Topology
open Set

/-- `F` is affine near `x`. -/
def AffAt (F : ℝ → ℝ) (x : ℝ) : Prop := ∃ a b : ℝ, ∀ᶠ y in 𝓝 x, F y = a + y * b

/-- The points strictly between `u` and `v` near which `F` is not affine. -/
def brk (F : ℝ → ℝ) (u v : ℝ) : Set ℝ := {x | x ∈ Ioo u v ∧ ¬ AffAt F x}

/-- `F` has finitely many breaks strictly between `u` and `v`, and they cut the interval into at
most `N` pieces. -/
def Few (F : ℝ → ℝ) (u v : ℝ) (N : ℕ) : Prop := (brk F u v).Finite ∧ (brk F u v).ncard + 1 ≤ N

/-- The vector-valued function `h` is affine on the closed interval from `a` to `b`. -/
def AffOn {n : ℕ} (h : ℝ → Fin n → ℝ) (a b : ℝ) : Prop :=
  ∃ p q : Fin n → ℝ, ∀ x ∈ Icc a b, h x = p + x • q

/-- The real function `g` is affine on the closed interval from `a` to `b`. -/
def AffOn₁ (g : ℝ → ℝ) (a b : ℝ) : Prop := ∃ p q : ℝ, ∀ x ∈ Icc a b, g x = p + x * q

/-- The function `g` has a constant weak sign on the closed interval from `a` to `b`. -/
def SignOn (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ x ∈ Icc a b, 0 ≤ g x) ∨ ∀ x ∈ Icc a b, g x ≤ 0

/-- Being affine near a point is a local property. -/
theorem AffAt.congr {F G : ℝ → ℝ} {x : ℝ} (h : AffAt F x) (hFG : ∀ᶠ y in 𝓝 x, F y = G y) :
    AffAt G x := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨a, b, by filter_upwards [hab, hFG] with y h1 h2; rw [← h2, h1]⟩

/-- Functions that agree strictly inside an interval have the same breaks there. -/
theorem brk_congr {F G : ℝ → ℝ} {u v : ℝ} (h : ∀ x ∈ Ioo u v, F x = G x) :
    brk F u v = brk G u v := by
  ext x
  refine and_congr_right fun hx => not_congr ?_
  have hn : ∀ᶠ y in 𝓝 x, F y = G y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using h y hy
  exact ⟨fun H => H.congr hn, fun H => H.congr (hn.mono fun _ h => h.symm)⟩

/-- The breaks on a union of two adjacent intervals, used in all additive counts. -/
theorem brk_subset_union (F : ℝ → ℝ) (a b c : ℝ) :
    brk F a c ⊆ insert b (brk F a b ∪ brk F b c) := by
  rintro x ⟨⟨h1, h2⟩, h3⟩
  rcases lt_trichotomy x b with h | h | h
  · exact Or.inr (Or.inl ⟨⟨h1, h⟩, h3⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨⟨h, h2⟩, h3⟩)

/-- Breaks of an affine function: there are none. -/
theorem brk_of_affine {F : ℝ → ℝ} {u v a b : ℝ} (h : ∀ x ∈ Ioo u v, F x = a + x * b) :
    brk F u v = ∅ := by
  rw [brk_congr h]
  ext x
  simp only [brk, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
  exact fun _ => ⟨a, b, Filter.Eventually.of_forall fun _ => rfl⟩

theorem Few.of_affine {F : ℝ → ℝ} {u v a b : ℝ} (h : ∀ x ∈ Ioo u v, F x = a + x * b) :
    Few F u v 1 := by
  simp [Few, brk_of_affine h]

theorem Few.mono {F : ℝ → ℝ} {u v : ℝ} {N M : ℕ} (h : Few F u v N) (hNM : N ≤ M) :
    Few F u v M := ⟨h.1, h.2.trans hNM⟩

theorem Few.congr {F G : ℝ → ℝ} {u v : ℝ} {N : ℕ} (h : Few F u v N)
    (hFG : ∀ x ∈ Ioo u v, F x = G x) : Few G u v N := by
  unfold Few at *
  rwa [← brk_congr hFG]

theorem Few.pos {F : ℝ → ℝ} {u v : ℝ} {N : ℕ} (h : Few F u v N) : 1 ≤ N := by
  have := h.2; omega

/-- Piece counts add over adjacent intervals. -/
theorem Few.join {F : ℝ → ℝ} {a b c : ℝ} {N M : ℕ} (h1 : Few F a b N) (h2 : Few F b c M) :
    Few F a c (N + M) := by
  have hfin : (insert b (brk F a b ∪ brk F b c)).Finite := (h1.1.union h2.1).insert b
  refine ⟨hfin.subset (brk_subset_union F a b c), ?_⟩
  have e1 := ncard_le_ncard (brk_subset_union F a b c) hfin
  have e2 := ncard_insert_le b (brk F a b ∪ brk F b c)
  have e3 := ncard_union_le (brk F a b) (brk F b c)
  have := h1.2
  have := h2.2
  omega

/-- An additive bound that holds on every interval without a point of `Z` strictly inside gives a
bound on the whole interval. This is the counting step of Lemma 1.1 of the written proof. -/
theorem partition_bound {R : ℝ → ℝ → ℕ → Prop}
    (join : ∀ a b c N M, a ≤ b → b ≤ c → R a b N → R b c M → R a c (N + M)) {N : ℕ}
    (Z : Finset ℝ) : ∀ u v : ℝ, u ≤ v → (∀ z ∈ Z, z ∈ Icc u v) →
      (∀ a b, u ≤ a → a ≤ b → b ≤ v → (∀ z ∈ Z, ¬ (a < z ∧ z < b)) → R a b N) →
      R u v ((Z.card + 1) * N) := by
  induction Z using Finset.induction_on_max with
  | empty =>
    intro u v huv _ h
    simpa using h u v le_rfl huv le_rfl (by simp)
  | insert z Z hz ih =>
    intro u v huv hZ h
    have hzuv := hZ z (Finset.mem_insert_self _ _)
    have hnot : z ∉ Z := fun h' => lt_irrefl _ (hz z h')
    have h1 := ih u z hzuv.1 (fun y hy => ⟨(hZ y (Finset.mem_insert_of_mem hy)).1, (hz y hy).le⟩)
      (fun a b ha hab hb hfree => h a b ha hab (hb.trans hzuv.2) (by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact fun h' => absurd h'.2 (not_lt.2 hb)
        · exact hfree y hy))
    have h2 := h z v hzuv.1 hzuv.2 le_rfl (by
        intro y hy h'
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact lt_irrefl _ h'.1
        · exact lt_asymm h'.1 (hz y hy))
    have := join u z v _ _ hzuv.1 hzuv.2 h1 h2
    rw [Finset.card_insert_of_notMem hnot]
    convert this using 1
    ring

theorem AffOn.mono {n : ℕ} {h : ℝ → Fin n → ℝ} {a b a' b' : ℝ} (H : AffOn h a b) (ha : a ≤ a')
    (hb : b' ≤ b) : AffOn h a' b' := by
  obtain ⟨p, q, hpq⟩ := H
  exact ⟨p, q, fun x hx => hpq x ⟨ha.trans hx.1, hx.2.trans hb⟩⟩

theorem AffOn₁.mono {g : ℝ → ℝ} {a b a' b' : ℝ} (H : AffOn₁ g a b) (ha : a ≤ a')
    (hb : b' ≤ b) : AffOn₁ g a' b' := by
  obtain ⟨p, q, hpq⟩ := H
  exact ⟨p, q, fun x hx => hpq x ⟨ha.trans hx.1, hx.2.trans hb⟩⟩

theorem SignOn.mono {g : ℝ → ℝ} {a b a' b' : ℝ} (H : SignOn g a b) (ha : a ≤ a')
    (hb : b' ≤ b) : SignOn g a' b' := by
  rcases H with H | H
  · exact Or.inl fun x hx => H x ⟨ha.trans hx.1, hx.2.trans hb⟩
  · exact Or.inr fun x hx => H x ⟨ha.trans hx.1, hx.2.trans hb⟩

/-- A linear functional of an affine path is affine. -/
theorem AffOn.dot {n : ℕ} {h : ℝ → Fin n → ℝ} {a b : ℝ} (H : AffOn h a b) (r : Fin n → ℝ) :
    AffOn₁ (fun x => r ⬝ᵥ h x) a b := by
  obtain ⟨p, q, hpq⟩ := H
  refine ⟨r ⬝ᵥ p, r ⬝ᵥ q, fun x hx => ?_⟩
  simp only [hpq x hx, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- `ReLU` of an affine function is affine where the function does not change sign. -/
theorem AffOn₁.relu {g : ℝ → ℝ} {a b : ℝ} (H : AffOn₁ g a b) (hs : SignOn g a b) :
    AffOn₁ (fun x => max 0 (g x)) a b := by
  rcases hs with hs | hs
  · obtain ⟨p, q, hpq⟩ := H
    exact ⟨p, q, fun x hx => by dsimp only; rw [max_eq_right (hs x hx), hpq x hx]⟩
  · exact ⟨0, 0, fun x hx => by simp only [max_eq_left (hs x hx)]; simp⟩

/-- Coordinatewise affine paths are affine. -/
theorem AffOn.of_coord {n : ℕ} {h : ℝ → Fin n → ℝ} {a b : ℝ}
    (H : ∀ i, AffOn₁ (fun x => h x i) a b) : AffOn h a b := by
  choose p q hpq using H
  exact ⟨p, q, fun x hx => funext fun i => by simp [hpq i x hx]⟩

/-- A layer is affine where none of its rows changes sign. -/
theorem AffOn.layer {m n : ℕ} {h : ℝ → Fin n → ℝ} {a b : ℝ} (H : AffOn h a b)
    (M : Matrix (Fin m) (Fin n) ℝ) (hs : ∀ i, SignOn (fun x => M i ⬝ᵥ h x) a b) :
    AffOn (fun x => layer M (h x)) a b :=
  AffOn.of_coord fun i => (H.dot (M i)).relu (hs i)

/-- An affine function with weakly equal signs at the ends has a constant sign. -/
theorem AffOn₁.signOn_of_ends {g : ℝ → ℝ} {a b : ℝ} (H : AffOn₁ g a b) (hab : a ≤ b)
    (h : 0 ≤ g a * g b) : SignOn g a b := by
  obtain ⟨p, q, hpq⟩ := H
  have ha := hpq a ⟨le_rfl, hab⟩
  have hb := hpq b ⟨hab, le_rfl⟩
  rcases hab.eq_or_lt with rfl | hlt
  · rcases le_total 0 (g a) with h0 | h0
    · exact Or.inl fun x hx => by rwa [le_antisymm hx.2 hx.1]
    · exact Or.inr fun x hx => by rwa [le_antisymm hx.2 hx.1]
  · have key : ∀ x ∈ Icc a b, g x * (b - a) = g a * (b - x) + g b * (x - a) := by
      intro x hx; rw [hpq x hx, ha, hb]; ring
    have hpos : 0 < b - a := sub_pos.2 hlt
    rcases mul_nonneg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl fun x hx => ?_
      have := key x hx
      have h3 := mul_nonneg h1 (sub_nonneg.2 hx.2)
      have h4 := mul_nonneg h2 (sub_nonneg.2 hx.1)
      by_contra hc
      nlinarith [mul_neg_of_neg_of_pos (not_le.1 hc) hpos]
    · refine Or.inr fun x hx => ?_
      have := key x hx
      have h3 := mul_nonneg_of_nonpos_of_nonpos h1 (neg_nonpos.2 (sub_nonneg.2 hx.2))
      have h4 := mul_nonneg_of_nonpos_of_nonpos h2 (neg_nonpos.2 (sub_nonneg.2 hx.1))
      by_contra hc
      nlinarith [mul_pos (not_le.1 hc) hpos]

/-- The zero at which an affine function changes sign, as a finite set with at most one point. -/
theorem AffOn₁.exists_zero {g : ℝ → ℝ} {a b : ℝ} (H : AffOn₁ g a b) (hab : a ≤ b) :
    ∃ Z : Finset ℝ, Z.card ≤ 1 ∧ (0 ≤ g a * g b → Z = ∅) ∧ (∀ z ∈ Z, z ∈ Ioo a b ∧ g z = 0) ∧
      ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b → (∀ z ∈ Z, ¬ (a' < z ∧ z < b')) → SignOn g a' b' := by
  by_cases h : 0 ≤ g a * g b
  · exact ⟨∅, by simp, fun _ => rfl, by simp, fun a' b' h1 _ h3 _ =>
      (H.signOn_of_ends hab h).mono h1 h3⟩
  · have H' := H
    obtain ⟨p, q, hpq⟩ := H
    have ha := hpq a ⟨le_rfl, hab⟩
    have hb := hpq b ⟨hab, le_rfl⟩
    have hq : q ≠ 0 := by
      rintro rfl
      apply h; rw [ha, hb]; nlinarith [mul_self_nonneg p]
    have hz : g a * g b = q ^ 2 * ((a - (-p / q)) * (b - (-p / q))) := by
      rw [ha, hb]; field_simp; ring
    have hq2 : 0 < q ^ 2 := by positivity
    have hneg : (a - (-p / q)) * (b - (-p / q)) < 0 := by
      by_contra hc
      exact h (hz ▸ mul_nonneg hq2.le (not_lt.1 hc))
    have hzz : -p / q ∈ Ioo a b := by
      rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · linarith
      · exact ⟨by linarith, by linarith⟩
    refine ⟨{-p / q}, by simp, fun h' => absurd h' h, ?_, ?_⟩
    · intro z hz'
      rw [Finset.mem_singleton.1 hz']
      refine ⟨hzz, ?_⟩
      rw [hpq _ ⟨hzz.1.le, hzz.2.le⟩]; field_simp; ring
    · intro a' b' h1 h2 h3 hfree
      have hf := hfree _ (Finset.mem_singleton_self _)
      refine (H'.mono h1 h3).signOn_of_ends h2 ?_
      have e : g a' * g b' = q ^ 2 * ((a' - (-p / q)) * (b' - (-p / q))) := by
        rw [hpq a' ⟨h1, h2.trans h3⟩, hpq b' ⟨h1.trans h2, h3⟩]; field_simp; ring
      rw [e]
      refine mul_nonneg hq2.le ?_
      rcases le_or_gt (-p / q) a' with h4 | h4
      · exact mul_nonneg (by linarith) (by linarith)
      · have h5 : b' ≤ -p / q := not_lt.1 fun h' => hf ⟨h4, h'⟩
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- The cuts made by one layer on an interval where its input is affine: at most `m`, and at most
`m - 1` if some row does not have strictly opposite signs at the two ends. This is the first part of
Lemma 1.1 of the written proof on one arc. -/
theorem AffOn.exists_cuts {m n : ℕ} {h : ℝ → Fin n → ℝ} {a b : ℝ} (H : AffOn h a b)
    (hab : a ≤ b) (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ Z : Finset ℝ, Z.card ≤ m ∧
      ((∃ i, 0 ≤ (M i ⬝ᵥ h a) * (M i ⬝ᵥ h b)) → Z.card + 1 ≤ m) ∧ (∀ z ∈ Z, z ∈ Icc a b) ∧
      ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b → (∀ z ∈ Z, ¬ (a' < z ∧ z < b')) →
        AffOn (fun x => PlanarReluRobustTiedSectorSaturation.layer M (h x)) a' b' := by
  classical
  choose Z h1 h2 h3 h4 using fun i => (H.dot (M i)).exists_zero hab
  refine ⟨Finset.univ.biUnion Z, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ ∑ i, (Z i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => h1 i
      _ = m := by simp
  · rintro ⟨i, hi⟩
    have e : Finset.univ.biUnion Z ⊆ (Finset.univ.erase i).biUnion Z := by
      intro z hz
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hz
      refine Finset.mem_biUnion.2 ⟨j, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, hj⟩
      rintro rfl
      rw [h2 j hi] at hj
      simp at hj
    have : (Finset.univ.biUnion Z).card ≤ m - 1 := by
      calc _ ≤ _ := Finset.card_le_card e
        _ ≤ ∑ i ∈ Finset.univ.erase i, (Z i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun i _ => h1 i
        _ = m - 1 := by simp
    have := i.pos
    omega
  · intro z hz
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hz
    exact ⟨(h3 j z hj).1.1.le, (h3 j z hj).1.2.le⟩
  · intro a' b' ha' hab' hb' hfree
    exact (H.mono ha' hb').layer M fun i => h4 i a' b' ha' hab' hb' fun z hz =>
      hfree z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩)

/-! ## Tails

A *tail* is a real function of the output of some layer: the later layers followed by the readout. -/

/-- Along every segment, the tail `G` has at most `N` affine pieces. -/
def UB {n : ℕ} (G : (Fin n → ℝ) → ℝ) (N : ℕ) : Prop :=
  ∀ (h : ℝ → Fin n → ℝ) (a b : ℝ), a ≤ b → AffOn h a b → Few (fun x => G (h x)) a b N

theorem UB.mono {n : ℕ} {G : (Fin n → ℝ) → ℝ} {N M : ℕ} (h : UB G N) (hNM : N ≤ M) : UB G M :=
  fun p a b hab hp => (h p a b hab hp).mono hNM

/-- A linear readout has one piece. -/
theorem UB.dot {n : ℕ} (c : Fin n → ℝ) : UB (fun x => c ⬝ᵥ x) 1 := by
  intro h a b _ H
  obtain ⟨p, q, hpq⟩ := H.dot c
  exact Few.of_affine fun x hx => hpq x ⟨hx.1.le, hx.2.le⟩

/-- One layer of width `m` multiplies the number of pieces by at most `m + 1`, and by at most `m` if
one of its rows does not change sign strictly between the ends. -/
theorem UB.layer_on {m n : ℕ} {G : (Fin m → ℝ) → ℝ} {N : ℕ} (hG : UB G N)
    (M : Matrix (Fin m) (Fin n) ℝ) {h : ℝ → Fin n → ℝ} {a b : ℝ} (hab : a ≤ b)
    (H : AffOn h a b) :
    Few (fun x => G (layer M (h x))) a b ((m + 1) * N) ∧
      ((∃ i, 0 ≤ (M i ⬝ᵥ h a) * (M i ⬝ᵥ h b)) → Few (fun x => G (layer M (h x))) a b (m * N)) := by
  obtain ⟨Z, h1, h2, h3, h4⟩ := H.exists_cuts hab M
  have key := partition_bound (R := Few fun x => G (layer M (h x)))
    (fun _ _ _ _ _ _ _ => Few.join) (N := N) Z a b hab h3
    (fun a' b' ha hab' hb hfree => hG _ a' b' hab' (h4 a' b' ha hab' hb hfree))
  exact ⟨key.mono (Nat.mul_le_mul_right _ (by omega)),
    fun hi => key.mono (Nat.mul_le_mul_right _ (h2 hi))⟩

theorem UB.layer {m n : ℕ} {G : (Fin m → ℝ) → ℝ} {N : ℕ} (hG : UB G N)
    (M : Matrix (Fin m) (Fin n) ℝ) : UB (fun x => G (layer M x)) ((m + 1) * N) :=
  fun _ _ _ hab H => (hG.layer_on M hab H).1

/-- The factorization `W_j = α πᵀ` in the proof of Lemma 1.1(3). -/
theorem exists_vec_of_rank_le_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (hr : M.rank ≤ 1) :
    ∃ (α : Fin m → ℝ) (π : Fin n → ℝ), ∀ i, M i = α i • π := by
  by_cases h0 : ∀ i, M i = 0
  · exact ⟨0, 0, fun i => by simp [h0 i]⟩
  · push Not at h0
    obtain ⟨i₀, hi₀⟩ := h0
    have hle : Submodule.span ℝ {M i₀} ≤ Submodule.span ℝ (Set.range (Matrix.row M)) :=
      Submodule.span_mono (Set.singleton_subset_iff.2 ⟨i₀, rfl⟩)
    have hfr1 : Module.finrank ℝ (Submodule.span ℝ {M i₀}) = 1 :=
      finrank_span_singleton hi₀
    have hfrM : Module.finrank ℝ (Submodule.span ℝ (Set.range (Matrix.row M))) ≤ 1 := by
      rwa [← Matrix.rank_eq_finrank_span_row]
    have heq : Submodule.span ℝ {M i₀} = Submodule.span ℝ (Set.range (Matrix.row M)) :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hmem : ∀ i, ∃ c : ℝ, c • M i₀ = M i := fun i => by
      have hi : M i ∈ Submodule.span ℝ {M i₀} := by
        rw [heq]; exact Submodule.subset_span ⟨i, rfl⟩
      exact Submodule.mem_span_singleton.1 hi
    choose α hα using hmem
    exact ⟨α, M i₀, fun i => (hα i).symm⟩

/-- Lemma 1.1(3) on one interval: a layer of rank at most one multiplies piece counts by at most `2`. -/
theorem UB.layer_rank_le_one {m n : ℕ} {G : (Fin m → ℝ) → ℝ} {N : ℕ} (hG : UB G N)
    (M : Matrix (Fin m) (Fin n) ℝ) (hr : M.rank ≤ 1) :
    UB (fun x => G (PlanarReluRobustTiedSectorSaturation.layer M x)) (2 * N) := by
  obtain ⟨α, π, hM⟩ := exists_vec_of_rank_le_one M hr
  intro h a b hab H
  obtain ⟨Z, hZcard, -, hZmem, hZsign⟩ := (H.dot π).exists_zero hab
  have hsub : ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b → (∀ z ∈ Z, ¬ (a' < z ∧ z < b')) →
      AffOn (fun x => PlanarReluRobustTiedSectorSaturation.layer M (h x)) a' b' := by
    intro a' b' ha hab' hb hfree
    have hπ := hZsign a' b' ha hab' hb hfree
    refine (H.mono ha hb).layer M fun i => ?_
    have hdot : ∀ x, M i ⬝ᵥ h x = α i * (π ⬝ᵥ h x) := fun x => by
      rw [hM i, smul_dotProduct, smul_eq_mul]
    rcases le_total 0 (α i) with hα | hα <;> rcases hπ with hπ | hπ
    · exact Or.inl fun x hx => by dsimp only; rw [hdot]; exact mul_nonneg hα (hπ x hx)
    · exact Or.inr fun x hx => by dsimp only; rw [hdot]; exact mul_nonpos_of_nonneg_of_nonpos hα (hπ x hx)
    · exact Or.inr fun x hx => by dsimp only; rw [hdot]; exact mul_nonpos_of_nonpos_of_nonneg hα (hπ x hx)
    · exact Or.inl fun x hx => by dsimp only; rw [hdot]; exact mul_nonneg_of_nonpos_of_nonpos hα (hπ x hx)
  have hZcc : ∀ z ∈ Z, z ∈ Icc a b := fun z hz => ⟨(hZmem z hz).1.1.le, (hZmem z hz).1.2.le⟩
  have key := partition_bound
    (R := Few fun x => G (PlanarReluRobustTiedSectorSaturation.layer M (h x)))
    (fun _ _ _ _ _ _ _ => Few.join) (N := N) Z a b hab hZcc
    (fun a' b' ha hab' hb hfree => hG _ a' b' hab' (hsub a' b' ha hab' hb hfree))
  exact key.mono (Nat.mul_le_mul_right N (by omega))

/-- Lemma 3.2 (Rank-One Preservation Fact) on one interval, for any positively homogeneous tail. -/
theorem Few.of_single_coord_homog {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : ∀ (c : ℝ) (v : Fin n → ℝ), 0 ≤ c → G (c • v) = c * G v)
    {h : ℝ → Fin n → ℝ} {a b : ℝ} (H : AffOn h a b)
    (h1 : (∀ x ∈ Icc a b, h x = 0) ∨
      ∃ r : Fin n, (∀ x ∈ Icc a b, 0 ≤ h x r) ∧ ∀ x ∈ Icc a b, ∀ i, i ≠ r → h x i = 0) :
    Few (fun x => G (h x)) a b 1 := by
  rcases h1 with h0 | ⟨r, hnn, hzero⟩
  · refine Few.of_affine (a := 0) (b := 0) fun x hx => ?_
    have hG0 : G 0 = 0 := by simpa using hG 0 0 le_rfl
    simp [h0 x ⟨hx.1.le, hx.2.le⟩, hG0]
  · obtain ⟨p, q, hpq⟩ := H
    refine Few.of_affine (a := p r * G (Pi.single r 1)) (b := q r * G (Pi.single r 1)) fun x hx => ?_
    have hxc : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
    have hsingle : h x = h x r • Pi.single r (1 : ℝ) := by
      ext i
      by_cases hir : i = r
      · subst hir; simp
      · simp [hzero x hxc i hir, Pi.single_eq_of_ne hir]
    rw [hsingle, hG (h x r) (Pi.single r 1) (hnn x hxc)]
    have hxr : h x r = p r + x * q r := by
      have := congrFun (hpq x hxc) r
      simpa using this
    rw [hxr]; ring

end PlanarReluRobustTiedSectorSaturation
