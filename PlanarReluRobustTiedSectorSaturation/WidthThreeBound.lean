/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.UpperBounds

/-!
# Exact narrow-width upper bound for intermediate width 3 and necessity `(U) → (W)`

Proves Proposition 3.3(4) (intermediate width `n_j = 3` at any position `2 ≤ j ≤ L - 1` and any
depth `L ≥ 3`) via the recursive partition induction and `no_four_alternation_three_hinges`, and
deduces Corollary 3.4: unconstrained saturation `(U)` implies the combinatorial and width-threshold
criterion `(W)`.
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped BigOperators
open Set

/-! ## Sorted partitions of a closed interval `[P₀, Q₀]` -/

/-- Endpoints `P₀ = τ 0 < τ 1 < … < τ (Z.card + 1) = Q₀` of a finite interior cut set `Z ⊆ (P₀, Q₀)`. -/
noncomputable def partPt (P₀ Q₀ : ℝ) (Z : Finset ℝ) (i : Fin (Z.card + 2)) : ℝ :=
  if h0 : i.1 = 0 then P₀
  else if hl : i.1 = Z.card + 1 then Q₀
  else ((Z.orderIsoOfFin rfl) ⟨i.1 - 1, by omega⟩).1

theorem partPt_zero (P₀ Q₀ : ℝ) (Z : Finset ℝ) : partPt P₀ Q₀ Z 0 = P₀ := by simp [partPt]

theorem partPt_last (P₀ Q₀ : ℝ) (Z : Finset ℝ) :
    partPt P₀ Q₀ Z (Fin.last (Z.card + 1)) = Q₀ := by simp [partPt]

theorem partPt_strictMono {P₀ Q₀ : ℝ} (hPQ : P₀ < Q₀) {Z : Finset ℝ}
    (hZ : ∀ z ∈ Z, z ∈ Ioo P₀ Q₀) : StrictMono (partPt P₀ Q₀ Z) := by
  intro a b hab
  dsimp [partPt]
  split_ifs with ha0 hb0 hbl hb0' hbl' hal hb0'' hbl''
  · omega
  · exact hPQ
  · exact (hZ _ ((Z.orderIsoOfFin rfl) ⟨b.1 - 1, by omega⟩).2).1
  · omega
  · omega
  · omega
  · omega
  · exact (hZ _ ((Z.orderIsoOfFin rfl) ⟨a.1 - 1, by omega⟩).2).2
  · exact (Z.orderIsoOfFin rfl).strictMono (Fin.mk_lt_mk.2 (by omega))

/-- An index strictly between the two ends names a cut, which keeps the later partitions concrete. -/
theorem partPt_mid (P₀ Q₀ : ℝ) (Z : Finset ℝ) {i : ℕ} (hi : i < Z.card) :
    partPt P₀ Q₀ Z ⟨i + 1, by omega⟩ = ((Z.orderIsoOfFin rfl) ⟨i, hi⟩).1 := by
  unfold partPt
  rw [dif_neg (Nat.succ_ne_zero i), dif_neg (show ¬ i + 1 = Z.card + 1 by omega)]
  rfl

/-- The inner end points are themselves cuts; used to rule out cuts inside a refined piece. -/
theorem partPt_mid_mem (P₀ Q₀ : ℝ) (Z : Finset ℝ) {i : ℕ} (hi : i < Z.card) :
    partPt P₀ Q₀ Z ⟨i + 1, by omega⟩ ∈ Z := by
  rw [partPt_mid P₀ Q₀ Z hi]; exact ((Z.orderIsoOfFin rfl) ⟨i, hi⟩).2

/-- Lower end of the partition, needed to place each piece inside the interval. -/
theorem partPt_ge {P₀ Q₀ : ℝ} (hPQ : P₀ < Q₀) {Z : Finset ℝ}
    (hZ : ∀ z ∈ Z, z ∈ Ioo P₀ Q₀) (i : Fin (Z.card + 2)) : P₀ ≤ partPt P₀ Q₀ Z i := by
  have h := (partPt_strictMono hPQ hZ).monotone (Fin.zero_le i)
  rwa [partPt_zero] at h

/-- Upper end of the partition, needed to place each piece inside the interval. -/
theorem partPt_le {P₀ Q₀ : ℝ} (hPQ : P₀ < Q₀) {Z : Finset ℝ}
    (hZ : ∀ z ∈ Z, z ∈ Ioo P₀ Q₀) (i : Fin (Z.card + 2)) : partPt P₀ Q₀ Z i ≤ Q₀ := by
  have h := (partPt_strictMono hPQ hZ).monotone (Fin.le_last i)
  rwa [partPt_last] at h

/-- Every cut is an inner end point; lets the order of cuts be read off their indices. -/
theorem exists_partPt_eq (P₀ Q₀ : ℝ) {Z : Finset ℝ} {z : ℝ} (hz : z ∈ Z) :
    ∃ (j : ℕ) (hj : j < Z.card), partPt P₀ Q₀ Z ⟨j + 1, by omega⟩ = z := by
  obtain ⟨j, hj⟩ : ∃ j, (Z.orderIsoOfFin rfl) j = ⟨z, hz⟩ := (Z.orderIsoOfFin rfl).surjective _
  exact ⟨j.1, j.2, by rw [partPt_mid P₀ Q₀ Z j.2]; exact congrArg Subtype.val hj⟩

/-- No cut lies inside a piece, so an affine row keeps its sign there. -/
theorem partPt_free {P₀ Q₀ : ℝ} {Z : Finset ℝ} (hZ : ∀ z ∈ Z, z ∈ Ioo P₀ Q₀)
    (s : Fin (Z.card + 1)) :
    ∀ z ∈ Z, ¬ (partPt P₀ Q₀ Z s.castSucc < z ∧ z < partPt P₀ Q₀ Z s.succ) := by
  intro z hz ⟨h1, h2⟩
  have hPQ : P₀ < Q₀ := (hZ z hz).1.trans (hZ z hz).2
  obtain ⟨j, hj⟩ : ∃ j, (Z.orderIsoOfFin rfl) j = ⟨z, hz⟩ := (Z.orderIsoOfFin rfl).surjective _
  have hjz : partPt P₀ Q₀ Z ⟨j.1 + 1, by have := j.2; omega⟩ = z := by
    rw [partPt_mid P₀ Q₀ Z j.2]; exact congrArg Subtype.val hj
  rw [← hjz] at h1 h2
  have h1' : s.1 < j.1 + 1 := Fin.lt_def.1 ((partPt_strictMono hPQ hZ).lt_iff_lt.1 h1)
  have h2' : j.1 + 1 < s.1 + 1 := Fin.lt_def.1 ((partPt_strictMono hPQ hZ).lt_iff_lt.1 h2)
  omega

/-- More cuts make the first and the last piece smaller; used to pass signs from one layer to the
next. -/
theorem partPt_mono_ends {P₀ Q₀ : ℝ} (hPQ : P₀ < Q₀) {Z Z' : Finset ℝ}
    (hsub : Z ⊆ Z') (hZ' : ∀ z ∈ Z', z ∈ Ioo P₀ Q₀) :
    partPt P₀ Q₀ Z' ⟨1, by omega⟩ ≤ partPt P₀ Q₀ Z ⟨1, by omega⟩ ∧
    partPt P₀ Q₀ Z ⟨Z.card, by omega⟩ ≤ partPt P₀ Q₀ Z' ⟨Z'.card, by omega⟩ := by
  have hZ : ∀ z ∈ Z, z ∈ Ioo P₀ Q₀ := fun z hz => hZ' z (hsub hz)
  rcases Z.card.eq_zero_or_pos with h0 | hpos
  · have h1 : (⟨1, by omega⟩ : Fin (Z.card + 2)) = Fin.last (Z.card + 1) :=
      Fin.ext (show 1 = Z.card + 1 by omega)
    have h2 : (⟨Z.card, by omega⟩ : Fin (Z.card + 2)) = 0 := Fin.ext h0
    rw [h1, h2, partPt_last, partPt_zero]
    exact ⟨partPt_le hPQ hZ' _, partPt_ge hPQ hZ' _⟩
  · have hlast : (⟨Z.card, by omega⟩ : Fin (Z.card + 2)) = ⟨(Z.card - 1) + 1, by omega⟩ :=
      Fin.ext (show Z.card = Z.card - 1 + 1 by omega)
    rw [hlast]
    have key : ∀ i : Fin (Z.card + 2), partPt P₀ Q₀ Z i ∈ Z →
        partPt P₀ Q₀ Z' ⟨1, by omega⟩ ≤ partPt P₀ Q₀ Z i ∧
          partPt P₀ Q₀ Z i ≤ partPt P₀ Q₀ Z' ⟨Z'.card, by omega⟩ := by
      intro i hi
      obtain ⟨j, hj⟩ : ∃ j, (Z'.orderIsoOfFin rfl) j = ⟨_, hsub hi⟩ :=
        (Z'.orderIsoOfFin rfl).surjective _
      have hjz : partPt P₀ Q₀ Z' ⟨j.1 + 1, by have := j.2; omega⟩ = partPt P₀ Q₀ Z i := by
        rw [partPt_mid P₀ Q₀ Z' j.2]; exact congrArg Subtype.val hj
      rw [← hjz]
      have hm := (partPt_strictMono hPQ hZ').monotone
      exact ⟨hm (Fin.le_def.2 (show 1 ≤ j.1 + 1 by omega)),
        hm (Fin.le_def.2 (show j.1 + 1 ≤ Z'.card from j.2))⟩
    exact ⟨(key _ (partPt_mid_mem P₀ Q₀ Z hpos)).1,
      (key _ (partPt_mid_mem P₀ Q₀ Z (by omega))).2⟩

/-! ## Key sign-matching lemma for a row with `B - 1` crossings on an odd `B`-interval partition -/

/-- The three cases for `s` in the proof of Proposition 3.3(4): a row that crosses all pieces but
one has the same weak sign on the first and on the last piece. -/
private theorem same_end_sign_of_one_skip {B : ℕ} (hB3 : 3 ≤ B) (hBodd : Odd B)
    {τ : Fin (B + 1) → ℝ} (hτ : StrictMono τ) {g : ℝ → ℝ}
    (haff : ∀ s : Fin B, AffOn₁ g (τ s.castSucc) (τ s.succ))
    (s₀ : Fin B)
    (hcross : ∀ s : Fin B, s ≠ s₀ → g (τ s.castSucc) * g (τ s.succ) < 0)
    (hskip : 0 ≤ g (τ s₀.castSucc) * g (τ s₀.succ))
    {μ₁ μ₂ : ℝ} (hμ₁ : τ 0 < μ₁ ∧ μ₁ ≤ τ ⟨1, by omega⟩)
    (hμ₂ : τ ⟨B - 1, by omega⟩ ≤ μ₂ ∧ μ₂ < τ (Fin.last B))
    (hfree₁ : ∀ z, τ 0 < z → z < μ₁ → g z ≠ 0)
    (hfree₂ : ∀ z, μ₂ < z → z < τ (Fin.last B) → g z ≠ 0) :
    ((∀ x ∈ Icc (τ 0) μ₁, 0 ≤ g x) ∧ (∀ x ∈ Icc μ₂ (τ (Fin.last B)), 0 ≤ g x)) ∨
    ((∀ x ∈ Icc (τ 0) μ₁, g x ≤ 0) ∧ (∀ x ∈ Icc μ₂ (τ (Fin.last B)), g x ≤ 0)) := by
  -- Helper: on [a, b] with g affine and no zero in (a, b), g has constant weak sign determined by any nonzero endpoint
  have hsign_of_no_zero : ∀ {a b : ℝ}, a < b → AffOn₁ g a b → (∀ z, a < z → z < b → g z ≠ 0) →
      (0 < g a → ∀ x ∈ Icc a b, 0 ≤ g x) ∧ (g a < 0 → ∀ x ∈ Icc a b, g x ≤ 0) ∧
      (0 < g b → ∀ x ∈ Icc a b, 0 ≤ g x) ∧ (g b < 0 → ∀ x ∈ Icc a b, g x ≤ 0) := by
    intro a b hab hga hnz
    have hnn : 0 ≤ g a * g b := by
      by_contra hlt; push Not at hlt
      obtain ⟨Z, _, _, hZm, hZs⟩ := hga.exists_zero hab.le
      rcases Finset.eq_empty_or_nonempty Z with hZe | ⟨z, hz⟩
      · have hs := hZs a b le_rfl hab.le le_rfl (by simp [hZe])
        rcases hs with hp | hn
        · nlinarith [hp a ⟨le_rfl, hab.le⟩, hp b ⟨hab.le, le_rfl⟩]
        · nlinarith [hn a ⟨le_rfl, hab.le⟩, hn b ⟨hab.le, le_rfl⟩]
      · exact hnz z (hZm z hz).1.1 (hZm z hz).1.2 (hZm z hz).2
    have hso := hga.signOn_of_ends hab.le hnn
    refine ⟨fun h => hso.resolve_right fun hn => by linarith [hn a ⟨le_rfl, hab.le⟩],
      fun h => hso.resolve_left fun hp => by linarith [hp a ⟨le_rfl, hab.le⟩],
      fun h => hso.resolve_right fun hn => by linarith [hn b ⟨hab.le, le_rfl⟩],
      fun h => hso.resolve_left fun hp => by linarith [hp b ⟨hab.le, le_rfl⟩]⟩
  -- Helper: alternating signs across crossing intervals [k, m] (every step in [k, m) crosses)
  have halt_range : ∀ (k m : ℕ) (hm : m ≤ B) (hkm : k ≤ m),
      (∀ s : Fin B, k ≤ s.1 → s.1 < m → s ≠ s₀) →
      0 < (-1 : ℝ) ^ (m - k) * g (τ ⟨k, by omega⟩) * g (τ ⟨m, by omega⟩) ∨ k = m := by
    intro k m hm hkm hno
    induction m with
    | zero => right; omega
    | succ m ih =>
      by_cases hkm' : k = m + 1
      · right; exact hkm'
      · left
        have hkm'' : k ≤ m := by omega
        have hstep := hcross ⟨m, by omega⟩ (hno ⟨m, by omega⟩ hkm'' (Nat.lt_succ_self m))
        rcases ih (by omega) hkm'' (fun s h1 h2 => hno s h1 (by omega)) with hprev | rfl
        · have hne : g (τ ⟨m, by omega⟩) ≠ 0 := fun h0 => by
            simp only [Fin.castSucc_mk, Fin.succ_mk] at hstep; rw [h0, zero_mul] at hstep; linarith
          have hsq : 0 < (g (τ ⟨m, by omega⟩)) ^ 2 := sq_pos_of_ne_zero hne
          have hpow : (-1 : ℝ) ^ (m + 1 - k) = -((-1 : ℝ) ^ (m - k)) := by
            rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]; ring
          rw [hpow]
          have hprod : ((-1 : ℝ) ^ (m - k) * g (τ ⟨k, by omega⟩) * g (τ ⟨m, by omega⟩)) *
              (g (τ ⟨m, by omega⟩) * g (τ ⟨m + 1, by omega⟩)) =
              (g (τ ⟨m, by omega⟩)) ^ 2 *
                ((-1 : ℝ) ^ (m - k) * g (τ ⟨k, by omega⟩) * g (τ ⟨m + 1, by omega⟩)) := by ring
          have hm1 : (-1 : ℝ) ^ (m - k) * g (τ ⟨k, by omega⟩) * g (τ ⟨m, by omega⟩) *
              (g (τ ⟨m, by omega⟩) * g (τ ⟨m + 1, by omega⟩)) < 0 :=
            mul_neg_of_pos_of_neg hprev hstep
          rw [hprod] at hm1
          nlinarith
        · simp only [Nat.add_sub_cancel_left, pow_one, Fin.castSucc_mk, Fin.succ_mk] at hstep ⊢
          linarith
  have haff₁ : AffOn₁ g (τ 0) μ₁ :=
    (haff ⟨0, by omega⟩).mono le_rfl hμ₁.2
  have haff₂ : AffOn₁ g μ₂ (τ (Fin.last B)) :=
    (haff ⟨B - 1, by omega⟩).mono hμ₂.1 (by simp [Fin.succ_mk, Fin.last, show B - 1 + 1 = B by omega])
  have h01 : τ 0 < τ ⟨1, by omega⟩ := hτ (Fin.lt_def.2 (show 0 < 1 by omega))
  have hBl : τ ⟨B - 1, by omega⟩ < τ (Fin.last B) := hτ (Fin.lt_def.2 (show B - 1 < B by omega))
  have hsuccB : (⟨B - 1, by omega⟩ : Fin B).succ = Fin.last B :=
    Fin.ext (show B - 1 + 1 = B by omega)
  have h1 := hsign_of_no_zero hμ₁.1 haff₁ hfree₁
  have h2 := hsign_of_no_zero hμ₂.2 haff₂ hfree₂
  -- Case split: s₀ = 0, s₀ = B - 1, or 0 < s₀ < B - 1!
  by_cases hs0_first : s₀.1 = 0
  · -- s₀ = 0: g has constant weak sign on [τ 0, τ 1] determined by g(τ 1), and B - 1 (even!) flips from τ 1 to τ B!
    have hflips := (halt_range 1 B le_rfl (by omega) (fun s h1' _ heq => by rw [heq] at h1'; omega)).resolve_right (by omega)
    have hev : Even (B - 1) := by obtain ⟨r, hr⟩ := hBodd; exact ⟨r, by omega⟩
    rw [hev.neg_one_pow, one_mul] at hflips
    have hτB : (⟨B, by omega⟩ : Fin (B + 1)) = Fin.last B := Fin.ext rfl
    rw [hτB] at hflips
    have hs0eq : s₀ = ⟨0, by omega⟩ := Fin.ext hs0_first
    have hso0 : SignOn g (τ 0) (τ ⟨1, by omega⟩) :=
      (haff ⟨0, by omega⟩).signOn_of_ends h01.le (by rw [hs0eq] at hskip; exact hskip)
    have hso1 : SignOn g (τ 0) μ₁ := hso0.mono le_rfl hμ₁.2
    rcases lt_or_gt_of_ne (show g (τ ⟨1, by omega⟩) ≠ 0 from fun h0 => by rw [h0, zero_mul] at hflips; linarith) with hneg | hpos
    · have hBneg : g (τ (Fin.last B)) < 0 := by nlinarith
      right
      have hs := hso0.resolve_left (fun hp => by linarith [hp _ ⟨h01.le, le_rfl⟩])
      exact ⟨fun x hx => hs x ⟨hx.1, hx.2.trans hμ₁.2⟩, h2.2.2.2 hBneg⟩
    · have hBpos : 0 < g (τ (Fin.last B)) := by nlinarith
      left
      have hs := hso0.resolve_right (fun hn => by linarith [hn _ ⟨h01.le, le_rfl⟩])
      exact ⟨fun x hx => hs x ⟨hx.1, hx.2.trans hμ₁.2⟩, h2.2.2.1 hBpos⟩
  · by_cases hs0_last : s₀.1 = B - 1
    · -- s₀ = B - 1: symmetric! B - 1 (even) flips from τ 0 to τ (B - 1), and constant weak sign on [τ (B-1), τ B]!
      have hflips := (halt_range 0 (B - 1) (by omega) (by omega) (fun s _ h2' heq => by rw [heq] at h2'; omega)).resolve_right (by omega)
      have hev : Even (B - 1) := by obtain ⟨r, hr⟩ := hBodd; exact ⟨r, by omega⟩
      simp only [Nat.sub_zero, hev.neg_one_pow, one_mul] at hflips
      have hs0eq : s₀ = ⟨B - 1, by omega⟩ := Fin.ext hs0_last
      have hsoB : SignOn g (τ ⟨B - 1, by omega⟩) (τ (Fin.last B)) := by
        have hskip' := hskip
        rw [hs0eq, hsuccB] at hskip'
        have haffB : AffOn₁ g (τ ⟨B - 1, by omega⟩) (τ (Fin.last B)) := by
          have h := haff ⟨B - 1, by omega⟩
          rw [hsuccB] at h
          exact h
        exact haffB.signOn_of_ends hBl.le hskip'
      rcases lt_or_gt_of_ne (show g (τ 0) ≠ 0 from fun h0 => by
        change g (τ ⟨0, by omega⟩) = 0 at h0; rw [h0, zero_mul] at hflips; linarith) with hneg | hpos
      · have hLneg : g (τ ⟨B - 1, by omega⟩) < 0 := by change g (τ ⟨0, by omega⟩) < 0 at hneg; nlinarith
        right
        refine ⟨h1.2.1 hneg, ?_⟩
        have hs := hsoB.resolve_left fun hp => by linarith [hp _ ⟨le_rfl, hBl.le⟩]
        exact fun x hx => hs x ⟨hμ₂.1.trans hx.1, hx.2⟩
      · have hLpos : 0 < g (τ ⟨B - 1, by omega⟩) := by change 0 < g (τ ⟨0, by omega⟩) at hpos; nlinarith
        left
        refine ⟨h1.1 hpos, ?_⟩
        have hs := hsoB.resolve_right fun hn => by linarith [hn _ ⟨le_rfl, hBl.le⟩]
        exact fun x hx => hs x ⟨hμ₂.1.trans hx.1, hx.2⟩
    · -- 0 < s₀ < B - 1: s₀ flips from 0 to s₀, same strict sign across s₀, B - 1 - s₀ flips from s₀ + 1 to B!
      have hs0_gt : 0 < s₀.1 := by omega
      have hs0_lt : s₀.1 + 1 < B := by omega
      have hfl1 := (halt_range 0 s₀.1 (by omega) (by omega) (fun s _ h2' heq => by rw [heq] at h2'; omega)).resolve_right (by omega)
      have hfl2 := (halt_range (s₀.1 + 1) B le_rfl (by omega) (fun s h1' _ heq => by rw [heq] at h1'; omega)).resolve_right (by omega)
      simp only [Nat.sub_zero] at hfl1
      have hτB : (⟨B, by omega⟩ : Fin (B + 1)) = Fin.last B := Fin.ext rfl
      rw [hτB] at hfl2
      -- g(τ s₀) and g(τ (s₀ + 1)) are both nonzero (from hfl1, hfl2) and have product ≥ 0 (hskip), hence > 0!
      have hne_s0 : g (τ s₀.castSucc) ≠ 0 := fun h0 => by
        change g (τ ⟨s₀.1, by omega⟩) = 0 at h0; rw [h0, mul_zero] at hfl1; linarith
      have hne_s1 : g (τ s₀.succ) ≠ 0 := fun h0 => by
        change g (τ ⟨s₀.1 + 1, by omega⟩) = 0 at h0; rw [h0, mul_zero, zero_mul] at hfl2; linarith
      have hskip_pos : 0 < g (τ s₀.castSucc) * g (τ s₀.succ) :=
        lt_of_le_of_ne hskip (mul_ne_zero hne_s0 hne_s1).symm
      -- Multiply hfl1 * hskip_pos * hfl2: exponent is s₀.1 + (B - (s₀.1 + 1)) = B - 1 (EVEN!)
      have hev : Even (s₀.1 + (B - (s₀.1 + 1))) := by
        obtain ⟨r, hr⟩ := hBodd; exact ⟨r, by omega⟩
      have hpow_prod : (-1 : ℝ) ^ s₀.1 * (-1 : ℝ) ^ (B - (s₀.1 + 1)) = 1 := by
        rw [← pow_add]; exact hev.neg_one_pow
      have hsq0 : 0 < (g (τ s₀.castSucc)) ^ 2 := sq_pos_of_ne_zero hne_s0
      have hsq1 : 0 < (g (τ s₀.succ)) ^ 2 := sq_pos_of_ne_zero hne_s1
      have hsame_sign : 0 < g (τ 0) * g (τ (Fin.last B)) := by
        have hmul := mul_pos (mul_pos hfl1 hfl2) hskip_pos
        have hrew : ((-1 : ℝ) ^ s₀.1 * g (τ ⟨0, by omega⟩) * g (τ ⟨s₀.1, by omega⟩)) *
            ((-1 : ℝ) ^ (B - (s₀.1 + 1)) * g (τ ⟨s₀.1 + 1, by omega⟩) * g (τ (Fin.last B))) *
            (g (τ s₀.castSucc) * g (τ s₀.succ)) =
            ((-1 : ℝ) ^ s₀.1 * (-1 : ℝ) ^ (B - (s₀.1 + 1))) *
              (g (τ s₀.castSucc)) ^ 2 * (g (τ s₀.succ)) ^ 2 * (g (τ 0) * g (τ (Fin.last B))) := by
          change ((-1 : ℝ) ^ s₀.1 * g (τ 0) * g (τ s₀.castSucc)) *
              ((-1 : ℝ) ^ (B - (s₀.1 + 1)) * g (τ s₀.succ) * g (τ (Fin.last B))) *
              (g (τ s₀.castSucc) * g (τ s₀.succ)) = _
          ring
        rw [hrew, hpow_prod, one_mul] at hmul
        have hpos_sq : 0 < (g (τ s₀.castSucc)) ^ 2 * (g (τ s₀.succ)) ^ 2 := mul_pos hsq0 hsq1
        nlinarith
      rcases lt_or_gt_of_ne (show g (τ 0) ≠ 0 from fun h0 => by rw [h0, zero_mul] at hsame_sign; linarith) with hneg | hpos
      · right; exact ⟨h1.2.1 hneg, h2.2.2.2 (by nlinarith)⟩
      · left; exact ⟨h1.1 hpos, h2.2.2.1 (by nlinarith)⟩

/-- The skipped piece: a row that does not cross there has no zero inside it, because one end value
is nonzero. -/
theorem AffOn₁.ne_zero_of_skip {g : ℝ → ℝ} {a b z : ℝ} (hg : AffOn₁ g a b)
    (hnn : 0 ≤ g a * g b) (hne : g a ≠ 0 ∨ g b ≠ 0) (hz : z ∈ Ioo a b) : g z ≠ 0 := by
  intro h0
  obtain ⟨p, q, hpq⟩ := hg
  have hab : a < b := hz.1.trans hz.2
  have ha := hpq a ⟨le_rfl, hab.le⟩
  have hb := hpq b ⟨hab.le, le_rfl⟩
  have hzv := hpq z ⟨hz.1.le, hz.2.le⟩
  rw [h0] at hzv
  have key : g a * (b - z) + g b * (z - a) = 0 := by
    rw [ha, hb]; linear_combination (a - b) * hzv
  have hbz : 0 < b - z := sub_pos.2 hz.2
  have hza : 0 < z - a := sub_pos.2 hz.1
  rcases hne with h | h
  · have h2 : 0 < g a ^ 2 * (b - z) := mul_pos (sq_pos_of_ne_zero h) hbz
    have h3 : 0 ≤ g a * g b * (z - a) := mul_nonneg hnn hza.le
    have h4 : g a ^ 2 * (b - z) + g a * g b * (z - a) = 0 := by linear_combination g a * key
    linarith
  · have h2 : 0 < g b ^ 2 * (z - a) := mul_pos (sq_pos_of_ne_zero h) hza
    have h3 : 0 ≤ g a * g b * (b - z) := mul_nonneg hnn hbz.le
    have h4 : g b ^ 2 * (z - a) + g a * g b * (b - z) = 0 := by linear_combination g b * key
    linarith

/-- A crossed piece holds only one zero, so that zero is the recorded cut. -/
theorem AffOn₁.zero_unique {g : ℝ → ℝ} {a b z z' : ℝ} (hab : a ≤ b) (hg : AffOn₁ g a b)
    (hc : g a * g b < 0) (hz : z ∈ Icc a b) (hz' : z' ∈ Icc a b) (h : g z = 0) (h' : g z' = 0) :
    z = z' := by
  obtain ⟨p, q, hpq⟩ := hg
  have ha := hpq a ⟨le_rfl, hab⟩
  have hb := hpq b ⟨hab, le_rfl⟩
  have h1 := hpq z hz
  have h2 := hpq z' hz'
  rw [h] at h1
  rw [h'] at h2
  have hq : q ≠ 0 := by
    rintro rfl
    rw [ha, hb] at hc
    nlinarith [mul_self_nonneg p]
  have h3 : (z - z') * q = 0 := by linear_combination h2 - h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hq)

/-- A row has no zero on the end piece of the refined partition: a crossed piece would record it as
a cut, and the skipped piece has none. Supplies the freeness needed for the end-sign lemma. -/
theorem no_zero_on_refined {g : ℝ → ℝ} {a b u v : ℝ} (hab : a < b) (hg : AffOn₁ g a b)
    (hau : a ≤ u) (hvb : v ≤ b) {S : Finset ℝ} (hS : ∀ z ∈ S, z ∈ Ioo a b ∧ g z = 0)
    (hSs : (∀ z ∈ S, ¬ (a < z ∧ z < b)) → SignOn g a b) (hfree : ∀ z ∈ S, ¬ (u < z ∧ z < v))
    (hcase : (0 ≤ g a * g b ∧ (g a ≠ 0 ∨ g b ≠ 0)) ∨ g a * g b < 0) :
    ∀ z, u < z → z < v → g z ≠ 0 := by
  intro z hz1 hz2 h0
  have hz : z ∈ Ioo a b := ⟨hau.trans_lt hz1, hz2.trans_le hvb⟩
  rcases hcase with ⟨hnn, hne⟩ | hc
  · exact hg.ne_zero_of_skip hnn hne hz h0
  · rcases S.eq_empty_or_nonempty with he | ⟨z', hz'⟩
    · rcases hSs (fun y hy => by rw [he] at hy; simp at hy) with hp | hn
      · exact absurd hc (not_lt.2 (mul_nonneg (hp a ⟨le_rfl, hab.le⟩) (hp b ⟨hab.le, le_rfl⟩)))
      · exact absurd hc (not_lt.2 (mul_nonneg_iff.2
          (Or.inr ⟨hn a ⟨le_rfl, hab.le⟩, hn b ⟨hab.le, le_rfl⟩⟩)))
    · obtain ⟨hz'm, hz'0⟩ := hS z' hz'
      have he := hg.zero_unique hab.le hc ⟨hz.1.le, hz.2.le⟩ ⟨hz'm.1.le, hz'm.2.le⟩ h0 hz'0
      subst he
      exact hfree z hz' ⟨hz1, hz2⟩

/-! ## 1D Recursive Bound for Width-3 Intermediate Layer (Proposition 3.3(4)) -/

/-- The numbers `B_r` in the proof of Proposition 3.3(4): the first one is `3`, and a layer of width
`n` turns `B` into `1 + (B - 1) (n + 1)`. -/
def widthThreeB (w : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 3
  | t + 1 => 1 + (widthThreeB w k t - 1) * (w (k + t + 1) + 1)

theorem widthThreeB_eq (w : ℕ → ℕ) (k t : ℕ) :
    widthThreeB w k t = 1 + 2 * ∏ i ∈ Finset.Ico k (k + t), (w (i + 1) + 1) := by
  induction t with
  | zero => simp [widthThreeB]
  | succ t ih =>
    simp only [widthThreeB, ih, Nat.add_sub_cancel_left]
    have hprod : ∏ i ∈ Finset.Ico k (k + (t + 1)), (w (i + 1) + 1) =
        (∏ i ∈ Finset.Ico k (k + t), (w (i + 1) + 1)) * (w (k + t + 1) + 1) := by
      rw [show k + (t + 1) = (k + t) + 1 by omega, Finset.prod_Ico_succ_top (by omega)]
    rw [hprod]; ring

theorem widthThreeB_odd (w : ℕ → ℕ) (k t : ℕ) : Odd (widthThreeB w k t) := by
  rw [widthThreeB_eq]; exact ⟨∏ i ∈ Finset.Ico k (k + t), (w (i + 1) + 1), by ring⟩

theorem widthThreeB_ge3 (w : ℕ → ℕ) (k t : ℕ) : 3 ≤ widthThreeB w k t := by
  rw [widthThreeB_eq]
  have h1 : 1 ≤ ∏ i ∈ Finset.Ico k (k + t), (w (i + 1) + 1) := Finset.one_le_prod' fun _ _ => by omega
  omega

/-- The induction `(I_r)` and `(II_r)` in the proof of Proposition 3.3(4), on the live interval. -/
theorem width_three_live_bound (w : ℕ → ℕ) (W : Weights w) (q : ℕ) (h3 : w (q + 1) = 3)
    {h₀ : ℝ → Fin (w q) → ℝ} {a b P₀ Q₀ : ℝ} (hab : a ≤ b) (hH : AffOn h₀ a b)
    (hPa : a ≤ P₀) (hPQ : P₀ < Q₀) (hQb : Q₀ ≤ b)
    (Z₀ : Finset ℝ) (hZ₀_card : Z₀.card ≤ 2) (hZ₀_in : ∀ z ∈ Z₀, z ∈ Ioo P₀ Q₀)
    (hZ₀_aff : ∀ s : Fin (Z₀.card + 1),
      AffOn (fun x => layer (W q) (h₀ x)) (partPt P₀ Q₀ Z₀ s.castSucc) (partPt P₀ Q₀ Z₀ s.succ))
    (t : ℕ) :
    ∃ Z : Finset ℝ,
      (∀ z ∈ Z, z ∈ Ioo P₀ Q₀) ∧
      Z.card + 1 ≤ widthThreeB w (q + 1) t ∧
      (∀ s : Fin (Z.card + 1),
        AffOn (fun x => hiddenFrom w W (q + 1) t (layer (W q) (h₀ x)))
          (partPt P₀ Q₀ Z s.castSucc) (partPt P₀ Q₀ Z s.succ)) ∧
      (Z.card + 1 = widthThreeB w (q + 1) t →
        ∃ G : Matrix (Fin (w (q + 1 + t))) (Fin 3) ℝ,
          ∀ x, (x ∈ Icc P₀ (partPt P₀ Q₀ Z ⟨1, by omega⟩) ∨
                x ∈ Icc (partPt P₀ Q₀ Z ⟨Z.card, by omega⟩) Q₀) →
            hiddenFrom w W (q + 1) t (layer (W q) (h₀ x)) =
              G.mulVec fun i : Fin 3 => max 0 (W q ((finCongr h3).symm i) ⬝ᵥ h₀ x)) := by
  classical
  let e3 : Fin (w (q + 1)) ≃ Fin 3 := finCongr h3
  -- Extend affine functions L i (x) = (W q (e3.symm i)) ⬝ᵥ h₀ x globally to ℝ!
  obtain ⟨p₀, q₀, hpq₀⟩ := hH
  let L : Fin 3 → ℝ → ℝ := fun i x => (W q (e3.symm i)) ⬝ᵥ (p₀ + x • q₀)
  have hL_aff : ∀ i, ∃ α β : ℝ, ∀ x, L i x = α + β * x := fun i =>
    ⟨W q (e3.symm i) ⬝ᵥ p₀, W q (e3.symm i) ⬝ᵥ q₀, fun x => by
      simp only [L, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring⟩
  have hL_eq : ∀ (i : Fin 3) (x : ℝ), x ∈ Icc P₀ Q₀ → L i x = W q (e3.symm i) ⬝ᵥ h₀ x := by
    intro i x hx; dsimp [L]; rw [hpq₀ x ⟨hPa.trans hx.1, hx.2.trans hQb⟩]
  induction t with
  | zero =>
    refine ⟨Z₀, hZ₀_in, by simp [widthThreeB]; omega, hZ₀_aff, fun _ => ?_⟩
    refine ⟨fun i j => if e3 i = j then 1 else 0, fun x _ => ?_⟩
    funext i
    simp only [hiddenFrom, layer, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (e3 i)]
    · simp [e3]
    · intro j _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ t ih =>
    obtain ⟨Z, hZ_in, hZ_le, hZ_aff, hZ_inv⟩ := ih
    let k := q + 1
    let A := Z.card + 1
    let B := widthThreeB w k t
    let M := W (k + t)
    have hAdef : A = Z.card + 1 := rfl
    have hAleB : A ≤ B := hZ_le
    have hτ_mono : StrictMono (partPt P₀ Q₀ Z) := partPt_strictMono hPQ hZ_in
    -- For each row u of M and each sub-interval s of Z, get its zero set (card ≤ 1)
    have hcuts : ∀ (u : Fin (w (k + t + 1))) (s : Fin A),
        ∃ Z_us : Finset ℝ, Z_us.card ≤ 1 ∧
          (0 ≤ (M u ⬝ᵥ hiddenFrom w W k t (layer (W q) (h₀ (partPt P₀ Q₀ Z s.castSucc)))) *
               (M u ⬝ᵥ hiddenFrom w W k t (layer (W q) (h₀ (partPt P₀ Q₀ Z s.succ)))) → Z_us = ∅) ∧
          (∀ z ∈ Z_us, z ∈ Ioo (partPt P₀ Q₀ Z s.castSucc) (partPt P₀ Q₀ Z s.succ) ∧
            M u ⬝ᵥ hiddenFrom w W k t (layer (W q) (h₀ z)) = 0) ∧
          ∀ a' b', partPt P₀ Q₀ Z s.castSucc ≤ a' → a' ≤ b' → b' ≤ partPt P₀ Q₀ Z s.succ →
            (∀ z ∈ Z_us, ¬ (a' < z ∧ z < b')) →
            SignOn (fun x => M u ⬝ᵥ hiddenFrom w W k t (layer (W q) (h₀ x))) a' b' := fun u s =>
      ((hZ_aff s).dot (M u)).exists_zero (hτ_mono s.castSucc_lt_succ).le
    choose Zus hZus_c hZus_0 hZus_m hZus_s using hcuts
    let Zu : Fin (w (k + t + 1)) → Finset ℝ := fun u => Finset.univ.biUnion (Zus u)
    let Z' : Finset ℝ := Z ∪ Finset.univ.biUnion Zu
    have hZ'_sub : Z ⊆ Z' := Finset.subset_union_left
    have hZ'_in : ∀ z ∈ Z', z ∈ Ioo P₀ Q₀ := by
      intro z hz
      rcases Finset.mem_union.1 hz with h1 | h2
      · exact hZ_in z h1
      · obtain ⟨u, _, hzu⟩ := Finset.mem_biUnion.1 h2
        obtain ⟨s, _, hzs⟩ := Finset.mem_biUnion.1 hzu
        have hm := (hZus_m u s z hzs).1
        have hlo : P₀ ≤ partPt P₀ Q₀ Z s.castSucc := partPt_ge hPQ hZ_in _
        have hhi : partPt P₀ Q₀ Z s.succ ≤ Q₀ := partPt_le hPQ hZ_in _
        exact ⟨lt_of_le_of_lt hlo hm.1, lt_of_lt_of_le hm.2 hhi⟩
    -- Key step (II): if A = B, NO row u can cross on all B sub-intervals!
    have hII : A = B → ∀ u : Fin (w (k + t + 1)),
        ∃ s₀ : Fin A, 0 ≤ (M u ⬝ᵥ hiddenFrom w W k t (layer (W q) (h₀ (partPt P₀ Q₀ Z s₀.castSucc)))) *
          (M u ⬝ᵥ hiddenFrom w W k t (layer (W q) (h₀ (partPt P₀ Q₀ Z s₀.succ)))) := by
      intro hAB u
      by_contra hall; push Not at hall
      obtain ⟨G, hG⟩ := hZ_inv hAB
      let g := fun x => M u ⬝ᵥ hiddenFrom w W k t (layer (W q) (h₀ x))
      have hB3 : 3 ≤ B := widthThreeB_ge3 w k t
      have hBodd : Odd B := widthThreeB_odd w k t
      -- Show g alternates strictly at all B + 1 partition points, hence at τ 0 < τ 1 < τ (B-1) < τ B!
      have hg0_ne : g (partPt P₀ Q₀ Z 0) ≠ 0 := fun h0 => by
        have := hall ⟨0, by omega⟩; change g (partPt P₀ Q₀ Z 0) * _ < 0 at this; rw [h0, zero_mul] at this; linarith
      let τsgn : ℝ := if 0 < g (partPt P₀ Q₀ Z 0) then 1 else -1
      have hτsgn : τsgn = 1 ∨ τsgn = -1 := by dsimp [τsgn]; split_ifs <;> simp
      have halt_all : ∀ j : Fin (A + 1), 0 < τsgn * (-1 : ℝ) ^ j.1 * g (partPt P₀ Q₀ Z j) := by
        intro ⟨j, hj⟩
        induction j with
        | zero =>
          dsimp [τsgn]; split_ifs with h
          · simpa using h
          · have : g (partPt P₀ Q₀ Z 0) < 0 := lt_of_le_of_ne (not_lt.1 h) hg0_ne; simpa using neg_pos.2 this
        | succ j ih =>
          have hprev := ih (by omega)
          have hstep := hall ⟨j, by omega⟩
          change g (partPt P₀ Q₀ Z ⟨j, by omega⟩) * g (partPt P₀ Q₀ Z ⟨j + 1, hj⟩) < 0 at hstep
          have hτ2 : τsgn ^ 2 = 1 := by rcases hτsgn with h | h <;> rw [h] <;> norm_num
          have hp2 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have hprod : (τsgn * (-1 : ℝ) ^ j * g (partPt P₀ Q₀ Z ⟨j, by omega⟩)) *
              (τsgn * (-1 : ℝ) ^ (j + 1) * g (partPt P₀ Q₀ Z ⟨j + 1, hj⟩)) =
              -(τsgn ^ 2 * ((-1 : ℝ) ^ j) ^ 2 *
                (g (partPt P₀ Q₀ Z ⟨j, by omega⟩) * g (partPt P₀ Q₀ Z ⟨j + 1, hj⟩))) := by
            rw [pow_succ]; ring
          have hpos : 0 < (τsgn * (-1 : ℝ) ^ j * g (partPt P₀ Q₀ Z ⟨j, by omega⟩)) *
              (τsgn * (-1 : ℝ) ^ (j + 1) * g (partPt P₀ Q₀ Z ⟨j + 1, hj⟩)) := by
            rw [hprod, hτ2, hp2]; linarith
          nlinarith
      -- Express g on {τ 0, τ 1, τ (A - 1), τ A} as ∑ i : Fin 3, u0 i * max 0 (L i x)!
      let u0 : Fin 3 → ℝ := fun i => ∑ j : Fin (w (k + t)), M u j * G j i
      have hg_eq_hinge : ∀ x, x ∈ Icc P₀ Q₀ →
          (x ∈ Icc P₀ (partPt P₀ Q₀ Z ⟨1, by omega⟩) ∨ x ∈ Icc (partPt P₀ Q₀ Z ⟨Z.card, by omega⟩) Q₀) →
          g x = ∑ i : Fin 3, u0 i * max 0 (L i x) := by
        intro x hxI hxEnd
        dsimp [g]
        rw [hG x hxEnd]
        simp only [dotProduct, Matrix.mulVec, u0, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hL_eq i x hxI]; simp only [dotProduct, e3]; ring
      let pts : Fin 4 → ℝ := ![partPt P₀ Q₀ Z 0, partPt P₀ Q₀ Z ⟨1, by omega⟩,
        partPt P₀ Q₀ Z ⟨Z.card, by omega⟩, partPt P₀ Q₀ Z (Fin.last A)]
      have hpts_mono : StrictMono pts := by
        refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
        fin_cases i
        · exact hτ_mono (show (0 : Fin (A + 1)) < ⟨1, by omega⟩ from
            Fin.lt_def.2 (show 0 < 1 by omega))
        · exact hτ_mono (show (⟨1, by omega⟩ : Fin (A + 1)) < ⟨Z.card, by omega⟩ from
            Fin.lt_def.2 (show 1 < Z.card by omega))
        · exact hτ_mono (show (⟨Z.card, by omega⟩ : Fin (A + 1)) < Fin.last A from
            Fin.lt_def.2 (show Z.card < A by omega))
      have hpts_alt : ∀ c : Fin 4, 0 < τsgn * (-1 : ℝ) ^ (c : ℕ) * ∑ i : Fin 3, u0 i * max 0 (L i (pts c)) := by
        intro c
        have hIcc : ∀ j : Fin (A + 1), partPt P₀ Q₀ Z j ∈ Icc P₀ Q₀ := fun j =>
          ⟨partPt_ge hPQ hZ_in j, partPt_le hPQ hZ_in j⟩
        fin_cases c
        · change 0 < τsgn * (-1 : ℝ) ^ 0 * ∑ i : Fin 3, u0 i * max 0 (L i (partPt P₀ Q₀ Z 0))
          rw [← hg_eq_hinge _ (hIcc 0)
            (Or.inl ⟨partPt_ge hPQ hZ_in _, hτ_mono.monotone (Fin.zero_le _)⟩)]
          exact halt_all 0
        · change 0 < τsgn * (-1 : ℝ) ^ 1 *
            ∑ i : Fin 3, u0 i * max 0 (L i (partPt P₀ Q₀ Z ⟨1, by omega⟩))
          rw [← hg_eq_hinge _ (hIcc ⟨1, by omega⟩) (Or.inl ⟨partPt_ge hPQ hZ_in _, le_rfl⟩)]
          exact halt_all ⟨1, by omega⟩
        · change 0 < τsgn * (-1 : ℝ) ^ 2 *
            ∑ i : Fin 3, u0 i * max 0 (L i (partPt P₀ Q₀ Z ⟨Z.card, by omega⟩))
          rw [← hg_eq_hinge _ (hIcc ⟨Z.card, by omega⟩) (Or.inr ⟨le_rfl, partPt_le hPQ hZ_in _⟩)]
          have hc := halt_all ⟨Z.card, by omega⟩
          have hev_z : Even Z.card := by obtain ⟨r, hr⟩ := hBodd; exact ⟨r, by omega⟩
          dsimp only at hc
          rw [hev_z.neg_one_pow] at hc
          rw [show (-1 : ℝ) ^ 2 = 1 by norm_num]
          exact hc
        · change 0 < τsgn * (-1 : ℝ) ^ 3 *
            ∑ i : Fin 3, u0 i * max 0 (L i (partPt P₀ Q₀ Z (Fin.last A)))
          rw [← hg_eq_hinge _ (hIcc (Fin.last A))
            (Or.inr ⟨hτ_mono.monotone (Fin.le_last _), partPt_le hPQ hZ_in _⟩)]
          have hc := halt_all (Fin.last A)
          have hodd_A : Odd A := by rw [hAB]; exact hBodd
          rw [Fin.val_last, hodd_A.neg_one_pow] at hc
          rw [show (-1 : ℝ) ^ 3 = -1 by norm_num]
          exact hc
      exact no_four_alternation_three_hinges hL_aff u0 τsgn pts hτsgn hpts_mono hpts_alt
    -- Bound Z'.card + 1 ≤ widthThreeB w k (t + 1)
    have hZu_le_A : ∀ u, (Zu u).card ≤ A := fun u => by
      calc (Zu u).card ≤ ∑ s : Fin A, (Zus u s).card := Finset.card_biUnion_le
        _ ≤ ∑ _s : Fin A, 1 := Finset.sum_le_sum fun s _ => hZus_c u s
        _ = A := by simp
    have hZu_le_Bm1 : A = B → ∀ u, (Zu u).card ≤ B - 1 := by
      intro hAB u
      obtain ⟨s₀, hs₀⟩ := hII hAB u
      have hsub_er : Zu u ⊆ (Finset.univ.erase s₀).biUnion (Zus u) := by
        intro z hz; obtain ⟨s, _, hzs⟩ := Finset.mem_biUnion.1 hz
        refine Finset.mem_biUnion.2 ⟨s, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, hzs⟩
        rintro rfl; rw [hZus_0 u s hs₀] at hzs; simp at hzs
      calc (Zu u).card ≤ ((Finset.univ.erase s₀).biUnion (Zus u)).card := Finset.card_le_card hsub_er
        _ ≤ ∑ s ∈ Finset.univ.erase s₀, (Zus u s).card := Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ Finset.univ.erase s₀, 1 := Finset.sum_le_sum fun s _ => hZus_c u s
        _ = A - 1 := by simp
        _ = B - 1 := by rw [hAB]
    have hZ'_le : Z'.card + 1 ≤ widthThreeB w k (t + 1) := by
      have hu_sum : (Finset.univ.biUnion Zu).card ≤ ∑ u : Fin (w (k + t + 1)), (Zu u).card :=
        Finset.card_biUnion_le
      have hunion_le : Z'.card ≤ Z.card + (Finset.univ.biUnion Zu).card := Finset.card_union_le _ _
      by_cases hAB : A = B
      · have hsum_le : ∑ u : Fin (w (k + t + 1)), (Zu u).card ≤ w (k + t + 1) * (B - 1) := by
          calc _ ≤ ∑ _u : Fin (w (k + t + 1)), (B - 1) := Finset.sum_le_sum fun u _ => hZu_le_Bm1 hAB u
            _ = w (k + t + 1) * (B - 1) := by simp
        change Z'.card + 1 ≤ 1 + (B - 1) * (w (k + t + 1) + 1)
        have : (B - 1) * (w (k + t + 1) + 1) = B - 1 + w (k + t + 1) * (B - 1) := by ring
        omega
      · have hAlt : A ≤ B - 1 := by omega
        have hsum_le : ∑ u : Fin (w (k + t + 1)), (Zu u).card ≤ w (k + t + 1) * A := by
          calc _ ≤ ∑ _u : Fin (w (k + t + 1)), A := Finset.sum_le_sum fun u _ => hZu_le_A u
            _ = w (k + t + 1) * A := by simp
        change Z'.card + 1 ≤ 1 + (B - 1) * (w (k + t + 1) + 1)
        have : A + w (k + t + 1) * A = A * (w (k + t + 1) + 1) := by ring
        have : A * (w (k + t + 1) + 1) ≤ (B - 1) * (w (k + t + 1) + 1) :=
          Nat.mul_le_mul_right _ hAlt
        omega
    -- Affinity of hiddenFrom (t + 1) on every sub-interval of Z'
    have hτ'_mono : StrictMono (partPt P₀ Q₀ Z') := partPt_strictMono hPQ hZ'_in
    have hZ'_aff : ∀ s' : Fin (Z'.card + 1),
        AffOn (fun x => hiddenFrom w W k (t + 1) (layer (W q) (h₀ x)))
          (partPt P₀ Q₀ Z' s'.castSucc) (partPt P₀ Q₀ Z' s'.succ) := by
      intro s'
      -- Sub-interval [a', b'] of Z' lies inside a unique sub-interval [τ s, τ (s+1)] of Z!
      let a' := partPt P₀ Q₀ Z' s'.castSucc
      let b' := partPt P₀ Q₀ Z' s'.succ
      have hab' : a' < b' := hτ'_mono s'.castSucc_lt_succ
      have hex_s : ∃ s : Fin A, partPt P₀ Q₀ Z s.castSucc ≤ a' ∧ b' ≤ partPt P₀ Q₀ Z s.succ := by
        let T := Finset.univ.filter fun j : Fin (A + 1) => partPt P₀ Q₀ Z j ≤ a'
        have hTne : T.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (partPt_zero P₀ Q₀ Z).trans_le (partPt_ge hPQ hZ'_in _)⟩⟩
        let j := T.max' hTne
        have hjle : partPt P₀ Q₀ Z j ≤ a' := (Finset.mem_filter.1 (Finset.max'_mem T hTne)).2
        have hjlt : j.1 < A := by
          by_contra hge
          have hjeq : j = Fin.last A := Fin.ext (show j.1 = A by have := j.2; omega)
          rw [hjeq, partPt_last] at hjle
          have hb_le : b' ≤ Q₀ := partPt_le hPQ hZ'_in _
          linarith
        refine ⟨⟨j.1, hjlt⟩, hjle, ?_⟩
        by_contra hgt; push Not at hgt
        change partPt P₀ Q₀ Z ⟨j.1 + 1, by omega⟩ < b' at hgt
        -- Then a' < partPt P₀ Q₀ Z ⟨j.1 + 1, _⟩ < b'!
        have hlt1 : a' < partPt P₀ Q₀ Z ⟨j.1 + 1, by omega⟩ := by
          by_contra hle; push Not at hle
          have hmem : (⟨j.1 + 1, by omega⟩ : Fin (A + 1)) ∈ T :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩
          have : j.1 + 1 ≤ j.1 := Fin.le_def.1 (Finset.le_max' T _ hmem)
          omega
        have hmemZ : partPt P₀ Q₀ Z ⟨j.1 + 1, by omega⟩ ∈ Z := by
          by_cases hlast : j.1 + 1 = A
          · have hQ : partPt P₀ Q₀ Z ⟨j.1 + 1, by omega⟩ = Q₀ := by
              have : (⟨j.1 + 1, by omega⟩ : Fin (A + 1)) = Fin.last A := Fin.ext hlast
              rw [this, partPt_last]
            rw [hQ] at hgt
            have hb_le : b' ≤ Q₀ := partPt_le hPQ hZ'_in _
            linarith
          · exact partPt_mid_mem P₀ Q₀ Z (by omega)
        exact partPt_free hZ'_in s' _ (hZ'_sub hmemZ) ⟨hlt1, hgt⟩
      obtain ⟨s, hs1, hs2⟩ := hex_s
      refine ((hZ_aff s).mono hs1 hs2).layer M fun u => ?_
      refine hZus_s u s a' b' hs1 hab'.le hs2 fun z hz hzab => ?_
      have hzZ' : z ∈ Z' := Finset.mem_union_right Z (Finset.mem_biUnion.2 ⟨u, Finset.mem_univ _,
        Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _, hz⟩⟩)
      exact partPt_free hZ'_in s' z hzZ' hzab
    -- Invariant at t + 1 when Z'.card + 1 = widthThreeB w k (t + 1)
    refine ⟨Z', hZ'_in, hZ'_le, hZ'_aff, fun hEq' => ?_⟩
    -- First deduce A = B (since A < B gave Z'.card + 1 < widthThreeB w k (t + 1)!)
    have hAB : A = B := by
      by_contra hne
      have hAlt : A ≤ B - 1 := by omega
      have hu_sum : (Finset.univ.biUnion Zu).card ≤ w (k + t + 1) * A := by
        calc _ ≤ ∑ u : Fin (w (k + t + 1)), (Zu u).card := Finset.card_biUnion_le
          _ ≤ ∑ _u : Fin (w (k + t + 1)), A := Finset.sum_le_sum fun u _ => hZu_le_A u
          _ = w (k + t + 1) * A := by simp
      have hunion_le : Z'.card ≤ Z.card + (Finset.univ.biUnion Zu).card := Finset.card_union_le _ _
      change Z'.card + 1 = 1 + (B - 1) * (w (k + t + 1) + 1) at hEq'
      have h1 : A * (w (k + t + 1) + 1) ≤ (B - 1) * (w (k + t + 1) + 1) :=
        Nat.mul_le_mul_right _ hAlt
      have h2 : A * (w (k + t + 1) + 1) = A + w (k + t + 1) * A := by ring
      omega
    obtain ⟨G, hG⟩ := hZ_inv hAB
    -- Every row u MUST have (Zu u).card = B - 1 (exact equality in the sum!), so it crosses on all s ≠ s₀!
    have hZu_eq : ∀ u : Fin (w (k + t + 1)), (Zu u).card = B - 1 := by
      intro u
      have hle_all : ∀ u', (Zu u').card ≤ B - 1 := hZu_le_Bm1 hAB
      by_contra hne
      have hlt : (Zu u).card < B - 1 := lt_of_le_of_ne (hle_all u) hne
      have hsum_lt : ∑ u' : Fin (w (k + t + 1)), (Zu u').card < w (k + t + 1) * (B - 1) := by
        have hEq_mul : w (k + t + 1) * (B - 1) = ∑ _u' : Fin (w (k + t + 1)), (B - 1) := by simp
        rw [hEq_mul]
        exact Finset.sum_lt_sum (fun u' _ => hle_all u') ⟨u, Finset.mem_univ _, hlt⟩
      have hu_sum : (Finset.univ.biUnion Zu).card ≤ ∑ u' : Fin (w (k + t + 1)), (Zu u').card :=
        Finset.card_biUnion_le
      have hunion_le : Z'.card ≤ Z.card + (Finset.univ.biUnion Zu).card := Finset.card_union_le _ _
      change Z'.card + 1 = 1 + (B - 1) * (w (k + t + 1) + 1) at hEq'
      have h2 : (B - 1) * (w (k + t + 1) + 1) = B - 1 + w (k + t + 1) * (B - 1) := by ring
      omega
    -- For each row u, get its unique skipped interval s₀ and apply same_end_sign_of_one_skip!
    have hrow_sign : ∀ u : Fin (w (k + t + 1)),
        let g := fun x => M u ⬝ᵥ hiddenFrom w W k t (layer (W q) (h₀ x))
        ((∀ x ∈ Icc P₀ (partPt P₀ Q₀ Z' ⟨1, by omega⟩), 0 ≤ g x) ∧
         (∀ x ∈ Icc (partPt P₀ Q₀ Z' ⟨Z'.card, by omega⟩) Q₀, 0 ≤ g x)) ∨
        ((∀ x ∈ Icc P₀ (partPt P₀ Q₀ Z' ⟨1, by omega⟩), g x ≤ 0) ∧
         (∀ x ∈ Icc (partPt P₀ Q₀ Z' ⟨Z'.card, by omega⟩) Q₀, g x ≤ 0)) := by
      intro u
      obtain ⟨s₀, hs₀⟩ := hII hAB u
      -- Every s ≠ s₀ must have (Zus u s).card = 1, hence g crosses strictly on s!
      have hcross_all : ∀ s : Fin A, s ≠ s₀ →
          (M u ⬝ᵥ hiddenFrom w W k t (layer (W q) (h₀ (partPt P₀ Q₀ Z s.castSucc)))) *
          (M u ⬝ᵥ hiddenFrom w W k t (layer (W q) (h₀ (partPt P₀ Q₀ Z s.succ)))) < 0 := by
        intro s hss₀
        by_contra hnn; push Not at hnn
        have h0s : Zus u s = ∅ := hZus_0 u s hnn
        have h0s₀ : Zus u s₀ = ∅ := hZus_0 u s₀ hs₀
        have hsub_er : Zu u ⊆ ((Finset.univ.erase s₀).erase s).biUnion (Zus u) := by
          intro z hz; obtain ⟨s', _, hzs'⟩ := Finset.mem_biUnion.1 hz
          refine Finset.mem_biUnion.2 ⟨s', Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩, hzs'⟩
          · rintro rfl; rw [h0s] at hzs'; simp at hzs'
          · rintro rfl; rw [h0s₀] at hzs'; simp at hzs'
        have hle : (Zu u).card ≤ A - 2 := by
          calc (Zu u).card ≤ (((Finset.univ.erase s₀).erase s).biUnion (Zus u)).card := Finset.card_le_card hsub_er
            _ ≤ ∑ s' ∈ (Finset.univ.erase s₀).erase s, (Zus u s').card := Finset.card_biUnion_le
            _ ≤ ∑ _s' ∈ (Finset.univ.erase s₀).erase s, 1 := Finset.sum_le_sum fun s' _ => hZus_c u s'
            _ = ((Finset.univ.erase s₀).erase s).card := by simp
            _ = A - 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hss₀, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              omega
        have hB3 := widthThreeB_ge3 w k t
        have := hZu_eq u
        omega
      -- Transport τ to Fin (B + 1) via finCongr hAB
      let eB : Fin B ≃ Fin A := finCongr hAB.symm
      let eB1 : Fin (B + 1) ≃ Fin (A + 1) := finCongr (by omega)
      let τB : Fin (B + 1) → ℝ := fun j => partPt P₀ Q₀ Z (eB1 j)
      have hτB_mono : StrictMono τB := fun i j hij => hτ_mono (Fin.mk_lt_mk.2 hij)
      have hEnds := partPt_mono_ends hPQ hZ'_sub hZ'_in
      have hμ1_lt : τB 0 < partPt P₀ Q₀ Z' ⟨1, by omega⟩ := by
        have h0 : τB 0 = P₀ := partPt_zero P₀ Q₀ Z
        rw [h0, ← partPt_zero P₀ Q₀ Z']
        exact hτ'_mono (Fin.lt_def.2 (show 0 < 1 by omega))
      have hμ2_lt : partPt P₀ Q₀ Z' ⟨Z'.card, by omega⟩ < τB (Fin.last B) := by
        have hL : τB (Fin.last B) = Q₀ := by
          have : eB1 (Fin.last B) = Fin.last A := Fin.ext (by simp [eB1, hAB])
          dsimp [τB]; rw [this, partPt_last]
        have h := hτ'_mono (show (⟨Z'.card, by omega⟩ : Fin (Z'.card + 2)) < Fin.last _ from
          Fin.lt_def.2 (show Z'.card < Z'.card + 1 by omega))
        rw [partPt_last] at h
        rw [hL]; exact h
      have hτ01 : partPt P₀ Q₀ Z 0 < partPt P₀ Q₀ Z ⟨1, by omega⟩ :=
        hτ_mono (Fin.lt_def.2 (show 0 < 1 by omega))
      have hτL1 : partPt P₀ Q₀ Z ⟨Z.card, by omega⟩ < partPt P₀ Q₀ Z (Fin.last A) :=
        hτ_mono (Fin.lt_def.2 (show Z.card < A by omega))
      have hA3 : 3 ≤ A := by rw [hAB]; exact widthThreeB_ge3 w k t
      have hcut : ∀ (s : Fin A) (z : ℝ), z ∈ Zus u s → z ∈ Z' := fun s z hz =>
        Finset.mem_union_right Z (Finset.mem_biUnion.2 ⟨u, Finset.mem_univ _,
          Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _, hz⟩⟩)
      have hfree1 : ∀ z, τB 0 < z → z < partPt P₀ Q₀ Z' ⟨1, by omega⟩ →
          M u ⬝ᵥ hiddenFrom w W k t (layer (W q) (h₀ z)) ≠ 0 := by
        refine no_zero_on_refined hτ01 ((hZ_aff ⟨0, by omega⟩).dot (M u)) le_rfl hEnds.1
          (hZus_m u ⟨0, by omega⟩) (hZus_s u ⟨0, by omega⟩ _ _ le_rfl hτ01.le le_rfl)
          (fun z hz hzab => partPt_free hZ'_in ⟨0, by omega⟩ z (hcut _ z hz)
            ⟨(partPt_zero P₀ Q₀ Z').trans_lt ((partPt_zero P₀ Q₀ Z).symm.trans_lt hzab.1),
              hzab.2⟩) ?_
        by_cases h0s0 : (⟨0, by omega⟩ : Fin A) = s₀
        · have h1ne : (⟨1, by omega⟩ : Fin A) ≠ s₀ := by
            rw [← h0s0]; exact fun h => absurd (Fin.mk.inj h) (by omega)
          rw [← h0s0] at hs₀
          exact Or.inl ⟨hs₀, Or.inr (left_ne_zero_of_mul (hcross_all ⟨1, by omega⟩ h1ne).ne)⟩
        · exact Or.inr (hcross_all ⟨0, by omega⟩ h0s0)
      have hfree2 : ∀ z, partPt P₀ Q₀ Z' ⟨Z'.card, by omega⟩ < z → z < τB (Fin.last B) →
          M u ⬝ᵥ hiddenFrom w W k t (layer (W q) (h₀ z)) ≠ 0 := by
        have hτL : τB (Fin.last B) = partPt P₀ Q₀ Z (Fin.last A) := by
          have : eB1 (Fin.last B) = Fin.last A := Fin.ext (by simp [eB1, hAB])
          dsimp only [τB]; rw [this]
        refine no_zero_on_refined hτL1 ((hZ_aff ⟨Z.card, by omega⟩).dot (M u)) hEnds.2 hτL.le
          (hZus_m u ⟨Z.card, by omega⟩) (hZus_s u ⟨Z.card, by omega⟩ _ _ le_rfl hτL1.le le_rfl)
          (fun z hz hzab => partPt_free hZ'_in ⟨Z'.card, by omega⟩ z (hcut _ z hz)
            ⟨hzab.1, (hzab.2.trans_eq (hτL.trans (partPt_last P₀ Q₀ Z))).trans_eq
              (partPt_last P₀ Q₀ Z').symm⟩) ?_
        by_cases hLs0 : (⟨Z.card, by omega⟩ : Fin A) = s₀
        · have hprev_ne : (⟨Z.card - 1, by omega⟩ : Fin A) ≠ s₀ := by
            rw [← hLs0]; exact fun h => absurd (Fin.mk.inj h) (by omega)
          have hcp := hcross_all ⟨Z.card - 1, by omega⟩ hprev_ne
          have hsucc_eq : (⟨Z.card - 1, by omega⟩ : Fin A).succ = ⟨Z.card, by omega⟩ :=
            Fin.ext (show Z.card - 1 + 1 = Z.card by omega)
          rw [hsucc_eq] at hcp
          rw [← hLs0] at hs₀
          exact Or.inl ⟨hs₀, Or.inl (right_ne_zero_of_mul hcp.ne)⟩
        · exact Or.inr (hcross_all ⟨Z.card, by omega⟩ hLs0)
      have hres := same_end_sign_of_one_skip (widthThreeB_ge3 w k t) (widthThreeB_odd w k t)
        hτB_mono (fun s => (hZ_aff (eB s)).dot (M u))
        (eB.symm s₀)
        (fun s hs => by
          have hne : eB s ≠ s₀ := fun h => hs (by rw [← h, Equiv.symm_apply_apply])
          simpa [τB, eB1, eB] using hcross_all (eB s) hne)
        (by simpa [τB, eB1, eB] using hs₀)
        ⟨hμ1_lt, by simpa [τB, eB1] using hEnds.1⟩
        ⟨by
          have h1 : eB1 ⟨B - 1, by omega⟩ = ⟨Z.card, by omega⟩ := Fin.ext (by simp [eB1]; omega)
          dsimp [τB]; rw [h1]; exact hEnds.2, hμ2_lt⟩
        hfree1 hfree2
      have hτB0 : τB 0 = P₀ := partPt_zero P₀ Q₀ Z
      have hτBL : τB (Fin.last B) = Q₀ := by
        have : eB1 (Fin.last B) = Fin.last A := Fin.ext (by simp [eB1, hAB])
        dsimp [τB]; rw [this, partPt_last]
      rwa [hτB0, hτBL] at hres
    -- Build the diagonal 0-1 matrix D and compose G' = D * M * G!
    let diag : Fin (w (k + t + 1)) → ℝ := fun u =>
      if (∀ x ∈ Icc P₀ (partPt P₀ Q₀ Z' ⟨1, by omega⟩),
          0 ≤ M u ⬝ᵥ hiddenFrom w W k t (layer (W q) (h₀ x))) ∧
         (∀ x ∈ Icc (partPt P₀ Q₀ Z' ⟨Z'.card, by omega⟩) Q₀,
          0 ≤ M u ⬝ᵥ hiddenFrom w W k t (layer (W q) (h₀ x))) then 1 else 0
    refine ⟨Matrix.diagonal diag * M * G, fun x hxEnd => ?_⟩
    have hEnds := partPt_mono_ends hPQ hZ'_sub hZ'_in
    have hxEndZ : x ∈ Icc P₀ (partPt P₀ Q₀ Z ⟨1, by omega⟩) ∨
        x ∈ Icc (partPt P₀ Q₀ Z ⟨Z.card, by omega⟩) Q₀ := by
      rcases hxEnd with h1 | h2
      · exact Or.inl ⟨h1.1, h1.2.trans hEnds.1⟩
      · exact Or.inr ⟨hEnds.2.trans h2.1, h2.2⟩
    funext u
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hG x hxEndZ, Matrix.mulVec_diagonal]
    change max 0 (M u ⬝ᵥ hiddenFrom w W k t (layer (W q) (h₀ x))) =
      diag u * (M u ⬝ᵥ hiddenFrom w W k t (layer (W q) (h₀ x)))
    dsimp only [diag]
    split_ifs with hpos
    · rw [one_mul]; refine max_eq_right ?_
      rcases hxEnd with h1 | h2
      · exact hpos.1 x h1
      · exact hpos.2 x h2
    · rw [zero_mul]; refine max_eq_left ?_
      have hneg := (hrow_sign u).resolve_left hpos
      rcases hxEnd with h1 | h2
      · exact hneg.1 x h1
      · exact hneg.2 x h2

/-- Proposition 3.3(4) on one arc, with the dead outer piece added. -/
theorem UB_layer_width_three (w : ℕ → ℕ) (W : Weights w) (q r : ℕ) (h3 : w (q + 1) = 3)
    (c : Fin (w (q + 1 + r)) → ℝ) :
    UB (fun x => tailFrom w W (q + 1) r c (layer (W q) x))
      (2 * (1 + ∏ i ∈ Finset.Ico (q + 1) (q + 1 + r), (w (i + 1) + 1))) := by
  classical
  intro h₀ a b hab H
  rcases hab.eq_or_lt with rfl | hlt
  · exact Few.mono (N := 1)
      (Few.of_affine (a := 0) (b := 0) fun x hx => absurd (hx.1.trans hx.2) (lt_irrefl a))
      (by omega)
  let e3 : Fin (w (q + 1)) ≃ Fin 3 := finCongr h3
  choose Zi hZ1 hZ2 hZ3 hZ4 using fun i : Fin 3 => (H.dot (W q (e3.symm i))).exists_zero hab
  let Z₀ : Finset ℝ := Finset.univ.biUnion Zi
  have hZ₀_in : ∀ z ∈ Z₀, z ∈ Ioo a b := fun z hz => by
    obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.1 hz; exact (hZ3 i z hzi).1
  have hZ₀_card : Z₀.card ≤ 3 := by
    calc Z₀.card ≤ ∑ i : Fin 3, (Zi i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 3, 1 := Finset.sum_le_sum fun i _ => hZ1 i
      _ = 3 := by simp
  have haff_on_free : ∀ u v, a ≤ u → u ≤ v → v ≤ b → (∀ z ∈ Z₀, ¬ (u < z ∧ z < v)) →
      AffOn (fun x => layer (W q) (h₀ x)) u v := fun u v hu huv hv hfree =>
    (H.mono hu hv).layer (W q) fun j => by
      have h := hZ4 (e3 j) u v hu huv hv fun z hz =>
        hfree z (Finset.mem_biUnion.2 ⟨e3 j, Finset.mem_univ _, hz⟩)
      simpa [e3] using h
  -- Helper: from width_three_live_bound on [P₀, Q₀] get Few ... P₀ Q₀ (widthThreeB w (q+1) r)
  have hlive_few : ∀ P₀ Q₀, a ≤ P₀ → P₀ < Q₀ → Q₀ ≤ b → ∀ Zl : Finset ℝ,
      Zl.card ≤ 2 → (∀ z ∈ Zl, z ∈ Ioo P₀ Q₀) →
      (∀ s : Fin (Zl.card + 1),
        AffOn (fun x => layer (W q) (h₀ x)) (partPt P₀ Q₀ Zl s.castSucc) (partPt P₀ Q₀ Zl s.succ)) →
      Few (fun x => tailFrom w W (q + 1) r c (layer (W q) (h₀ x))) P₀ Q₀ (widthThreeB w (q + 1) r) := by
    intro P₀ Q₀ hPa hPQ hQb Zl hZlc hZlin hZlaff
    obtain ⟨Z, hZin, hZle, hZaff, _⟩ := width_three_live_bound w W q h3 hab H hPa hPQ hQb Zl hZlc hZlin hZlaff r
    have hZcc : ∀ z ∈ Z, z ∈ Icc P₀ Q₀ := fun z hz => ⟨(hZin z hz).1.le, (hZin z hz).2.le⟩
    have key := partition_bound (R := Few fun x => tailFrom w W (q + 1) r c (layer (W q) (h₀ x)))
      (fun _ _ _ _ _ _ _ => Few.join) (N := 1) Z P₀ Q₀ hPQ.le hZcc
      (fun u v hu huv hv hfree => by
        -- [u, v] lies inside some sub-interval of Z, hence hiddenFrom r is AffOn [u, v]
        rcases huv.eq_or_lt with rfl | huvlt
        · exact Few.of_affine (a := 0) (b := 0) fun x hx => absurd (hx.1.trans hx.2) (lt_irrefl u)
        have hτ := partPt_strictMono hPQ hZin
        let T := Finset.univ.filter fun j : Fin (Z.card + 2) => partPt P₀ Q₀ Z j ≤ u
        have hTne : T.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [partPt_zero]; exact hu⟩⟩
        let j := T.max' hTne
        have hjle : partPt P₀ Q₀ Z j ≤ u := (Finset.mem_filter.1 (Finset.max'_mem T hTne)).2
        have hjlt : j.1 < Z.card + 1 := by
          by_contra hge
          have hjeq : j = Fin.last (Z.card + 1) := Fin.ext (show j.1 = Z.card + 1 by have := j.2; omega)
          rw [hjeq, partPt_last] at hjle; linarith
        have hvle : v ≤ partPt P₀ Q₀ Z ⟨j.1 + 1, by omega⟩ := by
          by_contra hgt; push Not at hgt
          have hult : u < partPt P₀ Q₀ Z ⟨j.1 + 1, by omega⟩ := by
            by_contra hle; push Not at hle
            have : j.1 + 1 ≤ j.1 := Fin.le_def.1 (Finset.le_max' T ⟨j.1 + 1, by omega⟩
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩))
            omega
          by_cases hlast : j.1 + 1 = Z.card + 1
          · have hQ : partPt P₀ Q₀ Z ⟨j.1 + 1, by omega⟩ = Q₀ := by
              have : (⟨j.1 + 1, by omega⟩ : Fin (Z.card + 2)) = Fin.last (Z.card + 1) := Fin.ext hlast
              rw [this, partPt_last]
            rw [hQ] at hgt; linarith
          · have hmemZ : partPt P₀ Q₀ Z ⟨j.1 + 1, by omega⟩ ∈ Z :=
              partPt_mid_mem P₀ Q₀ Z (by omega)
            exact hfree _ hmemZ ⟨hult, hgt⟩
        have haff_uv : AffOn (fun x => hiddenFrom w W (q + 1) r (layer (W q) (h₀ x))) u v :=
          (hZaff ⟨j.1, hjlt⟩).mono hjle hvle
        obtain ⟨p1, q1, hpq1⟩ := haff_uv.dot c
        exact Few.of_affine fun x hx => by
          have := hpq1 x ⟨hx.1.le, hx.2.le⟩
          simpa [tailFrom, dotProduct] using this)
    exact key.mono (by rw [mul_one]; exact hZle)
  have hB_eq := widthThreeB_eq w (q + 1) r
  by_cases hcard3 : Z₀.card ≤ 2
  · have hlive := hlive_few a b le_rfl hlt le_rfl Z₀ hcard3 hZ₀_in fun s =>
      haff_on_free _ _ (partPt_ge hlt hZ₀_in _)
        (partPt_strictMono hlt hZ₀_in s.castSucc_lt_succ).le
        (partPt_le hlt hZ₀_in _)
        (partPt_free hZ₀_in s)
    exact hlive.mono (by rw [hB_eq]; omega)
  · -- Z₀.card = 3: all three rows change sign strictly on [a, b], so one outer sub-interval is dead!
    have hZ₀3 : Z₀.card = 3 := by omega
    have hZicard : ∀ i : Fin 3, (Zi i).card = 1 := by
      intro i
      by_contra hne
      have h0 : (Zi i).card = 0 := by have := hZ1 i; omega
      have hle2 : Z₀.card ≤ 2 := by
        calc Z₀.card ≤ ∑ j : Fin 3, (Zi j).card := Finset.card_biUnion_le
          _ = (Zi i).card + ∑ j ∈ Finset.univ.erase i, (Zi j).card := (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
          _ ≤ 0 + ∑ _j ∈ Finset.univ.erase i, 1 := Nat.add_le_add (by omega) (Finset.sum_le_sum fun j _ => hZ1 j)
          _ = 2 := by simp
      omega
    -- Every row i has L_i a * L_i b < 0!
    have hcross_i : ∀ i : Fin 3, (W q (e3.symm i) ⬝ᵥ h₀ a) * (W q (e3.symm i) ⬝ᵥ h₀ b) < 0 := by
      intro i
      by_contra hnn; push Not at hnn
      have hcard1 := hZicard i
      rw [hZ2 i hnn] at hcard1
      simp at hcard1
    let posA := Finset.univ.filter fun i : Fin 3 => 0 < W q (e3.symm i) ⬝ᵥ h₀ a
    let posB := Finset.univ.filter fun i : Fin 3 => 0 < W q (e3.symm i) ⬝ᵥ h₀ b
    have hdisj : Disjoint posA posB := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      have hA := (Finset.mem_filter.1 hiA).2
      have hB := (Finset.mem_filter.1 hiB).2
      linarith [hcross_i i, mul_pos hA hB]
    have hunion : posA ∪ posB = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        posA, posB]
      rcases mul_neg_iff.1 (hcross_i i) with ⟨hA, _⟩ | ⟨_, hB⟩
      · exact Or.inl hA
      · exact Or.inr hB
    have hcard_sum : posA.card + posB.card = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hτ₀ := partPt_strictMono hlt hZ₀_in
    -- Helper: dead outer interval [u, v] with at most one row > 0 at endpoint `e_pt ∈ {u, v}` gives Few ... u v 1
    have hdead_few : ∀ (u v e_pt : ℝ) (posSet : Finset (Fin 3)),
        a ≤ u → u < v → v ≤ b → e_pt ∈ Icc u v →
        (∀ z ∈ Z₀, ¬ (u < z ∧ z < v)) →
        posSet.card ≤ 1 →
        (∀ i : Fin 3, i ∉ posSet → W q (e3.symm i) ⬝ᵥ h₀ e_pt < 0) →
        Few (fun x => tailFrom w W (q + 1) r c (layer (W q) (h₀ x))) u v 1 := by
      intro u v e_pt posSet hau huv hvb heIcc hfree hpc hneg_e
      have hzero_not_pos : ∀ i : Fin 3, i ∉ posSet → ∀ x ∈ Icc u v,
          layer (W q) (h₀ x) (e3.symm i) = 0 := by
        intro i hi x hx
        have hsign := hZ4 i u v hau huv.le hvb fun z hz =>
          hfree z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩)
        have hle0 : W q (e3.symm i) ⬝ᵥ h₀ x ≤ 0 := by
          rcases hsign with hpos | hneg
          · linarith [hpos e_pt heIcc, hneg_e i hi]
          · exact hneg x hx
        simp only [layer, Matrix.mulVec, max_eq_left hle0]
      have haff_uv := haff_on_free u v hau huv.le hvb hfree
      refine Few.of_single_coord_homog (fun _ v hc' => tailFrom_homog w W (q + 1) r c hc' v) haff_uv ?_
      rcases Nat.eq_zero_or_pos posSet.card with hc0 | hcpos
      · left
        have hemp : posSet = ∅ := Finset.card_eq_zero.1 hc0
        intro x hx; funext j
        have hj := hzero_not_pos (e3 j) (by simp [hemp]) x hx
        simpa [e3] using hj
      · right
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 hcpos
        refine ⟨e3.symm i₀, fun x _ => le_max_left _ _, fun x hx j hjne => ?_⟩
        have hnot : e3 j ∉ posSet := by
          intro hmem
          have hsub : ({i₀, e3 j} : Finset (Fin 3)) ⊆ posSet := by
            intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> assumption
          have hne : i₀ ≠ e3 j := fun h => hjne (by rw [h, e3.symm_apply_apply])
          have h2 : 2 ≤ posSet.card := by
            calc 2 = ({i₀, e3 j} : Finset (Fin 3)).card := by
                  rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
              _ ≤ posSet.card := Finset.card_le_card hsub
          omega
        simpa [e3] using hzero_not_pos (e3 j) hnot x hx
    rcases le_or_gt posA.card 1 with hA1 | hA2
    · -- Leftmost sub-interval [a, p₁] is dead; live interval is [p₁, b] with Zl = Z₀.erase p₁
      let p₁ := partPt a b Z₀ ⟨1, by omega⟩
      have hp₁_mem : p₁ ∈ Z₀ := by
        exact partPt_mid_mem a b Z₀ (i := 0) (by omega)
      have hp₁_Ioo : p₁ ∈ Ioo a b := hZ₀_in p₁ hp₁_mem
      have hdead := hdead_few a p₁ a posA le_rfl hp₁_Ioo.1 hp₁_Ioo.2.le ⟨le_rfl, hp₁_Ioo.1.le⟩
        (by
          have h0 := partPt_free hZ₀_in 0
          simpa [partPt_zero, p₁] using h0)
        hA1 (fun i hi => by
          have hna : ¬ (0 < W q (e3.symm i) ⬝ᵥ h₀ a) := fun h =>
            hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          rcases mul_neg_iff.1 (hcross_i i) with ⟨hpos, _⟩ | ⟨hneg, _⟩
          · exact absurd hpos hna
          · exact hneg)
      let Zl := Z₀.erase p₁
      have hZl_card : Zl.card ≤ 2 := by
        have : Zl.card = Z₀.card - 1 := Finset.card_erase_of_mem hp₁_mem
        omega
      have hZl_in : ∀ z ∈ Zl, z ∈ Ioo p₁ b := by
        intro z hz
        have hz_ne : z ≠ p₁ := (Finset.mem_erase.1 hz).1
        have hz_mem : z ∈ Z₀ := (Finset.mem_erase.1 hz).2
        have hp₁_le : p₁ ≤ z := by
          obtain ⟨j, hj, hjz⟩ := exists_partPt_eq a b hz_mem
          rw [← hjz]
          exact hτ₀.monotone (show (⟨1, by omega⟩ : Fin (Z₀.card + 2)) ≤ ⟨j + 1, by omega⟩ from
            Fin.le_def.2 (show 1 ≤ j + 1 by omega))
        exact ⟨lt_of_le_of_ne hp₁_le hz_ne.symm, (hZ₀_in z hz_mem).2⟩
      have hlive := hlive_few p₁ b hp₁_Ioo.1.le hp₁_Ioo.2 le_rfl Zl hZl_card hZl_in fun s => by
        have hτl := partPt_strictMono hp₁_Ioo.2 hZl_in
        refine haff_on_free _ _
          (hp₁_Ioo.1.le.trans (partPt_ge hp₁_Ioo.2 hZl_in _))
          (hτl s.castSucc_lt_succ).le
          (partPt_le hp₁_Ioo.2 hZl_in _) ?_
        intro z hz ⟨h1, h2⟩
        by_cases hzp : z = p₁
        · subst hzp
          have : p₁ ≤ partPt p₁ b Zl s.castSucc := partPt_ge hp₁_Ioo.2 hZl_in _
          linarith
        · exact partPt_free hZl_in s z (Finset.mem_erase.2 ⟨hzp, hz⟩) ⟨h1, h2⟩
      exact (hdead.join hlive).mono (by rw [hB_eq]; omega)
    · -- Rightmost sub-interval [p₃, b] is dead; live interval is [a, p₃] with Zl = Z₀.erase p₃
      have hB1 : posB.card ≤ 1 := by omega
      let p₃ := partPt a b Z₀ ⟨3, by omega⟩
      have hp₃_mem : p₃ ∈ Z₀ := by
        exact partPt_mid_mem a b Z₀ (i := 2) (by omega)
      have hp₃_Ioo : p₃ ∈ Ioo a b := hZ₀_in p₃ hp₃_mem
      have hdead := hdead_few p₃ b b posB hp₃_Ioo.1.le hp₃_Ioo.2 le_rfl ⟨hp₃_Ioo.2.le, le_rfl⟩
        (by
          have hlast := partPt_free hZ₀_in ⟨3, by omega⟩
          have hs3 : (⟨3, by omega⟩ : Fin (Z₀.card + 1)).succ = Fin.last (Z₀.card + 1) :=
            Fin.ext (by simp; omega)
          rw [hs3, partPt_last] at hlast
          exact hlast)
        hB1 (fun i hi => by
          have hnb : ¬ (0 < W q (e3.symm i) ⬝ᵥ h₀ b) := fun h =>
            hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          rcases mul_neg_iff.1 (hcross_i i) with ⟨_, hneg⟩ | ⟨_, hpos⟩
          · exact hneg
          · exact absurd hpos hnb)
      let Zl := Z₀.erase p₃
      have hZl_card : Zl.card ≤ 2 := by
        have : Zl.card = Z₀.card - 1 := Finset.card_erase_of_mem hp₃_mem
        omega
      have hZl_in : ∀ z ∈ Zl, z ∈ Ioo a p₃ := by
        intro z hz
        have hz_ne : z ≠ p₃ := (Finset.mem_erase.1 hz).1
        have hz_mem : z ∈ Z₀ := (Finset.mem_erase.1 hz).2
        have hle_p₃ : z ≤ p₃ := by
          obtain ⟨j, hj, hjz⟩ := exists_partPt_eq a b hz_mem
          rw [← hjz]
          exact hτ₀.monotone (show (⟨j + 1, by omega⟩ : Fin (Z₀.card + 2)) ≤ ⟨3, by omega⟩ from
            Fin.le_def.2 (show j + 1 ≤ 3 by omega))
        exact ⟨(hZ₀_in z hz_mem).1, lt_of_le_of_ne hle_p₃ hz_ne⟩
      have hlive := hlive_few a p₃ le_rfl hp₃_Ioo.1 hp₃_Ioo.2.le Zl hZl_card hZl_in fun s => by
        have hτl := partPt_strictMono hp₃_Ioo.1 hZl_in
        refine haff_on_free _ _
          (partPt_ge hp₃_Ioo.1 hZl_in _)
          (hτl s.castSucc_lt_succ).le
          ((partPt_le hp₃_Ioo.1 hZl_in _).trans hp₃_Ioo.2.le) ?_
        intro z hz ⟨h1, h2⟩
        by_cases hzp : z = p₃
        · subst hzp
          have : partPt a p₃ Zl s.succ ≤ p₃ := partPt_le hp₃_Ioo.1 hZl_in _
          linarith
        · exact partPt_free hZl_in s z (Finset.mem_erase.2 ⟨hzp, hz⟩) ⟨h1, h2⟩
      exact (hlive.join hdead).mono (by rw [hB_eq]; omega)

/-- Proposition 3.3(4). -/
theorem intermediate_width_three_ub (w : ℕ → ℕ) (d q : ℕ) (hq : q + 1 < d)
    (hw : ∀ j, j ≤ d → 0 < w j) (t s : Fin (w 0) → ℝ) (ht : StrictMono t) (h3 : w (q + 1) = 3)
    (W : Weights w) (c : Fin (w d) → ℝ) :
    sectors (net w t s W d c) ≤
      4 * w 0 * (∏ i ∈ Finset.range q, (w (i + 1) + 1)) *
        (1 + ∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1)) := by
  by_cases hw0 : w 0 = 1
  · have hA1 : (canonMatrix t s).rank ≤ 1 := by
      calc (canonMatrix t s).rank ≤ w 0 := by simpa using Matrix.rank_le_height (canonMatrix t s)
        _ = 1 := hw0
    rw [net_eq_generalNet]
    have hle := (generalNet_rank_le_one w d (canonMatrix t s) hA1 W c).2
    have hP1 : 1 ≤ ∏ i ∈ Finset.range q, (w (i + 1) + 1) := Finset.one_le_prod' fun _ _ => by omega
    have h0 : 1 ≤ w 0 := by omega
    have h1 : 4 * (1 * 1) * 1 ≤ 4 * (w 0 * ∏ i ∈ Finset.range q, (w (i + 1) + 1)) *
        (1 + ∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.mul_le_mul h0 hP1)) (by omega)
    rw [← mul_assoc 4 (w 0)] at h1
    omega
  have hw0_2 : 2 ≤ w 0 := by have := hw 0 (Nat.zero_le d); omega
  let r := d - (q + 1)
  have hdr : q + 1 + r = d := by omega
  let c' : Fin (w (q + 1 + r)) → ℝ := cast (by rw [hdr]) c
  have hlayer3 := UB_layer_width_three w W q r h3 c'
  rw [hdr] at hlayer3
  have hlifted := UB_lift_prefix w W q hlayer3
  have hrew_net : (fun x => tailFrom w W (q + 1) r c' (layer (W q) (hiddenLayer w W x q))) =
      readout w W d c := by
    funext x
    change tailFrom w W (q + 1) r c' (hiddenLayer w W x (q + 1)) = readout w W d c x
    exact tailFrom_hiddenLayer w W hdr (cast_heq _ c) x
  rw [hrew_net] at hlifted
  have hn0 : 0 < w 0 := by omega
  have hcov : unitCircle ⊆ (unitRay hn0 t '' (Finset.range (2 * w 0) : Set ℕ)) ∪
      ⋃ k ∈ Finset.range (2 * w 0), openArc (unitRay hn0 t k) (unitRay hn0 t (k + 1)) :=
    (unitCircle_eq_rays_union_arcs hw0_2 ht).subset
  have hb := breakPoints_bound_of_arcs (posHomog_net w t s W d c) (by omega)
    (unitRay hn0 t) (unitRay_add_two_n hn0 t)
    (fun k _ => det2_unitRay_pos hn0 ht (by omega) (by omega)) hcov
    (fun _ => (∏ i ∈ Finset.range q, (w (i + 1) + 1)) *
      (2 * (1 + ∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1))))
    (fun k _ => hlifted _ 0 1 zero_le_one (firstLayer_affOn_chord hw0_2 ht k))
  have hsum : ∑ _k ∈ Finset.range (2 * w 0),
      ((∏ i ∈ Finset.range q, (w (i + 1) + 1)) *
        (2 * (1 + ∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1)))) =
      4 * w 0 * (∏ i ∈ Finset.range q, (w (i + 1) + 1)) *
        (1 + ∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1)) := by simp; ring
  rw [hsum] at hb
  have hpos : 1 ≤ 4 * w 0 * (∏ i ∈ Finset.range q, (w (i + 1) + 1)) *
      (1 + ∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1)) := by
    have hP : 0 < ∏ i ∈ Finset.range q, (w (i + 1) + 1) := Finset.prod_pos fun _ _ => by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hn0) hP) (by omega)
  unfold sectors; omega

/-- Corollary 3.4: unconstrained saturation `(U)` implies `(W)`. -/
theorem necessity_U_imp_W (w : ℕ → ℕ) (d : ℕ) (hd : 1 ≤ d) (hw : ∀ j, j ≤ d → 0 < w j)
    (t s : Fin (w 0) → ℝ) (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (W : Weights w) (c : Fin (w d) → ℝ) (hsat : sectors (net w t s W d c) = fullBound w d) :
    Qualifies (hw 0 (Nat.zero_le d)) s ∧ (∀ i, 1 ≤ i → i < d → 4 ≤ w i) ∧ 2 ≤ w d := by
  have hq : Qualifies (hw 0 (Nat.zero_le d)) s :=
    qualifies_of_saturation w d hd hw t s ht hs W c hsat
  have hwd : 2 ≤ w d := by
    by_contra hlt
    have hw1 : w d = 1 := by have := hw d le_rfl; omega
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
    have hle := last_width_one_ub w e hw t s ht hw1 W c
    rw [hsat] at hle
    have hrel : 4 * (3 * w 0 * ∏ i ∈ Finset.range e, (w (i + 1) + 1)) =
        3 * fullBound w (e + 1) := by
      unfold fullBound; rw [Finset.prod_range_succ, hw1]; ring
    have hpos : 0 < fullBound w (e + 1) := by
      unfold fullBound
      have h0 : 0 < w 0 := hw 0 (Nat.zero_le _)
      have hP : 0 < ∏ i ∈ Finset.range (e + 1), (w (i + 1) + 1) :=
        Finset.prod_pos fun _ _ => by omega
      positivity
    omega
  refine ⟨hq, fun i hi1 hid => ?_, hwd⟩
  obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
  have hq_lt : q + 1 < d := hid
  have hsplit_fb : fullBound w d =
      2 * w 0 * (∏ r ∈ Finset.range q, (w (r + 1) + 1)) *
        ((w (q + 1) + 1) * ∏ r ∈ Finset.Ico (q + 1) d, (w (r + 1) + 1)) := by
    unfold fullBound
    have hprod : ∏ r ∈ Finset.range d, (w (r + 1) + 1) =
        (∏ r ∈ Finset.range q, (w (r + 1) + 1)) *
          ((w (q + 1) + 1) * ∏ r ∈ Finset.Ico (q + 1) d, (w (r + 1) + 1)) := by
      have h1 : ∏ r ∈ Finset.range d, (w (r + 1) + 1) =
          (∏ r ∈ Finset.range (q + 1), (w (r + 1) + 1)) *
            ∏ r ∈ Finset.Ico (q + 1) d, (w (r + 1) + 1) := by
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
          Finset.prod_Ico_consecutive _ (Nat.zero_le _) hq_lt.le]
      rw [h1, Finset.prod_range_succ]; ring
    rw [hprod]; ring
  have hApos : 1 ≤ w 0 * ∏ r ∈ Finset.range q, (w (r + 1) + 1) := by
    have h0 : 1 ≤ w 0 := hw 0 (Nat.zero_le d)
    have hP : 1 ≤ ∏ r ∈ Finset.range q, (w (r + 1) + 1) := Finset.one_le_prod' fun _ _ => by omega
    nlinarith
  have hPge2 : 2 ≤ ∏ r ∈ Finset.Ico (q + 1) d, (w (r + 1) + 1) := by
    have hmem : q + 1 ∈ Finset.Ico (q + 1) d := Finset.mem_Ico.2 ⟨le_rfl, hq_lt⟩
    have h1 : 2 ≤ w (q + 1 + 1) + 1 := by have := hw (q + 1 + 1) (by omega); omega
    exact h1.trans (Finset.single_le_prod' (f := fun r => w (r + 1) + 1)
      (fun _ _ => Nat.le_add_left 1 _) hmem)
  by_contra hlt
  have hwpos : 0 < w (q + 1) := hw (q + 1) (by omega)
  have hcases : w (q + 1) = 1 ∨ w (q + 1) = 2 ∨ w (q + 1) = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · have hub := intermediate_width_one_ub w d q hq_lt hw t s ht h1 W c
    rw [hsat, hsplit_fb, h1] at hub
    nlinarith
  · have hub := intermediate_width_two_ub w d q hq_lt hw t s ht h2 W c
    rw [hsat, hsplit_fb, h2] at hub
    nlinarith
  · have hub := intermediate_width_three_ub w d q hq_lt hw t s ht h3 W c
    rw [hsat, hsplit_fb, h3] at hub
    nlinarith

end PlanarReluRobustTiedSectorSaturation
