/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.AltCycle
public import PlanarReluRobustTiedSectorSaturation.Pieces

/-!
# Tail propagation and frozen-path witnesses for narrow-width attainment

Proves `tailSpec_exists`: given any starting layer `k < d`, widths `w (k + 1), …, w (d - 1) ≥ 4`,
final width `w d ≥ 2`, a margin `ξ_k > 0` and an input vector `v_k` with entries of both signs and
of absolute value at least `vmin_k > 0`, there exist rank-two center matrices
`W₀ j` (`k ≤ j < d`), readout `c₀`, and radius `ε > 0` such that for every ambient perturbation
within `ε`:
- for nonnegative `z ≠ 0` with `normCoord v_k z ≤ -ξ_k` or `ξ_k ≤ normCoord v_k z`, the readout agrees
  with fixed strictly positive linear functionals `Gneg`, `Gpos`;
- on any chord `[zA, zB]` between such vectors, from `normCoord ≤ -ξ_k` to `normCoord ≥ ξ_k`, the
  tail produces at least
  `(∏ i ∈ Finset.Ico k d, (w (i + 1) + 1)) - 1` distinct 1D breaks on `(0, 1)`, together with
  left and right frozen-path witnesses (`Gneg` and `Gpos` agree with the tail near `0` and `1`
  and turn strictly negative at an interior or opposite point of the chord).

This induction serves Section 6.3 (`intermediate_width_two`) and Section 6.4
(`intermediate_width_three`) at every position of the narrow layer.
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped BigOperators Topology
open Set

/-- What the narrow-width counts need from the tail of `r` layers above index `k`. On nonnegative
nonzero vectors the tail equals a linear functional `Gneg`, with positive value, where
`normCoord v_k` is at most `-ξ_k`, and another one, `Gpos`, with positive value, where it is at
least `ξ_k`. On every segment from the first region to the second the tail has at least
`∏ i ∈ Finset.Ico k (k + r), (w (i + 1) + 1) - 1` breaks, equals `Gneg` near the start and `Gpos`
near the end, and each of the two functionals is negative somewhere on the segment. -/
def TailHolds (w : ℕ → ℕ) (W : Weights w) (k r : ℕ) (c : Fin (w (k + r)) → ℝ)
    (v_k : Fin (w k) → ℝ) (ξ_k : ℝ) : Prop :=
  ∃ Gneg Gpos : (Fin (w k) → ℝ) →ₗ[ℝ] ℝ,
    (∀ z : Fin (w k) → ℝ, (∀ i, 0 ≤ z i) → z ≠ 0 → normCoord v_k z ≤ -ξ_k →
      tailFrom w W k r c z = Gneg z ∧ 0 < Gneg z) ∧
    (∀ z : Fin (w k) → ℝ, (∀ i, 0 ≤ z i) → z ≠ 0 → ξ_k ≤ normCoord v_k z →
      tailFrom w W k r c z = Gpos z ∧ 0 < Gpos z) ∧
    (∀ zA zB : Fin (w k) → ℝ, (∀ i, 0 ≤ zA i) → zA ≠ 0 → (∀ i, 0 ≤ zB i) → zB ≠ 0 →
      normCoord v_k zA ≤ -ξ_k → ξ_k ≤ normCoord v_k zB →
      (∏ i ∈ Finset.Ico k (k + r), (w (i + 1) + 1)) ≤
        (brk (fun t => tailFrom w W k r c ((1 - t) • zA + t • zB)) 0 1).ncard + 1 ∧
      (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        (∀ t ∈ Icc (0 : ℝ) δ,
          tailFrom w W k r c ((1 - t) • zA + t • zB) = Gneg ((1 - t) • zA + t • zB)) ∧
        ∃ t₁ ∈ Ioc (0 : ℝ) 1, Gneg ((1 - t₁) • zA + t₁ • zB) < 0) ∧
      (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        (∀ t ∈ Icc (1 - δ : ℝ) 1,
          tailFrom w W k r c ((1 - t) • zA + t • zB) = Gpos ((1 - t) • zA + t • zB)) ∧
        ∃ t₂ ∈ Ico (0 : ℝ) 1, Gpos ((1 - t₂) • zA + t₂ • zB) < 0))

/-- The base of the tail induction: one final layer near its centre. Only the last row is active on
the negative side and only the other rows on the positive side. -/
theorem tailHolds_base (w : ℕ → ℕ) (W : Weights w) (k : ℕ) (c : Fin (w (k + 1)) → ℝ)
    {v_k : Fin (w k) → ℝ} {vmin ξ ε : ℝ} (hm : 2 ≤ w (k + 1)) (hvmin : 0 < vmin)
    (hv : ∀ i, vmin ≤ |v_k i|) (hξ : 0 < ξ) (hε1 : ε ≤ vmin / 8) (hε2 : ε ≤ 1 / 2)
    (hW : ∀ a b, |W k a b - finalCenter v_k ξ a b| < ε)
    (hc : ∀ i, |c i - finalReadout (w (k + 1)) i| < ε) : TailHolds w W k 1 c v_k ξ := by
  have hlt : w (k + 1) - 1 < w (k + 1) := by omega
  let last : Fin (w (k + 1)) := ⟨w (k + 1) - 1, hlt⟩
  let S₁ : Finset (Fin (w (k + 1))) := {last}
  let S₂ : Finset (Fin (w (k + 1))) := Finset.univ.erase last
  have hne_last : ∀ i : Fin (w (k + 1)), i ≠ last → i.1 + 1 < w (k + 1) := fun i hi => by
    have h1 := i.2
    have h2 : i.1 ≠ w (k + 1) - 1 := fun h => hi (Fin.ext h)
    omega
  have hT : ∀ z, tailFrom w W k 1 c z = sumForm c (layer (W k) z) := fun _ => rfl
  have hpt := fun (z : Fin (w k) → ℝ) (hz : ∀ i, 0 ≤ z i) (hne : z ≠ 0) =>
    finalLayer_pointwise hm hvmin hv hξ hε1 hε2 hW hc hz hne
  have hS₁ : ∀ z, (∀ i, 0 ≤ z i) → z ≠ 0 → normCoord v_k z ≤ -ξ →
      (∀ i ∈ S₁, 0 < (W k).mulVec z i) ∧ ∀ i ∉ S₁, (W k).mulVec z i < 0 := fun z hz hne hx => by
    have h := (hpt z hz hne).2.2.2.1 hx
    refine ⟨fun i hi => ?_, fun i hi => h.2.1 i (hne_last i fun e => hi (Finset.mem_singleton.2 e))⟩
    rw [Finset.mem_singleton.1 hi]
    exact h.2.2.1
  have hS₂ : ∀ z, (∀ i, 0 ≤ z i) → z ≠ 0 → ξ ≤ normCoord v_k z →
      (∀ i ∈ S₂, 0 < (W k).mulVec z i) ∧ ∀ i ∉ S₂, (W k).mulVec z i < 0 := fun z hz hne hx => by
    have h := (hpt z hz hne).2.2.2.2 hx
    refine ⟨fun i hi => h.2.1 i (hne_last i (Finset.ne_of_mem_erase hi)), fun i hi => ?_⟩
    have hil : i = last := by
      by_contra e
      exact hi (Finset.mem_erase.2 ⟨e, Finset.mem_univ i⟩)
    rw [hil]
    exact h.2.2.1
  refine ⟨(sumForm c).comp (maskMap (W k) S₁), (sumForm c).comp (maskMap (W k) S₂), ?_, ?_, ?_⟩
  · intro z hz hne hx
    have hs := hS₁ z hz hne hx
    have hl := layer_eq_maskMap (fun i hi => (hs.1 i hi).le) fun i hi => (hs.2 i hi).le
    rw [hT, LinearMap.comp_apply, ← hl]
    exact ⟨rfl, ((hpt z hz hne).2.2.2.1 hx).2.2.2⟩
  · intro z hz hne hx
    have hs := hS₂ z hz hne hx
    have hl := layer_eq_maskMap (fun i hi => (hs.1 i hi).le) fun i hi => (hs.2 i hi).le
    rw [hT, LinearMap.comp_apply, ← hl]
    exact ⟨rfl, ((hpt z hz hne).2.2.2.2 hx).2.2.2⟩
  · intro zA zB hzA hneA hzB hneB hxA hxB
    have hA := hpt zA hzA hneA
    have hsA := hS₁ zA hzA hneA hxA
    have hsB := hS₂ zB hzB hneB hxB
    have e0 : (1 - (0 : ℝ)) • zA + (0 : ℝ) • zB = zA := by simp
    have e1 : (1 - (1 : ℝ)) • zA + (1 : ℝ) • zB = zB := by simp
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨lam, hlam_m, _, hlam_b⟩ :=
        finalLayer_arc_breaks hm hvmin hv hξ hε1 hε2 hW hc hzA hneA hzB hneB hxA hxB
      have hfin := (UB_tailFrom w W k 1 c _ 0 1 zero_le_one (affOn_segment zA zB 0 1)).1
      have hsub : Set.range lam ⊆ brk (fun t => tailFrom w W k 1 c ((1 - t) • zA + t • zB)) 0 1 := by
        rintro _ ⟨i, rfl⟩
        exact hlam_b i
      have hle := Set.ncard_le_ncard hsub hfin
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hlam_m.injective, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin] at hle
      rw [Finset.prod_eq_prod_Ico_succ_bot (Nat.lt_succ_self k), Finset.Ico_self,
        Finset.prod_empty, mul_one]
      omega
    · obtain ⟨δ, hδ, hnear⟩ := layer_segment_near (M := W k) (S := S₁) (x := zA) (y := zB) (t₀ := 0)
        (by rw [e0]; exact hsA.1) (by rw [e0]; exact hsA.2)
      refine ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, fun t ht => ?_,
        1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
      · rw [hT, LinearMap.comp_apply, hnear t]
        rw [sub_zero, abs_of_nonneg ht.1]
        linarith [ht.2, min_le_left (δ / 2) 1]
      · rw [e1, LinearMap.comp_apply, sumForm_maskMap, Finset.sum_singleton]
        refine mul_neg_of_pos_of_neg (by linarith [hA.2.1 last]) (hsB.2 last ?_)
        exact fun h => Finset.ne_of_mem_erase h rfl
    · obtain ⟨δ, hδ, hnear⟩ := layer_segment_near (M := W k) (S := S₂) (x := zA) (y := zB) (t₀ := 1)
        (by rw [e1]; exact hsB.1) (by rw [e1]; exact hsB.2)
      refine ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, fun t ht => ?_,
        0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
      · rw [hT, LinearMap.comp_apply, hnear t]
        rw [abs_of_nonpos (by linarith [ht.2])]
        linarith [ht.1, min_le_left (δ / 2) 1]
      · rw [e0, LinearMap.comp_apply, sumForm_maskMap]
        refine Finset.sum_neg (fun i hi => mul_neg_of_pos_of_neg (by linarith [hA.2.1 i])
          (hsA.2 i fun h => Finset.ne_of_mem_erase hi (Finset.mem_singleton.1 h)))
          ⟨⟨0, by omega⟩, Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩⟩
        have h0 : 0 = w (k + 1) - 1 := congrArg Fin.val h
        omega

/-- The step of the tail induction: one more layer of width at least four in front of a good tail.
Its knots cut the segment into pieces with alternating margins, and the pieces glue. -/
theorem tailHolds_step (w : ℕ → ℕ) (W : Weights w) (k r : ℕ) {c : Fin (w (k + (r + 1))) → ℝ}
    {c' : Fin (w (k + 1 + r)) → ℝ} (hcc : HEq c c') {v_k : Fin (w k) → ℝ} {vmin ξ ε : ℝ}
    (hm : 4 ≤ w (k + 1)) (hvmin : 0 < vmin) (hv : ∀ i, vmin ≤ |v_k i|) (hξ : 0 < ξ)
    (hε : ε ≤ vmin / (4 * vL1 (altVec (w (k + 1)))))
    (hW : ∀ a b, |W k a b - stepCenter v_k (altVec (w (k + 1))) ξ a b| < ε)
    (hT : TailHolds w W (k + 1) r c' (altVec (w (k + 1))) (1 / (4 * (w (k + 1) : ℝ) ^ 2))) :
    TailHolds w W k (r + 1) c v_k ξ := by
  obtain ⟨Gn, Gp, hTn, hTp, hTa⟩ := hT
  have hts := tailFrom_succ_left w W k r c c' hcc
  let ξ' : ℝ := 1 / (4 * (w (k + 1) : ℝ) ^ 2)
  let G : ℕ → (Fin (w (k + 1)) → ℝ) →ₗ[ℝ] ℝ := fun s => if Even s then Gn else Gp
  have hG_even : ∀ s, Even s → G s = Gn := fun s hs => if_pos hs
  have hG_odd : ∀ s, ¬ Even s → G s = Gp := fun s hs => if_neg hs
  have hGval : ∀ (s : ℕ) (z : Fin (w (k + 1)) → ℝ), (∀ i, 0 ≤ z i) → z ≠ 0 →
      ξ' ≤ -((-1 : ℝ) ^ s) * normCoord (altVec (w (k + 1))) z →
      tailFrom w W (k + 1) r c' z = G s z ∧ 0 < G s z := fun s z hz hne hx => by
    by_cases hs : Even s
    · rw [hG_even s hs]
      rw [hs.neg_one_pow] at hx
      exact hTn z hz hne (by linarith)
    · rw [hG_odd s hs]
      rw [(Nat.not_even_iff_odd.1 hs).neg_one_pow] at hx
      exact hTp z hz hne (by linarith)
  let S₁ : Finset (Fin (w (k + 1))) := Finset.univ.filter fun i => hSign i.1 = -1
  let S₂ : Finset (Fin (w (k + 1))) := Finset.univ.filter fun i => hSign i.1 = 1
  have hsgn : ∀ n : ℕ, hSign n = 1 ∨ hSign n = -1 := fun n => by
    unfold hSign
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hS₁ : ∀ z, (∀ i : Fin (w (k + 1)), hSign i.1 * (W k).mulVec z i < 0) →
      (∀ i ∈ S₁, 0 < (W k).mulVec z i) ∧ ∀ i ∉ S₁, (W k).mulVec z i < 0 := fun z h => by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h1 := h i
      rw [(Finset.mem_filter.1 hi).2] at h1; linarith
    · have h1 := h i
      rw [(hsgn i.1).resolve_right fun e => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)] at h1
      linarith
  have hS₂ : ∀ z, (∀ i : Fin (w (k + 1)), 0 < hSign i.1 * (W k).mulVec z i) →
      (∀ i ∈ S₂, 0 < (W k).mulVec z i) ∧ ∀ i ∉ S₂, (W k).mulVec z i < 0 := fun z h => by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h1 := h i
      rw [(Finset.mem_filter.1 hi).2] at h1; linarith
    · have h1 := h i
      rw [(hsgn i.1).resolve_left fun e => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)] at h1
      linarith
  have hpt := fun (z : Fin (w k) → ℝ) (hz : ∀ i, 0 ≤ z i) (hne : z ≠ 0) =>
    stepMargin_pointwise hm hvmin hv (altVec_sign (w (k + 1))) hξ hε hW hz hne
  have hlast : ∀ x : ℝ, -((-1 : ℝ) ^ (w (k + 1) + 1)) * x = (-1 : ℝ) ^ w (k + 1) * x := fun x => by
    rw [pow_succ]; ring
  refine ⟨Gn.comp (maskMap (W k) S₁), (G (w (k + 1) + 1)).comp (maskMap (W k) S₂), ?_, ?_, ?_⟩
  · intro z hz hne hx
    have h := hpt z hz hne
    have hs := hS₁ z (h.2.2.2.1 hx).1
    have hl := layer_eq_maskMap (fun i hi => (hs.1 i hi).le) fun i hi => (hs.2 i hi).le
    rw [hts, LinearMap.comp_apply, ← hl]
    exact hTn _ h.2.2.1.2.1 h.2.2.1.1 (h.2.2.2.1 hx).2
  · intro z hz hne hx
    have h := hpt z hz hne
    have hs := hS₂ z (h.2.2.2.2.1 hx).1
    have hl := layer_eq_maskMap (fun i hi => (hs.1 i hi).le) fun i hi => (hs.2 i hi).le
    rw [hts, LinearMap.comp_apply, ← hl]
    refine hGval _ _ h.2.2.1.2.1 h.2.2.1.1 ?_
    rw [hlast]
    exact (h.2.2.2.2.1 hx).2
  · intro zA zB hzA hneA hzB hneB hxA hxB
    have hA := hpt zA hzA hneA
    have hB := hpt zB hzB hneB
    obtain ⟨lam, hlam_m, hlam_Ioo, hlam_z, hlam_ends, hlam_val⟩ :=
      stepMargin_arc hm hvmin hv (altVec_sign (w (k + 1))) hξ hε hW hzA hneA hzB hneB hxA hxB
    have e0 : (1 - (0 : ℝ)) • zA + (0 : ℝ) • zB = zA := by simp
    have e1 : (1 - (1 : ℝ)) • zA + (1 : ℝ) • zB = zB := by simp
    let τ : ℕ → ℝ := knotSeq lam
    let ch : ℝ → Fin (w k) → ℝ := fun t => (1 - t) • zA + t • zB
    let H : ℝ → Fin (w (k + 1)) → ℝ := fun t => layer (W k) (ch t)
    let F : ℝ → ℝ := fun t => tailFrom w W k (r + 1) c (ch t)
    have hF : ∀ t, F t = tailFrom w W (k + 1) r c' (H t) := fun t => hts (ch t)
    have hτ1 : τ (w (k + 1) + 1) = 1 := knotSeq_last lam
    have hH0 : H 0 = layer (W k) zA := congrArg (layer (W k)) e0
    have hH1 : H 1 = layer (W k) zB := congrArg (layer (W k)) e1
    -- the layer is affine between consecutive knots
    have haff : ∀ s ≤ w (k + 1), AffOn H (τ s) (τ (s + 1)) := fun s hs => by
      have hlt : τ s < τ (s + 1) := knotSeq_lt hlam_m hlam_Ioo hs
      refine (affOn_segment zA zB (τ s) (τ (s + 1))).layer (W k) fun i => ?_
      obtain ⟨Z, _, _, hZ, hsg⟩ :=
        ((affOn_segment zA zB (τ s) (τ (s + 1))).dot (W k i)).exists_zero hlt.le
      refine hsg _ _ le_rfl hlt.le le_rfl fun z hz _ => ?_
      obtain ⟨hzI, hz0⟩ := hZ z hz
      have hz01 : z ∈ Icc (0 : ℝ) 1 := ⟨(knotSeq_mem hlam_Ioo s).1.trans hzI.1.le,
        hzI.2.le.trans (knotSeq_mem hlam_Ioo (s + 1)).2⟩
      have hzl : z = lam i := (hlam_z i z hz01).1 hz0
      rw [hzl] at hzI
      exact knotSeq_free hlam_m hs i hzI
    -- the margins alternate from knot to knot
    have hnode : ∀ s ≤ w (k + 1) + 1, (∀ i, 0 ≤ H (τ s) i) ∧ H (τ s) ≠ 0 ∧
        ξ' ≤ -((-1 : ℝ) ^ s) * normCoord (altVec (w (k + 1))) (H (τ s)) := fun s hs => by
      rcases s with _ | j
      · change (∀ i, 0 ≤ H 0 i) ∧ H 0 ≠ 0 ∧ _ ≤ -((-1 : ℝ) ^ 0) * normCoord _ (H 0)
        rw [hH0, pow_zero]
        exact ⟨hA.2.2.1.2.1, hA.2.2.1.1, by linarith [(hA.2.2.2.1 hxA).2]⟩
      · by_cases hj : j < w (k + 1)
        · rw [show τ (j + 1) = lam ⟨j, hj⟩ from knotSeq_succ lam ⟨j, hj⟩]
          have h := hlam_val ⟨j, hj⟩
          refine ⟨h.2.1, h.1, ?_⟩
          rw [pow_succ, mul_neg_one, neg_neg]
          exact h.2.2
        · have hjm : j = w (k + 1) := by omega
          rw [hjm, hτ1, hH1, hlast]
          exact ⟨hB.2.2.1.2.1, hB.2.2.1.1, (hB.2.2.2.2.1 hxB).2⟩
    have hpiece : ∀ s ≤ w (k + 1), PieceGood F H (G s) (G (s + 1))
        (∏ i ∈ Finset.Ico (k + 1) (k + 1 + r), (w (i + 1) + 1)) (τ s) (τ (s + 1)) := fun s hs => by
      have hL := hnode s (by omega)
      have hR := hnode (s + 1) (by omega)
      have harc : ArcGood (tailFrom w W (k + 1) r c') (G s) (G (s + 1))
          (∏ i ∈ Finset.Ico (k + 1) (k + 1 + r), (w (i + 1) + 1)) (H (τ s)) (H (τ (s + 1))) := by
        by_cases hes : Even s
        · have hxL := hL.2.2
          have hxR := hR.2.2
          rw [hes.neg_one_pow] at hxL
          rw [hes.add_one.neg_one_pow] at hxR
          rw [hG_even s hes, hG_odd (s + 1) (Nat.not_even_iff_odd.2 hes.add_one)]
          exact hTa _ _ hL.1 hL.2.1 hR.1 hR.2.1 (by linarith) (by linarith)
        · have hos := Nat.not_even_iff_odd.1 hes
          have hxL := hL.2.2
          have hxR := hR.2.2
          rw [hos.neg_one_pow] at hxL
          rw [hos.add_one.neg_one_pow] at hxR
          rw [hG_odd s hes, hG_even (s + 1) hos.add_one]
          exact ArcGood.symm
            (hTa _ _ hR.1 hR.2.1 hL.1 hL.2.1 (by linarith) (by linarith))
      exact harc.piece
        (UB_tailFrom w W (k + 1) r c' _ 0 1 zero_le_one (affOn_segment _ _ 0 1)).1
        (knotSeq_lt hlam_m hlam_Ioo hs) (haff s hs) fun t _ => hF t
    have hall := PieceGood.chain (w (k + 1)) hpiece fun s hs => by
      have h := hnode (s + 1) (by omega)
      exact (hGval (s + 1) _ h.1 h.2.1 h.2.2).2
    rw [show τ 0 = 0 from rfl, hτ1, hG_even 0 Even.zero] at hall
    refine ⟨?_, ?_, ?_⟩
    · have hprod : ∏ i ∈ Finset.Ico k (k + (r + 1)), (w (i + 1) + 1) =
          (w (k + 1) + 1) * ∏ i ∈ Finset.Ico (k + 1) (k + 1 + r), (w (i + 1) + 1) := by
        rw [Finset.prod_eq_prod_Ico_succ_bot (by omega), show k + (r + 1) = k + 1 + r by omega]
      rw [hprod]
      exact hall.count
    · obtain ⟨δ, hδ, hδ1, heq, t₁, ht₁, hafft, hneg⟩ := hall.left
      have hsA := hS₁ zA fun i => (hlam_ends i).1
      obtain ⟨δ₀, hδ₀, hnear⟩ := layer_segment_near (M := W k) (S := S₁) (x := zA) (y := zB)
        (t₀ := 0) (by rw [e0]; exact hsA.1) (by rw [e0]; exact hsA.2)
      have hd : 0 < min t₁ (δ₀ / 2) := lt_min ht₁.1 (by linarith)
      have hform : ∀ t ∈ Icc (0 : ℝ) t₁, H t = maskMap (W k) S₁ (ch t) :=
        AffOn.eq_of_two hafft ((affOn_segment zA zB 0 t₁).map _) (c := 0)
          (d := min t₁ (δ₀ / 2)) ⟨le_rfl, ht₁.1.le⟩ ⟨hd.le, min_le_left _ _⟩ hd.ne
          (hnear 0 (by rw [sub_zero, abs_zero]; exact hδ₀))
          (hnear _ (by rw [sub_zero, abs_of_pos hd]; linarith [min_le_right t₁ (δ₀ / 2)]))
      refine ⟨min δ t₁, lt_min hδ ht₁.1, (min_le_right _ _).trans ht₁.2, fun t ht => ?_,
        t₁, ht₁, ?_⟩
      · change F t = Gn (maskMap (W k) S₁ (ch t))
        rw [heq t ⟨ht.1, by linarith [ht.2, min_le_left δ t₁]⟩,
          hform t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩]
      · change Gn (maskMap (W k) S₁ (ch t₁)) < 0
        rw [← hform t₁ ⟨ht₁.1.le, le_rfl⟩]
        exact hneg
    · obtain ⟨δ, hδ, hδ1, heq, t₂, ht₂, hafft, hneg⟩ := hall.right
      have hsB := hS₂ zB fun i => (hlam_ends i).2
      obtain ⟨δ₀, hδ₀, hnear⟩ := layer_segment_near (M := W k) (S := S₂) (x := zA) (y := zB)
        (t₀ := 1) (by rw [e1]; exact hsB.1) (by rw [e1]; exact hsB.2)
      have hd : max t₂ (1 - δ₀ / 2) < 1 := max_lt ht₂.2 (by linarith)
      have hform : ∀ t ∈ Icc t₂ (1 : ℝ), H t = maskMap (W k) S₂ (ch t) :=
        AffOn.eq_of_two hafft ((affOn_segment zA zB t₂ 1).map _) (c := 1)
          (d := max t₂ (1 - δ₀ / 2)) ⟨ht₂.2.le, le_rfl⟩ ⟨le_max_left _ _, hd.le⟩ hd.ne'
          (hnear 1 (by rw [sub_self, abs_zero]; exact hδ₀))
          (hnear _ (by
            rw [abs_of_neg (by linarith)]; linarith [le_max_right t₂ (1 - δ₀ / 2)]))
      refine ⟨min δ (1 - t₂), lt_min hδ (by linarith [ht₂.2]),
        (min_le_right _ _).trans (by linarith [ht₂.1]), fun t ht => ?_, t₂, ht₂, ?_⟩
      · change F t = G (w (k + 1) + 1) (maskMap (W k) S₂ (ch t))
        rw [heq t ⟨by linarith [ht.1, min_le_left δ (1 - t₂)], ht.2⟩,
          hform t ⟨by linarith [ht.1, min_le_right δ (1 - t₂)], ht.2⟩]
      · change G (w (k + 1) + 1) (maskMap (W k) S₂ (ch t₂)) < 0
        rw [← hform t₂ ⟨le_rfl, ht₂.2.le⟩]
        exact hneg

/-- Closeness of readouts does not depend on how the last layer index is written. -/
theorem abs_sub_lt_of_heq {w : ℕ → ℕ} {a b : ℕ} (hab : a = b) {c c₀ : Fin (w a) → ℝ}
    {c' c₀' : Fin (w b) → ℝ} (h1 : HEq c c') (h2 : HEq c₀ c₀') {ε : ℝ}
    (hc : ∀ i, |c i - c₀ i| < ε) : ∀ i, |c' i - c₀' i| < ε := by
  subst hab
  cases h1
  cases h2
  exact hc

/-- The tails used in Sections 6.3 and 6.4: rank-two centers of Sections 4.2 and 4.3 with one radius
for all layers after the narrow one. -/
theorem tailSpec_exists (w : ℕ → ℕ) (k r : ℕ) (hr : 1 ≤ r)
    (h4 : ∀ i, k + 1 ≤ i → i < k + r → 4 ≤ w i) (hlast : 2 ≤ w (k + r))
    (v_k : Fin (w k) → ℝ) (vmin_k ξ_k : ℝ) (hvmin_k : 0 < vmin_k)
    (hv_k : ∀ i, vmin_k ≤ |v_k i|) (hpos_k : ∃ i, 0 < v_k i) (hneg_k : ∃ i, v_k i < 0)
    (hξ_k : 0 < ξ_k) :
    ∃ (W₀ : Weights w) (c₀ : Fin (w (k + r)) → ℝ) (ε : ℝ),
      (∀ j, k ≤ j → j < k + r → (W₀ j).rank = 2) ∧ 0 < ε ∧
      ∀ (W : Weights w) (c : Fin (w (k + r)) → ℝ),
        (∀ j, k ≤ j → j < k + r → ∀ a b, |W j a b - W₀ j a b| < ε) →
        (∀ i, |c i - c₀ i| < ε) →
          TailHolds w W k r c v_k ξ_k := by
  induction r generalizing k v_k vmin_k ξ_k with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · -- one final layer
      let W₀ : Weights w := fun j => if hj : j = k then hj ▸ finalCenter v_k ξ_k else 0
      have hW₀ : W₀ k = finalCenter v_k ξ_k := dif_pos rfl
      refine ⟨W₀, finalReadout (w (k + 1)), min (vmin_k / 8) (1 / 2), fun j hj1 hj2 => ?_,
        lt_min (by positivity) (by norm_num), fun W c hW hc => ?_⟩
      · have hjk : j = k := by omega
        subst hjk
        rw [hW₀]
        exact finalCenter_rank_two hlast hξ_k hpos_k hneg_k
      · refine tailHolds_base w W k c hlast hvmin_k hv_k hξ_k (min_le_left _ _) (min_le_right _ _)
          (fun a b => ?_) hc
        have h := hW k le_rfl (by omega) a b
        rwa [hW₀] at h
    · -- one layer of width at least four, then `r` more layers
      have hm : 4 ≤ w (k + 1) := h4 (k + 1) le_rfl (by omega)
      have hmpos : (0 : ℝ) < w (k + 1) := by exact_mod_cast (by omega : 0 < w (k + 1))
      have hidx : k + (r + 1) = k + 1 + r := by omega
      have hlast' : 2 ≤ w (k + 1 + r) := by rwa [← hidx]
      obtain ⟨W₁, c₁, ε₁, hrank₁, hε₁, hTail⟩ :=
        ih (k + 1) hrpos (fun i h1 h2 => h4 i (by omega) (by omega)) hlast' (altVec (w (k + 1))) 1
          (1 / (4 * (w (k + 1) : ℝ) ^ 2)) one_pos (fun i => (abs_altVec _ i).ge)
          ⟨⟨1, by omega⟩, by simp [altVec]⟩ ⟨⟨0, by omega⟩, by simp [altVec]⟩ (by positivity)
      let W₀ : Weights w := fun j =>
        if hj : j = k then hj ▸ stepCenter v_k (altVec (w (k + 1))) ξ_k else W₁ j
      have hW₀ : W₀ k = stepCenter v_k (altVec (w (k + 1))) ξ_k := dif_pos rfl
      have hW₀' : ∀ j, j ≠ k → W₀ j = W₁ j := fun j hj => dif_neg hj
      have hcast : (Fin (w (k + 1 + r)) → ℝ) = (Fin (w (k + (r + 1))) → ℝ) := by rw [hidx]
      let ε₀ : ℝ := vmin_k / (4 * vL1 (altVec (w (k + 1))))
      have hε₀ : 0 < ε₀ := by
        dsimp only [ε₀]
        rw [vL1_altVec]
        positivity
      refine ⟨W₀, cast hcast c₁, min ε₀ ε₁, fun j hj1 hj2 => ?_, lt_min hε₀ hε₁,
        fun W c hW hc => ?_⟩
      · by_cases hjk : j = k
        · subst hjk
          rw [hW₀]
          exact stepCenter_rank_two hm hξ_k hpos_k hneg_k (altVec_ne_zero _)
        · rw [hW₀' j hjk]
          exact hrank₁ j (by omega) (by omega)
      · have hcc : HEq c (cast hcast.symm c) := (cast_heq _ _).symm
        refine tailHolds_step w W k r hcc hm hvmin_k hv_k hξ_k (min_le_left ε₀ ε₁)
          (fun a b => ?_) (hTail W _ (fun j hj1 hj2 a b => ?_) ?_)
        · have h := hW k le_rfl (by omega) a b
          rwa [hW₀] at h
        · have h := hW j (by omega) (by omega) a b
          rw [hW₀' j (by omega)] at h
          exact lt_of_lt_of_le h (min_le_right _ _)
        · exact fun i => lt_of_lt_of_le
            (abs_sub_lt_of_heq hidx hcc (cast_heq hcast c₁) hc i) (min_le_right _ _)

end PlanarReluRobustTiedSectorSaturation
