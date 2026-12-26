/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.Alternation
public import PlanarReluRobustTiedSectorSaturation.Convexity
public import PlanarReluRobustTiedSectorSaturation.MaximalArcs

/-!
# Angles on the circle, tails of a network, and the count over all arcs

Tools for the upper bounds in `UpperBounds` and `WidthThreeBound`:
- the periodic extension of a finite set of angles, and the refinement of such a set (`angExt`,
  `refine_angle_set`);
- the tail of a network above layer `k + 1` (`tailFrom`) and the number of its pieces on an interval
  where its input is affine (`UB_tailFrom`, `UB_tailFrom_rank_le_one`);
- the bound on the break points of a function by the sum over the arcs of a subdivision of the
  circle (`breakPoints_bound_of_arcs`);
- at most two sectors when the first layer has rank at most one (`generalNet_rank_le_one`).
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped BigOperators Topology
open Set

/-! ## Cyclic angle sets on `S¹` -/

/-- Extended periodic angle sequence for a nonempty finite set `S ⊆ [0, 2π)`. -/
noncomputable def angExt (S : Finset ℝ) (hS : 0 < S.card) (k : ℕ) : ℝ :=
  ((S.orderIsoOfFin rfl) ⟨k % S.card, Nat.mod_lt k hS⟩).1 + (k / S.card : ℕ) * (2 * Real.pi)

/-- Cyclic unit-circle points of a nonempty finite set of angles `S ⊆ [0, 2π)`. -/
noncomputable def dirExt (S : Finset ℝ) (hS : 0 < S.card) (k : ℕ) : ℝ × ℝ :=
  direction (angExt S hS k)

theorem angExt_add_card (S : Finset ℝ) (hS : 0 < S.card) (k : ℕ) :
    angExt S hS (k + S.card) = angExt S hS k + 2 * Real.pi := by
  simp only [angExt, Nat.add_div_right _ hS, Nat.add_mod_right, Nat.cast_add, Nat.cast_one]
  ring

theorem angExt_add_mul_card (S : Finset ℝ) (hS : 0 < S.card) (k q : ℕ) :
    angExt S hS (k + q * S.card) = angExt S hS k + (q : ℕ) * (2 * Real.pi) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show k + (q + 1) * S.card = (k + q * S.card) + S.card by ring, angExt_add_card, ih,
      Nat.cast_add, Nat.cast_one]
    ring

theorem dirExt_add_card (S : Finset ℝ) (hS : 0 < S.card) (k : ℕ) :
    dirExt S hS (k + S.card) = dirExt S hS k := by
  simp only [dirExt, angExt_add_card, direction_add_two_pi]

theorem angExt_strictMono (S : Finset ℝ) (hS : 0 < S.card)
    (hIco : ∀ φ ∈ S, φ ∈ Ico 0 (2 * Real.pi)) : StrictMono (angExt S hS) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  by_cases hmod : k % S.card + 1 < S.card
  · have hd : (k + 1) / S.card = k / S.card := by
      have := Nat.div_add_mod k S.card
      have : k + 1 = S.card * (k / S.card) + (k % S.card + 1) := by omega
      rw [this, Nat.mul_add_div hS, Nat.div_eq_of_lt hmod, add_zero]
    have hm : (k + 1) % S.card = k % S.card + 1 := by
      have := Nat.div_add_mod k S.card
      have : k + 1 = S.card * (k / S.card) + (k % S.card + 1) := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
    simp only [angExt, hd, hm]
    have hlt : (S.orderIsoOfFin rfl) ⟨k % S.card, Nat.mod_lt k hS⟩ <
        (S.orderIsoOfFin rfl) ⟨k % S.card + 1, hmod⟩ :=
      (S.orderIsoOfFin rfl).strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self _))
    have hlt' := Subtype.coe_lt_coe.2 hlt
    linarith
  · have hmod' : k % S.card = S.card - 1 := by have := Nat.mod_lt k hS; omega
    have hk1 : k + 1 = S.card * (k / S.card + 1) := by
      have h := Nat.div_add_mod k S.card
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hd : (k + 1) / S.card = k / S.card + 1 := by
      conv_lhs => rw [hk1]
      exact Nat.mul_div_cancel_left _ hS
    have hm : (k + 1) % S.card = 0 := by
      conv_lhs => rw [hk1]
      exact Nat.mul_mod_right _ _
    simp only [angExt, hd, hm, Nat.cast_add, Nat.cast_one]
    have h1 := (hIco _ ((S.orderIsoOfFin rfl) ⟨k % S.card, Nat.mod_lt k hS⟩).2).2
    have h2 := (hIco _ ((S.orderIsoOfFin rfl) ⟨0, hS⟩).2).1
    linarith

theorem angleOf_direction_eq {φ : ℝ} (hφ : φ ∈ Ico 0 (2 * Real.pi)) :
    angleOf (direction φ) = φ := by
  have hd := direction_angleOf (direction_mem_unitCircle φ)
  have hI := angleOf_mem_Ico (direction_mem_unitCircle φ)
  rcases le_total (angleOf (direction φ)) φ with hle | hle
  · exact direction_inj_of_sub_lt_two_pi hle (by linarith [hφ.2, hI.1]) hd
  · exact (direction_inj_of_sub_lt_two_pi hle (by linarith [hφ.1, hI.2]) hd.symm).symm

theorem no_mem_in_open_gap {S : Finset ℝ} (hS : 0 < S.card)
    (hIco : ∀ φ ∈ S, φ ∈ Ico 0 (2 * Real.pi)) (k : ℕ) {ψ : ℝ}
    (h1 : angExt S hS k < ψ) (h2 : ψ < angExt S hS (k + 1)) :
    angleOf (direction ψ) ∉ S := by
  intro hmem
  let emb := S.orderIsoOfFin rfl
  let j := emb.symm ⟨angleOf (direction ψ), hmem⟩
  have hj_eq : (emb j).1 = angleOf (direction ψ) :=
    congrArg Subtype.val (OrderIso.apply_symm_apply emb ⟨angleOf (direction ψ), hmem⟩)
  let q := if (emb ⟨k % S.card, Nat.mod_lt k hS⟩).1 ≤ (emb j).1 then k / S.card else k / S.card + 1
  have hθj : angExt S hS j.1 = (emb j).1 := by
    simp [angExt, Nat.div_eq_of_lt j.2, Nat.mod_eq_of_lt j.2, emb]
  have hθk : angExt S hS k = (emb ⟨k % S.card, Nat.mod_lt k hS⟩).1 +
      (k / S.card : ℕ) * (2 * Real.pi) := rfl
  have hlo : angExt S hS k ≤ angExt S hS (j.1 + q * S.card) := by
    rw [angExt_add_mul_card, hθj, hθk]
    by_cases h : (emb ⟨k % S.card, Nat.mod_lt k hS⟩).1 ≤ (emb j).1
    · rw [show q = k / S.card from if_pos h]; linarith
    · rw [show q = k / S.card + 1 from if_neg h]
      push_cast; linarith [(hIco _ (emb ⟨k % S.card, Nat.mod_lt k hS⟩).2).2, (hIco _ (emb j).2).1]
  have hhi : angExt S hS (j.1 + q * S.card) < angExt S hS k + 2 * Real.pi := by
    rw [angExt_add_mul_card, hθj, hθk]
    by_cases h : (emb ⟨k % S.card, Nat.mod_lt k hS⟩).1 ≤ (emb j).1
    · rw [show q = k / S.card from if_pos h]
      linarith [(hIco _ (emb j).2).2, (hIco _ (emb ⟨k % S.card, Nat.mod_lt k hS⟩).2).1]
    · rw [show q = k / S.card + 1 from if_neg h]
      push_cast; linarith
  have hmono := angExt_strictMono S hS hIco
  have hlt_2pi : angExt S hS (k + 1) ≤ angExt S hS k + 2 * Real.pi := by
    have := hmono.monotone (show k + 1 ≤ k + S.card by omega)
    rwa [angExt_add_card] at this
  have hdir : direction (angExt S hS (j.1 + q * S.card)) = direction ψ := by
    have h2 := direction_add_int_two_pi (emb j).1 (q : ℤ)
    rw [Int.cast_natCast] at h2
    rw [angExt_add_mul_card, hθj, h2, hj_eq, direction_angleOf (direction_mem_unitCircle ψ)]
  have heq_ang : ψ = angExt S hS (j.1 + q * S.card) := by
    rcases le_total ψ (angExt S hS (j.1 + q * S.card)) with hle | hle
    · exact direction_inj_of_sub_lt_two_pi hle (by linarith) hdir.symm
    · exact (direction_inj_of_sub_lt_two_pi hle (by linarith) hdir).symm
  rw [heq_ang] at h1 h2
  have := hmono.lt_iff_lt.1 h1
  have := hmono.lt_iff_lt.1 h2
  omega

theorem gap_lt_pi_of_symm {S : Finset ℝ} (hS4 : 4 ≤ S.card)
    (hIco : ∀ φ ∈ S, φ ∈ Ico 0 (2 * Real.pi))
    (hsymm : ∀ φ ∈ S, angleOf (-direction φ) ∈ S) (k : ℕ) :
    angExt S (by omega) (k + 1) - angExt S (by omega) k < Real.pi := by
  have hS : 0 < S.card := by omega
  by_contra hge; push Not at hge
  have hsub2 : S ⊆ {angleOf (direction (angExt S hS k)), angleOf (-direction (angExt S hS k))} := by
    intro α hα
    obtain ⟨φ, hφ, hφeq⟩ := exists_angle_in_Ico (angExt S hS k) (direction_mem_unitCircle α)
    have hαeq : angleOf (direction α) = α := angleOf_direction_eq (hIco α hα)
    have hφ_mem : angleOf (direction φ) ∈ S := by rwa [hφeq, hαeq]
    rcases eq_or_lt_of_le hφ.1 with rfl | hgt
    · rw [← hαeq, ← hφeq]; simp
    · rcases lt_trichotomy φ (angExt S hS k + Real.pi) with hlt | rfl | hgt'
      · exact absurd hφ_mem (no_mem_in_open_gap hS hIco k hgt (by linarith))
      · have hneg : direction (angExt S hS k + Real.pi) = -direction (angExt S hS k) := by
          ext <;> simp [direction, Real.cos_add_pi, Real.sin_add_pi]
        rw [← hαeq, ← hφeq, hneg]; simp
      · have hneg_mem : angleOf (direction (φ - Real.pi)) ∈ S := by
          have hneg : direction (φ - Real.pi) = -direction φ := by
            ext <;> simp [direction, Real.cos_sub_pi, Real.sin_sub_pi]
          rw [hneg, hφeq]; exact hsymm α hα
        exact absurd hneg_mem (no_mem_in_open_gap hS hIco k (by linarith) (by linarith [hφ.2]))
  have hle2 := (Finset.card_le_card hsub2).trans Finset.card_le_two
  omega

theorem unitCircle_cover_of_angExt {S : Finset ℝ} (hS : 0 < S.card)
    (hIco : ∀ φ ∈ S, φ ∈ Ico 0 (2 * Real.pi))
    (hgap : ∀ k, angExt S hS (k + 1) - angExt S hS k < Real.pi) :
    unitCircle ⊆ (dirExt S hS '' (Finset.range S.card : Set ℕ)) ∪
      ⋃ k ∈ Finset.range S.card, openArc (dirExt S hS k) (dirExt S hS (k + 1)) := by
  let emb := S.orderIsoOfFin rfl
  intro z hz
  by_cases hzS : angleOf z ∈ S
  · left
    let i := emb.symm ⟨angleOf z, hzS⟩
    refine ⟨i.1, Finset.mem_coe.2 (Finset.mem_range.2 i.2), ?_⟩
    simp only [dirExt, angExt, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2, Nat.cast_zero, zero_mul,
      add_zero]
    change direction (emb (emb.symm ⟨angleOf z, hzS⟩)).1 = z
    rw [OrderIso.apply_symm_apply]; exact direction_angleOf hz
  · right
    obtain ⟨φ, hφ, rfl⟩ := exists_angle_in_Ico (emb ⟨0, hS⟩).1 hz
    let T := Finset.univ.filter fun i : Fin S.card => (emb i).1 ≤ φ
    have hTne : T.Nonempty := ⟨⟨0, hS⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ.1⟩⟩
    let i := T.max' hTne
    have hi_le : (emb i).1 ≤ φ := (Finset.mem_filter.1 (Finset.max'_mem T hTne)).2
    have hθi : angExt S hS i.1 = (emb i).1 := by
      simp [angExt, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2, emb]
    have hlo : angExt S hS i.1 < φ := by
      rcases eq_or_lt_of_le hi_le with heq | hlt
      · exfalso; apply hzS
        rw [← heq, angleOf_direction_eq (hIco _ (emb i).2)]
        exact (emb i).2
      · rwa [hθi]
    have hhi : φ < angExt S hS (i.1 + 1) := by
      by_cases hi1 : i.1 + 1 < S.card
      · have hθi1 : angExt S hS (i.1 + 1) = (emb ⟨i.1 + 1, hi1⟩).1 := by
          simp [angExt, Nat.div_eq_of_lt hi1, Nat.mod_eq_of_lt hi1, emb]
        rw [hθi1]; by_contra hge; push Not at hge
        have := Finset.le_max' T ⟨i.1 + 1, hi1⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
        exact absurd (Fin.le_def.1 this) (Nat.not_succ_le_self i.1)
      · have hθi1 : angExt S hS (i.1 + 1) = (emb ⟨0, hS⟩).1 + 2 * Real.pi := by
          simp [angExt, show i.1 + 1 = S.card by omega, Nat.div_self hS, emb]
        rw [hθi1]; exact hφ.2
    refine mem_biUnion (Finset.mem_range.2 i.2) ⟨hz, ?_, ?_⟩
    · simp only [dirExt, det2_direction]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hgap i.1])
    · simp only [dirExt, det2_direction]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hgap i.1])

/-- Cutting the arcs of a subdivision of the circle further, as the filtration `Z_j` of Section 1
does: each new arc is a part of an old one. -/
theorem refine_angle_set {S S' : Finset ℝ} (hS : 0 < S.card) (hsub : S ⊆ S')
    (hIco' : ∀ φ ∈ S', φ ∈ Ico 0 (2 * Real.pi))
    (hgap : ∀ k, angExt S hS (k + 1) - angExt S hS k < Real.pi) :
    have hS' : 0 < S'.card := lt_of_lt_of_le hS (Finset.card_le_card hsub)
    (∀ m, angExt S' hS' (m + 1) - angExt S' hS' m < Real.pi) ∧
    ∀ m < S'.card, ∃ k < S.card, ∃ a b c₁ c₂ : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ 0 < c₁ ∧ 0 < c₂ ∧
      dirExt S' hS' m = c₁ • chord (dirExt S hS k) (dirExt S hS (k + 1)) a ∧
      dirExt S' hS' (m + 1) = c₂ • chord (dirExt S hS k) (dirExt S hS (k + 1)) b ∧
      (∀ z ∈ Ioo a b, angleOf (chordProj (dirExt S hS k) (dirExt S hS (k + 1)) z) ∉ S') := by
  classical
  have hS' : 0 < S'.card := lt_of_lt_of_le hS (Finset.card_le_card hsub)
  have hIco : ∀ φ ∈ S, φ ∈ Ico 0 (2 * Real.pi) := fun φ hφ => hIco' φ (hsub hφ)
  have hmono := angExt_strictMono S hS hIco
  have hmono' := angExt_strictMono S' hS' hIco'
  have hcontain : ∀ m, ∃ k, angExt S hS k ≤ angExt S' hS' m + 2 * Real.pi ∧
      angExt S' hS' (m + 1) + 2 * Real.pi ≤ angExt S hS (k + 1) := by
    intro m
    let α := angExt S' hS' m
    have h0le : angExt S hS 0 ≤ α + 2 * Real.pi := by
      have h1 : angExt S hS 0 < 2 * Real.pi := by
        have := hIco _ ((S.orderIsoOfFin rfl) ⟨0, hS⟩).2
        simp only [angExt, Nat.zero_mod, Nat.zero_div, Nat.cast_zero, zero_mul, add_zero]
        exact this.2
      have h2 : 0 ≤ α := by
        have := hIco' _ ((S'.orderIsoOfFin rfl) ⟨m % S'.card, Nat.mod_lt m hS'⟩).2
        have h3 : (0 : ℝ) ≤ (m / S'.card : ℕ) * (2 * Real.pi) := by positivity
        exact add_nonneg this.1 h3
      linarith
    have hex_gt : ∃ r, α + 2 * Real.pi < angExt S hS r := by
      obtain ⟨q, hq⟩ := exists_nat_gt ((α + 2 * Real.pi) / (2 * Real.pi))
      refine ⟨q * S.card, ?_⟩
      have h1 := angExt_add_mul_card S hS 0 q
      rw [zero_add] at h1
      have h0 : 0 ≤ angExt S hS 0 := by
        have := hIco _ ((S.orderIsoOfFin rfl) ⟨0, hS⟩).2
        simp only [angExt, Nat.zero_mod, Nat.zero_div, Nat.cast_zero, zero_mul, add_zero]
        exact this.1
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).1 hq
      linarith
    let r := Nat.find hex_gt
    have hr_gt : α + 2 * Real.pi < angExt S hS r := Nat.find_spec hex_gt
    have hr_pos : 0 < r := by
      by_contra h0
      have h00 : r = 0 := by omega
      rw [h00] at hr_gt; linarith
    have hr_le : angExt S hS (r - 1) ≤ α + 2 * Real.pi :=
      le_of_not_gt (Nat.find_min hex_gt (show r - 1 < r by omega))
    have hupper : angExt S' hS' (m + 1) + 2 * Real.pi ≤ angExt S hS r := by
      by_contra hlt; push Not at hlt
      have hmemS' : angleOf (direction (angExt S hS r)) ∈ S' := by
        have hdir : direction (angExt S hS r) =
            direction ((S.orderIsoOfFin rfl) ⟨r % S.card, Nat.mod_lt r hS⟩).1 := by
          have h := direction_add_int_two_pi
            ((S.orderIsoOfFin rfl) ⟨r % S.card, Nat.mod_lt r hS⟩).1 ((r / S.card : ℕ) : ℤ)
          rw [Int.cast_natCast] at h
          exact h
        rw [hdir, angleOf_direction_eq (hIco _ ((S.orderIsoOfFin rfl) ⟨r % S.card, Nat.mod_lt r hS⟩).2)]
        exact hsub ((S.orderIsoOfFin rfl) ⟨r % S.card, Nat.mod_lt r hS⟩).2
      have h1' : angExt S' hS' (m + S'.card) < angExt S hS r := by rwa [angExt_add_card]
      have h2' : angExt S hS r < angExt S' hS' (m + S'.card + 1) := by
        rw [show m + S'.card + 1 = (m + 1) + S'.card by omega, angExt_add_card]; exact hlt
      exact no_mem_in_open_gap hS' hIco' (m + S'.card) h1' h2' hmemS'
    exact ⟨r - 1, hr_le, by rwa [Nat.sub_add_cancel hr_pos]⟩
  refine ⟨fun m => ?_, fun m hm => ?_⟩
  · obtain ⟨k, h1, h2⟩ := hcontain m
    linarith [hgap k]
  · obtain ⟨k, h1, h2⟩ := hcontain m
    let k₀ := k % S.card
    have hk₀ : k₀ < S.card := Nat.mod_lt k hS
    have hdir_mod : ∀ j, dirExt S hS (j % S.card) = dirExt S hS j := fun j => by
      have hdiv := Nat.div_add_mod j S.card
      have hst : ∀ q r, dirExt S hS (r + q * S.card) = dirExt S hS r := fun q r => by
        simp only [dirExt, angExt_add_mul_card]
        simpa [Int.cast_natCast] using direction_add_int_two_pi (angExt S hS r) (q : ℤ)
      conv_rhs => rw [← hdiv, add_comm, mul_comm S.card]
      exact (hst _ _).symm
    have hdir0 : dirExt S hS k = dirExt S hS k₀ := (hdir_mod k).symm
    have hdir1 : dirExt S hS (k + 1) = dirExt S hS (k₀ + 1) := by
      rw [← hdir_mod (k + 1), ← hdir_mod (k₀ + 1)]; congr 1; simp [k₀, Nat.add_mod]
    let α := angExt S hS k
    let β := angExt S hS (k + 1)
    have hαβ : α < β := hmono (Nat.lt_succ_self k)
    have hβpi : β < α + Real.pi := by linarith [hgap k]
    let φ₁ := angExt S' hS' m + 2 * Real.pi
    let φ₂ := angExt S' hS' (m + 1) + 2 * Real.pi
    have hφ12 : φ₁ < φ₂ := by linarith [hmono' (Nat.lt_succ_self m)]
    have hφ1I : φ₁ ∈ Icc α β := ⟨h1, hφ12.le.trans h2⟩
    have hφ2I : φ₂ ∈ Icc α β := ⟨h1.trans hφ12.le, h2⟩
    let a := arcParam α β φ₁
    let b := arcParam α β φ₂
    have haI : a ∈ Icc 0 1 := arcParam_mem_Icc hαβ hβpi hφ1I
    have hbI : b ∈ Icc 0 1 := arcParam_mem_Icc hαβ hβpi hφ2I
    have hab : a < b := arcParam_strictMonoOn hαβ hβpi hφ1I hφ2I hφ12
    obtain ⟨c₁, hc₁, hsc₁⟩ := direction_eq_scale_chord hαβ hβpi hφ1I
    obtain ⟨c₂, hc₂, hsc₂⟩ := direction_eq_scale_chord hαβ hβpi hφ2I
    have hd1 : direction φ₁ = dirExt S' hS' m := direction_add_two_pi _
    have hd2 : direction φ₂ = dirExt S' hS' (m + 1) := direction_add_two_pi _
    rw [hd1] at hsc₁; rw [hd2] at hsc₂
    change dirExt S' hS' m = c₁ • chord (dirExt S hS k) (dirExt S hS (k + 1)) a at hsc₁
    change dirExt S' hS' (m + 1) = c₂ • chord (dirExt S hS k) (dirExt S hS (k + 1)) b at hsc₂
    rw [hdir0, hdir1] at hsc₁ hsc₂
    refine ⟨k₀, hk₀, a, b, c₁, c₂, haI.1, hab, hbI.2, hc₁, hc₂, hsc₁, hsc₂, ?_⟩
    intro z hz hmem
    -- Show chordProj (dirExt S k₀) (dirExt S (k₀+1)) z = direction ψ for some ψ ∈ (φ₁, φ₂)!
    have hdet : 0 < det2 (dirExt S hS k₀) (dirExt S hS (k₀ + 1)) := by
      rw [← hdir0, ← hdir1]; simp only [dirExt, det2_direction]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hgap k])
    have hzIoo : z ∈ Ioo 0 1 := ⟨lt_of_le_of_lt haI.1 hz.1, lt_of_lt_of_le hz.2 hbI.2⟩
    have hcont : ContinuousOn (arcParam α β) (Icc α β) := by
      unfold arcParam
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun φ hφ =>
        (arcParam_denom_pos hαβ hβpi hφ).ne'
    have hivt := intermediate_value_Icc hφ12.le (hcont.mono (Icc_subset_Icc h1 h2))
    obtain ⟨ψ, hψI, hψeq⟩ := hivt ⟨hz.1.le, hz.2.le⟩
    have hψoo : ψ ∈ Ioo φ₁ φ₂ := by
      refine ⟨lt_of_le_of_ne hψI.1 fun h => ?_, lt_of_le_of_ne hψI.2 fun h => ?_⟩
      · rw [← h] at hψeq; linarith [hz.1]
      · rw [h] at hψeq; linarith [hz.2]
    have hψI_ab : ψ ∈ Icc α β := ⟨h1.trans hψI.1, hψI.2.trans h2⟩
    obtain ⟨c, hc, hdirψ⟩ := direction_eq_scale_chord hαβ hβpi hψI_ab
    rw [hψeq] at hdirψ
    change direction ψ = c • chord (dirExt S hS k) (dirExt S hS (k + 1)) z at hdirψ
    rw [hdir0, hdir1] at hdirψ
    have hproj_eq : chordProj (dirExt S hS k₀) (dirExt S hS (k₀ + 1)) z = direction ψ := by
      have hnorm : euclidNorm (direction ψ) = 1 := euclidNorm_eq_one (direction_mem_unitCircle ψ)
      rw [hdirψ, euclidNorm_smul hc.le] at hnorm
      have hc_eq : c = (euclidNorm (chord (dirExt S hS k₀) (dirExt S hS (k₀ + 1)) z))⁻¹ := by
        field_simp [(euclidNorm_chord_pos hdet z).ne'] at hnorm ⊢; linarith
      rw [hdirψ, hc_eq]; rfl
    rw [hproj_eq] at hmem
    have h1' : angExt S' hS' (m + S'.card) < ψ := by rw [angExt_add_card]; exact hψoo.1
    have h2' : ψ < angExt S' hS' (m + S'.card + 1) := by
      rw [show m + S'.card + 1 = (m + 1) + S'.card by omega, angExt_add_card]; exact hψoo.2
    exact no_mem_in_open_gap hS' hIco' (m + S'.card) h1' h2' hmem

/-- An affine path stays affine on a part of its chord after rescaling the two ends; used when an
arc is cut. -/
theorem affOn_subarc_of_homog {n : ℕ} {h : ℝ × ℝ → Fin n → ℝ}
    (hhom : ∀ (r : ℝ) (z : ℝ × ℝ), 0 ≤ r → h (r • z) = r • h z)
    {p q p' q' : ℝ × ℝ} {a b c₁ c₂ : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hp' : p' = c₁ • chord p q a) (hq' : q' = c₂ • chord p q b)
    (haff : AffOn (fun t => h (chord p q t)) 0 1) :
    AffOn (fun lam => h (chord p' q' lam)) 0 1 := by
  obtain ⟨P, Q, hPQ⟩ := haff
  refine ⟨c₁ • P + (c₁ * a) • Q, (c₂ - c₁) • P + (c₂ * b - c₁ * a) • Q, fun lam hlam => ?_⟩
  have hA : 0 ≤ (1 - lam) * c₁ := mul_nonneg (by linarith [hlam.2]) hc₁.le
  have hB : 0 ≤ lam * c₂ := mul_nonneg hlam.1 hc₂.le
  have hden : 0 < (1 - lam) * c₁ + lam * c₂ := by
    rcases hlam.1.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using hc₁
    · exact add_pos_of_nonneg_of_pos hA (mul_pos h0 hc₂)
  let mu := ((1 - lam) * c₁ * a + lam * c₂ * b) / ((1 - lam) * c₁ + lam * c₂)
  have hmu_lo : a ≤ mu := by
    dsimp [mu]; rw [le_div_iff₀ hden]; nlinarith [mul_le_mul_of_nonneg_left hab.le hB]
  have hmu_hi : mu ≤ b := by
    dsimp [mu]; rw [div_le_iff₀ hden]; nlinarith [mul_le_mul_of_nonneg_left hab.le hA]
  have hch : chord p' q' lam = ((1 - lam) * c₁ + lam * c₂) • chord p q mu := by
    rw [chord, hp', hq', smul_smul, smul_smul]
    have h1m : 1 - mu = ((1 - lam) * c₁ * (1 - a) + lam * c₂ * (1 - b)) / ((1 - lam) * c₁ + lam * c₂) := by
      dsimp [mu]; field_simp [hden.ne']; ring
    ext <;> simp only [chord, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h1m] <;>
      dsimp [mu] <;> field_simp [hden.ne'] <;> ring
  have hPQm : h (chord p q mu) = P + mu • Q := hPQ mu ⟨ha.trans hmu_lo, hmu_hi.trans hb⟩
  change h (chord p' q' lam) = _
  rw [hch, hhom _ _ hden.le, hPQm]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mu]
  field_simp [hden.ne']
  ring

/-! ## Tails of networks and iterative `UB` bounds -/

/-- The layers `W k, …, W (k + r - 1)`: the output with index `k + r` as a function of the output
`x` with index `k`. -/
def hiddenFrom (w : ℕ → ℕ) (W : Weights w) (k : ℕ) : (r : ℕ) → (Fin (w k) → ℝ) → Fin (w (k + r)) → ℝ
  | 0, x => x
  | r + 1, x => layer (W (k + r)) (hiddenFrom w W k r x)

/-- The tail above index `k`: the layers `W k, …, W (k + r - 1)` followed by the readout `c`. -/
def tailFrom (w : ℕ → ℕ) (W : Weights w) (k r : ℕ) (c : Fin (w (k + r)) → ℝ) (x : Fin (w k) → ℝ) : ℝ :=
  ∑ i, c i * hiddenFrom w W k r x i

theorem hiddenFrom_add (w : ℕ → ℕ) (W : Weights w) (k r : ℕ) (x : Fin (w 0) → ℝ) :
    hiddenFrom w W k r (hiddenLayer w W x k) = hiddenLayer w W x (k + r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change layer (W (k + r)) (hiddenFrom w W k r (hiddenLayer w W x k)) =
      layer (W (k + r)) (hiddenLayer w W x (k + r))
    rw [ih]

/-- Used in `hiddenFrom_step_left`: equal layer indices give equal layers. -/
theorem layer_heq (w : ℕ → ℕ) (W : Weights w) {a b : ℕ} (hab : a = b) {x : Fin (w a) → ℝ}
    {y : Fin (w b) → ℝ} (hxy : HEq x y) : HEq (layer (W a) x) (layer (W b) y) := by
  subst hab
  rw [eq_of_heq hxy]

/-- The shift behind `hiddenFrom_step_left`, without the cast. -/
theorem hiddenFrom_step_left_heq (w : ℕ → ℕ) (W : Weights w) (k r : ℕ) (x : Fin (w k) → ℝ) :
    HEq (hiddenFrom w W k (r + 1) x) (hiddenFrom w W (k + 1) r (layer (W k) x)) := by
  induction r with
  | zero => rfl
  | succ r ih => exact layer_heq w W (by omega) ih

theorem hiddenFrom_step_left (w : ℕ → ℕ) (W : Weights w) (k r : ℕ) (x : Fin (w k) → ℝ) :
    hiddenFrom w W k (r + 1) x =
      cast (by rw [show k + (r + 1) = (k + 1) + r by omega])
        (hiddenFrom w W (k + 1) r (layer (W k) x)) := by
  exact eq_of_heq ((hiddenFrom_step_left_heq w W k r x).trans (cast_heq _ _).symm)

theorem hiddenFrom_homog (w : ℕ → ℕ) (W : Weights w) (k r : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (x : Fin (w k) → ℝ) : hiddenFrom w W k r (a • x) = a • hiddenFrom w W k r x := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [hiddenFrom, ih, layer_homog _ ha]

theorem tailFrom_homog (w : ℕ → ℕ) (W : Weights w) (k r : ℕ) (c : Fin (w (k + r)) → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (x : Fin (w k) → ℝ) :
    tailFrom w W k r c (a • x) = a * tailFrom w W k r c x := by
  simp only [tailFrom, hiddenFrom_homog w W k r ha, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Used for the two shifts of a tail below: a readout does not see a change of the layer index
along an equality. -/
theorem sum_mul_heq (w : ℕ → ℕ) {a b : ℕ} (hab : a = b) {c x : Fin (w a) → ℝ}
    {c' x' : Fin (w b) → ℝ} (hc : HEq c c') (hx : HEq x x') :
    ∑ i, c i * x i = ∑ i, c' i * x' i := by
  subst hab
  rw [eq_of_heq hc, eq_of_heq hx]

theorem tailFrom_zero_eq_readout (w : ℕ → ℕ) (W : Weights w) (d : ℕ) (c : Fin (w (0 + d)) → ℝ)
    (x : Fin (w 0) → ℝ) :
    tailFrom w W 0 d c x = readout w W d (cast (by simp) c) x := by
  have h1 : hiddenFrom w W 0 d x = hiddenLayer w W x (0 + d) := hiddenFrom_add w W 0 d x
  have h2 : ∀ {a b : ℕ}, a = b → HEq (hiddenLayer w W x a) (hiddenLayer w W x b) := by
    rintro a b rfl; rfl
  rw [tailFrom, h1]
  exact sum_mul_heq w (zero_add d) (cast_heq _ _).symm (h2 (zero_add d))

/-- The first layer of a tail split off, with the readout moved along the equality of indices. -/
theorem tailFrom_succ_left (w : ℕ → ℕ) (W : Weights w) (k r : ℕ)
    (c : Fin (w (k + (r + 1))) → ℝ) (c' : Fin (w (k + 1 + r)) → ℝ) (hc : HEq c c')
    (x : Fin (w k) → ℝ) :
    tailFrom w W k (r + 1) c x = tailFrom w W (k + 1) r c' (layer (W k) x) :=
  sum_mul_heq w (by omega) hc (hiddenFrom_step_left_heq w W k r x)

/-- Lemma 1.1(1) for all layers of a tail. -/
theorem UB_tailFrom (w : ℕ → ℕ) (W : Weights w) (k r : ℕ) (c : Fin (w (k + r)) → ℝ) :
    UB (tailFrom w W k r c) (∏ i ∈ Finset.Ico k (k + r), (w (i + 1) + 1)) := by
  induction r generalizing k with
  | zero =>
    rw [show Finset.Ico k (k + 0) = ∅ by simp, Finset.prod_empty]
    have hrew : tailFrom w W k 0 c = fun x => c ⬝ᵥ x := by
      funext x; simp [tailFrom, hiddenFrom, dotProduct]
    rw [hrew]
    exact UB.dot c
  | succ r ih =>
    have hsplit : ∏ i ∈ Finset.Ico k (k + (r + 1)), (w (i + 1) + 1) =
        (w (k + 1) + 1) * ∏ i ∈ Finset.Ico (k + 1) (k + 1 + r), (w (i + 1) + 1) := by
      rw [show k + (r + 1) = k + 1 + r by omega, Finset.prod_eq_prod_Ico_succ_bot (by omega)]
    rw [hsplit]
    let c' : Fin (w (k + 1 + r)) → ℝ := cast (by rw [show k + 1 + r = k + (r + 1) by omega]) c
    have htail : tailFrom w W k (r + 1) c = fun x => tailFrom w W (k + 1) r c' (layer (W k) x) := by
      funext x
      exact tailFrom_succ_left w W k r c c' (cast_heq _ _).symm x
    rw [htail]
    exact (ih (k + 1) c').layer (W k)

/-- The count behind Corollary 1.2(2): one layer of the tail enters with the factor `2` of Lemma
1.1(3). -/
theorem UB_tailFrom_rank_le_one (w : ℕ → ℕ) (W : Weights w) (k r : ℕ)
    (c : Fin (w (k + r)) → ℝ) (j : ℕ) (hj1 : k ≤ j) (hj2 : j < k + r) (hrank : (W j).rank ≤ 1) :
    UB (tailFrom w W k r c) (2 * ∏ i ∈ (Finset.Ico k (k + r)).erase j, (w (i + 1) + 1)) := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    let c' : Fin (w (k + 1 + r)) → ℝ := cast (by rw [show k + 1 + r = k + (r + 1) by omega]) c
    have htail : tailFrom w W k (r + 1) c = fun x => tailFrom w W (k + 1) r c' (layer (W k) x) := by
      funext x
      exact tailFrom_succ_left w W k r c c' (cast_heq _ _).symm x
    rw [htail]
    by_cases hjk : j = k
    · subst hjk
      have her : (Finset.Ico j (j + (r + 1))).erase j = Finset.Ico (j + 1) (j + 1 + r) := by
        ext i; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
      rw [her]
      exact (UB_tailFrom w W (j + 1) r c').layer_rank_le_one (W j) hrank
    · have hlt : k + 1 ≤ j := by omega
      have hsplit : 2 * ∏ i ∈ (Finset.Ico k (k + (r + 1))).erase j, (w (i + 1) + 1) =
          (w (k + 1) + 1) * (2 * ∏ i ∈ (Finset.Ico (k + 1) (k + 1 + r)).erase j, (w (i + 1) + 1)) := by
        have hkmem : k ∈ (Finset.Ico k (k + (r + 1))).erase j :=
          Finset.mem_erase.2 ⟨Ne.symm hjk, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
        rw [← Finset.mul_prod_erase _ _ hkmem]
        have hset : ((Finset.Ico k (k + (r + 1))).erase j).erase k =
            (Finset.Ico (k + 1) (k + 1 + r)).erase j := by
          ext i; simp only [Finset.mem_erase, Finset.mem_Ico]
          omega
        rw [hset]; ring
      rw [hsplit]
      exact (ih (k + 1) c' hlt (by omega)).layer (W k)

/-- Adds the counts of the arcs of a subdivision of the circle; turns pieces on chords into a bound
for break points. -/
theorem breakPoints_bound_of_arcs {f : ℝ × ℝ → ℝ} (hf : PosHomog f) {M : ℕ} (hM : 2 ≤ M)
    (p : ℕ → ℝ × ℝ) (hp_per : ∀ k, p (k + M) = p k)
    (hp_det : ∀ k < M, 0 < det2 (p k) (p (k + 1)))
    (hcov : unitCircle ⊆ (p '' (Finset.range M : Set ℕ)) ∪
      ⋃ k ∈ Finset.range M, openArc (p k) (p (k + 1)))
    (N : ℕ → ℕ) (hfew : ∀ k < M, Few (f ∘ chord (p k) (p (k + 1))) 0 1 (N k)) :
    (breakPoints f).Finite ∧ (breakPoints f).ncard ≤ ∑ k ∈ Finset.range M, N k := by
  have hsub : breakPoints f ⊆ (p '' (Finset.range M : Set ℕ)) ∪
      ⋃ k ∈ Finset.range M, (breakPoints f ∩ openArc (p k) (p (k + 1))) := by
    intro z hz
    rcases hcov hz.1 with h1 | h2
    · exact Or.inl h1
    · obtain ⟨k, hk, harc⟩ := mem_iUnion₂.1 h2
      exact Or.inr (mem_biUnion hk ⟨hz, harc⟩)
  have hfin1 : (p '' (Finset.range M : Set ℕ)).Finite := (Finset.finite_toSet _).image p
  have hpiece : ∀ k ∈ Finset.range M,
      (breakPoints f ∩ openArc (p k) (p (k + 1))).Finite ∧
      (breakPoints f ∩ openArc (p k) (p (k + 1))).ncard + 1 ≤ N k := fun k hk =>
    breakPoints_inter_openArc_finite_and_card hf (hp_det k (Finset.mem_range.1 hk))
      (hfew k (Finset.mem_range.1 hk))
  have hfin2 : (⋃ k ∈ Finset.range M, (breakPoints f ∩ openArc (p k) (p (k + 1)))).Finite :=
    (Finset.finite_toSet _).biUnion fun k hk => (hpiece k hk).1
  refine ⟨(hfin1.union hfin2).subset hsub, ?_⟩
  have hle1 := Set.ncard_le_ncard hsub (hfin1.union hfin2)
  have hle2 := Set.ncard_union_le (p '' (Finset.range M : Set ℕ))
    (⋃ k ∈ Finset.range M, (breakPoints f ∩ openArc (p k) (p (k + 1))))
  have hcard1 : (p '' (Finset.range M : Set ℕ)).ncard ≤ M := by
    calc (p '' (Finset.range M : Set ℕ)).ncard ≤ (Finset.range M : Set ℕ).ncard :=
          Set.ncard_image_le (Finset.finite_toSet _)
      _ = M := by rw [Set.ncard_coe_finset, Finset.card_range]
  have hcard2 : (⋃ k ∈ Finset.range M, (breakPoints f ∩ openArc (p k) (p (k + 1)))).ncard ≤
      ∑ k ∈ Finset.range M, (breakPoints f ∩ openArc (p k) (p (k + 1))).ncard := by
    have haux : ∀ S : Finset ℕ,
        (∀ k ∈ S, (breakPoints f ∩ openArc (p k) (p (k + 1))).Finite) →
        (⋃ k ∈ S, (breakPoints f ∩ openArc (p k) (p (k + 1)))).ncard ≤
          ∑ k ∈ S, (breakPoints f ∩ openArc (p k) (p (k + 1))).ncard := by
      intro S
      induction S using Finset.induction with
      | empty => intro _; simp
      | insert a S ha ih =>
        intro hfinS
        rw [Finset.sum_insert ha]
        have hu : (⋃ k ∈ insert a S, (breakPoints f ∩ openArc (p k) (p (k + 1)))) =
            (breakPoints f ∩ openArc (p a) (p (a + 1))) ∪
              ⋃ k ∈ S, (breakPoints f ∩ openArc (p k) (p (k + 1))) := by
          ext z; simp
        rw [hu]
        exact (Set.ncard_union_le _ _).trans
          (Nat.add_le_add_left (ih fun k hk => hfinS k (Finset.mem_insert_of_mem hk)) _)
    exact haux (Finset.range M) fun k hk => (hpiece k hk).1
  have hsum_le : M + ∑ k ∈ Finset.range M, (breakPoints f ∩ openArc (p k) (p (k + 1))).ncard ≤
      ∑ k ∈ Finset.range M, N k := by
    have hMsum : ∑ k ∈ Finset.range M,
        ((breakPoints f ∩ openArc (p k) (p (k + 1))).ncard + 1) =
        M + ∑ k ∈ Finset.range M, (breakPoints f ∩ openArc (p k) (p (k + 1))).ncard := by
      rw [Finset.sum_add_distrib]; simp [add_comm]
    rw [← hMsum]
    exact Finset.sum_le_sum fun k hk => (hpiece k hk).2
  omega

/-- Case (a) of the remark on general first layers in Section 1. -/
theorem generalNet_rank_le_one (w : ℕ → ℕ) (d : ℕ) (A : Matrix (Fin (w 0)) (Fin 2) ℝ)
    (hA : A.rank ≤ 1) (W : Weights w) (c : Fin (w d) → ℝ) :
    (breakPoints (generalNet w A W d c)).Finite ∧ sectors (generalNet w A W d c) ≤ 2 := by
  obtain ⟨α, π, hM⟩ := exists_vec_of_rank_le_one A hA
  let f := generalNet w A W d c
  by_cases hπ : π = 0
  · have hconst : f = (0 : (ℝ × ℝ) →ₗ[ℝ] ℝ) := by
      funext z
      have hp0 : planarLayer A z = 0 := by
        funext i; simp [planarLayer, hM i, hπ]
      have hh0 : hiddenLayer w W 0 d = 0 := by
        have := hiddenLayer_homog w W d le_rfl (0 : Fin (w 0) → ℝ)
        simpa using this
      simp [f, generalNet, hp0, readout, hh0]
    have hbp : breakPoints f = ∅ := Set.eq_empty_of_forall_notMem fun p hp =>
      hp.2 ⟨0, Filter.Eventually.of_forall fun z => congrFun hconst z⟩
    change (breakPoints f).Finite ∧ max 1 (breakPoints f).ncard ≤ 2
    rw [hbp]; simp
  · let v : ℝ × ℝ := (-π 1, π 0)
    have hvne : v ≠ 0 := by
      intro h0
      apply hπ
      ext k; fin_cases k
      · exact congrArg Prod.snd h0
      · have h1 : -π 1 = 0 := congrArg Prod.fst h0
        exact neg_eq_zero.1 h1
    let u := (euclidNorm v)⁻¹ • v
    have hsub : breakPoints f ⊆ {u, -u} := by
      intro z ⟨hzU, hzb⟩
      have hlin_val : ∀ y : ℝ × ℝ, ∀ i, A i 0 * y.1 + A i 1 * y.2 = α i * (π 0 * y.1 + π 1 * y.2) :=
        fun y i => by
          have h0 := congrFun (hM i) 0
          have h1 := congrFun (hM i) 1
          simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
          rw [h0, h1]; ring
      let L : (ℝ × ℝ) →ₗ[ℝ] ℝ := π 0 • LinearMap.fst ℝ ℝ ℝ + π 1 • LinearMap.snd ℝ ℝ ℝ
      have hL : ∀ y : ℝ × ℝ, L y = π 0 * y.1 + π 1 * y.2 := fun y => by simp [L]
      rcases lt_trichotomy (L z) 0 with hneg | hzero | hpos
      · exfalso; apply hzb
        let vneg : Fin (w 0) → ℝ := fun i => max 0 (-α i)
        let C := readout w W d c vneg
        refine ⟨(-C) • L, ?_⟩
        have hc : Continuous L := by
          have : (L : ℝ × ℝ → ℝ) = fun y => π 0 * y.1 + π 1 * y.2 := funext hL
          rw [this]; fun_prop
        filter_upwards [nhdsWithin_le_nhds (hc.tendsto z (Iio_mem_nhds hneg))] with y hy
        replace hy : L y < 0 := hy
        have hpl : planarLayer A y = (-L y) • vneg := by
          funext i
          simp only [planarLayer, hlin_val y i, ← hL y, Pi.smul_apply, smul_eq_mul, vneg]
          rw [show α i * L y = (-L y) * (-α i) by ring, max_zero_mul_nonneg (by linarith)]
        simp only [f, generalNet, hpl, readout_homog w W d c (by linarith : 0 ≤ -L y),
          LinearMap.smul_apply, smul_eq_mul, C]
        ring
      · have huU : u ∈ unitCircle := inv_euclidNorm_smul_mem hvne
        have hdet : det2 u z = 0 := by
          unfold u; rw [det2_smul_left]
          have : det2 v z = -(L z) := by simp [det2, v, hL]; ring
          rw [this, hzero, neg_zero, mul_zero]
        have hz1 : z.1 ^ 2 + z.2 ^ 2 = 1 := hzU
        have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := huU
        have hd : u.1 * z.2 - u.2 * z.1 = 0 := hdet
        have hpm : (u.1 * z.1 + u.2 * z.2) ^ 2 = 1 := by nlinarith
        rcases sq_eq_one_iff.1 hpm with h1 | h1
        · left
          have : (z.1 - u.1) ^ 2 + (z.2 - u.2) ^ 2 = 0 := by nlinarith
          exact Prod.ext (by nlinarith [sq_nonneg (z.1 - u.1), sq_nonneg (z.2 - u.2)])
            (by nlinarith [sq_nonneg (z.1 - u.1), sq_nonneg (z.2 - u.2)])
        · right
          have : (z.1 + u.1) ^ 2 + (z.2 + u.2) ^ 2 = 0 := by nlinarith
          have e1 : z.1 + u.1 = 0 := by
            refine pow_eq_zero_iff (two_ne_zero) |>.1 ?_
            linarith [sq_nonneg (z.1 + u.1), sq_nonneg (z.2 + u.2)]
          have e2 : z.2 + u.2 = 0 := by
            refine pow_eq_zero_iff (two_ne_zero) |>.1 ?_
            linarith [sq_nonneg (z.1 + u.1), sq_nonneg (z.2 + u.2)]
          exact Prod.ext (eq_neg_of_add_eq_zero_left e1) (eq_neg_of_add_eq_zero_left e2)
      · exfalso; apply hzb
        let vpos : Fin (w 0) → ℝ := fun i => max 0 (α i)
        let C := readout w W d c vpos
        refine ⟨C • L, ?_⟩
        have hc : Continuous L := by
          have : (L : ℝ × ℝ → ℝ) = fun y => π 0 * y.1 + π 1 * y.2 := funext hL
          rw [this]; fun_prop
        filter_upwards [nhdsWithin_le_nhds (hc.tendsto z (Ioi_mem_nhds hpos))] with y hy
        replace hy : 0 < L y := hy
        have hpl : planarLayer A y = (L y) • vpos := by
          funext i
          simp only [planarLayer, hlin_val y i, ← hL y, Pi.smul_apply, smul_eq_mul, vpos]
          rw [mul_comm, max_zero_mul_nonneg hy.le]
        simp only [f, generalNet, hpl, readout_homog w W d c hy.le, LinearMap.smul_apply,
          smul_eq_mul, C]
        ring
    have hfin : (breakPoints f).Finite := (Set.toFinite ({u, -u} : Set (ℝ × ℝ))).subset hsub
    refine ⟨hfin, ?_⟩
    have hle : (breakPoints f).ncard ≤ 2 := by
      calc (breakPoints f).ncard ≤ ({u, -u} : Set (ℝ × ℝ)).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ ({-u} : Set (ℝ × ℝ)).ncard + 1 := Set.ncard_insert_le _ _
        _ = 2 := by rw [Set.ncard_singleton]
    exact max_le (by norm_num) hle

/-! ## Shared steps of the upper bounds -/

/-- Used wherever a zero of a linear form on the circle has to be one of two known points. -/
theorem eq_or_eq_neg_of_det2_zero {u z : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hz : z.1 ^ 2 + z.2 ^ 2 = 1) (hd : u.1 * z.2 - u.2 * z.1 = 0) : z = u ∨ z = -u := by
  have hpm : (u.1 * z.1 + u.2 * z.2) ^ 2 = 1 := by
    have : (u.1 * z.1 + u.2 * z.2) ^ 2 =
        (u.1 ^ 2 + u.2 ^ 2) * (z.1 ^ 2 + z.2 ^ 2) - (u.1 * z.2 - u.2 * z.1) ^ 2 := by ring
    rw [this, hu, hz, hd]; norm_num
  rcases sq_eq_one_iff.1 hpm with h1 | h1
  · left
    have e1 : z.1 - u.1 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by
      linarith [sq_nonneg (z.1 - u.1), sq_nonneg (z.2 - u.2)])
    have e2 : z.2 - u.2 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by
      linarith [sq_nonneg (z.1 - u.1), sq_nonneg (z.2 - u.2)])
    exact Prod.ext (sub_eq_zero.1 e1) (sub_eq_zero.1 e2)
  · right
    have e1 : z.1 + u.1 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by
      linarith [sq_nonneg (z.1 + u.1), sq_nonneg (z.2 + u.2)])
    have e2 : z.2 + u.2 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by
      linarith [sq_nonneg (z.1 + u.1), sq_nonneg (z.2 + u.2)])
    exact Prod.ext (eq_neg_of_add_eq_zero_left e1) (eq_neg_of_add_eq_zero_left e2)

/-- Used to read the angle of a point of an open arc off its two determinants. -/
theorem angle_mem_Ioo_of_sin_pos {θ θ' φ : ℝ} (hθ : θ < θ') (hφ : φ ∈ Ico θ (θ + 2 * Real.pi))
    (h1 : 0 < Real.sin (φ - θ)) (h2 : 0 < Real.sin (θ' - φ)) : φ ∈ Ioo θ θ' := by
  have hlt_pi : φ - θ < Real.pi := by
    by_contra hge; push Not at hge
    have hle := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ φ - θ - Real.pi)
      (by linarith [hφ.2])
    rw [Real.sin_sub_pi] at hle; linarith
  refine ⟨lt_of_le_of_ne hφ.1 fun h => ?_, ?_⟩
  · rw [h, sub_self, Real.sin_zero] at h1; exact lt_irrefl _ h1
  · by_contra hge; push Not at hge
    have hle := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ φ - θ') (by linarith)
    rw [← neg_sub, Real.sin_neg] at h2; linarith

/-- A tail that starts at the output of layer `q` is the readout of the whole network. -/
theorem tailFrom_hiddenLayer (w : ℕ → ℕ) (W : Weights w) {q r d : ℕ} (hd : q + r = d)
    {c : Fin (w d) → ℝ} {c' : Fin (w (q + r)) → ℝ} (hc : HEq c' c) (x : Fin (w 0) → ℝ) :
    tailFrom w W q r c' (hiddenLayer w W x q) = readout w W d c x := by
  have h2 : ∀ {a b : ℕ}, a = b → HEq (hiddenLayer w W x a) (hiddenLayer w W x b) := by
    rintro a b rfl; rfl
  rw [tailFrom, hiddenFrom_add]
  exact sum_mul_heq w hd hc (h2 hd)

end PlanarReluRobustTiedSectorSaturation
