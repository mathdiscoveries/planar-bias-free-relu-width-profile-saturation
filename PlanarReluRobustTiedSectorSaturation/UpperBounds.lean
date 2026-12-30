/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.AngleCycle

/-!
# Universal bound, arbitrary first layers, rank-one barrier, and narrow bounds (widths 1, 2)

Proves:
- `arbitrary_first_layer` (Section 1 item 1);
- Universal sector bound (Theorem 1(I)) and, at every depth `L ≥ 2`, the necessity of `n₁` even with
  `E(s) ≥ 3` for saturation (`qualifies_of_saturation`, which replaces Corollary 1.2(3));
- `rank_one_barrier` (Theorem 1(IV));
- Exact upper bounds for last width 1, intermediate width 1, and intermediate width 2
  (Proposition 3.3(1–3)).
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped BigOperators Topology
open Set

/-! ## Arbitrary first layers (`arbitrary_first_layer`) -/

/-- The at most two points of the circle at which one neuron of a general first layer can break. -/
private theorem breakPoints_planar_coord {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ) (i : Fin n) :
    let u := (euclidNorm (-A i 1, A i 0))⁻¹ • ((-A i 1, A i 0) : ℝ × ℝ)
    breakPoints (fun z => planarLayer A z i) = if A i = 0 then ∅ else {u, -u} := by
  intro u
  by_cases hi : A i = 0
  · rw [if_pos hi]
    exact Set.eq_empty_of_forall_notMem fun p hp =>
      hp.2 ⟨0, Filter.Eventually.of_forall fun z => by simp [planarLayer, hi]⟩
  · rw [if_neg hi]
    have hvne : ((-A i 1, A i 0) : ℝ × ℝ) ≠ 0 := fun h0 => hi (by
      ext k; fin_cases k
      · exact congrArg Prod.snd h0
      · exact neg_eq_zero.1 (congrArg Prod.fst h0))
    have huU : u ∈ unitCircle := inv_euclidNorm_smul_mem hvne
    have hdot_u : A i 0 * u.1 + A i 1 * u.2 = 0 := by
      simp only [u, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hmem_bp : ∀ (p : ℝ × ℝ), p ∈ unitCircle → A i 0 * p.1 + A i 1 * p.2 = 0 →
        p ∈ breakPoints fun z => planarLayer A z i := by
      intro p hpU hpdot
      refine ⟨hpU, ?_⟩
      rintro ⟨l, hl⟩
      let wv : ℝ × ℝ := (-p.2, p.1)
      have hcurve : ∀ φ : ℝ, Real.cos φ • p + Real.sin φ • wv ∈ unitCircle := by
        intro φ; have hp1 : p.1 ^ 2 + p.2 ^ 2 = 1 := hpU
        have hcs := Real.cos_sq_add_sin_sq φ
        simp only [unitCircle, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, wv]; nlinarith
      have ht : Filter.Tendsto (fun φ => Real.cos φ • p + Real.sin φ • wv) (𝓝 0) (𝓝[unitCircle] p) :=
        tendsto_nhdsWithin_iff.2 ⟨by simpa using (show Continuous fun φ =>
          Real.cos φ • p + Real.sin φ • wv by fun_prop).tendsto 0, Filter.Eventually.of_forall hcurve⟩
      have hdot_w : A i 0 * wv.1 + A i 1 * wv.2 ≠ 0 := by
        intro h0
        have hp1 : p.1 ^ 2 + p.2 ^ 2 = 1 := hpU
        have hsq : (A i 0 ^ 2 + A i 1 ^ 2) * (p.1 ^ 2 + p.2 ^ 2) =
            (A i 0 * p.1 + A i 1 * p.2) ^ 2 + (A i 0 * (-p.2) + A i 1 * p.1) ^ 2 := by ring
        rw [hp1, mul_one, hpdot] at hsq
        have h0' : A i 0 * (-p.2) + A i 1 * p.1 = 0 := h0
        rw [h0'] at hsq
        have ha0 : A i 0 = 0 := by nlinarith [sq_nonneg (A i 0), sq_nonneg (A i 1)]
        have ha1 : A i 1 = 0 := by nlinarith [sq_nonneg (A i 0), sq_nonneg (A i 1)]
        exact hi (by ext k; fin_cases k <;> assumption)
      have hcomb : ∀ᶠ φ in 𝓝 (0 : ℝ),
          max 0 ((A i 0 * wv.1 + A i 1 * wv.2) * Real.sin φ) =
            l p * Real.cos φ + l wv * Real.sin φ := by
        filter_upwards [ht.eventually hl] with φ hφ
        have hrew : planarLayer A (Real.cos φ • p + Real.sin φ • wv) i =
            max 0 ((A i 0 * wv.1 + A i 1 * wv.2) * Real.sin φ) := by
          simp only [planarLayer, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          congr 1
          have : A i 0 * (Real.cos φ * p.1 + Real.sin φ * wv.1) +
              A i 1 * (Real.cos φ * p.2 + Real.sin φ * wv.2) =
              Real.cos φ * (A i 0 * p.1 + A i 1 * p.2) +
              (A i 0 * wv.1 + A i 1 * wv.2) * Real.sin φ := by ring
          rw [this, hpdot, mul_zero, zero_add]
        rw [← hrew, hφ]; simp [map_add, map_smul]; ring
      have h0 := hcomb.self_of_nhds
      simp only [Real.sin_zero, mul_zero, max_self, Real.cos_zero, mul_one, add_zero] at h0
      have hneg : ∀ᶠ φ in 𝓝 (0 : ℝ),
          max 0 ((A i 0 * wv.1 + A i 1 * wv.2) * Real.sin (-φ)) =
            l p * Real.cos (-φ) + l wv * Real.sin (-φ) :=
        (show Filter.Tendsto (fun φ : ℝ => -φ) (𝓝 0) (𝓝 0) by
          simpa using (continuous_neg (G := ℝ)).tendsto 0).eventually hcomb
      have hpos : ∀ᶠ φ : ℝ in 𝓝[>] 0, 0 < Real.sin φ := by
        filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with φ hφ using
          Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
      obtain ⟨φ, ha, hb, hs⟩ := ((hcomb.filter_mono nhdsWithin_le_nhds).and
        ((hneg.filter_mono nhdsWithin_le_nhds).and hpos)).exists
      rw [← h0, zero_mul, zero_add] at ha hb
      rw [Real.sin_neg] at hb
      rcases lt_or_gt_of_ne hdot_w with hd | hd
      · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg hd.le hs.le)] at ha
        rw [max_eq_right (by nlinarith)] at hb
        exact mul_ne_zero hdot_w (by linarith) (by linarith)
      · rw [max_eq_right (mul_nonneg hd.le hs.le)] at ha
        rw [max_eq_left (by nlinarith)] at hb
        exact mul_ne_zero hdot_w hs.ne' (by linarith)
    ext z
    constructor
    · rintro ⟨hzU, hzb⟩
      rcases lt_trichotomy (A i 0 * z.1 + A i 1 * z.2) 0 with hneg | hzero | hpos
      · exfalso; apply hzb
        refine ⟨0, ?_⟩
        have hc : Continuous fun y : ℝ × ℝ => A i 0 * y.1 + A i 1 * y.2 := by fun_prop
        filter_upwards [nhdsWithin_le_nhds (hc.tendsto z (Iio_mem_nhds hneg))] with y hy
        replace hy : A i 0 * y.1 + A i 1 * y.2 < 0 := hy
        simp [planarLayer, max_eq_left hy.le]
      · have hdet : det2 u z = 0 := by
          rw [show u = (euclidNorm (-A i 1, A i 0))⁻¹ • ((-A i 1, A i 0) : ℝ × ℝ) from rfl,
            det2_smul_left]
          have : det2 (-A i 1, A i 0) z = -(A i 0 * z.1 + A i 1 * z.2) := by
            simp only [det2]; ring
          rw [this, hzero, neg_zero, mul_zero]
        have hz1 : z.1 ^ 2 + z.2 ^ 2 = 1 := hzU
        have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := huU
        exact eq_or_eq_neg_of_det2_zero hu1 hz1 hdet
      · exfalso; apply hzb
        refine ⟨A i 0 • LinearMap.fst ℝ ℝ ℝ + A i 1 • LinearMap.snd ℝ ℝ ℝ, ?_⟩
        have hc : Continuous fun y : ℝ × ℝ => A i 0 * y.1 + A i 1 * y.2 := by fun_prop
        filter_upwards [nhdsWithin_le_nhds (hc.tendsto z (Ioi_mem_nhds hpos))] with y hy
        replace hy : 0 < A i 0 * y.1 + A i 1 * y.2 := hy
        simp [planarLayer, max_eq_right hy.le]
    · rintro (rfl | rfl)
      · exact hmem_bp u huU hdot_u
      · exact hmem_bp (-u) (by change (-u.1) ^ 2 + (-u.2) ^ 2 = 1; have : u.1 ^ 2 + u.2 ^ 2 = 1 := huU; linarith)
          (by change A i 0 * (-u.1) + A i 1 * (-u.2) = 0; linarith)

/-- Case (b) of the remark on general first layers in Section 1. It is stated for every first layer
of rank two, so that it also gives the universal bound for them. -/
theorem generalNet_rank_two_bound (w : ℕ → ℕ) (d : ℕ) (A : Matrix (Fin (w 0)) (Fin 2) ℝ)
    (hA2 : A.rank = 2) (W : Weights w) (c : Fin (w d) → ℝ) :
    let B := ⋃ i : Fin (w 0), breakPoints fun z => planarLayer A z i
    B.Finite ∧
    (¬ NonParallel A → B.ncard + 2 ≤ 2 * w 0) ∧
    (B.ncard ≤ 2 * w 0) ∧
    (breakPoints (generalNet w A W d c)).Finite ∧
    sectors (generalNet w A W d c) ≤ B.ncard * ∏ i ∈ Finset.range d, (w (i + 1) + 1) := by
  classical
  let uOf : Fin (w 0) → ℝ × ℝ := fun i =>
    (euclidNorm (-A i 1, A i 0))⁻¹ • ((-A i 1, A i 0) : ℝ × ℝ)
  have hv_ne : ∀ i, A i ≠ 0 → ((-A i 1, A i 0) : ℝ × ℝ) ≠ 0 := fun i hi h0 => hi (by
    ext k; fin_cases k
    · exact congrArg Prod.snd h0
    · exact neg_eq_zero.1 (congrArg Prod.fst h0))
  let nz := Finset.univ.filter fun i : Fin (w 0) => A i ≠ 0
  let Bfin : Finset (ℝ × ℝ) := nz.biUnion fun i => {uOf i, -uOf i}
  have hB_eq : (⋃ i : Fin (w 0), breakPoints fun z => planarLayer A z i) = (Bfin : Set (ℝ × ℝ)) := by
    ext z
    simp only [mem_iUnion, breakPoints_planar_coord A, Bfin, Finset.coe_biUnion, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, nz, Finset.coe_insert, Finset.coe_singleton]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h0 : A i = 0
      · rw [if_pos h0] at hi; exact False.elim hi
      · rw [if_neg h0] at hi; exact ⟨i, h0, hi⟩
    · rintro ⟨i, h0, hz⟩; exact ⟨i, by rwa [if_neg h0]⟩
  have hB_unit : ∀ z ∈ Bfin, z ∈ unitCircle := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.1 hz
    have huU := inv_euclidNorm_smul_mem (hv_ne i (Finset.mem_filter.1 hi).2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzi
    rcases hzi with rfl | rfl
    · exact huU
    · change (-(uOf i).1) ^ 2 + (-(uOf i).2) ^ 2 = 1
      have : (uOf i).1 ^ 2 + (uOf i).2 ^ 2 = 1 := huU; linarith
  have hB_symm : ∀ z ∈ Bfin, -z ∈ Bfin := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.1 hz
    refine Finset.mem_biUnion.2 ⟨i, hi, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzi ⊢
    rcases hzi with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl (neg_neg _)]
  have hB_le : Bfin.card ≤ 2 * w 0 := by
    calc Bfin.card ≤ ∑ i ∈ nz, ({uOf i, -uOf i} : Finset (ℝ × ℝ)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ nz, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
      _ = 2 * nz.card := by simp [mul_comm]
      _ ≤ 2 * w 0 := Nat.mul_le_mul_left 2 (by simpa using Finset.card_le_univ nz)
  have hB_nonpar : ¬ NonParallel A → Bfin.card + 2 ≤ 2 * w 0 := by
    intro hnp
    unfold NonParallel at hnp; push Not at hnp
    by_cases hzero : ∃ i : Fin (w 0), A i = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      have hlt : nz.card + 1 ≤ w 0 := by
        have hsub : nz ⊆ Finset.univ.erase i₀ := fun i hi =>
          Finset.mem_erase.2 ⟨fun h => (Finset.mem_filter.1 hi).2 (h ▸ hi₀), Finset.mem_univ _⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
        have := i₀.pos; omega
      calc Bfin.card + 2 ≤ (∑ i ∈ nz, ({uOf i, -uOf i} : Finset (ℝ × ℝ)).card) + 2 :=
            Nat.add_le_add_right Finset.card_biUnion_le 2
        _ ≤ (∑ _i ∈ nz, 2) + 2 := Nat.add_le_add_right (Finset.sum_le_sum fun _ _ => Finset.card_le_two) 2
        _ = 2 * (nz.card + 1) := by simp; ring
        _ ≤ 2 * w 0 := Nat.mul_le_mul_left 2 hlt
    · push Not at hzero
      obtain ⟨i, j, hij, hdet0⟩ := hnp hzero
      have hpair_eq : ({uOf i, -uOf i} : Finset (ℝ × ℝ)) = {uOf j, -uOf j} := by
        have h1 : det2 (uOf i) (uOf j) = 0 := by
          simp only [uOf]
          rw [det2_smul_left, det2_smul_right]
          have : det2 (-A i 1, A i 0) (-A j 1, A j 0) = A i 0 * A j 1 - A i 1 * A j 0 := by
            simp only [det2]; ring
          rw [this, hdet0, sub_self, mul_zero, mul_zero]
        have hsqi : (uOf i).1 ^ 2 + (uOf i).2 ^ 2 = 1 := inv_euclidNorm_smul_mem (hv_ne i (hzero i))
        have hsqj : (uOf j).1 ^ 2 + (uOf j).2 ^ 2 = 1 := inv_euclidNorm_smul_mem (hv_ne j (hzero j))
        rcases eq_or_eq_neg_of_det2_zero hsqi hsqj h1 with h | h
        · rw [h]
        · rw [h, neg_neg, Finset.pair_comm]
      have hsub : Bfin ⊆ (nz.erase i).biUnion fun k => {uOf k, -uOf k} := by
        intro z hz; obtain ⟨k, hknz, hzk⟩ := Finset.mem_biUnion.1 hz
        by_cases hki : k = i
        · subst hki; exact Finset.mem_biUnion.2 ⟨j, Finset.mem_erase.2 ⟨hij.symm,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hzero j⟩⟩, hpair_eq ▸ hzk⟩
        · exact Finset.mem_biUnion.2 ⟨k, Finset.mem_erase.2 ⟨hki, hknz⟩, hzk⟩
      have hcard_er : (nz.erase i).card + 1 ≤ w 0 := by
        have hmem_i : i ∈ nz := Finset.mem_filter.2 ⟨Finset.mem_univ _, hzero i⟩
        have h1 := Finset.card_erase_add_one hmem_i
        have h2 : nz.card ≤ w 0 := by simpa using Finset.card_le_univ nz
        omega
      calc Bfin.card + 2 ≤ ((nz.erase i).biUnion fun k => {uOf k, -uOf k}).card + 2 :=
            Nat.add_le_add_right (Finset.card_le_card hsub) 2
        _ ≤ (∑ k ∈ nz.erase i, ({uOf k, -uOf k} : Finset (ℝ × ℝ)).card) + 2 :=
            Nat.add_le_add_right Finset.card_biUnion_le 2
        _ ≤ (∑ _k ∈ nz.erase i, 2) + 2 :=
            Nat.add_le_add_right (Finset.sum_le_sum fun _ _ => Finset.card_le_two) 2
        _ = 2 * ((nz.erase i).card + 1) := by simp; ring
        _ ≤ 2 * w 0 := Nat.mul_le_mul_left 2 hcard_er
  have hB_ge4 : 4 ≤ Bfin.card := by
    have hex_pair : ∃ i j : Fin (w 0), A i ≠ 0 ∧ A j ≠ 0 ∧ A i 0 * A j 1 ≠ A i 1 * A j 0 := by
      by_contra hall; push Not at hall
      have hr1 : A.rank ≤ 1 := by
        by_cases h0 : ∀ i, A i = 0
        · have : A = 0 := by ext i k; exact congrFun (h0 i) k
          rw [this, Matrix.rank_zero]; omega
        · push Not at h0; obtain ⟨i₀, hi₀⟩ := h0
          have hle : Submodule.span ℝ (Set.range (Matrix.row A)) ≤ Submodule.span ℝ {A i₀} := by
            rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
            by_cases hi : A i = 0
            · change A i ∈ _
              rw [hi]; exact Submodule.zero_mem _
            · have hdet0 := hall i₀ i hi₀ hi
              refine Submodule.mem_span_singleton.2 ?_
              by_cases h00 : A i₀ 0 = 0
              · have h01 : A i₀ 1 ≠ 0 := fun h01 => hi₀ (by ext k; fin_cases k <;> assumption)
                have hi0 : A i 0 = 0 := by
                  rw [h00, zero_mul] at hdet0
                  exact (mul_eq_zero.1 hdet0.symm).resolve_left h01
                refine ⟨A i 1 / A i₀ 1, funext fun k => ?_⟩
                fin_cases k
                · change A i 1 / A i₀ 1 * A i₀ 0 = A i 0
                  rw [h00, hi0, mul_zero]
                · change A i 1 / A i₀ 1 * A i₀ 1 = A i 1
                  exact div_mul_cancel₀ _ h01
              · refine ⟨A i 0 / A i₀ 0, funext fun k => ?_⟩
                fin_cases k
                · change A i 0 / A i₀ 0 * A i₀ 0 = A i 0
                  exact div_mul_cancel₀ _ h00
                · change A i 0 / A i₀ 0 * A i₀ 1 = A i 1
                  rw [div_mul_eq_mul_div, div_eq_iff h00]; linarith
          rw [Matrix.rank_eq_finrank_span_row]
          calc Module.finrank ℝ (Submodule.span ℝ (Set.range (Matrix.row A)))
              ≤ Module.finrank ℝ (Submodule.span ℝ {A i₀}) := Submodule.finrank_mono hle
            _ = 1 := finrank_span_singleton hi₀
      omega
    obtain ⟨i, j, hi, hj, hdet⟩ := hex_pair
    have h4sub : ({uOf i, -uOf i, uOf j, -uOf j} : Finset (ℝ × ℝ)) ⊆ Bfin := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      have hmi : i ∈ nz := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
      have hmj : j ∈ nz := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
      rcases hz with rfl | rfl | rfl | rfl
      · exact Finset.mem_biUnion.2 ⟨i, hmi, Finset.mem_insert_self _ _⟩
      · exact Finset.mem_biUnion.2 ⟨i, hmi, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      · exact Finset.mem_biUnion.2 ⟨j, hmj, Finset.mem_insert_self _ _⟩
      · exact Finset.mem_biUnion.2 ⟨j, hmj, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have hdet_u : det2 (uOf i) (uOf j) ≠ 0 := by
      simp only [uOf]
      rw [det2_smul_left, det2_smul_right]
      have h2 : det2 (-A i 1, A i 0) (-A j 1, A j 0) = A i 0 * A j 1 - A i 1 * A j 0 := by
        simp only [det2]; ring
      rw [h2]
      exact mul_ne_zero (inv_pos.2 (euclidNorm_pos (hv_ne i hi))).ne'
        (mul_ne_zero (inv_pos.2 (euclidNorm_pos (hv_ne j hj))).ne' (sub_ne_zero.2 hdet))
    have hne_neg : ∀ z ∈ unitCircle, z ≠ -z := fun z hz heq => by
      have e1 : z.1 = -z.1 := congrArg Prod.fst heq
      have e2 : z.2 = -z.2 := congrArg Prod.snd heq
      have e1' : z.1 = 0 := by linarith
      have e2' : z.2 = 0 := by linarith
      have hz1 : z.1 ^ 2 + z.2 ^ 2 = 1 := hz
      rw [e1', e2'] at hz1; norm_num at hz1
    have h1 : uOf i ≠ -uOf i := hne_neg _ (inv_euclidNorm_smul_mem (hv_ne i hi))
    have h2 : uOf j ≠ -uOf j := hne_neg _ (inv_euclidNorm_smul_mem (hv_ne j hj))
    have h3 : uOf i ≠ uOf j := fun h => hdet_u (by rw [h, det2_self])
    have h4 : uOf i ≠ -uOf j := fun h => hdet_u (by rw [h, det2_neg_left, det2_self, neg_zero])
    have h5 : -uOf i ≠ uOf j := fun h => hdet_u (by rw [← h, det2_neg_right, det2_self, neg_zero])
    have h6 : -uOf i ≠ -uOf j := fun h => h3 (neg_inj.1 h)
    calc 4 = ({uOf i, -uOf i, uOf j, -uOf j} : Finset (ℝ × ℝ)).card := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h1, h2, h3, h4, h5, h6]
      _ ≤ Bfin.card := Finset.card_le_card h4sub
  -- Map Bfin to angle set S ⊆ [0, 2π) and apply AngleCycle!
  let S : Finset ℝ := Bfin.image angleOf
  have hinjA : Set.InjOn angleOf (Bfin : Set (ℝ × ℝ)) := fun x hx y hy hxy => by
    rw [← direction_angleOf (hB_unit x hx), ← direction_angleOf (hB_unit y hy), hxy]
  have hScard : S.card = Bfin.card := Finset.card_image_of_injOn hinjA
  have hSpos : 0 < S.card := by omega
  have hIco : ∀ φ ∈ S, φ ∈ Ico 0 (2 * Real.pi) := fun φ hφ => by
    obtain ⟨z, hzB, rfl⟩ := Finset.mem_image.1 hφ
    exact angleOf_mem_Ico (hB_unit z hzB)
  have hS_symm : ∀ φ ∈ S, angleOf (-direction φ) ∈ S := fun φ hφ => by
    obtain ⟨z, hzB, rfl⟩ := Finset.mem_image.1 hφ
    rw [direction_angleOf (hB_unit z hzB)]
    exact Finset.mem_image.2 ⟨-z, hB_symm z hzB, rfl⟩
  have hgap : ∀ k, angExt S hSpos (k + 1) - angExt S hSpos k < Real.pi :=
    gap_lt_pi_of_symm (by omega) hIco hS_symm
  have hmono := angExt_strictMono S hSpos hIco
  have hdet : ∀ k < S.card, 0 < det2 (dirExt S hSpos k) (dirExt S hSpos (k + 1)) := fun k _ => by
    simp only [dirExt, det2_direction]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hmono (Nat.lt_succ_self k)]) (hgap k)
  -- On each arc of S, planarLayer A is affine on the chord!
  have haff_pl : ∀ k < S.card,
      AffOn (fun lam => planarLayer A (chord (dirExt S hSpos k) (dirExt S hSpos (k + 1)) lam)) 0 1 := by
    intro k hk
    let p0 := dirExt S hSpos k
    let p1 := dirExt S hSpos (k + 1)
    refine AffOn.of_coord fun i => ?_
    have haff1 : AffOn₁ (fun lam => A i 0 * (chord p0 p1 lam).1 + A i 1 * (chord p0 p1 lam).2) 0 1 :=
      ⟨A i 0 * p0.1 + A i 1 * p0.2,
        (A i 0 * p1.1 + A i 1 * p1.2) - (A i 0 * p0.1 + A i 1 * p0.2),
        fun lam _ => by simp [chord]; ring⟩
    refine haff1.relu (haff1.signOn_of_ends zero_le_one ?_)
    by_contra hneg; push Not at hneg
    have hAi : A i ≠ 0 := fun h0 => by simp [h0] at hneg
    have h0c : chord p0 p1 0 = p0 := by simp [chord]
    have h1c : chord p0 p1 1 = p1 := by simp [chord]
    rw [h0c, h1c] at hneg
    let a0 := A i 0 * p0.1 + A i 1 * p0.2
    let a1 := A i 0 * p1.1 + A i 1 * p1.2
    have ha_ne : a0 - a1 ≠ 0 := fun heq => by
      have h01 : a0 = a1 := by linarith
      have hneg' : a0 * a1 < 0 := hneg
      rw [h01] at hneg'; exact absurd hneg' (not_lt.2 (mul_self_nonneg a1))
    let lam := a0 / (a0 - a1)
    have hlam : lam ∈ Ioo 0 1 := by
      rcases mul_neg_iff.1 hneg with ⟨hp, hl⟩ | ⟨hl, hp⟩
      · exact ⟨div_pos hp (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
      · exact ⟨div_pos_of_neg_of_neg hl (by linarith), (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
    let z := chordProj p0 p1 lam
    have hz_arc : z ∈ openArc p0 p1 := chordProj_mem_openArc (hdet k hk) hlam
    have hz_dot : A i 0 * z.1 + A i 1 * z.2 = 0 := by
      have hch : A i 0 * (chord p0 p1 lam).1 + A i 1 * (chord p0 p1 lam).2 = 0 := by
        simp only [chord, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have : A i 0 * ((1 - lam) * p0.1 + lam * p1.1) + A i 1 * ((1 - lam) * p0.2 + lam * p1.2) =
            (1 - lam) * a0 + lam * a1 := by dsimp [a0, a1]; ring
        rw [this]; dsimp [lam]; field_simp [ha_ne]; ring
      simp only [z, chordProj, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show A i 0 * ((euclidNorm _)⁻¹ * _) + A i 1 * ((euclidNorm _)⁻¹ * _) =
          (euclidNorm _)⁻¹ * (A i 0 * (chord p0 p1 lam).1 + A i 1 * (chord p0 p1 lam).2) by ring,
        hch, mul_zero]
    have hz_Bfin : z ∈ Bfin := by
      have huU := inv_euclidNorm_smul_mem (hv_ne i hAi)
      have hdet0 : det2 (uOf i) z = 0 := by
        simp only [uOf]
        rw [det2_smul_left]
        have : det2 (-A i 1, A i 0) z = -(A i 0 * z.1 + A i 1 * z.2) := by simp only [det2]; ring
        rw [this, hz_dot, neg_zero, mul_zero]
      have hz1 : z.1 ^ 2 + z.2 ^ 2 = 1 := hz_arc.1
      have hu1 : (uOf i).1 ^ 2 + (uOf i).2 ^ 2 = 1 := huU
      refine Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hAi⟩, ?_⟩
      rcases eq_or_eq_neg_of_det2_zero hu1 hz1 hdet0 with heq | heq <;> simp [heq]
    -- z = direction ψ for some ψ ∈ (angExt S k, angExt S (k+1)), contradicting no_mem_in_open_gap!
    obtain ⟨φ, hφ, hφeq⟩ := exists_angle_in_Ico (angExt S hSpos k) hz_arc.1
    have hd1 : 0 < Real.sin (φ - angExt S hSpos k) := by
      have h : 0 < det2 (direction (angExt S hSpos k)) z := hz_arc.2.1
      rwa [← hφeq, det2_direction] at h
    have hd2 : 0 < Real.sin (angExt S hSpos (k + 1) - φ) := by
      have h : 0 < det2 z (direction (angExt S hSpos (k + 1))) := hz_arc.2.2
      rwa [← hφeq, det2_direction] at h
    obtain ⟨hgt0, hlt1⟩ := angle_mem_Ioo_of_sin_pos (hmono (Nat.lt_succ_self k)) hφ hd1 hd2
    have hmemS : angleOf (direction φ) ∈ S := by
      rw [hφeq]; exact Finset.mem_image.2 ⟨z, hz_Bfin, rfl⟩
    exact no_mem_in_open_gap hSpos hIco k hgt0 hlt1 hmemS
  let P := ∏ i ∈ Finset.range d, (w (i + 1) + 1)
  have hUB : UB (readout w W d c) P := by
    have h1 := UB_tailFrom w W 0 d (cast (by simp) c)
    simp only [zero_add, Nat.Ico_zero_eq_range] at h1
    have hrew : tailFrom w W 0 d (cast (by simp) c) = readout w W d c := by
      funext x; rw [tailFrom_zero_eq_readout]; simp
    rwa [hrew] at h1
  have hb := breakPoints_bound_of_arcs (posHomog_generalNet w A W d c) (by omega)
    (dirExt S hSpos) (dirExt_add_card S hSpos) hdet (unitCircle_cover_of_angExt hSpos hIco hgap)
    (fun _ => P) (fun k hk => hUB _ 0 1 zero_le_one (haff_pl k hk))
  have hB_card : (⋃ i : Fin (w 0), breakPoints fun z => planarLayer A z i).ncard = Bfin.card := by
    rw [hB_eq, Set.ncard_coe_finset]
  refine ⟨by rw [hB_eq]; exact Finset.finite_toSet _,
    fun hnp => by rw [hB_card]; exact hB_nonpar hnp,
    by rw [hB_card]; exact hB_le, hb.1, ?_⟩
  rw [hB_card]
  have hsum : ∑ _k ∈ Finset.range S.card, P = Bfin.card * P := by simp [hScard]
  rw [hsum] at hb
  have hP1 : 1 ≤ Bfin.card * P := by
    have h1 : 1 ≤ P := Finset.one_le_prod' fun _ _ => by omega
    exact Nat.mul_pos (by omega) h1
  exact max_le hP1 hb.2

/-- **Arbitrary first layers.** Consider a network of depth `L = d + 1 ≥ 2` with positive widths and
an arbitrary real first layer `A`.

1. It has finitely many break points and at most `2 n₁ ∏_{j=2}^{L} (n_j + 1)` sectors.
2. If `A` has rank at most one, the network has at most `2` sectors, while the bound in part 1 is at
   least `4`.
3. If `A` has rank two and some row is zero or two rows are parallel or antiparallel, then the
   coordinates of the first layer have together at most `2 (n₁ - 1)` break points, and the network
   has at most `2 (n₁ - 1) ∏_{j=2}^{L} (n_j + 1)` sectors. Both are written below without a
   subtraction.
4. If some row of `A` is zero or two rows are parallel or antiparallel, the network has strictly
   fewer sectors than the bound in part 1. -/
theorem arbitrary_first_layer (w : ℕ → ℕ) (d : ℕ) (hd : 1 ≤ d) (hw : ∀ j, j ≤ d → 0 < w j)
    (A : Matrix (Fin (w 0)) (Fin 2) ℝ) (W : Weights w) (c : Fin (w d) → ℝ) :
    ((breakPoints (generalNet w A W d c)).Finite ∧
      sectors (generalNet w A W d c) ≤ fullBound w d) ∧
    (A.rank ≤ 1 → sectors (generalNet w A W d c) ≤ 2 ∧ 4 ≤ fullBound w d) ∧
    (A.rank = 2 → ¬ NonParallel A →
      (⋃ i, breakPoints fun z => planarLayer A z i).Finite ∧
      (⋃ i, breakPoints fun z => planarLayer A z i).ncard + 2 ≤ 2 * w 0 ∧
      sectors (generalNet w A W d c) + 2 * ∏ i ∈ Finset.range d, (w (i + 1) + 1) ≤
        fullBound w d) ∧
    (¬ NonParallel A → sectors (generalNet w A W d c) < fullBound w d) := by
  have hP_ge2 : 2 ≤ ∏ i ∈ Finset.range d, (w (i + 1) + 1) := by
    have h0mem : 0 ∈ Finset.range d := Finset.mem_range.2 (by omega)
    have h0ge : 2 ≤ w (0 + 1) + 1 := Nat.succ_le_succ (hw 1 hd)
    exact h0ge.trans (Finset.single_le_prod' (f := fun i => w (i + 1) + 1)
      (fun _ _ => Nat.succ_le_succ (Nat.zero_le _)) h0mem)
  have hfb_ge4 : 4 ≤ fullBound w d := by
    unfold fullBound; have := hw 0 (Nat.zero_le d); nlinarith
  have hrank_le2 : A.rank ≤ 2 := by simpa using Matrix.rank_le_width A
  have hr1 : A.rank ≤ 1 → (breakPoints (generalNet w A W d c)).Finite ∧
      sectors (generalNet w A W d c) ≤ 2 := fun h => generalNet_rank_le_one w d A h W c
  have hpart1 : (breakPoints (generalNet w A W d c)).Finite ∧
      sectors (generalNet w A W d c) ≤ fullBound w d := by
    rcases le_or_gt A.rank 1 with h1 | h2
    · exact ⟨(hr1 h1).1, (hr1 h1).2.trans (by omega)⟩
    · have hA2 : A.rank = 2 := by omega
      have hb := generalNet_rank_two_bound w d A hA2 W c
      refine ⟨hb.2.2.2.1, hb.2.2.2.2.trans ?_⟩
      unfold fullBound; exact Nat.mul_le_mul_right _ hb.2.2.1
  have hpart3 : A.rank = 2 → ¬ NonParallel A →
      (⋃ i, breakPoints fun z => planarLayer A z i).Finite ∧
      (⋃ i, breakPoints fun z => planarLayer A z i).ncard + 2 ≤ 2 * w 0 ∧
      sectors (generalNet w A W d c) + 2 * ∏ i ∈ Finset.range d, (w (i + 1) + 1) ≤
        fullBound w d := by
    intro hA2 hnp
    have hb := generalNet_rank_two_bound w d A hA2 W c
    refine ⟨hb.1, hb.2.1 hnp, ?_⟩
    unfold fullBound
    have hmul := Nat.mul_le_mul_right (∏ i ∈ Finset.range d, (w (i + 1) + 1)) (hb.2.1 hnp)
    rw [Nat.add_mul] at hmul; omega
  refine ⟨hpart1, fun h1 => ⟨(hr1 h1).2, hfb_ge4⟩, hpart3, fun hnp => ?_⟩
  rcases le_or_gt A.rank 1 with h1 | h2
  · have := (hr1 h1).2; omega
  · have hA2 : A.rank = 2 := by omega
    have h3 := (hpart3 hA2 hnp).2.2; omega

/-! ## Canonical first layer universal bound, rank-one barrier, and necessity of `Qualifies` -/

def canonMatrix {n : ℕ} (t s : Fin n → ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  fun i k => if k = 0 then -(s i * t i) else s i

theorem firstLayer_eq_planarLayer {n : ℕ} (t s : Fin n → ℝ) (z : ℝ × ℝ) :
    firstLayer t s z = planarLayer (canonMatrix t s) z := by
  funext i
  change max 0 (s i * (z.2 - t i * z.1)) = max 0 (-(s i * t i) * z.1 + s i * z.2)
  congr 1; ring

theorem net_eq_generalNet {w : ℕ → ℕ} (t s : Fin (w 0) → ℝ) (W : Weights w) (d : ℕ)
    (c : Fin (w d) → ℝ) : net w t s W d c = generalNet w (canonMatrix t s) W d c := by
  funext z; simp [net, generalNet, firstLayer_eq_planarLayer]

theorem net_finite_and_le_fullBound (w : ℕ → ℕ) (d : ℕ) (hd : 1 ≤ d)
    (hw : ∀ j, j ≤ d → 0 < w j) (t s : Fin (w 0) → ℝ) (W : Weights w) (c : Fin (w d) → ℝ) :
    (breakPoints (net w t s W d c)).Finite ∧ sectors (net w t s W d c) ≤ fullBound w d := by
  rw [net_eq_generalNet]
  exact (arbitrary_first_layer w d hd hw (canonMatrix t s) W c).1

/-- **Layerwise rank-one barrier.** Consider a network of depth `L = d + 1 ≥ 2` with positive
widths, strictly increasing slopes and signs `±1`, and one of its matrices `W j` with `j < d`, the
text's `W_{j+2}`. If this matrix has rank at most one, the network has at most
`4 n₁ ∏_{r ≠ j+2} (n_r + 1)` sectors, the product being over the other layers `2 ≤ r ≤ L`. So if the
layer it feeds has width at least `2` and the network attains the universal bound, the matrix has
rank at least two. -/
theorem rank_one_barrier (w : ℕ → ℕ) (d : ℕ) (hd : 1 ≤ d) (hw : ∀ j, j ≤ d → 0 < w j)
    (t s : Fin (w 0) → ℝ) (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (W : Weights w) (c : Fin (w d) → ℝ) (j : ℕ) (hj : j < d) :
    ((W j).rank ≤ 1 →
      sectors (net w t s W d c) ≤ 4 * w 0 * ∏ i ∈ (Finset.range d).erase j, (w (i + 1) + 1)) ∧
    (2 ≤ w (j + 1) → sectors (net w t s W d c) = fullBound w d → 2 ≤ (W j).rank) := by
  have hpart1 : (W j).rank ≤ 1 →
      sectors (net w t s W d c) ≤ 4 * w 0 * ∏ i ∈ (Finset.range d).erase j, (w (i + 1) + 1) := by
    intro hr1
    by_cases hw0 : w 0 = 1
    · have hA1 : (canonMatrix t s).rank ≤ 1 := by
        calc (canonMatrix t s).rank ≤ w 0 := by simpa using Matrix.rank_le_height (canonMatrix t s)
          _ = 1 := hw0
      rw [net_eq_generalNet]
      have h2 := (generalNet_rank_le_one w d (canonMatrix t s) hA1 W c).2
      have hP : 1 ≤ ∏ i ∈ (Finset.range d).erase j, (w (i + 1) + 1) :=
        Finset.one_le_prod' fun _ _ => by omega
      refine h2.trans ?_
      rw [show 4 * w 0 = 4 by rw [hw0]]; omega
    · have hw0_2 : 2 ≤ w 0 := by have := hw 0 (Nat.zero_le d); omega
      have hUB := UB_tailFrom_rank_le_one w W 0 d (cast (by simp) c) j (Nat.zero_le j)
        (by omega) hr1
      simp only [zero_add, Nat.Ico_zero_eq_range] at hUB
      have hrew : tailFrom w W 0 d (cast (by simp) c) = readout w W d c := by
        funext x; rw [tailFrom_zero_eq_readout]; simp
      rw [hrew] at hUB
      have hcov : unitCircle ⊆ (unitRay (by omega) t '' (Finset.range (2 * w 0) : Set ℕ)) ∪
          ⋃ k ∈ Finset.range (2 * w 0),
            openArc (unitRay (by omega) t k) (unitRay (by omega) t (k + 1)) :=
        (unitCircle_eq_rays_union_arcs hw0_2 ht).subset
      have hb := breakPoints_bound_of_arcs (posHomog_net w t s W d c) (by omega)
        (unitRay (by omega) t) (unitRay_add_two_n (by omega) t)
        (fun k _ => det2_unitRay_pos (by omega) ht (by omega) (by omega)) hcov
        (fun _ => 2 * ∏ i ∈ (Finset.range d).erase j, (w (i + 1) + 1))
        (fun k _ => hUB _ 0 1 zero_le_one (firstLayer_affOn_chord hw0_2 ht k))
      have hsum : ∑ _k ∈ Finset.range (2 * w 0),
          (2 * ∏ i ∈ (Finset.range d).erase j, (w (i + 1) + 1)) =
          4 * w 0 * ∏ i ∈ (Finset.range d).erase j, (w (i + 1) + 1) := by simp; ring
      rw [hsum] at hb
      have hpos : 1 ≤ 4 * w 0 * ∏ i ∈ (Finset.range d).erase j, (w (i + 1) + 1) := by
        have hP : 1 ≤ ∏ i ∈ (Finset.range d).erase j, (w (i + 1) + 1) :=
          Finset.one_le_prod' fun _ _ => by omega
        have := hw 0 (Nat.zero_le d)
        exact Nat.mul_pos (by omega) hP
      exact max_le hpos hb.2
  refine ⟨hpart1, fun hwj hsat => ?_⟩
  by_contra hlt
  have hr1 : (W j).rank ≤ 1 := by omega
  have hb := hpart1 hr1
  rw [hsat] at hb
  unfold fullBound at hb
  have hprod : ∏ i ∈ Finset.range d, (w (i + 1) + 1) =
      (w (j + 1) + 1) * ∏ i ∈ (Finset.range d).erase j, (w (i + 1) + 1) :=
    (Finset.mul_prod_erase (Finset.range d) (fun i => w (i + 1) + 1) (Finset.mem_range.2 hj)).symm
  rw [hprod] at hb
  have hPpos : 1 ≤ ∏ i ∈ (Finset.range d).erase j, (w (i + 1) + 1) :=
    Finset.one_le_prod' fun _ _ => by omega
  have hw0pos : 1 ≤ w 0 := hw 0 (Nat.zero_le d)
  have hA : 1 ≤ w 0 * ∏ i ∈ (Finset.range d).erase j, (w (i + 1) + 1) := Nat.mul_pos hw0pos hPpos
  generalize ∏ i ∈ (Finset.range d).erase j, (w (i + 1) + 1) = Q at hb hA
  have hb' : 2 * (w (j + 1) + 1) * (w 0 * Q) ≤ 4 * (w 0 * Q) := by
    calc _ = 2 * w 0 * ((w (j + 1) + 1) * Q) := by ring
      _ ≤ 4 * w 0 * Q := hb
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_right hb' hA
  omega

/-- Corollary 1.2(3) for the first row of `W₂` alone, followed by the impossibility half of
Proposition 2.4. The proof of Corollary 3.4 begins in this way. -/
theorem qualifies_of_saturation (w : ℕ → ℕ) (d : ℕ) (hd : 1 ≤ d) (hw : ∀ j, j ≤ d → 0 < w j)
    (t s : Fin (w 0) → ℝ) (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (W : Weights w) (c : Fin (w d) → ℝ) (hsat : sectors (net w t s W d c) = fullBound w d) :
    Qualifies (hw 0 (Nat.zero_le d)) s := by
  have hw0_2 : 2 ≤ w 0 := by
    by_contra hlt
    have hw01 : w 0 = 1 := by have := hw 0 (Nat.zero_le d); omega
    have hA1 : (canonMatrix t s).rank ≤ 1 := by
      calc (canonMatrix t s).rank ≤ w 0 := by simpa using Matrix.rank_le_height (canonMatrix t s)
        _ = 1 := hw01
    rw [net_eq_generalNet] at hsat
    have hle2 := (generalNet_rank_le_one w d (canonMatrix t s) hA1 W c).2
    have hge4 := (arbitrary_first_layer w d hd hw (canonMatrix t s) W c).2.1 hA1 |>.2
    omega
  have hn0 : 0 < w 0 := by omega
  have hw1 : 0 < w 1 := hw 1 hd
  refine (exists_alternating_iff hn0 ht hs).1 ⟨W 0 ⟨0, hw1⟩, fun k => ?_⟩
  by_contra hnonneg; push Not at hnonneg
  let k₀ := k % (2 * w 0)
  have hk₀lt : k₀ < 2 * w 0 := Nat.mod_lt k (by omega)
  have hmod_r : ∀ m, ray hn0 t (m % (2 * w 0)) = ray hn0 t m := by
    intro m
    have hdiv := Nat.div_add_mod m (2 * w 0)
    have hstep : ∀ q r, ray hn0 t (r + 2 * w 0 * q) = ray hn0 t r := by
      intro q r; induction q with
      | zero => simp
      | succ q ih =>
        rw [show r + 2 * w 0 * (q + 1) = (r + 2 * w 0 * q) + 2 * w 0 by ring, ray_add_two_n, ih]
    conv_rhs => rw [← hdiv, add_comm]
    exact (hstep (m / (2 * w 0)) (m % (2 * w 0))).symm
  have hnonneg₀ : 0 ≤ (W 0 ⟨0, hw1⟩ ⬝ᵥ firstLayer t s (unitRay hn0 t k₀)) *
      (W 0 ⟨0, hw1⟩ ⬝ᵥ firstLayer t s (unitRay hn0 t (k₀ + 1))) := by
    have hk1 : ray hn0 t k₀ = ray hn0 t k := hmod_r k
    have hk2 : ray hn0 t (k₀ + 1) = ray hn0 t (k + 1) := by
      rw [← hmod_r (k₀ + 1), ← hmod_r (k + 1)]; congr 1; simp [k₀, Nat.add_mod]
    have hdot_scale : ∀ m, W 0 ⟨0, hw1⟩ ⬝ᵥ firstLayer t s (unitRay hn0 t m) =
        (euclidNorm (ray hn0 t m))⁻¹ * (∑ i, W 0 ⟨0, hw1⟩ i * firstLayer t s (ray hn0 t m) i) := by
      intro m; unfold unitRay
      rw [firstLayer_homog t s (inv_nonneg.2 (euclidNorm_pos (ray_ne_zero hn0 t m)).le),
        dotProduct_smul, smul_eq_mul, dotProduct]
    rw [hdot_scale k₀, hdot_scale (k₀ + 1), hk1, hk2]
    have hp1 : 0 < (euclidNorm (ray hn0 t k))⁻¹ := inv_pos.2 (euclidNorm_pos (ray_ne_zero hn0 t k))
    have hp2 : 0 < (euclidNorm (ray hn0 t (k + 1)))⁻¹ :=
      inv_pos.2 (euclidNorm_pos (ray_ne_zero hn0 t (k + 1)))
    rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_pos hp1 hp2).le hnonneg
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let P2 := ∏ i ∈ Finset.Ico 1 (1 + e), (w (i + 1) + 1)
  have hP2_pos : 1 ≤ P2 := Finset.one_le_prod' fun _ _ => by omega
  let c' : Fin (w (1 + e)) → ℝ := cast (by rw [add_comm]) c
  have hG2 : UB (tailFrom w W 1 e c') P2 := UB_tailFrom w W 1 e c'
  have hrew : net w t s W (e + 1) c = fun z => tailFrom w W 1 e c' (layer (W 0) (firstLayer t s z)) := by
    funext z
    exact (tailFrom_hiddenLayer w W (q := 1) (r := e) (by omega) (cast_heq _ _)
      (firstLayer t s z)).symm
  let N : ℕ → ℕ := fun m => if m = k₀ then w 1 * P2 else (w 1 + 1) * P2
  have hfew : ∀ m < 2 * w 0,
      Few (net w t s W (e + 1) c ∘ chord (unitRay hn0 t m) (unitRay hn0 t (m + 1))) 0 1 (N m) := by
    intro m _
    rw [hrew]
    have hon := hG2.layer_on (W 0) zero_le_one (firstLayer_affOn_chord (s := s) hw0_2 ht m)
    dsimp [N]
    split_ifs with hm
    · refine hon.2 ⟨⟨0, hw1⟩, ?_⟩
      rw [hm]; simpa [chord] using hnonneg₀
    · exact hon.1
  have hcov : unitCircle ⊆ (unitRay hn0 t '' (Finset.range (2 * w 0) : Set ℕ)) ∪
      ⋃ m ∈ Finset.range (2 * w 0), openArc (unitRay hn0 t m) (unitRay hn0 t (m + 1)) :=
    (unitCircle_eq_rays_union_arcs hw0_2 ht).subset
  have hb := breakPoints_bound_of_arcs (posHomog_net w t s W (e + 1) c) (by omega)
    (unitRay hn0 t) (unitRay_add_two_n hn0 t)
    (fun m _ => det2_unitRay_pos hn0 ht (by omega) (by omega)) hcov N hfew
  have hsum_lt : ∑ m ∈ Finset.range (2 * w 0), N m < fullBound w (e + 1) := by
    have hfb : fullBound w (e + 1) = ∑ _m ∈ Finset.range (2 * w 0), ((w 1 + 1) * P2) := by
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, fullBound, P2]
      have hprod : ∏ i ∈ Finset.range (e + 1), (w (i + 1) + 1) =
          (w 1 + 1) * ∏ i ∈ Finset.Ico 1 (1 + e), (w (i + 1) + 1) := by
        rw [Finset.prod_range_succ']
        have hshift : ∏ i ∈ Finset.range e, (w (i + 1 + 1) + 1) =
            ∏ i ∈ Finset.Ico 1 (1 + e), (w (i + 1) + 1) := by
          refine Finset.prod_bij (fun i _ => i + 1) (fun i hi => Finset.mem_Ico.2 ⟨by omega, by
              have := Finset.mem_range.1 hi; omega⟩)
            (fun a _ b _ h => by omega)
            (fun b hb => ⟨b - 1, Finset.mem_range.2 (by have := Finset.mem_Ico.1 hb; omega),
              by have := Finset.mem_Ico.1 hb; omega⟩)
            (fun i _ => rfl)
        rw [hshift, mul_comm]
      rw [hprod]
    rw [hfb]
    refine Finset.sum_lt_sum (fun m _ => by dsimp [N]; split_ifs <;> nlinarith)
      ⟨k₀, Finset.mem_range.2 hk₀lt, by simp [N]; nlinarith⟩
  have hfb_ge4 : 4 ≤ fullBound w (e + 1) := by
    unfold fullBound
    nlinarith [Finset.one_le_prod' (s := Finset.range (e + 1)) (f := fun i => w (i + 1) + 1) (fun _ _ => by omega)]
  unfold sectors at hsat; omega

/-! ## Proposition 3.3(1–3): Narrow-width upper bounds (last width 1, intermediate widths 1, 2) -/

/-- The base case of `exists_hiddenLayer_angleSet`: the angles of the first-layer rays. -/
theorem exists_firstLayer_angleSet {n : ℕ} (hw0 : 2 ≤ n) (t s : Fin n → ℝ) (ht : StrictMono t) :
    ∃ S : Finset ℝ, 4 ≤ S.card ∧ S.card ≤ 2 * n ∧ (∀ φ ∈ S, φ ∈ Ico 0 (2 * Real.pi)) ∧
      (∀ (hS : 0 < S.card) k, angExt S hS (k + 1) - angExt S hS k < Real.pi) ∧
      ∀ (hS : 0 < S.card) k, k < S.card →
        AffOn (fun lam => firstLayer t s (chord (dirExt S hS k) (dirExt S hS (k + 1)) lam)) 0 1 := by
  classical
  have hn0 : 0 < n := by omega
  let S : Finset ℝ := (Finset.range (2 * n)).image fun k => angleOf (unitRay hn0 t k)
  have hinj : Set.InjOn (fun k => angleOf (unitRay hn0 t k)) (Finset.range (2 * n) : Set ℕ) := by
    intro a ha b hb heq
    have heq' : angleOf (unitRay hn0 t a) = angleOf (unitRay hn0 t b) := heq
    exact unitRay_injOn hn0 ht ha hb (by
      rw [← direction_angleOf (unitRay_mem_unitCircle hn0 t a),
          ← direction_angleOf (unitRay_mem_unitCircle hn0 t b), heq'])
  have hScard : S.card = 2 * n := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hIco : ∀ φ ∈ S, φ ∈ Ico 0 (2 * Real.pi) := fun φ hφ => by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hφ
    exact angleOf_mem_Ico (unitRay_mem_unitCircle hn0 t k)
  have hsymm : ∀ φ ∈ S, angleOf (-direction φ) ∈ S := fun φ hφ => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hφ
    rw [direction_angleOf (unitRay_mem_unitCircle hn0 t m)]
    refine Finset.mem_image.2 ⟨(m + n) % (2 * n), Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
    congr 1
    have hmod : unitRay hn0 t ((m + n) % (2 * n)) = unitRay hn0 t (m + n) := by
      have hdiv := Nat.div_add_mod (m + n) (2 * n)
      have hst : ∀ q r, unitRay hn0 t (r + 2 * n * q) = unitRay hn0 t r := by
        intro q r; induction q with
        | zero => simp
        | succ q ih => rw [show r + 2 * n * (q + 1) = (r + 2 * n * q) + 2 * n by ring,
            unitRay_add_two_n, ih]
      conv_rhs => rw [← hdiv, add_comm]
      exact (hst _ _).symm
    rw [hmod]; unfold unitRay
    rw [ray_add_n, show euclidNorm (-ray hn0 t m) = euclidNorm (ray hn0 t m) by simp [euclidNorm], smul_neg]
  have hgap : ∀ (hS : 0 < S.card) k, angExt S hS (k + 1) - angExt S hS k < Real.pi :=
    fun _ k => gap_lt_pi_of_symm (by omega) hIco hsymm k
  refine ⟨S, by omega, by simp [hScard], hIco, hgap, fun hS k hk => ?_⟩
  -- On each arc of S, firstLayer t s is affine on the chord (same argument: no zero of y - t_i x in openArc!)
  let p0 := dirExt S hS k
  let p1 := dirExt S hS (k + 1)
  have hmono := angExt_strictMono S hS hIco
  have hdet : 0 < det2 p0 p1 := by
    simp only [p0, p1, dirExt, det2_direction]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hmono (Nat.lt_succ_self k)]) (hgap hS k)
  refine AffOn.of_coord fun i => ?_
  have haff1 : AffOn₁ (fun lam => s i * ((chord p0 p1 lam).2 - t i * (chord p0 p1 lam).1)) 0 1 :=
    ⟨s i * (p0.2 - t i * p0.1), s i * ((p1.2 - t i * p1.1) - (p0.2 - t i * p0.1)),
      fun lam _ => by simp [chord]; ring⟩
  refine haff1.relu (haff1.signOn_of_ends zero_le_one ?_)
  by_contra hneg; push Not at hneg
  have h0c : chord p0 p1 0 = p0 := by simp [chord]
  have h1c : chord p0 p1 1 = p1 := by simp [chord]
  rw [h0c, h1c] at hneg
  let a0 := s i * (p0.2 - t i * p0.1)
  let a1 := s i * (p1.2 - t i * p1.1)
  have hsi : s i ≠ 0 := fun h => by simp [a0, h] at hneg
  have ha_ne : a0 - a1 ≠ 0 := fun heq => by
    have h01 : a0 = a1 := by linarith
    have hneg' : a0 * a1 < 0 := hneg
    rw [h01] at hneg'; exact absurd hneg' (not_lt.2 (mul_self_nonneg a1))
  let lam := a0 / (a0 - a1)
  have hlam : lam ∈ Ioo 0 1 := by
    rcases mul_neg_iff.1 hneg with ⟨hp, hl⟩ | ⟨hl, hp⟩
    · exact ⟨div_pos hp (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    · exact ⟨div_pos_of_neg_of_neg hl (by linarith), (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
  let z := chordProj p0 p1 lam
  have hz_arc : z ∈ openArc p0 p1 := chordProj_mem_openArc hdet hlam
  have hz_dot : z.2 - t i * z.1 = 0 := by
    have hch : s i * ((chord p0 p1 lam).2 - t i * (chord p0 p1 lam).1) = 0 := by
      have : s i * ((chord p0 p1 lam).2 - t i * (chord p0 p1 lam).1) = (1 - lam) * a0 + lam * a1 := by
        simp only [chord, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, a0, a1]
        ring
      rw [this]; dsimp [lam]; field_simp [ha_ne]; ring
    have hch' : (chord p0 p1 lam).2 - t i * (chord p0 p1 lam).1 = 0 :=
      (mul_eq_zero.1 hch).resolve_left hsi
    simp only [z, chordProj, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show (euclidNorm _)⁻¹ * (chord p0 p1 lam).2 - t i * ((euclidNorm _)⁻¹ * (chord p0 p1 lam).1) =
        (euclidNorm _)⁻¹ * ((chord p0 p1 lam).2 - t i * (chord p0 p1 lam).1) by ring, hch', mul_zero]
  -- z = unitRay i or unitRay (i + n), so angleOf z ∈ S!
  have hz_S : angleOf z ∈ S := by
    have hdet0 : det2 (unitRay hn0 t i.1) z = 0 := by
      unfold unitRay; rw [det2_smul_left, ← sub_slope_eq_det2_ray hn0 t i z, hz_dot, mul_zero]
    have hz1 : z.1 ^ 2 + z.2 ^ 2 = 1 := hz_arc.1
    have hu1 : (unitRay hn0 t i.1).1 ^ 2 + (unitRay hn0 t i.1).2 ^ 2 = 1 :=
      unitRay_mem_unitCircle hn0 t i.1
    rcases eq_or_eq_neg_of_det2_zero hu1 hz1 hdet0 with heq | heq
    · rw [heq]; exact Finset.mem_image.2 ⟨i.1, Finset.mem_range.2 (by omega), rfl⟩
    · have hanti : unitRay hn0 t (i.1 + n) = -unitRay hn0 t i.1 := by
        unfold unitRay; rw [ray_add_n, show euclidNorm (-ray hn0 t i.1) = euclidNorm (ray hn0 t i.1) by
          simp [euclidNorm], smul_neg]
      rw [heq, ← hanti]
      exact Finset.mem_image.2 ⟨i.1 + n, Finset.mem_range.2 (by omega), rfl⟩
  obtain ⟨φ, hφ, hφeq⟩ := exists_angle_in_Ico (angExt S hS k) hz_arc.1
  have hd1 : 0 < Real.sin (φ - angExt S hS k) := by
    have h : 0 < det2 (direction (angExt S hS k)) z := hz_arc.2.1
    rwa [← hφeq, det2_direction] at h
  have hd2 : 0 < Real.sin (angExt S hS (k + 1) - φ) := by
    have h : 0 < det2 z (direction (angExt S hS (k + 1))) := hz_arc.2.2
    rwa [← hφeq, det2_direction] at h
  obtain ⟨hgt0, hlt1⟩ := angle_mem_Ioo_of_sin_pos (hmono (Nat.lt_succ_self k)) hφ hd1 hd2
  exact no_mem_in_open_gap hS hIco k hgt0 hlt1 (hφeq.symm ▸ hz_S)

/-- The points `Z_j` of Section 1 as a finite set of angles. Proposition 3.3(1) needs the points
themselves and not only their number. -/
theorem exists_hiddenLayer_angleSet (w : ℕ → ℕ) (e : ℕ) (hw0 : 2 ≤ w 0)
    (t s : Fin (w 0) → ℝ) (ht : StrictMono t) (W : Weights w) :
    ∃ S : Finset ℝ,
      4 ≤ S.card ∧ S.card ≤ 2 * w 0 * ∏ i ∈ Finset.range e, (w (i + 1) + 1) ∧
      (∀ φ ∈ S, φ ∈ Ico 0 (2 * Real.pi)) ∧
      (∀ (hS : 0 < S.card) k, angExt S hS (k + 1) - angExt S hS k < Real.pi) ∧
      ∀ (hS : 0 < S.card) k, k < S.card →
        AffOn (fun lam => hiddenLayer w W (firstLayer t s
          (chord (dirExt S hS k) (dirExt S hS (k + 1)) lam)) e) 0 1 := by
  classical
  have hn0 : 0 < w 0 := by omega
  induction e with
  | zero =>
    obtain ⟨S, h1, h2, h3, h4, h5⟩ := exists_firstLayer_angleSet hw0 t s ht
    exact ⟨S, h1, by simpa using h2, h3, h4, h5⟩
  | succ e ih =>
    obtain ⟨S, hS4, hSub, hIco, hgap, haff⟩ := ih
    have hSpos : 0 < S.card := by omega
    -- On each arc k < S.card, collect interior zeros of W e via AffOn.exists_cuts!
    have hcuts : ∀ k : Fin S.card, ∃ Z : Finset ℝ, Z.card ≤ w (e + 1) ∧
        (∀ z ∈ Z, z ∈ Ioo 0 1) ∧
        ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → (∀ z ∈ Z, ¬ (a < z ∧ z < b)) →
          ∀ i : Fin (w (e + 1)), SignOn (fun lam => (W e i) ⬝ᵥ
            hiddenLayer w W (firstLayer t s (chord (dirExt S hSpos k.1) (dirExt S hSpos (k.1 + 1)) lam)) e) a b := by
      intro k
      have hk := haff hSpos k.1 k.2
      choose Zi hZ1 _ hZ3 hZ4 using fun i => (hk.dot (W e i)).exists_zero zero_le_one
      refine ⟨Finset.univ.biUnion Zi, ?_, ?_, ?_⟩
      · calc _ ≤ ∑ i, (Zi i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin (w (e + 1)), 1 := Finset.sum_le_sum fun i _ => hZ1 i
          _ = w (e + 1) := by simp
      · intro z hz; obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.1 hz; exact (hZ3 i z hzi).1
      · intro a b ha hab hb hfree i
        exact hZ4 i a b ha hab hb fun z hz => hfree z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩)
    choose Zk hZk_card hZk_Ioo hZk_sign using hcuts
    let newAng : Finset ℝ := Finset.univ.biUnion fun k : Fin S.card =>
      (Zk k).image fun z => angleOf (chordProj (dirExt S hSpos k.1) (dirExt S hSpos (k.1 + 1)) z)
    let S' := S ∪ newAng
    have hsub : S ⊆ S' := Finset.subset_union_left
    have hS'card_ge : 4 ≤ S'.card := hS4.trans (Finset.card_le_card hsub)
    have hS'card_le : S'.card ≤ 2 * w 0 * ∏ i ∈ Finset.range (e + 1), (w (i + 1) + 1) := by
      have hnew_le : newAng.card ≤ S.card * w (e + 1) := by
        calc newAng.card ≤ ∑ k : Fin S.card, ((Zk k).image _).card := Finset.card_biUnion_le
          _ ≤ ∑ k : Fin S.card, (Zk k).card := Finset.sum_le_sum fun k _ => Finset.card_image_le
          _ ≤ ∑ _k : Fin S.card, w (e + 1) := Finset.sum_le_sum fun k _ => hZk_card k
          _ = S.card * w (e + 1) := by simp
      have h1 : S'.card ≤ S.card * (w (e + 1) + 1) := by
        calc S'.card ≤ S.card + newAng.card := Finset.card_union_le S newAng
          _ ≤ S.card + S.card * w (e + 1) := Nat.add_le_add_left hnew_le _
          _ = S.card * (w (e + 1) + 1) := by ring
      rw [Finset.prod_range_succ, ← mul_assoc]
      exact h1.trans (Nat.mul_le_mul_right _ hSub)
    have hmono := angExt_strictMono S hSpos hIco
    have hdetS : ∀ k : Fin S.card, 0 < det2 (dirExt S hSpos k.1) (dirExt S hSpos (k.1 + 1)) := fun k => by
      simp only [dirExt, det2_direction]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hmono (Nat.lt_succ_self k.1)]) (hgap hSpos k.1)
    have hIco' : ∀ φ ∈ S', φ ∈ Ico 0 (2 * Real.pi) := by
      intro φ hφ
      rcases Finset.mem_union.1 hφ with h1 | h2
      · exact hIco φ h1
      · obtain ⟨k, _, hφk⟩ := Finset.mem_biUnion.1 h2
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hφk
        exact angleOf_mem_Ico (inv_euclidNorm_smul_mem (chord_ne_zero (hdetS k)))
    have href := refine_angle_set hSpos hsub hIco' (hgap hSpos)
    refine ⟨S', hS'card_ge, hS'card_le, hIco', fun _ m => href.1 m, fun hS' m hm => ?_⟩
    obtain ⟨k, hk, a, b, c₁, c₂, ha, hab, hb, hc₁, hc₂, hp', hq', hno_in⟩ := href.2 m hm
    -- hiddenLayer e is positively homogeneous, so affOn_subarc_of_homog gives AffOn of hiddenLayer e on arc m!
    have hhom_e : ∀ (r : ℝ) (z : ℝ × ℝ), 0 ≤ r →
        hiddenLayer w W (firstLayer t s (r • z)) e = r • hiddenLayer w W (firstLayer t s z) e :=
      fun r z hr => by rw [firstLayer_homog t s hr, hiddenLayer_homog w W e hr]
    have haff_e := affOn_subarc_of_homog (h := fun z => hiddenLayer w W (firstLayer t s z) e) hhom_e ha hab hb hc₁ hc₂ hp' hq' (haff hSpos k hk)
    -- And no point of Zk ⟨k, hk⟩ lies in (a, b), because its projected angle is in S'!
    have hfree : ∀ z ∈ Zk ⟨k, hk⟩, ¬ (a < z ∧ z < b) := by
      intro z hz hzab
      apply hno_in z hzab
      exact Finset.mem_union_right S (Finset.mem_biUnion.2 ⟨⟨k, hk⟩, Finset.mem_univ _,
        Finset.mem_image.2 ⟨z, hz, rfl⟩⟩)
    -- Therefore every row i of W e has constant weak sign on chord (dirExt S' m) (dirExt S' (m+1))!
    refine haff_e.layer (W e) fun i => ?_
    have hsign_ab := hZk_sign ⟨k, hk⟩ a b ha hab.le hb hfree i
    have hdot_rel : ∀ lam ∈ Icc 0 1, ∃ c : ℝ, 0 < c ∧ ∃ mu ∈ Icc a b,
        W e i ⬝ᵥ hiddenLayer w W (firstLayer t s (chord (dirExt S' hS' m) (dirExt S' hS' (m + 1)) lam)) e =
        c * (W e i ⬝ᵥ hiddenLayer w W (firstLayer t s (chord (dirExt S hSpos k) (dirExt S hSpos (k + 1)) mu)) e) := by
      intro lam hlam
      have hA : 0 ≤ (1 - lam) * c₁ := mul_nonneg (by linarith [hlam.2]) hc₁.le
      have hB : 0 ≤ lam * c₂ := mul_nonneg hlam.1 hc₂.le
      have hden : 0 < (1 - lam) * c₁ + lam * c₂ := by
        rcases hlam.1.eq_or_lt with h0 | h0
        · rw [← h0]; simpa using hc₁
        · exact add_pos_of_nonneg_of_pos hA (mul_pos h0 hc₂)
      let mu := ((1 - lam) * c₁ * a + lam * c₂ * b) / ((1 - lam) * c₁ + lam * c₂)
      have hmu_lo : a ≤ mu := by dsimp [mu]; rw [le_div_iff₀ hden]; nlinarith [mul_le_mul_of_nonneg_left hab.le hB]
      have hmu_hi : mu ≤ b := by dsimp [mu]; rw [div_le_iff₀ hden]; nlinarith [mul_le_mul_of_nonneg_left hab.le hA]
      have hch : chord (dirExt S' hS' m) (dirExt S' hS' (m + 1)) lam =
          ((1 - lam) * c₁ + lam * c₂) • chord (dirExt S hSpos k) (dirExt S hSpos (k + 1)) mu := by
        rw [chord, hp', hq', smul_smul, smul_smul]
        have h1m : 1 - mu = ((1 - lam) * c₁ * (1 - a) + lam * c₂ * (1 - b)) / ((1 - lam) * c₁ + lam * c₂) := by
          dsimp [mu]; field_simp [hden.ne']; ring
        ext <;> simp only [chord, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h1m] <;>
          dsimp [mu] <;> field_simp [hden.ne'] <;> ring
      refine ⟨(1 - lam) * c₁ + lam * c₂, hden, mu, ⟨hmu_lo, hmu_hi⟩, ?_⟩
      rw [hch, hhom_e _ _ hden.le, dotProduct_smul, smul_eq_mul]
    rcases hsign_ab with hpos | hneg
    · left; intro lam hlam
      obtain ⟨c, hc, mu, hmu, heq⟩ := hdot_rel lam hlam
      exact le_of_le_of_eq (mul_nonneg hc.le (hpos mu hmu)) heq.symm
    · right; intro lam hlam
      obtain ⟨c, hc, mu, hmu, heq⟩ := hdot_rel lam hlam
      exact le_of_eq_of_le heq (mul_nonpos_of_nonneg_of_nonpos hc.le (hneg mu hmu))

/-- Proposition 3.3(1). -/
theorem last_width_one_ub (w : ℕ → ℕ) (e : ℕ) (hw : ∀ j, j ≤ e + 1 → 0 < w j)
    (t s : Fin (w 0) → ℝ) (ht : StrictMono t) (h1 : w (e + 1) = 1)
    (W : Weights w) (c : Fin (w (e + 1)) → ℝ) :
    sectors (net w t s W (e + 1) c) ≤ 3 * w 0 * ∏ i ∈ Finset.range e, (w (i + 1) + 1) := by
  classical
  by_cases hw0 : w 0 = 1
  · have hA1 : (canonMatrix t s).rank ≤ 1 := by
      calc (canonMatrix t s).rank ≤ w 0 := by simpa using Matrix.rank_le_height (canonMatrix t s)
        _ = 1 := hw0
    rw [net_eq_generalNet]
    have h2 := (generalNet_rank_le_one w (e + 1) (canonMatrix t s) hA1 W c).2
    have hP : 1 ≤ ∏ i ∈ Finset.range e, (w (i + 1) + 1) := Finset.one_le_prod' fun _ _ => by omega
    refine h2.trans ?_
    rw [show 3 * w 0 = 3 by rw [hw0]]; omega
  have hw0_2 : 2 ≤ w 0 := by have := hw 0 (Nat.zero_le _); omega
  obtain ⟨S, hS4, hSub, hIco, hgap, haff⟩ := exists_hiddenLayer_angleSet w e hw0_2 t s ht W
  have hSpos : 0 < S.card := by omega
  let M := S.card
  let p : ℕ → ℝ × ℝ := dirExt S hSpos
  have hp_per : ∀ k, p (k + M) = p k := dirExt_add_card S hSpos
  have hmono := angExt_strictMono S hSpos hIco
  have hp_det : ∀ k < M, 0 < det2 (p k) (p (k + 1)) := fun k _ => by
    simp only [p, dirExt, det2_direction]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hmono (Nat.lt_succ_self k)]) (hgap hSpos k)
  let i0 : Fin (w (e + 1)) := ⟨0, by omega⟩
  let g : ℝ × ℝ → ℝ := fun z => W e i0 ⬝ᵥ hiddenLayer w W (firstLayer t s z) e
  have hf_eq : net w t s W (e + 1) c = fun z => c i0 * max 0 (g z) := by
    funext z
    simp only [net, readout, hiddenLayer, layer, g, Matrix.mulVec]
    rw [Finset.sum_eq_single i0]
    · intro j _ hji; exfalso; apply hji; ext; omega
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hg_cont : Continuous g := by
    unfold g dotProduct
    refine continuous_finset_sum _ fun j _ => continuous_const.mul
      ((continuous_apply j).comp ((hiddenLayer_continuous w W e).comp (firstLayer_continuous t s)))
  -- Partition range M into P (g > 0), N_- (g < 0), Z_0 (g = 0), and crossing edges E_pm
  let Pset := (Finset.range M).filter fun k => 0 < g (p k)
  let Nset := (Finset.range M).filter fun k => g (p k) < 0
  let Zset := (Finset.range M).filter fun k => g (p k) = 0
  let Epm := (Finset.range M).filter fun k => g (p k) * g (p (k + 1)) < 0
  -- No point p k with k ∈ Nset is a break point of f (since g < 0 near p k so f = 0 near p k!)
  have hN_not_bp : ∀ k ∈ Nset, p k ∉ breakPoints (net w t s W (e + 1) c) := by
    intro k hk hbp
    have hneg : g (p k) < 0 := (Finset.mem_filter.1 hk).2
    apply hbp.2
    refine ⟨0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (hg_cont.tendsto (p k) (Iio_mem_nhds hneg))] with z hz
    replace hz : g z < 0 := hz
    rw [hf_eq]; simp [max_eq_left hz.le]
  -- On each open arc k < M: if k ∉ Epm then g has constant weak sign on chord, so 0 break points!
  -- If k ∈ Epm then g has at most 1 zero on chord, so ≤ 1 break point!
  have harc_card : ∀ k < M, (breakPoints (net w t s W (e + 1) c) ∩ openArc (p k) (p (k + 1))).Finite ∧
      (breakPoints (net w t s W (e + 1) c) ∩ openArc (p k) (p (k + 1))).ncard ≤
        if k ∈ Epm then 1 else 0 := by
    intro k hk
    have haff_g : AffOn₁ (fun lam => g (chord (p k) (p (k + 1)) lam)) 0 1 :=
      (haff hSpos k hk).dot (W e i0)
    have hUBc : UB (fun x : Fin 1 → ℝ => c i0 * x 0) 1 := by
      have := UB.dot (fun _ : Fin 1 => c i0)
      simpa [dotProduct, Fin.sum_univ_one] using this
    have hcomp : (net w t s W (e + 1) c) ∘ chord (p k) (p (k + 1)) =
        fun lam => c i0 * max 0 (g (chord (p k) (p (k + 1)) lam)) := by
      funext lam; simp [hf_eq]
    by_cases hcross : k ∈ Epm
    · rw [if_pos hcross]
      obtain ⟨Z, hZ1, _, hZmem, hZsign⟩ := haff_g.exists_zero zero_le_one
      have hZcc : ∀ z ∈ Z, z ∈ Icc 0 1 := fun z hz => ⟨(hZmem z hz).1.1.le, (hZmem z hz).1.2.le⟩
      have hfew : Few (net w t s W (e + 1) c ∘ chord (p k) (p (k + 1))) 0 1 2 := by
        rw [hcomp]
        have key := partition_bound (R := Few fun lam => c i0 * max 0 (g (chord (p k) (p (k + 1)) lam)))
          (fun _ _ _ _ _ _ _ => Few.join) (N := 1) Z 0 1 zero_le_one hZcc
          (fun a' b' ha hab' hb hfree => by
            obtain ⟨a0, b0, hab0⟩ := (haff_g.mono ha hb).relu (hZsign a' b' ha hab' hb hfree)
            exact Few.of_affine (a := c i0 * a0) (b := c i0 * b0) fun x hx => by
              have h := hab0 x ⟨hx.1.le, hx.2.le⟩
              dsimp only at h ⊢
              rw [h]; ring)
        exact key.mono (by omega)
      have hb := breakPoints_inter_openArc_finite_and_card (posHomog_net w t s W (e + 1) c)
        (hp_det k hk) hfew
      exact ⟨hb.1, by omega⟩
    · rw [if_neg hcross]
      have hnn : 0 ≤ g (chord (p k) (p (k + 1)) 0) * g (chord (p k) (p (k + 1)) 1) := by
        simp only [chord, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
        simp only [Epm, Finset.mem_filter, Finset.mem_range, hk, true_and, not_lt] at hcross
        exact hcross
      have hfew : Few (net w t s W (e + 1) c ∘ chord (p k) (p (k + 1))) 0 1 1 := by
        rw [hcomp]
        obtain ⟨a0, b0, hab0⟩ := haff_g.relu (haff_g.signOn_of_ends zero_le_one hnn)
        exact Few.of_affine (a := c i0 * a0) (b := c i0 * b0) fun x hx => by
          have h := hab0 x ⟨hx.1.le, hx.2.le⟩
          dsimp only at h ⊢
          rw [h]; ring
      have hb := breakPoints_inter_openArc_finite_and_card (posHomog_net w t s W (e + 1) c)
        (hp_det k hk) hfew
      exact ⟨hb.1, by omega⟩
  -- Bound (breakPoints f).ncard ≤ Pset.card + Zset.card + Epm.card!
  have hbp_sub : breakPoints (net w t s W (e + 1) c) ⊆
      (p '' ((Pset ∪ Zset : Finset ℕ) : Set ℕ)) ∪
      ⋃ k ∈ Finset.range M, (breakPoints (net w t s W (e + 1) c) ∩ openArc (p k) (p (k + 1))) := by
    intro z hz
    rcases unitCircle_cover_of_angExt hSpos hIco (hgap hSpos) hz.1 with ⟨k, hk, rfl⟩ | h2
    · left
      have hkM : k < M := Finset.mem_range.1 hk
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.coe_union, mem_union, Finset.mem_coe, Pset, Zset, Finset.mem_filter,
        Finset.mem_range, hkM, true_and]
      rcases lt_trichotomy (g (p k)) 0 with hneg | hzero | hpos
      · exact absurd hz (hN_not_bp k (Finset.mem_filter.2 ⟨Finset.mem_range.2 hkM, hneg⟩))
      · exact Or.inr hzero
      · exact Or.inl hpos
    · obtain ⟨k, hk, harc⟩ := mem_iUnion₂.1 h2
      exact Or.inr (mem_biUnion hk ⟨hz, harc⟩)
  have hfin1 : (p '' ((Pset ∪ Zset : Finset ℕ) : Set ℕ)).Finite := (Finset.finite_toSet _).image p
  have hfin2 : (⋃ k ∈ Finset.range M,
      (breakPoints (net w t s W (e + 1) c) ∩ openArc (p k) (p (k + 1)))).Finite :=
    (Finset.finite_toSet _).biUnion fun k hk => (harc_card k (Finset.mem_range.1 hk)).1
  have hncard_le : (breakPoints (net w t s W (e + 1) c)).ncard ≤
      Pset.card + Zset.card + Epm.card := by
    have h1 := Set.ncard_le_ncard hbp_sub (hfin1.union hfin2)
    have h2 := Set.ncard_union_le (p '' ((Pset ∪ Zset : Finset ℕ) : Set ℕ))
      (⋃ k ∈ Finset.range M,
        (breakPoints (net w t s W (e + 1) c) ∩ openArc (p k) (p (k + 1))))
    have h3 : (p '' ((Pset ∪ Zset : Finset ℕ) : Set ℕ)).ncard ≤ Pset.card + Zset.card := by
      calc _ ≤ ((Pset ∪ Zset : Finset ℕ) : Set ℕ).ncard := Set.ncard_image_le (Finset.finite_toSet _)
        _ = (Pset ∪ Zset).card := Set.ncard_coe_finset _
        _ ≤ Pset.card + Zset.card := Finset.card_union_le Pset Zset
    have h4 : (⋃ k ∈ Finset.range M,
        (breakPoints (net w t s W (e + 1) c) ∩ openArc (p k) (p (k + 1)))).ncard ≤ Epm.card := by
      have haux : ∀ T : Finset ℕ, (∀ k ∈ T, k < M) →
          (⋃ k ∈ T, (breakPoints (net w t s W (e + 1) c) ∩ openArc (p k) (p (k + 1)))).ncard ≤
            ∑ k ∈ T, if k ∈ Epm then 1 else 0 := by
        intro T
        induction T using Finset.induction with
        | empty => intro _; simp
        | insert a T ha ih =>
          intro hT
          rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add
            (harc_card a (hT a (Finset.mem_insert_self _ _))).2
            (ih fun k hk => hT k (Finset.mem_insert_of_mem hk)))
      calc _ ≤ ∑ k ∈ Finset.range M, if k ∈ Epm then 1 else 0 :=
            haux (Finset.range M) fun k hk => Finset.mem_range.1 hk
        _ = ((Finset.range M).filter (· ∈ Epm)).card := by simp [Finset.card_filter]
        _ = Epm.card := by
            congr 1; ext k; simp only [Finset.mem_filter, Epm, Finset.mem_range]; tauto
    omega
  -- Cycle counting: Pset.card + Nset.card + Zset.card = M, Epm.card ≤ 2 * Pset.card, Epm.card ≤ 2 * Nset.card!
  have hpart : Pset.card + Nset.card + Zset.card = M := by
    have hdisj1 : Disjoint Pset Nset := Finset.disjoint_filter.2 fun k _ h1 h2 => by linarith
    have hdisj2 : Disjoint (Pset ∪ Nset) Zset := Finset.disjoint_left.2 fun k hk1 hk2 => by
      have hz := (Finset.mem_filter.1 hk2).2
      rcases Finset.mem_union.1 hk1 with hp | hn
      · linarith [(Finset.mem_filter.1 hp).2]
      · linarith [(Finset.mem_filter.1 hn).2]
    have hunion : Pset ∪ Nset ∪ Zset = Finset.range M := by
      ext k; simp only [Finset.mem_union, Pset, Nset, Zset, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro hk
        rcases lt_trichotomy (g (p k)) 0 with h | h | h
        · exact Or.inl (Or.inr ⟨hk, h⟩)
        · exact Or.inr ⟨hk, h⟩
        · exact Or.inl (Or.inl ⟨hk, h⟩)
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
      hunion, Finset.card_range]
  have hEpm_le_P : Epm.card ≤ 2 * Pset.card := by
    -- Split Epm into {k ∈ Epm | g (p k) > 0} (⊆ Pset) and {k ∈ Epm | g (p (k+1)) > 0} (maps injectively into Pset via (k+1)%M!)
    let E1 := Epm.filter fun k => 0 < g (p k)
    let E2 := Epm.filter fun k => 0 < g (p (k + 1))
    have hcovE : Epm ⊆ E1 ∪ E2 := by
      intro k hk
      have hneg := (Finset.mem_filter.1 hk).2
      rcases mul_neg_iff.1 hneg with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk, h2⟩)
    have h1 : E1.card ≤ Pset.card := Finset.card_le_card fun k hk => by
      have h1 := (Finset.mem_filter.1 hk).1
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 hk).2⟩
    have h2 : E2.card ≤ Pset.card := by
      refine Finset.card_le_card_of_injOn (fun k => (k + 1) % M) (fun k hk => ?_) (fun a ha b hb heq => ?_)
      · have h1 := (Finset.mem_filter.1 hk).1
        have hpos := (Finset.mem_filter.1 hk).2
        have hp_mod : p ((k + 1) % M) = p (k + 1) := by
          have hkM : k < M := Finset.mem_range.1 (Finset.mem_filter.1 h1).1
          by_cases hlast : k + 1 = M
          · rw [hlast, Nat.mod_self, show M = 0 + M by omega, hp_per]
          · rw [Nat.mod_eq_of_lt (by omega)]
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ hSpos), by rwa [hp_mod]⟩)
      · have haM : a < M := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).1
        have hbM : b < M := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).1
        dsimp only at heq
        by_cases ha1 : a + 1 = M <;> by_cases hb1 : b + 1 = M
        · omega
        · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
    calc Epm.card ≤ (E1 ∪ E2).card := Finset.card_le_card hcovE
      _ ≤ E1.card + E2.card := Finset.card_union_le E1 E2
      _ ≤ 2 * Pset.card := by omega
  have hEpm_le_N : Epm.card ≤ 2 * Nset.card := by
    let E1 := Epm.filter fun k => g (p k) < 0
    let E2 := Epm.filter fun k => g (p (k + 1)) < 0
    have hcovE : Epm ⊆ E1 ∪ E2 := by
      intro k hk
      have hneg := (Finset.mem_filter.1 hk).2
      rcases mul_neg_iff.1 hneg with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk, h1⟩)
    have h1 : E1.card ≤ Nset.card := Finset.card_le_card fun k hk => by
      have h1 := (Finset.mem_filter.1 hk).1
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 hk).2⟩
    have h2 : E2.card ≤ Nset.card := by
      refine Finset.card_le_card_of_injOn (fun k => (k + 1) % M) (fun k hk => ?_) (fun a ha b hb heq => ?_)
      · have h1 := (Finset.mem_filter.1 hk).1
        have hneg := (Finset.mem_filter.1 hk).2
        have hp_mod : p ((k + 1) % M) = p (k + 1) := by
          have hkM : k < M := Finset.mem_range.1 (Finset.mem_filter.1 h1).1
          by_cases hlast : k + 1 = M
          · rw [hlast, Nat.mod_self, show M = 0 + M by omega, hp_per]
          · rw [Nat.mod_eq_of_lt (by omega)]
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ hSpos), by rwa [hp_mod]⟩)
      · have haM : a < M := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).1
        have hbM : b < M := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).1
        dsimp only at heq
        by_cases ha1 : a + 1 = M <;> by_cases hb1 : b + 1 = M
        · omega
        · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
    calc Epm.card ≤ (E1 ∪ E2).card := Finset.card_le_card hcovE
      _ ≤ E1.card + E2.card := Finset.card_union_le E1 E2
      _ ≤ 2 * Nset.card := by omega
  have h2le3 : 2 * (breakPoints (net w t s W (e + 1) c)).ncard ≤ 3 * M := by omega
  have hfinal : 2 * (breakPoints (net w t s W (e + 1) c)).ncard ≤
      2 * (3 * w 0 * ∏ i ∈ Finset.range e, (w (i + 1) + 1)) := by
    calc 2 * (breakPoints (net w t s W (e + 1) c)).ncard ≤ 3 * M := h2le3
      _ ≤ 3 * (2 * w 0 * ∏ i ∈ Finset.range e, (w (i + 1) + 1)) := Nat.mul_le_mul_left 3 hSub
      _ = 2 * (3 * w 0 * ∏ i ∈ Finset.range e, (w (i + 1) + 1)) := by ring
  have hpos : 1 ≤ 3 * w 0 * ∏ i ∈ Finset.range e, (w (i + 1) + 1) := by
    have : 1 ≤ ∏ i ∈ Finset.range e, (w (i + 1) + 1) := Finset.one_le_prod' fun _ _ => by omega
    have h0 := hw 0 (Nat.zero_le _)
    exact Nat.mul_pos (by omega) this
  exact max_le hpos (by omega)

/-- Proposition 3.3(2). -/
theorem intermediate_width_one_ub (w : ℕ → ℕ) (d q : ℕ) (hq : q + 1 < d)
    (hw : ∀ j, j ≤ d → 0 < w j) (t s : Fin (w 0) → ℝ) (ht : StrictMono t) (h1 : w (q + 1) = 1)
    (W : Weights w) (c : Fin (w d) → ℝ) :
    sectors (net w t s W d c) ≤ 3 * w 0 * ∏ i ∈ Finset.range q, (w (i + 1) + 1) := by
  -- Express net w t s W d c as net w t s W (q + 1) c' for a scalar readout c' : Fin (w (q + 1)) → ℝ!
  let r := d - (q + 1)
  have hdr : q + 1 + r = d := by omega
  let e1 : Fin (w (q + 1)) := ⟨0, by omega⟩
  let unitVec : Fin (w (q + 1)) → ℝ := fun _ => 1
  let constVec : Fin (w d) → ℝ := cast (by rw [hdr]) (hiddenFrom w W (q + 1) r unitVec)
  let c' : Fin (w (q + 1)) → ℝ := fun _ => ∑ i, c i * constVec i
  have hnet_eq : net w t s W d c = net w t s W (q + 1) c' := by
    funext z
    let hval := hiddenLayer w W (firstLayer t s z) (q + 1) e1
    have hnn : 0 ≤ hval := le_max_left 0 _
    have hvec : hiddenLayer w W (firstLayer t s z) (q + 1) = hval • unitVec := by
      funext j
      have hje : j = e1 := Fin.ext (by omega)
      subst hje; simp [unitVec, hval]
    have hhd : hiddenLayer w W (firstLayer t s z) d = hval • constVec := by
      have h1' := hiddenFrom_add w W (q + 1) r (firstLayer t s z)
      rw [hvec, hiddenFrom_homog w W (q + 1) r hnn] at h1'
      have h2 : ∀ {a b : ℕ} (hab : a = b) (u : Fin (w a) → ℝ) (hc : (Fin (w a) → ℝ) = (Fin (w b) → ℝ)),
          hval • u = hiddenLayer w W (firstLayer t s z) a →
          hiddenLayer w W (firstLayer t s z) b = hval • cast hc u := by
        rintro a b rfl u _ h; exact h.symm
      exact h2 hdr _ _ h1'
    simp only [net, readout, hhd, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single e1]
    · change _ = (∑ i, c i * constVec i) * hval
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro j _ hje; exfalso; apply hje; ext; omega
    · intro h; exact absurd (Finset.mem_univ e1) h
  rw [hnet_eq]
  exact last_width_one_ub w q (fun j hj => hw j (by omega)) t s ht h1 W c'

/-- An affine function that vanishes strictly inside an interval is nonpositive on one side. -/
theorem AffOn₁.nonpos_side {g : ℝ → ℝ} {a b z : ℝ} (H : AffOn₁ g a b) (hz : z ∈ Ioo a b)
    (h0 : g z = 0) : (∀ x ∈ Icc a z, g x ≤ 0) ∨ ∀ x ∈ Icc z b, g x ≤ 0 := by
  obtain ⟨p, q, hpq⟩ := H
  have hz0 : p + z * q = 0 := (hpq z ⟨hz.1.le, hz.2.le⟩).symm.trans h0
  rcases le_total 0 q with hq | hq
  · left; intro x hx
    rw [hpq x ⟨hx.1, hx.2.trans hz.2.le⟩]
    nlinarith [mul_le_mul_of_nonneg_right hx.2 hq]
  · right; intro x hx
    rw [hpq x ⟨hz.1.le.trans hx.1, hx.2⟩]
    nlinarith [mul_le_mul_of_nonpos_right hx.1 hq]

/-- Proposition 3.3(3) on one arc. -/
theorem UB.layer_width_two {n : ℕ} {G : (Fin 2 → ℝ) → ℝ} {P : ℕ}
    (hGhom : ∀ (c : ℝ) (v : Fin 2 → ℝ), 0 ≤ c → G (c • v) = c * G v) (hG : UB G P)
    (M : Matrix (Fin 2) (Fin n) ℝ) :
    UB (fun x => G (PlanarReluRobustTiedSectorSaturation.layer M x)) (2 + P) := by
  intro h a b hab H
  obtain ⟨Z0, hZ0c, _, hZ0m, hZ0s⟩ := (H.dot (M 0)).exists_zero hab
  obtain ⟨Z1, hZ1c, _, hZ1m, hZ1s⟩ := (H.dot (M 1)).exists_zero hab
  -- Helper: on any subinterval [u, v] where both rows have constant weak sign,
  -- if at least one row is ≤ 0 then Few ... u v 1, else Few ... u v P!
  have hsub_one : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      SignOn (fun x => M 0 ⬝ᵥ h x) u v → SignOn (fun x => M 1 ⬝ᵥ h x) u v →
      ((∀ x ∈ Icc u v, M 0 ⬝ᵥ h x ≤ 0) ∨ (∀ x ∈ Icc u v, M 1 ⬝ᵥ h x ≤ 0)) →
      Few (fun x => G (PlanarReluRobustTiedSectorSaturation.layer M (h x))) u v 1 := by
    intro u v hu huv hv hs0 hs1 hle
    have haff : AffOn (fun x => PlanarReluRobustTiedSectorSaturation.layer M (h x)) u v :=
      (H.mono hu hv).layer M (fun i => by fin_cases i <;> assumption)
    refine Few.of_single_coord_homog hGhom haff (Or.inr ?_)
    rcases hle with h0 | h1
    · refine ⟨1, fun x _ => le_max_left _ _, fun x hx i hi => ?_⟩
      have hi0 : i = 0 := by fin_cases i <;> [rfl; exact absurd rfl hi]
      subst hi0; exact max_eq_left (h0 x hx)
    · refine ⟨0, fun x _ => le_max_left _ _, fun x hx i hi => ?_⟩
      have hi1 : i = 1 := by fin_cases i <;> [exact absurd rfl hi; rfl]
      subst hi1; exact max_eq_left (h1 x hx)
  have hsub_P : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      SignOn (fun x => M 0 ⬝ᵥ h x) u v → SignOn (fun x => M 1 ⬝ᵥ h x) u v →
      Few (fun x => G (PlanarReluRobustTiedSectorSaturation.layer M (h x))) u v P :=
    fun u v hu huv hv hs0 hs1 =>
      hG _ u v huv ((H.mono hu hv).layer M (fun i => by fin_cases i <;> assumption))
  -- Case split on Z0 and Z1
  rcases Finset.eq_empty_or_nonempty Z0 with hZ0e | ⟨z0, hz0⟩
  · rcases Finset.eq_empty_or_nonempty Z1 with hZ1e | ⟨z1, hz1⟩
    · -- 0 cuts
      have hs0 := hZ0s a b le_rfl hab le_rfl (by simp [hZ0e])
      have hs1 := hZ1s a b le_rfl hab le_rfl (by simp [hZ1e])
      exact (hsub_P a b le_rfl hab le_rfl hs0 hs1).mono (by omega)
    · -- Only Z1 = {z1}
      have hZ1eq : Z1 = {z1} := Finset.eq_singleton_iff_unique_mem.2
        ⟨hz1, fun y hy => by
          by_contra hne
          have h2 : 2 ≤ Z1.card := Finset.one_lt_card.2 ⟨z1, hz1, y, hy, Ne.symm hne⟩
          omega⟩
      have hz1_oo := (hZ1m z1 hz1).1
      have hs0 := hZ0s a b le_rfl hab le_rfl (by simp [hZ0e])
      have hs1L := hZ1s a z1 le_rfl hz1_oo.1.le hz1_oo.2.le (by simp [hZ1eq])
      have hs1R := hZ1s z1 b hz1_oo.1.le hz1_oo.2.le le_rfl (by simp [hZ1eq])
      -- At z1, M 1 ⬝ᵥ h is affine with zero z1, so it is ≤ 0 on [a, z1] OR ≤ 0 on [z1, b]!
      have hz1_zero : M 1 ⬝ᵥ h z1 = 0 := (hZ1m z1 hz1).2
      have hle_side : (∀ x ∈ Icc a z1, M 1 ⬝ᵥ h x ≤ 0) ∨ (∀ x ∈ Icc z1 b, M 1 ⬝ᵥ h x ≤ 0) :=
        (H.dot (M 1)).nonpos_side hz1_oo hz1_zero
      rcases hle_side with hL | hR
      · exact ((hsub_one a z1 le_rfl hz1_oo.1.le hz1_oo.2.le (hs0.mono le_rfl hz1_oo.2.le) hs1L (Or.inr hL)).join
          (hsub_P z1 b hz1_oo.1.le hz1_oo.2.le le_rfl (hs0.mono hz1_oo.1.le le_rfl) hs1R)).mono (by omega)
      · exact ((hsub_P a z1 le_rfl hz1_oo.1.le hz1_oo.2.le (hs0.mono le_rfl hz1_oo.2.le) hs1L).join
          (hsub_one z1 b hz1_oo.1.le hz1_oo.2.le le_rfl (hs0.mono hz1_oo.1.le le_rfl) hs1R (Or.inr hR))).mono (by omega)
  · have hZ0eq : Z0 = {z0} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hz0, fun y hy => by
        by_contra hne
        have h2 : 2 ≤ Z0.card := Finset.one_lt_card.2 ⟨z0, hz0, y, hy, Ne.symm hne⟩
        omega⟩
    have hz0_oo := (hZ0m z0 hz0).1
    have hz0_zero : M 0 ⬝ᵥ h z0 = 0 := (hZ0m z0 hz0).2
    have hs0L := hZ0s a z0 le_rfl hz0_oo.1.le hz0_oo.2.le (by simp [hZ0eq])
    have hs0R := hZ0s z0 b hz0_oo.1.le hz0_oo.2.le le_rfl (by simp [hZ0eq])
    have h0_side : (∀ x ∈ Icc a z0, M 0 ⬝ᵥ h x ≤ 0) ∨ (∀ x ∈ Icc z0 b, M 0 ⬝ᵥ h x ≤ 0) :=
      (H.dot (M 0)).nonpos_side hz0_oo hz0_zero
    rcases Finset.eq_empty_or_nonempty Z1 with hZ1e | ⟨z1, hz1⟩
    · have hs1 := hZ1s a b le_rfl hab le_rfl (by simp [hZ1e])
      rcases h0_side with hL | hR
      · exact ((hsub_one a z0 le_rfl hz0_oo.1.le hz0_oo.2.le hs0L (hs1.mono le_rfl hz0_oo.2.le) (Or.inl hL)).join
          (hsub_P z0 b hz0_oo.1.le hz0_oo.2.le le_rfl hs0R (hs1.mono hz0_oo.1.le le_rfl))).mono (by omega)
      · exact ((hsub_P a z0 le_rfl hz0_oo.1.le hz0_oo.2.le hs0L (hs1.mono le_rfl hz0_oo.2.le)).join
          (hsub_one z0 b hz0_oo.1.le hz0_oo.2.le le_rfl hs0R (hs1.mono hz0_oo.1.le le_rfl) (Or.inl hR))).mono (by omega)
    · have hZ1eq : Z1 = {z1} := Finset.eq_singleton_iff_unique_mem.2
        ⟨hz1, fun y hy => by
          by_contra hne
          have h2 : 2 ≤ Z1.card := Finset.one_lt_card.2 ⟨z1, hz1, y, hy, Ne.symm hne⟩
          omega⟩
      have hz1_oo := (hZ1m z1 hz1).1
      have hz1_zero : M 1 ⬝ᵥ h z1 = 0 := (hZ1m z1 hz1).2
      have hs1L := hZ1s a z1 le_rfl hz1_oo.1.le hz1_oo.2.le (by simp [hZ1eq])
      have hs1R := hZ1s z1 b hz1_oo.1.le hz1_oo.2.le le_rfl (by simp [hZ1eq])
      have h1_side : (∀ x ∈ Icc a z1, M 1 ⬝ᵥ h x ≤ 0) ∨ (∀ x ∈ Icc z1 b, M 1 ⬝ᵥ h x ≤ 0) :=
        (H.dot (M 1)).nonpos_side hz1_oo hz1_zero
      -- Three cases: z0 < z1, z0 = z1, z1 < z0
      rcases lt_trichotomy z0 z1 with hlt | rfl | hgt
      · -- a < z0 < z1 < b: 3 sub-intervals [a, z0], [z0, z1], [z1, b]; check all 4 combinations of h0_side × h1_side!
        have hs0_1 := hs0L
        have hs0_2 := hs0R.mono le_rfl hz1_oo.2.le
        have hs0_3 := hs0R.mono hlt.le le_rfl
        have hs1_1 := hs1L.mono le_rfl hlt.le
        have hs1_2 := hs1L.mono hz0_oo.1.le le_rfl
        have hs1_3 := hs1R
        rcases h0_side with h0L | h0R <;> rcases h1_side with h1L | h1R
        · -- [a, z0] dead (0), [z0, z1] dead (1), [z1, b] live
          exact ((hsub_one a z0 le_rfl hz0_oo.1.le hz0_oo.2.le hs0_1 hs1_1 (Or.inl h0L)).join
            (hsub_one z0 z1 hz0_oo.1.le hlt.le hz1_oo.2.le hs0_2 hs1_2
              (Or.inr fun x hx => h1L x ⟨hz0_oo.1.le.trans hx.1, hx.2⟩))).join
            (hsub_P z1 b hz1_oo.1.le hz1_oo.2.le le_rfl hs0_3 hs1_3) |>.mono (by omega)
        · -- [a, z0] dead (0), [z0, z1] live, [z1, b] dead (1)
          exact ((hsub_one a z0 le_rfl hz0_oo.1.le hz0_oo.2.le hs0_1 hs1_1 (Or.inl h0L)).join
            (hsub_P z0 z1 hz0_oo.1.le hlt.le hz1_oo.2.le hs0_2 hs1_2)).join
            (hsub_one z1 b hz1_oo.1.le hz1_oo.2.le le_rfl hs0_3 hs1_3 (Or.inr h1R)) |>.mono (by omega)
        · -- [a, z0] dead (1), [z0, z1] dead (0), [z1, b] dead (0)
          exact ((hsub_one a z0 le_rfl hz0_oo.1.le hz0_oo.2.le hs0_1 hs1_1
              (Or.inr fun x hx => h1L x ⟨hx.1, hx.2.trans hlt.le⟩)).join
            (hsub_one z0 z1 hz0_oo.1.le hlt.le hz1_oo.2.le hs0_2 hs1_2
              (Or.inl fun x hx => h0R x ⟨hx.1, hx.2.trans hz1_oo.2.le⟩))).join
            (hsub_P z1 b hz1_oo.1.le hz1_oo.2.le le_rfl hs0_3 hs1_3) |>.mono (by omega)
        · -- [a, z0] live, [z0, z1] dead (0), [z1, b] dead (0)
          exact ((hsub_P a z0 le_rfl hz0_oo.1.le hz0_oo.2.le hs0_1 hs1_1).join
            (hsub_one z0 z1 hz0_oo.1.le hlt.le hz1_oo.2.le hs0_2 hs1_2
              (Or.inl fun x hx => h0R x ⟨hx.1, hx.2.trans hz1_oo.2.le⟩))).join
            (hsub_one z1 b hz1_oo.1.le hz1_oo.2.le le_rfl hs0_3 hs1_3
              (Or.inl fun x hx => h0R x ⟨hlt.le.trans hx.1, hx.2⟩)) |>.mono (by omega)
      · -- z0 = z1: 2 sub-intervals, one dead by h0_side
        rcases h0_side with h0L | h0R
        · exact ((hsub_one a z0 le_rfl hz0_oo.1.le hz0_oo.2.le hs0L hs1L (Or.inl h0L)).join
            (hsub_P z0 b hz0_oo.1.le hz0_oo.2.le le_rfl hs0R hs1R)).mono (by omega)
        · exact ((hsub_P a z0 le_rfl hz0_oo.1.le hz0_oo.2.le hs0L hs1L).join
            (hsub_one z0 b hz0_oo.1.le hz0_oo.2.le le_rfl hs0R hs1R (Or.inl h0R))).mono (by omega)
      · -- a < z1 < z0 < b: symmetric 4 combinations
        have hs0_1 := hs0L.mono le_rfl hgt.le
        have hs0_2 := hs0L.mono hz1_oo.1.le le_rfl
        have hs0_3 := hs0R
        have hs1_1 := hs1L
        have hs1_2 := hs1R.mono le_rfl hz0_oo.2.le
        have hs1_3 := hs1R.mono hgt.le le_rfl
        rcases h0_side with h0L | h0R <;> rcases h1_side with h1L | h1R
        · exact ((hsub_one a z1 le_rfl hz1_oo.1.le hz1_oo.2.le hs0_1 hs1_1 (Or.inr h1L)).join
            (hsub_one z1 z0 hz1_oo.1.le hgt.le hz0_oo.2.le hs0_2 hs1_2
              (Or.inl fun x hx => h0L x ⟨hz1_oo.1.le.trans hx.1, hx.2⟩))).join
            (hsub_P z0 b hz0_oo.1.le hz0_oo.2.le le_rfl hs0_3 hs1_3) |>.mono (by omega)
        · exact ((hsub_one a z1 le_rfl hz1_oo.1.le hz1_oo.2.le hs0_1 hs1_1
              (Or.inl fun x hx => h0L x ⟨hx.1, hx.2.trans hgt.le⟩)).join
            (hsub_one z1 z0 hz1_oo.1.le hgt.le hz0_oo.2.le hs0_2 hs1_2
              (Or.inr fun x hx => h1R x ⟨hx.1, hx.2.trans hz0_oo.2.le⟩))).join
            (hsub_P z0 b hz0_oo.1.le hz0_oo.2.le le_rfl hs0_3 hs1_3) |>.mono (by omega)
        · exact ((hsub_one a z1 le_rfl hz1_oo.1.le hz1_oo.2.le hs0_1 hs1_1 (Or.inr h1L)).join
            (hsub_P z1 z0 hz1_oo.1.le hgt.le hz0_oo.2.le hs0_2 hs1_2)).join
            (hsub_one z0 b hz0_oo.1.le hz0_oo.2.le le_rfl hs0_3 hs1_3 (Or.inl h0R)) |>.mono (by omega)
        · exact ((hsub_P a z1 le_rfl hz1_oo.1.le hz1_oo.2.le hs0_1 hs1_1).join
            (hsub_one z1 z0 hz1_oo.1.le hgt.le hz0_oo.2.le hs0_2 hs1_2
              (Or.inr fun x hx => h1R x ⟨hx.1, hx.2.trans hz0_oo.2.le⟩))).join
            (hsub_one z0 b hz0_oo.1.le hz0_oo.2.le le_rfl hs0_3 hs1_3
              (Or.inr fun x hx => h1R x ⟨hgt.le.trans hx.1, hx.2⟩)) |>.mono (by omega)

/-- The layers before a narrow one multiply the count as in Lemma 1.1(1). -/
theorem UB_lift_prefix (w : ℕ → ℕ) (W : Weights w) (q : ℕ) {G : (Fin (w q) → ℝ) → ℝ} {N : ℕ}
    (hG : UB G N) :
    UB (fun x => G (hiddenLayer w W x q)) ((∏ i ∈ Finset.range q, (w (i + 1) + 1)) * N) := by
  induction q generalizing N with
  | zero => simpa [hiddenLayer] using hG
  | succ q ih =>
    have hstep : UB (fun x => G (layer (W q) x)) ((w (q + 1) + 1) * N) := hG.layer (W q)
    have hlifted := ih hstep
    rw [Finset.prod_range_succ, mul_assoc]
    simpa [hiddenLayer] using hlifted

/-- Proposition 3.3(3). -/
theorem intermediate_width_two_ub (w : ℕ → ℕ) (d q : ℕ) (hq : q + 1 < d)
    (hw : ∀ j, j ≤ d → 0 < w j) (t s : Fin (w 0) → ℝ) (ht : StrictMono t) (h2 : w (q + 1) = 2)
    (W : Weights w) (c : Fin (w d) → ℝ) :
    sectors (net w t s W d c) ≤
      2 * w 0 * (∏ i ∈ Finset.range q, (w (i + 1) + 1)) *
        (2 + ∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1)) := by
  by_cases hw0 : w 0 = 1
  · have hA1 : (canonMatrix t s).rank ≤ 1 := by
      calc (canonMatrix t s).rank ≤ w 0 := by simpa using Matrix.rank_le_height (canonMatrix t s)
        _ = 1 := hw0
    rw [net_eq_generalNet]
    have hle := (generalNet_rank_le_one w d (canonMatrix t s) hA1 W c).2
    have hP1 : 1 ≤ ∏ i ∈ Finset.range q, (w (i + 1) + 1) := Finset.one_le_prod' fun _ _ => by omega
    refine hle.trans ?_
    calc 2 = 2 * 1 * 1 * 1 := rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hw0.ge) hP1) (by omega)
  have hw0_2 : 2 ≤ w 0 := by have := hw 0 (Nat.zero_le d); omega
  let r := d - (q + 1)
  have hdr : q + 1 + r = d := by omega
  let c' : Fin (w (q + 1 + r)) → ℝ := cast (by rw [hdr]) c
  let e2 : Fin (w (q + 1)) ≃ Fin 2 := finCongr h2
  let G2 : (Fin 2 → ℝ) → ℝ := fun v => tailFrom w W (q + 1) r c' (v ∘ e2)
  let M2 : Matrix (Fin 2) (Fin (w q)) ℝ := fun i j => W q (e2.symm i) j
  have hG2_hom : ∀ (a : ℝ) (v : Fin 2 → ℝ), 0 ≤ a → G2 (a • v) = a * G2 v := fun a v ha => by
    have : (a • v) ∘ e2 = a • (v ∘ e2) := by funext i; rfl
    simp only [G2, this, tailFrom_homog w W (q + 1) r c' ha]
  have hG2_UB : UB G2 (∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1)) := by
    have hbase := UB_tailFrom w W (q + 1) r c'
    rw [hdr] at hbase
    intro h a b hab H
    have H' : AffOn (fun x => h x ∘ e2) a b := by
      obtain ⟨p, q0, hpq⟩ := H
      exact ⟨p ∘ e2, q0 ∘ e2, fun x hx => by funext i; simpa using congrFun (hpq x hx) (e2 i)⟩
    exact hbase (fun x => h x ∘ e2) a b hab H'
  have hlayer2 := hG2_UB.layer_width_two hG2_hom M2
  have hrew_q : (fun x => G2 (layer M2 x)) = fun x => tailFrom w W (q + 1) r c' (layer (W q) x) := by
    funext x
    simp only [G2]
    congr 1
  rw [hrew_q] at hlayer2
  have hlifted := UB_lift_prefix w W q hlayer2
  have hrew_net : (fun x => tailFrom w W (q + 1) r c' (layer (W q) (hiddenLayer w W x q))) =
      readout w W d c := by
    funext x
    exact tailFrom_hiddenLayer w W hdr (cast_heq _ _) x
  rw [hrew_net] at hlifted
  have hn0 : 0 < w 0 := by omega
  have hcov : unitCircle ⊆ (unitRay hn0 t '' (Finset.range (2 * w 0) : Set ℕ)) ∪
      ⋃ k ∈ Finset.range (2 * w 0), openArc (unitRay hn0 t k) (unitRay hn0 t (k + 1)) :=
    (unitCircle_eq_rays_union_arcs hw0_2 ht).subset
  have hb := breakPoints_bound_of_arcs (posHomog_net w t s W d c) (by omega)
    (unitRay hn0 t) (unitRay_add_two_n hn0 t)
    (fun k _ => det2_unitRay_pos hn0 ht (by omega) (by omega)) hcov
    (fun _ => (∏ i ∈ Finset.range q, (w (i + 1) + 1)) * (2 + ∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1)))
    (fun k _ => hlifted _ 0 1 zero_le_one (firstLayer_affOn_chord hw0_2 ht k))
  have hsum : ∑ _k ∈ Finset.range (2 * w 0),
      ((∏ i ∈ Finset.range q, (w (i + 1) + 1)) * (2 + ∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1))) =
      2 * w 0 * (∏ i ∈ Finset.range q, (w (i + 1) + 1)) *
        (2 + ∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1)) := by simp; ring
  rw [hsum] at hb
  have hpos : 1 ≤ 2 * w 0 * (∏ i ∈ Finset.range q, (w (i + 1) + 1)) *
      (2 + ∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1)) := by
    have : 1 ≤ ∏ i ∈ Finset.range q, (w (i + 1) + 1) := Finset.one_le_prod' fun _ _ => by omega
    have h0 := hw 0 (Nat.zero_le d)
    exact Nat.mul_pos (Nat.mul_pos (by omega) this) (by omega)
  exact max_le hpos hb.2

end PlanarReluRobustTiedSectorSaturation
