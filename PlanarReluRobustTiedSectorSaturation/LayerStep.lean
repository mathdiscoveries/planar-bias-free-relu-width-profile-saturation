/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.Convexity
public import PlanarReluRobustTiedSectorSaturation.Circle

/-!
# Rank-two layer constructions: uniform-margin step and final layer

Proves the two core local building blocks from Section 4 of the written proof:
- Lemma 4.2 (`stepCenter_rank_two`, `stepMargin_pointwise`, `stepMargin_arc`): for every
  intermediate width `m ≥ 4` (even or odd), a rank-two center matrix restores uniform normalized
  margin `1 / (4 m^2)` across all `m` interior knots and both tails for every ambient perturbation
  within `ε ≤ v_min / (4 ‖v_out‖₁)`.
- Lemma 4.3 (`finalCenter_rank_two`, `finalLayer_pointwise`, `finalLayer_arc_breaks`): for every final
  width `m ≥ 2` (even or odd), a rank-two center matrix and all-ones readout produce `m` distinct
  non-merging interior breaks per alternating arc and positive values at both tails for every
  ambient perturbation within `ε ≤ min (v_min / 8) (1 / 2)`.
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped BigOperators Topology
open Set

private theorem conv_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (1 - t) * a + t * b := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · linarith
  · have h1 : 0 ≤ (1 - t) * a := mul_nonneg (by linarith [ht.2]) ha.le
    have h2 : 0 < t * b := mul_pos ht0 hb
    linarith

/-! ## Normalized coordinates and rank-two matrix lemma -/

/-- Entrywise absolute value `|v|` of a real vector. -/
def absVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := fun i => |v i|

/-- `ℓ¹` norm `∑ i, |v i|` of a real vector. -/
def vL1 {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, |v i|

/-- The normalized coordinate `x(z) = (v · z) / (|v| · z)` of Section 4.2. It is meant for
nonnegative `z ≠ 0` and `v` without zero entries, where the denominator is positive. -/
noncomputable def normCoord {n : ℕ} (v z : Fin n → ℝ) : ℝ :=
  (v ⬝ᵥ z) / (absVec v ⬝ᵥ z)

/-- Standard alternating sign vector `(-1, +1, -1, …, (-1)^m)` in `ℝ^m`. -/
def altVec (m : ℕ) : Fin m → ℝ := fun k => (-1 : ℝ) ^ (k.1 + 1)

theorem abs_altVec (m : ℕ) (k : Fin m) : |altVec m k| = 1 := by
  simp [altVec, abs_pow]

theorem vL1_altVec (m : ℕ) : vL1 (altVec m) = m := by
  simp [vL1, abs_altVec]

theorem altVec_sign (m : ℕ) (k : Fin m) : 0 < (-1 : ℝ) ^ (k.1 + 1) * altVec m k := by
  dsimp [altVec]
  rw [← pow_two, ← pow_mul, mul_comm, pow_mul]
  norm_num

theorem altVec_ne_zero (m : ℕ) (k : Fin m) : altVec m k ≠ 0 := by
  intro h; have := altVec_sign m k; rw [h, mul_zero] at this; linarith

theorem exists_vMin {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (hv : ∀ i, v i ≠ 0) :
    ∃ vmin : ℝ, 0 < vmin ∧ ∀ i, vmin ≤ |v i| := by
  let S : Finset ℝ := Finset.univ.image fun i : Fin n => |v i|
  have hSne : S.Nonempty := ⟨|v ⟨0, hn⟩|, Finset.mem_image.2 ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
  refine ⟨S.min' hSne, ?_, fun i => Finset.min'_le S _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (Finset.min'_mem S hSne)
  rw [← hi]
  exact abs_pos.2 (hv i)

theorem vL1_pos {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (hv : ∀ i, v i ≠ 0) : 0 < vL1 v := by
  have h0 : 0 < |v ⟨0, hn⟩| := abs_pos.2 (hv ⟨0, hn⟩)
  have hle : |v ⟨0, hn⟩| ≤ ∑ i, |v i| :=
    Finset.single_le_sum (fun i _ => abs_nonneg (v i)) (Finset.mem_univ _)
  dsimp [vL1]; linarith

theorem sum_nonneg_pos_of_ne_zero {n : ℕ} {z : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i) (hne : z ≠ 0) :
    0 < ∑ i, z i := by
  have hex : ∃ i, 0 < z i := by
    by_contra hall; push Not at hall
    apply hne; funext i; exact le_antisymm (hall i) (hz i)
  obtain ⟨i, hi⟩ := hex
  exact lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ => hz j) (Finset.mem_univ i))

theorem mul_sum_le_absVec_dot {n : ℕ} {v z : Fin n → ℝ} {vmin : ℝ}
    (hv : ∀ i, vmin ≤ |v i|) (hz : ∀ i, 0 ≤ z i) :
    vmin * (∑ i, z i) ≤ absVec v ⬝ᵥ z := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    dsimp [absVec]
    exact mul_le_mul_of_nonneg_right (hv i) (hz i)

theorem absVec_dot_pos {n : ℕ} {v z : Fin n → ℝ} {vmin : ℝ}
    (hvmin : 0 < vmin) (hv : ∀ i, vmin ≤ |v i|) (hz : ∀ i, 0 ≤ z i) (hne : z ≠ 0) :
    0 < absVec v ⬝ᵥ z :=
  lt_of_lt_of_le (mul_pos hvmin (sum_nonneg_pos_of_ne_zero hz hne)) (mul_sum_le_absVec_dot hv hz)

theorem normCoord_smul {n : ℕ} (v z : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    normCoord v (r • z) = normCoord v z := by
  unfold normCoord
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hr.ne']

theorem abs_normCoord_le_one {n : ℕ} {v z : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hw : 0 < absVec v ⬝ᵥ z) : |normCoord v z| ≤ 1 := by
  unfold normCoord
  rw [abs_div, abs_of_pos hw, div_le_one hw]
  calc |v ⬝ᵥ z| = |∑ i, v i * z i| := rfl
    _ ≤ ∑ i, |v i * z i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |v i| * z i := Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hz i)]
    _ = absVec v ⬝ᵥ z := rfl

theorem normCoord_chord_strictMono {n : ℕ} {v zA zB : Fin n → ℝ}
    (hwA : 0 < absVec v ⬝ᵥ zA) (hwB : 0 < absVec v ⬝ᵥ zB)
    (hAB : normCoord v zA < normCoord v zB) :
    StrictMonoOn (fun t : ℝ => normCoord v ((1 - t) • zA + t • zB)) (Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hw1 : 0 < absVec v ⬝ᵥ ((1 - t₁) • zA + t₁ • zB) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact conv_pos hwA hwB ht₁
  have hw2 : 0 < absVec v ⬝ᵥ ((1 - t₂) • zA + t₂ • zB) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact conv_pos hwA hwB ht₂
  unfold normCoord at hAB ⊢
  rw [div_lt_div_iff₀ hw1 hw2]
  have hcross : (v ⬝ᵥ zA) * (absVec v ⬝ᵥ zB) < (v ⬝ᵥ zB) * (absVec v ⬝ᵥ zA) :=
    (div_lt_div_iff₀ hwA hwB).1 hAB
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  nlinarith

theorem normCoord_chord_ge {n : ℕ} {v zA zB : Fin n → ℝ} {c : ℝ}
    (hwA : 0 < absVec v ⬝ᵥ zA) (hwB : 0 < absVec v ⬝ᵥ zB)
    (hA : c ≤ normCoord v zA) (hB : c ≤ normCoord v zB) {t : ℝ} (ht : t ∈ Icc 0 1) :
    c ≤ normCoord v ((1 - t) • zA + t • zB) := by
  have hw : 0 < absVec v ⬝ᵥ ((1 - t) • zA + t • zB) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact conv_pos hwA hwB ht
  unfold normCoord at hA hB ⊢
  rw [le_div_iff₀ hw]
  have hA' : c * (absVec v ⬝ᵥ zA) ≤ v ⬝ᵥ zA := (le_div_iff₀ hwA).1 hA
  have hB' : c * (absVec v ⬝ᵥ zB) ≤ v ⬝ᵥ zB := (le_div_iff₀ hwB).1 hB
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  nlinarith [ht.1, ht.2]

theorem normCoord_chord_le {n : ℕ} {v zA zB : Fin n → ℝ} {c : ℝ}
    (hwA : 0 < absVec v ⬝ᵥ zA) (hwB : 0 < absVec v ⬝ᵥ zB)
    (hA : normCoord v zA ≤ c) (hB : normCoord v zB ≤ c) {t : ℝ} (ht : t ∈ Icc 0 1) :
    normCoord v ((1 - t) • zA + t • zB) ≤ c := by
  have hw : 0 < absVec v ⬝ᵥ ((1 - t) • zA + t • zB) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact conv_pos hwA hwB ht
  unfold normCoord at hA hB ⊢
  rw [div_le_iff₀ hw]
  have hA' : v ⬝ᵥ zA ≤ c * (absVec v ⬝ᵥ zA) := (div_le_iff₀ hwA).1 hA
  have hB' : v ⬝ᵥ zB ≤ c * (absVec v ⬝ᵥ zB) := (div_le_iff₀ hwB).1 hB
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  nlinarith [ht.1, ht.2]

theorem linearIndep_vec_absVec {n : ℕ} {v : Fin n → ℝ} {ipos ineg : Fin n}
    (hpos : 0 < v ipos) (hneg : v ineg < 0) :
    ∀ a b : ℝ, a • v + b • absVec v = 0 → a = 0 ∧ b = 0 := by
  intro a b h
  have h1 := congrFun h ipos
  have h2 := congrFun h ineg
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, absVec,
    abs_of_pos hpos, abs_of_neg hneg] at h1 h2
  have hab1 : a + b = 0 := (mul_eq_zero.1 (by linarith : (a + b) * v ipos = 0)).resolve_right hpos.ne'
  have hab2 : a - b = 0 := (mul_eq_zero.1 (by linarith : (a - b) * v ineg = 0)).resolve_right hneg.ne
  exact ⟨by linarith, by linarith⟩

/-- The linear algebra common to Lemmas 4.2(1) and 4.3(1). -/
theorem rank_two_of_two_span {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u w : Fin n → ℝ) (c₁ c₂ : Fin m → ℝ)
    (hrow : ∀ k, M k = c₁ k • u + c₂ k • w)
    (hind : ∀ a b : ℝ, a • u + b • w = 0 → a = 0 ∧ b = 0)
    (r₁ r₂ : Fin m) (hdet : c₁ r₁ * c₂ r₂ - c₂ r₁ * c₁ r₂ ≠ 0) :
    M.rank = 2 := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hle : Submodule.span ℝ (Set.range (Matrix.row M)) ≤ Submodule.span ℝ ({u, w} : Set (Fin n → ℝ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change M k ∈ Submodule.span ℝ ({u, w} : Set (Fin n → ℝ))
    rw [hrow k]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hfr_le : Module.finrank ℝ (Submodule.span ℝ (Set.range (Matrix.row M))) ≤ 2 := by
    calc Module.finrank ℝ (Submodule.span ℝ (Set.range (Matrix.row M)))
        ≤ Module.finrank ℝ (Submodule.span ℝ ({u, w} : Set (Fin n → ℝ))) := Submodule.finrank_mono hle
      _ ≤ ({u, w} : Finset (Fin n → ℝ)).card := by
          simpa using finrank_span_le_card ({u, w} : Set (Fin n → ℝ))
      _ ≤ 2 := Finset.card_le_two
  -- Show the two rows M r₁, M r₂ are linearly independent!
  let f : Fin 2 → Fin n → ℝ := ![M r₁, M r₂]
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      hrow r₁, hrow r₂, smul_add, smul_smul] at hg
    have hcomb : (g 0 * c₁ r₁ + g 1 * c₁ r₂) • u + (g 0 * c₂ r₁ + g 1 * c₂ r₂) • w = 0 := by
      have : (g 0 * c₁ r₁ + g 1 * c₁ r₂) • u + (g 0 * c₂ r₁ + g 1 * c₂ r₂) • w =
          (g 0 * c₁ r₁) • u + (g 0 * c₂ r₁) • w + ((g 1 * c₁ r₂) • u + (g 1 * c₂ r₂) • w) := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, hg]
    obtain ⟨h1, h2⟩ := hind _ _ hcomb
    have hg0 : g 0 * (c₁ r₁ * c₂ r₂ - c₂ r₁ * c₁ r₂) = 0 := by
      calc g 0 * (c₁ r₁ * c₂ r₂ - c₂ r₁ * c₁ r₂)
          = (g 0 * c₁ r₁ + g 1 * c₁ r₂) * c₂ r₂ - (g 0 * c₂ r₁ + g 1 * c₂ r₂) * c₁ r₂ := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hg1 : g 1 * (c₁ r₁ * c₂ r₂ - c₂ r₁ * c₁ r₂) = 0 := by
      calc g 1 * (c₁ r₁ * c₂ r₂ - c₂ r₁ * c₁ r₂)
          = (g 0 * c₂ r₁ + g 1 * c₂ r₂) * c₁ r₁ - (g 0 * c₁ r₁ + g 1 * c₁ r₂) * c₂ r₁ := by ring
        _ = 0 := by rw [h1, h2]; ring
    intro i; fin_cases i
    · exact (mul_eq_zero.1 hg0).resolve_right hdet
    · exact (mul_eq_zero.1 hg1).resolve_right hdet
  have hge : 2 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (Matrix.row M))) := by
    have hsub : Submodule.span ℝ (Set.range f) ≤ Submodule.span ℝ (Set.range (Matrix.row M)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨r₁, rfl⟩
      · exact Submodule.subset_span ⟨r₂, rfl⟩
    calc 2 = Fintype.card (Fin 2) := by simp
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range f)) := (finrank_span_eq_card hli).symm
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (Matrix.row M))) := Submodule.finrank_mono hsub
  omega

/-- `max 0` is 1-Lipschitz: `|max 0 a - max 0 b| ≤ |a - b|`. -/
theorem abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb, abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

/-! ## Section 4.2: Rectangular One-Step Uniform-Margin Lemma (Lemma 4.2) -/

/-- The center matrix of Section 4.2. Row `k` is `(|d_k| / |v_out k|) σ_k (K v_in - b_k |v_in|)`
with `K = 2 m / ξ` and the knots, coefficients and signs of `HProf`. The theorems use it for
`m ≥ 4`. -/
noncomputable def stepCenter {n m : ℕ} (v_in : Fin n → ℝ) (v_out : Fin m → ℝ) (ξ : ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun k j => (|hCoeff k.1| / |v_out k|) * hSign k.1 * ((2 * (m : ℝ) / ξ) * v_in j - hKnot k.1 * |v_in j|)

/-- Lemma 4.2(1). -/
theorem stepCenter_rank_two {n m : ℕ} (hm : 4 ≤ m) {v_in : Fin n → ℝ} {v_out : Fin m → ℝ}
    {ξ : ℝ} (hξ : 0 < ξ) (hpos : ∃ i, 0 < v_in i) (hneg : ∃ i, v_in i < 0)
    (hvout : ∀ k, v_out k ≠ 0) :
    (stepCenter v_in v_out ξ).rank = 2 := by
  obtain ⟨ipos, hipos⟩ := hpos
  obtain ⟨ineg, hineg⟩ := hneg
  let c₁ : Fin m → ℝ := fun k => (|hCoeff k.1| / |v_out k|) * hSign k.1 * (2 * (m : ℝ) / ξ)
  let c₂ : Fin m → ℝ := fun k => -((|hCoeff k.1| / |v_out k|) * hSign k.1 * hKnot k.1)
  refine rank_two_of_two_span (stepCenter v_in v_out ξ) v_in (absVec v_in) c₁ c₂
    (fun k => by
      funext j; simp only [stepCenter, c₁, c₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, absVec]
      ring)
    (linearIndep_vec_absVec hipos hineg) ⟨0, by omega⟩ ⟨1, by omega⟩ ?_
  dsimp [c₁, c₂]
  rw [hKnot_zero, hKnot_one]
  simp only [mul_zero, neg_zero, mul_one, zero_mul, sub_zero]
  have h0 : |hCoeff 0| ≠ 0 := by norm_num [hCoeff]
  have h1 : |hCoeff 1| ≠ 0 := by norm_num [hCoeff]
  have hs0 : hSign 0 ≠ 0 := by norm_num [hSign]
  have hs1 : hSign 1 ≠ 0 := by norm_num [hSign]
  have hm_ne : (2 * (m : ℝ) / ξ) ≠ 0 := by positivity
  have hv0 : |v_out ⟨0, by omega⟩| ≠ 0 := (abs_pos.2 (hvout _)).ne'
  have hv1 : |v_out ⟨1, by omega⟩| ≠ 0 := (abs_pos.2 (hvout _)).ne'
  have hne : ((|hCoeff 0| / |v_out ⟨0, by omega⟩|) * hSign 0 * (2 * (m : ℝ) / ξ)) *
      (-((|hCoeff 1| / |v_out ⟨1, by omega⟩|) * hSign 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero h0 hv0) hs0) hm_ne)
      (neg_ne_zero.2 (mul_ne_zero (div_ne_zero h1 hv1) hs1))
  exact hne

/-- The left tail in the margin estimate of Lemma 4.2, for real numbers `U`, `A` near the profile
values. -/
theorem profile_ratio_left {m : ℕ} (hm : 4 ≤ m) {y w U A : ℝ} (hw : 0 < w)
    (hu : |U - w * HProf m y| < 1 / 4 * w) (ha : |A - w * HProfAbs m y| < 1 / 4 * w)
    (hA : 0 < A) (hy_le : y ≤ -(2 * (m : ℝ))) :
    U / A ≤ -(1 / (4 * (m : ℝ) ^ 2)) := by
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hH1 := HProf_le_zero hm (by linarith : y ≤ 0)
  have hu_hi : U < w * (1 + y + 1 / 4) := by
    have := (abs_lt.1 hu).2; rw [hH1.1] at this; linarith
  have hw_hi : A < w * (17 - 7 * y + 1 / 4) := by
    have := (abs_lt.1 ha).2; rw [hH1.2] at this; linarith
  rw [div_le_iff₀ hA]
  have h64 : (64 : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
  have hneg_u : -(1 + y + 1 / 4) > 0 := by linarith
  have hmain : (17 - 7 * y + 1 / 4) ≤ 4 * (m : ℝ) ^ 2 * (-(1 + y + 1 / 4)) := by nlinarith
  have hpos4 : (0 : ℝ) < 4 * (m : ℝ) ^ 2 := by positivity
  have h1 : A < w * (4 * (m : ℝ) ^ 2 * (-(1 + y + 1 / 4))) := by nlinarith
  have h2 : -(1 / (4 * (m : ℝ) ^ 2)) * A > w * (1 + y + 1 / 4) := by
    have hdiv := (div_lt_iff₀ hpos4).2
      (by linarith : A < (-(w * (1 + y + 1 / 4))) * (4 * (m : ℝ) ^ 2))
    have he : -(1 / (4 * (m : ℝ) ^ 2)) * A = -(A / (4 * (m : ℝ) ^ 2)) := by ring
    linarith
  linarith

/-- The right tail in the margin estimate of Lemma 4.2. -/
theorem profile_ratio_right {m : ℕ} (hm : 4 ≤ m) {y w U A : ℝ} (hw : 0 < w)
    (hu : |U - w * HProf m y| < 1 / 4 * w) (ha : |A - w * HProfAbs m y| < 1 / 4 * w)
    (hA : 0 < A) (hy_ge : 2 * (m : ℝ) ≤ y) :
    1 / (4 * (m : ℝ) ^ 2) ≤ (-1 : ℝ) ^ m * (U / A) := by
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hH3 := HProf_ge_last hm (by linarith : (2 * (m : ℝ) - 5) ≤ y)
  let Y := y - (2 * (m : ℝ) - 5)
  have hY5 : 5 ≤ Y := by dsimp [Y]; linarith
  have hu_lo : w * (Y - 5 / 4) < (-1 : ℝ) ^ m * (U) := by
    have hpm : |(-1 : ℝ) ^ m * (U - w * HProf m y)| < (1 / 4) * w := by
      rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hlo := (abs_lt.1 hpm).1
    have hmul : (-1 : ℝ) ^ m * (U - w * HProf m y) =
        (-1 : ℝ) ^ m * (U) - w * ((-1 : ℝ) ^ m * HProf m y) := by ring
    rw [hmul, hH3.1] at hlo
    dsimp [Y]; linarith
  have hw_hi : A < w * (2 * (m : ℝ) ^ 2 + (2 * m - 1) * Y) := by
    have hhi := (abs_lt.1 ha).2
    rw [hH3.2] at hhi
    have hdrop : 2 * (m : ℝ) ^ 2 - 4 * m + 1 + (2 * m - 1) * Y + 1 / 4 <
        2 * (m : ℝ) ^ 2 + (2 * m - 1) * Y := by linarith
    dsimp [Y] at hdrop ⊢; nlinarith
  have hmain : 2 * (m : ℝ) ^ 2 + (2 * m - 1) * Y ≤ 4 * (m : ℝ) ^ 2 * (Y - 5 / 4) := by
    have hquad : 0 ≤ (4 * (m : ℝ) ^ 2 - 2 * m + 1) * (Y - 5) + (13 * (m : ℝ) ^ 2 - 10 * m + 5) := by
      have h1 : 0 ≤ 4 * (m : ℝ) ^ 2 - 2 * m + 1 := by nlinarith
      have h2 : 0 ≤ 13 * (m : ℝ) ^ 2 - 10 * m + 5 := by nlinarith
      nlinarith
    linarith
  rw [mul_div_assoc', le_div_iff₀ hA]
  have hpos4 : (0 : ℝ) < 4 * (m : ℝ) ^ 2 := by positivity
  have h1 : A < w * (4 * (m : ℝ) ^ 2 * (Y - 5 / 4)) := by nlinarith
  have h2 : 1 / (4 * (m : ℝ) ^ 2) * A < w * (Y - 5 / 4) := by
    rw [one_div_mul_eq_div, div_lt_iff₀ hpos4]; linarith
  linarith

/-- The margin estimate of Lemma 4.2 near a knot of the profile. -/
theorem profile_ratio_knot {m : ℕ} (hm : 4 ≤ m) {y w U A : ℝ} (hw : 0 < w)
    (hu : |U - w * HProf m y| < 1 / 4 * w) (ha : |A - w * HProfAbs m y| < 1 / 4 * w)
    (hA : 0 < A) {k : ℕ} (hk : k < m) (hnear : |y - hKnot k| < 1 / 8) :
    1 / (4 * (m : ℝ) ^ 2) ≤ (-1 : ℝ) ^ k * (U / A) := by
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have ⟨hlipH, hlipA, _, hknot_ub⟩ := HProf_lipschitz_and_bounds hm
  have hHat := HProf_at_knot hm hk
  have hHdiff : |HProf m y - (-1 : ℝ) ^ k| < 1 / 4 := by
    rw [← hHat]
    calc |HProf m y - HProf m (hKnot k)| ≤ 2 * |y - hKnot k| := hlipH y (hKnot k)
      _ < 2 * (1 / 8) := by linarith
      _ = 1 / 4 := by norm_num
  have hAdiff : |HProfAbs m y - HProfAbs m (hKnot k)| < (2 * m - 1) / 8 := by
    have hm_pos : (0 : ℝ) < 2 * m - 1 := by linarith
    calc |HProfAbs m y - HProfAbs m (hKnot k)| ≤ (2 * m - 1) * |y - hKnot k| :=
          hlipA y (hKnot k)
      _ < (2 * m - 1) * (1 / 8) := mul_lt_mul_of_pos_left hnear hm_pos
      _ = (2 * m - 1) / 8 := by ring
  have hu_lo : (1 / 2) * w < (-1 : ℝ) ^ k * (U) := by
    have h1 : |(-1 : ℝ) ^ k * (U - w * HProf m y)| < (1 / 4) * w := by
      rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h2 : |(-1 : ℝ) ^ k * (HProf m y - (-1 : ℝ) ^ k)| < 1 / 4 := by
      rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hpow2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hlo1 := (abs_lt.1 h1).1
    have hlo2 := (abs_lt.1 h2).1
    have hmul1 : (-1 : ℝ) ^ k * (U - w * HProf m y) =
        (-1 : ℝ) ^ k * (U) - w * ((-1 : ℝ) ^ k * HProf m y) := by ring
    have hmul2 : (-1 : ℝ) ^ k * (HProf m y - (-1 : ℝ) ^ k) =
        (-1 : ℝ) ^ k * HProf m y - 1 := by rw [mul_sub, hpow2]
    rw [hmul1] at hlo1; rw [hmul2] at hlo2
    nlinarith
  have hw_hi : A < 2 * (m : ℝ) ^ 2 * w := by
    have hhi1 := (abs_lt.1 ha).2
    have hhi2 := (abs_lt.1 hAdiff).2
    have hkb := hknot_ub k hk
    have hbound : 2 * (m : ℝ) ^ 2 - 4 * m + 1 + (2 * m - 1) / 8 + 1 / 4 < 2 * (m : ℝ) ^ 2 := by
      linarith
    nlinarith
  rw [mul_div_assoc', le_div_iff₀ hA]
  have hpos4 : (0 : ℝ) < 4 * (m : ℝ) ^ 2 := by positivity
  have h1 : 1 / (4 * (m : ℝ) ^ 2) * A < (1 / 2) * w := by
    rw [one_div_mul_eq_div, div_lt_iff₀ hpos4]; linarith
  linarith

/-- The estimate (4.1), Lemma 4.2(2), and the margin near a knot that Lemma 4.2(3) uses. -/
theorem stepMargin_pointwise {n m : ℕ} (hm : 4 ≤ m) {v_in : Fin n → ℝ} {v_out : Fin m → ℝ}
    {vmin ξ ε : ℝ} (hvmin : 0 < vmin) (hv_in : ∀ i, vmin ≤ |v_in i|)
    (hv_out : ∀ k : Fin m, 0 < (-1 : ℝ) ^ (k.1 + 1) * v_out k)
    (hξ : 0 < ξ) (hε : ε ≤ vmin / (4 * vL1 v_out))
    {W' : Matrix (Fin m) (Fin n) ℝ} (hW : ∀ k j, |W' k j - stepCenter v_in v_out ξ k j| < ε)
    {z : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i) (hne : z ≠ 0) :
    let w_in := absVec v_in ⬝ᵥ z
    let y := (2 * (m : ℝ) / ξ) * normCoord v_in z
    let z' := layer W' z
    (0 < w_in) ∧
    (∀ k : Fin m, ∃ e : ℝ, |e| < 1 / 8 ∧
      W'.mulVec z k = (|hCoeff k.1| / |v_out k|) * w_in * (hSign k.1 * (y - hKnot k.1) + e)) ∧
    (z' ≠ 0 ∧ (∀ k, 0 ≤ z' k) ∧ 0 < absVec v_out ⬝ᵥ z') ∧
    (normCoord v_in z ≤ -ξ →
      (∀ k : Fin m, hSign k.1 * W'.mulVec z k < 0) ∧
      normCoord v_out z' ≤ -(1 / (4 * (m : ℝ) ^ 2))) ∧
    (ξ ≤ normCoord v_in z →
      (∀ k : Fin m, 0 < hSign k.1 * W'.mulVec z k) ∧
      1 / (4 * (m : ℝ) ^ 2) ≤ (-1 : ℝ) ^ m * normCoord v_out z') ∧
    (∀ k : Fin m, |y - hKnot k.1| < 1 / 8 →
      1 / (4 * (m : ℝ) ^ 2) ≤ (-1 : ℝ) ^ k.1 * normCoord v_out z') := by
  intro w_in y z'
  have hw_in : 0 < w_in := absVec_dot_pos hvmin hv_in hz hne
  have hsum_pos : 0 < ∑ i, z i := sum_nonneg_pos_of_ne_zero hz hne
  have hsum_le : vmin * (∑ i, z i) ≤ w_in := mul_sum_le_absVec_dot hv_in hz
  have hvout_ne : ∀ k : Fin m, v_out k ≠ 0 := fun k h0 => by
    have := hv_out k; rw [h0, mul_zero] at this; linarith
  have hvL1_pos : 0 < vL1 v_out := vL1_pos (by omega) v_out hvout_ne
  have hΔ_bound : ∀ k : Fin m, |((W' - stepCenter v_in v_out ξ).mulVec z) k| < (ε / vmin) * w_in := by
    intro k
    have h1 : |∑ j, (W' k j - stepCenter v_in v_out ξ k j) * z j| ≤
        ∑ j, |W' k j - stepCenter v_in v_out ξ k j| * z j := by
      calc |∑ j, (W' k j - stepCenter v_in v_out ξ k j) * z j|
          ≤ ∑ j, |(W' k j - stepCenter v_in v_out ξ k j) * z j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |W' k j - stepCenter v_in v_out ξ k j| * z j :=
            Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hz j)]
    have hex_pos : ∃ j : Fin n, 0 < z j := by
      by_contra hall; push Not at hall
      apply hne; funext j; exact le_antisymm (hall j) (hz j)
    have h2 : ∑ j, |W' k j - stepCenter v_in v_out ξ k j| * z j < ε * (∑ j, z j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hW k j).le (hz j)) ?_
      obtain ⟨j₀, hj₀⟩ := hex_pos
      exact ⟨j₀, Finset.mem_univ _, mul_lt_mul_of_pos_right (hW k j₀) hj₀⟩
    have h3 : ε * (∑ j, z j) ≤ (ε / vmin) * w_in := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hvmin]
      have hεnn : 0 ≤ ε := le_of_lt (lt_of_le_of_lt (abs_nonneg _) (hW k (Classical.choose hex_pos)))
      nlinarith
    have hrew : ((W' - stepCenter v_in v_out ξ).mulVec z) k =
        ∑ j, (W' k j - stepCenter v_in v_out ξ k j) * z j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hrew]; linarith
  -- Exact center formula: (stepCenter.mulVec z) k = κ_k * w_in * hSign k * (y - hKnot k)
  have hcenter_eq : ∀ k : Fin m,
      (stepCenter v_in v_out ξ).mulVec z k =
        (|hCoeff k.1| / |v_out k|) * w_in * (hSign k.1 * (y - hKnot k.1)) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, stepCenter]
    have h1 : (∑ j, (|hCoeff k.1| / |v_out k|) * hSign k.1 *
        ((2 * (m : ℝ) / ξ) * v_in j - hKnot k.1 * |v_in j|) * z j) =
        (|hCoeff k.1| / |v_out k|) * hSign k.1 *
          ((2 * (m : ℝ) / ξ) * (v_in ⬝ᵥ z) - hKnot k.1 * (absVec v_in ⬝ᵥ z)) := by
      simp only [dotProduct, absVec, Finset.mul_sum, mul_sub]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have hyw : y * w_in = (2 * (m : ℝ) / ξ) * (v_in ⬝ᵥ z) := by
      dsimp [y, normCoord]; change (2 * (m : ℝ) / ξ) * (v_in ⬝ᵥ z / w_in) * w_in = _
      field_simp [hw_in.ne']
    rw [← hyw]; ring
  -- Equation (4.1)
  have h41 : ∀ k : Fin m, ∃ e : ℝ, |e| < 1 / 8 ∧
      W'.mulVec z k = (|hCoeff k.1| / |v_out k|) * w_in * (hSign k.1 * (y - hKnot k.1) + e) := by
    intro k
    let κ := |hCoeff k.1| / |v_out k|
    have hκ_pos : 0 < κ := div_pos (by linarith [two_le_abs_hCoeff k.1]) (abs_pos.2 (hvout_ne k))
    have hκ_ge : 2 / vL1 v_out ≤ κ := by
      have hle : |v_out k| ≤ vL1 v_out :=
        Finset.single_le_sum (fun j _ => abs_nonneg (v_out j)) (Finset.mem_univ k)
      have h2 : (2 : ℝ) ≤ |hCoeff k.1| := two_le_abs_hCoeff k.1
      rw [div_le_div_iff₀ hvL1_pos (abs_pos.2 (hvout_ne k))]
      nlinarith
    let e := ((W' - stepCenter v_in v_out ξ).mulVec z) k / (κ * w_in)
    refine ⟨e, ?_, ?_⟩
    · dsimp [e]
      rw [abs_div, abs_of_pos (mul_pos hκ_pos hw_in), div_lt_iff₀ (mul_pos hκ_pos hw_in)]
      have h1 := hΔ_bound k
      have h2 : (ε / vmin) * w_in ≤ (1 / 8) * (κ * w_in) := by
        have hε2 : ε / vmin ≤ 1 / (4 * vL1 v_out) := by
          rw [div_le_iff₀ hvmin]; calc ε ≤ vmin / (4 * vL1 v_out) := hε
            _ = 1 / (4 * vL1 v_out) * vmin := by ring
        have h3 : (1 / (4 * vL1 v_out)) ≤ (1 / 8) * κ := by
          have : (1 / 8 : ℝ) * (2 / vL1 v_out) = 1 / (4 * vL1 v_out) := by ring
          nlinarith
        nlinarith
      linarith
    · have hsplit : W'.mulVec z k = (stepCenter v_in v_out ξ).mulVec z k +
          ((W' - stepCenter v_in v_out ξ).mulVec z) k := by
        simp [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, hcenter_eq k]
      change κ * w_in * (hSign k.1 * (y - hKnot k.1)) + _ = κ * w_in * (hSign k.1 * (y - hKnot k.1) + e)
      dsimp [e]
      field_simp [hκ_pos.ne', hw_in.ne']
  -- Equation (4.2): v_out · z' = w_in * (HProf m y + θ_u) and |v_out| · z' = w_in * (HProfAbs m y + θ_w)
  have hv_kappa : ∀ k : Fin m, v_out k * (|hCoeff k.1| / |v_out k|) = hCoeff k.1 := by
    intro k
    have hsign : v_out k / |v_out k| = (-1 : ℝ) ^ (k.1 + 1) := by
      have hpos := hv_out k
      rcases Nat.even_or_odd (k.1 + 1) with he | ho
      · rw [he.neg_one_pow] at hpos ⊢
        rw [one_mul] at hpos
        rw [abs_of_pos hpos, div_self hpos.ne']
      · rw [ho.neg_one_pow] at hpos ⊢
        have hneg : v_out k < 0 := by linarith
        rw [abs_of_neg hneg, div_neg, div_self hneg.ne]
    calc v_out k * (|hCoeff k.1| / |v_out k|)
        = (v_out k / |v_out k|) * |hCoeff k.1| := by ring
      _ = (-1 : ℝ) ^ (k.1 + 1) * |hCoeff k.1| := by rw [hsign]
      _ = hCoeff k.1 := (hCoeff_sign k.1).symm
  have h42_u : |v_out ⬝ᵥ z' - w_in * HProf m y| < (1 / 4) * w_in := by
    have hcenter_sum : ∑ k : Fin m, v_out k * max 0 ((stepCenter v_in v_out ξ).mulVec z k) =
        w_in * HProf m y := by
      rw [HProf, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcenter_eq k, max_zero_mul_nonneg (mul_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)) hw_in.le)]
      calc v_out k * ((|hCoeff k.1| / |v_out k|) * w_in * max 0 (hSign k.1 * (y - hKnot k.1)))
          = w_in * ((v_out k * (|hCoeff k.1| / |v_out k|)) * max 0 (hSign k.1 * (y - hKnot k.1))) := by ring
        _ = w_in * (hCoeff k.1 * max 0 (hSign k.1 * (y - hKnot k.1))) := by rw [hv_kappa k]
    rw [← hcenter_sum]
    have hdiff : v_out ⬝ᵥ z' - ∑ k : Fin m, v_out k * max 0 ((stepCenter v_in v_out ξ).mulVec z k) =
        ∑ k : Fin m, v_out k * (max 0 (W'.mulVec z k) - max 0 ((stepCenter v_in v_out ξ).mulVec z k)) := by
      simp only [dotProduct, z', layer, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hdiff]
    calc |∑ k : Fin m, v_out k * (max 0 (W'.mulVec z k) - max 0 ((stepCenter v_in v_out ξ).mulVec z k))|
        ≤ ∑ k : Fin m, |v_out k * (max 0 (W'.mulVec z k) - max 0 ((stepCenter v_in v_out ξ).mulVec z k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin m, |v_out k| * |((W' - stepCenter v_in v_out ξ).mulVec z) k| := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hsub : W'.mulVec z k - (stepCenter v_in v_out ξ).mulVec z k =
              ((W' - stepCenter v_in v_out ξ).mulVec z) k := by
            simp [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
          rw [← hsub]
          exact abs_max_zero_sub_le _ _
      _ < ∑ k : Fin m, |v_out k| * ((ε / vmin) * w_in) := by
          refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun k _ =>
            mul_lt_mul_of_pos_left (hΔ_bound k) (abs_pos.2 (hvout_ne k))
      _ = vL1 v_out * ((ε / vmin) * w_in) := by rw [← Finset.sum_mul, vL1]
      _ ≤ (1 / 4) * w_in := by
          have hε2 : vL1 v_out * (ε / vmin) ≤ 1 / 4 := by
            rw [mul_div_assoc', div_le_iff₀ hvmin]
            calc vL1 v_out * ε ≤ vL1 v_out * (vmin / (4 * vL1 v_out)) :=
                  mul_le_mul_of_nonneg_left hε hvL1_pos.le
              _ = 1 / 4 * vmin := by field_simp [hvL1_pos.ne']
          nlinarith
  have h42_w : |absVec v_out ⬝ᵥ z' - w_in * HProfAbs m y| < (1 / 4) * w_in := by
    have hcenter_sum : ∑ k : Fin m, |v_out k| * max 0 ((stepCenter v_in v_out ξ).mulVec z k) =
        w_in * HProfAbs m y := by
      rw [HProfAbs, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcenter_eq k, max_zero_mul_nonneg (mul_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)) hw_in.le)]
      have hv_abs : |v_out k| * (|hCoeff k.1| / |v_out k|) = |hCoeff k.1| := by
        field_simp [(abs_pos.2 (hvout_ne k)).ne']
      calc |v_out k| * ((|hCoeff k.1| / |v_out k|) * w_in * max 0 (hSign k.1 * (y - hKnot k.1)))
          = w_in * ((|v_out k| * (|hCoeff k.1| / |v_out k|)) * max 0 (hSign k.1 * (y - hKnot k.1))) := by ring
        _ = w_in * (|hCoeff k.1| * max 0 (hSign k.1 * (y - hKnot k.1))) := by rw [hv_abs]
    rw [← hcenter_sum]
    have hdiff : absVec v_out ⬝ᵥ z' - ∑ k : Fin m, |v_out k| * max 0 ((stepCenter v_in v_out ξ).mulVec z k) =
        ∑ k : Fin m, |v_out k| * (max 0 (W'.mulVec z k) - max 0 ((stepCenter v_in v_out ξ).mulVec z k)) := by
      simp only [dotProduct, absVec, z', layer, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hdiff]
    calc |∑ k : Fin m, |v_out k| * (max 0 (W'.mulVec z k) - max 0 ((stepCenter v_in v_out ξ).mulVec z k))|
        ≤ ∑ k : Fin m, |(|v_out k| * (max 0 (W'.mulVec z k) - max 0 ((stepCenter v_in v_out ξ).mulVec z k)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin m, |v_out k| * |((W' - stepCenter v_in v_out ξ).mulVec z) k| := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hsub : W'.mulVec z k - (stepCenter v_in v_out ξ).mulVec z k =
              ((W' - stepCenter v_in v_out ξ).mulVec z) k := by
            simp [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
          rw [← hsub]
          exact abs_max_zero_sub_le _ _
      _ < ∑ k : Fin m, |v_out k| * ((ε / vmin) * w_in) := by
          refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun k _ =>
            mul_lt_mul_of_pos_left (hΔ_bound k) (abs_pos.2 (hvout_ne k))
      _ = vL1 v_out * ((ε / vmin) * w_in) := by rw [← Finset.sum_mul, vL1]
      _ ≤ (1 / 4) * w_in := by
          have hε2 : vL1 v_out * (ε / vmin) ≤ 1 / 4 := by
            rw [mul_div_assoc', div_le_iff₀ hvmin]
            calc vL1 v_out * ε ≤ vL1 v_out * (vmin / (4 * vL1 v_out)) :=
                  mul_le_mul_of_nonneg_left hε hvL1_pos.le
              _ = 1 / 4 * vmin := by field_simp [hvL1_pos.ne']
          nlinarith
  have ⟨hlipH, hlipA, hge13, hknot_ub⟩ := HProf_lipschitz_and_bounds hm
  have hw_out_pos : 0 < absVec v_out ⬝ᵥ z' := by
    have h13 := hge13 y
    have hlt := (abs_lt.1 h42_w).1
    nlinarith
  have hz'_ne : z' ≠ 0 := by
    intro h0; rw [h0, dotProduct_zero] at hw_out_pos; linarith
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨hw_in, h41, ⟨hz'_ne, fun k => le_max_left _ _, hw_out_pos⟩, ?_, ?_, ?_⟩
  · -- Left tail: normCoord v_in z ≤ -ξ
    intro hx
    have hy_le : y ≤ -(2 * (m : ℝ)) := by
      dsimp [y]
      have : (2 * (m : ℝ) / ξ) * normCoord v_in z ≤ (2 * (m : ℝ) / ξ) * (-ξ) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      have hsimp : (2 * (m : ℝ) / ξ) * (-ξ) = -(2 * (m : ℝ)) := by field_simp [hξ.ne']
      linarith
    constructor
    · intro k
      obtain ⟨e, he, hWk⟩ := h41 k
      rw [hWk]
      have hκw : 0 < (|hCoeff k.1| / |v_out k|) * w_in :=
        mul_pos (div_pos (by linarith [two_le_abs_hCoeff k.1]) (abs_pos.2 (hvout_ne k))) hw_in
      have hkn0 : 0 ≤ hKnot k.1 := hKnot_zero ▸ hKnot_strictMono.monotone (Nat.zero_le k.1)
      have hrew : hSign k.1 * ((|hCoeff k.1| / |v_out k|) * w_in * (hSign k.1 * (y - hKnot k.1) + e)) =
          ((|hCoeff k.1| / |v_out k|) * w_in) * (hSign k.1 ^ 2 * (y - hKnot k.1) + hSign k.1 * e) := by ring
      rw [hrew, hSign_sq]
      have hse : hSign k.1 * e < 1 / 8 := by
        have := abs_lt.1 (by rwa [abs_mul, hSign_abs, one_mul] : |hSign k.1 * e| < 1 / 8)
        exact this.2
      exact mul_neg_of_pos_of_neg hκw (by linarith)
    · exact profile_ratio_left hm hw_in h42_u h42_w hw_out_pos hy_le
  · -- Right tail: ξ ≤ normCoord v_in z
    intro hx
    have hy_ge : 2 * (m : ℝ) ≤ y := by
      dsimp [y]
      have : (2 * (m : ℝ) / ξ) * ξ ≤ (2 * (m : ℝ) / ξ) * normCoord v_in z :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      have hsimp : (2 * (m : ℝ) / ξ) * ξ = 2 * (m : ℝ) := by field_simp [hξ.ne']
      linarith
    constructor
    · intro k
      obtain ⟨e, he, hWk⟩ := h41 k
      rw [hWk]
      have hκw : 0 < (|hCoeff k.1| / |v_out k|) * w_in :=
        mul_pos (div_pos (by linarith [two_le_abs_hCoeff k.1]) (abs_pos.2 (hvout_ne k))) hw_in
      have hkn_le : hKnot k.1 ≤ 2 * (m : ℝ) - 5 := by
        calc hKnot k.1 ≤ hKnot (m - 1) := hKnot_strictMono.monotone (by omega)
          _ = 2 * (m : ℝ) - 5 := hKnot_last hm
      have hrew : hSign k.1 * ((|hCoeff k.1| / |v_out k|) * w_in * (hSign k.1 * (y - hKnot k.1) + e)) =
          ((|hCoeff k.1| / |v_out k|) * w_in) * (hSign k.1 ^ 2 * (y - hKnot k.1) + hSign k.1 * e) := by ring
      rw [hrew, hSign_sq]
      have hse : -(1 / 8) < hSign k.1 * e := by
        have := abs_lt.1 (by rwa [abs_mul, hSign_abs, one_mul] : |hSign k.1 * e| < 1 / 8)
        exact this.1
      exact mul_pos hκw (by linarith)
    · exact profile_ratio_right hm hw_in h42_u h42_w hw_out_pos hy_ge
  · -- Interior knot: |y - hKnot k| < 1/8 → 1/(4m²) ≤ (-1)^k * normCoord v_out z'
    intro k hnear
    exact profile_ratio_knot hm hw_in h42_u h42_w hw_out_pos k.2 hnear

/-- Lemma 4.2(3) at the knots; the margins at the two ends are in `stepMargin_pointwise`. -/
theorem stepMargin_arc {n m : ℕ} (hm : 4 ≤ m) {v_in : Fin n → ℝ} {v_out : Fin m → ℝ}
    {vmin ξ ε : ℝ} (hvmin : 0 < vmin) (hv_in : ∀ i, vmin ≤ |v_in i|)
    (hv_out : ∀ k : Fin m, 0 < (-1 : ℝ) ^ (k.1 + 1) * v_out k)
    (hξ : 0 < ξ) (hε : ε ≤ vmin / (4 * vL1 v_out))
    {W' : Matrix (Fin m) (Fin n) ℝ} (hW : ∀ k j, |W' k j - stepCenter v_in v_out ξ k j| < ε)
    {zA zB : Fin n → ℝ} (hzA : ∀ i, 0 ≤ zA i) (hneA : zA ≠ 0)
    (hzB : ∀ i, 0 ≤ zB i) (hneB : zB ≠ 0)
    (hxA : normCoord v_in zA ≤ -ξ) (hxB : ξ ≤ normCoord v_in zB) :
    ∃ lam : Fin m → ℝ, StrictMono lam ∧ (∀ k, lam k ∈ Ioo 0 1) ∧
      (∀ k : Fin m, ∀ t ∈ Icc 0 1,
        W'.mulVec ((1 - t) • zA + t • zB) k = 0 ↔ t = lam k) ∧
      (∀ k : Fin m, hSign k.1 * W'.mulVec zA k < 0 ∧ 0 < hSign k.1 * W'.mulVec zB k) ∧
      (∀ k : Fin m,
        let zk := layer W' ((1 - lam k) • zA + lam k • zB)
        zk ≠ 0 ∧ (∀ i, 0 ≤ zk i) ∧
        1 / (4 * (m : ℝ) ^ 2) ≤ (-1 : ℝ) ^ k.1 * normCoord v_out zk) := by
  have hA := stepMargin_pointwise hm hvmin hv_in hv_out hξ hε hW hzA hneA
  have hB := stepMargin_pointwise hm hvmin hv_in hv_out hξ hε hW hzB hneB
  have hsA : ∀ k : Fin m, hSign k.1 * W'.mulVec zA k < 0 := (hA.2.2.2.1 hxA).1
  have hsB : ∀ k : Fin m, 0 < hSign k.1 * W'.mulVec zB k := (hB.2.2.2.2.1 hxB).1
  let g : Fin m → ℝ → ℝ := fun k t => hSign k.1 * W'.mulVec ((1 - t) • zA + t • zB) k
  have hg_aff : ∀ k t, g k t = (1 - t) * g k 0 + t * g k 1 := by
    intro k t
    have hmul : W'.mulVec ((1 - t) • zA + t • zB) k =
        (1 - t) * W'.mulVec zA k + t * W'.mulVec zB k := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; simp
    have hg0 : g k 0 = hSign k.1 * W'.mulVec zA k := by simp [g]
    have hg1 : g k 1 = hSign k.1 * W'.mulVec zB k := by simp [g]
    rw [hg0, hg1]; dsimp [g]; rw [hmul]; ring
  let lam : Fin m → ℝ := fun k => -g k 0 / (g k 1 - g k 0)
  have hlam_Ioo : ∀ k : Fin m, lam k ∈ Ioo 0 1 := by
    intro k
    have h0 : g k 0 < 0 := by simpa [g] using hsA k
    have h1 : 0 < g k 1 := by simpa [g] using hsB k
    refine ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  have hlam_zero : ∀ k : Fin m, ∀ t ∈ Icc 0 1,
      W'.mulVec ((1 - t) • zA + t • zB) k = 0 ↔ t = lam k := by
    intro k t _
    have hsign_ne : hSign k.1 ≠ 0 := by unfold hSign; split_ifs <;> norm_num
    have h0 : g k 0 < 0 := by simpa [g] using hsA k
    have h1 : 0 < g k 1 := by simpa [g] using hsB k
    have hden : g k 1 - g k 0 ≠ 0 := by linarith
    constructor
    · intro hz
      have hgt : g k t = 0 := by dsimp [g]; rw [hz, mul_zero]
      rw [hg_aff k t] at hgt
      dsimp [lam]; field_simp [hden]; linarith
    · rintro rfl
      have hgt : g k (lam k) = 0 := by
        rw [hg_aff k (lam k)]; dsimp [lam]; field_simp [hden]; ring
      exact (mul_eq_zero.1 hgt).resolve_left hsign_ne
  -- Chord vectors are nonnegative and nonzero on [0, 1]
  have hchord_pos : ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ i, 0 ≤ ((1 - t) • zA + t • zB) i) ∧ (1 - t) • zA + t • zB ≠ 0 := by
    intro t ht
    refine ⟨fun i => add_nonneg (mul_nonneg (by linarith [ht.2]) (hzA i)) (mul_nonneg ht.1 (hzB i)), ?_⟩
    intro h0
    have hw : absVec v_in ⬝ᵥ ((1 - t) • zA + t • zB) = 0 := by rw [h0, dotProduct_zero]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hw
    linarith [conv_pos hA.1 hB.1 ht]
  -- At lam k, |y(lam k) - hKnot k| < 1/8
  have hnear : ∀ k : Fin m,
      |(2 * (m : ℝ) / ξ) * normCoord v_in ((1 - lam k) • zA + lam k • zB) - hKnot k.1| < 1 / 8 := by
    intro k
    have hkIcc : lam k ∈ Icc (0 : ℝ) 1 := ⟨(hlam_Ioo k).1.le, (hlam_Ioo k).2.le⟩
    have hc := hchord_pos (lam k) hkIcc
    have hp := stepMargin_pointwise hm hvmin hv_in hv_out hξ hε hW hc.1 hc.2
    obtain ⟨e, he, hWk⟩ := hp.2.1 k
    have hW0 : W'.mulVec ((1 - lam k) • zA + lam k • zB) k = 0 := (hlam_zero k (lam k) hkIcc).2 rfl
    rw [hW0] at hWk
    have hvout_ne : v_out k ≠ 0 := fun h0 => by
      have := hv_out k; rw [h0, mul_zero] at this; linarith
    have hκw : (|hCoeff k.1| / |v_out k|) * (absVec v_in ⬝ᵥ ((1 - lam k) • zA + lam k • zB)) ≠ 0 :=
      (mul_pos (div_pos (by linarith [two_le_abs_hCoeff k.1]) (abs_pos.2 hvout_ne)) hp.1).ne'
    have hsum0 : hSign k.1 * ((2 * (m : ℝ) / ξ) * normCoord v_in ((1 - lam k) • zA + lam k • zB) -
        hKnot k.1) + e = 0 := (mul_eq_zero.1 hWk.symm).resolve_left hκw
    have habs : |hSign k.1 * ((2 * (m : ℝ) / ξ) * normCoord v_in ((1 - lam k) • zA + lam k • zB) -
        hKnot k.1)| = |e| := by
      have : hSign k.1 * ((2 * (m : ℝ) / ξ) * normCoord v_in ((1 - lam k) • zA + lam k • zB) -
          hKnot k.1) = -e := by linarith
      rw [this, abs_neg]
    rw [abs_mul, hSign_abs, one_mul] at habs
    linarith
  have hmono_x := normCoord_chord_strictMono hA.1 hB.1 (by linarith)
  have hlam_mono : StrictMono lam := by
    intro k₁ k₂ hlt
    have hkn : hKnot k₁.1 + 1 ≤ hKnot k₂.1 := by
      have h1 : hKnot k₁.1 + 1 ≤ hKnot (k₁.1 + 1) := by linarith [hKnot_step k₁.1]
      have h2 : hKnot (k₁.1 + 1) ≤ hKnot k₂.1 := hKnot_strictMono.monotone (by omega)
      linarith
    have hn1 := abs_lt.1 (hnear k₁)
    have hn2 := abs_lt.1 (hnear k₂)
    have hy_lt : (2 * (m : ℝ) / ξ) * normCoord v_in ((1 - lam k₁) • zA + lam k₁ • zB) <
        (2 * (m : ℝ) / ξ) * normCoord v_in ((1 - lam k₂) • zA + lam k₂ • zB) := by linarith
    have hx_lt : normCoord v_in ((1 - lam k₁) • zA + lam k₁ • zB) <
        normCoord v_in ((1 - lam k₂) • zA + lam k₂ • zB) :=
      lt_of_mul_lt_mul_left hy_lt (by positivity)
    by_contra hge; push Not at hge
    have := hmono_x.monotoneOn ⟨(hlam_Ioo k₂).1.le, (hlam_Ioo k₂).2.le⟩
      ⟨(hlam_Ioo k₁).1.le, (hlam_Ioo k₁).2.le⟩ hge
    linarith
  refine ⟨lam, hlam_mono, hlam_Ioo, hlam_zero, fun k => ⟨hsA k, hsB k⟩, fun k => ?_⟩
  have hkIcc : lam k ∈ Icc (0 : ℝ) 1 := ⟨(hlam_Ioo k).1.le, (hlam_Ioo k).2.le⟩
  have hc := hchord_pos (lam k) hkIcc
  have hp := stepMargin_pointwise hm hvmin hv_in hv_out hξ hε hW hc.1 hc.2
  exact ⟨hp.2.2.1.1, hp.2.2.1.2.1, hp.2.2.2.2.2 k (hnear k)⟩

/-! ## Section 4.3: Rank-Two Final-Layer Construction (`m ≥ 2`) -/

/-- Sign pattern for the final layer of width `m ≥ 2`: `+1` on rows `0, …, m - 2`, `-1` on row `m - 1`. -/
def finalSign (m : ℕ) (k : Fin m) : ℝ :=
  if k.1 + 1 = m then -1 else 1

/-- The center matrix of the last layer in Section 4.3. Row `k`, counted from `0`, is
`σ_k (K v_in - k |v_in|)` with `K = 2 m / ξ` and the signs `finalSign`. The theorems use it for
`m ≥ 2`. -/
noncomputable def finalCenter {n m : ℕ} (v_in : Fin n → ℝ) (ξ : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun k j => finalSign m k * ((2 * (m : ℝ) / ξ) * v_in j - (k.1 : ℝ) * |v_in j|)

/-- Standard all-ones final readout vector `c^* = (1, …, 1)` of Section 4.3. -/
def finalReadout (m : ℕ) : Fin m → ℝ := fun _ => 1

/-- Lemma 4.3(1). -/
theorem finalCenter_rank_two {n m : ℕ} (hm : 2 ≤ m) {v_in : Fin n → ℝ} {ξ : ℝ} (hξ : 0 < ξ)
    (hpos : ∃ i, 0 < v_in i) (hneg : ∃ i, v_in i < 0) :
    (finalCenter (m := m) v_in ξ).rank = 2 := by
  obtain ⟨ipos, hipos⟩ := hpos
  obtain ⟨ineg, hineg⟩ := hneg
  let c₁ : Fin m → ℝ := fun k => finalSign m k * (2 * (m : ℝ) / ξ)
  let c₂ : Fin m → ℝ := fun k => -(finalSign m k * (k.1 : ℝ))
  refine rank_two_of_two_span (finalCenter v_in ξ) v_in (absVec v_in) c₁ c₂
    (fun k => by
      funext j; simp only [finalCenter, c₁, c₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, absVec]
      ring)
    (linearIndep_vec_absVec hipos hineg) ⟨0, by omega⟩ ⟨1, by omega⟩ ?_
  dsimp [c₁, c₂]
  simp only [Nat.cast_zero, mul_zero, neg_zero, Nat.cast_one, mul_one, zero_mul, sub_zero]
  have hs0 : finalSign m ⟨0, by omega⟩ ≠ 0 := by unfold finalSign; split_ifs <;> norm_num
  have hs1 : finalSign m ⟨1, by omega⟩ ≠ 0 := by unfold finalSign; split_ifs <;> norm_num
  have hm_ne : (2 * (m : ℝ) / ξ) ≠ 0 := by positivity
  exact mul_ne_zero (mul_ne_zero hs0 hm_ne) (neg_ne_zero.2 hs1)

/-- Lemma 4.3(2), with the estimate for the rows used in its proof. -/
theorem finalLayer_pointwise {n m : ℕ} (hm : 2 ≤ m) {v_in : Fin n → ℝ}
    {vmin ξ ε : ℝ} (hvmin : 0 < vmin) (hv_in : ∀ i, vmin ≤ |v_in i|)
    (hξ : 0 < ξ) (hε1 : ε ≤ vmin / 8) (hε2 : ε ≤ 1 / 2)
    {W' : Matrix (Fin m) (Fin n) ℝ} (hW : ∀ k j, |W' k j - finalCenter v_in ξ k j| < ε)
    {c : Fin m → ℝ} (hc : ∀ k, |c k - finalReadout m k| < ε)
    {z : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i) (hne : z ≠ 0) :
    let w_in := absVec v_in ⬝ᵥ z
    let y := (2 * (m : ℝ) / ξ) * normCoord v_in z
    (0 < w_in) ∧
    (∀ k : Fin m, 1 / 2 < c k) ∧
    (∀ k : Fin m, ∃ e : ℝ, |e| < 1 / 8 ∧
      W'.mulVec z k = w_in * (finalSign m k * (y - (k.1 : ℝ)) + e)) ∧
    (normCoord v_in z ≤ -ξ →
      (∀ k : Fin m, finalSign m k * W'.mulVec z k < 0) ∧
      (∀ k : Fin m, k.1 + 1 < m → W'.mulVec z k < 0) ∧
      (0 < W'.mulVec z ⟨m - 1, by omega⟩) ∧
      0 < ∑ k : Fin m, c k * layer W' z k) ∧
    (ξ ≤ normCoord v_in z →
      (∀ k : Fin m, 0 < finalSign m k * W'.mulVec z k) ∧
      (∀ k : Fin m, k.1 + 1 < m → 0 < W'.mulVec z k) ∧
      (W'.mulVec z ⟨m - 1, by omega⟩ < 0) ∧
      0 < ∑ k : Fin m, c k * layer W' z k) := by
  intro w_in y
  have hw_in : 0 < w_in := absVec_dot_pos hvmin hv_in hz hne
  have hsum_le : vmin * (∑ i, z i) ≤ w_in := mul_sum_le_absVec_dot hv_in hz
  have hc_pos : ∀ k : Fin m, 1 / 2 < c k := fun k => by
    have := (abs_lt.1 (hc k)).1; dsimp [finalReadout] at this; linarith
  have hex_pos : ∃ j : Fin n, 0 < z j := by
    by_contra hall; push Not at hall
    apply hne; funext j; exact le_antisymm (hall j) (hz j)
  have hΔ_bound : ∀ k : Fin m, |((W' - finalCenter v_in ξ).mulVec z) k| < (1 / 8) * w_in := by
    intro k
    have h1 : |∑ j, (W' k j - finalCenter v_in ξ k j) * z j| ≤
        ∑ j, |W' k j - finalCenter v_in ξ k j| * z j := by
      calc |∑ j, (W' k j - finalCenter v_in ξ k j) * z j|
          ≤ ∑ j, |(W' k j - finalCenter v_in ξ k j) * z j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |W' k j - finalCenter v_in ξ k j| * z j :=
            Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hz j)]
    have h2 : ∑ j, |W' k j - finalCenter v_in ξ k j| * z j < ε * (∑ j, z j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hW k j).le (hz j)) ?_
      obtain ⟨j₀, hj₀⟩ := hex_pos
      exact ⟨j₀, Finset.mem_univ _, mul_lt_mul_of_pos_right (hW k j₀) hj₀⟩
    have h3 : ε * (∑ j, z j) ≤ (1 / 8) * w_in := by
      have hεnn : 0 ≤ ε := le_of_lt (lt_of_le_of_lt (abs_nonneg _) (hW k (Classical.choose hex_pos)))
      have : ε ≤ (1 / 8) * vmin := by linarith
      nlinarith
    have hrew : ((W' - finalCenter v_in ξ).mulVec z) k =
        ∑ j, (W' k j - finalCenter v_in ξ k j) * z j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hrew]; linarith
  have hcenter_eq : ∀ k : Fin m,
      (finalCenter v_in ξ).mulVec z k = w_in * (finalSign m k * (y - (k.1 : ℝ))) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, finalCenter]
    have h1 : (∑ j, finalSign m k * ((2 * (m : ℝ) / ξ) * v_in j - (k.1 : ℝ) * |v_in j|) * z j) =
        finalSign m k * ((2 * (m : ℝ) / ξ) * (v_in ⬝ᵥ z) - (k.1 : ℝ) * (absVec v_in ⬝ᵥ z)) := by
      simp only [dotProduct, absVec, Finset.mul_sum, mul_sub]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have hyw : y * w_in = (2 * (m : ℝ) / ξ) * (v_in ⬝ᵥ z) := by
      dsimp [y, normCoord]; change (2 * (m : ℝ) / ξ) * (v_in ⬝ᵥ z / w_in) * w_in = _
      field_simp [hw_in.ne']
    rw [← hyw]; ring
  have herr : ∀ k : Fin m, ∃ e : ℝ, |e| < 1 / 8 ∧
      W'.mulVec z k = w_in * (finalSign m k * (y - (k.1 : ℝ)) + e) := by
    intro k
    let e := ((W' - finalCenter v_in ξ).mulVec z) k / w_in
    refine ⟨e, ?_, ?_⟩
    · dsimp [e]; rw [abs_div, abs_of_pos hw_in, div_lt_iff₀ hw_in]; exact hΔ_bound k
    · have hsplit : W'.mulVec z k = (finalCenter v_in ξ).mulVec z k +
          ((W' - finalCenter v_in ξ).mulVec z) k := by
        simp [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, hcenter_eq k]; dsimp [e]; field_simp [hw_in.ne']
  have hfs_sq : ∀ k : Fin m, finalSign m k ^ 2 = 1 := fun k => by unfold finalSign; split_ifs <;> norm_num
  have hfs_abs : ∀ k : Fin m, |finalSign m k| = 1 := fun k => by unfold finalSign; split_ifs <;> norm_num
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨hw_in, hc_pos, herr, ?_, ?_⟩
  · -- Left tail: normCoord v_in z ≤ -ξ
    intro hx
    have hy_le : y ≤ -(2 * (m : ℝ)) := by
      dsimp [y]
      have : (2 * (m : ℝ) / ξ) * normCoord v_in z ≤ (2 * (m : ℝ) / ξ) * (-ξ) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      have hsimp : (2 * (m : ℝ) / ξ) * (-ξ) = -(2 * (m : ℝ)) := by field_simp [hξ.ne']
      linarith
    have hall : ∀ k : Fin m, finalSign m k * W'.mulVec z k < 0 := by
      intro k
      obtain ⟨e, he, hWk⟩ := herr k
      rw [hWk]
      have hrew : finalSign m k * (w_in * (finalSign m k * (y - (k.1 : ℝ)) + e)) =
          w_in * (finalSign m k ^ 2 * (y - (k.1 : ℝ)) + finalSign m k * e) := by ring
      rw [hrew, hfs_sq]
      have hse : finalSign m k * e < 1 / 8 := (abs_lt.1 (by rwa [abs_mul, hfs_abs, one_mul])).2
      have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
      exact mul_neg_of_pos_of_neg hw_in (by linarith)
    have hlt : ∀ k : Fin m, k.1 + 1 < m → W'.mulVec z k < 0 := fun k hk => by
      have h := hall k; unfold finalSign at h; rw [if_neg (by omega), one_mul] at h; exact h
    have hlast : 0 < W'.mulVec z ⟨m - 1, by omega⟩ := by
      have h := hall ⟨m - 1, by omega⟩; dsimp only [finalSign] at h
      rw [if_pos (by omega), neg_one_mul] at h; linarith
    refine ⟨hall, hlt, hlast, ?_⟩
    have hterm : 0 < c ⟨m - 1, by omega⟩ * layer W' z ⟨m - 1, by omega⟩ :=
      mul_pos (by linarith [hc_pos ⟨m - 1, by omega⟩]) (by simp only [layer, max_eq_right hlast.le]; exact hlast)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun k => c k * layer W' z k)
      (fun k _ => mul_nonneg (by linarith [hc_pos k]) (le_max_left _ _)) (Finset.mem_univ _))
  · -- Right tail: ξ ≤ normCoord v_in z
    intro hx
    have hy_ge : 2 * (m : ℝ) ≤ y := by
      dsimp [y]
      have : (2 * (m : ℝ) / ξ) * ξ ≤ (2 * (m : ℝ) / ξ) * normCoord v_in z :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      have hsimp : (2 * (m : ℝ) / ξ) * ξ = 2 * (m : ℝ) := by field_simp [hξ.ne']
      linarith
    have hall : ∀ k : Fin m, 0 < finalSign m k * W'.mulVec z k := by
      intro k
      obtain ⟨e, he, hWk⟩ := herr k
      rw [hWk]
      have hrew : finalSign m k * (w_in * (finalSign m k * (y - (k.1 : ℝ)) + e)) =
          w_in * (finalSign m k ^ 2 * (y - (k.1 : ℝ)) + finalSign m k * e) := by ring
      rw [hrew, hfs_sq]
      have hse : -(1 / 8) < finalSign m k * e := (abs_lt.1 (by rwa [abs_mul, hfs_abs, one_mul])).1
      have hkm : (k.1 : ℝ) ≤ (m : ℝ) - 1 := by
        have : k.1 + 1 ≤ m := k.2
        have : (k.1 : ℝ) + 1 ≤ m := by exact_mod_cast this
        linarith
      exact mul_pos hw_in (by linarith)
    have hgt : ∀ k : Fin m, k.1 + 1 < m → 0 < W'.mulVec z k := fun k hk => by
      have h := hall k; unfold finalSign at h; rw [if_neg (by omega), one_mul] at h; exact h
    have hlast : W'.mulVec z ⟨m - 1, by omega⟩ < 0 := by
      have h := hall ⟨m - 1, by omega⟩; dsimp only [finalSign] at h
      rw [if_pos (by omega), neg_one_mul] at h; linarith
    refine ⟨hall, hgt, hlast, ?_⟩
    have h0pos : 0 < W'.mulVec z ⟨0, by omega⟩ := hgt ⟨0, by omega⟩ (by dsimp only; omega)
    have hterm : 0 < c ⟨0, by omega⟩ * layer W' z ⟨0, by omega⟩ :=
      mul_pos (by linarith [hc_pos ⟨0, by omega⟩]) (by simp only [layer, max_eq_right h0pos.le]; exact h0pos)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun k => c k * layer W' z k)
      (fun k _ => mul_nonneg (by linarith [hc_pos k]) (le_max_left _ _)) (Finset.mem_univ _))

/-- The interior knots of Lemma 4.3(3), on one segment. -/
theorem finalLayer_arc_breaks {n m : ℕ} (hm : 2 ≤ m) {v_in : Fin n → ℝ}
    {vmin ξ ε : ℝ} (hvmin : 0 < vmin) (hv_in : ∀ i, vmin ≤ |v_in i|)
    (hξ : 0 < ξ) (hε1 : ε ≤ vmin / 8) (hε2 : ε ≤ 1 / 2)
    {W' : Matrix (Fin m) (Fin n) ℝ} (hW : ∀ k j, |W' k j - finalCenter v_in ξ k j| < ε)
    {c : Fin m → ℝ} (hc : ∀ k, |c k - finalReadout m k| < ε)
    {zA zB : Fin n → ℝ} (hzA : ∀ i, 0 ≤ zA i) (hneA : zA ≠ 0)
    (hzB : ∀ i, 0 ≤ zB i) (hneB : zB ≠ 0)
    (hxA : normCoord v_in zA ≤ -ξ) (hxB : ξ ≤ normCoord v_in zB) :
    ∃ lam : Fin m → ℝ, StrictMono lam ∧ (∀ k, lam k ∈ Ioo 0 1) ∧
      (∀ k, lam k ∈ brk (fun t => ∑ r : Fin m, c r * layer W' ((1 - t) • zA + t • zB) r) 0 1) := by
  have hA := finalLayer_pointwise hm hvmin hv_in hξ hε1 hε2 hW hc hzA hneA
  have hB := finalLayer_pointwise hm hvmin hv_in hξ hε1 hε2 hW hc hzB hneB
  have hsA : ∀ k : Fin m, finalSign m k * W'.mulVec zA k < 0 := (hA.2.2.2.1 hxA).1
  have hsB : ∀ k : Fin m, 0 < finalSign m k * W'.mulVec zB k := (hB.2.2.2.2 hxB).1
  let g : Fin m → ℝ → ℝ := fun k t => W'.mulVec ((1 - t) • zA + t • zB) k
  have hg_aff : ∀ k t, g k t = (1 - t) * g k 0 + t * g k 1 := fun k t => by
    have hmul : W'.mulVec ((1 - t) • zA + t • zB) k =
        (1 - t) * W'.mulVec zA k + t * W'.mulVec zB k := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; simp
    simp [g, hmul]
  have hg_diff_ne : ∀ k : Fin m, g k 1 - g k 0 ≠ 0 := fun k => by
    have h0 := hsA k; have h1 := hsB k
    have h0' : g k 0 = W'.mulVec zA k := by simp [g]
    have h1' : g k 1 = W'.mulVec zB k := by simp [g]
    rw [h0', h1']
    unfold finalSign at h0 h1; split_ifs at h0 h1 <;> linarith
  let lam : Fin m → ℝ := fun k => -g k 0 / (g k 1 - g k 0)
  have hlam_Ioo : ∀ k : Fin m, lam k ∈ Ioo 0 1 := fun k => by
    have h0 := hsA k; have h1 := hsB k
    have h0' : g k 0 = W'.mulVec zA k := by simp [g]
    have h1' : g k 1 = W'.mulVec zB k := by simp [g]
    dsimp [lam]; rw [h0', h1']
    unfold finalSign at h0 h1; split_ifs at h0 h1
    · exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
        (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
    · exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  have hg_zero : ∀ k t, g k t = (g k 1 - g k 0) * (t - lam k) := fun k t => by
    rw [hg_aff k t]; dsimp [lam]; field_simp [hg_diff_ne k]; ring
  have hchord_pos : ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ i, 0 ≤ ((1 - t) • zA + t • zB) i) ∧ (1 - t) • zA + t • zB ≠ 0 := by
    intro t ht
    refine ⟨fun i => add_nonneg (mul_nonneg (by linarith [ht.2]) (hzA i)) (mul_nonneg ht.1 (hzB i)), ?_⟩
    intro h0
    have hw : absVec v_in ⬝ᵥ ((1 - t) • zA + t • zB) = 0 := by rw [h0, dotProduct_zero]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hw
    linarith [conv_pos hA.1 hB.1 ht]
  have hnear : ∀ k : Fin m,
      |(2 * (m : ℝ) / ξ) * normCoord v_in ((1 - lam k) • zA + lam k • zB) - (k.1 : ℝ)| < 1 / 8 := by
    intro k
    have hc' := hchord_pos (lam k) ⟨(hlam_Ioo k).1.le, (hlam_Ioo k).2.le⟩
    have hp := finalLayer_pointwise hm hvmin hv_in hξ hε1 hε2 hW hc hc'.1 hc'.2
    obtain ⟨e, he, hWk⟩ := hp.2.2.1 k
    have h0 : W'.mulVec ((1 - lam k) • zA + lam k • zB) k = 0 := by
      change g k (lam k) = 0; rw [hg_zero, sub_self, mul_zero]
    rw [h0] at hWk
    have hsum0 : finalSign m k * ((2 * (m : ℝ) / ξ) * normCoord v_in ((1 - lam k) • zA + lam k • zB) -
        (k.1 : ℝ)) + e = 0 := (mul_eq_zero.1 hWk.symm).resolve_left hp.1.ne'
    have hfs_abs : |finalSign m k| = 1 := by unfold finalSign; split_ifs <;> norm_num
    have habs : |finalSign m k * ((2 * (m : ℝ) / ξ) * normCoord v_in ((1 - lam k) • zA + lam k • zB) -
        (k.1 : ℝ))| = |e| := by
      have : finalSign m k * ((2 * (m : ℝ) / ξ) * normCoord v_in ((1 - lam k) • zA + lam k • zB) -
          (k.1 : ℝ)) = -e := by linarith
      rw [this, abs_neg]
    rw [abs_mul, hfs_abs, one_mul] at habs
    linarith
  have hmono_x := normCoord_chord_strictMono hA.1 hB.1 (by linarith)
  have hlam_mono : StrictMono lam := by
    intro k₁ k₂ hlt
    have hk12 : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast hlt
    have hn1 := abs_lt.1 (hnear k₁)
    have hn2 := abs_lt.1 (hnear k₂)
    have hy_lt : (2 * (m : ℝ) / ξ) * normCoord v_in ((1 - lam k₁) • zA + lam k₁ • zB) <
        (2 * (m : ℝ) / ξ) * normCoord v_in ((1 - lam k₂) • zA + lam k₂ • zB) := by linarith
    have hx_lt : normCoord v_in ((1 - lam k₁) • zA + lam k₁ • zB) <
        normCoord v_in ((1 - lam k₂) • zA + lam k₂ • zB) :=
      lt_of_mul_lt_mul_left hy_lt (by positivity)
    by_contra hge; push Not at hge
    have := hmono_x.monotoneOn ⟨(hlam_Ioo k₂).1.le, (hlam_Ioo k₂).2.le⟩
      ⟨(hlam_Ioo k₁).1.le, (hlam_Ioo k₁).2.le⟩ hge
    linarith
  refine ⟨lam, hlam_mono, hlam_Ioo, fun k => ⟨hlam_Ioo k, ?_⟩⟩
  -- For r ≠ k, g r (lam k) ≠ 0 so c r * max 0 (g r t) is affine near lam k; at r = k, c k * max 0 (d * (t - lam k))
  have hother : ∀ r : Fin m, r ≠ k → ∃ a b : ℝ, ∀ᶠ t in 𝓝 (lam k),
      c r * layer W' ((1 - t) • zA + t • zB) r = a + b * t := by
    intro r hrk
    have hne_gr : g r (lam k) ≠ 0 := by
      rw [hg_zero]
      exact mul_ne_zero (hg_diff_ne r) (sub_ne_zero.2 fun h => hrk (hlam_mono.injective h.symm))
    have hcont : Continuous (g r) := by
      have : g r = fun t => (1 - t) * g r 0 + t * g r 1 := funext (hg_aff r)
      rw [this]; fun_prop
    rcases lt_or_gt_of_ne hne_gr with hneg | hpos
    · refine ⟨0, 0, ?_⟩
      filter_upwards [hcont.tendsto (lam k) (Iio_mem_nhds hneg)] with t ht
      have ht' : g r t < 0 := ht
      simp only [layer, show W'.mulVec ((1 - t) • zA + t • zB) r = g r t from rfl,
        max_eq_left ht'.le, mul_zero, zero_mul, add_zero]
    · refine ⟨c r * g r 0, c r * (g r 1 - g r 0), ?_⟩
      filter_upwards [hcont.tendsto (lam k) (Ioi_mem_nhds hpos)] with t ht
      have ht' : 0 < g r t := ht
      simp only [layer, show W'.mulVec ((1 - t) • zA + t • zB) r = g r t from rfl,
        max_eq_right ht'.le]
      rw [hg_aff r t]
      ring
  have hch : ∀ r : Fin m, ∃ a b : ℝ, r ≠ k → ∀ᶠ t in 𝓝 (lam k),
      c r * layer W' ((1 - t) • zA + t • zB) r = a + b * t := fun r => by
    by_cases hr : r = k
    · exact ⟨0, 0, fun h => absurd hr h⟩
    · obtain ⟨a, b, hab⟩ := hother r hr; exact ⟨a, b, fun _ => hab⟩
  choose a b hab using hch
  have hall : ∀ᶠ t in 𝓝 (lam k), ∀ r ∈ Finset.univ.erase k,
      c r * layer W' ((1 - t) • zA + t • zB) r = a r + b r * t :=
    (Finset.eventually_all _).2 fun r hr => hab r (Finset.ne_of_mem_erase hr)
  refine not_affAt_add_hinge (x₀ := lam k)
    (a := ∑ r ∈ Finset.univ.erase k, a r) (b := ∑ r ∈ Finset.univ.erase k, b r)
    (c := c k) (d := g k 1 - g k 0) (by linarith [hA.2.1 k]) (hg_diff_ne k) ?_
  filter_upwards [hall] with t ht
  have hsum := Finset.add_sum_erase Finset.univ
    (fun r : Fin m => c r * layer W' ((1 - t) • zA + t • zB) r) (Finset.mem_univ k)
  rw [← hsum, Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.sum_mul, add_comm]
  congr 1
  simp only [layer, show W'.mulVec ((1 - t) • zA + t • zB) k = g k t from rfl, hg_zero k t]

end PlanarReluRobustTiedSectorSaturation
