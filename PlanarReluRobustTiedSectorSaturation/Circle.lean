/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.Local
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Geometry on the unit circle, regularity, rotation invariance, and depth one

2D determinants, continuity and positive homogeneity of all networks (`network_regularity`),
the chord parameterization linking `breakPoints` on open arcs of `S¹` to 1D breaks (`brk`),
non-merging criteria at interior knots and old breakpoints, rotation invariance and reduction
to the canonical first layer (`canonical_first_layer`), and the exact depth-one sector count
(`depth_one_sectors`).
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped BigOperators Topology
open Set

/-! ## 2D determinants and linear forms -/

/-- The 2D determinant `[a, b] = a₁ b₂ - a₂ b₁`. -/
def det2 (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

/-- The Euclidean norm `√(z₁² + z₂²)` on `ℝ²`. -/
noncomputable def euclidNorm (z : ℝ × ℝ) : ℝ := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)

theorem det2_self (a : ℝ × ℝ) : det2 a a = 0 := by simp [det2]; ring
theorem det2_antisymm (a b : ℝ × ℝ) : det2 b a = -det2 a b := by simp [det2]; ring
theorem det2_smul_left (c : ℝ) (a b : ℝ × ℝ) : det2 (c • a) b = c * det2 a b := by
  simp [det2]; ring
theorem det2_smul_right (c : ℝ) (a b : ℝ × ℝ) : det2 a (c • b) = c * det2 a b := by
  simp [det2]; ring
theorem det2_add_left (a b c : ℝ × ℝ) : det2 (a + b) c = det2 a c + det2 b c := by
  simp [det2]; ring
theorem det2_add_right (a b c : ℝ × ℝ) : det2 a (b + c) = det2 a b + det2 a c := by
  simp [det2]; ring
theorem det2_neg_left (a b : ℝ × ℝ) : det2 (-a) b = -det2 a b := by simp [det2]; ring
theorem det2_neg_right (a b : ℝ × ℝ) : det2 a (-b) = -det2 a b := by simp [det2]; ring

/-- Cramer's identity `(1.0)`: `[a, c] b = [b, c] a + [a, b] c`. -/
theorem cramer_id (a b c : ℝ × ℝ) :
    det2 a c • b = det2 b c • a + det2 a b • c := by
  ext <;> simp [det2] <;> ring

/-- `[direction α, direction β] = sin (β - α)`. -/
theorem det2_direction (α β : ℝ) : det2 (direction α) (direction β) = Real.sin (β - α) := by
  simp only [det2, direction, Real.sin_sub]
  ring

theorem direction_mem_unitCircle (φ : ℝ) : direction φ ∈ unitCircle := by
  simp [unitCircle, direction, Real.cos_sq_add_sin_sq]

theorem euclidNorm_eq_one {z : ℝ × ℝ} (hz : z ∈ unitCircle) : euclidNorm z = 1 := by
  have h1 : z.1 ^ 2 + z.2 ^ 2 = 1 := hz
  simp [euclidNorm, h1]

theorem euclidNorm_pos {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < euclidNorm z := by
  refine Real.sqrt_pos.2 ?_
  have h1 : 0 ≤ z.1 ^ 2 := sq_nonneg z.1
  have h2 : 0 ≤ z.2 ^ 2 := sq_nonneg z.2
  rcases eq_or_ne z.1 0 with hx | hx
  · have hy : z.2 ≠ 0 := fun hy => hz (Prod.ext hx hy)
    have : 0 < z.2 ^ 2 := sq_pos_of_ne_zero hy
    linarith
  · have : 0 < z.1 ^ 2 := sq_pos_of_ne_zero hx
    linarith

theorem euclidNorm_smul {c : ℝ} (hc : 0 ≤ c) (z : ℝ × ℝ) :
    euclidNorm (c • z) = c * euclidNorm z := by
  simp only [euclidNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem inv_euclidNorm_smul_mem {z : ℝ × ℝ} (hz : z ≠ 0) :
    (euclidNorm z)⁻¹ • z ∈ unitCircle := by
  have hp : 0 < euclidNorm z := euclidNorm_pos hz
  have hsq : (euclidNorm z) ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg z.1) (sq_nonneg z.2))
  simp only [unitCircle, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow,
    ← mul_add, ← hsq, inv_pow]
  field_simp [hp.ne']

/-- The linear form `z ↦ [a, z]` on `ℝ²`. -/
def det2RightLM (a : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun z := det2 a z
  map_add' _ _ := det2_add_right a _ _
  map_smul' c z := by simp [det2_smul_right]

/-- The linear form `z ↦ [z, b]` on `ℝ²`. -/
def det2LeftLM (b : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun z := det2 z b
  map_add' _ _ := det2_add_left _ _ b
  map_smul' c z := by simp [det2_smul_left]

/-- The unique linear form taking `p ↦ a` and `q ↦ b`, when `[p, q] ≠ 0`. -/
noncomputable def linOfValues (p q : ℝ × ℝ) (a b : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  (det2 p q)⁻¹ • (a • det2LeftLM q + b • det2RightLM p)

theorem linOfValues_apply (p q : ℝ × ℝ) (a b : ℝ) (z : ℝ × ℝ) :
    linOfValues p q a b z = (det2 p q)⁻¹ * (a * det2 z q + b * det2 p z) := by
  simp [linOfValues, det2LeftLM, det2RightLM]; ring

theorem linOfValues_left {p q : ℝ × ℝ} (hpq : det2 p q ≠ 0) (a b : ℝ) :
    linOfValues p q a b p = a := by
  rw [linOfValues_apply, det2_self, mul_zero, add_zero]
  field_simp [hpq]

theorem linOfValues_right {p q : ℝ × ℝ} (hpq : det2 p q ≠ 0) (a b : ℝ) :
    linOfValues p q a b q = b := by
  rw [linOfValues_apply, det2_self, mul_zero, zero_add]
  field_simp [hpq]

/-- Two linear forms on `ℝ²` agreeing on two linearly independent vectors are equal. -/
theorem linearMap_eq_of_det2_ne_zero {l₁ l₂ : (ℝ × ℝ) →ₗ[ℝ] ℝ} {p q : ℝ × ℝ}
    (hpq : det2 p q ≠ 0) (hp : l₁ p = l₂ p) (hq : l₁ q = l₂ q) : l₁ = l₂ := by
  refine LinearMap.ext fun z => ?_
  have h1 : det2 p q * l₁ z = det2 z q * l₁ p + det2 p z * l₁ q := by
    have := congrArg l₁ (cramer_id p z q)
    simpa [map_add, map_smul, smul_eq_mul] using this
  have h2 : det2 p q * l₂ z = det2 z q * l₂ p + det2 p z * l₂ q := by
    have := congrArg l₂ (cramer_id p z q)
    simpa [map_add, map_smul, smul_eq_mul] using this
  have h3 : det2 p q * (l₁ z - l₂ z) = 0 := by rw [mul_sub, h1, h2, hp, hq]; ring
  have h4 := (mul_eq_zero.1 h3).resolve_left hpq
  linarith

/-! ## Regularity: continuity and positive homogeneity (`network_regularity`) -/

/-- A function `f : ℝ² → ℝ` is positively homogeneous of degree 1. -/
def PosHomog (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ (r : ℝ) (z : ℝ × ℝ), 0 ≤ r → f (r • z) = r * f z

theorem max_zero_mul_nonneg {r x : ℝ} (hr : 0 ≤ r) : max 0 (r * x) = r * max 0 x := by
  rw [mul_max_of_nonneg _ _ hr, mul_zero]

theorem layer_continuous {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Continuous (layer M) := by
  refine continuous_pi fun i => ?_
  unfold layer Matrix.mulVec dotProduct
  fun_prop

theorem layer_homog {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) {r : ℝ} (hr : 0 ≤ r)
    (x : Fin n → ℝ) : layer M (r • x) = r • layer M x := by
  funext i
  simp only [layer, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact max_zero_mul_nonneg hr

theorem planarLayer_continuous {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ) :
    Continuous (planarLayer A) := by
  refine continuous_pi fun i => ?_
  unfold planarLayer
  fun_prop

theorem planarLayer_homog {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ) {r : ℝ} (hr : 0 ≤ r)
    (z : ℝ × ℝ) : planarLayer A (r • z) = r • planarLayer A z := by
  funext i
  simp only [planarLayer, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show A i 0 * (r * z.1) + A i 1 * (r * z.2) = r * (A i 0 * z.1 + A i 1 * z.2) by ring]
  exact max_zero_mul_nonneg hr

theorem firstLayer_continuous {n : ℕ} (t s : Fin n → ℝ) : Continuous (firstLayer t s) := by
  refine continuous_pi fun i => ?_
  unfold firstLayer
  fun_prop

theorem firstLayer_homog {n : ℕ} (t s : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) (z : ℝ × ℝ) :
    firstLayer t s (r • z) = r • firstLayer t s z := by
  funext i
  simp only [firstLayer, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show s i * (r * z.2 - t i * (r * z.1)) = r * (s i * (z.2 - t i * z.1)) by ring]
  exact max_zero_mul_nonneg hr

theorem hiddenLayer_continuous (w : ℕ → ℕ) (W : Weights w) (j : ℕ) :
    Continuous (fun x => hiddenLayer w W x j) := by
  induction j with
  | zero => exact continuous_id
  | succ j ih => exact (layer_continuous (W j)).comp ih

theorem hiddenLayer_homog (w : ℕ → ℕ) (W : Weights w) (j : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (x : Fin (w 0) → ℝ) : hiddenLayer w W (r • x) j = r • hiddenLayer w W x j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [hiddenLayer, ih, layer_homog _ hr]

theorem readout_continuous (w : ℕ → ℕ) (W : Weights w) (d : ℕ) (c : Fin (w d) → ℝ) :
    Continuous (readout w W d c) := by
  unfold readout
  refine continuous_finset_sum _ fun i _ => ?_
  exact continuous_const.mul ((continuous_apply i).comp (hiddenLayer_continuous w W d))

theorem readout_homog (w : ℕ → ℕ) (W : Weights w) (d : ℕ) (c : Fin (w d) → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (x : Fin (w 0) → ℝ) :
    readout w W d c (r • x) = r * readout w W d c x := by
  simp only [readout, hiddenLayer_homog w W d hr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Regularity.** Every network, with an arbitrary first layer `A` or a canonical one with
arbitrary real `t` and `s`, is continuous and positively homogeneous of degree one. -/
theorem network_regularity (w : ℕ → ℕ) (A : Matrix (Fin (w 0)) (Fin 2) ℝ)
    (t s : Fin (w 0) → ℝ) (W : Weights w) (d : ℕ) (c : Fin (w d) → ℝ) :
    (Continuous (generalNet w A W d c) ∧
      ∀ (r : ℝ) (z : ℝ × ℝ), 0 ≤ r → generalNet w A W d c (r • z) = r * generalNet w A W d c z) ∧
    (Continuous (net w t s W d c) ∧
      ∀ (r : ℝ) (z : ℝ × ℝ), 0 ≤ r → net w t s W d c (r • z) = r * net w t s W d c z) := by
  refine ⟨⟨(readout_continuous w W d c).comp (planarLayer_continuous A),
    fun r z hr => by simp only [generalNet, planarLayer_homog A hr, readout_homog w W d c hr]⟩,
    ⟨(readout_continuous w W d c).comp (firstLayer_continuous t s),
    fun r z hr => by simp only [net, firstLayer_homog t s hr, readout_homog w W d c hr]⟩⟩

theorem posHomog_generalNet (w : ℕ → ℕ) (A : Matrix (Fin (w 0)) (Fin 2) ℝ) (W : Weights w)
    (d : ℕ) (c : Fin (w d) → ℝ) : PosHomog (generalNet w A W d c) :=
  (network_regularity w A (fun _ => 0) (fun _ => 0) W d c).1.2

theorem posHomog_net (w : ℕ → ℕ) (t s : Fin (w 0) → ℝ) (W : Weights w)
    (d : ℕ) (c : Fin (w d) → ℝ) : PosHomog (net w t s W d c) :=
  (network_regularity w 0 t s W d c).2.2

/-! ## Chord bridge between open arcs of `S¹` and `[0, 1]` -/

/-- The open cone strictly between `p` and `q` (when `[p, q] > 0`). -/
def openCone (p q : ℝ × ℝ) : Set (ℝ × ℝ) := {z | 0 < det2 p z ∧ 0 < det2 z q}

/-- The closed cone between `p` and `q` (when `[p, q] > 0`). -/
def closedCone (p q : ℝ × ℝ) : Set (ℝ × ℝ) := {z | 0 ≤ det2 p z ∧ 0 ≤ det2 z q}

/-- The open arc of `S¹` strictly between `p` and `q` (when `[p, q] > 0`). -/
def openArc (p q : ℝ × ℝ) : Set (ℝ × ℝ) := unitCircle ∩ openCone p q

/-- The chord `(1 - λ) p + λ q`. -/
def chord (p q : ℝ × ℝ) (lam : ℝ) : ℝ × ℝ := (1 - lam) • p + lam • q

/-- Radial projection of the chord onto `S¹`. -/
noncomputable def chordProj (p q : ℝ × ℝ) (lam : ℝ) : ℝ × ℝ :=
  (euclidNorm (chord p q lam))⁻¹ • chord p q lam

/-- The inverse of `chordProj` on `openArc p q`. -/
noncomputable def chordParam (p q z : ℝ × ℝ) : ℝ :=
  det2 p z / (det2 p z + det2 z q)

theorem det2_chord_left (p q : ℝ × ℝ) (lam : ℝ) :
    det2 p (chord p q lam) = lam * det2 p q := by
  simp only [chord, det2_add_right, det2_smul_right, det2_self, mul_zero, zero_add]

theorem det2_chord_right (p q : ℝ × ℝ) (lam : ℝ) :
    det2 (chord p q lam) q = (1 - lam) * det2 p q := by
  simp only [chord, det2_add_left, det2_smul_left, det2_self, mul_zero, add_zero]

theorem chord_ne_zero {p q : ℝ × ℝ} (hpq : 0 < det2 p q) {lam : ℝ} : chord p q lam ≠ 0 := by
  intro h
  have h1 := det2_chord_left p q lam
  have h2 := det2_chord_right p q lam
  rw [h] at h1 h2
  have h01 : lam * det2 p q = 0 := by simpa [det2] using h1.symm
  have h02 : (1 - lam) * det2 p q = 0 := by simpa [det2] using h2.symm
  nlinarith

theorem euclidNorm_chord_pos {p q : ℝ × ℝ} (hpq : 0 < det2 p q) (lam : ℝ) :
    0 < euclidNorm (chord p q lam) :=
  euclidNorm_pos (chord_ne_zero hpq)

theorem chordProj_mem_openArc {p q : ℝ × ℝ} (hpq : 0 < det2 p q) {lam : ℝ}
    (hlam : lam ∈ Ioo 0 1) : chordProj p q lam ∈ openArc p q := by
  refine ⟨inv_euclidNorm_smul_mem (chord_ne_zero hpq), ?_, ?_⟩
  · rw [chordProj, det2_smul_right, det2_chord_left]
    exact mul_pos (inv_pos.2 (euclidNorm_chord_pos hpq lam)) (mul_pos hlam.1 hpq)
  · rw [chordProj, det2_smul_left, det2_chord_right]
    exact mul_pos (inv_pos.2 (euclidNorm_chord_pos hpq lam)) (mul_pos (sub_pos.2 hlam.2) hpq)

theorem chordParam_mem_Ioo {p q z : ℝ × ℝ} (hz : z ∈ openCone p q) :
    chordParam p q z ∈ Ioo 0 1 := by
  have h1 : 0 < det2 p z := hz.1
  have h2 : 0 < det2 z q := hz.2
  refine ⟨div_pos h1 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem chordParam_chordProj {p q : ℝ × ℝ} (hpq : 0 < det2 p q) {lam : ℝ} :
    chordParam p q (chordProj p q lam) = lam := by
  unfold chordParam chordProj
  rw [det2_smul_right, det2_smul_left, det2_chord_left, det2_chord_right]
  have hnorm : (euclidNorm (chord p q lam))⁻¹ ≠ 0 := (inv_pos.2 (euclidNorm_chord_pos hpq lam)).ne'
  have hsum : (euclidNorm (chord p q lam))⁻¹ * (lam * det2 p q) +
      (euclidNorm (chord p q lam))⁻¹ * ((1 - lam) * det2 p q) =
      (euclidNorm (chord p q lam))⁻¹ * det2 p q := by ring
  rw [hsum]
  have hne : euclidNorm (chord p q lam) ≠ 0 := (euclidNorm_chord_pos hpq lam).ne'
  field_simp [hne, hpq.ne']

theorem chordProj_chordParam {p q z : ℝ × ℝ} (hpq : 0 < det2 p q) (hz : z ∈ openArc p q) :
    chordProj p q (chordParam p q z) = z := by
  have h1 : 0 < det2 p z := hz.2.1
  have h2 : 0 < det2 z q := hz.2.2
  have hsum : 0 < det2 p z + det2 z q := by linarith
  have hc : chord p q (chordParam p q z) = (det2 p q / (det2 p z + det2 z q)) • z := by
    have hcr := cramer_id p z q
    have h1m : 1 - chordParam p q z = det2 z q / (det2 p z + det2 z q) := by
      unfold chordParam; field_simp [hsum.ne']; ring
    unfold chord
    rw [h1m]
    ext
    · have hx := congrArg Prod.fst hcr
      simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hx ⊢
      unfold chordParam; field_simp [hsum.ne']; linarith
    · have hy := congrArg Prod.snd hcr
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hy ⊢
      unfold chordParam; field_simp [hsum.ne']; linarith
  have hcpos : 0 < det2 p q / (det2 p z + det2 z q) := div_pos hpq hsum
  unfold chordProj
  rw [hc, euclidNorm_smul hcpos.le, euclidNorm_eq_one hz.1, mul_one, smul_smul,
    inv_mul_cancel₀ hcpos.ne', one_smul]

theorem continuous_chordProj {p q : ℝ × ℝ} (hpq : 0 < det2 p q) : Continuous (chordProj p q) := by
  have hch : Continuous (chord p q) := by unfold chord; fun_prop
  have hnorm : Continuous (fun lam => euclidNorm (chord p q lam)) := by
    unfold euclidNorm
    exact Real.continuous_sqrt.comp ((hch.fst.pow 2).add (hch.snd.pow 2))
  exact (hnorm.inv₀ fun lam => (euclidNorm_chord_pos hpq lam).ne').smul hch

theorem isOpen_openCone (p q : ℝ × ℝ) : IsOpen (openCone p q) := by
  have hc1 : Continuous fun z : ℝ × ℝ => det2 p z := by unfold det2; fun_prop
  have hc2 : Continuous fun z : ℝ × ℝ => det2 z q := by unfold det2; fun_prop
  exact (isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)

theorem continuousOn_chordParam (p q : ℝ × ℝ) : ContinuousOn (chordParam p q) (openCone p q) := by
  unfold chordParam
  have hc1 : Continuous fun z : ℝ × ℝ => det2 p z := by unfold det2; fun_prop
  have hc2 : Continuous fun z : ℝ × ℝ => det2 z q := by unfold det2; fun_prop
  refine hc1.continuousOn.div (hc1.add hc2).continuousOn fun z hz => ?_
  linarith [hz.1, hz.2]

/-- Core chord bridge: for positively homogeneous `f`, `z ∈ openArc p q` is a break point of `f`
iff `chordParam p q z` is a 1D break of `f ∘ chord p q`. -/
theorem mem_breakPoints_iff_mem_brk {f : ℝ × ℝ → ℝ} (hf : PosHomog f) {p q : ℝ × ℝ}
    (hpq : 0 < det2 p q) {lam : ℝ} (hlam : lam ∈ Ioo 0 1) :
    chordProj p q lam ∈ breakPoints f ↔ lam ∈ brk (f ∘ chord p q) 0 1 := by
  have harc : chordProj p q lam ∈ openArc p q := chordProj_mem_openArc hpq hlam
  simp only [breakPoints, brk, mem_ofPred_eq, harc.1, true_and, hlam]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨l, hl⟩
    have htend : Filter.Tendsto (chordProj p q) (𝓝 lam) (𝓝[unitCircle] (chordProj p q lam)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuous_chordProj hpq).continuousAt,
        Filter.Eventually.of_forall fun t => inv_euclidNorm_smul_mem (chord_ne_zero hpq)⟩
    have hev := htend.eventually hl
    refine ⟨l p, l q - l p, ?_⟩
    filter_upwards [hev] with t ht
    have hnorm : 0 < euclidNorm (chord p q t) := euclidNorm_chord_pos hpq t
    have h1 : f (chordProj p q t) = (euclidNorm (chord p q t))⁻¹ * f (chord p q t) :=
      hf _ _ (inv_nonneg.2 hnorm.le)
    have h2 : l (chordProj p q t) = (euclidNorm (chord p q t))⁻¹ * l (chord p q t) := by
      simp [chordProj, map_smul]
    rw [h1, h2] at ht
    have heq : f (chord p q t) = l (chord p q t) :=
      mul_left_cancel₀ (inv_pos.2 hnorm).ne' ht
    change f (chord p q t) = l p + t * (l q - l p)
    rw [heq]
    simp only [chord, map_add, map_smul, smul_eq_mul]
    ring
  · rintro ⟨a, b, hab⟩
    let l := linOfValues p q a (a + b)
    refine ⟨l, ?_⟩
    have hcont : ContinuousAt (chordParam p q) (chordProj p q lam) :=
      (continuousOn_chordParam p q).continuousAt ((isOpen_openCone p q).mem_nhds harc.2)
    have htend : Filter.Tendsto (chordParam p q) (𝓝[unitCircle] (chordProj p q lam)) (𝓝 lam) := by
      have h' : Filter.Tendsto (chordParam p q) (𝓝[unitCircle] (chordProj p q lam))
          (𝓝 (chordParam p q (chordProj p q lam))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [chordParam_chordProj hpq] at h'
    have h1 := htend.eventually hab
    have h2 : ∀ᶠ z in 𝓝[unitCircle] (chordProj p q lam), z ∈ openArc p q :=
      Filter.Eventually.and self_mem_nhdsWithin
        (nhdsWithin_le_nhds ((isOpen_openCone p q).mem_nhds harc.2))
    filter_upwards [h1, h2] with z hfz hz
    have hproj : chordProj p q (chordParam p q z) = z := chordProj_chordParam hpq hz
    have hnorm : 0 < euclidNorm (chord p q (chordParam p q z)) :=
      euclidNorm_chord_pos hpq (chordParam p q z)
    have hf1 : f z = (euclidNorm (chord p q (chordParam p q z)))⁻¹ *
        f (chord p q (chordParam p q z)) := by
      conv_lhs => rw [← hproj]
      exact hf _ _ (inv_nonneg.2 hnorm.le)
    have hl1 : l z = (euclidNorm (chord p q (chordParam p q z)))⁻¹ *
        l (chord p q (chordParam p q z)) := by
      conv_lhs => rw [← hproj]
      simp [chordProj, map_smul]
    have hl2 : l (chord p q (chordParam p q z)) = a + chordParam p q z * b := by
      simp only [chord, map_add, map_smul, smul_eq_mul, l,
        linOfValues_left hpq.ne', linOfValues_right hpq.ne']
      ring
    rw [hf1, hl1, hl2]
    exact congrArg _ hfz

/-- Break points inside `openArc p q` are in bijection with 1D breaks on `(0, 1)`. -/
theorem breakPoints_inter_openArc_eq_image {f : ℝ × ℝ → ℝ} (hf : PosHomog f) {p q : ℝ × ℝ}
    (hpq : 0 < det2 p q) :
    breakPoints f ∩ openArc p q = chordProj p q '' brk (f ∘ chord p q) 0 1 := by
  ext z
  constructor
  · rintro ⟨hzb, hza⟩
    refine ⟨chordParam p q z, ?_, chordProj_chordParam hpq hza⟩
    have hlam : chordParam p q z ∈ Ioo 0 1 := chordParam_mem_Ioo hza.2
    rw [← mem_breakPoints_iff_mem_brk hf hpq hlam, chordProj_chordParam hpq hza]
    exact hzb
  · rintro ⟨lam, hlam, rfl⟩
    exact ⟨(mem_breakPoints_iff_mem_brk hf hpq hlam.1).2 hlam, chordProj_mem_openArc hpq hlam.1⟩

theorem breakPoints_inter_openArc_finite_and_card {f : ℝ × ℝ → ℝ} (hf : PosHomog f)
    {p q : ℝ × ℝ} (hpq : 0 < det2 p q) {N : ℕ} (hfew : Few (f ∘ chord p q) 0 1 N) :
    (breakPoints f ∩ openArc p q).Finite ∧ (breakPoints f ∩ openArc p q).ncard + 1 ≤ N := by
  rw [breakPoints_inter_openArc_eq_image hf hpq]
  have hinj : InjOn (chordProj p q) (brk (f ∘ chord p q) 0 1) := fun x _ y _ h => by
    have := congrArg (chordParam p q) h
    simpa [chordParam_chordProj hpq] using this
  refine ⟨hfew.1.image _, ?_⟩
  rw [(Set.ncard_image_iff hfew.1).2 hinj]
  exact hfew.2

/-! ## Non-merging criteria -/

/-- A function `a + b * x + c * max 0 (d * (x - x₀))` with `c ≠ 0` and `d ≠ 0` is not affine near `x₀`. -/
theorem not_affAt_add_hinge {F : ℝ → ℝ} {x₀ a b c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hF : ∀ᶠ x in 𝓝 x₀, F x = a + b * x + c * max 0 (d * (x - x₀))) : ¬ AffAt F x₀ := by
  rintro ⟨p, q, hpq⟩
  have hboth := hF.and hpq
  rw [Metric.eventually_nhds_iff] at hboth
  obtain ⟨δ, hδ, hboth⟩ := hboth
  have h0 := hboth (y := x₀) (by simp [hδ])
  have hp := hboth (y := x₀ + δ / 2) (by
    rw [Real.dist_eq]; simp [abs_of_pos (by linarith : 0 < δ / 2)]; linarith)
  have hm := hboth (y := x₀ - δ / 2) (by
    rw [Real.dist_eq]; simp [abs_of_pos (by linarith : 0 < δ / 2)]; linarith)
  have h0' : a + b * x₀ = p + x₀ * q := by
    have := h0.1.symm.trans h0.2; simp at this; linarith
  have hp' := hp.1.symm.trans hp.2
  have hm' := hm.1.symm.trans hm.2
  rcases lt_or_gt_of_ne hd with hdneg | hdpos
  · have hpos1 : d * (x₀ + δ / 2 - x₀) ≤ 0 := by nlinarith
    have hpos2 : 0 ≤ d * (x₀ - δ / 2 - x₀) := by nlinarith
    rw [max_eq_left hpos1] at hp'
    rw [max_eq_right hpos2] at hm'
    have hsum : c * (d * -(δ / 2)) = 0 := by linarith
    have : d * -(δ / 2) ≠ 0 := mul_ne_zero hd (by linarith)
    exact mul_ne_zero hc this hsum
  · have hpos1 : 0 ≤ d * (x₀ + δ / 2 - x₀) := by nlinarith
    have hpos2 : d * (x₀ - δ / 2 - x₀) ≤ 0 := by nlinarith
    rw [max_eq_right hpos1] at hp'
    rw [max_eq_left hpos2] at hm'
    have hsum : c * (d * (δ / 2)) = 0 := by linarith
    have : d * (δ / 2) ≠ 0 := mul_ne_zero hd (by linarith)
    exact mul_ne_zero hc this hsum

/-- The argument for an old break point at the end of the proof of Lemma 4.3(3), for a general
function. -/
theorem mem_breakPoints_of_two_cones {f : ℝ × ℝ → ℝ} {q₁ p q₂ : ℝ × ℝ}
    (hp : p ∈ unitCircle) (h1 : 0 < det2 q₁ p) (h2 : 0 < det2 p q₂) (h12 : 0 < det2 q₁ q₂)
    (l₁ l₂ : (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (hl₁ : ∀ᶠ z in 𝓝[unitCircle] p, z ∈ openArc q₁ p → f z = l₁ z)
    (hl₂ : ∀ᶠ z in 𝓝[unitCircle] p, z ∈ openArc p q₂ → f z = l₂ z)
    (hf1 : f p = l₁ p) (hf2 : f p = l₂ p)
    (hsign : (0 < f p ∧ l₁ q₁ < 0 ∧ l₂ q₂ < 0) ∨ (f p < 0 ∧ 0 < l₁ q₁ ∧ 0 < l₂ q₂)) :
    p ∈ breakPoints f := by
  refine ⟨hp, ?_⟩
  rintro ⟨l, hl⟩
  have hfp : f p = l p := hl.self_of_nhdsWithin hp
  -- Show l = l₁ by picking a point of openArc q₁ p close to p
  have ht1 : Filter.Tendsto (chordProj q₁ p) (𝓝[<] 1) (𝓝[unitCircle] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun t =>
      inv_euclidNorm_smul_mem (chord_ne_zero h1)⟩
    have hc : Filter.Tendsto (chordProj q₁ p) (𝓝 1) (𝓝 (chordProj q₁ p 1)) :=
      (continuous_chordProj h1).continuousAt
    have hval : chordProj q₁ p 1 = p := by
      simp [chordProj, chord, euclidNorm_eq_one hp]
    rw [hval] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hev1 := ht1.eventually (hl.and hl₁)
  have hIoo1 : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo 0 1 := Ioo_mem_nhdsLT one_pos
  obtain ⟨t₁, ⟨hfl1, hll1⟩, ht1oo⟩ := (hev1.and hIoo1).exists
  have hz1 : chordProj q₁ p t₁ ∈ openArc q₁ p := chordProj_mem_openArc h1 ht1oo
  have hdet1 : det2 (chordProj q₁ p t₁) p ≠ 0 := hz1.2.2.ne'
  have heq1 : l = l₁ := linearMap_eq_of_det2_ne_zero hdet1
    (by rw [← hfl1, hll1 hz1]) (by rw [← hfp, hf1])
  -- Show l = l₂ symmetrically
  have ht2 : Filter.Tendsto (chordProj p q₂) (𝓝[>] 0) (𝓝[unitCircle] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun t =>
      inv_euclidNorm_smul_mem (chord_ne_zero h2)⟩
    have hc : Filter.Tendsto (chordProj p q₂) (𝓝 0) (𝓝 (chordProj p q₂ 0)) :=
      (continuous_chordProj h2).continuousAt
    have hval : chordProj p q₂ 0 = p := by
      simp [chordProj, chord, euclidNorm_eq_one hp]
    rw [hval] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hev2 := ht2.eventually (hl.and hl₂)
  have hIoo2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨t₂, ⟨hfl2, hll2⟩, ht2oo⟩ := (hev2.and hIoo2).exists
  have hz2 : chordProj p q₂ t₂ ∈ openArc p q₂ := chordProj_mem_openArc h2 ht2oo
  have hdet2 : det2 p (chordProj p q₂ t₂) ≠ 0 := hz2.2.1.ne'
  have heq2 : l = l₂ := linearMap_eq_of_det2_ne_zero hdet2
    (by rw [← hfp, hf2]) (by rw [← hfl2, hll2 hz2])
  -- Apply Cramer's identity det2 q₁ q₂ • p = det2 p q₂ • q₁ + det2 q₁ p • q₂
  have hcr := congrArg l (cramer_id q₁ p q₂)
  simp only [map_add, map_smul, smul_eq_mul] at hcr
  rw [← hfp, heq1] at hcr
  have hq2 : l₁ q₂ = l₂ q₂ := by rw [← heq1, heq2]
  rw [hq2] at hcr
  rcases hsign with ⟨hpos, hn1, hn2⟩ | ⟨hneg, hp1, hp2⟩
  · nlinarith
  · nlinarith

/-! ## Rotations and reduction to canonical first layer (`canonical_first_layer`) -/

/-- Rotation by `θ` as a linear equivalence of `ℝ²`. -/
noncomputable def rotateEquiv (θ : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun := rotate θ
  invFun := rotate (-θ)
  map_add' a b := by ext <;> simp [rotate] <;> ring
  map_smul' c a := by ext <;> simp [rotate] <;> ring
  left_inv z := by
    ext <;> simp only [rotate, Real.cos_neg, Real.sin_neg]
    · have := Real.cos_sq_add_sin_sq θ
      calc Real.cos θ * (Real.cos θ * z.1 - Real.sin θ * z.2) -
            -Real.sin θ * (Real.sin θ * z.1 + Real.cos θ * z.2)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * z.1 := by ring
        _ = z.1 := by rw [this, one_mul]
    · have := Real.cos_sq_add_sin_sq θ
      calc -Real.sin θ * (Real.cos θ * z.1 - Real.sin θ * z.2) +
            Real.cos θ * (Real.sin θ * z.1 + Real.cos θ * z.2)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * z.2 := by ring
        _ = z.2 := by rw [this, one_mul]
  right_inv z := by
    ext <;> simp only [rotate, Real.cos_neg, Real.sin_neg]
    · have := Real.cos_sq_add_sin_sq θ
      calc Real.cos θ * (Real.cos θ * z.1 - -Real.sin θ * z.2) -
            Real.sin θ * (-Real.sin θ * z.1 + Real.cos θ * z.2)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * z.1 := by ring
        _ = z.1 := by rw [this, one_mul]
    · have := Real.cos_sq_add_sin_sq θ
      calc Real.sin θ * (Real.cos θ * z.1 - -Real.sin θ * z.2) +
            Real.cos θ * (-Real.sin θ * z.1 + Real.cos θ * z.2)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * z.2 := by ring
        _ = z.2 := by rw [this, one_mul]

theorem rotate_mem_unitCircle (θ : ℝ) {z : ℝ × ℝ} (hz : z ∈ unitCircle) :
    rotate θ z ∈ unitCircle := by
  simp only [unitCircle, mem_ofPred_eq, rotate] at hz ⊢
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith [sq_nonneg (Real.cos θ * z.1 - Real.sin θ * z.2)]

theorem rotate_homeomorph_unitCircle (θ : ℝ) : Continuous (rotate θ) := by
  unfold rotate; fun_prop

theorem breakPoints_comp_rotate (f : ℝ × ℝ → ℝ) (θ : ℝ) :
    breakPoints (fun z => f (rotate θ z)) = rotate (-θ) '' breakPoints f := by
  have hrot : ∀ z, rotate θ (rotate (-θ) z) = z := (rotateEquiv θ).right_inv
  have hrot' : ∀ z, rotate (-θ) (rotate θ z) = z := (rotateEquiv θ).left_inv
  ext p
  constructor
  · rintro ⟨hp, hb⟩
    refine ⟨rotate θ p, ⟨rotate_mem_unitCircle θ hp, ?_⟩, hrot' p⟩
    rintro ⟨l, hl⟩
    apply hb
    refine ⟨l.comp (rotateEquiv θ).toLinearMap, ?_⟩
    have ht : Filter.Tendsto (rotate θ) (𝓝[unitCircle] p) (𝓝[unitCircle] (rotate θ p)) :=
      tendsto_nhdsWithin_iff.2 ⟨(rotate_homeomorph_unitCircle θ).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz => rotate_mem_unitCircle θ hz⟩
    filter_upwards [ht.eventually hl] with z hz
    exact hz
  · rintro ⟨q, ⟨hq, hb⟩, rfl⟩
    refine ⟨rotate_mem_unitCircle (-θ) hq, ?_⟩
    rintro ⟨l, hl⟩
    apply hb
    refine ⟨l.comp (rotateEquiv (-θ)).toLinearMap, ?_⟩
    have ht : Filter.Tendsto (rotate (-θ)) (𝓝[unitCircle] q) (𝓝[unitCircle] (rotate (-θ) q)) :=
      tendsto_nhdsWithin_iff.2 ⟨(rotate_homeomorph_unitCircle (-θ)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz => rotate_mem_unitCircle (-θ) hz⟩
    filter_upwards [ht.eventually hl] with z hz
    simpa [rotateEquiv, hrot] using hz

theorem sectors_comp_rotate (f : ℝ × ℝ → ℝ) (θ : ℝ) :
    sectors (fun z => f (rotate θ z)) = sectors f := by
  unfold sectors
  rw [breakPoints_comp_rotate]
  have hinj : Function.Injective (rotate (-θ)) := (rotateEquiv (-θ)).injective
  rw [Set.ncard_image_of_injective _ hinj]

/-- **Reduction to the canonical first layer.** Let `A` have pairwise non-parallel rows. There are a
rotation by `θ`, a permutation `σ` of the first-layer neurons, scales `α i > 0`, strictly increasing
slopes `t` and signs `s i ∈ {1, -1}` such that `planarLayer A z i` is `α i` times coordinate `σ i`
of the canonical first layer at the rotated point. The permutation and the scales can be absorbed
into the columns of `W₂`: `absorb σ α` is a bijection of the weights, it preserves the rank of the
first matrix, and at every depth `L = d + 1 ≥ 2` the network with first layer `A` and weights `W`
has as many sectors as the canonical network with weights `absorb σ α W`. -/
theorem canonical_first_layer (w : ℕ → ℕ) (A : Matrix (Fin (w 0)) (Fin 2) ℝ)
    (hA : NonParallel A) :
    ∃ (θ : ℝ) (σ : Equiv.Perm (Fin (w 0))) (α t s : Fin (w 0) → ℝ),
      (∀ i, 0 < α i) ∧ StrictMono t ∧ (∀ i, s i = 1 ∨ s i = -1) ∧
      (∀ z i, planarLayer A z i = α i * firstLayer t s (rotate θ z) (σ i)) ∧
      Function.Bijective (absorb (w := w) σ α) ∧
      (∀ W : Weights w, (absorb σ α W 0).rank = (W 0).rank) ∧
      ∀ (W : Weights w) (d : ℕ), 1 ≤ d → ∀ c : Fin (w d) → ℝ,
        sectors (generalNet w A W d c) = sectors (net w t s (absorb σ α W) d c) := by
  classical
  -- Find an angle θ so that every rotated second coordinate b' i := A i 0 sin θ + A i 1 cos θ ≠ 0.
  -- Since (A i 0, A i 1) ≠ (0, 0), the set of x ∈ ℝ with A i 0 * x + A i 1 = 0 has at most 1 point.
  -- Wait: use tan θ = x with θ = arctan x ∈ (-π/2, π/2), so cos θ > 0 and sin θ = x cos θ.
  let bad : Finset ℝ := Finset.univ.image fun i : Fin (w 0) => -(A i 1 / A i 0)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x ∉ bad := Infinite.exists_notMem_finset bad
  let θ : ℝ := Real.arctan x
  have hcos : 0 < Real.cos θ := Real.cos_arctan_pos x
  have htan : Real.sin θ = x * Real.cos θ := by
    have h1 : Real.tan θ = x := Real.tan_arctan x
    rw [Real.tan_eq_sin_div_cos] at h1
    field_simp [hcos.ne'] at h1
    linarith
  -- In rotated coordinates z' = rotate θ z, z = rotate (-θ) z', so
  -- A i 0 * z.1 + A i 1 * z.2 = a' i * z'.1 + b' i * z'.2
  let a' : Fin (w 0) → ℝ := fun i => A i 0 * Real.cos θ - A i 1 * Real.sin θ
  let b' : Fin (w 0) → ℝ := fun i => A i 0 * Real.sin θ + A i 1 * Real.cos θ
  have hb'_ne : ∀ i, b' i ≠ 0 := by
    intro i hb
    have hrew : b' i = (A i 0 * x + A i 1) * Real.cos θ := by
      dsimp [b']; rw [htan]; ring
    rw [hrew] at hb
    have h0 : A i 0 * x + A i 1 = 0 := (mul_eq_zero.1 hb).resolve_right hcos.ne'
    by_cases hA0 : A i 0 = 0
    · rw [hA0, zero_mul, zero_add] at h0
      apply hA.1 i
      ext k; fin_cases k <;> assumption
    · apply hx
      refine Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩
      field_simp [hA0]; linarith
  have hdet_rot : ∀ i j, a' i * b' j - b' i * a' j = A i 0 * A j 1 - A i 1 * A j 0 := by
    intro i j
    dsimp [a', b']
    have hcs := Real.cos_sq_add_sin_sq θ
    calc (A i 0 * Real.cos θ - A i 1 * Real.sin θ) * (A j 0 * Real.sin θ + A j 1 * Real.cos θ) -
          (A i 0 * Real.sin θ + A i 1 * Real.cos θ) * (A j 0 * Real.cos θ - A j 1 * Real.sin θ)
        = (A i 0 * A j 1 - A i 1 * A j 0) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = A i 0 * A j 1 - A i 1 * A j 0 := by rw [hcs, mul_one]
  let t' : Fin (w 0) → ℝ := fun i => -(a' i / b' i)
  have ht'_inj : Function.Injective t' := by
    intro i j hij
    by_contra hne
    have h1 : a' i / b' i = a' j / b' j := by dsimp [t'] at hij; linarith
    have h2 : a' i * b' j = b' i * a' j := by
      field_simp [hb'_ne i, hb'_ne j] at h1; linarith
    have h3 : A i 0 * A j 1 = A i 1 * A j 0 := by
      have := hdet_rot i j; linarith
    exact hA.2 i j hne h3
  -- Sort t' using Tuple.sort
  let σ : Equiv.Perm (Fin (w 0)) := (Tuple.sort t').symm
  let t : Fin (w 0) → ℝ := t' ∘ Tuple.sort t'
  have ht : StrictMono t := (Tuple.monotone_sort t').strictMono_of_injective
    (ht'_inj.comp (Tuple.sort t').injective)
  let α : Fin (w 0) → ℝ := fun i => |b' i|
  have hα : ∀ i, 0 < α i := fun i => abs_pos.2 (hb'_ne i)
  let s' : Fin (w 0) → ℝ := fun i => if 0 < b' i then 1 else -1
  let s : Fin (w 0) → ℝ := s' ∘ Tuple.sort t'
  have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i => by dsimp [s, s']; split_ifs <;> simp
  have hlayer : ∀ z i, planarLayer A z i = α i * firstLayer t s (rotate θ z) (σ i) := by
    intro z i
    have hσ : Tuple.sort t' (σ i) = i := (Tuple.sort t').apply_symm_apply i
    have hlin : A i 0 * z.1 + A i 1 * z.2 =
        b' i * ((rotate θ z).2 - t' i * (rotate θ z).1) := by
      have hcs := Real.cos_sq_add_sin_sq θ
      have hbi : b' i ≠ 0 := hb'_ne i
      have h1 : b' i * ((rotate θ z).2 - t' i * (rotate θ z).1) =
          b' i * (rotate θ z).2 + a' i * (rotate θ z).1 := by
        dsimp [t']; field_simp [hbi]; ring
      rw [h1]
      dsimp [rotate, a', b']
      calc A i 0 * z.1 + A i 1 * z.2
          = (A i 0 * z.1 + A i 1 * z.2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hcs, mul_one]
        _ = (A i 0 * Real.sin θ + A i 1 * Real.cos θ) * (Real.sin θ * z.1 + Real.cos θ * z.2) +
            (A i 0 * Real.cos θ - A i 1 * Real.sin θ) * (Real.cos θ * z.1 - Real.sin θ * z.2) := by ring
    have hbs : b' i = α i * s' i := by
      dsimp [α, s']
      split_ifs with h
      · rw [abs_of_pos h, mul_one]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) (hb'_ne i))]; ring
    simp only [planarLayer, firstLayer, Function.comp_apply, t, s, hσ]
    rw [hlin, hbs, mul_assoc, max_zero_mul_nonneg (hα i).le]
  -- Bijectivity of absorb σ α
  have hbij : Function.Bijective (absorb (w := w) σ α) := by
    refine ⟨?_, ?_⟩
    · intro W₁ W₂ hW
      funext j
      cases j with
      | zero =>
        ext a b
        have := congrFun (congrFun (congrFun hW 0) a) (σ b)
        simp only [absorb, Equiv.symm_apply_apply] at this
        exact mul_right_cancel₀ (hα b).ne' this
      | succ j => exact congrFun hW (j + 1)
    · intro W
      refine ⟨fun j => match j with
        | 0 => fun a b => W 0 a (σ b) * (α b)⁻¹
        | j + 1 => W (j + 1), ?_⟩
      funext j
      cases j with
      | zero =>
        ext a b
        simp only [absorb, Equiv.apply_symm_apply, mul_assoc, inv_mul_cancel₀ (hα _).ne', mul_one]
      | succ j => rfl
  -- Rank preservation of absorb σ α W 0
  have hrank : ∀ W : Weights w, (absorb σ α W 0).rank = (W 0).rank := by
    intro W
    let D : Matrix (Fin (w 0)) (Fin (w 0)) ℝ := Matrix.diagonal α
    let P : Matrix (Fin (w 0)) (Fin (w 0)) ℝ := fun a b => if σ a = b then 1 else 0
    have hmul : absorb σ α W 0 = W 0 * (D * P) := by
      ext a b
      have hDP : ∀ k, (D * P) k b = if σ k = b then α k else 0 := fun k => by
        change (∑ x, D k x * P x b) = _
        simp only [D, P, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte]; split_ifs <;> simp
        · intro x _ hxk; simp [Ne.symm hxk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      simp only [absorb, Matrix.mul_apply, hDP]
      rw [Finset.sum_eq_single (σ.symm b)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
      · intro k _ hne
        have : σ k ≠ b := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    let Dinv : Matrix (Fin (w 0)) (Fin (w 0)) ℝ := Matrix.diagonal (fun i => (α i)⁻¹)
    let Pinv : Matrix (Fin (w 0)) (Fin (w 0)) ℝ := fun a b => if σ.symm a = b then 1 else 0
    have hinv : (D * P) * (Pinv * Dinv) = 1 := by
      ext a b
      have h1 : ∀ k, (D * P) a k = if σ a = k then α a else 0 := fun k => by
        change (∑ x, D a x * P x k) = _
        simp only [D, P, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]; split_ifs <;> simp
        · intro x _ hxa; simp [Ne.symm hxa]
        · intro h; exact absurd (Finset.mem_univ a) h
      have h2 : ∀ k, (Pinv * Dinv) k b = if σ.symm k = b then (α b)⁻¹ else 0 := fun k => by
        change (∑ x, Pinv k x * Dinv x b) = _
        simp only [Pinv, Dinv, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single (σ.symm k)]
        · simp only [↓reduceIte]; split_ifs with h <;> simp [h]
        · intro x _ hxk; simp [Ne.symm hxk]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [Matrix.mul_apply, Matrix.one_apply, h1, h2]
      rw [Finset.sum_eq_single (σ a)]
      · simp only [↓reduceIte, Equiv.symm_apply_apply]
        split_ifs with hab
        · subst hab; exact mul_inv_cancel₀ (hα a).ne'
        · simp
      · intro k _ hka; simp [Ne.symm hka]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hle1 : (absorb σ α W 0).rank ≤ (W 0).rank := by
      rw [hmul]; exact Matrix.rank_mul_le_left _ _
    have hle2 : (W 0).rank ≤ (absorb σ α W 0).rank := by
      have hback : W 0 = absorb σ α W 0 * (Pinv * Dinv) := by
        rw [hmul, Matrix.mul_assoc, hinv, Matrix.mul_one]
      rw [hback]; exact Matrix.rank_mul_le_left _ _
    exact le_antisymm hle1 hle2
  -- Sector count preservation
  have hsec : ∀ (W : Weights w) (d : ℕ), 1 ≤ d → ∀ c : Fin (w d) → ℝ,
      sectors (generalNet w A W d c) = sectors (net w t s (absorb σ α W) d c) := by
    intro W d hd c
    have hfun : generalNet w A W d c = fun z => net w t s (absorb σ α W) d c (rotate θ z) := by
      funext z
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
      simp only [generalNet, net, readout]
      have hstep1 : hiddenLayer w W (planarLayer A z) 1 =
          hiddenLayer w (absorb σ α W) (firstLayer t s (rotate θ z)) 1 := by
        funext a
        simp only [hiddenLayer, layer, Matrix.mulVec, dotProduct, absorb]
        congr 1
        refine (Equiv.sum_comp σ.symm _).symm.trans ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hlayer z (σ.symm b), Equiv.apply_symm_apply]
        ring
      have hall : ∀ k, hiddenLayer w W (planarLayer A z) (k + 1) =
          hiddenLayer w (absorb σ α W) (firstLayer t s (rotate θ z)) (k + 1) := by
        intro k
        induction k with
        | zero => exact hstep1
        | succ k ih =>
          change layer (W (k + 1)) (hiddenLayer w W (planarLayer A z) (k + 1)) =
            layer (absorb σ α W (k + 1)) (hiddenLayer w (absorb σ α W) (firstLayer t s (rotate θ z)) (k + 1))
          rw [ih]; rfl
      rw [hall e]
    rw [hfun, sectors_comp_rotate]
  exact ⟨θ, σ, α, t, s, hα, ht, hs, hlayer, hbij, hrank, hsec⟩

/-! ## Depth-one sector count (`depth_one_sectors`) -/

/-- The `k`-th first-layer ray `r_k = (-1)^q (1, t_ρ)` for `k = q n + ρ` (`0 ≤ ρ < n`). -/
def ray {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (k : ℕ) : ℝ × ℝ :=
  ((-1 : ℝ) ^ (k / n)) • (1, t ⟨k % n, Nat.mod_lt k hn⟩)

/-- Normalized first-layer ray `r_k / ‖r_k‖₂ ∈ S¹`. -/
noncomputable def unitRay {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (k : ℕ) : ℝ × ℝ :=
  (euclidNorm (ray hn t k))⁻¹ • ray hn t k

theorem ray_ne_zero {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (k : ℕ) : ray hn t k ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  simp [ray] at h1

theorem unitRay_mem_unitCircle {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (k : ℕ) :
    unitRay hn t k ∈ unitCircle :=
  inv_euclidNorm_smul_mem (ray_ne_zero hn t k)

theorem ray_add_n {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (k : ℕ) :
    ray hn t (k + n) = -ray hn t k := by
  ext <;> simp [ray, Nat.add_div_right _ hn, Nat.add_mod_right, pow_succ]

theorem ray_add_two_n {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (k : ℕ) :
    ray hn t (k + 2 * n) = ray hn t k := by
  rw [show k + 2 * n = (k + n) + n by omega, ray_add_n, ray_add_n, neg_neg]

theorem unitRay_add_two_n {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (k : ℕ) :
    unitRay hn t (k + 2 * n) = unitRay hn t k := by
  simp [unitRay, ray_add_two_n]

/-- The inequality (1.1). -/
theorem det2_ray_pos {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ} (ht : StrictMono t)
    {j k : ℕ} (hjk : j < k) (hkj : k < j + n) : 0 < det2 (ray hn t j) (ray hn t k) := by
  have hq : k / n = j / n ∨ k / n = j / n + 1 := by
    have h1 : j / n ≤ k / n := Nat.div_le_div_right hjk.le
    have h2 : k / n ≤ (j + n) / n := Nat.div_le_div_right hkj.le
    rw [Nat.add_div_right _ hn] at h2
    omega
  have hj := Nat.div_add_mod j n
  have hk := Nat.div_add_mod k n
  unfold ray
  rw [det2_smul_left, det2_smul_right]
  have hdet : det2 ((1 : ℝ), t ⟨j % n, Nat.mod_lt j hn⟩) ((1 : ℝ), t ⟨k % n, Nat.mod_lt k hn⟩) =
      t ⟨k % n, Nat.mod_lt k hn⟩ - t ⟨j % n, Nat.mod_lt j hn⟩ := by
    simp [det2]
  rw [hdet]
  rcases hq with hq | hq
  · have hmod : j % n < k % n := by nlinarith
    have hpow : (-1 : ℝ) ^ (j / n) * (-1 : ℝ) ^ (k / n) = 1 := by
      rw [hq, ← mul_pow]; norm_num
    have hlt : t ⟨j % n, Nat.mod_lt j hn⟩ < t ⟨k % n, Nat.mod_lt k hn⟩ := ht hmod
    nlinarith
  · have hmod : k % n < j % n := by nlinarith
    have hpow : (-1 : ℝ) ^ (j / n) * (-1 : ℝ) ^ (k / n) = -1 := by
      rw [hq, pow_succ, ← mul_assoc, ← pow_two, ← pow_mul, mul_comm (j / n) 2, pow_mul]; norm_num
    have hlt : t ⟨k % n, Nat.mod_lt k hn⟩ < t ⟨j % n, Nat.mod_lt j hn⟩ := ht hmod
    nlinarith

theorem det2_unitRay_pos {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ} (ht : StrictMono t)
    {j k : ℕ} (hjk : j < k) (hkj : k < j + n) : 0 < det2 (unitRay hn t j) (unitRay hn t k) := by
  unfold unitRay
  rw [det2_smul_left, det2_smul_right]
  exact mul_pos (inv_pos.2 (euclidNorm_pos (ray_ne_zero hn t j)))
    (mul_pos (inv_pos.2 (euclidNorm_pos (ray_ne_zero hn t k))) (det2_ray_pos hn ht hjk hkj))

theorem unitRay_injOn {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ} (ht : StrictMono t) :
    InjOn (unitRay hn t) (Finset.range (2 * n) : Set ℕ) := by
  have hlt_ne : ∀ j k, j < 2 * n → k < 2 * n → j < k → unitRay hn t j ≠ unitRay hn t k := by
    intro j k hj hk hlt heq
    by_cases hdiff : k < j + n
    · have := det2_unitRay_pos hn ht hlt hdiff
      rw [heq, det2_self] at this
      linarith
    · by_cases hanti : k = j + n
      · subst hanti
        have h1 : unitRay hn t (j + n) = -unitRay hn t j := by
          unfold unitRay
          rw [ray_add_n, show euclidNorm (-ray hn t j) = euclidNorm (ray hn t j) by
            simp [euclidNorm], smul_neg]
        rw [h1] at heq
        have hfst : (unitRay hn t j).1 = -(unitRay hn t j).1 := congrArg Prod.fst heq
        have hsnd : (unitRay hn t j).2 = -(unitRay hn t j).2 := congrArg Prod.snd heq
        have h0 : unitRay hn t j = (0, 0) :=
          Prod.ext (by linarith) (by linarith)
        have hm := unitRay_mem_unitCircle hn t j
        rw [h0] at hm; norm_num [unitCircle] at hm
      · have h2 : k < j + 2 * n := by omega
        have h3 : j + 2 * n < k + n := by omega
        have := det2_unitRay_pos hn ht h2 h3
        rw [unitRay_add_two_n, ← heq, det2_self] at this
        linarith
  intro j hj k hk heq
  simp only [Finset.coe_range, mem_Iio] at hj hk
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact absurd heq (hlt_ne j k hj hk hlt)
  · rfl
  · exact absurd heq.symm (hlt_ne k j hk hj hgt)

/-- `(1.3)` sign check: `z.2 - t i * z.1 = det2 (ray hn t i) z`. -/
theorem sub_slope_eq_det2_ray {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (i : Fin n) (z : ℝ × ℝ) :
    z.2 - t i * z.1 = det2 (ray hn t i.1) z := by
  simp [ray, det2, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]

/-- Every point of `S¹` is either one of the `2 n` unit rays or lies in an open arc between two
consecutive rays (for `n ≥ 2`). -/
theorem unitCircle_eq_rays_union_arcs {n : ℕ} (hn : 2 ≤ n) {t : Fin n → ℝ} (ht : StrictMono t) :
    unitCircle = (unitRay (by omega) t '' (Finset.range (2 * n) : Set ℕ)) ∪
      ⋃ k ∈ Finset.range (2 * n), openArc (unitRay (by omega) t k) (unitRay (by omega) t (k + 1)) := by
  have hn0 : 0 < n := by omega
  ext z
  constructor
  · intro hz
    by_cases hray : ∃ k < 2 * n, z = unitRay hn0 t k
    · obtain ⟨k, hk, rfl⟩ := hray
      exact Or.inl ⟨k, by simp [hk], rfl⟩
    · right
      -- Check if z.1 = 0: if z = (0, 1) then det2 r_{n-1} z = 1 > 0 and det2 z r_n = -1*(-1) = 1 > 0 -> arc n-1!
      -- More generally, evaluate det2 (ray k) z for k = 0..2n-1: it changes sign between some k and k+1!
      have hne0 : ∀ k, det2 (ray hn0 t k) z ≠ 0 := by
        intro k hk0
        -- If det2 (ray k) z = 0, then z = ± unitRay k
        have hrne := ray_ne_zero hn0 t k
        have hcr := cramer_id (ray hn0 t k) z (0, 1)
        -- Simpler: (r₁, r₂) and (z₁, z₂) are proportional
        have hz_eq : z = unitRay hn0 t (k % (2 * n)) ∨ z = unitRay hn0 t ((k + n) % (2 * n)) := by
          have hsq : z.1 ^ 2 + z.2 ^ 2 = 1 := hz
          let u := unitRay hn0 t (k % (2 * n))
          have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := unitRay_mem_unitCircle hn0 t _
          have hdet_u : det2 u z = 0 := by
            have hmod : ray hn0 t (k % (2 * n)) = ray hn0 t k := by
              have hdiv := Nat.div_add_mod k (2 * n)
              have : ∀ q m, ray hn0 t (m + 2 * n * q) = ray hn0 t m := by
                intro q m; induction q with
                | zero => simp
                | succ q ih =>
                  rw [show m + 2 * n * (q + 1) = (m + 2 * n * q) + 2 * n by ring,
                    ray_add_two_n, ih]
              conv_rhs => rw [show k = k % (2 * n) + 2 * n * (k / (2 * n)) by omega]
              exact (this (k / (2 * n)) (k % (2 * n))).symm
            simp only [u, unitRay, hmod, det2_smul_left, hk0, mul_zero]
          have hpm : (u.1 * z.1 + u.2 * z.2) ^ 2 = 1 := by
            have hd : u.1 * z.2 - u.2 * z.1 = 0 := hdet_u
            nlinarith
          rcases sq_eq_one_iff.1 hpm with hpos | hneg
          · left
            have : (z.1 - u.1) ^ 2 + (z.2 - u.2) ^ 2 = 0 := by nlinarith
            have h1 : z.1 = u.1 := by nlinarith [sq_nonneg (z.1 - u.1), sq_nonneg (z.2 - u.2)]
            have h2 : z.2 = u.2 := by nlinarith [sq_nonneg (z.1 - u.1), sq_nonneg (z.2 - u.2)]
            exact Prod.ext h1 h2
          · right
            have hanti : unitRay hn0 t ((k + n) % (2 * n)) = -u := by
              have hmod : ∀ m, unitRay hn0 t (m % (2 * n)) = unitRay hn0 t m := by
                intro m
                have : ∀ q a, unitRay hn0 t (a + 2 * n * q) = unitRay hn0 t a := by
                  intro q a; induction q with
                  | zero => simp
                  | succ q ih =>
                    rw [show a + 2 * n * (q + 1) = (a + 2 * n * q) + 2 * n by ring,
                      unitRay_add_two_n, ih]
                have hdiv := Nat.div_add_mod m (2 * n)
                conv_rhs => rw [show m = m % (2 * n) + 2 * n * (m / (2 * n)) by omega]
                exact (this (m / (2 * n)) (m % (2 * n))).symm
              rw [hmod, show u = unitRay hn0 t k from hmod k]
              unfold unitRay
              rw [ray_add_n, show euclidNorm (-ray hn0 t k) = euclidNorm (ray hn0 t k) by
                simp [euclidNorm], smul_neg]
            rw [hanti]
            have : (z.1 + u.1) ^ 2 + (z.2 + u.2) ^ 2 = 0 := by nlinarith
            have h1 : z.1 = -u.1 := by nlinarith [sq_nonneg (z.1 + u.1), sq_nonneg (z.2 + u.2)]
            have h2 : z.2 = -u.2 := by nlinarith [sq_nonneg (z.1 + u.1), sq_nonneg (z.2 + u.2)]
            exact Prod.ext h1 h2
        rcases hz_eq with h1 | h2
        · exact hray ⟨k % (2 * n), Nat.mod_lt _ (by omega), h1⟩
        · exact hray ⟨(k + n) % (2 * n), Nat.mod_lt _ (by omega), h2⟩
      -- Since det2 (ray n) z = - det2 (ray 0) z, there is k < 2*n with det2 (ray k) z > 0 and det2 (ray (k+1)) z < 0!
      have hex : ∃ k < 2 * n, 0 < det2 (ray hn0 t k) z ∧ det2 (ray hn0 t (k + 1)) z < 0 := by
        by_cases h0 : 0 < det2 (ray hn0 t 0) z
        · have hn_neg : det2 (ray hn0 t n) z < 0 := by
            have hr : ray hn0 t n = -ray hn0 t 0 := by simpa using ray_add_n hn0 t 0
            rw [hr, det2_neg_left]; linarith
          have hne : ∃ k, det2 (ray hn0 t k) z < 0 := ⟨n, hn_neg⟩
          let m := Nat.find hne
          have hm_neg : det2 (ray hn0 t m) z < 0 := Nat.find_spec hne
          have hm_le : m ≤ n := Nat.find_le hn_neg
          have hm_pos : 0 < m := by
            by_contra h; have hm0 : m = 0 := by omega
            rw [hm0] at hm_neg; linarith
          have hprev : 0 < det2 (ray hn0 t (m - 1)) z := by
            have hnot := Nat.find_min hne (show m - 1 < m by omega)
            exact lt_of_le_of_ne (not_lt.1 hnot) (hne0 (m - 1)).symm
          exact ⟨m - 1, by omega, hprev, by rwa [Nat.sub_add_cancel hm_pos]⟩
        · have h0_neg : det2 (ray hn0 t 0) z < 0 :=
            lt_of_le_of_ne (not_lt.1 h0) (hne0 0)
          have hn_pos : 0 < det2 (ray hn0 t n) z := by
            have hr : ray hn0 t n = -ray hn0 t 0 := by simpa using ray_add_n hn0 t 0
            rw [hr, det2_neg_left]; linarith
          have h2n_neg : det2 (ray hn0 t (2 * n)) z < 0 := by
            have hr : ray hn0 t (2 * n) = ray hn0 t 0 := by simpa using ray_add_two_n hn0 t 0
            rw [hr]; exact h0_neg
          have hne : ∃ j, det2 (ray hn0 t (n + j)) z < 0 := ⟨n, by rwa [show n + n = 2 * n by omega]⟩
          let j := Nat.find hne
          have hj_neg : det2 (ray hn0 t (n + j)) z < 0 := Nat.find_spec hne
          have hj_le : j ≤ n := Nat.find_le (by rwa [show n + n = 2 * n by omega])
          have hj_pos : 0 < j := by
            by_contra h; have hj0 : j = 0 := by omega
            rw [hj0, add_zero] at hj_neg; linarith
          have hprev : 0 < det2 (ray hn0 t (n + j - 1)) z := by
            have hnot := Nat.find_min hne (show j - 1 < j by omega)
            rw [show n + (j - 1) = n + j - 1 by omega] at hnot
            exact lt_of_le_of_ne (not_lt.1 hnot) (hne0 (n + j - 1)).symm
          exact ⟨n + j - 1, by omega, hprev, by rwa [show n + j - 1 + 1 = n + j by omega]⟩
      obtain ⟨k, hk, hpos, hneg⟩ := hex
      refine mem_biUnion (Finset.mem_range.2 hk) ⟨hz, ?_, ?_⟩
      · unfold unitRay; rw [det2_smul_left]
        exact mul_pos (inv_pos.2 (euclidNorm_pos (ray_ne_zero hn0 t k))) hpos
      · unfold unitRay; rw [det2_smul_right, det2_antisymm]
        exact mul_pos (inv_pos.2 (euclidNorm_pos (ray_ne_zero hn0 t (k + 1)))) (neg_pos.2 hneg)
  · rintro (⟨k, _, rfl⟩ | h)
    · exact unitRay_mem_unitCircle hn0 t k
    · obtain ⟨k, _, hz⟩ := mem_iUnion₂.1 h
      exact hz.1

/-- The use of (1.3) for the whole first layer: it is affine on the chord between two neighbouring
rays. -/
theorem firstLayer_affOn_chord {n : ℕ} (hn : 2 ≤ n) {t s : Fin n → ℝ} (ht : StrictMono t)
    (k : ℕ) :
    AffOn (fun lam => firstLayer t s (chord (unitRay (by omega) t k) (unitRay (by omega) t (k + 1)) lam)) 0 1 := by
  have hn0 : 0 < n := by omega
  let p := unitRay hn0 t k
  let q := unitRay hn0 t (k + 1)
  have hpq : 0 < det2 p q := det2_unitRay_pos hn0 ht (by omega) (by omega)
  refine AffOn.of_coord fun i => ?_
  have haff : AffOn₁ (fun lam => s i * ((chord p q lam).2 - t i * (chord p q lam).1)) 0 1 := by
    refine ⟨s i * (p.2 - t i * p.1), s i * ((q.2 - t i * q.1) - (p.2 - t i * p.1)), fun x _ => ?_⟩
    simp [chord]; ring
  refine haff.relu (haff.signOn_of_ends zero_le_one ?_)
  -- Show (s i * det2 (ray i) p) * (s i * det2 (ray i) q) ≥ 0
  have h0 : chord p q 0 = p := by simp [chord]
  have h1 : chord p q 1 = q := by simp [chord]
  rw [h0, h1, sub_slope_eq_det2_ray hn0 t i p, sub_slope_eq_det2_ray hn0 t i q]
  have hsq : 0 ≤ (s i) ^ 2 := sq_nonneg (s i)
  have hprod : s i * det2 (ray hn0 t i.1) p * (s i * det2 (ray hn0 t i.1) q) =
      (s i) ^ 2 * (det2 (ray hn0 t i.1) p * det2 (ray hn0 t i.1) q) := by ring
  rw [hprod]
  refine mul_nonneg hsq ?_
  -- Use periodicity mod 2n to check det2 (ray i) (ray k) * det2 (ray i) (ray (k+1)) ≥ 0
  have hdet_sign : 0 ≤ det2 (ray hn0 t i.1) (ray hn0 t k) * det2 (ray hn0 t i.1) (ray hn0 t (k + 1)) := by
    let j := k % (2 * n)
    have hmod_r : ∀ m, ray hn0 t (m % (2 * n)) = ray hn0 t m := by
      intro m
      have hdiv := Nat.div_add_mod m (2 * n)
      have : ∀ q a, ray hn0 t (a + 2 * n * q) = ray hn0 t a := by
        intro q a; induction q with
        | zero => simp
        | succ q ih =>
          rw [show a + 2 * n * (q + 1) = (a + 2 * n * q) + 2 * n by ring, ray_add_two_n, ih]
      conv_rhs => rw [show m = m % (2 * n) + 2 * n * (m / (2 * n)) by omega]
      exact (this (m / (2 * n)) (m % (2 * n))).symm
    have hk1 : ray hn0 t k = ray hn0 t j := (hmod_r k).symm
    have hk2 : ray hn0 t (k + 1) = ray hn0 t (j + 1) := by
      rw [← hmod_r (k + 1), ← hmod_r (j + 1)]
      congr 1; simp [j, Nat.add_mod]
    rw [hk1, hk2]
    have hjlt : j < 2 * n := Nat.mod_lt k (by omega)
    -- Case split on where j sits relative to i.1 and i.1 + n
    by_cases h1 : j = i.1
    · rw [h1, det2_self, zero_mul]
    · by_cases h2 : j = i.1 + n
      · rw [h2, ray_add_n, det2_neg_right, det2_self, neg_zero, zero_mul]
      · by_cases h3 : j + 1 = i.1
        · rw [h3, det2_self, mul_zero]
        · by_cases h4 : j + 1 = i.1 + n
          · rw [h4, ray_add_n, det2_neg_right, det2_self, neg_zero, mul_zero]
          · by_cases h5 : j + 1 = i.1 + 2 * n
            · rw [h5, ray_add_two_n, det2_self, mul_zero]
            · -- Strictly inside one of the two open half-periods!
              by_cases hlt1 : i.1 < j ∧ j + 1 < i.1 + n
              · exact mul_nonneg (det2_ray_pos hn0 ht hlt1.1 (by omega)).le
                  (det2_ray_pos hn0 ht (by omega) hlt1.2).le
              · by_cases hlt2 : i.1 + n < j ∧ j + 1 < i.1 + 2 * n
                · have ha : det2 (ray hn0 t i.1) (ray hn0 t j) < 0 := by
                    have := det2_ray_pos hn0 ht (j := i.1 + n) (k := j) hlt2.1 (by omega)
                    rw [ray_add_n, det2_neg_left] at this; linarith
                  have hb : det2 (ray hn0 t i.1) (ray hn0 t (j + 1)) < 0 := by
                    have := det2_ray_pos hn0 ht (j := i.1 + n) (k := j + 1) (by omega) (by omega)
                    rw [ray_add_n, det2_neg_left] at this; linarith
                  exact mul_nonneg_of_nonpos_of_nonpos ha.le hb.le
                · -- Remaining case: j + 1 < i.1 (so i.1 + n < j + 2n < j + 1 + 2n < i.1 + 2n)
                  have hj_lt_i : j + 1 < i.1 := by omega
                  have ha : det2 (ray hn0 t i.1) (ray hn0 t j) < 0 := by
                    have := det2_ray_pos hn0 ht (j := j) (k := i.1) (by omega) (by omega)
                    rw [det2_antisymm] at this; linarith
                  have hb : det2 (ray hn0 t i.1) (ray hn0 t (j + 1)) < 0 := by
                    have := det2_ray_pos hn0 ht (j := j + 1) (k := i.1) hj_lt_i (by omega)
                    rw [det2_antisymm] at this; linarith
                  exact mul_nonneg_of_nonpos_of_nonpos ha.le hb.le
  unfold p q unitRay
  rw [det2_smul_right, det2_smul_right]
  have hn1 : 0 < (euclidNorm (ray hn0 t k))⁻¹ := inv_pos.2 (euclidNorm_pos (ray_ne_zero hn0 t k))
  have hn2 : 0 < (euclidNorm (ray hn0 t (k + 1)))⁻¹ :=
    inv_pos.2 (euclidNorm_pos (ray_ne_zero hn0 t (k + 1)))
  have hprod2 : (euclidNorm (ray hn0 t k))⁻¹ * det2 (ray hn0 t i.1) (ray hn0 t k) *
      ((euclidNorm (ray hn0 t (k + 1)))⁻¹ * det2 (ray hn0 t i.1) (ray hn0 t (k + 1))) =
      ((euclidNorm (ray hn0 t k))⁻¹ * (euclidNorm (ray hn0 t (k + 1)))⁻¹) *
        (det2 (ray hn0 t i.1) (ray hn0 t k) * det2 (ray hn0 t i.1) (ray hn0 t (k + 1))) := by ring
  rw [hprod2]
  exact mul_nonneg (mul_nonneg hn1.le hn2.le) hdet_sign

/-- **Depth one.** For `n ≥ 1`, strictly increasing slopes, signs `±1` and a readout `c` with no
zero entry, `cᵀ h₁` has exactly `2 n` sectors. -/
theorem depth_one_sectors (n : ℕ) (hn : 0 < n) (t s c : Fin n → ℝ) (ht : StrictMono t)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hc : ∀ i, c i ≠ 0) :
    sectors (fun z => ∑ i, c i * firstLayer t s z i) = 2 * n := by
  let f : ℝ × ℝ → ℝ := fun z => ∑ i, c i * firstLayer t s z i
  have hf_hom : PosHomog f := fun r z hr => by
    simp only [f, firstLayer_homog t s hr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Show breakPoints f = unitRay hn t '' Finset.range (2 * n)
  have hbp : breakPoints f = unitRay hn t '' (Finset.range (2 * n) : Set ℕ) := by
    ext z
    constructor
    · intro hzb
      -- If z is not any unitRay k (k < 2n), then s i * (z.2 - t i * z.1) ≠ 0 for all i, so f is linear near z
      by_contra hnot
      have hne : ∀ i : Fin n, z.2 - t i * z.1 ≠ 0 := by
        intro i hi0
        have hz : z.1 ^ 2 + z.2 ^ 2 = 1 := hzb.1
        have h1 : z.2 = t i * z.1 := by linarith
        have hsq : z.1 ^ 2 * (1 + t i ^ 2) = 1 := by
          rw [h1] at hz; nlinarith
        have hpos : 0 < 1 + t i ^ 2 := by positivity
        have hnorm : euclidNorm (ray hn t i.1) = Real.sqrt (1 + t i ^ 2) := by
          simp [euclidNorm, ray, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]
        have hz1 : z.1 = (Real.sqrt (1 + t i ^ 2))⁻¹ ∨ z.1 = -(Real.sqrt (1 + t i ^ 2))⁻¹ := by
          have : (z.1 * Real.sqrt (1 + t i ^ 2)) ^ 2 = 1 := by
            rw [mul_pow, Real.sq_sqrt hpos.le]; exact hsq
          rcases sq_eq_one_iff.1 this with h | h
          · left; field_simp [(Real.sqrt_pos.2 hpos).ne']; linarith
          · right; field_simp [(Real.sqrt_pos.2 hpos).ne']; linarith
        rcases hz1 with hz1 | hz1
        · apply hnot
          refine ⟨i.1, by simp; omega, ?_⟩
          have hr : ray hn t i.1 = (1, t i) := by
            simp [ray, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]
          rw [unitRay, hnorm, hr]
          ext
          · simp only [Prod.smul_fst, smul_eq_mul, mul_one, hz1]
          · simp only [Prod.smul_snd, smul_eq_mul, h1, hz1]; ring
        · apply hnot
          refine ⟨i.1 + n, by simp; omega, ?_⟩
          have hr : ray hn t (i.1 + n) = (-1, -t i) := by
            rw [ray_add_n]; simp [ray, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]
          have hnorm' : euclidNorm (ray hn t (i.1 + n)) = Real.sqrt (1 + t i ^ 2) := by
            rw [hr]; simp [euclidNorm]
          rw [unitRay, hnorm', hr]
          ext
          · simp only [Prod.smul_fst, smul_eq_mul, hz1]; ring
          · simp only [Prod.smul_snd, smul_eq_mul, h1, hz1]; ring
      -- Define the linear form matching active coordinates at z
      let l : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
        ∑ i : Fin n, if 0 < s i * (z.2 - t i * z.1) then
          (c i * s i) • (LinearMap.snd ℝ ℝ ℝ - t i • LinearMap.fst ℝ ℝ ℝ) else 0
      apply hzb.2
      refine ⟨l, ?_⟩
      have hev : ∀ i : Fin n, ∀ᶠ y in 𝓝 z,
          c i * firstLayer t s y i =
            (if 0 < s i * (z.2 - t i * z.1) then
              (c i * s i) • (LinearMap.snd ℝ ℝ ℝ - t i • LinearMap.fst ℝ ℝ ℝ) else 0) y := by
        intro i
        have hsi : s i ≠ 0 := by rcases hs i with h | h <;> simp [h]
        have hne_i : s i * (z.2 - t i * z.1) ≠ 0 := mul_ne_zero hsi (hne i)
        have hc_i : Continuous fun y : ℝ × ℝ => s i * (y.2 - t i * y.1) := by fun_prop
        rcases lt_or_gt_of_ne hne_i with hneg | hpos
        · rw [if_neg (not_lt.2 hneg.le)]
          filter_upwards [hc_i.tendsto z (Iio_mem_nhds hneg)] with y hy
          simp [firstLayer, max_eq_left hy.le]
        · rw [if_pos hpos]
          filter_upwards [hc_i.tendsto z (Ioi_mem_nhds hpos)] with y hy
          simp [firstLayer, max_eq_right hy.le, mul_assoc]
      have hall : ∀ᶠ y in 𝓝 z, ∀ i : Fin n,
          c i * firstLayer t s y i =
            (if 0 < s i * (z.2 - t i * z.1) then
              (c i * s i) • (LinearMap.snd ℝ ℝ ℝ - t i • LinearMap.fst ℝ ℝ ℝ) else 0) y :=
        Filter.eventually_all.2 hev
      filter_upwards [hall.filter_mono nhdsWithin_le_nhds] with y hy
      simp only [f, l, LinearMap.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => hy i
    · rintro ⟨k, hk, rfl⟩
      simp only [Finset.coe_range, mem_Iio] at hk
      -- Show unitRay hn t k ∈ breakPoints f by testing along a tiny chord through unitRay hn t k
      let idx : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
      let u := unitRay hn t k
      -- Use orthogonal vector v = (-u.2, u.1) so det2 u v = 1 and consider curve φ ↦ cos φ • u + sin φ • v
      have hu : u ∈ unitCircle := unitRay_mem_unitCircle hn t k
      refine ⟨hu, ?_⟩
      rintro ⟨l, hl⟩
      let v : ℝ × ℝ := (-u.2, u.1)
      have hcurve : ∀ φ : ℝ, Real.cos φ • u + Real.sin φ • v ∈ unitCircle := by
        intro φ
        have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
        have hcs := Real.cos_sq_add_sin_sq φ
        simp only [unitCircle, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, v]
        calc (Real.cos φ * u.1 + Real.sin φ * -u.2) ^ 2 + (Real.cos φ * u.2 + Real.sin φ * u.1) ^ 2
            = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (u.1 ^ 2 + u.2 ^ 2) := by ring
          _ = 1 := by rw [hcs, hu1, mul_one]
      have htend : Filter.Tendsto (fun φ : ℝ => Real.cos φ • u + Real.sin φ • v) (𝓝 0)
          (𝓝[unitCircle] u) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall hcurve⟩
        have hc : Continuous fun φ : ℝ => Real.cos φ • u + Real.sin φ • v := by fun_prop
        simpa using hc.tendsto 0
      -- For i ≠ idx, s i * (u.2 - t i * u.1) ≠ 0, so term i is linear near u
      have hother : ∀ i : Fin n, i ≠ idx →
          ∃ a b : ℝ, ∀ᶠ φ in 𝓝 (0 : ℝ),
            c i * firstLayer t s (Real.cos φ • u + Real.sin φ • v) i =
              a * Real.cos φ + b * Real.sin φ := by
        intro i hi
        have hsi : s i ≠ 0 := by rcases hs i with h | h <;> simp [h]
        have hne_i : u.2 - t i * u.1 ≠ 0 := by
          rw [sub_slope_eq_det2_ray hn t i u]
          unfold u unitRay
          rw [det2_smul_right]
          refine mul_ne_zero (inv_pos.2 (euclidNorm_pos (ray_ne_zero hn t k))).ne' ?_
          unfold ray
          rw [det2_smul_left, det2_smul_right]
          have hpow1 : (-1 : ℝ) ^ (i.1 / n) ≠ 0 := pow_ne_zero _ (by norm_num)
          have hpow2 : (-1 : ℝ) ^ (k / n) ≠ 0 := pow_ne_zero _ (by norm_num)
          refine mul_ne_zero hpow1 (mul_ne_zero hpow2 ?_)
          simp only [det2, one_mul, mul_one, Nat.mod_eq_of_lt i.2]
          exact sub_ne_zero.2 fun h => hi (ht.injective h.symm)
        have hne_s : s i * (u.2 - t i * u.1) ≠ 0 := mul_ne_zero hsi hne_i
        have hcont : Continuous fun φ : ℝ =>
            s i * ((Real.cos φ • u + Real.sin φ • v).2 - t i * (Real.cos φ • u + Real.sin φ • v).1) := by
          fun_prop
        rcases lt_or_gt_of_ne hne_s with hneg | hpos
        · refine ⟨0, 0, ?_⟩
          have h0 : s i * ((Real.cos 0 • u + Real.sin 0 • v).2 -
              t i * (Real.cos 0 • u + Real.sin 0 • v).1) < 0 := by simpa using hneg
          filter_upwards [hcont.tendsto 0 (Iio_mem_nhds h0)] with φ hφ
          have hφ' : s i * ((Real.cos φ • u + Real.sin φ • v).2 -
              t i * (Real.cos φ • u + Real.sin φ • v).1) < 0 := hφ
          rw [firstLayer, max_eq_left hφ'.le]; ring
        · refine ⟨c i * s i * (u.2 - t i * u.1), c i * s i * (v.2 - t i * v.1), ?_⟩
          have h0 : 0 < s i * ((Real.cos 0 • u + Real.sin 0 • v).2 -
              t i * (Real.cos 0 • u + Real.sin 0 • v).1) := by simpa using hpos
          filter_upwards [hcont.tendsto 0 (Ioi_mem_nhds h0)] with φ hφ
          have hφ' : 0 < s i * ((Real.cos φ • u + Real.sin φ • v).2 -
              t i * (Real.cos φ • u + Real.sin φ • v).1) := hφ
          rw [firstLayer, max_eq_right hφ'.le]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
      -- At idx: u.2 - t idx * u.1 = 0, and v.2 - t idx * v.1 ≠ 0!
      have hidx_u : u.2 - t idx * u.1 = 0 := by
        rw [sub_slope_eq_det2_ray hn t idx u]
        unfold u unitRay ray
        rw [det2_smul_right, det2_smul_left, det2_smul_right]
        simp [det2, idx, Nat.mod_eq_of_lt (Nat.mod_lt k hn)]
      have hidx_v : v.2 - t idx * v.1 ≠ 0 := by
        have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
        have hv : v.2 - t idx * v.1 = u.1 + t idx * u.2 := by simp [v]
        rw [hv]
        intro h0
        have hu2 : u.2 = t idx * u.1 := by linarith
        rw [hu2] at h0 hu1
        have : u.1 * (1 + t idx ^ 2) = 0 := by linarith
        have hu10 : u.1 = 0 := (mul_eq_zero.1 this).resolve_right (by positivity)
        rw [hu10] at hu1; norm_num at hu1
      have hother' : ∃ A B : ℝ, ∀ᶠ φ in 𝓝 (0 : ℝ),
          ∑ i ∈ Finset.univ.erase idx, c i * firstLayer t s (Real.cos φ • u + Real.sin φ • v) i =
            A * Real.cos φ + B * Real.sin φ := by
        have hch : ∀ i : Fin n, ∃ a b : ℝ, i ≠ idx → ∀ᶠ φ in 𝓝 (0 : ℝ),
            c i * firstLayer t s (Real.cos φ • u + Real.sin φ • v) i =
              a * Real.cos φ + b * Real.sin φ := by
          intro i
          by_cases hi : i = idx
          · exact ⟨0, 0, fun h => absurd hi h⟩
          · obtain ⟨a, b, hab⟩ := hother i hi
            exact ⟨a, b, fun _ => hab⟩
        choose a b hab using hch
        refine ⟨∑ i ∈ Finset.univ.erase idx, a i, ∑ i ∈ Finset.univ.erase idx, b i, ?_⟩
        have hall : ∀ᶠ φ in 𝓝 (0 : ℝ), ∀ i ∈ Finset.univ.erase idx,
            c i * firstLayer t s (Real.cos φ • u + Real.sin φ • v) i =
              a i * Real.cos φ + b i * Real.sin φ :=
          (Finset.eventually_all _).2 fun i hi => hab i (Finset.ne_of_mem_erase hi)
        filter_upwards [hall] with φ hφ
        rw [Finset.sum_congr rfl hφ, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      obtain ⟨A, B, hAB⟩ := hother'
      have hfl := htend.eventually hl
      have hcomb : ∀ᶠ φ in 𝓝 (0 : ℝ),
          c idx * max 0 (s idx * (v.2 - t idx * v.1) * Real.sin φ) =
            (l u - A) * Real.cos φ + (l v - B) * Real.sin φ := by
        filter_upwards [hAB, hfl] with φ h1 h2
        have hsum := Finset.add_sum_erase Finset.univ
          (fun i => c i * firstLayer t s (Real.cos φ • u + Real.sin φ • v) i) (Finset.mem_univ idx)
        have hterm : firstLayer t s (Real.cos φ • u + Real.sin φ • v) idx =
            max 0 (s idx * (v.2 - t idx * v.1) * Real.sin φ) := by
          simp only [firstLayer, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          congr 1
          have : (Real.cos φ * u.2 + Real.sin φ * v.2) -
              t idx * (Real.cos φ * u.1 + Real.sin φ * v.1) =
              Real.cos φ * (u.2 - t idx * u.1) + Real.sin φ * (v.2 - t idx * v.1) := by ring
          rw [this, hidx_u, mul_zero, zero_add]; ring
        have hlval : l (Real.cos φ • u + Real.sin φ • v) =
            l u * Real.cos φ + l v * Real.sin φ := by
          simp [map_add, map_smul]; ring
        change ∑ i, c i * firstLayer t s (Real.cos φ • u + Real.sin φ • v) i =
          l (Real.cos φ • u + Real.sin φ • v) at h2
        rw [← hsum, h1, hterm, hlval] at h2
        linarith
      -- Evaluate at 0, φ, -φ for small φ > 0
      have hneg : ∀ᶠ φ in 𝓝 (0 : ℝ),
          c idx * max 0 (s idx * (v.2 - t idx * v.1) * Real.sin (-φ)) =
            (l u - A) * Real.cos (-φ) + (l v - B) * Real.sin (-φ) := by
        have ht0 : Filter.Tendsto (fun φ : ℝ => -φ) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_neg (G := ℝ)).tendsto 0
        exact ht0.eventually hcomb
      have hpos : ∀ᶠ φ : ℝ in 𝓝[>] 0, 0 < Real.sin φ := by
        filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with φ hφ using
          Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
      obtain ⟨φ, h1, h2, h3⟩ := ((hcomb.filter_mono nhdsWithin_le_nhds).and
        ((hneg.filter_mono nhdsWithin_le_nhds).and hpos)).exists
      have h0 := hcomb.self_of_nhds
      simp only [Real.sin_zero, mul_zero, max_self, Real.cos_zero, mul_one, add_zero] at h0
      rw [← h0, zero_mul, zero_add] at h1 h2
      rw [Real.sin_neg] at h2
      have hd_ne : s idx * (v.2 - t idx * v.1) ≠ 0 :=
        mul_ne_zero (by rcases hs idx with h | h <;> simp [h]) hidx_v
      rcases lt_or_gt_of_ne hd_ne with hdneg | hdpos
      · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg hdneg.le h3.le)] at h1
        rw [max_eq_right (by nlinarith)] at h2
        have : c idx * (s idx * (v.2 - t idx * v.1) * -Real.sin φ) = 0 := by linarith
        exact mul_ne_zero (hc idx) (mul_ne_zero hd_ne (by linarith)) this
      · rw [max_eq_right (mul_nonneg hdpos.le h3.le)] at h1
        rw [max_eq_left (by nlinarith)] at h2
        have : c idx * (s idx * (v.2 - t idx * v.1) * Real.sin φ) = 0 := by linarith
        exact mul_ne_zero (hc idx) (mul_ne_zero hd_ne h3.ne') this
  unfold sectors
  rw [hbp, (Set.ncard_image_iff (Finset.finite_toSet _)).2 (unitRay_injOn hn ht),
    Set.ncard_coe_finset, Finset.card_range]
  omega

end PlanarReluRobustTiedSectorSaturation
