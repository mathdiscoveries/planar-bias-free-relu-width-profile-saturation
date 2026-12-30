/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.Main
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Tests of the definitions and witnesses for the hypotheses

For every definition there is a test that holds and one that fails. For every compared theorem there
is an example that meets all its hypotheses. The last section has examples for some of the further
conditions inside the conclusions: widths and signs, ranks of a first layer, and a partition. It has
none for a saturating network; the compared theorems themselves prove that such networks exist.
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation.Sanity

open PlanarReluRobustTiedSectorSaturation
open scoped Topology

/-! ## Sectors of one hinge -/

/-- Near the point `(e, 0)` of the circle, `e = ±1`, no linear form equals `k * max 0 y` for
`k ≠ 0`. -/
theorem mem_breakPoints_hinge {k e : ℝ} (hk : k ≠ 0) (he : e ^ 2 = 1) :
    (e, 0) ∈ breakPoints fun z => k * max 0 z.2 := by
  refine ⟨by simp [unitCircle, he], ?_⟩
  rintro ⟨l, hl⟩
  have hc : Filter.Tendsto (fun φ : ℝ => ((e * Real.cos φ, Real.sin φ) : ℝ × ℝ)) (𝓝 0)
      (𝓝[unitCircle] (e, 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun φ => ?_⟩
    · have : Continuous fun φ : ℝ => ((e * Real.cos φ, Real.sin φ) : ℝ × ℝ) := by fun_prop
      simpa using this.tendsto 0
    · simp only [unitCircle, Set.mem_ofPred_eq, mul_pow, he, one_mul]
      exact Real.cos_sq_add_sin_sq φ
  have h := hc.eventually hl
  have hn : ∀ᶠ φ : ℝ in 𝓝 0, k * max 0 (Real.sin (-φ)) = l (e * Real.cos (-φ), Real.sin (-φ)) := by
    have : Filter.Tendsto (fun φ : ℝ => -φ) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    exact this.eventually h
  have hs : ∀ᶠ φ : ℝ in 𝓝[>] 0, 0 < Real.sin φ := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with φ hφ using
      Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  obtain ⟨φ, h1, h2, h3⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    ((hn.filter_mono nhdsWithin_le_nhds).and hs)).exists
  have h0 : k * max 0 (Real.sin 0) = l (e * Real.cos 0, Real.sin 0) := h.self_of_nhds
  have hl' : ∀ x y : ℝ, l (x, y) = x * l (1, 0) + y * l (0, 1) := fun x y => by
    have : ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [Real.sin_zero, Real.cos_zero, max_self, mul_zero, mul_one] at h0
  have he0 : e ≠ 0 := by rintro rfl; norm_num at he
  have ha : l (1, 0) = 0 := by
    rw [hl', zero_mul, add_zero] at h0
    exact (mul_eq_zero.1 h0.symm).resolve_left he0
  rw [hl', ha, mul_zero, zero_add] at h1 h2
  rw [Real.sin_neg] at h2
  dsimp only at h1
  rw [max_eq_right h3.le] at h1
  rw [max_eq_left (by linarith)] at h2
  have hb : l (0, 1) = 0 := by
    have : Real.sin φ * l (0, 1) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h3.ne'
  rw [hb, mul_zero] at h1
  exact (mul_ne_zero hk h3.ne') h1

/-- The break points of `k * max 0 y` lie among `(1, 0)` and `(-1, 0)`, for every real `k`. -/
theorem breakPoints_hinge_subset (k : ℝ) :
    breakPoints (fun z => k * max 0 z.2) ⊆ {(1, 0), (-1, 0)} := by
  rintro ⟨x, y⟩ ⟨hp, hb⟩
  rcases lt_trichotomy y 0 with hy | hy | hy
  · refine absurd ⟨0, ?_⟩ hb
    have : ∀ᶠ z : ℝ × ℝ in 𝓝 (x, y), z.2 < 0 := continuous_snd.tendsto _ (Iio_mem_nhds hy)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with z hz
    simp [max_eq_left hz.le]
  · subst hy
    have : x ^ 2 = 1 := by simpa [unitCircle] using hp
    rcases mul_self_eq_one_iff.1 ((pow_two x).symm.trans this) with h | h <;> simp [h]
  · refine absurd ⟨k • LinearMap.snd ℝ ℝ ℝ, ?_⟩ hb
    have : ∀ᶠ z : ℝ × ℝ in 𝓝 (x, y), 0 < z.2 := continuous_snd.tendsto _ (Ioi_mem_nhds hy)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with z hz
    simp [max_eq_right hz.le]

/-- `max 0 y`, scaled by `k ≠ 0`, has the two break points `(1, 0)` and `(-1, 0)`. -/
theorem breakPoints_hinge {k : ℝ} (hk : k ≠ 0) :
    breakPoints (fun z => k * max 0 z.2) = {(1, 0), (-1, 0)} := by
  refine (breakPoints_hinge_subset k).antisymm ?_
  rintro z (rfl | rfl)
  · exact mem_breakPoints_hinge hk (by norm_num)
  · exact mem_breakPoints_hinge hk (by norm_num)

/-- `(0, 1)` is not a break point of `max 0 y`. -/
theorem not_mem_breakPoints_hinge : ¬ (0, 1) ∈ breakPoints fun z : ℝ × ℝ => 1 * max 0 z.2 := by
  rw [breakPoints_hinge one_ne_zero]
  simp

/-- `max 0 y`, scaled by `k ≠ 0`, has two sectors. -/
theorem sectors_hinge {k : ℝ} (hk : k ≠ 0) : sectors (fun z => k * max 0 z.2) = 2 := by
  rw [sectors, breakPoints_hinge hk, Set.ncard_pair (by norm_num)]
  rfl

/-- A function that is linear on the whole plane has one sector. -/
theorem sectors_linear (l : (ℝ × ℝ) →ₗ[ℝ] ℝ) : sectors l = 1 := by
  have : breakPoints l = ∅ :=
    Set.eq_empty_of_forall_notMem fun p hp => hp.2 ⟨l, Filter.Eventually.of_forall fun _ => rfl⟩
  rw [sectors, this, Set.ncard_empty]
  rfl

/-- `max 0 y` does not have only one sector. -/
theorem sectors_hinge_ne_one : sectors (fun z => 1 * max 0 z.2) ≠ 1 := by
  rw [sectors_hinge one_ne_zero]
  norm_num

/-- The point `(1, 0)` is on the circle. -/
theorem one_zero_mem_unitCircle : ((1, 0) : ℝ × ℝ) ∈ unitCircle := by simp [unitCircle]

/-- The point `(1, 1)` is not on the circle. -/
theorem one_one_not_mem_unitCircle : ¬ ((1, 1) : ℝ × ℝ) ∈ unitCircle := by
  norm_num [unitCircle]

/-- The direction of angle `π / 2` is `(0, 1)`. -/
theorem direction_pi_div_two : direction (Real.pi / 2) = (0, 1) := by simp [direction]

/-- The direction of angle `0` is not `(0, 1)`. -/
theorem direction_zero_ne : direction 0 ≠ (0, 1) := by simp [direction]

/-- The rotation by `π / 2` takes `(1, 0)` to `(0, 1)`, so it is counterclockwise. -/
theorem rotate_pi_div_two : rotate (Real.pi / 2) (1, 0) = (0, 1) := by simp [rotate]

/-- The rotation by `π / 2` does not fix `(1, 0)`. -/
theorem rotate_pi_div_two_ne : rotate (Real.pi / 2) (1, 0) ≠ (1, 0) := by simp [rotate]

/-! ## Layers and networks -/

/-- `ReLU` clips the negative coordinate of `(2, -3)`. -/
theorem layer_one : layer (1 : Matrix (Fin 2) (Fin 2) ℝ) ![2, -3] = ![2, 0] := by
  funext i
  fin_cases i <;> simp [layer]

/-- A layer is not linear: it does not return `(2, -3)`. -/
theorem layer_one_ne : layer (1 : Matrix (Fin 2) (Fin 2) ℝ) ![2, -3] ≠ ![2, -3] := by
  rw [layer_one]
  intro h
  have := congrFun h 1
  norm_num at this

/-- The rows `(1, 0)` and `(0, 1)` at the point `(-1, 5)` give `0` and `5`. -/
theorem planarLayer_example :
    planarLayer (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) (-1, 5) = ![0, 5] := by
  funext i
  fin_cases i <;> simp [planarLayer]

/-- The first coordinate there is not `-1`. -/
theorem planarLayer_example_ne :
    planarLayer (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) (-1, 5) 0 ≠ -1 := by
  rw [planarLayer_example]
  norm_num

/-- The rows `(1, 0)` and `(0, 1)` are non-parallel. -/
theorem nonParallel_identity : NonParallel (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨fun i h => ?_, fun i j hij => ?_⟩
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases i <;> simp at h0 h1
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Antiparallel rows `(0, 1)` and `(0, -1)` are not non-parallel. -/
theorem not_nonParallel_antiparallel :
    ¬ NonParallel (!![0, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) := fun h =>
  h.2 0 1 (by decide) (by simp)

/-- A single zero row is not non-parallel. -/
theorem not_nonParallel_zero : ¬ NonParallel (0 : Matrix (Fin 1) (Fin 2) ℝ) := fun h =>
  h.1 0 rfl

/-- With slope `1` and sign `-1`, the first layer at `(3, 1)` is `-(1 - 3) = 2`. -/
theorem firstLayer_example : firstLayer (n := 1) ![1] ![-1] (3, 1) = ![2] := by
  funext i
  fin_cases i
  norm_num [firstLayer]

/-- With sign `1` it is `0` there, not `-2`. -/
theorem firstLayer_example_ne : firstLayer (n := 1) ![1] ![1] (3, 1) 0 ≠ -2 := by
  norm_num [firstLayer]

/-- Two layers `x ↦ max 0 (2 x)` take `3` to `12`. -/
theorem hiddenLayer_example :
    hiddenLayer (fun _ => 1) (fun _ => !![2]) ![3] 2 0 = 12 := by
  norm_num [hiddenLayer, layer, Matrix.mulVec, dotProduct]

/-- After one of these layers the value is not `12` yet. -/
theorem hiddenLayer_example_ne : hiddenLayer (fun _ => 1) (fun _ => !![2]) ![3] 1 0 ≠ 12 := by
  norm_num [hiddenLayer, layer, Matrix.mulVec, dotProduct]

/-- The readout `-1` of these two layers is `-12`: the readout is not clipped. -/
theorem readout_example :
    readout (fun _ => 1) (fun _ => !![2]) 2 ![-1] ![3] = -12 := by
  norm_num [readout, hiddenLayer, layer, Matrix.mulVec, dotProduct]

/-- It is not `0`. -/
theorem readout_example_ne : readout (fun _ => 1) (fun _ => !![2]) 2 ![-1] ![3] ≠ 0 := by
  rw [readout_example]
  norm_num

/-- The network of widths `(1, 1)` with slope `0` and sign `1` is
`c * max 0 M * max 0 y` for the single weight `M`. -/
theorem net_one_one (W : Weights fun _ => 1) (c : Fin 1 → ℝ) :
    net (fun _ => 1) ![0] ![1] W 1 c = fun z => (c 0 * max 0 (W 0 0 0)) * max 0 z.2 := by
  funext z
  have h : max 0 (W 0 0 0 * max 0 z.2) = max 0 (W 0 0 0) * max 0 z.2 := by
    rw [max_mul_of_nonneg _ _ (le_max_left 0 z.2), zero_mul]
  simp [net, readout, hiddenLayer, layer, firstLayer, Matrix.mulVec, dotProduct, h, mul_assoc]

/-- The network with weight and readout `1` takes `(0, 1)` to `1`. -/
theorem net_example : net (fun _ => 1) ![0] ![1] (fun _ => !![1]) 1 ![1] (0, 1) = 1 := by
  rw [net_one_one]
  simp

/-- It does not take `(0, -1)` to `-1`. -/
theorem net_example_ne : net (fun _ => 1) ![0] ![1] (fun _ => !![1]) 1 ![1] (0, -1) ≠ -1 := by
  rw [net_one_one]
  norm_num

/-- The general network with the row `(0, 1)` agrees with the canonical one of slope `0` and
sign `1`. -/
theorem generalNet_example (W : Weights fun _ => 1) (c : Fin 1 → ℝ) :
    generalNet (fun _ => 1) !![0, 1] W 1 c = net (fun _ => 1) ![0] ![1] W 1 c := by
  funext z
  have : planarLayer (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ) z = firstLayer ![0] ![1] z := by
    funext i
    fin_cases i
    simp [planarLayer, firstLayer]
  exact congrArg (readout (fun _ => 1) W 1 c) this

/-- With the row `(1, 0)` it differs from that network at `(0, 1)`. -/
theorem generalNet_example_ne :
    generalNet (fun _ => 1) !![1, 0] (fun _ => !![1]) 1 ![1] (0, 1) ≠
      net (fun _ => 1) ![0] ![1] (fun _ => !![1]) 1 ![1] (0, 1) := by
  rw [net_example]
  simp [generalNet, readout, hiddenLayer, layer, planarLayer, Matrix.mulVec, dotProduct]

/-! ## Marks, gaps and the criterion -/

private theorem ext_two (k : ℕ) (hk : k ≤ 8) :
    signExt (n := 6) (by decide) ![1, 1, -1, -1, 1, 1] k =
      if k ∈ ({2, 3, 6, 7} : Finset ℕ) then -1 else 1 := by
  interval_cases k <;> simp [signExt]

private theorem mark_two (k : ℕ) (hk : k ≤ 7) :
    Mark (n := 6) (by decide) ![1, 1, -1, -1, 1, 1] k ↔ k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 := by
  rw [Mark, ext_two k (by omega), ext_two (k + 1) (by omega)]
  interval_cases k <;> norm_num

private theorem ext_plus (k : ℕ) (hk : k ≤ 12) :
    signExt (n := 6) (by decide) ![1, 1, 1, 1, 1, 1] k = if k < 6 ∨ k = 12 then 1 else -1 := by
  interval_cases k <;> simp [signExt]

private theorem mark_plus (k : ℕ) (hk : k ≤ 11) :
    Mark (n := 6) (by decide) ![1, 1, 1, 1, 1, 1] k ↔ k = 5 ∨ k = 11 := by
  rw [Mark, ext_plus k (by omega), ext_plus (k + 1) (by omega)]
  interval_cases k <;> norm_num

/-- The extended signs of `(+, +, -, -, +, +)` change sign at index `6`: `s₇ = -s₁`. -/
theorem signExt_example : signExt (n := 6) (by decide) ![1, 1, -1, -1, 1, 1] 6 = -1 := by
  simp [signExt]

/-- They are not periodic with period `6`. -/
theorem signExt_example_ne : signExt (n := 6) (by decide) ![1, 1, -1, -1, 1, 1] 6 ≠
    signExt (n := 6) (by decide) ![1, 1, -1, -1, 1, 1] 0 := by
  norm_num [signExt]

/-- For `(+, +, -, -, +, +)` the index `1` is a mark. -/
theorem mark_example : Mark (n := 6) (by decide) ![1, 1, -1, -1, 1, 1] 1 :=
  (mark_two 1 (by omega)).2 (by omega)

/-- For `(+, +, -, -, +, +)` the index `0` is not a mark. -/
theorem not_mark_example : ¬ Mark (n := 6) (by decide) ![1, 1, -1, -1, 1, 1] 0 := by
  rw [mark_two 0 (by omega)]
  omega

/-- The marks of `(+, +, -, -, +, +)` are `1, 3, 5`, the text's residues `2, 4, 6`. -/
theorem marks_example : marks (n := 6) (by decide) ![1, 1, -1, -1, 1, 1] = {1, 3, 5} := by
  ext k
  simp only [marks, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, hm⟩
    have := (mark_two k (by omega)).1 hm
    omega
  · rintro h
    exact ⟨by omega, (mark_two k (by omega)).2 (by omega)⟩

/-- Six equal signs have the single mark `5`. -/
theorem marks_plus : marks (n := 6) (by decide) ![1, 1, 1, 1, 1, 1] = {5} := by
  ext k
  simp only [marks, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨h, hm⟩
    have := (mark_plus k (by omega)).1 hm
    omega
  · rintro rfl
    exact ⟨by omega, (mark_plus 5 (by omega)).2 (by omega)⟩

/-- The index `0` is not among the marks of six equal signs. -/
theorem not_mem_marks_plus : ¬ 0 ∈ marks (n := 6) (by decide) ![1, 1, 1, 1, 1, 1] := by
  rw [marks_plus]
  decide

/-- From the mark `5` of `(+, +, -, -, +, +)` the next mark is at distance `2`, across the end of
the period. -/
theorem isGap_example : IsGap (n := 6) (by decide) ![1, 1, -1, -1, 1, 1] 5 2 := by
  refine ⟨by omega, (mark_two 7 (by omega)).2 (by omega), fun e he he' => ?_⟩
  obtain rfl : e = 1 := by omega
  rw [mark_two 6 (by omega)]
  omega

/-- From the mark `1`, the distance is not `4`, because the mark `3` comes first. -/
theorem not_isGap_example : ¬ IsGap (n := 6) (by decide) ![1, 1, -1, -1, 1, 1] 1 4 := fun h =>
  h.2.2 2 (by omega) (by omega) ((mark_two 3 (by omega)).2 (by omega))

/-- The only mark of six equal signs has distance `6` to itself, the full period. -/
theorem isGap_plus : IsGap (n := 6) (by decide) ![1, 1, 1, 1, 1, 1] 5 6 := by
  refine ⟨by omega, (mark_plus 11 (by omega)).2 (by omega), fun e he he' => ?_⟩
  rw [mark_plus (5 + e) (by omega)]
  omega

/-- For `(+, +, -, -, +, +)` all three distances are even: `E(s) = 3`. -/
theorem evenGaps_example : evenGaps (n := 6) (by decide) ![1, 1, -1, -1, 1, 1] = 3 := by
  classical
  rw [evenGaps, marks_example, Finset.filter_true_of_mem]
  · rfl
  · intro k hk
    refine ⟨2, even_two, by omega, (mark_two (k + 2) ?_).2 ?_, fun e he he' => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [mark_two (k + e) (by omega)]
      omega

/-- For six equal signs `E(s) = 1`. -/
theorem evenGaps_plus : evenGaps (n := 6) (by decide) ![1, 1, 1, 1, 1, 1] = 1 := by
  classical
  rw [evenGaps, marks_plus, Finset.filter_true_of_mem]
  · rfl
  · intro k hk
    obtain rfl := Finset.mem_singleton.1 hk
    exact ⟨6, by decide, isGap_plus⟩

/-- So `E(s) ≠ 3` for six equal signs. -/
theorem evenGaps_plus_ne : evenGaps (n := 6) (by decide) ![1, 1, 1, 1, 1, 1] ≠ 3 := by
  rw [evenGaps_plus]
  norm_num

/-- The first layer with signs `(+, +, -, -, +, +)` qualifies. -/
theorem qualifies_example : Qualifies (n := 6) (by decide) ![1, 1, -1, -1, 1, 1] :=
  ⟨by decide, evenGaps_example.ge⟩

/-- Six equal signs do not qualify, although `6` is even. -/
theorem not_qualifies_plus : ¬ Qualifies (n := 6) (by decide) ![1, 1, 1, 1, 1, 1] := fun h => by
  have := h.2
  rw [evenGaps_plus] at this
  omega

/-- No sign vector of odd length `7` qualifies. -/
theorem not_qualifies_odd (s : Fin 7 → ℝ) : ¬ Qualifies (n := 7) (by decide) s := fun h =>
  absurd h.1 (by decide)

/-! ## Bounds, attainment and tying -/

/-- For widths `(6, 4, 2)` the universal bound is `2 · 6 · 5 · 3 = 180`. -/
theorem fullBound_example :
    fullBound (fun j => if j = 0 then 6 else if j = 1 then 4 else 2) 2 = 180 := by
  simp [fullBound, Finset.prod_range_succ]

/-- It is not the plain product `2 · 6 · 4 · 2`. -/
theorem fullBound_example_ne :
    fullBound (fun j => if j = 0 then 6 else if j = 1 then 4 else 2) 2 ≠ 96 := by
  rw [fullBound_example]
  norm_num

/-- With widths `(1, 1)` two sectors occur. -/
theorem two_mem_counts : 2 ∈ counts (fun _ => 1) ![0] ![1] 1 :=
  ⟨fun _ => !![1], ![1], by rw [net_one_one]; exact sectors_hinge (by simp)⟩

/-- With widths `(1, 1)` four sectors, the universal bound, do not occur. -/
theorem four_not_mem_counts : ¬ 4 ∈ counts (fun _ => 1) ![0] ![1] 1 := by
  rintro ⟨W, c, h⟩
  rw [net_one_one, sectors] at h
  have := (Set.ncard_le_ncard (breakPoints_hinge_subset (c 0 * max 0 (W 0 0 0)))
    (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_singleton] at this
  omega

/-- With widths `(1, 1)` the count `2` is attained robustly at weight and readout `1`, with
`ε = 1`. -/
theorem robustAt_example :
    RobustAt (fun _ => 1) ![0] ![1] 1 (fun _ => !![1]) ![1] 2 := by
  refine ⟨1, one_pos, fun W c hW hc => ?_⟩
  have h1 : 0 < W 0 0 0 := by
    have := (abs_lt.1 (hW 0 one_pos 0 0)).1
    simp at this
    linarith
  have h2 : 0 < c 0 := by
    have := (abs_lt.1 (hc 0)).1
    simp at this
    linarith
  rw [net_one_one, max_eq_right h1.le]
  exact sectors_hinge (mul_pos h2 h1).ne'

/-- At the center with weight `0` the count `2` is not attained robustly. -/
theorem not_robustAt_example :
    ¬ RobustAt (fun _ => 1) ![0] ![1] 1 (fun _ => !![0]) ![1] 2 := by
  rintro ⟨ε, hε, h⟩
  have := h (fun _ => !![0]) ![1] (by simp [hε]) (by simp [hε])
  rw [net_one_one] at this
  have h0 : (fun z : ℝ × ℝ => (![(1 : ℝ)] 0 * max 0 ((!![0] : Matrix (Fin 1) (Fin 1) ℝ) 0 0)) *
      max 0 z.2) = (0 : (ℝ × ℝ) →ₗ[ℝ] ℝ) := by
    funext z
    simp
  rw [h0, sectors_linear] at this
  norm_num at this

/-- The tied profile starts with `n` and continues with `k`. -/
theorem tiedWidth_example : tiedWidth 6 5 0 = 6 ∧ tiedWidth 6 5 1 = 5 ∧ tiedWidth 6 5 7 = 5 :=
  ⟨rfl, rfl, rfl⟩

/-- Its second width is not `n`. -/
theorem tiedWidth_example_ne : tiedWidth 6 5 1 ≠ 6 := by decide

/-- The swap of two neurons with scales `(2, 3)` turns the row `(1, 10)` into `(30, 2)`. -/
theorem absorb_example :
    absorb (w := fun _ => 2) (Equiv.swap 0 1) ![2, 3] (fun _ => !![1, 10; 0, 0]) 0 0 =
      ![30, 2] := by
  funext i
  fin_cases i <;> norm_num [absorb]

/-- Only the first matrix changes, and it does change. -/
theorem absorb_example_ne :
    absorb (w := fun _ => 2) (Equiv.swap 0 1) ![2, 3] (fun _ => !![1, 10; 0, 0]) 0 ≠
      absorb (w := fun _ => 2) (Equiv.swap 0 1) ![2, 3] (fun _ => !![1, 10; 0, 0]) 1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  norm_num [absorb] at this

/-- `max 0 x - 2 max 0 y` at `(3, 1)` is `1`. -/
theorem hingeSum_example :
    hingeSum ![1, -2] ![LinearMap.fst ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ] (3, 1) = 1 := by
  norm_num [hingeSum]

/-- At `(-3, 1)` it is not `-5`, because the first hinge is off. -/
theorem hingeSum_example_ne :
    hingeSum ![1, -2] ![LinearMap.fst ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ] (-3, 1) ≠ -5 := by
  norm_num [hingeSum]

/-! ## Witnesses for the hypotheses of the compared theorems

Each theorem below lists every variable and hypothesis of one compared theorem, in order. The first
layer is the one with slopes `0, 1, …, 5` and signs `(+, +, -, -, +, +)` wherever a theorem takes
slopes and signs of six neurons. The example for `arbitrary_first_layer` has the zero matrix as its
first layer. -/

private theorem slopes_strictMono (n : ℕ) : StrictMono fun i : Fin n => ((i : ℕ) : ℝ) :=
  fun _ _ h => Nat.cast_lt.2 h

private theorem signs_six : ∀ i : Fin 6, (![1, 1, -1, -1, 1, 1] : Fin 6 → ℝ) i = 1 ∨
    (![1, 1, -1, -1, 1, 1] : Fin 6 → ℝ) i = -1 := by
  intro i
  fin_cases i <;> simp

set_option linter.unusedVariables false in
/-- The hypotheses of `planar_sector_saturation` hold for widths `(6, 4, 2)`. -/
theorem planar_sector_saturation_nonvacuous :
    ∃ (w : ℕ → ℕ) (d : ℕ) (hd : 1 ≤ d) (hw : ∀ j, j ≤ d → 0 < w j) (t s : Fin (w 0) → ℝ)
      (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1), True :=
  ⟨fun j => if j = 0 then 6 else if j = 1 then 4 else 2, 2, by omega,
    fun j _ => by dsimp only; split_ifs <;> omega, fun i => ((i : ℕ) : ℝ),
    ![1, 1, -1, -1, 1, 1], slopes_strictMono 6, signs_six, trivial⟩

set_option linter.unusedVariables false in
/-- The hypotheses of `widths_only_classification` hold for widths `(6, 4, 2)`. -/
theorem widths_only_classification_nonvacuous :
    ∃ (w : ℕ → ℕ) (d : ℕ) (hd : 1 ≤ d) (hw : ∀ j, j ≤ d → 0 < w j), True :=
  ⟨fun j => if j = 0 then 6 else if j = 1 then 4 else 2, 2, by omega,
    fun j _ => by dsimp only; split_ifs <;> omega, trivial⟩

set_option linter.unusedVariables false in
/-- The hypotheses of `marks_and_gaps` hold for `(+, +, -, -, +, +)`. -/
theorem marks_and_gaps_nonvacuous :
    ∃ (n : ℕ) (hn : 0 < n) (s : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1), True :=
  ⟨6, by omega, ![1, 1, -1, -1, 1, 1], signs_six, trivial⟩

set_option linter.unusedVariables false in
/-- The hypotheses of `single_matrix_tying` hold for width `6`. -/
theorem single_matrix_tying_nonvacuous :
    ∃ (n : ℕ) (hn : 0 < n) (t s : Fin n → ℝ) (ht : StrictMono t)
      (hs : ∀ i, s i = 1 ∨ s i = -1), True :=
  ⟨6, by omega, fun i => ((i : ℕ) : ℝ),
    ![1, 1, -1, -1, 1, 1], slopes_strictMono 6, signs_six, trivial⟩

set_option linter.unusedVariables false in
/-- The hypotheses of `recurrent_tying_free_last_width` hold for `n = 6`, `k = 5`, `m = 3`. -/
theorem recurrent_tying_free_last_width_nonvacuous :
    ∃ (n k m : ℕ) (hn : 0 < n) (hk : 4 ≤ k) (hm : 2 ≤ m) (t s : Fin n → ℝ) (ht : StrictMono t)
      (hs : ∀ i, s i = 1 ∨ s i = -1), True :=
  ⟨6, 5, 3, by omega, by omega, by omega, fun i => ((i : ℕ) : ℝ),
    ![1, 1, -1, -1, 1, 1], slopes_strictMono 6, signs_six, trivial⟩

set_option linter.unusedVariables false in
/-- The hypotheses of `rank_one_barrier` hold for widths `(6, 4, 2)` and the second matrix. -/
theorem rank_one_barrier_nonvacuous :
    ∃ (w : ℕ → ℕ) (d : ℕ) (hd : 1 ≤ d) (hw : ∀ j, j ≤ d → 0 < w j) (t s : Fin (w 0) → ℝ)
      (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1)
      (W : Weights w) (c : Fin (w d) → ℝ) (j : ℕ) (hj : j < d), True :=
  ⟨fun j => if j = 0 then 6 else if j = 1 then 4 else 2, 2, by omega,
    fun j _ => by dsimp only; split_ifs <;> omega, fun i => ((i : ℕ) : ℝ),
    ![1, 1, -1, -1, 1, 1], slopes_strictMono 6, signs_six,
    fun _ => 0, fun _ => 0, 1, by omega, trivial⟩

set_option linter.unusedVariables false in
/-- The hypotheses of `last_width_one` hold for widths `(6, 4, 1)`. -/
theorem last_width_one_nonvacuous :
    ∃ (w : ℕ → ℕ) (e : ℕ) (hw : ∀ j, j ≤ e + 1 → 0 < w j) (t s : Fin (w 0) → ℝ)
      (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1)
      (h1 : w (e + 1) = 1), True :=
  ⟨fun j => if j = 0 then 6 else if j = 1 then 4 else 1, 1,
    fun j _ => by dsimp only; split_ifs <;> omega, fun i => ((i : ℕ) : ℝ),
    ![1, 1, -1, -1, 1, 1], slopes_strictMono 6, signs_six, rfl, trivial⟩

set_option linter.unusedVariables false in
/-- The hypotheses of `intermediate_width_one` hold for widths `(6, 4, 1, 2)`. -/
theorem intermediate_width_one_nonvacuous :
    ∃ (w : ℕ → ℕ) (d q : ℕ) (hq : q + 1 < d) (hw : ∀ j, j ≤ d → 0 < w j)
      (t s : Fin (w 0) → ℝ)
      (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1)
      (h1 : w (q + 1) = 1), True :=
  ⟨fun j => if j = 0 then 6 else if j = 1 then 4 else if j = 2 then 1 else 2, 3, 1, by omega,
    fun j _ => by dsimp only; split_ifs <;> omega, fun i => ((i : ℕ) : ℝ),
    ![1, 1, -1, -1, 1, 1], slopes_strictMono 6, signs_six, rfl, trivial⟩

set_option linter.unusedVariables false in
/-- The hypotheses of `intermediate_width_two` hold for widths `(6, 4, 2, 2)`. -/
theorem intermediate_width_two_nonvacuous :
    ∃ (w : ℕ → ℕ) (d q : ℕ) (hq : q + 1 < d) (hw : ∀ j, j ≤ d → 0 < w j)
      (t s : Fin (w 0) → ℝ)
      (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1)
      (h2 : w (q + 1) = 2), True :=
  ⟨fun j => if j = 0 then 6 else if j = 1 then 4 else if j = 2 then 2 else 2, 3, 1, by omega,
    fun j _ => by dsimp only; split_ifs <;> omega, fun i => ((i : ℕ) : ℝ),
    ![1, 1, -1, -1, 1, 1], slopes_strictMono 6, signs_six, rfl, trivial⟩

set_option linter.unusedVariables false in
/-- The hypotheses of `intermediate_width_three` hold for widths `(6, 4, 3, 2)`. -/
theorem intermediate_width_three_nonvacuous :
    ∃ (w : ℕ → ℕ) (d q : ℕ) (hq : q + 1 < d) (hw : ∀ j, j ≤ d → 0 < w j)
      (t s : Fin (w 0) → ℝ)
      (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1)
      (h3 : w (q + 1) = 3), True :=
  ⟨fun j => if j = 0 then 6 else if j = 1 then 4 else if j = 2 then 3 else 2, 3, 1, by omega,
    fun j _ => by dsimp only; split_ifs <;> omega, fun i => ((i : ℕ) : ℝ),
    ![1, 1, -1, -1, 1, 1], slopes_strictMono 6, signs_six, rfl, trivial⟩

set_option linter.unusedVariables false in
/-- The hypotheses of `convexity_barrier` hold for three hinges on the arc `[0, 1]`. -/
theorem convexity_barrier_nonvacuous :
    ∃ (m : ℕ) (hm : 1 ≤ m) (hm3 : m ≤ 3) (α β : ℝ) (hαβ : α < β) (hβ : β < α + Real.pi)
      (l : Fin m → (ℝ × ℝ) →ₗ[ℝ] ℝ) (u : Fin m → ℝ), True :=
  ⟨3, by omega, le_rfl, 0, 1, one_pos, by linarith [Real.two_le_pi], fun _ => 0,
    fun _ => 0, trivial⟩

set_option linter.unusedVariables false in
/-- The hypotheses of `alternation_with_four_hinges` hold for `m = 5` on the arc `[0, 1]`. -/
theorem alternation_with_four_hinges_nonvacuous :
    ∃ (m : ℕ) (hm : 4 ≤ m) (α β : ℝ) (hαβ : α < β) (hβ : β < α + Real.pi), True :=
  ⟨5, by omega, 0, 1, one_pos, by linarith [Real.two_le_pi], trivial⟩

set_option linter.unusedVariables false in
/-- The hypothesis of `canonical_first_layer` holds for the rows `(1, 0)` and `(0, 1)`. -/
theorem canonical_first_layer_nonvacuous :
    ∃ (w : ℕ → ℕ) (A : Matrix (Fin (w 0)) (Fin 2) ℝ) (hA : NonParallel A), True :=
  ⟨fun _ => 2, !![1, 0; 0, 1], nonParallel_identity, trivial⟩

set_option linter.unusedVariables false in
/-- The hypotheses of `arbitrary_first_layer` hold for widths `(6, 4, 2)`. -/
theorem arbitrary_first_layer_nonvacuous :
    ∃ (w : ℕ → ℕ) (d : ℕ) (hd : 1 ≤ d) (hw : ∀ j, j ≤ d → 0 < w j)
      (A : Matrix (Fin (w 0)) (Fin 2) ℝ) (W : Weights w) (c : Fin (w d) → ℝ), True :=
  ⟨fun j => if j = 0 then 6 else if j = 1 then 4 else 2, 2, by omega,
    fun j _ => by dsimp only; split_ifs <;> omega, 0, fun _ => 0, fun _ => 0, trivial⟩

set_option linter.unusedVariables false in
/-- The hypotheses of `depth_one_sectors` hold for six neurons and readout `(1, …, 1)`. -/
theorem depth_one_sectors_nonvacuous :
    ∃ (n : ℕ) (hn : 0 < n) (t s c : Fin n → ℝ) (ht : StrictMono t)
      (hs : ∀ i, s i = 1 ∨ s i = -1) (hc : ∀ i, c i ≠ 0), True :=
  ⟨6, by omega, fun i => ((i : ℕ) : ℝ), ![1, 1, -1, -1, 1, 1], fun _ => 1, slopes_strictMono 6,
    signs_six, fun _ => one_ne_zero, trivial⟩

set_option linter.unusedVariables false in
/-- The variables of `network_regularity` exist: it has no hypotheses. -/
theorem network_regularity_nonvacuous :
    ∃ (w : ℕ → ℕ) (A : Matrix (Fin (w 0)) (Fin 2) ℝ) (t s : Fin (w 0) → ℝ) (W : Weights w)
      (d : ℕ) (c : Fin (w d) → ℝ), True :=
  ⟨fun _ => 1, 0, fun _ => 0, fun _ => 1, fun _ => 0, 1, fun _ => 0, trivial⟩

set_option linter.unusedVariables false in
/-- The hypotheses of `sectors_eq_maximal_arcs` hold for `max 0 y`, which has two break points. -/
theorem sectors_eq_maximal_arcs_nonvacuous :
    ∃ (f : ℝ × ℝ → ℝ) (hf : Continuous f) (hfin : (breakPoints f).Finite), True :=
  ⟨fun z => 1 * max 0 z.2, by fun_prop, by rw [breakPoints_hinge one_ne_zero]; exact Set.toFinite _,
    trivial⟩

/-! ### Conditions inside the conclusions

The main theorem and the narrow-width theorems have further conditions inside their conclusions.
These examples meet them together. -/

/-- Condition (W) of the classification holds for widths `(6, 4, 2)` and signs
`(+, +, -, -, +, +)`. -/
theorem criterion_nonvacuous :
    ∃ (w : ℕ → ℕ) (h0 : 0 < w 0) (s : Fin (w 0) → ℝ), Qualifies h0 s ∧
      (∀ i, 1 ≤ i → i < 2 → 4 ≤ w i) ∧ 2 ≤ w 2 :=
  ⟨fun j => if j = 0 then 6 else if j = 1 then 4 else 2, by norm_num, ![1, 1, -1, -1, 1, 1],
    qualifies_example, fun i h h' => by
      rw [show i = 1 by omega]; norm_num, by norm_num⟩

/-- The conditions for last width one hold for widths `(6, 4, 1)`. -/
theorem last_width_one_conditions_nonvacuous :
    ∃ (w : ℕ → ℕ) (h0 : 0 < w 0) (s : Fin (w 0) → ℝ), Qualifies h0 s ∧
      (∀ i, 1 ≤ i → i < 2 → 4 ≤ w i) ∧ w 2 = 1 :=
  ⟨fun j => if j = 0 then 6 else if j = 1 then 4 else 1, by norm_num, ![1, 1, -1, -1, 1, 1],
    qualifies_example, fun i h h' => by
      rw [show i = 1 by omega]; norm_num, by norm_num⟩

/-- The conditions for an intermediate width `k` hold for widths `(6, 4, k, 2)`. The theorems use
`k = 1, 2, 3`. -/
theorem intermediate_width_conditions_nonvacuous (k : ℕ) :
    ∃ (w : ℕ → ℕ) (h0 : 0 < w 0) (s : Fin (w 0) → ℝ), Qualifies h0 s ∧
      (∀ i, 1 ≤ i → i < 3 → i ≠ 2 → 4 ≤ w i) ∧ 2 ≤ w 3 ∧ w 2 = k :=
  ⟨fun j => if j = 0 then 6 else if j = 1 then 4 else if j = 2 then k else 2, by norm_num,
    ![1, 1, -1, -1, 1, 1], qualifies_example, fun i h h' h2 => by
      rw [show i = 1 by omega]; norm_num, by norm_num, by norm_num⟩

/-- Rank conditions of `arbitrary_first_layer`, rank at most one: a zero first layer has rank `0`,
and its rows are not non-parallel. -/
theorem rank_le_one_conditions_nonvacuous :
    ∃ A : Matrix (Fin 1) (Fin 2) ℝ, A.rank ≤ 1 ∧ ¬ NonParallel A :=
  ⟨0, by simp, not_nonParallel_zero⟩

/-- Rank conditions of `arbitrary_first_layer`, rank two: the rows `(1, 0)`, `(0, 1)`, `(0, -1)`
span the plane, and two of them are antiparallel. -/
theorem rank_two_conditions_nonvacuous :
    ∃ A : Matrix (Fin 3) (Fin 2) ℝ, A.rank = 2 ∧ ¬ NonParallel A := by
  refine ⟨!![1, 0; 0, 1; 0, -1], ?_, fun h => h.2 1 2 (by decide) (by simp)⟩
  refine le_antisymm (by simpa using Matrix.rank_le_width !![(1 : ℝ), 0; 0, 1; 0, -1]) ?_
  have h : (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) *
      (!![1, 0; 0, 1; 0, -1] : Matrix (Fin 3) (Fin 2) ℝ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have := Matrix.rank_mul_le_right (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ)
    (!![1, 0; 0, 1; 0, -1] : Matrix (Fin 3) (Fin 2) ℝ)
  rw [h, Matrix.rank_one] at this
  simpa using this

/-- The partition condition of `convexity_barrier` holds for the form `y` on the arc of angles
`[0, 1]`, cut into the arc itself. -/
theorem convexity_barrier_partition_nonvacuous :
    ∃ θ : Fin 2 → ℝ, StrictMono θ ∧ θ 0 = 0 ∧ θ (Fin.last 1) = 1 ∧
      ∀ (a : Fin 1), ∀ φ ∈ Set.Icc (θ a.castSucc) (θ a.succ),
        0 ≤ LinearMap.snd ℝ ℝ ℝ (direction φ) := by
  refine ⟨![0, 1], ?_, rfl, rfl, fun a φ hφ => ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  · fin_cases a
    exact Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (le_trans hφ.2 (by
      change (1 : ℝ) ≤ Real.pi
      linarith [Real.two_le_pi]))

end PlanarReluRobustTiedSectorSaturation.Sanity
