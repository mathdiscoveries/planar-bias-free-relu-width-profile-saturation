/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.LayerStep
public import PlanarReluRobustTiedSectorSaturation.WidthThreeBound

/-!
# Alternating breakpoint cycles and inductive propagation (Proposition 5.1, Lemma 4.3(3))

Encodes the inductive uniform-margin invariant `P(j)` of Section 5.1 as `AltCycle` via a strictly
increasing periodic sequence of angles `φ : ℕ → ℝ`, proves:
- `altCycle_firstLayer`: base case at layer `1` for any qualifying first layer;
- `altCycle_step`: inductive step for any intermediate layer of width `m ≥ 4` (even or odd);
- `altCycle_prefix`: full prefix propagation through layers `2, …, e + 1` (Proposition 5.1);
- `altCycle_readout_lower`: readout non-merging for perturbed `c ≈ v` (used in Theorem 1(III.1–2));
- `altCycle_final_lower`: full non-merging with a rank-two final layer of width `m ≥ 2`
  (Lemma 4.3(3)).
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped BigOperators Topology
open Set

/-! ## Positive homogeneity for vector-valued maps and linear agreement on arcs -/

/-- Positive homogeneity of degree `1` for a vector-valued map `ℝ² → ℝⁿ`. -/
def PosHomogVec {n : ℕ} (h : ℝ × ℝ → Fin n → ℝ) : Prop :=
  ∀ (r : ℝ) (z : ℝ × ℝ), 0 ≤ r → h (r • z) = r • h z

theorem posHomogVec_firstLayer {n : ℕ} (t s : Fin n → ℝ) : PosHomogVec (firstLayer t s) :=
  fun _ _ hr => firstLayer_homog t s hr _

theorem posHomogVec_layer {m n : ℕ} {h : ℝ × ℝ → Fin n → ℝ} (hh : PosHomogVec h)
    (M : Matrix (Fin m) (Fin n) ℝ) : PosHomogVec (fun z => layer M (h z)) :=
  fun r z hr => by
    change layer M (h (r • z)) = r • layer M (h z)
    rw [hh r z hr, layer_homog M hr]

theorem posHomogVec_hiddenLayer (w : ℕ → ℕ) (W : Weights w) (t s : Fin (w 0) → ℝ) (j : ℕ) :
    PosHomogVec (fun z => hiddenLayer w W (firstLayer t s z) j) :=
  fun r z hr => by
    change hiddenLayer w W (firstLayer t s (r • z)) j = r • hiddenLayer w W (firstLayer t s z) j
    rw [firstLayer_homog t s hr, hiddenLayer_homog w W j hr]

theorem affOn_chord_eval {n : ℕ} {h : ℝ × ℝ → Fin n → ℝ} {p q : ℝ × ℝ}
    (haff : AffOn (fun lam => h (chord p q lam)) 0 1) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    h (chord p q lam) = (1 - lam) • h p + lam • h q := by
  obtain ⟨P, Q, hPQ⟩ := haff
  have h0 : h p = P := by simpa [chord] using hPQ 0 ⟨le_rfl, zero_le_one⟩
  have h1 : h q = P + Q := by simpa [chord] using hPQ 1 ⟨zero_le_one, le_rfl⟩
  have he : h (chord p q lam) = P + lam • Q := hPQ lam hlam
  rw [he]
  ext i
  have h0i := congrFun h0 i
  have h1i := congrFun h1 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0i h1i ⊢
  rw [h0i, h1i]; ring

/-- A positively homogeneous map that is affine on a chord is linear on the arc over it; used on
both sides of a point of a cycle. -/
theorem eq_linOfValues_on_openArc {n : ℕ} {h : ℝ × ℝ → Fin n → ℝ} (hh : PosHomogVec h)
    {p q : ℝ × ℝ} (hpq : 0 < det2 p q)
    (haff : AffOn (fun lam => h (chord p q lam)) 0 1) {z : ℝ × ℝ} (hz : z ∈ openArc p q) (i : Fin n) :
    h z i = linOfValues p q (h p i) (h q i) z := by
  let lam := chordParam p q z
  have hlam : lam ∈ Ioo (0 : ℝ) 1 := chordParam_mem_Ioo hz.2
  have hproj : chordProj p q lam = z := chordProj_chordParam hpq hz
  have hnorm : 0 < euclidNorm (chord p q lam) := euclidNorm_chord_pos hpq lam
  have hz_eq : z = (euclidNorm (chord p q lam))⁻¹ • chord p q lam := hproj.symm
  conv_lhs => rw [hz_eq]
  rw [hh _ _ (inv_nonneg.2 hnorm.le), Pi.smul_apply, smul_eq_mul,
    affOn_chord_eval haff ⟨hlam.1.le, hlam.2.le⟩]
  conv_rhs => rw [hz_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, chord, map_smul, map_add,
    linOfValues_left hpq.ne', linOfValues_right hpq.ne']

/-- Gives the angle of a knot that was found on a chord. -/
theorem chord_param_to_angle {α β : ℝ} (hαβ : α < β) (hβ : β < α + Real.pi)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ ψ ∈ Ioo α β, ∃ c : ℝ, 0 < c ∧
      direction ψ = c • chord (direction α) (direction β) lam ∧ arcParam α β ψ = lam := by
  have hcont : ContinuousOn (arcParam α β) (Icc α β) := by
    unfold arcParam
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun φ hφ =>
      (arcParam_denom_pos hαβ hβ hφ).ne'
  have hivt := intermediate_value_Icc hαβ.le hcont
  rw [arcParam_left hαβ hβ, arcParam_right hαβ hβ] at hivt
  obtain ⟨ψ, hψIcc, hψeq⟩ := hivt ⟨hlam.1.le, hlam.2.le⟩
  have hψoo : ψ ∈ Ioo α β := by
    refine ⟨lt_of_le_of_ne hψIcc.1 fun h => ?_, lt_of_le_of_ne hψIcc.2 fun h => ?_⟩
    · rw [← h, arcParam_left hαβ hβ] at hψeq; linarith [hlam.1]
    · rw [h, arcParam_right hαβ hβ] at hψeq; linarith [hlam.2]
  obtain ⟨c, hc, hdir⟩ := direction_eq_scale_chord hαβ hβ hψIcc
  rw [hψeq] at hdir
  exact ⟨ψ, hψoo, c, hc, hdir, hψeq⟩

/-- Periodicity of `direction ∘ φ` when `φ (k + M) = φ k + 2 π`. -/
theorem direction_period {φ : ℕ → ℝ} {M : ℕ} (hper : ∀ k, φ (k + M) = φ k + 2 * Real.pi) (k : ℕ) :
    direction (φ (k + M)) = direction (φ k) := by
  rw [hper k, direction_add_two_pi]

theorem direction_period_mul {φ : ℕ → ℝ} {M : ℕ} (hper : ∀ k, φ (k + M) = φ k + 2 * Real.pi)
    (k q : ℕ) : direction (φ (k + q * M)) = direction (φ k) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show k + (q + 1) * M = (k + q * M) + M by ring, direction_period hper, ih]

/-- The points of one period of a cycle are distinct, so they can be counted. -/
theorem direction_injOn_of_period {φ : ℕ → ℝ} {M : ℕ} (hmono : StrictMono φ)
    (hper : ∀ k, φ (k + M) = φ k + 2 * Real.pi) :
    InjOn (fun k => direction (φ k)) (Finset.range M : Set ℕ) := by
  intro j hj k hk heq
  simp only [Finset.coe_range, mem_Iio] at hj hk
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exfalso
    have h1 : φ j < φ k := hmono hlt
    have h2 : φ k < φ (j + M) := hmono (by omega)
    rw [hper j] at h2
    have := direction_inj_of_sub_lt_two_pi h1.le (by linarith) heq
    linarith
  · rfl
  · exfalso
    have h1 : φ k < φ j := hmono hgt
    have h2 : φ j < φ (k + M) := hmono (by omega)
    rw [hper k] at h2
    have := direction_inj_of_sub_lt_two_pi h1.le (by linarith) heq.symm
    linarith

/-- No point of a cycle lies inside one of its arcs, so vertices and inner break points are counted
separately. -/
theorem direction_not_mem_openArc {φ : ℕ → ℝ} {M : ℕ} (hM : 2 ≤ M) (hmono : StrictMono φ)
    (hper : ∀ k, φ (k + M) = φ k + 2 * Real.pi)
    (hgap : ∀ k, φ (k + 1) - φ k < Real.pi) (j k : ℕ) :
    direction (φ j) ∉ openArc (direction (φ k)) (direction (φ (k + 1))) := by
  intro harc
  have h1 : 0 < Real.sin (φ j - φ k) := by simpa [det2_direction] using harc.2.1
  have h2 : 0 < Real.sin (φ (k + 1) - φ j) := by simpa [det2_direction] using harc.2.2
  -- Shift j by a multiple of M so φ j' ∈ [φ k, φ (k + M))
  have hphi_mul : ∀ a q : ℕ, φ (a + q * M) = φ a + (q : ℝ) * (2 * Real.pi) := by
    intro a q; induction q with
    | zero => simp
    | succ q ih =>
      rw [show a + (q + 1) * M = (a + q * M) + M by ring, hper, ih, Nat.cast_add, Nat.cast_one]
      ring
  obtain ⟨α, hαIco, hαeq⟩ := exists_angle_in_Ico (φ k) (direction_mem_unitCircle (φ j))
  -- Compare α with φ (k + 1)
  have hα_sin1 : 0 < Real.sin (α - φ k) := by
    have : det2 (direction (φ k)) (direction α) = det2 (direction (φ k)) (direction (φ j)) := by
      rw [hαeq]
    rw [det2_direction, det2_direction] at this; linarith
  have hα_sin2 : 0 < Real.sin (φ (k + 1) - α) := by
    have : det2 (direction α) (direction (φ (k + 1))) = det2 (direction (φ j)) (direction (φ (k + 1))) := by
      rw [hαeq]
    rw [det2_direction, det2_direction] at this; linarith
  obtain ⟨hα_gt, hα_lt⟩ :=
    angle_mem_Ioo_of_sin_pos (hmono (Nat.lt_succ_self k)) hαIco hα_sin1 hα_sin2
  -- Now find r ∈ [k, k + M) with direction (φ r) = direction (φ j) and φ r ∈ [φ k, φ k + 2 π)
  have hex_r : ∃ r, k ≤ r ∧ r < k + M ∧ direction (φ r) = direction (φ j) := by
    let r0 := k + ((j + M - k % M) % M)
    have hr0_mod : r0 % M = j % M := by
      dsimp [r0]
      have hkm : k % M < M := Nat.mod_lt k (by omega)
      have hk := Nat.div_add_mod k M
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show k + (j + M - k % M) = j + M * (k / M + 1) by rw [Nat.mul_add, mul_one]; omega,
        Nat.add_mul_mod_self_left]
    refine ⟨r0, Nat.le_add_right _ _, by dsimp [r0]; have := Nat.mod_lt (j + M - k % M) (by omega : 0 < M); omega, ?_⟩
    have hmod_dir : ∀ a, direction (φ a) = direction (φ (a % M)) := fun a => by
      conv_lhs => rw [← Nat.mod_add_div' a M]
      exact direction_period_mul hper (a % M) (a / M)
    rw [hmod_dir r0, hmod_dir j, hr0_mod]
  obtain ⟨r, hr1, hr2, hrdir⟩ := hex_r
  have hφr_lo : φ k ≤ φ r := hmono.monotone hr1
  have hφr_hi : φ r < φ k + 2 * Real.pi := by
    have := hmono hr2; rwa [hper k] at this
  have hα_eq_r : α = φ r := by
    rcases le_total α (φ r) with hle | hle
    · exact direction_inj_of_sub_lt_two_pi hle (by linarith) (hαeq.trans hrdir.symm)
    · exact (direction_inj_of_sub_lt_two_pi hle (by linarith [hαIco.2])
        (hrdir.trans hαeq.symm)).symm
  rw [hα_eq_r] at hα_gt hα_lt
  have hkr : k < r := hmono.lt_iff_lt.1 hα_gt
  have hrk1 : r < k + 1 := hmono.lt_iff_lt.1 hα_lt
  omega

/-- The arcs of one period of a cycle are disjoint, so their break points add up. -/
theorem openArc_disjoint_of_period {φ : ℕ → ℝ} {M : ℕ} (hM : 2 ≤ M) (hmono : StrictMono φ)
    (hper : ∀ k, φ (k + M) = φ k + 2 * Real.pi) (hgap : ∀ k, φ (k + 1) - φ k < Real.pi)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < M) (hk₂ : k₂ < M) (hne : k₁ ≠ k₂) :
    Disjoint (openArc (direction (φ k₁)) (direction (φ (k₁ + 1))))
      (openArc (direction (φ k₂)) (direction (φ (k₂ + 1)))) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  -- Represent z by α ∈ [φ 0, φ 0 + 2π)
  obtain ⟨α, hαIco, hαeq⟩ := exists_angle_in_Ico (φ 0) hz1.1
  have hin : ∀ k < M, z ∈ openArc (direction (φ k)) (direction (φ (k + 1))) →
      φ k < α ∧ α < φ (k + 1) := by
    intro k hk hz
    obtain ⟨β, hβIco, hβeq⟩ := exists_angle_in_Ico (φ k) hz.1
    have hβ_sin1 : 0 < Real.sin (β - φ k) := by
      have : det2 (direction (φ k)) (direction β) = det2 (direction (φ k)) z := by rw [hβeq]
      rw [det2_direction] at this; linarith [hz.2.1]
    have hβ_sin2 : 0 < Real.sin (φ (k + 1) - β) := by
      have : det2 (direction β) (direction (φ (k + 1))) = det2 z (direction (φ (k + 1))) := by rw [hβeq]
      rw [det2_direction] at this; linarith [hz.2.2]
    obtain ⟨hβ_gt, hβ_lt⟩ :=
      angle_mem_Ioo_of_sin_pos (hmono (Nat.lt_succ_self k)) hβIco hβ_sin1 hβ_sin2
    have hβ_hi : β < φ 0 + 2 * Real.pi := by
      have : φ (k + 1) ≤ φ M := hmono.monotone (by omega)
      have hM0 : φ M = φ 0 + 2 * Real.pi := by simpa using hper 0
      linarith
    have hβ_lo : φ 0 ≤ β := (hmono.monotone (Nat.zero_le k)).trans hβ_gt.le
    have hαβ : α = β := by
      rcases le_total α β with hle | hle
      · exact direction_inj_of_sub_lt_two_pi hle (by linarith [hαIco.1]) (hαeq.trans hβeq.symm)
      · exact (direction_inj_of_sub_lt_two_pi hle (by linarith [hαIco.2]) (hβeq.trans hαeq.symm)).symm
    rw [hαβ]; exact ⟨hβ_gt, hβ_lt⟩
  have h1 := hin k₁ hk₁ hz1
  have h2 := hin k₂ hk₂ hz2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : φ (k₁ + 1) ≤ φ k₂ := hmono.monotone (by omega)
    linarith
  · have : φ (k₂ + 1) ≤ φ k₁ := hmono.monotone (by omega)
    linarith

/-! ## The `AltCycle` inductive invariant -/

/-- The inductive uniform-margin invariant `P(j)` of Proposition 5.1: a cyclic sequence of `M`
points (`M ≥ 4` even) on `S¹` such that every union of two adjacent arcs spans `< π`, `h` is
chord-affine on every arc, nonnegative and nonzero at every point, and, for `ξ > 0`,
`normCoord v (h (p k))` strictly alternates in sign with margin `≥ ξ`. The positivity of `ξ` is not
part of the structure. -/
structure AltCycle {n : ℕ} (h : ℝ × ℝ → Fin n → ℝ) (v : Fin n → ℝ) (ξ : ℝ) (M : ℕ) : Prop where
  hM : 4 ≤ M
  hM_even : Even M
  hcycle : ∃ (φ : ℕ → ℝ) (η : ℝ),
    StrictMono φ ∧
    (∀ k, φ (k + M) = φ k + 2 * Real.pi) ∧
    (∀ k, φ (k + 2) - φ k < Real.pi) ∧
    (∀ k, AffOn (fun lam => h (chord (direction (φ k)) (direction (φ (k + 1))) lam)) 0 1) ∧
    (∀ k, (∀ i, 0 ≤ h (direction (φ k)) i) ∧ h (direction (φ k)) ≠ 0) ∧
    (η = 1 ∨ η = -1) ∧
    (∀ k, ξ ≤ η * (-1 : ℝ) ^ k * normCoord v (h (direction (φ k))))

theorem AltCycle.weaken_margin {n : ℕ} {h : ℝ × ℝ → Fin n → ℝ} {v : Fin n → ℝ} {ξ ξ' : ℝ}
    {M : ℕ} (H : AltCycle h v ξ M) (hξ : ξ' ≤ ξ) : AltCycle h v ξ' M := by
  obtain ⟨hM, hMe, φ, η, h1, h2, h3, h4, h5, h6, h7⟩ := H
  exact ⟨hM, hMe, φ, η, h1, h2, h3, h4, h5, h6, fun k => hξ.trans (h7 k)⟩

/-! ## Base case: qualifying first layer (`altCycle_firstLayer`) -/

/-- Angles `φ₀ k = arctan (t (k % n)) + (k / n) * π` of the `2 n` first-layer rays. -/
noncomputable def firstRayAngle {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (k : ℕ) : ℝ :=
  Real.arctan (t ⟨k % n, Nat.mod_lt k hn⟩) + (k / n : ℕ) * Real.pi

theorem firstRayAngle_add_n {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (k : ℕ) :
    firstRayAngle hn t (k + n) = firstRayAngle hn t k + Real.pi := by
  simp only [firstRayAngle, Nat.add_div_right _ hn, Nat.add_mod_right, Nat.cast_add, Nat.cast_one]
  ring

theorem firstRayAngle_add_two_n {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (k : ℕ) :
    firstRayAngle hn t (k + 2 * n) = firstRayAngle hn t k + 2 * Real.pi := by
  rw [show k + 2 * n = (k + n) + n by omega, firstRayAngle_add_n, firstRayAngle_add_n]; ring

theorem firstRayAngle_strictMono {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ} (ht : StrictMono t) :
    StrictMono (firstRayAngle hn t) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  by_cases hmod : k % n + 1 < n
  · have hd : (k + 1) / n = k / n := by
      have := Nat.div_add_mod k n
      rw [show k + 1 = n * (k / n) + (k % n + 1) by omega, Nat.mul_add_div hn,
        Nat.div_eq_of_lt hmod, add_zero]
    have hm : (k + 1) % n = k % n + 1 := by
      have := Nat.div_add_mod k n
      rw [show k + 1 = n * (k / n) + (k % n + 1) by omega, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hmod]
    simp only [firstRayAngle, hd, hm]
    have hlt : t ⟨k % n, Nat.mod_lt k hn⟩ < t ⟨k % n + 1, hmod⟩ :=
      ht (Fin.mk_lt_mk.2 (by omega))
    linarith [Real.arctan_strictMono hlt]
  · have hmod' : k % n = n - 1 := by have := Nat.mod_lt k hn; omega
    have hd : (k + 1) / n = k / n + 1 := by
      have := Nat.div_add_mod k n
      rw [show k + 1 = n * (k / n + 1) + 0 by rw [Nat.mul_add, mul_one]; omega,
        Nat.mul_add_div hn]; simp
    have hm : (k + 1) % n = 0 := by
      have := Nat.div_add_mod k n
      rw [show k + 1 = n * (k / n + 1) + 0 by rw [Nat.mul_add, mul_one]; omega,
        Nat.mul_add_mod]; simp
    simp only [firstRayAngle, hd, hm, Nat.cast_add, Nat.cast_one]
    have h1 := Real.arctan_lt_pi_div_two (t ⟨k % n, Nat.mod_lt k hn⟩)
    have h2 := Real.neg_pi_div_two_lt_arctan (t ⟨0, hn⟩)
    linarith

theorem direction_firstRayAngle {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (k : ℕ) :
    direction (firstRayAngle hn t k) = unitRay hn t k := by
  let x := t ⟨k % n, Nat.mod_lt k hn⟩
  have hcos_nat : ∀ q : ℕ, ∀ α : ℝ, Real.cos (α + (q : ℕ) * Real.pi) = (-1 : ℝ) ^ q * Real.cos α := by
    intro q α; induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Real.cos_add_pi, ih, pow_succ]
      ring
  have hsin_nat : ∀ q : ℕ, ∀ α : ℝ, Real.sin (α + (q : ℕ) * Real.pi) = (-1 : ℝ) ^ q * Real.sin α := by
    intro q α; induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Real.sin_add_pi, ih, pow_succ]
      ring
  have hnorm : euclidNorm (ray hn t k) = Real.sqrt (1 + x ^ 2) := by
    unfold euclidNorm ray
    have hpow2 : ((-1 : ℝ) ^ (k / n)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_pow, hpow2, one_mul, x]
  rw [direction, firstRayAngle, hcos_nat, hsin_nat, Real.cos_arctan, Real.sin_arctan,
    unitRay, hnorm, ray]
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, mul_one, x]; ring
  · simp only [Prod.smul_snd, smul_eq_mul, x]; ring

/-- The base case `P(1)` of Proposition 5.1. -/
theorem altCycle_firstLayer {n : ℕ} (hn : 0 < n) {t s : Fin n → ℝ} (ht : StrictMono t)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hq : Qualifies hn s)
    {v₁ : Fin n → ℝ} (halt : Alternating hn t s v₁)
    (hv₁ : ∀ i : Fin n, 0 < (-1 : ℝ) ^ (i.1 + 1) * v₁ i) :
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧ AltCycle (firstLayer t s) v₁ ξ₁ (2 * n) := by
  have hn6 : 6 ≤ n := (marks_and_gaps n hn s hs).2.2.2.2.1 hq.2
  have hv₁_ne : ∀ i, v₁ i ≠ 0 := fun i h0 => by have := hv₁ i; rw [h0, mul_zero] at this; linarith
  obtain ⟨vmin, hvmin, hvmin_le⟩ := exists_vMin hn v₁ hv₁_ne
  obtain ⟨η, hη, hηpos⟩ := (alternating_iff_exists_eta hn t s v₁).1 halt
  have hne_ray : ∀ k, firstLayer t s (unitRay hn t k) ≠ 0 := by
    intro k h0
    have hp := hηpos k
    have hfl : firstLayer t s (ray hn t k) = 0 := by
      have hpos := euclidNorm_pos (ray_ne_zero hn t k)
      have h1 : firstLayer t s (unitRay hn t k) =
          (euclidNorm (ray hn t k))⁻¹ • firstLayer t s (ray hn t k) := by
        unfold unitRay; exact firstLayer_homog t s (inv_nonneg.2 hpos.le) _
      rw [h0] at h1
      funext i
      have := congrFun h1.symm i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_left (inv_pos.2 hpos).ne'
    have : phiFun t s v₁ (ray hn t k) = 0 := by simp [phiFun, hfl]
    rw [this, mul_zero] at hp; linarith
  have hnc_pos : ∀ k, 0 < η * (-1 : ℝ) ^ k * normCoord v₁ (firstLayer t s (unitRay hn t k)) := by
    intro k
    have hw : 0 < absVec v₁ ⬝ᵥ firstLayer t s (unitRay hn t k) :=
      absVec_dot_pos hvmin hvmin_le (fun _ => le_max_left _ _) (hne_ray k)
    have hpos_r := euclidNorm_pos (ray_ne_zero hn t k)
    have hdot : v₁ ⬝ᵥ firstLayer t s (unitRay hn t k) =
        (euclidNorm (ray hn t k))⁻¹ * phiFun t s v₁ (ray hn t k) := by
      unfold unitRay phiFun
      rw [firstLayer_homog t s (inv_nonneg.2 hpos_r.le), dotProduct_smul, smul_eq_mul, dotProduct]
    unfold normCoord
    rw [mul_div_assoc', hdot]
    refine div_pos ?_ hw
    have hrew : η * (-1 : ℝ) ^ k * ((euclidNorm (ray hn t k))⁻¹ * phiFun t s v₁ (ray hn t k)) =
        (euclidNorm (ray hn t k))⁻¹ * (η * (-1 : ℝ) ^ k * phiFun t s v₁ (ray hn t k)) := by ring
    rw [hrew]
    exact mul_pos (inv_pos.2 hpos_r) (hηpos k)
  let S : Finset ℝ := (Finset.range (2 * n)).image
    fun k => η * (-1 : ℝ) ^ k * normCoord v₁ (firstLayer t s (unitRay hn t k))
  have hSne : S.Nonempty := ⟨_, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩⟩
  let ξ₁ := S.min' hSne
  have hξ₁_pos : 0 < ξ₁ := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.1 (Finset.min'_mem S hSne)
    exact lt_of_lt_of_eq (hnc_pos k) hk
  refine ⟨ξ₁, hξ₁_pos, by omega, ⟨n, by omega⟩, firstRayAngle hn t, η,
    firstRayAngle_strictMono hn ht, firstRayAngle_add_two_n hn t, ?_, ?_, ?_, hη, ?_⟩
  · intro k
    have h1 : firstRayAngle hn t (k + 2) < firstRayAngle hn t (k + n) :=
      firstRayAngle_strictMono hn ht (by omega)
    rw [firstRayAngle_add_n] at h1; linarith
  · intro k
    simp only [direction_firstRayAngle]
    exact firstLayer_affOn_chord (by omega) ht k
  · intro k
    rw [direction_firstRayAngle]
    exact ⟨fun _ => le_max_left _ _, hne_ray k⟩
  · intro k
    rw [direction_firstRayAngle]
    have hmod_r : unitRay hn t k = unitRay hn t (k % (2 * n)) := by
      have : ∀ q a, unitRay hn t (a + 2 * n * q) = unitRay hn t a := fun q a => by
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show a + 2 * n * (q + 1) = (a + 2 * n * q) + 2 * n by ring, unitRay_add_two_n, ih]
      have hdiv := Nat.div_add_mod k (2 * n)
      conv_lhs => rw [show k = k % (2 * n) + 2 * n * (k / (2 * n)) by omega]
      exact this (k / (2 * n)) (k % (2 * n))
    have hpow_mod : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k % (2 * n)) := by
      have hdiv := Nat.div_add_mod k (2 * n)
      have hk : k = k % (2 * n) + 2 * (n * (k / (2 * n))) := by
        rw [← mul_assoc]; exact (Nat.mod_add_div k (2 * n)).symm
      have h2 : (-1 : ℝ) ^ (2 * (n * (k / (2 * n)))) = 1 := by rw [pow_mul]; norm_num
      calc (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k % (2 * n) + 2 * (n * (k / (2 * n)))) := by rw [← hk]
        _ = _ := by rw [pow_add, h2, mul_one]
    rw [hmod_r, hpow_mod]
    exact Finset.min'_le S _ (Finset.mem_image.2 ⟨k % (2 * n), Finset.mem_range.2 (Nat.mod_lt k (by omega)), rfl⟩)

/-! ## Inductive step: one intermediate layer of width `m ≥ 4` (`altCycle_step`) -/

/-- Every index is an old point or an inner knot; replaces the division bookkeeping of the step. -/
theorem index_split (m j : ℕ) : (∃ q, j = q * (m + 1)) ∨
    ∃ (q : ℕ) (i : Fin m), j = q * (m + 1) + (i.1 + 1) := by
  have h1 := Nat.mod_add_div' j (m + 1)
  have h2 : j % (m + 1) < m + 1 := Nat.mod_lt j (Nat.succ_pos m)
  rcases Nat.eq_zero_or_pos (j % (m + 1)) with h0 | h0
  · exact Or.inl ⟨j / (m + 1), by omega⟩
  · exact Or.inr ⟨j / (m + 1), ⟨j % (m + 1) - 1, by omega⟩,
      show j = j / (m + 1) * (m + 1) + (j % (m + 1) - 1 + 1) by omega⟩

/-- Whole turns do not move a direction; used to reduce every arc to one of the first period. -/
theorem direction_add_nat_two_pi (φ : ℝ) (k : ℕ) :
    direction (φ + (k : ℝ) * (2 * Real.pi)) = direction φ := by
  have h := direction_add_int_two_pi φ (k : ℤ)
  rwa [Int.cast_natCast] at h

/-- The points of the next layer: `m` new angles inserted in each arc of the old cycle, listed in
one increasing sequence. This is the counting part of the step `P(j) → P(j + 1)`. -/
theorem exists_refined_angles {m M : ℕ} (hm : 1 ≤ m) {φ : ℕ → ℝ}
    (hper : ∀ k, φ (k + M) = φ k + 2 * Real.pi) (hgap2 : ∀ k, φ (k + 2) - φ k < Real.pi)
    {Ψ : ℕ → Fin m → ℝ} (hΨ : ∀ k i, Ψ k i ∈ Ioo (φ k) (φ (k + 1)))
    (hΨm : ∀ k, StrictMono (Ψ k)) (hΨp : ∀ k i, Ψ (k + M) i = Ψ k i + 2 * Real.pi) :
    ∃ φ' : ℕ → ℝ, StrictMono φ' ∧ (∀ j, φ' (j + M * (m + 1)) = φ' j + 2 * Real.pi) ∧
      (∀ j, φ' (j + 2) - φ' j < Real.pi) ∧ (∀ q, φ' (q * (m + 1)) = φ q) ∧
      ∀ q (i : Fin m), φ' (q * (m + 1) + (i.1 + 1)) = Ψ q i := by
  let φ' : ℕ → ℝ := fun j => if h : j % (m + 1) = 0 then φ (j / (m + 1))
    else Ψ (j / (m + 1)) ⟨j % (m + 1) - 1, by
      have h2 : j % (m + 1) < m + 1 := Nat.mod_lt j (Nat.succ_pos m)
      omega⟩
  have h0 : ∀ q, φ' (q * (m + 1)) = φ q := fun q => by
    have e1 : q * (m + 1) % (m + 1) = 0 := Nat.mul_mod_left _ _
    have e2 : q * (m + 1) / (m + 1) = q := Nat.mul_div_cancel _ (Nat.succ_pos m)
    dsimp only [φ']
    rw [dif_pos e1, e2]
  have h1 : ∀ q (i : Fin m), φ' (q * (m + 1) + (i.1 + 1)) = Ψ q i := fun q i => by
    have hi := i.2
    have e1 : (q * (m + 1) + (i.1 + 1)) % (m + 1) = i.1 + 1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have e2 : (q * (m + 1) + (i.1 + 1)) / (m + 1) = q := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos m), Nat.div_eq_of_lt (by omega),
        zero_add]
    dsimp only [φ']
    rw [dif_neg (by rw [e1]; omega), e2]
    exact congrArg (Ψ q) (Fin.ext (show (q * (m + 1) + (i.1 + 1)) % (m + 1) - 1 = i.1 by
      rw [e1]; omega))
  have hmono : StrictMono φ' := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    rcases index_split m j with ⟨q, rfl⟩ | ⟨q, i, rfl⟩
    · have h := h1 q ⟨0, by omega⟩
      rw [zero_add] at h
      rw [h0, h]
      exact (hΨ q _).1
    · by_cases hi : i.1 + 1 < m
      · have h := h1 q ⟨i.1 + 1, hi⟩
        rw [h1, add_assoc, h]
        exact hΨm q (Fin.lt_def.2 (show i.1 < i.1 + 1 by omega))
      · have h2 := i.2
        have e : q * (m + 1) + (i.1 + 1) + 1 = (q + 1) * (m + 1) := by
          rw [Nat.add_mul, one_mul]; omega
        rw [h1, e, h0]
        exact (hΨ q i).2
  refine ⟨φ', hmono, fun j => ?_, fun j => ?_, h0, h1⟩
  · rcases index_split m j with ⟨q, rfl⟩ | ⟨q, i, rfl⟩
    · rw [← Nat.add_mul, h0, h0, hper]
    · rw [show q * (m + 1) + (i.1 + 1) + M * (m + 1) = (q + M) * (m + 1) + (i.1 + 1) by ring,
        h1, h1, hΨp]
  · have hq := Nat.mod_add_div' j (m + 1)
    have hr : j % (m + 1) < m + 1 := Nat.mod_lt j (Nat.succ_pos m)
    have hlo : φ (j / (m + 1)) ≤ φ' j := by
      rw [← h0]; exact hmono.monotone (by omega)
    have hhi : φ' (j + 2) ≤ φ (j / (m + 1) + 2) := by
      rw [← h0]
      exact hmono.monotone (by rw [Nat.add_mul]; omega)
    linarith [hgap2 (j / (m + 1))]

/-- The inductive step of Proposition 5.1. -/
theorem altCycle_step {n m M : ℕ} (hm : 4 ≤ m) {h : ℝ × ℝ → Fin n → ℝ} (hh : PosHomogVec h)
    {v_in : Fin n → ℝ} {v_out : Fin m → ℝ} {vmin ξ ε : ℝ}
    (hvmin : 0 < vmin) (hv_in : ∀ i, vmin ≤ |v_in i|)
    (hv_out : ∀ k : Fin m, 0 < (-1 : ℝ) ^ (k.1 + 1) * v_out k)
    (hξ : 0 < ξ) (hε : ε ≤ vmin / (4 * vL1 v_out))
    {W' : Matrix (Fin m) (Fin n) ℝ} (hW : ∀ k j, |W' k j - stepCenter v_in v_out ξ k j| < ε)
    (H : AltCycle h v_in ξ M) :
    AltCycle (fun z => layer W' (h z)) v_out (1 / (4 * (m : ℝ) ^ 2)) (M * (m + 1)) := by
  obtain ⟨hM, hMe, φ, η, hmono, hper, hgap2, haff, hpos_ne, hη, halt⟩ := H
  have hgap1 : ∀ k, φ (k + 1) - φ k < Real.pi := fun k => by
    have := hmono (show k + 1 < k + 2 by omega); linarith [hgap2 k]
  -- On each arc k < M, produce m strictly increasing interior angles ψ k r ∈ (φ k, φ (k + 1))
  -- corresponding to the m interior zeros of W' (h (chord (p k) (p (k+1)) lam))!
  have hdet_arc : ∀ k, 0 < det2 (direction (φ k)) (direction (φ (k + 1))) := fun k => by
    rw [det2_direction]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hmono (Nat.lt_succ_self k)]) (hgap1 k)
  -- Helper: on arc k, produce ordered interior parameters 0 < t_0 < ... < t_{m-1} < 1,
  -- zeros of rows of W', and margin bounds at every knot!
  have harc_knots : ∀ k : ℕ, ∃ (t : Fin m → ℝ), StrictMono t ∧ (∀ r, t r ∈ Ioo 0 1) ∧
      (∀ (i : Fin m) (lam : ℝ), lam ∈ Icc 0 1 →
        W'.mulVec ((1 - lam) • h (direction (φ k)) + lam • h (direction (φ (k + 1)))) i = 0 →
        ∃ r : Fin m, lam = t r) ∧
      (∀ r : Fin m,
        let zr := layer W' ((1 - t r) • h (direction (φ k)) + t r • h (direction (φ (k + 1))))
        zr ≠ 0 ∧ (∀ i, 0 ≤ zr i) ∧
        1 / (4 * (m : ℝ) ^ 2) ≤
          (if Even m then η * (-1 : ℝ) ^ (k * (m + 1) + (r.1 + 1))
           else -((-1 : ℝ) ^ (k * (m + 1) + (r.1 + 1)))) * normCoord v_out zr) := by
    intro k
    have hk0 := halt k
    have hk1 := halt (k + 1)
    by_cases hneg_k : η * (-1 : ℝ) ^ k = -1
    · -- Forward orientation: normCoord(p_k) ≤ -ξ and normCoord(p_{k+1}) ≥ ξ
      have hxA : normCoord v_in (h (direction (φ k))) ≤ -ξ := by rw [hneg_k] at hk0; linarith
      have hpos_k1 : η * (-1 : ℝ) ^ (k + 1) = 1 := by rw [pow_succ]; linarith
      have hxB : ξ ≤ normCoord v_in (h (direction (φ (k + 1)))) := by rw [hpos_k1] at hk1; linarith
      obtain ⟨lam, hlam_m, hlam_Ioo, hlam_z, _, hlam_val⟩ :=
        stepMargin_arc hm hvmin hv_in hv_out hξ hε hW
          (hpos_ne k).1 (hpos_ne k).2 (hpos_ne (k + 1)).1 (hpos_ne (k + 1)).2 hxA hxB
      refine ⟨lam, hlam_m, hlam_Ioo, fun i t ht hz => ⟨i, (hlam_z i t ht).1 hz⟩, fun r => ?_⟩
      refine ⟨(hlam_val r).1, (hlam_val r).2.1, ?_⟩
      have hv := (hlam_val r).2.2
      -- Compare the sign factor with (-1)^r
      have hsign_eq : (if Even m then η * (-1 : ℝ) ^ (k * (m + 1) + (r.1 + 1))
          else -((-1 : ℝ) ^ (k * (m + 1) + (r.1 + 1)))) = (-1 : ℝ) ^ r.1 := by
        split_ifs with hem
        · have hodd : Odd (m + 1) := hem.add_one
          rw [pow_add, pow_mul', hodd.neg_one_pow, ← mul_assoc, hneg_k, pow_succ]
          ring
        · have hev : Even (m + 1) := (Nat.not_even_iff_odd.1 hem).add_one
          rw [pow_add, pow_mul', hev.neg_one_pow, one_pow, one_mul, pow_succ]
          ring
      rw [hsign_eq]; exact hv
    · -- Reversed orientation: normCoord(p_k) ≥ ξ and normCoord(p_{k+1}) ≤ -ξ
      have hpos_k : η * (-1 : ℝ) ^ k = 1 := by
        rcases hη with rfl | rfl <;> rcases Nat.even_or_odd k with he | ho
        · rw [he.neg_one_pow]; norm_num
        · rw [ho.neg_one_pow] at hneg_k; norm_num at hneg_k
        · rw [he.neg_one_pow] at hneg_k; norm_num at hneg_k
        · rw [ho.neg_one_pow]; norm_num
      have hxB : ξ ≤ normCoord v_in (h (direction (φ k))) := by rw [hpos_k] at hk0; linarith
      have hneg_k1 : η * (-1 : ℝ) ^ (k + 1) = -1 := by rw [pow_succ]; linarith
      have hxA : normCoord v_in (h (direction (φ (k + 1)))) ≤ -ξ := by rw [hneg_k1] at hk1; linarith
      obtain ⟨lam, hlam_m, hlam_Ioo, hlam_z, _, hlam_val⟩ :=
        stepMargin_arc hm hvmin hv_in hv_out hξ hε hW
          (hpos_ne (k + 1)).1 (hpos_ne (k + 1)).2 (hpos_ne k).1 (hpos_ne k).2 hxA hxB
      -- Reverse order: t r = 1 - lam (m - 1 - r)
      let t : Fin m → ℝ := fun r => 1 - lam ⟨m - 1 - r.1, by omega⟩
      have ht_mono : StrictMono t := fun r₁ r₂ hlt => by
        dsimp [t]
        have := hlam_m (show (⟨m - 1 - r₂.1, by omega⟩ : Fin m) < ⟨m - 1 - r₁.1, by omega⟩ from
          Fin.lt_def.2 (show m - 1 - r₂.1 < m - 1 - r₁.1 by
            have h1 : r₁.1 < r₂.1 := hlt
            have h2 := r₂.2
            omega))
        linarith
      have ht_Ioo : ∀ r, t r ∈ Ioo 0 1 := fun r => by
        have := hlam_Ioo ⟨m - 1 - r.1, by omega⟩; dsimp [t]; exact ⟨by linarith [this.2], by linarith [this.1]⟩
      refine ⟨t, ht_mono, ht_Ioo, fun i x hx hz => ?_, fun r => ?_⟩
      · have hrev : (1 - x) • h (direction (φ k)) + x • h (direction (φ (k + 1))) =
            (1 - (1 - x)) • h (direction (φ (k + 1))) + (1 - x) • h (direction (φ k)) := by
          ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hrev] at hz
        have h1x : 1 - x = lam i := (hlam_z i (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).1 hz
        refine ⟨⟨m - 1 - i.1, by omega⟩, ?_⟩
        dsimp [t]
        have heq : (⟨m - 1 - (m - 1 - i.1), by omega⟩ : Fin m) = i :=
          Fin.ext (show m - 1 - (m - 1 - i.1) = i.1 by have := i.2; omega)
        rw [heq]; linarith
      · have hrev : (1 - t r) • h (direction (φ k)) + t r • h (direction (φ (k + 1))) =
            (1 - lam ⟨m - 1 - r.1, by omega⟩) • h (direction (φ (k + 1))) +
              lam ⟨m - 1 - r.1, by omega⟩ • h (direction (φ k)) := by
          dsimp [t]; ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        dsimp only
        rw [hrev]
        have hv := hlam_val ⟨m - 1 - r.1, by omega⟩
        refine ⟨hv.1, hv.2.1, ?_⟩
        have hsign_eq : (if Even m then η * (-1 : ℝ) ^ (k * (m + 1) + (r.1 + 1))
            else -((-1 : ℝ) ^ (k * (m + 1) + (r.1 + 1)))) = (-1 : ℝ) ^ (m - 1 - r.1) := by
          split_ifs with hem
          · have hodd : Odd (m + 1) := hem.add_one
            rw [pow_add, pow_mul', hodd.neg_one_pow, ← mul_assoc, hpos_k, one_mul]
            obtain ⟨s, hs⟩ := hem
            have hpar : (-1 : ℝ) ^ (r.1 + 1) = (-1 : ℝ) ^ (m - 1 - r.1) := by
              have h1 : (m - 1 - r.1) + (r.1 + 1) = 2 * s := by omega
              have h2 : (-1 : ℝ) ^ (m - 1 - r.1) * (-1 : ℝ) ^ (r.1 + 1) = 1 := by
                rw [← pow_add, h1, pow_mul]; norm_num
              have hsq : (-1 : ℝ) ^ (r.1 + 1) * (-1 : ℝ) ^ (r.1 + 1) = 1 := by
                rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
              linear_combination (-1 : ℝ) ^ (m - 1 - r.1) * hsq - (-1 : ℝ) ^ (r.1 + 1) * h2
            exact hpar
          · have hodd_m : Odd m := Nat.not_even_iff_odd.1 hem
            have hev : Even (m + 1) := hodd_m.add_one
            rw [pow_add, pow_mul', hev.neg_one_pow, one_pow, one_mul]
            obtain ⟨s, hs⟩ := hodd_m
            have hpar : -((-1 : ℝ) ^ (r.1 + 1)) = (-1 : ℝ) ^ (m - 1 - r.1) := by
              have h1 : (m - 1 - r.1) + (r.1 + 1) = 2 * s + 1 := by omega
              have h2 : (-1 : ℝ) ^ (m - 1 - r.1) * (-1 : ℝ) ^ (r.1 + 1) = -1 := by
                rw [← pow_add, h1, pow_succ, pow_mul]; norm_num
              have hsq : (-1 : ℝ) ^ (r.1 + 1) * (-1 : ℝ) ^ (r.1 + 1) = 1 := by
                rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
              linear_combination (-1 : ℝ) ^ (m - 1 - r.1) * hsq - (-1 : ℝ) ^ (r.1 + 1) * h2
            exact hpar
        rw [hsign_eq]; exact hv.2.2
  -- Extract interior angles ψ k r ∈ (φ k, φ (k + 1)) for k < M!
  choose tk htk_mono htk_Ioo htk_zeros htk_val using harc_knots
  have hex_ψ : ∀ (k : ℕ) (r : Fin m), ∃ ψ ∈ Ioo (φ k) (φ (k + 1)), ∃ c : ℝ, 0 < c ∧
      direction ψ = c • chord (direction (φ k)) (direction (φ (k + 1))) (tk k r) ∧
      arcParam (φ k) (φ (k + 1)) ψ = tk k r := fun k r =>
    chord_param_to_angle (hmono (Nat.lt_succ_self k)) (by linarith [hgap1 k]) (htk_Ioo k r)
  choose ψ hψ_Ioo cψ hcψ hψ_dir hψ_arc using hex_ψ
  have hψ_mono : ∀ k : ℕ, StrictMono (ψ k) := fun k r₁ r₂ hlt => by
    have hlt_t := htk_mono k hlt
    rw [← hψ_arc k r₁, ← hψ_arc k r₂] at hlt_t
    by_contra hge; push Not at hge
    have := (arcParam_strictMonoOn (hmono (Nat.lt_succ_self k)) (by linarith [hgap1 k])).monotoneOn
      ⟨(hψ_Ioo k r₂).1.le, (hψ_Ioo k r₂).2.le⟩ ⟨(hψ_Ioo k r₁).1.le, (hψ_Ioo k r₁).2.le⟩ hge
    linarith
  -- Repeat the knots of the first `M` arcs with period `M`
  have hMpos : 0 < M := by omega
  have hφ_mul : ∀ a s : ℕ, φ (a + s * M) = φ a + (s : ℝ) * (2 * Real.pi) := fun a s => by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [show a + (s + 1) * M = (a + s * M) + M by ring, hper, ih, Nat.cast_add, Nat.cast_one]
      ring
  have hφ_div : ∀ q : ℕ, φ q = φ (q % M) + (q / M : ℕ) * (2 * Real.pi) := fun q => by
    conv_lhs => rw [← Nat.mod_add_div' q M]
    exact hφ_mul (q % M) (q / M)
  have hφ_div1 : ∀ q : ℕ, φ (q + 1) = φ (q % M + 1) + (q / M : ℕ) * (2 * Real.pi) := fun q => by
    rw [← hφ_mul (q % M + 1) (q / M)]
    congr 1
    have := Nat.mod_add_div' q M
    omega
  have hdir : ∀ q : ℕ, direction (φ (q % M)) = direction (φ q) := fun q => by
    rw [hφ_div q, direction_add_nat_two_pi]
  have hdir1 : ∀ q : ℕ, direction (φ (q % M + 1)) = direction (φ (q + 1)) := fun q => by
    rw [hφ_div1 q, direction_add_nat_two_pi]
  let Ψ : ℕ → Fin m → ℝ := fun k i => ψ (k % M) i + (k / M : ℕ) * (2 * Real.pi)
  have hΨ_Ioo : ∀ k i, Ψ k i ∈ Ioo (φ k) (φ (k + 1)) := fun k i => by
    have h := hψ_Ioo (k % M) i
    rw [hφ_div k, hφ_div1 k]
    exact ⟨add_lt_add_left h.1 _, add_lt_add_left h.2 _⟩
  have hΨ_mono : ∀ k, StrictMono (Ψ k) := fun k _ _ hlt =>
    add_lt_add_left (hψ_mono (k % M) hlt) _
  have hΨ_per : ∀ k i, Ψ (k + M) i = Ψ k i + 2 * Real.pi := fun k i => by
    simp only [Ψ, Nat.add_mod_right, Nat.add_div_right _ hMpos, Nat.cast_add, Nat.cast_one]
    ring
  let T : ℕ → Fin m → ℝ := fun k => tk (k % M)
  let C : ℕ → Fin m → ℝ := fun k => cψ (k % M)
  have hC : ∀ k i, 0 < C k i := fun k i => hcψ (k % M) i
  have hT_mono : ∀ k, StrictMono (T k) := fun k => htk_mono (k % M)
  have hT_Ioo : ∀ k i, T k i ∈ Ioo (0 : ℝ) 1 := fun k i => htk_Ioo (k % M) i
  have hΨ_dir : ∀ k i, direction (Ψ k i) =
      C k i • chord (direction (φ k)) (direction (φ (k + 1))) (T k i) := fun k i => by
    have h := hψ_dir (k % M) i
    rw [hdir k, hdir1 k] at h
    exact (direction_add_nat_two_pi _ _).trans h
  have hT_zeros : ∀ (k : ℕ) (i : Fin m) (lam : ℝ), lam ∈ Icc (0 : ℝ) 1 →
      W'.mulVec ((1 - lam) • h (direction (φ k)) + lam • h (direction (φ (k + 1)))) i = 0 →
      ∃ r : Fin m, lam = T k r := fun k i lam hlam hz => by
    rw [← hdir k, ← hdir1 k] at hz
    exact htk_zeros (k % M) i lam hlam hz
  have hpow_mod : ∀ k r : ℕ,
      (-1 : ℝ) ^ (k % M * (m + 1) + r) = (-1 : ℝ) ^ (k * (m + 1) + r) := fun k r => by
    obtain ⟨s, hs⟩ := hMe
    have hk := Nat.mod_add_div' k M
    have e : k * (m + 1) + r = (k % M * (m + 1) + r) + 2 * (s * (k / M) * (m + 1)) := by
      generalize k % M = a at hk ⊢
      generalize k / M = b at hk ⊢
      rw [← hk, hs]; ring
    have h2 : (-1 : ℝ) ^ (2 * (s * (k / M) * (m + 1))) = 1 := by rw [pow_mul]; norm_num
    rw [e, pow_add _ (k % M * (m + 1) + r), h2, mul_one]
  obtain ⟨φ', hφ'_mono, hφ'_per, hφ'_gap2, hφ'0, hφ'1⟩ :=
    exists_refined_angles (by omega) hper hgap2 hΨ_Ioo hΨ_mono hΨ_per
  let η' : ℝ := if Even m then η else -1
  have hη' : η' = 1 ∨ η' = -1 := by
    dsimp only [η']
    split_ifs
    · exact hη
    · exact Or.inr rfl
  have hc0 : ∀ p q : ℝ × ℝ, chord p q 0 = p := fun p q => by simp [chord]
  have hc1 : ∀ p q : ℝ × ℝ, chord p q 1 = q := fun p q => by simp [chord]
  refine ⟨by nlinarith, hMe.mul_right _, φ', η', hφ'_mono, hφ'_per, hφ'_gap2, ?_, ?_, hη', ?_⟩
  · -- Every new arc lies in one parent arc, between consecutive knots
    intro j
    obtain ⟨q, a, b, c₁, c₂, ha0, hab, hb1, hc₁, hc₂, hp1, hp2, hno⟩ :
        ∃ (q : ℕ) (a b c₁ c₂ : ℝ), 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ 0 < c₁ ∧ 0 < c₂ ∧
          direction (φ' j) = c₁ • chord (direction (φ q)) (direction (φ (q + 1))) a ∧
          direction (φ' (j + 1)) = c₂ • chord (direction (φ q)) (direction (φ (q + 1))) b ∧
          ∀ r : Fin m, ¬ (a < T q r ∧ T q r < b) := by
      rcases index_split m j with ⟨q, rfl⟩ | ⟨q, i, rfl⟩
      · have h := hφ'1 q ⟨0, by omega⟩
        rw [zero_add] at h
        refine ⟨q, 0, T q ⟨0, by omega⟩, 1, C q ⟨0, by omega⟩, le_rfl, (hT_Ioo q _).1,
          (hT_Ioo q _).2.le, one_pos, hC q _, ?_, ?_, fun r hr => ?_⟩
        · rw [hφ'0, hc0, one_smul]
        · rw [h]; exact hΨ_dir q _
        · exact absurd (Fin.lt_def.1 ((hT_mono q).lt_iff_lt.1 hr.2)) (Nat.not_lt_zero _)
      · by_cases hi : i.1 + 1 < m
        · have h := hφ'1 q ⟨i.1 + 1, hi⟩
          refine ⟨q, T q i, T q ⟨i.1 + 1, hi⟩, C q i, C q ⟨i.1 + 1, hi⟩, (hT_Ioo q _).1.le,
            hT_mono q (Fin.lt_def.2 (show i.1 < i.1 + 1 by omega)), (hT_Ioo q _).2.le, hC q _,
            hC q _, ?_, ?_, fun r hr => ?_⟩
          · rw [hφ'1]; exact hΨ_dir q i
          · rw [add_assoc, h]; exact hΨ_dir q _
          · have h1 : i.1 < r.1 := Fin.lt_def.1 ((hT_mono q).lt_iff_lt.1 hr.1)
            have h2 : r.1 < i.1 + 1 := Fin.lt_def.1 ((hT_mono q).lt_iff_lt.1 hr.2)
            omega
        · have hi2 := i.2
          have e : q * (m + 1) + (i.1 + 1) + 1 = (q + 1) * (m + 1) := by
            rw [Nat.add_mul, one_mul]; omega
          refine ⟨q, T q i, 1, C q i, 1, (hT_Ioo q _).1.le, (hT_Ioo q _).2, le_rfl, hC q _,
            one_pos, ?_, ?_, fun r hr => ?_⟩
          · rw [hφ'1]; exact hΨ_dir q i
          · rw [e, hφ'0, hc1, one_smul]
          · have h1 : i.1 < r.1 := Fin.lt_def.1 ((hT_mono q).lt_iff_lt.1 hr.1)
            have h2 := r.2
            omega
    have haff_sub : AffOn (fun lam => h (chord (direction (φ' j)) (direction (φ' (j + 1))) lam)) 0 1 :=
      affOn_subarc_of_homog hh ha0 hab hb1 hc₁ hc₂ hp1 hp2 (haff q)
    refine haff_sub.layer W' fun i => ?_
    refine (haff_sub.dot (W' i)).signOn_of_ends zero_le_one ?_
    by_contra hneg; push Not at hneg
    -- A strict sign change gives a zero inside, hence a knot strictly between `a` and `b`
    rw [hc0, hc1] at hneg
    set v0 := W' i ⬝ᵥ h (direction (φ' j)) with hv0
    set v1 := W' i ⬝ᵥ h (direction (φ' (j + 1))) with hv1
    have hv_ne : v1 - v0 ≠ 0 := fun h0 => by
      have h1 : v1 = v0 := by linarith
      rw [h1] at hneg
      linarith [mul_self_nonneg v0]
    obtain ⟨lam₀, hlam₀, hlz⟩ : ∃ lam₀ ∈ Ioo (0 : ℝ) 1, (1 - lam₀) * v0 + lam₀ * v1 = 0 := by
      refine ⟨-v0 / (v1 - v0), ?_, by field_simp; ring⟩
      rcases mul_neg_iff.1 hneg with ⟨hp, hn⟩ | ⟨hn, hp⟩
      · exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
          (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
      · exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    have hA : 0 < (1 - lam₀) * c₁ := mul_pos (by linarith [hlam₀.2]) hc₁
    have hB : 0 < lam₀ * c₂ := mul_pos hlam₀.1 hc₂
    have hden : 0 < (1 - lam₀) * c₁ + lam₀ * c₂ := add_pos hA hB
    let mu := ((1 - lam₀) * c₁ * a + lam₀ * c₂ * b) / ((1 - lam₀) * c₁ + lam₀ * c₂)
    have hmu_gt : a < mu := by
      dsimp only [mu]; rw [lt_div_iff₀ hden]; nlinarith [mul_pos hB (sub_pos.2 hab)]
    have hmu_lt : mu < b := by
      dsimp only [mu]; rw [div_lt_iff₀ hden]; nlinarith [mul_pos hA (sub_pos.2 hab)]
    have hch_eq : chord (direction (φ' j)) (direction (φ' (j + 1))) lam₀ =
        ((1 - lam₀) * c₁ + lam₀ * c₂) • chord (direction (φ q)) (direction (φ (q + 1))) mu := by
      rw [chord, hp1, hp2, smul_smul, smul_smul]
      have h1m : 1 - mu = ((1 - lam₀) * c₁ * (1 - a) + lam₀ * c₂ * (1 - b)) /
          ((1 - lam₀) * c₁ + lam₀ * c₂) := by
        dsimp only [mu]; field_simp [hden.ne']; ring
      ext <;> simp only [chord, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, h1m] <;> dsimp only [mu] <;> field_simp [hden.ne'] <;> ring
    have hdot_zero : W' i ⬝ᵥ h (chord (direction (φ' j)) (direction (φ' (j + 1))) lam₀) = 0 := by
      rw [affOn_chord_eval haff_sub ⟨hlam₀.1.le, hlam₀.2.le⟩, dotProduct_add, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul]
      exact hlz
    rw [hch_eq, hh _ _ hden.le, dotProduct_smul, smul_eq_mul] at hdot_zero
    have hmuI : mu ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans hmu_gt.le, hmu_lt.le.trans hb1⟩
    have hdot_mu : W'.mulVec ((1 - mu) • h (direction (φ q)) + mu • h (direction (φ (q + 1)))) i
        = 0 := by
      have h0 := (mul_eq_zero.1 hdot_zero).resolve_left hden.ne'
      rw [affOn_chord_eval (haff q) hmuI] at h0
      exact h0
    obtain ⟨r, hr⟩ := hT_zeros q i mu hmuI hdot_mu
    exact hno r ⟨hr ▸ hmu_gt, hr ▸ hmu_lt⟩
  · -- Nonnegative and nonzero at every new point
    intro j
    rcases index_split m j with ⟨q, rfl⟩ | ⟨q, i, rfl⟩
    · rw [hφ'0]
      have hp := stepMargin_pointwise hm hvmin hv_in hv_out hξ hε hW (hpos_ne q).1 (hpos_ne q).2
      exact ⟨hp.2.2.1.2.1, hp.2.2.1.1⟩
    · have hv := htk_val (q % M) i
      dsimp only at hv
      rw [hdir q, hdir1 q] at hv
      rw [hφ'1, hΨ_dir q i, hh _ _ (hC q i).le, layer_homog W' (hC q i).le,
        affOn_chord_eval (haff q) ⟨(hT_Ioo q i).1.le, (hT_Ioo q i).2.le⟩]
      refine ⟨fun k => mul_nonneg (hC q i).le (hv.2.1 k), fun h0 => hv.1 ?_⟩
      exact (smul_eq_zero.1 h0).resolve_left (hC q i).ne'
  · -- Margins with alternating signs
    intro j
    rcases index_split m j with ⟨q, rfl⟩ | ⟨q, i, rfl⟩
    · rw [hφ'0]
      have hp := stepMargin_pointwise hm hvmin hv_in hv_out hξ hε hW (hpos_ne q).1 (hpos_ne q).2
      have hq_alt := halt q
      by_cases hneg_q : η * (-1 : ℝ) ^ q = -1
      · have hx : normCoord v_in (h (direction (φ q))) ≤ -ξ := by
          rw [hneg_q] at hq_alt; linarith
        have htail := (hp.2.2.2.1 hx).2
        have hsign : η' * (-1 : ℝ) ^ (q * (m + 1)) = -1 := by
          dsimp only [η']
          split_ifs with hem
          · rw [pow_mul', hem.add_one.neg_one_pow]; exact hneg_q
          · rw [pow_mul', (Nat.not_even_iff_odd.1 hem).add_one.neg_one_pow, one_pow, mul_one]
        rw [hsign]; linarith
      · have hpos_q : η * (-1 : ℝ) ^ q = 1 := by
          rcases hη with rfl | rfl <;> rcases Nat.even_or_odd q with he | ho
          · rw [he.neg_one_pow]; norm_num
          · rw [ho.neg_one_pow] at hneg_q; norm_num at hneg_q
          · rw [he.neg_one_pow] at hneg_q; norm_num at hneg_q
          · rw [ho.neg_one_pow]; norm_num
        have hx : ξ ≤ normCoord v_in (h (direction (φ q))) := by
          rw [hpos_q] at hq_alt; linarith
        have htail := (hp.2.2.2.2.1 hx).2
        have hsign : η' * (-1 : ℝ) ^ (q * (m + 1)) = (-1 : ℝ) ^ m := by
          dsimp only [η']
          split_ifs with hem
          · rw [pow_mul', hem.add_one.neg_one_pow, hpos_q, hem.neg_one_pow]
          · rw [pow_mul', (Nat.not_even_iff_odd.1 hem).add_one.neg_one_pow, one_pow, mul_one,
              (Nat.not_even_iff_odd.1 hem).neg_one_pow]
        rw [hsign]; exact htail
    · have hv := (htk_val (q % M) i).2.2
      rw [hdir q, hdir1 q, hpow_mod q (i.1 + 1)] at hv
      rw [hφ'1, hΨ_dir q i, hh _ _ (hC q i).le, layer_homog W' (hC q i).le,
        normCoord_smul _ _ (hC q i),
        affOn_chord_eval (haff q) ⟨(hT_Ioo q i).1.le, (hT_Ioo q i).2.le⟩]
      dsimp only [η']
      split_ifs at hv ⊢ with hem
      · exact hv
      · rw [neg_one_mul]; exact hv

/-! ## Non-merging lower bounds from `AltCycle` -/

/-- Readout non-merging in the proofs of Theorem 1(III.1) and (III.2). -/
theorem altCycle_readout_lower {n M : ℕ} {h : ℝ × ℝ → Fin n → ℝ} (hh : PosHomogVec h)
    {v c : Fin n → ℝ} {vmin ξ : ℝ} (hvmin : 0 < vmin) (hv : ∀ i, vmin ≤ |v i|)
    (hξ : 0 < ξ) (hc : ∀ i, |c i - v i| < ξ * vmin)
    (H : AltCycle h v ξ M) (hfin : (breakPoints fun z => ∑ i, c i * h z i).Finite) :
    M ≤ (breakPoints fun z => ∑ i, c i * h z i).ncard := by
  obtain ⟨hM, hMe, φ, η, hmono, hper, hgap2, haff, hpos_ne, hη, halt⟩ := H
  have hgap1 : ∀ k, φ (k + 1) - φ k < Real.pi := fun k => by
    have := hmono (show k + 1 < k + 2 by omega); linarith [hgap2 k]
  let f : ℝ × ℝ → ℝ := fun z => ∑ i, c i * h z i
  -- At every p_k, f (p_k) has the exact sign of η * (-1)^k!
  have hf_sign : ∀ k, 0 < η * (-1 : ℝ) ^ k * f (direction (φ k)) := by
    intro k
    have hw : 0 < absVec v ⬝ᵥ h (direction (φ k)) :=
      absVec_dot_pos hvmin hv (hpos_ne k).1 (hpos_ne k).2
    have hsum_le := mul_sum_le_absVec_dot hv (hpos_ne k).1
    have hex : ∃ i, 0 < h (direction (φ k)) i := by
      by_contra hall; push Not at hall
      apply (hpos_ne k).2; funext i; exact le_antisymm (hall i) ((hpos_ne k).1 i)
    have hdiff : |f (direction (φ k)) - v ⬝ᵥ h (direction (φ k))| < ξ * (absVec v ⬝ᵥ h (direction (φ k))) := by
      have hrew : f (direction (φ k)) - v ⬝ᵥ h (direction (φ k)) =
          ∑ i, (c i - v i) * h (direction (φ k)) i := by
        simp only [f, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
      rw [hrew]
      calc |∑ i, (c i - v i) * h (direction (φ k)) i|
          ≤ ∑ i, |(c i - v i) * h (direction (φ k)) i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |c i - v i| * h (direction (φ k)) i :=
            Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg ((hpos_ne k).1 i)]
        _ < ∑ i, (ξ * vmin) * h (direction (φ k)) i := by
            refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hc i).le ((hpos_ne k).1 i)) ?_
            obtain ⟨i₀, hi₀⟩ := hex
            exact ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_right (hc i₀) hi₀⟩
        _ = ξ * (vmin * ∑ i, h (direction (φ k)) i) := by rw [← Finset.mul_sum]; ring
        _ ≤ ξ * (absVec v ⬝ᵥ h (direction (φ k))) := mul_le_mul_of_nonneg_left hsum_le hξ.le
    have hval : ξ * (absVec v ⬝ᵥ h (direction (φ k))) ≤
        η * (-1 : ℝ) ^ k * (v ⬝ᵥ h (direction (φ k))) := by
      have hk := halt k
      unfold normCoord at hk
      rw [mul_div_assoc', le_div_iff₀ hw] at hk
      exact hk
    have hpm : |η * (-1 : ℝ) ^ k * (f (direction (φ k)) - v ⬝ᵥ h (direction (φ k)))| <
        ξ * (absVec v ⬝ᵥ h (direction (φ k))) := by
      have hηa : |η| = 1 := by rcases hη with rfl | rfl <;> norm_num
      rwa [abs_mul, abs_mul, hηa, one_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hlo := (abs_lt.1 hpm).1
    linarith
  -- Every direction (φ (k + 1)) is in breakPoints f by mem_breakPoints_of_two_cones!
  have hmem : ∀ k, direction (φ (k + 1)) ∈ breakPoints f := by
    intro k
    let q₁ := direction (φ k)
    let p := direction (φ (k + 1))
    let q₂ := direction (φ (k + 2))
    have hd1 : 0 < det2 q₁ p := by
      rw [det2_direction]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hmono (Nat.lt_succ_self k)]) (hgap1 k)
    have hd2 : 0 < det2 p q₂ := by
      rw [det2_direction]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hmono (Nat.lt_succ_self (k + 1))]) (hgap1 (k + 1))
    have hd12 : 0 < det2 q₁ q₂ := by
      rw [det2_direction]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hmono (show k < k + 2 by omega)]) (hgap2 k)
    let l₁ : (ℝ × ℝ) →ₗ[ℝ] ℝ := ∑ i, c i • linOfValues q₁ p (h q₁ i) (h p i)
    let l₂ : (ℝ × ℝ) →ₗ[ℝ] ℝ := ∑ i, c i • linOfValues p q₂ (h p i) (h q₂ i)
    have hl₁_arc : ∀ z ∈ openArc q₁ p, f z = l₁ z := fun z hz => by
      simp only [f, l₁, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (eq_linOfValues_on_openArc hh hd1 (haff k) hz i)
    have hl₂_arc : ∀ z ∈ openArc p q₂, f z = l₂ z := fun z hz => by
      simp only [f, l₂, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (eq_linOfValues_on_openArc hh hd2 (haff (k + 1)) hz i)
    have hfp1 : f p = l₁ p := by
      simp only [f, l₁, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        linOfValues_right hd1.ne']
    have hfp2 : f p = l₂ p := by
      simp only [f, l₂, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        linOfValues_left hd2.ne']
    have hl₁_q1 : l₁ q₁ = f q₁ := by
      simp only [f, l₁, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        linOfValues_left hd1.ne']
    have hl₂_q2 : l₂ q₂ = f q₂ := by
      simp only [f, l₂, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        linOfValues_right hd2.ne']
    refine mem_breakPoints_of_two_cones (direction_mem_unitCircle _) hd1 hd2 hd12 l₁ l₂
      (Filter.Eventually.of_forall hl₁_arc) (Filter.Eventually.of_forall hl₂_arc) hfp1 hfp2 ?_
    rw [hl₁_q1, hl₂_q2]
    have hs0 := hf_sign k
    have hs1 := hf_sign (k + 1)
    have hs2 := hf_sign (k + 2)
    have hpow1 : η * (-1 : ℝ) ^ (k + 1) = -(η * (-1 : ℝ) ^ k) := by rw [pow_succ]; ring
    have hpow2 : η * (-1 : ℝ) ^ (k + 2) = η * (-1 : ℝ) ^ k := by rw [pow_succ, pow_succ]; ring
    rw [hpow1] at hs1; rw [hpow2] at hs2
    by_cases hneg : η * (-1 : ℝ) ^ k = -1
    · rw [hneg] at hs0 hs1 hs2
      exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    · have hpos : η * (-1 : ℝ) ^ k = 1 := by
        rcases hη with rfl | rfl <;> rcases Nat.even_or_odd k with he | ho
        · rw [he.neg_one_pow]; norm_num
        · rw [ho.neg_one_pow] at hneg; norm_num at hneg
        · rw [he.neg_one_pow] at hneg; norm_num at hneg
        · rw [ho.neg_one_pow]; norm_num
      rw [hpos] at hs0 hs1 hs2
      exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  have hsub : (fun k => direction (φ k)) '' (Finset.range M : Set ℕ) ⊆ breakPoints f := by
    rintro _ ⟨k, hk, rfl⟩
    have hk' : k < M := Finset.mem_range.1 hk
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · have h := hmem (M - 1)
      rw [show M - 1 + 1 = 0 + M by omega, direction_period hper 0] at h
      exact h
    · have h := hmem (k - 1)
      rw [show k - 1 + 1 = k by omega] at h
      exact h
  calc M = (Finset.range M : Set ℕ).ncard := by rw [Set.ncard_coe_finset, Finset.card_range]
    _ = ((fun k => direction (φ k)) '' (Finset.range M : Set ℕ)).ncard :=
        ((Set.ncard_image_iff (Finset.finite_toSet _)).2 (direction_injOn_of_period hmono hper)).symm
    _ ≤ (breakPoints f).ncard := Set.ncard_le_ncard hsub hfin

/-- The lower bound of Lemma 4.3(3) for the whole cycle. -/
theorem altCycle_final_lower {n m M : ℕ} (hm : 2 ≤ m) {h : ℝ × ℝ → Fin n → ℝ} (hh : PosHomogVec h)
    (hcont_h : Continuous h) {v_in : Fin n → ℝ} {vmin ξ ε : ℝ}
    (hvmin : 0 < vmin) (hv_in : ∀ i, vmin ≤ |v_in i|) (hξ : 0 < ξ)
    (hε1 : ε ≤ vmin / 8) (hε2 : ε ≤ 1 / 2)
    {W_L : Matrix (Fin m) (Fin n) ℝ} (hW : ∀ k j, |W_L k j - finalCenter v_in ξ k j| < ε)
    {c : Fin m → ℝ} (hc : ∀ k, |c k - finalReadout m k| < ε)
    (H : AltCycle h v_in ξ M)
    (hfin : (breakPoints fun z => ∑ k, c k * layer W_L (h z) k).Finite) :
    (m + 1) * M ≤ (breakPoints fun z => ∑ k, c k * layer W_L (h z) k).ncard := by
  classical
  obtain ⟨hM, hMe, φ, η, hmono, hper, hgap2, haff, hpos_ne, hη, halt⟩ := H
  have hgap1 : ∀ k, φ (k + 1) - φ k < Real.pi := fun k => by
    have := hmono (show k + 1 < k + 2 by omega); linarith [hgap2 k]
  let f : ℝ × ℝ → ℝ := fun z => ∑ k, c k * layer W_L (h z) k
  have hf_hom : PosHomog f := fun r z hr => by
    simp only [f, hh r z hr, layer_homog W_L hr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  -- 1. All M old points direction (φ k) are in breakPoints f!
  have hold_mem : ∀ k, direction (φ (k + 1)) ∈ breakPoints f := by
    intro k
    let q₁ := direction (φ k)
    let p := direction (φ (k + 1))
    let q₂ := direction (φ (k + 2))
    have hd1 : 0 < det2 q₁ p := by
      rw [det2_direction]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hmono (Nat.lt_succ_self k)]) (hgap1 k)
    have hd2 : 0 < det2 p q₂ := by
      rw [det2_direction]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hmono (Nat.lt_succ_self (k + 1))]) (hgap1 (k + 1))
    have hd12 : 0 < det2 q₁ q₂ := by
      rw [det2_direction]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hmono (show k < k + 2 by omega)]) (hgap2 k)
    have hp0 := finalLayer_pointwise hm hvmin hv_in hξ hε1 hε2 hW hc (hpos_ne k).1 (hpos_ne k).2
    have hp1 := finalLayer_pointwise hm hvmin hv_in hξ hε1 hε2 hW hc (hpos_ne (k + 1)).1 (hpos_ne (k + 1)).2
    have hp2 := finalLayer_pointwise hm hvmin hv_in hξ hε1 hε2 hW hc (hpos_ne (k + 2)).1 (hpos_ne (k + 2)).2
    -- Active set S_p = {r : Fin m | 0 < W_L.mulVec (h p) r}
    let Sp : Finset (Fin m) := Finset.univ.filter fun r => 0 < W_L.mulVec (h p) r
    have hactive_ne0 : ∀ r : Fin m, W_L.mulVec (h p) r ≠ 0 ∧
        (r ∈ Sp → W_L.mulVec (h q₁) r < 0 ∧ W_L.mulVec (h q₂) r < 0) ∧
        Sp.Nonempty ∧ 0 < f p := by
      have hs0 := halt k; have hs1 := halt (k + 1); have hs2 := halt (k + 2)
      have hpow1 : η * (-1 : ℝ) ^ (k + 1) = -(η * (-1 : ℝ) ^ k) := by rw [pow_succ]; ring
      have hpow2 : η * (-1 : ℝ) ^ (k + 2) = η * (-1 : ℝ) ^ k := by rw [pow_succ, pow_succ]; ring
      rw [hpow1] at hs1; rw [hpow2] at hs2
      by_cases hneg : η * (-1 : ℝ) ^ k = -1
      · -- q₁, q₂ ≤ -ξ; p ≥ +ξ
        rw [hneg] at hs0 hs1 hs2
        have hq1_le : normCoord v_in (h q₁) ≤ -ξ := by linarith
        have hp_ge : ξ ≤ normCoord v_in (h p) := by linarith
        have hq2_le : normCoord v_in (h q₂) ≤ -ξ := by linarith
        have hA0 := hp0.2.2.2.1 hq1_le
        have hA1 := hp1.2.2.2.2 hp_ge
        have hA2 := hp2.2.2.2.1 hq2_le
        intro r
        refine ⟨?_, fun hr => ?_, ⟨⟨0, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hA1.2.1 ⟨0, by omega⟩ (show 0 + 1 < m by omega)⟩⟩, hA1.2.2.2⟩
        · by_cases hrm : r.1 + 1 < m
          · exact (hA1.2.1 r hrm).ne'
          · have : r = ⟨m - 1, by omega⟩ := Fin.ext (show r.1 = m - 1 by have := r.2; omega)
            rw [this]; exact hA1.2.2.1.ne
        · have hpos_r : 0 < W_L.mulVec (h p) r := (Finset.mem_filter.1 hr).2
          have hrm : r.1 + 1 < m := by
            by_contra hge
            have : r = ⟨m - 1, by omega⟩ := Fin.ext (show r.1 = m - 1 by have := r.2; omega)
            rw [this] at hpos_r; linarith [hA1.2.2.1]
          exact ⟨hA0.2.1 r hrm, hA2.2.1 r hrm⟩
      · -- q₁, q₂ ≥ +ξ; p ≤ -ξ
        have hpos : η * (-1 : ℝ) ^ k = 1 := by
          rcases hη with rfl | rfl <;> rcases Nat.even_or_odd k with he | ho
          · rw [he.neg_one_pow]; norm_num
          · rw [ho.neg_one_pow] at hneg; norm_num at hneg
          · rw [he.neg_one_pow] at hneg; norm_num at hneg
          · rw [ho.neg_one_pow]; norm_num
        rw [hpos] at hs0 hs1 hs2
        have hq1_ge : ξ ≤ normCoord v_in (h q₁) := by linarith
        have hp_le : normCoord v_in (h p) ≤ -ξ := by linarith
        have hq2_ge : ξ ≤ normCoord v_in (h q₂) := by linarith
        have hA0 := hp0.2.2.2.2 hq1_ge
        have hA1 := hp1.2.2.2.1 hp_le
        have hA2 := hp2.2.2.2.2 hq2_ge
        intro r
        refine ⟨?_, fun hr => ?_, ⟨⟨m - 1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hA1.2.2.1⟩⟩, hA1.2.2.2⟩
        · by_cases hrm : r.1 + 1 < m
          · exact (hA1.2.1 r hrm).ne
          · have : r = ⟨m - 1, by omega⟩ := Fin.ext (show r.1 = m - 1 by have := r.2; omega)
            rw [this]; exact hA1.2.2.1.ne'
        · have hpos_r : 0 < W_L.mulVec (h p) r := (Finset.mem_filter.1 hr).2
          have hrm : r = ⟨m - 1, by omega⟩ := by
            by_contra hne
            have hlt : r.1 + 1 < m := by
              have h1 := r.2
              have h2 : r.1 ≠ m - 1 := fun h => hne (Fin.ext h)
              omega
            linarith [hA1.2.1 r hlt]
          rw [hrm]; exact ⟨hA0.2.2.1, hA2.2.2.1⟩
    -- Build linear forms l₁, l₂ matching active rows Sp on openArc q₁ p and openArc p q₂
    let l₁ : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
      ∑ r ∈ Sp, c r • (∑ j : Fin n, W_L r j • linOfValues q₁ p (h q₁ j) (h p j))
    let l₂ : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
      ∑ r ∈ Sp, c r • (∑ j : Fin n, W_L r j • linOfValues p q₂ (h p j) (h q₂ j))
    have hcont_row : ∀ r : Fin m, Continuous fun z : ℝ × ℝ => W_L.mulVec (h z) r := fun r => by
      have : (fun z => W_L.mulVec (h z) r) = fun z => ∑ j, W_L r j * h z j := rfl
      rw [this]
      exact continuous_finset_sum _ fun j _ => continuous_const.mul ((continuous_apply j).comp hcont_h)
    have hnhds_sign : ∀ᶠ z in 𝓝 p, ∀ r : Fin m,
        layer W_L (h z) r = if r ∈ Sp then W_L.mulVec (h z) r else 0 := by
      refine Filter.eventually_all.2 fun r => ?_
      by_cases hr : r ∈ Sp
      · have hpos_r : 0 < W_L.mulVec (h p) r := (Finset.mem_filter.1 hr).2
        filter_upwards [(hcont_row r).tendsto p (Ioi_mem_nhds hpos_r)] with z hz
        have hz' : 0 < W_L.mulVec (h z) r := hz
        simp only [layer, if_pos hr, max_eq_right hz'.le]
      · have hneg_r : W_L.mulVec (h p) r < 0 := by
          have hne := (hactive_ne0 r).1
          have hnot : ¬ (0 < W_L.mulVec (h p) r) := fun hpos =>
            hr (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩)
          exact lt_of_le_of_ne (not_lt.1 hnot) hne
        filter_upwards [(hcont_row r).tendsto p (Iio_mem_nhds hneg_r)] with z hz
        have hz' : W_L.mulVec (h z) r < 0 := hz
        simp only [layer, if_neg hr, max_eq_left hz'.le]
    have hl₁_ev : ∀ᶠ z in 𝓝[unitCircle] p, z ∈ openArc q₁ p → f z = l₁ z := by
      filter_upwards [hnhds_sign.filter_mono nhdsWithin_le_nhds] with z hz harc
      have h1 : f z = ∑ r ∈ Sp, c r * W_L.mulVec (h z) r := by
        simp only [f, hz, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1]
      simp only [l₁, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun r _ => congrArg (c r * ·) ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ => congrArg (W_L r j * ·) (eq_linOfValues_on_openArc hh hd1 (haff k) harc j)
    have hl₂_ev : ∀ᶠ z in 𝓝[unitCircle] p, z ∈ openArc p q₂ → f z = l₂ z := by
      filter_upwards [hnhds_sign.filter_mono nhdsWithin_le_nhds] with z hz harc
      have h1 : f z = ∑ r ∈ Sp, c r * W_L.mulVec (h z) r := by
        simp only [f, hz, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1]
      simp only [l₂, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun r _ => congrArg (c r * ·) ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ => congrArg (W_L r j * ·) (eq_linOfValues_on_openArc hh hd2 (haff (k + 1)) harc j)
    have hfp1 : f p = l₁ p := by
      have hp_eq := hnhds_sign.self_of_nhds
      have h1 : f p = ∑ r ∈ Sp, c r * W_L.mulVec (h p) r := by
        simp only [f, hp_eq, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1]
      simp only [l₁, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        linOfValues_right hd1.ne', Matrix.mulVec, dotProduct]
    have hfp2 : f p = l₂ p := by
      have hp_eq := hnhds_sign.self_of_nhds
      have h1 : f p = ∑ r ∈ Sp, c r * W_L.mulVec (h p) r := by
        simp only [f, hp_eq, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1]
      simp only [l₂, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        linOfValues_left hd2.ne', Matrix.mulVec, dotProduct]
    have hl₁_q1 : l₁ q₁ < 0 := by
      simp only [l₁, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        linOfValues_left hd1.ne']
      exact Finset.sum_neg (fun r hr => mul_neg_of_pos_of_neg (by linarith [hp1.2.1 r])
        ((hactive_ne0 r).2.1 hr).1) (hactive_ne0 ⟨0, by omega⟩).2.2.1
    have hl₂_q2 : l₂ q₂ < 0 := by
      simp only [l₂, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        linOfValues_right hd2.ne']
      exact Finset.sum_neg (fun r hr => mul_neg_of_pos_of_neg (by linarith [hp1.2.1 r])
        ((hactive_ne0 r).2.1 hr).2) (hactive_ne0 ⟨0, by omega⟩).2.2.1
    exact mem_breakPoints_of_two_cones (direction_mem_unitCircle _) hd1 hd2 hd12 l₁ l₂
      hl₁_ev hl₂_ev hfp1 hfp2 (Or.inl ⟨(hactive_ne0 ⟨0, by omega⟩).2.2.2, hl₁_q1, hl₂_q2⟩)
  -- 2. On each arc k < M, find m distinct interior break points in breakPoints f ∩ openArc (p k) (p (k+1))
  have hint_card : ∀ k < M, m ≤ (breakPoints f ∩ openArc (direction (φ k)) (direction (φ (k + 1)))).ncard := by
    intro k _
    have hdet : 0 < det2 (direction (φ k)) (direction (φ (k + 1))) := by
      rw [det2_direction]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hmono (Nat.lt_succ_self k)]) (hgap1 k)
    have hbrk_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
        (f ∘ chord (direction (φ k)) (direction (φ (k + 1)))) t =
          ∑ r : Fin m, c r * layer W_L ((1 - t) • h (direction (φ k)) + t • h (direction (φ (k + 1)))) r := by
      intro t ht; simp only [Function.comp_apply, f, affOn_chord_eval (haff k) ⟨ht.1.le, ht.2.le⟩]
    have hhs : ∀ {zA zB : Fin n → ℝ}, (∀ i, 0 ≤ zA i) → zA ≠ 0 → (∀ i, 0 ≤ zB i) → zB ≠ 0 →
        normCoord v_in zA ≤ -ξ → ξ ≤ normCoord v_in zB →
        ∃ S_int : Finset ℝ, S_int.card = m ∧ (∀ t ∈ S_int, t ∈ brk (fun t => ∑ r, c r * layer W_L ((1 - t) • zA + t • zB) r) 0 1) := by
      intro zA zB hzA hneA hzB hneB hxA hxB
      obtain ⟨lam, hlam_m, _, hlam_b⟩ := finalLayer_arc_breaks hm hvmin hv_in hξ hε1 hε2 hW hc hzA hneA hzB hneB hxA hxB
      refine ⟨Finset.univ.image lam, ?_, fun t ht => ?_⟩
      · rw [Finset.card_image_of_injective _ hlam_m.injective, Finset.card_univ, Fintype.card_fin]
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 ht; exact hlam_b r
    -- Handle both orientations of arc k
    have hex_brk : ∃ S_int : Finset ℝ, S_int.card = m ∧
        (∀ t ∈ S_int, t ∈ brk (f ∘ chord (direction (φ k)) (direction (φ (k + 1)))) 0 1) := by
      have hk0 := halt k; have hk1 := halt (k + 1)
      by_cases hneg : η * (-1 : ℝ) ^ k = -1
      · have hxA : normCoord v_in (h (direction (φ k))) ≤ -ξ := by rw [hneg] at hk0; linarith
        have hxB : ξ ≤ normCoord v_in (h (direction (φ (k + 1)))) := by
          have h1 : η * (-1 : ℝ) ^ (k + 1) = 1 := by rw [pow_succ]; linarith
          rw [h1] at hk1; linarith
        obtain ⟨S_int, hSc, hSb⟩ := hhs (hpos_ne k).1 (hpos_ne k).2 (hpos_ne (k + 1)).1 (hpos_ne (k + 1)).2 hxA hxB
        refine ⟨S_int, hSc, fun t ht => ?_⟩
        rw [brk_congr hbrk_eq]; exact hSb t ht
      · have hpos : η * (-1 : ℝ) ^ k = 1 := by
          rcases hη with rfl | rfl <;> rcases Nat.even_or_odd k with he | ho
          · rw [he.neg_one_pow]; norm_num
          · rw [ho.neg_one_pow] at hneg; norm_num at hneg
          · rw [he.neg_one_pow] at hneg; norm_num at hneg
          · rw [ho.neg_one_pow]; norm_num
        have hxB : ξ ≤ normCoord v_in (h (direction (φ k))) := by rw [hpos] at hk0; linarith
        have hxA : normCoord v_in (h (direction (φ (k + 1)))) ≤ -ξ := by
          have h1 : η * (-1 : ℝ) ^ (k + 1) = -1 := by rw [pow_succ]; linarith
          rw [h1] at hk1; linarith
        obtain ⟨S_int, hSc, hSb⟩ := hhs (hpos_ne (k + 1)).1 (hpos_ne (k + 1)).2 (hpos_ne k).1 (hpos_ne k).2 hxA hxB
        -- Reflect t ↦ 1 - t
        refine ⟨S_int.image (fun t => 1 - t), ?_, fun x hx => ?_⟩
        · rw [Finset.card_image_of_injective _ (fun a b hab => by linarith), hSc]
        · obtain ⟨t, htS, rfl⟩ := Finset.mem_image.1 hx
          have htb := hSb t htS
          rw [brk_congr hbrk_eq]
          refine ⟨⟨by linarith [htb.1.2], by linarith [htb.1.1]⟩, ?_⟩
          rintro ⟨a, b, hab⟩
          apply htb.2
          refine ⟨a + b, -b, ?_⟩
          have htend : Filter.Tendsto (fun y : ℝ => 1 - y) (𝓝 t) (𝓝 (1 - t)) :=
            (continuous_const.sub continuous_id).continuousAt
          filter_upwards [htend.eventually hab] with y hy
          have hrev : (1 - (1 - y)) • h (direction (φ k)) + (1 - y) • h (direction (φ (k + 1))) =
              (1 - y) • h (direction (φ (k + 1))) + y • h (direction (φ k)) := by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [← hrev, hy]; ring
    obtain ⟨S_int, hSc, hSb⟩ := hex_brk
    rw [breakPoints_inter_openArc_eq_image hf_hom hdet]
    have hsub : chordProj (direction (φ k)) (direction (φ (k + 1))) '' (S_int : Set ℝ) ⊆
        chordProj (direction (φ k)) (direction (φ (k + 1))) ''
          brk (f ∘ chord (direction (φ k)) (direction (φ (k + 1)))) 0 1 :=
      Set.image_mono fun t ht => hSb t ht
    have hinj : InjOn (chordProj (direction (φ k)) (direction (φ (k + 1)))) (S_int : Set ℝ) :=
      fun x _ y _ hxy => by
        have := congrArg (chordParam (direction (φ k)) (direction (φ (k + 1)))) hxy
        simpa [chordParam_chordProj hdet] using this
    have hfin_im : (chordProj (direction (φ k)) (direction (φ (k + 1))) ''
        brk (f ∘ chord (direction (φ k)) (direction (φ (k + 1)))) 0 1).Finite := by
      rw [← breakPoints_inter_openArc_eq_image hf_hom hdet]
      exact hfin.subset Set.inter_subset_left
    calc m = (S_int : Set ℝ).ncard := by rw [Set.ncard_coe_finset, hSc]
      _ = (chordProj (direction (φ k)) (direction (φ (k + 1))) '' (S_int : Set ℝ)).ncard :=
          ((Set.ncard_image_iff (Finset.finite_toSet _)).2 hinj).symm
      _ ≤ _ := Set.ncard_le_ncard hsub hfin_im
  -- 3. Sum disjoint pieces: old points + M open arcs!
  let oldSet : Set (ℝ × ℝ) := (fun k => direction (φ k)) '' (Finset.range M : Set ℕ)
  let intSet : ℕ → Set (ℝ × ℝ) := fun k => breakPoints f ∩ openArc (direction (φ k)) (direction (φ (k + 1)))
  have hold_sub : oldSet ⊆ breakPoints f := by
    rintro _ ⟨k, hk, rfl⟩
    have hk' : k < M := Finset.mem_range.1 hk
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · have h := hold_mem (M - 1)
      rw [show M - 1 + 1 = 0 + M by omega, direction_period hper 0] at h
      exact h
    · have h := hold_mem (k - 1)
      rw [show k - 1 + 1 = k by omega] at h
      exact h
  have hold_card : oldSet.ncard = M := by
    rw [(Set.ncard_image_iff (Finset.finite_toSet _)).2 (direction_injOn_of_period hmono hper),
      Set.ncard_coe_finset, Finset.card_range]
  have hdisj_old : Disjoint oldSet (⋃ k ∈ Finset.range M, intSet k) := by
    rw [Set.disjoint_left]
    rintro z ⟨j, _, rfl⟩ hz
    obtain ⟨k, _, hzk⟩ := mem_iUnion₂.1 hz
    exact direction_not_mem_openArc (by omega) hmono hper hgap1 j k hzk.2
  have hsum_int : ∀ S : Finset ℕ, (∀ k ∈ S, k < M) →
      (⋃ k ∈ S, intSet k).ncard = ∑ k ∈ S, (intSet k).ncard := by
    intro S
    induction S using Finset.induction with
    | empty => intro _; simp
    | insert a S ha ih =>
      intro hlt
      rw [Finset.sum_insert ha]
      have hu : (⋃ k ∈ insert a S, intSet k) = intSet a ∪ ⋃ k ∈ S, intSet k := by ext z; simp
      have hf1 : (intSet a).Finite := hfin.subset Set.inter_subset_left
      have hf2 : (⋃ k ∈ S, intSet k).Finite :=
        (Finset.finite_toSet _).biUnion fun k _ => hfin.subset Set.inter_subset_left
      rw [hu, Set.ncard_union_eq ?_ hf1 hf2]
      · rw [ih fun k hk => hlt k (Finset.mem_insert_of_mem hk)]
      · rw [Set.disjoint_left]
        intro z hza hzS
        obtain ⟨b, hbS, hzb⟩ := mem_iUnion₂.1 hzS
        have hab : a ≠ b := fun h => ha (h ▸ hbS)
        exact Set.disjoint_left.1 (openArc_disjoint_of_period (by omega) hmono hper hgap1
          (hlt a (Finset.mem_insert_self _ _)) (hlt b (Finset.mem_insert_of_mem hbS)) hab) hza.2 hzb.2
  have hunion_sub : oldSet ∪ (⋃ k ∈ Finset.range M, intSet k) ⊆ breakPoints f :=
    Set.union_subset hold_sub (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
  have hfin_int : (⋃ k ∈ Finset.range M, intSet k).Finite :=
    (Finset.finite_toSet _).biUnion fun k _ => hfin.subset Set.inter_subset_left
  have htotal : (oldSet ∪ ⋃ k ∈ Finset.range M, intSet k).ncard =
      M + ∑ k ∈ Finset.range M, (intSet k).ncard := by
    rw [Set.ncard_union_eq hdisj_old ((Finset.finite_toSet _).image _) hfin_int, hold_card,
      hsum_int (Finset.range M) fun k hk => Finset.mem_range.1 hk]
  have hge : M + M * m ≤ M + ∑ k ∈ Finset.range M, (intSet k).ncard := by
    refine Nat.add_le_add_left ?_ M
    calc M * m = ∑ _k ∈ Finset.range M, m := by simp
      _ ≤ ∑ k ∈ Finset.range M, (intSet k).ncard :=
          Finset.sum_le_sum fun k hk => hint_card k (Finset.mem_range.1 hk)
  calc (m + 1) * M = M + M * m := by ring
    _ ≤ (oldSet ∪ ⋃ k ∈ Finset.range M, intSet k).ncard := by rw [htotal]; exact hge
    _ ≤ (breakPoints f).ncard := Set.ncard_le_ncard hunion_sub hfin

/-! ## Proposition 5.1: inductive prefix construction through layer `e + 1` -/

/-- Proposition 5.1 for the layers before the last or before a narrow one, with the centers and the
radius of Section 5.1. -/
theorem altCycle_prefix (w : ℕ → ℕ) (e : ℕ) (hw : ∀ j, j ≤ e → 0 < w j)
    (t s : Fin (w 0) → ℝ) (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hq : Qualifies (hw 0 (Nat.zero_le e)) s)
    (h4 : ∀ i, 1 ≤ i → i ≤ e → 4 ≤ w i) :
    ∃ (W₀ : Weights w) (v : Fin (w e) → ℝ) (vmin ξ ε : ℝ),
      (∀ j, j < e → (W₀ j).rank = 2) ∧
      0 < vmin ∧ (∀ i, vmin ≤ |v i|) ∧ (∀ i : Fin (w e), 0 < (-1 : ℝ) ^ (i.1 + 1) * v i) ∧
      (∃ i, 0 < v i) ∧ (∃ i, v i < 0) ∧ 0 < ξ ∧ 0 < ε ∧
      ∀ (W : Weights w), (∀ j, j < e → ∀ a b, |W j a b - W₀ j a b| < ε) →
        AltCycle (fun z => hiddenLayer w W (firstLayer t s z) e) v ξ
          (2 * w 0 * ∏ i ∈ Finset.range e, (w (i + 1) + 1)) := by
  induction e with
  | zero =>
    have hn0 : 0 < w 0 := hw 0 le_rfl
    have hn6 : 6 ≤ w 0 := (marks_and_gaps (w 0) hn0 s hs).2.2.2.2.1 hq.2
    obtain ⟨v₁, halt, hv₁⟩ := exists_normalized_alternating hn0 ht hs hq
    have hv₁_ne : ∀ i, v₁ i ≠ 0 := fun i h0 => by have := hv₁ i; rw [h0, mul_zero] at this; linarith
    obtain ⟨vmin, hvmin, hvmin_le⟩ := exists_vMin hn0 v₁ hv₁_ne
    obtain ⟨ξ₁, hξ₁, hcyc⟩ := altCycle_firstLayer hn0 ht hs hq halt hv₁
    have hneg0 : v₁ ⟨0, hn0⟩ < 0 := by have := hv₁ ⟨0, hn0⟩; norm_num at this; linarith
    have hpos1 : 0 < v₁ ⟨1, by omega⟩ := by have := hv₁ ⟨1, by omega⟩; norm_num at this; linarith
    refine ⟨fun _ => 0, v₁, vmin, ξ₁, 1, fun j hj => by omega, hvmin, hvmin_le, hv₁,
      ⟨⟨1, by omega⟩, hpos1⟩, ⟨⟨0, hn0⟩, hneg0⟩, hξ₁, one_pos, fun W _ => ?_⟩
    simpa [hiddenLayer] using hcyc
  | succ e ih =>
    obtain ⟨W₀, v_prev, vmin_prev, ξ_prev, ε_prev, hrank_prev, hvmin_prev, hv_prev_min,
      hv_prev_sign, hpos_prev, hneg_prev, hξ_prev, hε_prev, hcyc_prev⟩ :=
      ih (fun j hj => hw j (by omega)) hq (fun i hi1 hie => h4 i hi1 (by omega))
    have hm : 4 ≤ w (e + 1) := h4 (e + 1) (by omega) le_rfl
    let v_new := altVec (w (e + 1))
    let M_new := stepCenter (m := w (e + 1)) v_prev v_new ξ_prev
    let W₀' : Weights w := fun j => if hj : j = e then hj ▸ M_new else W₀ j
    have hrank_new : M_new.rank = 2 :=
      stepCenter_rank_two hm hξ_prev hpos_prev hneg_prev (altVec_ne_zero _)
    let ε_step := vmin_prev / (4 * (w (e + 1) : ℝ))
    have hε_step : 0 < ε_step := by
      dsimp [ε_step]; have : (0 : ℝ) < w (e + 1) := by exact_mod_cast (by omega : 0 < w (e + 1))
      positivity
    let ε' := min ε_prev ε_step
    have hε' : 0 < ε' := lt_min hε_prev hε_step
    have hneg0 : v_new ⟨0, by omega⟩ < 0 := by simp [v_new, altVec]
    have hpos1 : 0 < v_new ⟨1, by omega⟩ := by simp [v_new, altVec]
    refine ⟨W₀', v_new, 1, 1 / (4 * (w (e + 1) : ℝ) ^ 2), ε', ?_, one_pos,
      fun i => by rw [abs_altVec], altVec_sign _, ⟨⟨1, by omega⟩, hpos1⟩, ⟨⟨0, by omega⟩, hneg0⟩,
      by
        have : (0 : ℝ) < w (e + 1) := by exact_mod_cast (by omega : 0 < w (e + 1))
        positivity,
      hε', ?_⟩
    · intro j hj
      by_cases hje : j = e
      · subst hje; simpa [W₀'] using hrank_new
      · dsimp [W₀']; rw [dif_neg hje]; exact hrank_prev j (by omega)
    · intro W hW
      have hW_prev : ∀ j, j < e → ∀ a b, |W j a b - W₀ j a b| < ε_prev := fun j hj a b => by
        have h1 := hW j (by omega) a b
        have hne : j ≠ e := by omega
        dsimp [W₀'] at h1; rw [dif_neg hne] at h1
        exact lt_of_lt_of_le h1 (min_le_left _ _)
      have hW_e : ∀ a b, |W e a b - M_new a b| < ε_step := fun a b => by
        have h1 := hW e (Nat.lt_succ_self e) a b
        simp only [W₀', ↓reduceDIte] at h1
        exact lt_of_lt_of_le h1 (min_le_right _ _)
      have hprev := hcyc_prev W hW_prev
      have hstep := altCycle_step hm (posHomogVec_hiddenLayer w W t s e) hvmin_prev hv_prev_min
        (altVec_sign _) hξ_prev (by rw [vL1_altVec]) hW_e hprev
      rw [Finset.prod_range_succ, ← mul_assoc]
      exact hstep

end PlanarReluRobustTiedSectorSaturation
