/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.Circle
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.FinCases

/-!
# Local convexity-decomposition barrier and parity-free hinge profile

Proves Theorem 2(I.1–I.2) (`convexity_barrier`), Lemma 4.1 for the unified parity-free hinge
profile `H_m` and `H_{m,abs}` (`m ≥ 4`, even or odd), and Theorem 2(I.3)
(`alternation_with_four_hinges`).
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped BigOperators
open Set

/-! ## Chord reduction on an arc of length `< π` -/

/-- Exact trig identity: `sin(φ₂ - α) sin(β - φ₁) - sin(φ₁ - α) sin(β - φ₂) = sin(β - α) sin(φ₂ - φ₁)`. -/
theorem sin_cross_identity (α β φ₁ φ₂ : ℝ) :
    Real.sin (φ₂ - α) * Real.sin (β - φ₁) - Real.sin (φ₁ - α) * Real.sin (β - φ₂) =
      Real.sin (β - α) * Real.sin (φ₂ - φ₁) := by
  simp only [Real.sin_sub]
  have h1 := Real.cos_sq_add_sin_sq α
  have h2 := Real.cos_sq_add_sin_sq β
  have h3 := Real.cos_sq_add_sin_sq φ₁
  have h4 := Real.cos_sq_add_sin_sq φ₂
  nlinarith

/-- On `Icc α β` (`α < β < α + π`), `arcParam α β φ = sin(φ - α) / (sin(φ - α) + sin(β - φ))`
maps `[α, β]` strictly increasingly onto `[0, 1]` and `direction φ` is a positive multiple of
`chord (direction α) (direction β) (arcParam α β φ)`. -/
noncomputable def arcParam (α β φ : ℝ) : ℝ :=
  Real.sin (φ - α) / (Real.sin (φ - α) + Real.sin (β - φ))

theorem arcParam_denom_pos {α β φ : ℝ} (hαβ : α < β) (hβ : β < α + Real.pi)
    (hφ : φ ∈ Icc α β) : 0 < Real.sin (φ - α) + Real.sin (β - φ) := by
  have h1 : 0 ≤ Real.sin (φ - α) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1]) (by linarith [hφ.2])
  have h2 : 0 ≤ Real.sin (β - φ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.2]) (by linarith [hφ.1])
  rcases eq_or_lt_of_le hφ.1 with rfl | hgt
  · have : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith
  · have : 0 < Real.sin (φ - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hφ.2])
    linarith

theorem arcParam_strictMonoOn {α β : ℝ} (hαβ : α < β) (hβ : β < α + Real.pi) :
    StrictMonoOn (arcParam α β) (Icc α β) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  have hd1 := arcParam_denom_pos hαβ hβ hφ₁
  have hd2 := arcParam_denom_pos hαβ hβ hφ₂
  unfold arcParam
  rw [div_lt_div_iff₀ hd1 hd2]
  have hcross := sin_cross_identity α β φ₁ φ₂
  have hs1 : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin (φ₂ - φ₁) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hφ₁.1, hφ₂.2])
  nlinarith

theorem arcParam_left {α β : ℝ} (_hαβ : α < β) (_hβ : β < α + Real.pi) :
    arcParam α β α = 0 := by
  simp [arcParam]

theorem arcParam_right {α β : ℝ} (hαβ : α < β) (hβ : β < α + Real.pi) :
    arcParam α β β = 1 := by
  have hs : Real.sin (β - α) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  simp [arcParam, div_self hs]

theorem arcParam_mem_Icc {α β φ : ℝ} (hαβ : α < β) (hβ : β < α + Real.pi)
    (hφ : φ ∈ Icc α β) : arcParam α β φ ∈ Icc 0 1 := by
  have hm := (arcParam_strictMonoOn hαβ hβ).monotoneOn
  refine ⟨?_, ?_⟩
  · rw [← arcParam_left hαβ hβ]
    exact hm ⟨le_rfl, hαβ.le⟩ hφ hφ.1
  · rw [← arcParam_right hαβ hβ]
    exact hm hφ ⟨hαβ.le, le_rfl⟩ hφ.2

theorem direction_eq_scale_chord {α β φ : ℝ} (hαβ : α < β) (hβ : β < α + Real.pi)
    (hφ : φ ∈ Icc α β) :
    ∃ c : ℝ, 0 < c ∧
      direction φ = c • chord (direction α) (direction β) (arcParam α β φ) := by
  have hs : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hd : 0 < Real.sin (φ - α) + Real.sin (β - φ) := arcParam_denom_pos hαβ hβ hφ
  refine ⟨(Real.sin (φ - α) + Real.sin (β - φ)) / Real.sin (β - α), div_pos hd hs, ?_⟩
  have hcr := cramer_id (direction α) (direction φ) (direction β)
  rw [det2_direction, det2_direction, det2_direction] at hcr
  have h1m : 1 - arcParam α β φ = Real.sin (β - φ) / (Real.sin (φ - α) + Real.sin (β - φ)) := by
    unfold arcParam; field_simp [hd.ne']; ring
  unfold chord
  rw [h1m]
  ext
  · have hx := congrArg Prod.fst hcr
    simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hx ⊢
    unfold arcParam; field_simp [hs.ne', hd.ne']; linarith
  · have hy := congrArg Prod.snd hcr
    simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hy ⊢
    unfold arcParam; field_simp [hs.ne', hd.ne']; linarith

theorem hingeSum_smul {m : ℕ} (u : Fin m → ℝ) (l : Fin m → (ℝ × ℝ) →ₗ[ℝ] ℝ)
    {c : ℝ} (hc : 0 ≤ c) (z : ℝ × ℝ) :
    hingeSum u l (c • z) = c * hingeSum u l z := by
  simp only [hingeSum, map_smul, smul_eq_mul, max_zero_mul_nonneg hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-! ## Theorem 2(I.1–I.2): `convexity_barrier` -/

/-- The convexity step in the proof of Lemma 3.1 for `m = 3`: the signs `-, +, -` do not occur. -/
private theorem no_neg_pos_neg_of_three_hinges {L : Fin 3 → ℝ → ℝ}
    (hL : ∀ i, ∃ a b : ℝ, ∀ x, L i x = a + b * x) {u : Fin 3 → ℝ}
    (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (_hu2 : u 2 < 0) :
    let F := fun x => ∑ i : Fin 3, u i * max 0 (L i x)
    ∀ x₁ x₂ x₃ : ℝ, x₁ < x₂ → x₂ < x₃ → ¬ (F x₁ < 0 ∧ 0 < F x₂ ∧ F x₃ < 0) := by
  intro F x₁ x₂ x₃ h12 h23 ⟨hF1, hF2, hF3⟩
  -- Since F x₁ < 0 and F x₃ < 0 and u 0, u 1 ≥ 0, we must have L 2 x₁ > 0 and L 2 x₃ > 0
  have hL2_pos : ∀ x, F x < 0 → 0 < L 2 x := by
    intro x hFx
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ F x := by
      simp only [F, Fin.sum_univ_three, max_eq_left hle, mul_zero, add_zero]
      exact add_nonneg (mul_nonneg hu0 (le_max_left _ _)) (mul_nonneg hu1 (le_max_left _ _))
    linarith
  have hL2_1 : 0 < L 2 x₁ := hL2_pos x₁ hF1
  have hL2_3 : 0 < L 2 x₃ := hL2_pos x₃ hF3
  -- Write x₂ = (1 - t) * x₁ + t * x₃ with t ∈ (0, 1)
  let t : ℝ := (x₂ - x₁) / (x₃ - x₁)
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hx2 : x₂ = (1 - t) * x₁ + t * x₃ := by
    dsimp [t]; field_simp [(by linarith : x₃ - x₁ ≠ 0)]; ring
  -- Every affine L i satisfies L i x₂ = (1 - t) * L i x₁ + t * L i x₃
  have hL_aff : ∀ i, L i x₂ = (1 - t) * L i x₁ + t * L i x₃ := by
    intro i; obtain ⟨a, b, hab⟩ := hL i
    rw [hab x₁, hab x₂, hab x₃, hx2]; ring
  have hL2_2 : 0 < L 2 x₂ := by rw [hL_aff 2]; nlinarith
  -- Convexity of max 0 (L i x): max 0 (L i x₂) ≤ (1 - t) max 0 (L i x₁) + t max 0 (L i x₃)
  have hconv : ∀ i, max 0 (L i x₂) ≤ (1 - t) * max 0 (L i x₁) + t * max 0 (L i x₃) := by
    intro i
    rw [max_le_iff]
    refine ⟨add_nonneg (mul_nonneg (by linarith) (le_max_left _ _)) (mul_nonneg ht0.le (le_max_left _ _)), ?_⟩
    rw [hL_aff i]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0.le)
  -- Therefore F x₂ ≤ (1 - t) * F x₁ + t * F x₃ < 0, contradicting 0 < F x₂!
  have hFle : F x₂ ≤ (1 - t) * F x₁ + t * F x₃ := by
    simp only [F, Fin.sum_univ_three]
    rw [max_eq_right hL2_1.le, max_eq_right hL2_2.le, max_eq_right hL2_3.le, hL_aff 2]
    have c0 := mul_le_mul_of_nonneg_left (hconv 0) hu0
    have c1 := mul_le_mul_of_nonneg_left (hconv 1) hu1
    linarith
  nlinarith

/-- Lemma 3.1(2) for functions on a line. -/
theorem no_four_alternation_three_hinges {L : Fin 3 → ℝ → ℝ}
    (hL : ∀ i, ∃ a b : ℝ, ∀ x, L i x = a + b * x) (u : Fin 3 → ℝ) :
    let F := fun x => ∑ i : Fin 3, u i * max 0 (L i x)
    ∀ (τ : ℝ) (x : Fin 4 → ℝ), (τ = 1 ∨ τ = -1) → StrictMono x →
      ¬ (∀ a : Fin 4, 0 < τ * (-1 : ℝ) ^ (a : ℕ) * F (x a)) := by
  intro F τ x hτ hx halt
  -- Check signs of F at x 0, x 1, x 2, x 3
  have h0 := halt 0; have h1 := halt 1; have h2 := halt 2; have h3 := halt 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, pow_zero, pow_one, mul_one,
    mul_neg, neg_mul] at h0 h1 h2 h3
  have h0' : 0 < τ * F (x 0) := by linarith
  have h1' : τ * F (x 1) < 0 := by linarith
  have h2' : 0 < τ * F (x 2) := by norm_num at h2; linarith
  have h3' : τ * F (x 3) < 0 := by norm_num at h3; linarith
  -- Notice: if τ = 1, we have (F x₀ > 0, F x₁ < 0, F x₂ > 0, F x₃ < 0);
  -- both (-, +, -) for F at (x₁, x₂, x₃) AND (-, +, -) for (-F) at (x₀, x₁, x₂) occur!
  -- And similarly for τ = -1: (-, +, -) for F at (x₀, x₁, x₂) AND (-, +, -) for (-F) at (x₁, x₂, x₃)!
  -- So in ALL cases, BOTH F and -F have a (-, +, -) triple!
  have hboth : (∃ a b c, a < b ∧ b < c ∧ F a < 0 ∧ 0 < F b ∧ F c < 0) ∧
      (∃ a b c, a < b ∧ b < c ∧ (-F a) < 0 ∧ 0 < (-F b) ∧ (-F c) < 0) := by
    rcases hτ with rfl | rfl
    · exact ⟨⟨x 1, x 2, x 3, hx (by decide), hx (by decide), by linarith, by linarith, by linarith⟩,
        ⟨x 0, x 1, x 2, hx (by decide), hx (by decide), by linarith, by linarith, by linarith⟩⟩
    · exact ⟨⟨x 0, x 1, x 2, hx (by decide), hx (by decide), by linarith, by linarith, by linarith⟩,
        ⟨x 1, x 2, x 3, hx (by decide), hx (by decide), by linarith, by linarith, by linarith⟩⟩
  -- Count how many of u 0, u 1, u 2 are < 0 vs > 0:
  -- Either all ≥ 0 (impossible since F takes < 0), all ≤ 0 (impossible since F takes > 0),
  -- exactly one < 0 (contradicts no_neg_pos_neg for F), or exactly one > 0 (contradicts it for -F)!
  by_cases hge : 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2
  · obtain ⟨a, _, _, _, _, hFa, _, _⟩ := hboth.1
    have : 0 ≤ F a := by
      simp only [F, Fin.sum_univ_three]
      exact add_nonneg (add_nonneg (mul_nonneg hge.1 (le_max_left _ _))
        (mul_nonneg hge.2.1 (le_max_left _ _))) (mul_nonneg hge.2.2 (le_max_left _ _))
    linarith
  by_cases hle : u 0 ≤ 0 ∧ u 1 ≤ 0 ∧ u 2 ≤ 0
  · obtain ⟨_, b, _, _, _, _, hFb, _⟩ := hboth.1
    have : F b ≤ 0 := by
      simp only [F, Fin.sum_univ_three]
      exact add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hle.1 (le_max_left _ _))
        (mul_nonpos_of_nonpos_of_nonneg hle.2.1 (le_max_left _ _)))
        (mul_nonpos_of_nonpos_of_nonneg hle.2.2 (le_max_left _ _))
    linarith
  -- Helper applying no_neg_pos_neg after permuting Fin 3
  have hperm : ∀ (σ : Equiv.Perm (Fin 3)) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      0 ≤ sgn * u (σ 0) → 0 ≤ sgn * u (σ 1) → sgn * u (σ 2) < 0 → False := by
    intro σ sgn hsgn h0p h1p h2n
    have hL' : ∀ i : Fin 3, ∃ a b : ℝ, ∀ y, L (σ i) y = a + b * y := fun i => hL (σ i)
    have hF' : ∀ y, ∑ i : Fin 3, (sgn * u (σ i)) * max 0 (L (σ i) y) = sgn * F y := fun y => by
      simp only [F, Finset.mul_sum]
      refine (Equiv.sum_comp σ fun i => sgn * u i * max 0 (L i y)).trans ?_
      refine Finset.sum_congr rfl fun i _ => by ring
    rcases hsgn with rfl | rfl
    · obtain ⟨a, b, c, hab, hbc, ha, hb, hc⟩ := hboth.1
      exact no_neg_pos_neg_of_three_hinges (u := fun i => 1 * u (σ i)) hL' h0p h1p h2n a b c hab hbc
        ⟨by dsimp only; rw [hF']; linarith, by dsimp only; rw [hF']; linarith,
         by dsimp only; rw [hF']; linarith⟩
    · obtain ⟨a, b, c, hab, hbc, ha, hb, hc⟩ := hboth.2
      exact no_neg_pos_neg_of_three_hinges (u := fun i => -1 * u (σ i)) hL' h0p h1p h2n a b c hab hbc
        ⟨by dsimp only; rw [hF']; linarith, by dsimp only; rw [hF']; linarith,
         by dsimp only; rw [hF']; linarith⟩
  have hswap12 : Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 1 = 2 ∧
      Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have hswap02 : Equiv.swap (0 : Fin 3) 2 0 = 2 ∧ Equiv.swap (0 : Fin 3) 2 1 = 1 ∧
      Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  -- Case split on signs of u 0, u 1, u 2
  rcases lt_or_ge (u 0) 0 with h0n | h0p <;>
    rcases lt_or_ge (u 1) 0 with h1n | h1p <;>
    rcases lt_or_ge (u 2) 0 with h2n | h2p
  · exact hle ⟨h0n.le, h1n.le, h2n.le⟩
  · -- u 0 < 0, u 1 < 0, u 2 ≥ 0 -> if u 2 = 0 contradicts hle, else sgn = -1, σ = id
    rcases eq_or_lt_of_le h2p with h20 | h2pos
    · exact hle ⟨h0n.le, h1n.le, h20.ge⟩
    · exact hperm (Equiv.refl _) (-1) (Or.inr rfl) (by simp; linarith) (by simp; linarith) (by simp; linarith)
  · rcases eq_or_lt_of_le h1p with h10 | h1pos
    · exact hle ⟨h0n.le, h10.ge, h2n.le⟩
    · exact hperm (Equiv.swap 1 2) (-1) (Or.inr rfl)
        (by rw [hswap12.1]; linarith) (by rw [hswap12.2.1]; linarith) (by rw [hswap12.2.2]; linarith)
  · exact hperm (Equiv.swap 0 2) 1 (Or.inl rfl)
      (by rw [hswap02.1]; linarith) (by rw [hswap02.2.1]; linarith) (by rw [hswap02.2.2]; linarith)
  · rcases eq_or_lt_of_le h0p with h00 | h0pos
    · exact hle ⟨h00.ge, h1n.le, h2n.le⟩
    · exact hperm (Equiv.swap 0 2) (-1) (Or.inr rfl)
        (by rw [hswap02.1]; linarith) (by rw [hswap02.2.1]; linarith) (by rw [hswap02.2.2]; linarith)
  · exact hperm (Equiv.swap 1 2) 1 (Or.inl rfl)
      (by rw [hswap12.1]; linarith) (by rw [hswap12.2.1]; linarith) (by rw [hswap12.2.2]; linarith)
  · exact hperm (Equiv.refl _) 1 (Or.inl rfl) (by simp; linarith) (by simp; linarith) (by simp; linarith)
  · exact hge ⟨h0p, h1p, h2p⟩

/-- **Convexity barrier for at most three hinges.** Let `1 ≤ m ≤ 3`, let `I` be the closed arc of
the directions `φ ∈ [α, β]` with `α < β < α + π`, and let `f = ∑ u_i max 0 l_i` for linear forms
`l_i` and real weights `u_i`.

1. Cut `I` at `α = θ 0 < θ 1 < … < θ r = β` so that on each closed sub-arc every `l_i` is everywhere
   `≥ 0` or everywhere `≤ 0`. Then at most `m - 1` sub-arcs have strictly opposite signs of `f` at
   their two ends.
2. If `m = 3`, there are no four directions `p 0 < p 1 < p 2 < p 3` in `[α, β]` at which `f` has
   strictly alternating signs. -/
theorem convexity_barrier (m : ℕ) (hm : 1 ≤ m) (hm3 : m ≤ 3) (α β : ℝ) (hαβ : α < β)
    (hβ : β < α + Real.pi) (l : Fin m → (ℝ × ℝ) →ₗ[ℝ] ℝ) (u : Fin m → ℝ) :
    (∀ (r : ℕ) (θ : Fin (r + 1) → ℝ), StrictMono θ → θ 0 = α → θ (Fin.last r) = β →
      (∀ (a : Fin r) (i : Fin m),
        (∀ φ ∈ Set.Icc (θ a.castSucc) (θ a.succ), 0 ≤ l i (direction φ)) ∨
        (∀ φ ∈ Set.Icc (θ a.castSucc) (θ a.succ), l i (direction φ) ≤ 0)) →
      {a : Fin r | hingeSum u l (direction (θ a.castSucc)) *
        hingeSum u l (direction (θ a.succ)) < 0}.ncard + 1 ≤ m) ∧
    (m = 3 → ¬ ∃ (τ : ℝ) (p : Fin 4 → ℝ), (τ = 1 ∨ τ = -1) ∧ StrictMono p ∧
      (∀ a, p a ∈ Set.Icc α β) ∧
      ∀ a : Fin 4, 0 < τ * (-1) ^ (a : ℕ) * hingeSum u l (direction (p a))) := by
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · -- m = 1
    refine ⟨?_, fun h => by omega⟩
    intro r θ hθ hθ0 hθr _
    have hθIcc : ∀ k : Fin (r + 1), θ k ∈ Icc α β := fun k =>
      ⟨hθ0 ▸ hθ.monotone (Fin.zero_le k), hθr ▸ hθ.monotone (Fin.le_last k)⟩
    have hempty : {a : Fin r | hingeSum u l (direction (θ a.castSucc)) *
        hingeSum u l (direction (θ a.succ)) < 0} = ∅ := by
      ext a
      simp only [mem_empty_iff_false, iff_false, mem_ofPred_eq, hingeSum, Fin.sum_univ_one]
      have h1 : 0 ≤ max 0 (l 0 (direction (θ a.castSucc))) := le_max_left _ _
      have h2 : 0 ≤ max 0 (l 0 (direction (θ a.succ))) := le_max_left _ _
      have h3 : 0 ≤ (u 0) ^ 2 * (max 0 (l 0 (direction (θ a.castSucc))) * max 0 (l 0 (direction (θ a.succ)))) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg h1 h2)
      linarith
    rw [hempty, Set.ncard_empty]
  · -- m = 2
    refine ⟨?_, fun h => by omega⟩
    intro r θ hθ hθ0 hθr hconst
    let pA := direction α
    let pB := direction β
    let L : Fin 2 → ℝ → ℝ := fun i x => l i (chord pA pB x)
    let F : ℝ → ℝ := fun x => ∑ i : Fin 2, u i * max 0 (L i x)
    have hL_aff : ∀ i, ∃ a b : ℝ, ∀ x, L i x = a + b * x := fun i =>
      ⟨l i pA, l i pB - l i pA, fun x => by
        simp only [L, chord, map_add, map_smul, smul_eq_mul]; ring⟩
    have hF_scale : ∀ φ ∈ Icc α β, ∃ c : ℝ, 0 < c ∧
        hingeSum u l (direction φ) = c * F (arcParam α β φ) := by
      intro φ hφ
      obtain ⟨c, hc, hdir⟩ := direction_eq_scale_chord hαβ hβ hφ
      refine ⟨c, hc, ?_⟩
      rw [hdir, hingeSum_smul u l hc.le]; rfl
    have hθIcc : ∀ k : Fin (r + 1), θ k ∈ Icc α β := fun k =>
      ⟨hθ0 ▸ hθ.monotone (Fin.zero_le k), hθr ▸ hθ.monotone (Fin.le_last k)⟩
    let lam : Fin (r + 1) → ℝ := fun k => arcParam α β (θ k)
    have hlam_mono : StrictMono lam := fun a b hab =>
      arcParam_strictMonoOn hαβ hβ (hθIcc a) (hθIcc b) (hθ hab)
    let cross : Set (Fin r) := {a : Fin r | hingeSum u l (direction (θ a.castSucc)) *
      hingeSum u l (direction (θ a.succ)) < 0}
    have hcross_iff : ∀ a : Fin r, a ∈ cross ↔ F (lam a.castSucc) * F (lam a.succ) < 0 := by
      intro a
      obtain ⟨c1, hc1, hs1⟩ := hF_scale (θ a.castSucc) (hθIcc a.castSucc)
      obtain ⟨c2, hc2, hs2⟩ := hF_scale (θ a.succ) (hθIcc a.succ)
      change hingeSum u l (direction (θ a.castSucc)) * hingeSum u l (direction (θ a.succ)) < 0 ↔ _
      rw [hs1, hs2]
      have hprod : c1 * F (lam a.castSucc) * (c2 * F (lam a.succ)) =
          (c1 * c2) * (F (lam a.castSucc) * F (lam a.succ)) := by ring
      rw [hprod]
      have hc12 : 0 < c1 * c2 := mul_pos hc1 hc2
      exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    have hL_end_sign : ∀ (a : Fin r) (i : Fin 2),
        (0 ≤ L i (lam a.castSucc) ∧ 0 ≤ L i (lam a.succ)) ∨
        (L i (lam a.castSucc) ≤ 0 ∧ L i (lam a.succ) ≤ 0) := by
      intro a i
      obtain ⟨c1, hc1, hd1⟩ := direction_eq_scale_chord hαβ hβ (hθIcc a.castSucc)
      obtain ⟨c2, hc2, hd2⟩ := direction_eq_scale_chord hαβ hβ (hθIcc a.succ)
      have hl1 : l i (direction (θ a.castSucc)) = c1 * L i (lam a.castSucc) := by
        rw [hd1, map_smul, smul_eq_mul]
      have hl2 : l i (direction (θ a.succ)) = c2 * L i (lam a.succ) := by
        rw [hd2, map_smul, smul_eq_mul]
      rcases hconst a i with hp | hn
      · left
        have h1 := hp (θ a.castSucc) ⟨le_rfl, (hθ a.castSucc_lt_succ).le⟩
        have h2 := hp (θ a.succ) ⟨(hθ a.castSucc_lt_succ).le, le_rfl⟩
        rw [hl1] at h1; rw [hl2] at h2
        exact ⟨by nlinarith, by nlinarith⟩
      · right
        have h1 := hn (θ a.castSucc) ⟨le_rfl, (hθ a.castSucc_lt_succ).le⟩
        have h2 := hn (θ a.succ) ⟨(hθ a.castSucc_lt_succ).le, le_rfl⟩
        rw [hl1] at h1; rw [hl2] at h2
        exact ⟨by nlinarith, by nlinarith⟩
    by_contra hgt
    change ¬ cross.ncard + 1 ≤ 2 at hgt
    have h2 : 2 ≤ cross.ncard := by omega
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := (Set.one_lt_ncard (Set.toFinite cross)).1 (by omega : 1 < cross.ncard)
    have hpair : ∀ a b : Fin r, a ∈ cross → b ∈ cross → a < b → False := by
      intro a b ha hb hlt
      have hFa := (hcross_iff a).1 ha
      have hFb := (hcross_iff b).1 hb
      have hpos_on : ∀ k ∈ cross, (0 ≤ L 0 (lam k.castSucc) ∧ 0 ≤ L 0 (lam k.succ)) ∧
          (0 ≤ L 1 (lam k.castSucc) ∧ 0 ≤ L 1 (lam k.succ)) := by
        intro k hk
        have hFk := (hcross_iff k).1 hk
        constructor
        · rcases hL_end_sign k 0 with h | ⟨h1, h2⟩
          · exact h
          · exfalso
            simp only [F, Fin.sum_univ_two, max_eq_left h1, max_eq_left h2, mul_zero, zero_add] at hFk
            have hnn : 0 ≤ (u 1) ^ 2 * (max 0 (L 1 (lam k.castSucc)) * max 0 (L 1 (lam k.succ))) :=
              mul_nonneg (sq_nonneg _) (mul_nonneg (le_max_left _ _) (le_max_left _ _))
            linarith
        · rcases hL_end_sign k 1 with h | ⟨h1, h2⟩
          · exact h
          · exfalso
            simp only [F, Fin.sum_univ_two, max_eq_left h1, max_eq_left h2, mul_zero, add_zero] at hFk
            have hnn : 0 ≤ (u 0) ^ 2 * (max 0 (L 0 (lam k.castSucc)) * max 0 (L 0 (lam k.succ))) :=
              mul_nonneg (sq_nonneg _) (mul_nonneg (le_max_left _ _) (le_max_left _ _))
            linarith
      have ha_pos := hpos_on a ha
      have hb_pos := hpos_on b hb
      let G : ℝ → ℝ := fun x => u 0 * L 0 x + u 1 * L 1 x
      obtain ⟨p0, q0, h0⟩ := hL_aff 0
      obtain ⟨p1, q1, h1⟩ := hL_aff 1
      let P := u 0 * p0 + u 1 * p1
      let Q := u 0 * q0 + u 1 * q1
      have hG : ∀ x, G x = P + Q * x := fun x => by dsimp [G, P, Q]; rw [h0, h1]; ring
      have hGa1 : G (lam a.castSucc) = F (lam a.castSucc) := by
        simp [G, F, Fin.sum_univ_two, max_eq_right ha_pos.1.1, max_eq_right ha_pos.2.1]
      have hGa2 : G (lam a.succ) = F (lam a.succ) := by
        simp [G, F, Fin.sum_univ_two, max_eq_right ha_pos.1.2, max_eq_right ha_pos.2.2]
      have hGb1 : G (lam b.castSucc) = F (lam b.castSucc) := by
        simp [G, F, Fin.sum_univ_two, max_eq_right hb_pos.1.1, max_eq_right hb_pos.2.1]
      have hGb2 : G (lam b.succ) = F (lam b.succ) := by
        simp [G, F, Fin.sum_univ_two, max_eq_right hb_pos.1.2, max_eq_right hb_pos.2.2]
      rw [← hGa1, ← hGa2] at hFa
      rw [← hGb1, ← hGb2] at hFb
      have hx1 : lam a.castSucc < lam a.succ := hlam_mono a.castSucc_lt_succ
      have hx2 : lam a.succ ≤ lam b.castSucc :=
        hlam_mono.monotone (show a.succ ≤ b.castSucc by exact Fin.le_def.2 (Fin.lt_def.1 hlt))
      have hx3 : lam b.castSucc < lam b.succ := hlam_mono b.castSucc_lt_succ
      rw [hG, hG] at hFa hFb
      rcases lt_trichotomy Q 0 with hQ | hQ0 | hQ
      · have h1 : P + Q * lam a.succ < P + Q * lam a.castSucc := by
          have := mul_lt_mul_of_neg_left hx1 hQ; linarith
        have h2 : P + Q * lam a.succ < 0 := by
          by_contra hge; push Not at hge
          exact not_le.2 hFa (mul_nonneg (by linarith) hge)
        have h3 : P + Q * lam b.castSucc ≤ P + Q * lam a.succ := by
          have := mul_le_mul_of_nonpos_left hx2 hQ.le; linarith
        have h4 : P + Q * lam b.succ < P + Q * lam b.castSucc := by
          have := mul_lt_mul_of_neg_left hx3 hQ; linarith
        exact not_le.2 hFb (mul_pos_of_neg_of_neg (by linarith) (by linarith)).le
      · rw [hQ0] at hFa
        have : (P + 0 * lam a.castSucc) * (P + 0 * lam a.succ) = P ^ 2 := by ring
        rw [this] at hFa; exact not_le.2 hFa (sq_nonneg P)
      · have h1 : P + Q * lam a.castSucc < P + Q * lam a.succ := by
          have := mul_lt_mul_of_pos_left hx1 hQ; linarith
        have h2 : 0 < P + Q * lam a.succ := by
          by_contra hle; push Not at hle
          exact not_le.2 hFa (mul_nonneg_of_nonpos_of_nonpos (by linarith) hle)
        have h3 : P + Q * lam a.succ ≤ P + Q * lam b.castSucc := by
          have := mul_le_mul_of_nonneg_left hx2 hQ.le; linarith
        have h4 : P + Q * lam b.castSucc < P + Q * lam b.succ := by
          have := mul_lt_mul_of_pos_left hx3 hQ; linarith
        exact not_le.2 hFb (mul_pos (by linarith) (by linarith)).le
    rcases lt_or_gt_of_ne hab₀ with hlt | hlt
    · exact hpair a₀ b₀ ha₀ hb₀ hlt
    · exact hpair b₀ a₀ hb₀ ha₀ hlt
  · -- m = 3
    let pA := direction α
    let pB := direction β
    let L : Fin 3 → ℝ → ℝ := fun i x => l i (chord pA pB x)
    let F : ℝ → ℝ := fun x => ∑ i : Fin 3, u i * max 0 (L i x)
    have hL_aff : ∀ i, ∃ a b : ℝ, ∀ x, L i x = a + b * x := fun i =>
      ⟨l i pA, l i pB - l i pA, fun x => by
        simp only [L, chord, map_add, map_smul, smul_eq_mul]; ring⟩
    have hF_scale : ∀ φ ∈ Icc α β, ∃ c : ℝ, 0 < c ∧
        hingeSum u l (direction φ) = c * F (arcParam α β φ) := by
      intro φ hφ
      obtain ⟨c, hc, hdir⟩ := direction_eq_scale_chord hαβ hβ hφ
      refine ⟨c, hc, ?_⟩
      rw [hdir, hingeSum_smul u l hc.le]; rfl
    have hpart2 : ¬ ∃ (τ : ℝ) (p : Fin 4 → ℝ), (τ = 1 ∨ τ = -1) ∧ StrictMono p ∧
        (∀ a, p a ∈ Set.Icc α β) ∧
        ∀ a : Fin 4, 0 < τ * (-1) ^ (a : ℕ) * hingeSum u l (direction (p a)) := by
      rintro ⟨τ, p, hτ, hp, hpIcc, halt⟩
      let x : Fin 4 → ℝ := fun a => arcParam α β (p a)
      have hx : StrictMono x := fun a b hab =>
        arcParam_strictMonoOn hαβ hβ (hpIcc a) (hpIcc b) (hp hab)
      have halt' : ∀ a : Fin 4, 0 < τ * (-1 : ℝ) ^ (a : ℕ) * F (x a) := by
        intro a
        obtain ⟨c, hc, hsc⟩ := hF_scale (p a) (hpIcc a)
        have ha := halt a
        rw [hsc] at ha
        have : c * (τ * (-1 : ℝ) ^ (a : ℕ) * F (x a)) = τ * (-1 : ℝ) ^ (a : ℕ) * (c * F (x a)) := by ring
        nlinarith
      exact no_four_alternation_three_hinges hL_aff u τ x hτ hx halt'
    refine ⟨?_, fun _ => hpart2⟩
    intro r θ hθ hθ0 hθr _
    have hθIcc : ∀ k : Fin (r + 1), θ k ∈ Icc α β := fun k =>
      ⟨hθ0 ▸ hθ.monotone (Fin.zero_le k), hθr ▸ hθ.monotone (Fin.le_last k)⟩
    let cross : Set (Fin r) := {a : Fin r | hingeSum u l (direction (θ a.castSucc)) *
      hingeSum u l (direction (θ a.succ)) < 0}
    by_contra hgt
    change ¬ cross.ncard + 1 ≤ 3 at hgt
    have h3 : 3 ≤ cross.ncard := by omega
    let S := (Set.toFinite cross).toFinset
    have hScard : 3 ≤ S.card := by rwa [← Set.ncard_eq_toFinset_card cross (Set.toFinite cross)]
    let emb := S.orderIsoOfFin rfl
    let a : Fin r := (emb ⟨0, by omega⟩).1
    let b : Fin r := (emb ⟨1, by omega⟩).1
    let c : Fin r := (emb ⟨2, by omega⟩).1
    have hab : a < b := emb.strictMono (Fin.mk_lt_mk.2 (by omega))
    have hbc : b < c := emb.strictMono (Fin.mk_lt_mk.2 (by omega))
    have ha : a ∈ cross := (Set.Finite.mem_toFinset _).1 (emb ⟨0, by omega⟩).2
    have hb : b ∈ cross := (Set.Finite.mem_toFinset _).1 (emb ⟨1, by omega⟩).2
    have hc : c ∈ cross := (Set.Finite.mem_toFinset _).1 (emb ⟨2, by omega⟩).2
    have hFa : hingeSum u l (direction (θ a.castSucc)) * hingeSum u l (direction (θ a.succ)) < 0 := ha
    have hFb : hingeSum u l (direction (θ b.castSucc)) * hingeSum u l (direction (θ b.succ)) < 0 := hb
    have hFc : hingeSum u l (direction (θ c.castSucc)) * hingeSum u l (direction (θ c.succ)) < 0 := hc
    let g := fun k : Fin (r + 1) => hingeSum u l (direction (θ k))
    have hga0_ne : g a.castSucc ≠ 0 := fun h => by dsimp [g] at h; rw [h, zero_mul] at hFa; linarith
    let τ : ℝ := if 0 < g a.castSucc then 1 else -1
    have hτ : τ = 1 ∨ τ = -1 := by dsimp [τ]; split_ifs <;> simp
    have hτa0 : 0 < τ * g a.castSucc := by
      dsimp [τ]; split_ifs with h
      · simpa using h
      · have : g a.castSucc < 0 := lt_of_le_of_ne (not_lt.1 h) hga0_ne; linarith
    have hτ2 : τ ^ 2 = 1 := by rcases hτ with h1 | h1 <;> rw [h1] <;> norm_num
    have hτ_ne : τ ≠ 0 := by rcases hτ with h1 | h1 <;> rw [h1] <;> norm_num
    have hτa1 : τ * g a.succ < 0 := by
      change g a.castSucc * g a.succ < 0 at hFa
      nlinarith
    have hle_ab : a.succ ≤ b.castSucc := Fin.le_def.2 (Fin.lt_def.1 hab)
    have hle_bc : b.succ ≤ c.castSucc := Fin.le_def.2 (Fin.lt_def.1 hbc)
    have hgb0_ne : g b.castSucc ≠ 0 := fun h => by dsimp [g] at h; rw [h, zero_mul] at hFb; linarith
    have hgc0_ne : g c.castSucc ≠ 0 := fun h => by dsimp [g] at h; rw [h, zero_mul] at hFc; linarith
    have hfinish : ∀ (k0 k1 k2 k3 : Fin (r + 1)), k0 < k1 → k1 < k2 → k2 < k3 →
        0 < τ * g k0 → τ * g k1 < 0 → 0 < τ * g k2 → τ * g k3 < 0 → False := by
      intro k0 k1 k2 k3 h01 h12 h23 s0 s1 s2 s3
      apply hpart2
      refine ⟨τ, ![θ k0, θ k1, θ k2, θ k3], hτ, ?_, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> exact hθ (by omega)
      · intro i; fin_cases i <;> exact hθIcc _
      · intro i; fin_cases i
        · simpa [g] using s0
        · simp only [Fin.val_one, pow_one, mul_neg, mul_one, neg_mul]; change 0 < -(τ * g k1); linarith
        · norm_num; exact s2
        · norm_num; exact s3
    rcases lt_or_gt_of_ne (mul_ne_zero hτ_ne hgb0_ne) with hτb0 | hτb0
    · have hτb1 : 0 < τ * g b.succ := by change g b.castSucc * g b.succ < 0 at hFb; nlinarith
      rcases lt_or_gt_of_ne (mul_ne_zero hτ_ne hgc0_ne) with hτc0 | hτc0
      · have hlt_b1c0 : b.succ < c.castSucc :=
          lt_of_le_of_ne hle_bc fun heq => by rw [heq] at hτb1; linarith
        exact hfinish a.castSucc a.succ b.succ c.castSucc a.castSucc_lt_succ
          (lt_of_le_of_lt hle_ab b.castSucc_lt_succ) hlt_b1c0 hτa0 hτa1 hτb1 hτc0
      · have hτc1 : τ * g c.succ < 0 := by change g c.castSucc * g c.succ < 0 at hFc; nlinarith
        exact hfinish a.castSucc a.succ b.succ c.succ a.castSucc_lt_succ
          (lt_of_le_of_lt hle_ab b.castSucc_lt_succ) (lt_of_le_of_lt hle_bc c.castSucc_lt_succ)
          hτa0 hτa1 hτb1 hτc1
    · have hlt_a1b0 : a.succ < b.castSucc :=
        lt_of_le_of_ne hle_ab fun heq => by rw [heq] at hτa1; linarith
      have hτb1 : τ * g b.succ < 0 := by change g b.castSucc * g b.succ < 0 at hFb; nlinarith
      exact hfinish a.castSucc a.succ b.castSucc b.succ a.castSucc_lt_succ hlt_a1b0
        b.castSucc_lt_succ hτa0 hτa1 hτb0 hτb1

/-! ## Section 4.1: Unified parity-free hinge profile (`m ≥ 4`, even or odd) -/

/-- Knot `b_k` (0-indexed: `k = 0, 1, 2, 3` gives `0, 1, 2, 3`; `k ≥ 4` gives `2k - 3`). -/
def hKnot (k : ℕ) : ℝ :=
  if k < 4 then (k : ℝ) else (2 * k - 3 : ℤ)

/-- Coefficient `d_k` (0-indexed: `-3, 4, -4, 3`, then `2 * (-1)^(k+1)`). -/
def hCoeff (k : ℕ) : ℝ :=
  match k with
  | 0 => -3
  | 1 => 4
  | 2 => -4
  | 3 => 3
  | k + 4 => 2 * (-1 : ℝ) ^ (k + 1)

/-- Sign `σ_k` (`-1` for `k ∈ {2, 3}`, `+1` otherwise). -/
def hSign (k : ℕ) : ℝ :=
  if k = 2 ∨ k = 3 then -1 else 1

/-- The parity-free hinge profile `H_m(y)`. -/
def HProf (m : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, hCoeff k * max 0 (hSign k * (y - hKnot k))

/-- The absolute hinge profile `H_{m,abs}(y)`. -/
def HProfAbs (m : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, |hCoeff k| * max 0 (hSign k * (y - hKnot k))

theorem hKnot_zero : hKnot 0 = 0 := by simp [hKnot]
theorem hKnot_one : hKnot 1 = 1 := by simp [hKnot]
theorem hKnot_two : hKnot 2 = 2 := by simp [hKnot]
theorem hKnot_three : hKnot 3 = 3 := by simp [hKnot]

theorem hKnot_last {m : ℕ} (hm : 4 ≤ m) : hKnot (m - 1) = (2 * m - 5 : ℝ) := by
  unfold hKnot
  split_ifs with h
  · have : m = 4 := by omega
    subst this; norm_num
  · have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [hcast]; ring

theorem hKnot_step (k : ℕ) : 1 ≤ hKnot (k + 1) - hKnot k := by
  unfold hKnot
  split_ifs with h1 h2 h2
  · push_cast; linarith
  · omega
  · have hk : k = 3 := by omega
    subst hk; norm_num
  · push_cast; linarith

theorem hKnot_strictMono : StrictMono hKnot :=
  strictMono_nat_of_lt_succ fun k => by linarith [hKnot_step k]

theorem hCoeff_sign (k : ℕ) : hCoeff k = (-1 : ℝ) ^ (k + 1) * |hCoeff k| := by
  match k with
  | 0 => norm_num [hCoeff]
  | 1 => norm_num [hCoeff]
  | 2 => norm_num [hCoeff]
  | 3 => norm_num [hCoeff]
  | k + 4 =>
    simp only [hCoeff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_neg,
      abs_one, one_pow, mul_one]
    have h4 : (-1 : ℝ) ^ (k + 4 + 1) = (-1 : ℝ) ^ (k + 1) := by
      rw [show k + 4 + 1 = (k + 1) + 4 by omega, pow_add]; norm_num
    rw [h4]; ring

theorem two_le_abs_hCoeff (k : ℕ) : 2 ≤ |hCoeff k| := by
  match k with
  | 0 => norm_num [hCoeff]
  | 1 => norm_num [hCoeff]
  | 2 => norm_num [hCoeff]
  | 3 => norm_num [hCoeff]
  | k + 4 =>
    simp [hCoeff, abs_mul, abs_pow]

theorem hSign_sq (k : ℕ) : hSign k ^ 2 = 1 := by unfold hSign; split_ifs <;> norm_num

theorem hSign_abs (k : ℕ) : |hSign k| = 1 := by unfold hSign; split_ifs <;> norm_num

theorem sum_abs_hCoeff {m : ℕ} (hm : 4 ≤ m) :
    ∑ k ∈ Finset.range m, |hCoeff k| = 2 * m + 6 := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [hCoeff]
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ih]
    have hm' : m = (m - 4) + 4 := by omega
    rw [hm']
    simp only [hCoeff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_neg,
      abs_one, one_pow, mul_one]
    push_cast; ring

/-- The start of the induction for (H1), at `m = 4`. -/
theorem HProf_four_le_zero {y : ℝ} (hy : y ≤ 0) :
    HProf 4 y = 1 + y ∧ HProfAbs 4 y = 17 - 7 * y := by
  simp only [HProf, HProfAbs, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hCoeff, hSign, hKnot]
  norm_num
  rw [max_eq_left hy, max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  constructor <;> ring

theorem HProf_four_ge_three {y : ℝ} (hy : 3 ≤ y) :
    HProf 4 y = y - 4 ∧ HProfAbs 4 y = 17 + 7 * (y - 3) := by
  simp only [HProf, HProfAbs, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hCoeff, hSign, hKnot]
  norm_num
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith)]
  constructor <;> ring

/-- Lemma 4.1 (H1). -/
theorem HProf_le_zero {m : ℕ} (hm : 4 ≤ m) {y : ℝ} (hy : y ≤ 0) :
    HProf m y = 1 + y ∧ HProfAbs m y = 17 - 7 * y := by
  induction m, hm using Nat.le_induction with
  | base => exact HProf_four_le_zero hy
  | succ m hm ih =>
    have hsign : hSign m = 1 := by simp [hSign, show m ≠ 2 by omega, show m ≠ 3 by omega]
    have hknot : 0 ≤ hKnot m := by
      unfold hKnot; split_ifs with h
      · exact Nat.cast_nonneg _
      · have hm' : (4 : ℝ) ≤ m := Nat.cast_le.2 hm
        push_cast; linarith
    have hmax : max 0 (hSign m * (y - hKnot m)) = 0 := by
      rw [hsign, one_mul]; exact max_eq_left (by linarith)
    simp only [HProf, HProfAbs, Finset.sum_range_succ, hmax, mul_zero, add_zero]
    exact ih

/-- Lemma 4.1 (H3). -/
theorem HProf_ge_last {m : ℕ} (hm : 4 ≤ m) {y : ℝ} (hy : (2 * m - 5 : ℝ) ≤ y) :
    (-1 : ℝ) ^ m * HProf m y = (y - (2 * m - 5 : ℝ)) - 1 ∧
    HProfAbs m y = 2 * (m : ℝ) ^ 2 - 4 * m + 1 + (2 * m - 1) * (y - (2 * m - 5 : ℝ)) := by
  induction m, hm using Nat.le_induction generalizing y with
  | base =>
    have hy3 : (3 : ℝ) ≤ y := by norm_num at hy; linarith
    have h4 := HProf_four_ge_three hy3
    constructor
    · rw [h4.1]; norm_num; ring
    · rw [h4.2]; norm_num
  | succ m hm ih =>
    have hy' : (2 * m - 5 : ℝ) ≤ y := by push_cast at hy ⊢; linarith
    have hprev := ih hy'
    have hsign : hSign m = 1 := by simp [hSign, show m ≠ 2 by omega, show m ≠ 3 by omega]
    have hknot : hKnot m = (2 * m - 3 : ℝ) := by
      simp [hKnot, show ¬(m < 4) by omega]
    have hge : 0 ≤ y - (2 * m - 3 : ℝ) := by push_cast at hy ⊢; linarith
    have hmax : max 0 (hSign m * (y - hKnot m)) = y - (2 * m - 3 : ℝ) := by
      rw [hsign, one_mul, hknot, max_eq_right hge]
    have hcoeff : hCoeff m = 2 * (-1 : ℝ) ^ (m + 1) := by
      have hm' : m = (m - 4) + 4 := by omega
      have h4 : (-1 : ℝ) ^ (m - 4 + 1) = (-1 : ℝ) ^ (m + 1) := by
        conv_rhs => rw [show m + 1 = (m - 4 + 1) + 4 by omega, pow_add]
        norm_num
      conv_lhs => rw [hm']
      simp only [hCoeff, h4]
    have habs : |hCoeff m| = 2 := by
      rw [hcoeff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_neg, abs_one,
        one_pow, mul_one]
    have hpowm : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    constructor
    · conv_lhs => unfold HProf; rw [Finset.sum_range_succ]
      change (-1 : ℝ) ^ (m + 1) * (HProf m y + hCoeff m * max 0 (hSign m * (y - hKnot m))) = _
      rw [hmax, hcoeff, mul_add, pow_succ (-1 : ℝ) m]
      have h1 : (-1 : ℝ) ^ m * -1 * HProf m y = -((-1 : ℝ) ^ m * HProf m y) := by ring
      have h2 : (-1 : ℝ) ^ m * -1 * (2 * ((-1 : ℝ) ^ m * -1) * (y - (2 * m - 3 : ℝ))) =
          2 * ((-1 : ℝ) ^ m) ^ 2 * (y - (2 * m - 3 : ℝ)) := by ring
      rw [h1, h2, hprev.1, hpowm]
      push_cast; ring
    · conv_lhs => unfold HProfAbs; rw [Finset.sum_range_succ]
      change HProfAbs m y + |hCoeff m| * max 0 (hSign m * (y - hKnot m)) = _
      rw [hmax, habs, hprev.2]
      push_cast; ring

/-- Lemma 4.1 (H2), with knots counted from `0`. -/
theorem HProf_at_knot {m : ℕ} (hm : 4 ≤ m) {k : ℕ} (hk : k < m) :
    HProf m (hKnot k) = (-1 : ℝ) ^ k := by
  -- Terms with j > k vanish at hKnot k (for j ≥ 4, since hSign j = 1 and hKnot k < hKnot j)!
  have htrunc : ∀ r, 4 ≤ r → k < r → HProf r (hKnot k) = HProf (max 4 (k + 1)) (hKnot k) := by
    intro r hr hkr
    induction r, hr using Nat.le_induction with
    | base =>
      have : max 4 (k + 1) = 4 := by omega
      rw [this]
    | succ r hr ih =>
      by_cases hkr' : k < r
      · have hsign : hSign r = 1 := by simp [hSign, show r ≠ 2 by omega, show r ≠ 3 by omega]
        have hlt : hKnot k < hKnot r := hKnot_strictMono hkr'
        have hmax : max 0 (hSign r * (hKnot k - hKnot r)) = 0 := by
          rw [hsign, one_mul]; exact max_eq_left (by linarith)
        conv_lhs => unfold HProf; rw [Finset.sum_range_succ]
        change HProf r (hKnot k) + hCoeff r * max 0 (hSign r * (hKnot k - hKnot r)) = _
        rw [hmax, mul_zero, add_zero, ih hkr']
      · have hkeq : k = r := by omega
        subst hkeq
        have : max 4 (k + 1) = k + 1 := by omega
        rw [this]
  rw [htrunc m hm hk]
  by_cases hk4 : k < 4
  · have : max 4 (k + 1) = 4 := by omega
    rw [this]
    interval_cases k <;>
      simp only [HProf, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        hCoeff, hSign, hKnot] <;> norm_num
  · have hge : 4 ≤ k := by omega
    have hmax_eq : max 4 (k + 1) = k + 1 := by omega
    rw [hmax_eq]
    have hsign : hSign k = 1 := by simp [hSign, show k ≠ 2 by omega, show k ≠ 3 by omega]
    have hterm : max 0 (hSign k * (hKnot k - hKnot k)) = 0 := by simp
    conv_lhs => unfold HProf; rw [Finset.sum_range_succ]
    change HProf k (hKnot k) + hCoeff k * max 0 (hSign k * (hKnot k - hKnot k)) = _
    rw [hterm, mul_zero, add_zero]
    have hknot : hKnot k = (2 * k - 3 : ℝ) := by
      simp [hKnot, show ¬(k < 4) by omega]
    have hge_last : (2 * k - 5 : ℝ) ≤ hKnot k := by rw [hknot]; linarith
    have h3 := (HProf_ge_last hge hge_last).1
    rw [hknot] at h3
    have hval : (-1 : ℝ) ^ k * HProf k (2 * k - 3) = 1 := by linarith
    have hpow2 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hknot]
    calc HProf k (2 * k - 3) = ((-1 : ℝ) ^ k) ^ 2 * HProf k (2 * k - 3) := by rw [hpow2, one_mul]
      _ = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * HProf k (2 * k - 3)) := by ring
      _ = (-1 : ℝ) ^ k := by rw [hval, mul_one]

/-- Lemma 4.1 (H4) and (H5). -/
theorem HProf_lipschitz_and_bounds {m : ℕ} (hm : 4 ≤ m) :
    (∀ y₁ y₂ : ℝ, |HProf m y₁ - HProf m y₂| ≤ 2 * |y₁ - y₂|) ∧
    (∀ y₁ y₂ : ℝ, |HProfAbs m y₁ - HProfAbs m y₂| ≤ (2 * m - 1 : ℝ) * |y₁ - y₂|) ∧
    (∀ y : ℝ, 13 ≤ HProfAbs m y) ∧
    (∀ k < m, HProfAbs m (hKnot k) ≤ 2 * (m : ℝ) ^ 2 - 4 * m + 1) := by
  -- Express HProf m and HProfAbs m by induction on m ≥ 4!
  -- Actually, direct induction on m ≥ 4 gives exact piecewise behavior on (b_{k-1}, b_k)!
  -- First, for any continuous piecewise linear function with slope bounded by M on each piece,
  -- it is M-Lipschitz!
  -- Let's prove exact piecewise linear formulas on every interval of the knot partition!
  have hslope : ∀ k : ℕ, k ≤ m →
      ∀ y₁ y₂ : ℝ, (k = 0 ∨ hKnot (k - 1) ≤ y₁) → (k = 0 ∨ hKnot (k - 1) ≤ y₂) →
        (k = m ∨ y₁ ≤ hKnot k) → (k = m ∨ y₂ ≤ hKnot k) →
        |HProf m y₁ - HProf m y₂| ≤ 2 * |y₁ - y₂| ∧
        |HProfAbs m y₁ - HProfAbs m y₂| ≤ (2 * m - 1 : ℝ) * |y₁ - y₂| := by
    intro k hkm y₁ y₂ hlo1 hlo2 hhi1 hhi2
    -- On this interval, every hinge j < m is purely linear:
    -- for j < k: y ≥ hKnot j (so active iff hSign j = 1)
    -- for j ≥ k: y ≤ hKnot j (so active iff hSign j = -1)
    have hlin : ∀ (w : ℕ → ℝ),
        (∑ j ∈ Finset.range m, w j * max 0 (hSign j * (y₁ - hKnot j))) -
        (∑ j ∈ Finset.range m, w j * max 0 (hSign j * (y₂ - hKnot j))) =
        (∑ j ∈ Finset.range m,
          if j < k then (if hSign j = 1 then w j else 0)
          else (if hSign j = -1 then -w j else 0)) * (y₁ - y₂) := by
      intro w
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j < m := Finset.mem_range.1 hj
      by_cases hjk : j < k
      · simp only [hjk, ↓reduceIte]
        have hk0 : k ≠ 0 := by omega
        have hle1 : hKnot j ≤ y₁ := le_trans (hKnot_strictMono.monotone (by omega)) (hlo1.resolve_left hk0)
        have hle2 : hKnot j ≤ y₂ := le_trans (hKnot_strictMono.monotone (by omega)) (hlo2.resolve_left hk0)
        by_cases hs : j = 2 ∨ j = 3
        · have hSj : hSign j = -1 := by simp [hSign, hs]
          rw [hSj]; norm_num
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
        · have hSj : hSign j = 1 := by simp [hSign, hs]
          rw [hSj]; norm_num
          rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · simp only [hjk, ↓reduceIte]
        have hkm' : k ≠ m := by omega
        have hge1 : y₁ ≤ hKnot j := le_trans (hhi1.resolve_left hkm') (hKnot_strictMono.monotone (by omega))
        have hge2 : y₂ ≤ hKnot j := le_trans (hhi2.resolve_left hkm') (hKnot_strictMono.monotone (by omega))
        by_cases hs : j = 2 ∨ j = 3
        · have hSj : hSign j = -1 := by simp [hSign, hs]
          rw [hSj]; norm_num
          rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
        · have hSj : hSign j = 1 := by simp [hSign, hs]
          rw [hSj]; norm_num
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    -- Compute the slope of HProf and HProfAbs explicitly for every k ≤ m!
    have hH_slope : ∀ r, 4 ≤ r → ∀ t ≤ r,
        |∑ j ∈ Finset.range r,
          if j < t then (if hSign j = 1 then hCoeff j else 0)
          else (if hSign j = -1 then -hCoeff j else 0)| ≤ 2 := by
      intro r hr t ht
      -- Split at 4! For j ≥ 4, hSign j = 1, so only j < t contributes hCoeff j = 2 * (-1)^(j+1).
      have hbase : ∀ t ≤ 4,
          (∑ j ∈ Finset.range 4,
            if j < t then (if hSign j = 1 then hCoeff j else 0)
            else (if hSign j = -1 then -hCoeff j else 0)) =
          match t with | 0 => 1 | 1 => -2 | 2 => 2 | 3 => -2 | _ => 1 := by
        intro t ht4
        interval_cases t <;>
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            hSign, hCoeff] <;> norm_num
      induction r, hr using Nat.le_induction generalizing t with
      | base =>
        rw [hbase t ht]
        interval_cases t <;> norm_num
      | succ r hr ih =>
        by_cases htr : t ≤ r
        · have hsr : hSign r = 1 := by simp [hSign, show r ≠ 2 by omega, show r ≠ 3 by omega]
          have hlast : (if r < t then (if hSign r = 1 then hCoeff r else 0)
              else (if hSign r = -1 then -hCoeff r else 0)) = 0 := by
            simp only [show ¬(r < t) by omega, ↓reduceIte, hsr]; norm_num
          rw [Finset.sum_range_succ, hlast, add_zero]
          exact ih t htr
        · have hteq : t = r + 1 := by omega
          subst hteq
          have hexact : ∀ s, 4 ≤ s →
              (∑ j ∈ Finset.range s,
                if j < s then (if hSign j = 1 then hCoeff j else 0)
                else (if hSign j = -1 then -hCoeff j else 0)) = (-1 : ℝ) ^ s := by
            intro s hs
            induction s, hs using Nat.le_induction with
            | base =>
              have := hbase 4 le_rfl
              norm_num at this ⊢; exact this
            | succ s hs ihs =>
              have hcongr : ∑ j ∈ Finset.range s,
                  (if j < s + 1 then (if hSign j = 1 then hCoeff j else 0)
                   else (if hSign j = -1 then -hCoeff j else 0)) =
                  ∑ j ∈ Finset.range s,
                  (if j < s then (if hSign j = 1 then hCoeff j else 0)
                   else (if hSign j = -1 then -hCoeff j else 0)) :=
                Finset.sum_congr rfl fun j hj => by
                  have := Finset.mem_range.1 hj
                  simp only [show j < s + 1 by omega, this, ↓reduceIte]
              have hsr : hSign s = 1 := by simp [hSign, show s ≠ 2 by omega, show s ≠ 3 by omega]
              rw [Finset.sum_range_succ, hcongr, ihs]
              simp only [show s < s + 1 by omega, hsr, ↓reduceIte]
              have hc : hCoeff s = 2 * (-1 : ℝ) ^ (s + 1) := by
                have hs' : s = (s - 4) + 4 := by omega
                have h4 : (-1 : ℝ) ^ (s - 4 + 1) = (-1 : ℝ) ^ (s + 1) := by
                  conv_rhs => rw [show s + 1 = (s - 4 + 1) + 4 by omega, pow_add]
                  norm_num
                conv_lhs => rw [hs']
                simp only [hCoeff, h4]
              rw [hc, pow_succ]; ring
          rw [hexact (r + 1) (by omega), abs_pow, abs_neg, abs_one, one_pow]
          norm_num
    have hHabs_slope : ∀ r, 4 ≤ r → ∀ t ≤ r,
        |∑ j ∈ Finset.range r,
          if j < t then (if hSign j = 1 then |hCoeff j| else 0)
          else (if hSign j = -1 then -|hCoeff j| else 0)| ≤ (2 * r - 1 : ℝ) := by
      intro r hr t ht
      have hbase : ∀ t ≤ 4,
          (∑ j ∈ Finset.range 4,
            if j < t then (if hSign j = 1 then |hCoeff j| else 0)
            else (if hSign j = -1 then -|hCoeff j| else 0)) =
          match t with | 0 => -7 | 1 => -4 | 2 => 0 | 3 => 4 | _ => 7 := by
        intro t ht4
        interval_cases t <;>
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            hSign, hCoeff] <;> norm_num
      induction r, hr using Nat.le_induction generalizing t with
      | base =>
        rw [hbase t ht]
        interval_cases t <;> norm_num
      | succ r hr ih =>
        by_cases htr : t ≤ r
        · have hsr : hSign r = 1 := by simp [hSign, show r ≠ 2 by omega, show r ≠ 3 by omega]
          have hlast : (if r < t then (if hSign r = 1 then |hCoeff r| else 0)
              else (if hSign r = -1 then -|hCoeff r| else 0)) = 0 := by
            simp only [show ¬(r < t) by omega, ↓reduceIte, hsr]; norm_num
          rw [Finset.sum_range_succ, hlast, add_zero]
          calc _ ≤ (2 * r - 1 : ℝ) := ih t htr
            _ ≤ (2 * (r + 1 : ℕ) - 1 : ℝ) := by push_cast; linarith
        · have hteq : t = r + 1 := by omega
          subst hteq
          have hexact : ∀ s, 4 ≤ s →
              (∑ j ∈ Finset.range s,
                if j < s then (if hSign j = 1 then |hCoeff j| else 0)
                else (if hSign j = -1 then -|hCoeff j| else 0)) = (2 * s - 1 : ℝ) := by
            intro s hs
            induction s, hs using Nat.le_induction with
            | base =>
              have := hbase 4 le_rfl
              norm_num at this ⊢; exact this
            | succ s hs ihs =>
              have hcongr : ∑ j ∈ Finset.range s,
                  (if j < s + 1 then (if hSign j = 1 then |hCoeff j| else 0)
                   else (if hSign j = -1 then -|hCoeff j| else 0)) =
                  ∑ j ∈ Finset.range s,
                  (if j < s then (if hSign j = 1 then |hCoeff j| else 0)
                   else (if hSign j = -1 then -|hCoeff j| else 0)) :=
                Finset.sum_congr rfl fun j hj => by
                  have := Finset.mem_range.1 hj
                  simp only [show j < s + 1 by omega, this, ↓reduceIte]
              have hsr : hSign s = 1 := by simp [hSign, show s ≠ 2 by omega, show s ≠ 3 by omega]
              rw [Finset.sum_range_succ, hcongr, ihs]
              simp only [show s < s + 1 by omega, hsr, ↓reduceIte]
              have habs : |hCoeff s| = 2 := by
                have hs' : s = (s - 4) + 4 := by omega
                conv_lhs => rw [hs']
                simp [hCoeff, abs_mul, abs_pow]
              rw [habs]; push_cast; ring
          rw [hexact (r + 1) (by omega), abs_of_nonneg (by push_cast; linarith)]
    constructor
    · unfold HProf
      rw [hlin hCoeff, abs_mul]
      exact mul_le_mul_of_nonneg_right (hH_slope m hm k hkm) (abs_nonneg _)
    · unfold HProfAbs
      rw [hlin (fun j => |hCoeff j|), abs_mul]
      exact mul_le_mul_of_nonneg_right (hHabs_slope m hm k hkm) (abs_nonneg _)
  -- Stitch interval-wise Lipschitz to global Lipschitz using a small induction on knots!
  have hstitch : ∀ (F : ℝ → ℝ) (M : ℝ), 0 ≤ M →
      (∀ k ≤ m, ∀ y₁ y₂, (k = 0 ∨ hKnot (k - 1) ≤ y₁) → (k = 0 ∨ hKnot (k - 1) ≤ y₂) →
        (k = m ∨ y₁ ≤ hKnot k) → (k = m ∨ y₂ ≤ hKnot k) → |F y₁ - F y₂| ≤ M * |y₁ - y₂|) →
      ∀ y₁ y₂ : ℝ, |F y₁ - F y₂| ≤ M * |y₁ - y₂| := by
    intro F M hM hpiece y₁ y₂
    wlog hle : y₁ ≤ y₂ generalizing y₁ y₂
    · rw [abs_sub_comm (F y₁), abs_sub_comm y₁]
      exact this y₂ y₁ (le_of_not_ge hle)
    -- Prove by induction on k ≤ m that for any a ≤ b with b ≤ hKnot k (or k = m), |F a - F b| ≤ M * (b - a)
    have haux : ∀ k ≤ m, ∀ a b, a ≤ b → (k = m ∨ b ≤ hKnot k) → |F a - F b| ≤ M * (b - a) := by
      intro k
      induction k with
      | zero =>
        intro hk a b hab hb
        have hb0 : b ≤ hKnot 0 := hb.resolve_left (by omega)
        have h1 := hpiece 0 hk a b (Or.inl rfl) (Or.inl rfl) (Or.inr (hab.trans hb0)) (Or.inr hb0)
        rwa [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.2 hab)] at h1
      | succ k ih =>
        intro hk a b hab hb
        by_cases ha : hKnot k ≤ a
        · have ha_hi : k + 1 = m ∨ a ≤ hKnot (k + 1) := by
            rcases hb with h | h; exact Or.inl h; exact Or.inr (hab.trans h)
          have h1 := hpiece (k + 1) hk a b (Or.inr ha) (Or.inr (ha.trans hab)) ha_hi hb
          rwa [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.2 hab)] at h1
        · push Not at ha
          by_cases hb' : b ≤ hKnot k
          · exact ih (by omega) a b hab (Or.inr hb')
          · push Not at hb'
            have h1 := ih (by omega) a (hKnot k) ha.le (Or.inr le_rfl)
            have h2 := hpiece (k + 1) hk (hKnot k) b (Or.inr le_rfl) (Or.inr hb'.le)
              (by rcases hb with h | h; exact Or.inl h; exact Or.inr (le_trans hb'.le h)) hb
            rw [abs_sub_comm (hKnot k) b, abs_of_nonneg (sub_nonneg.2 hb'.le)] at h2
            calc |F a - F b| = |(F a - F (hKnot k)) + (F (hKnot k) - F b)| := by ring_nf
              _ ≤ |F a - F (hKnot k)| + |F (hKnot k) - F b| := abs_add_le _ _
              _ ≤ M * (hKnot k - a) + M * (b - hKnot k) := add_le_add h1 h2
              _ = M * (b - a) := by ring
    have := haux m le_rfl y₁ y₂ hle (Or.inl rfl)
    rwa [abs_sub_comm y₁ y₂, abs_of_nonneg (sub_nonneg.2 hle)]
  -- Also prove (H5): HProfAbs m y ≥ 13 (monotonicity in m! HProfAbs m y ≥ HProfAbs 4 y ≥ 13!)
  have hge13 : ∀ y : ℝ, 13 ≤ HProfAbs m y := by
    intro y
    have hmono_m : ∀ r, 4 ≤ r → HProfAbs 4 y ≤ HProfAbs r y := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => exact le_rfl
      | succ r hr ih =>
        conv_rhs => unfold HProfAbs; rw [Finset.sum_range_succ]
        change HProfAbs 4 y ≤ HProfAbs r y + |hCoeff r| * max 0 (hSign r * (y - hKnot r))
        have hnn : 0 ≤ |hCoeff r| * max 0 (hSign r * (y - hKnot r)) :=
          mul_nonneg (abs_nonneg _) (le_max_left _ _)
        linarith
    have h4_ge13 : 13 ≤ HProfAbs 4 y := by
      simp only [HProfAbs, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        hCoeff, hSign, hKnot]
      norm_num
      have h0 : 0 ≤ max 0 y := le_max_left _ _
      have h1 : 0 ≤ max 0 (y - 1) := le_max_left _ _
      have h2 : 0 ≤ max 0 (-(y - 2)) := le_max_left _ _
      have h3 : 0 ≤ max 0 (-(y - 3)) := le_max_left _ _
      rcases le_total y 0 with hy0 | hy0
      · rw [max_eq_left hy0, max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        linarith
      · rcases le_total y 1 with hy1 | hy1
        · rw [max_eq_right hy0, max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
          linarith
        · rcases le_total y 2 with hy2 | hy2
          · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
              max_eq_right (by linarith)]
            linarith
          · rcases le_total y 3 with hy3 | hy3
            · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
                max_eq_right (by linarith)]
              linarith
            · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
                max_eq_left (by linarith)]
              linarith
    exact h4_ge13.trans (hmono_m m hm)
  -- And HProfAbs m (hKnot k) ≤ 2 m^2 - 4 m + 1 for all k < m!
  have hknot_ub : ∀ k < m, HProfAbs m (hKnot k) ≤ 2 * (m : ℝ) ^ 2 - 4 * m + 1 := by
    intro k hk
    -- Truncate at max 4 (k + 1) just like HProf_at_knot
    have htrunc : ∀ r, 4 ≤ r → k < r → HProfAbs r (hKnot k) = HProfAbs (max 4 (k + 1)) (hKnot k) := by
      intro r hr hkr
      induction r, hr using Nat.le_induction with
      | base => rw [show max 4 (k + 1) = 4 by omega]
      | succ r hr ih =>
        by_cases hkr' : k < r
        · have hsign : hSign r = 1 := by simp [hSign, show r ≠ 2 by omega, show r ≠ 3 by omega]
          have hlt : hKnot k < hKnot r := hKnot_strictMono hkr'
          have hmax : max 0 (hSign r * (hKnot k - hKnot r)) = 0 := by
            rw [hsign, one_mul]; exact max_eq_left (by linarith)
          conv_lhs => unfold HProfAbs; rw [Finset.sum_range_succ]
          change HProfAbs r (hKnot k) + |hCoeff r| * max 0 (hSign r * (hKnot k - hKnot r)) = _
          rw [hmax, mul_zero, add_zero, ih hkr']
        · have : k = r := by omega
          subst this; rw [show max 4 (k + 1) = k + 1 by omega]
    rw [htrunc m hm hk]
    have hquad_mono : ∀ a b : ℕ, 4 ≤ a → a ≤ b →
        2 * (a : ℝ) ^ 2 - 4 * a + 1 ≤ 2 * (b : ℝ) ^ 2 - 4 * b + 1 := by
      intro a b ha hab
      have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
      have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
      nlinarith
    by_cases hk4 : k < 4
    · rw [show max 4 (k + 1) = 4 by omega]
      have h4_le17 : HProfAbs 4 (hKnot k) ≤ 17 := by
        interval_cases k <;>
          simp only [HProfAbs, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            hCoeff, hSign, hKnot] <;> norm_num
      have h17 : (17 : ℝ) ≤ 2 * (m : ℝ) ^ 2 - 4 * m + 1 := by
        have := hquad_mono 4 m le_rfl hm; norm_num at this; exact this
      linarith
    · have hk_ge : 4 ≤ k := by omega
      rw [show max 4 (k + 1) = k + 1 by omega]
      have hkn : hKnot k = 2 * ((k + 1 : ℕ) : ℝ) - 5 := by
        simp [hKnot, hk4]; ring
      have hge_last : (2 * ((k + 1 : ℕ) : ℝ) - 5) ≤ hKnot k := hkn.ge
      have hval := (HProf_ge_last (m := k + 1) (by omega) hge_last).2
      rw [hkn, sub_self, mul_zero, add_zero] at hval
      rw [hkn, hval]
      exact hquad_mono (k + 1) m (by omega) (by omega)
  have hm_real : (4 : ℝ) ≤ m := Nat.cast_le.2 hm
  refine ⟨hstitch (HProf m) 2 (by norm_num) fun k hkm y₁ y₂ a b c d => (hslope k hkm y₁ y₂ a b c d).1,
    hstitch (HProfAbs m) (2 * m - 1) (by linarith)
      fun k hkm y₁ y₂ a b c d => (hslope k hkm y₁ y₂ a b c d).2,
    hge13, hknot_ub⟩

/-- **Full alternation with four or more hinges.** For every `m ≥ 4`, even or odd, and every closed
arc of directions `φ ∈ [α, β]` with `α < β < α + π`, there are `m` linear forms `l_i`, weights `u_i`
and directions `α = θ 0 < θ 1 < … < θ (m + 1) = β` such that `θ (i + 1)` is the only zero of `l_i`
on the arc and `f = ∑ u_i max 0 l_i` has strictly opposite signs at the two ends of each of the
`m + 1` sub-arcs. -/
theorem alternation_with_four_hinges (m : ℕ) (hm : 4 ≤ m) (α β : ℝ) (hαβ : α < β)
    (hβ : β < α + Real.pi) :
    ∃ (l : Fin m → (ℝ × ℝ) →ₗ[ℝ] ℝ) (u : Fin m → ℝ) (θ : Fin (m + 2) → ℝ),
      StrictMono θ ∧ θ 0 = α ∧ θ (Fin.last (m + 1)) = β ∧
      (∀ (i : Fin m), ∀ φ ∈ Set.Icc α β, l i (direction φ) = 0 ↔ φ = θ i.succ.castSucc) ∧
      ∀ a : Fin (m + 1), hingeSum u l (direction (θ a.castSucc)) *
        hingeSum u l (direction (θ a.succ)) < 0 := by
  let pA := direction α
  let pB := direction β
  have hdet : 0 < det2 pA pB := by
    rw [det2_direction]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- Linear forms l_i taking pA ↦ hSign i * (-2m - hKnot i), pB ↦ hSign i * (2m - hKnot i)
  let l : Fin m → (ℝ × ℝ) →ₗ[ℝ] ℝ := fun i =>
    linOfValues pA pB (hSign i.1 * (-2 * (m : ℝ) - hKnot i.1))
      (hSign i.1 * (2 * (m : ℝ) - hKnot i.1))
  let u : Fin m → ℝ := fun i => hCoeff i.1
  -- On chord pA pB lam, l i (chord pA pB lam) = hSign i * (4 m (lam - 1/2) - hKnot i)
  have hl_chord : ∀ (i : Fin m) (lam : ℝ),
      l i (chord pA pB lam) = hSign i.1 * (4 * (m : ℝ) * (lam - 1 / 2) - hKnot i.1) := by
    intro i lam
    simp only [l, chord, map_add, map_smul, smul_eq_mul, linOfValues_left hdet.ne',
      linOfValues_right hdet.ne']
    ring
  have hsum_chord : ∀ lam : ℝ,
      hingeSum u l (chord pA pB lam) = HProf m (4 * (m : ℝ) * (lam - 1 / 2)) := by
    intro lam
    simp only [hingeSum, HProf, hl_chord, u]
    exact Fin.sum_univ_eq_sum_range (fun k => hCoeff k * max 0 (hSign k * (4 * (m : ℝ) * (lam - 1 / 2) - hKnot k))) m
  -- Find θ_i ∈ (α, β) with arcParam α β (θ_i) = 1/2 + hKnot i / (4 m) by IVT!
  have hm_pos : (0 : ℝ) < m := by positivity
  have htarget_Ioo : ∀ i : Fin m, (1 / 2 : ℝ) + hKnot i.1 / (4 * m) ∈ Ioo 0 1 := by
    intro i
    have h0 : 0 ≤ hKnot i.1 := by
      unfold hKnot; split_ifs with h
      · exact Nat.cast_nonneg _
      · have hi4 : (4 : ℝ) ≤ i.1 := Nat.cast_le.2 (Nat.le_of_not_lt h)
        push_cast; linarith
    have hhi : hKnot i.1 ≤ 2 * (m : ℝ) - 5 := by
      calc hKnot i.1 ≤ hKnot (m - 1) := hKnot_strictMono.monotone (by omega)
        _ = 2 * (m : ℝ) - 5 := hKnot_last hm
    have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
    constructor
    · have : 0 ≤ hKnot i.1 / (4 * m) := div_nonneg h0 (by positivity)
      linarith
    · have : hKnot i.1 / (4 * m) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
  have hcont_arc : ContinuousOn (arcParam α β) (Icc α β) := by
    unfold arcParam
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun φ hφ =>
      (arcParam_denom_pos hαβ hβ hφ).ne'
  have hex_ang : ∀ i : Fin m, ∃ φ ∈ Ioo α β, arcParam α β φ = 1 / 2 + hKnot i.1 / (4 * m) := by
    intro i
    have ht := htarget_Ioo i
    have hivt := intermediate_value_Icc hαβ.le hcont_arc
    rw [arcParam_left hαβ hβ, arcParam_right hαβ hβ] at hivt
    obtain ⟨φ, hφIcc, hφeq⟩ := hivt ⟨ht.1.le, ht.2.le⟩
    refine ⟨φ, ⟨?_, ?_⟩, hφeq⟩
    · refine lt_of_le_of_ne hφIcc.1 fun h => ?_
      rw [← h, arcParam_left hαβ hβ] at hφeq; linarith [ht.1]
    · refine lt_of_le_of_ne hφIcc.2 fun h => ?_
      rw [h, arcParam_right hαβ hβ] at hφeq; linarith [ht.2]
  choose φ_inner hφ_Ioo hφ_eq using hex_ang
  let θ : Fin (m + 2) → ℝ := fun a =>
    if h0 : a.1 = 0 then α
    else if hm1 : a.1 = m + 1 then β
    else φ_inner ⟨a.1 - 1, by omega⟩
  have hθ0 : θ 0 = α := by simp [θ]
  have hθlast : θ (Fin.last (m + 1)) = β := by simp [θ]
  have hθ_inner : ∀ i : Fin m, θ i.succ.castSucc = φ_inner i := fun i => by
    dsimp [θ]
    split_ifs with h1
    · omega
    · rfl
  have hθIcc : ∀ a : Fin (m + 2), θ a ∈ Icc α β := fun a => by
    dsimp [θ]; split_ifs
    · exact ⟨le_rfl, hαβ.le⟩
    · exact ⟨hαβ.le, le_rfl⟩
    · exact ⟨(hφ_Ioo _).1.le, (hφ_Ioo _).2.le⟩
  have hθ_arc : ∀ a : Fin (m + 2), arcParam α β (θ a) =
      if a.1 = 0 then 0
      else if a.1 = m + 1 then 1
      else 1 / 2 + hKnot (a.1 - 1) / (4 * m) := by
    intro a; dsimp [θ]
    split_ifs with h1 h2
    · exact arcParam_left hαβ hβ
    · exact arcParam_right hαβ hβ
    · exact hφ_eq ⟨a.1 - 1, by omega⟩
  have hθ_strict : StrictMono θ := by
    intro a b hab
    -- Compare arcParam α β (θ a) < arcParam α β (θ b)
    have hlt_arc : arcParam α β (θ a) < arcParam α β (θ b) := by
      rw [hθ_arc a, hθ_arc b]
      split_ifs with ha0 hb0 hb1 hb0' hb1' ha1 hb0'' hb1''
      · omega
      · exact zero_lt_one
      · exact (htarget_Ioo ⟨b.1 - 1, by omega⟩).1
      · omega
      · omega
      · omega
      · omega
      · exact (htarget_Ioo ⟨a.1 - 1, by omega⟩).2
      · have hkn : hKnot (a.1 - 1) < hKnot (b.1 - 1) := hKnot_strictMono (by omega)
        have hdiv : hKnot (a.1 - 1) / (4 * m) < hKnot (b.1 - 1) / (4 * m) :=
          div_lt_div_of_pos_right hkn (by positivity)
        linarith
    by_contra hge
    push Not at hge
    have := (arcParam_strictMonoOn hαβ hβ).monotoneOn (hθIcc b) (hθIcc a) hge
    linarith
  refine ⟨l, u, θ, hθ_strict, hθ0, hθlast, ?_, ?_⟩
  · -- Zero characterization of l i on Icc α β
    intro i φ hφ
    obtain ⟨c, hc, hdir⟩ := direction_eq_scale_chord hαβ hβ hφ
    rw [hdir, map_smul, smul_eq_mul, hl_chord, hθ_inner]
    have hsi : hSign i.1 ≠ 0 := by unfold hSign; split_ifs <;> norm_num
    constructor
    · intro h0
      have h1 : 4 * (m : ℝ) * (arcParam α β φ - 1 / 2) - hKnot i.1 = 0 :=
        (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hc.ne')).resolve_left hsi
      have h2 : arcParam α β φ = 1 / 2 + hKnot i.1 / (4 * m) := by
        field_simp [hm_pos.ne'] at h1 ⊢; linarith
      rw [← hφ_eq i] at h2
      exact (arcParam_strictMonoOn hαβ hβ).injOn hφ ⟨(hφ_Ioo i).1.le, (hφ_Ioo i).2.le⟩ h2
    · rintro rfl
      rw [hφ_eq i]
      have : 4 * (m : ℝ) * (1 / 2 + hKnot i.1 / (4 * m) - 1 / 2) - hKnot i.1 = 0 := by
        field_simp [hm_pos.ne']; ring
      rw [this, mul_zero, mul_zero]
  · -- Strict sign alternation at θ a.castSucc and θ a.succ
    -- Show (-1 : ℝ) ^ (a.1 + 1) * HProf m (4m(arcParam (θ a) - 1/2)) > 0 for all a : Fin (m + 2)!
    have hsign_at : ∀ a : Fin (m + 2),
        0 < (-1 : ℝ) ^ (a.1 + 1) * hingeSum u l (direction (θ a)) := by
      intro a
      obtain ⟨c, hc, hdir⟩ := direction_eq_scale_chord hαβ hβ (hθIcc a)
      rw [hdir, hingeSum_smul u l hc.le, hsum_chord, hθ_arc a, mul_left_comm]
      refine mul_pos hc ?_
      split_ifs with h0 hm1
      · -- a = 0: y = -2m ≤ 0, H_m(-2m) = 1 - 2m < 0, (-1)^1 = -1 -> > 0!
        have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
        have hy : 4 * (m : ℝ) * (0 - 1 / 2) = -2 * m := by ring
        rw [hy, (HProf_le_zero hm (by linarith)).1, h0]
        norm_num; linarith
      · -- a = m + 1: y = 2m ≥ 2m - 5, (-1)^m H_m(2m) = 4 > 0, (-1)^(m+2) = (-1)^m -> 4 > 0!
        have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
        have hy : 4 * (m : ℝ) * (1 - 1 / 2) = 2 * m := by ring
        rw [hy, hm1, show m + 1 + 1 = m + 2 by omega, pow_add]
        have h3 := (HProf_ge_last hm (by linarith : (2 * m - 5 : ℝ) ≤ 2 * m)).1
        norm_num; linarith
      · -- 1 ≤ a ≤ m: y = hKnot (a - 1), H_m(y) = (-1)^(a - 1), (-1)^(a + 1) * (-1)^(a - 1) = 1 > 0!
        have hy : 4 * (m : ℝ) * (1 / 2 + hKnot (a.1 - 1) / (4 * m) - 1 / 2) = hKnot (a.1 - 1) := by
          field_simp [hm_pos.ne']; ring
        rw [hy, HProf_at_knot hm (by omega)]
        have hpow : (-1 : ℝ) ^ (a.1 + 1) * (-1 : ℝ) ^ (a.1 - 1) = 1 := by
          rw [← pow_add, show a.1 + 1 + (a.1 - 1) = 2 * a.1 by omega, pow_mul]; norm_num
        rw [hpow]; exact one_pos
    intro a
    have h1 := hsign_at a.castSucc
    have h2 := hsign_at a.succ
    have hpow2 : ((-1 : ℝ) ^ (a.1 + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hprod : ((-1 : ℝ) ^ (a.1 + 1) * hingeSum u l (direction (θ a.castSucc))) *
        ((-1 : ℝ) ^ (a.1 + 1 + 1) * hingeSum u l (direction (θ a.succ))) =
        -(((-1 : ℝ) ^ (a.1 + 1)) ^ 2 *
          (hingeSum u l (direction (θ a.castSucc)) * hingeSum u l (direction (θ a.succ)))) := by
      rw [pow_succ]; ring
    have hp := mul_pos h1 h2
    simp only [Fin.val_castSucc, Fin.val_succ] at hp
    rw [hprod, hpow2, one_mul] at hp
    linarith

end PlanarReluRobustTiedSectorSaturation
