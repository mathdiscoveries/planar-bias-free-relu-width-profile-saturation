/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.NarrowOneTwo

/-!
# Exact narrow-width bound for intermediate width three (Theorem 2(II.4))

The upper bound is `intermediate_width_three_ub` (Proposition 3.3(4)). For the attainment one bridge
of width three (`narrowStep_three`) serves every position of the narrow layer, so the two cases of
Section 6.4 need no separate treatment.
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped BigOperators Topology
open Set

/-- **Intermediate width three.** Let the depth be `L = d + 1` with positive widths, strictly
increasing slopes and signs `±1`, and let `n_j = w (q + 1) = 3` for an intermediate layer,
`j = q + 2 ≤ L - 1`. Every network has at most
`4 n₁ ∏_{r=2}^{j-1} (n_r + 1) (1 + ∏_{r=j+1}^{L} (n_r + 1))` sectors. If `n₁` is even with
`E(s) ≥ 3`, every other intermediate width is at least `4` and the last width is at least `2`, this
count is attained robustly at centers whose matrices all have rank two. -/
theorem intermediate_width_three (w : ℕ → ℕ) (d q : ℕ) (hq : q + 1 < d)
    (hw : ∀ j, j ≤ d → 0 < w j) (t s : Fin (w 0) → ℝ) (ht : StrictMono t)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h3 : w (q + 1) = 3) :
    (∀ (W : Weights w) (c : Fin (w d) → ℝ), sectors (net w t s W d c) ≤
      4 * w 0 * (∏ i ∈ Finset.range q, (w (i + 1) + 1)) *
        (1 + ∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1))) ∧
    (Qualifies (hw 0 (Nat.zero_le d)) s → (∀ i, 1 ≤ i → i < d → i ≠ q + 1 → 4 ≤ w i) →
      2 ≤ w d →
      ∃ (W₀ : Weights w) (c₀ : Fin (w d) → ℝ), (∀ j, j < d → (W₀ j).rank = 2) ∧
        RobustAt w t s d W₀ c₀ (4 * w 0 * (∏ i ∈ Finset.range q, (w (i + 1) + 1)) *
          (1 + ∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1)))) := by
  refine ⟨fun W c => intermediate_width_three_ub w d q hq hw t s ht h3 W c,
    fun hq_s h4 hlast => ?_⟩
  have harith : ∀ a b N : ℕ, 2 * a * b * (2 * N + 2) = 4 * a * b * (1 + N) := fun a b N => by ring
  have h := robustAt_of_bridge w d q hq hw t s ht hs hq_s h4 hlast (fun N => 2 * N + 2)
    (fun hvmin hv hvp hvn hξ => narrowStep_three h3 hvmin hv hvp hvn hξ)
    fun W c => by
      rw [harith]
      exact intermediate_width_three_ub w d q hq hw t s ht h3 W c
  rwa [harith] at h

end PlanarReluRobustTiedSectorSaturation
