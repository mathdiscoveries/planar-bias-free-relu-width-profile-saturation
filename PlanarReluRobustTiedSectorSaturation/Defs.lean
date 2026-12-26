/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.TFAE
public import Mathlib.Topology.Connected.Basic

/-!
# Definitions

Networks, linear sectors, the sign condition on the first layer, and robust attainment. These are
the definitions of `Challenge.lean`, word for word.
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped BigOperators Topology

noncomputable section

/-! ## Networks

A width profile is a function `w : ℕ → ℕ`. The layer that the text numbers `j ≥ 1`, of width `n_j`,
has width `w (j - 1)` here, so `w 0` is the first width `n₁`. A network of depth `L` has the index
`d = L - 1`: its widths are `w 0, …, w d`, and `w d` is the last width `n_L`. Values of `w` beyond
`d` are not used. -/

/-- Weight matrices for the width profile `w`. The matrix `W j` maps layer `j + 1` of the text, of
width `w j`, to layer `j + 2`, of width `w (j + 1)`; it is the text's `W_{j+2}`. A network with
index `d` uses `W 0, …, W (d - 1)`, the text's `W₂, …, W_L`. -/
abbrev Weights (w : ℕ → ℕ) : Type :=
  (j : ℕ) → Matrix (Fin (w (j + 1))) (Fin (w j)) ℝ

/-- One layer without bias: `x ↦ ReLU (M x)`, with `ReLU` the coordinatewise `max 0`. -/
def layer {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i => max 0 (M.mulVec x i)

/-- A first layer with arbitrary real rows `(A i 0, A i 1)`:
`z ↦ (max 0 (A i 0 * z.1 + A i 1 * z.2))_i`. -/
def planarLayer {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ) (z : ℝ × ℝ) : Fin n → ℝ :=
  fun i => max 0 (A i 0 * z.1 + A i 1 * z.2)

/-- The rows of `A` are pairwise non-parallel: no row is zero, and no two rows with different
indices are linearly dependent (parallel or antiparallel). -/
def NonParallel {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ) : Prop :=
  (∀ i, A i ≠ 0) ∧ ∀ i j, i ≠ j → A i 0 * A j 1 ≠ A i 1 * A j 0

/-- The first layer in canonical form, `h₁(x, y)_i = max 0 (s_i (y - t_i x))`. The theorems use it
for strictly increasing slopes `t` and signs `s i ∈ {1, -1}`. -/
def firstLayer {n : ℕ} (t s : Fin n → ℝ) (z : ℝ × ℝ) : Fin n → ℝ :=
  fun i => max 0 (s i * (z.2 - t i * z.1))

/-- The layers above the first one. If `x` is the output of the first layer, `hiddenLayer w W x j` is
the output of layer `j + 1` of the text: `hiddenLayer w W x 0 = x` and
`hiddenLayer w W x (j + 1) = ReLU (W j (hiddenLayer w W x j))`. -/
def hiddenLayer (w : ℕ → ℕ) (W : Weights w) (x : Fin (w 0) → ℝ) : (j : ℕ) → Fin (w j) → ℝ
  | 0 => x
  | j + 1 => layer (W j) (hiddenLayer w W x j)

/-- The readout `cᵀ h_L` of the last layer, `L = d + 1`, as a function of the output `x` of the
first layer. -/
def readout (w : ℕ → ℕ) (W : Weights w) (d : ℕ) (c : Fin (w d) → ℝ) (x : Fin (w 0) → ℝ) : ℝ :=
  ∑ i, c i * hiddenLayer w W x d i

/-- The network `f = cᵀ h_L : ℝ² → ℝ` of depth `L = d + 1` with canonical first layer `(t, s)`,
weights `W 0, …, W (d - 1)` and readout vector `c`. -/
def net (w : ℕ → ℕ) (t s : Fin (w 0) → ℝ) (W : Weights w) (d : ℕ) (c : Fin (w d) → ℝ)
    (z : ℝ × ℝ) : ℝ :=
  readout w W d c (firstLayer t s z)

/-- The network of depth `L = d + 1` whose first layer has the arbitrary real rows of `A`. -/
def generalNet (w : ℕ → ℕ) (A : Matrix (Fin (w 0)) (Fin 2) ℝ) (W : Weights w) (d : ℕ)
    (c : Fin (w d) → ℝ) (z : ℝ × ℝ) : ℝ :=
  readout w W d c (planarLayer A z)

/-! ## Linear sectors -/

/-- The unit circle `S¹` in `ℝ²`. -/
def unitCircle : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 = 1}

/-- The break points of `f`: the points `p` of `S¹` such that `f` agrees with no linear form
`ℓ : ℝ² → ℝ` on a neighbourhood of `p` in `S¹`. A neighbourhood of `p` in `S¹` contains an open arc
around `p`, and every open arc around `p` is one. -/
def breakPoints (f : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ unitCircle ∧ ¬ ∃ l : (ℝ × ℝ) →ₗ[ℝ] ℝ, ∀ᶠ z in 𝓝[unitCircle] p, f z = l z}

/-- The number `N(f)` of linear sectors: the number of break points, or `1` if there are none.
`Set.ncard` counts an infinite set as `0`, so the theorems also say that the break points of the
networks are finitely many. -/
def sectors (f : ℝ × ℝ → ℝ) : ℕ :=
  max 1 (breakPoints f).ncard

/-- The point `(cos φ, sin φ)` of `S¹`. -/
def direction (φ : ℝ) : ℝ × ℝ := (Real.cos φ, Real.sin φ)

/-- The rotation of `ℝ²` by the angle `θ`. -/
def rotate (θ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * z.1 - Real.sin θ * z.2, Real.sin θ * z.1 + Real.cos θ * z.2)

/-! ## The sign condition on the first layer

Signs are indexed from `0`: the text's `s_{k+1}` is `signExt hn s k`, for `k ≥ 0`. -/

/-- The antiperiodic extension of the signs, `signExt hn s (k + n) = -signExt hn s k`, with
`signExt hn s k = s k` for `k < n`. -/
def signExt {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k / n) * s ⟨k % n, Nat.mod_lt k hn⟩

/-- The index `k` is a mark: the extended sign changes from `k` to `k + 1`. This depends only on
`k` modulo `n`. -/
def Mark {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) (k : ℕ) : Prop :=
  signExt hn s k ≠ signExt hn s (k + 1)

open scoped Classical in
/-- The marks modulo `n`, by their representatives in `{0, …, n - 1}`. -/
def marks {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) : Finset ℕ :=
  (Finset.range n).filter fun k => Mark hn s k

/-- For a mark `k`, this says that `g` is the cyclic distance from `k` to the next mark: `g ≥ 1`,
the index `k + g` is a mark, and no index strictly between `k` and `k + g` is one. When `k` is the
only mark modulo `n`, the distance is `n`. -/
def IsGap {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) (k g : ℕ) : Prop :=
  0 < g ∧ Mark hn s (k + g) ∧ ∀ e, 0 < e → e < g → ¬ Mark hn s (k + e)

open scoped Classical in
/-- The count `E(s)` of even cyclic distances: the number of marks modulo `n` whose distance to the
next mark is even. -/
def evenGaps {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) : ℕ :=
  ((marks hn s).filter fun k => ∃ g, Even g ∧ IsGap hn s k g).card

/-- The criterion on the first layer: `n` is even and `E(s) ≥ 3`. -/
def Qualifies {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) : Prop :=
  Even n ∧ 3 ≤ evenGaps hn s

/-! ## Bounds, attainment and tying -/

/-- The universal bound `2 n₁ ∏_{j=2}^{L} (n_j + 1)`, for `L = d + 1`. -/
def fullBound (w : ℕ → ℕ) (d : ℕ) : ℕ :=
  2 * w 0 * ∏ i ∈ Finset.range d, (w (i + 1) + 1)

/-- The sector counts of all networks of depth `L = d + 1` with width profile `w` and the fixed
first layer `(t, s)`. The weights and the readout are arbitrary. -/
def counts (w : ℕ → ℕ) (t s : Fin (w 0) → ℝ) (d : ℕ) : Set ℕ :=
  {N | ∃ (W : Weights w) (c : Fin (w d) → ℝ), sectors (net w t s W d c) = N}

/-- Robust attainment of the count `N` at the centers `W₀, c₀`: for some `ε > 0`, every network
whose used weights `W 0, …, W (d - 1)` and readout `c` differ from the centers by less than `ε` in
each entry has exactly `N` sectors. The perturbed matrices vary independently and their ranks are
not constrained. -/
def RobustAt (w : ℕ → ℕ) (t s : Fin (w 0) → ℝ) (d : ℕ) (W₀ : Weights w) (c₀ : Fin (w d) → ℝ)
    (N : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (W : Weights w) (c : Fin (w d) → ℝ),
    (∀ j, j < d → ∀ a b, |W j a b - W₀ j a b| < ε) → (∀ i, |c i - c₀ i| < ε) →
      sectors (net w t s W d c) = N

/-- The width profile `(n, k, k, …)`: first width `n`, all later widths `k`. -/
def tiedWidth (n k : ℕ) : ℕ → ℕ
  | 0 => n
  | _ + 1 => k

/-- The weights obtained from `W` by multiplying column `i` of the first matrix `W 0` by `α i` and
moving it to position `σ i`. The other matrices are unchanged. -/
def absorb {w : ℕ → ℕ} (σ : Equiv.Perm (Fin (w 0))) (α : Fin (w 0) → ℝ) (W : Weights w) :
    Weights w
  | 0 => fun a b => W 0 a (σ.symm b) * α (σ.symm b)
  | j + 1 => W (j + 1)

/-- The signed combination `f(z) = ∑ i, u i * max 0 (l i z)` of `m` hinges. -/
def hingeSum {m : ℕ} (u : Fin m → ℝ) (l : Fin m → (ℝ × ℝ) →ₗ[ℝ] ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ i, u i * max 0 (l i z)

end

end PlanarReluRobustTiedSectorSaturation
