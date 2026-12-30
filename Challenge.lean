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
# Width profiles and linear sectors of planar ReLU networks without bias: the statements

A planar ReLU network without bias divides the circle of directions into linear sectors. The
theorems below bound their number and say for which first layers and widths the bound is attained.
For a first layer with `n₁` even and `E(s) ≥ 3` they also give the exact maximum when one layer is
too narrow and the other widths are large enough, and weights that attain the bound at every depth
with one recurrent matrix. The definitions come first. The proofs in this file are placeholders.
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

/-! ## The compared theorems -/

/-- **Main theorem.** Fix a depth `L = d + 1 ≥ 2`, positive widths `w 0, …, w d`, slopes
`t` in strictly increasing order and signs `s i ∈ {1, -1}`.

1. *Universal bound.* Every network has finitely many break points and at most
   `2 n₁ ∏_{j=2}^{L} (n_j + 1)` sectors.
2. *Classification.* The following are equivalent: (W) `n₁` is even with `E(s) ≥ 3`, every
   intermediate width is at least `4`, and the last width is at least `2`; (U) some weights and
   readout attain the universal bound; (R) the bound is attained robustly at centers whose
   matrices all have rank two.
3. *One narrow layer.* Let `n₁` be even with `E(s) ≥ 3`. The greatest sector count over all weights
   and readouts is
   * `3 n₁ ∏_{r=2}^{L-1} (n_r + 1)` if `n_L = 1` and the intermediate widths are at least `4`;
   * `3 A` if an intermediate width `n_j` is `1` and the intermediate widths before it are at
     least `4`, whatever the later widths;
   * `2 A (2 + P)` if an intermediate width `n_j` is `2`, the other intermediate widths are at least
     `4`, and `n_L ≥ 2`;
   * `4 A (1 + P)` if an intermediate width `n_j` is `3`, under the same conditions.

   Here `A = n₁ ∏_{r=2}^{j-1} (n_r + 1)` and `P = ∏_{r=j+1}^{L} (n_r + 1)`, and `n_j = w (q + 1)`.
4. *All-depth tying.* For every recurrent width `k ≥ 4`, even or odd: `n₁` is even with `E(s) ≥ 3`
   if and only if there are a rank-two entry matrix, a single rank-two recurrent matrix, a readout
   and one radius `ε > 0` such that, at every depth `L = e + 2 ≥ 2`, all weights and readouts within
   `ε` of them in each entry give exactly `2 n₁ (k + 1)^(L-1)` sectors. -/
theorem planar_sector_saturation (w : ℕ → ℕ) (d : ℕ) (hd : 1 ≤ d) (hw : ∀ j, j ≤ d → 0 < w j)
    (t s : Fin (w 0) → ℝ) (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (∀ (W : Weights w) (c : Fin (w d) → ℝ),
      (breakPoints (net w t s W d c)).Finite ∧ sectors (net w t s W d c) ≤ fullBound w d) ∧
    List.TFAE [
      Qualifies (hw 0 (Nat.zero_le d)) s ∧ (∀ i, 1 ≤ i → i < d → 4 ≤ w i) ∧ 2 ≤ w d,
      ∃ (W : Weights w) (c : Fin (w d) → ℝ), sectors (net w t s W d c) = fullBound w d,
      ∃ (W₀ : Weights w) (c₀ : Fin (w d) → ℝ),
        (∀ j, j < d → (W₀ j).rank = 2) ∧ RobustAt w t s d W₀ c₀ (fullBound w d)] ∧
    (Qualifies (hw 0 (Nat.zero_le d)) s →
      (∀ e, d = e + 1 → w d = 1 → (∀ i, 1 ≤ i → i < d → 4 ≤ w i) →
        IsGreatest (counts w t s d) (3 * (w 0 * ∏ i ∈ Finset.range e, (w (i + 1) + 1)))) ∧
      ∀ q, q + 1 < d →
        (w (q + 1) = 1 → (∀ i, 1 ≤ i → i ≤ q → 4 ≤ w i) →
          IsGreatest (counts w t s d) (3 * (w 0 * ∏ i ∈ Finset.range q, (w (i + 1) + 1)))) ∧
        ((∀ i, 1 ≤ i → i < d → i ≠ q + 1 → 4 ≤ w i) → 2 ≤ w d →
          (w (q + 1) = 2 → IsGreatest (counts w t s d)
            (2 * (w 0 * ∏ i ∈ Finset.range q, (w (i + 1) + 1)) *
              (2 + ∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1)))) ∧
          (w (q + 1) = 3 → IsGreatest (counts w t s d)
            (4 * (w 0 * ∏ i ∈ Finset.range q, (w (i + 1) + 1)) *
              (1 + ∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1)))))) ∧
    ∀ k, 4 ≤ k →
      (Qualifies (hw 0 (Nat.zero_le d)) s ↔
        ∃ (Win : Matrix (Fin k) (Fin (w 0)) ℝ) (Wrec : Matrix (Fin k) (Fin k) ℝ)
          (v : Fin k → ℝ) (ε : ℝ), Win.rank = 2 ∧ Wrec.rank = 2 ∧ 0 < ε ∧
          ∀ (e : ℕ) (W : Weights (tiedWidth (w 0) k)) (c : Fin k → ℝ),
            (∀ a b, |W 0 a b - Win a b| < ε) →
            (∀ j, j < e → ∀ a b, |W (j + 1) a b - Wrec a b| < ε) →
            (∀ i, |c i - v i| < ε) →
              sectors (net (tiedWidth (w 0) k) t s W (e + 1) c) = 2 * w 0 * (k + 1) ^ (e + 1)) := by
  sorry

/-- **Widths-only classification.** For a depth `L = d + 1 ≥ 2` and positive widths `w 0, …, w d`,
some network of this width profile whose first layer has pairwise non-parallel rows attains
`2 n₁ ∏_{j=2}^{L} (n_j + 1)` sectors if and only if `n₁` is even and at least `6`, every
intermediate width is at least `4`, and the last width is at least `2`. -/
theorem widths_only_classification (w : ℕ → ℕ) (d : ℕ) (hd : 1 ≤ d)
    (hw : ∀ j, j ≤ d → 0 < w j) :
    (∃ (A : Matrix (Fin (w 0)) (Fin 2) ℝ) (W : Weights w) (c : Fin (w d) → ℝ),
      NonParallel A ∧ sectors (generalNet w A W d c) = fullBound w d) ↔
    Even (w 0) ∧ 6 ≤ w 0 ∧ (∀ i, 1 ≤ i → i < d → 4 ≤ w i) ∧ 2 ≤ w d := by
  sorry

/-- **Marks and gaps.** Let `n ≥ 1` and let `s` be a sign vector of length `n`. The number of marks
modulo `n` is odd and at most `n`. Each mark `k` has exactly one distance `g k` to the next mark, at
most `n`, and these distances sum to `n`. If `n` is even, then `E(s)` is odd, so `E(s) = 1` when
`E(s) ≥ 3` fails. If `E(s) ≥ 3`, then `n ≥ 6`. For `n = 6`, `E(s) ≥ 3` holds exactly when there are
three marks and all three distances are `2`. -/
theorem marks_and_gaps (n : ℕ) (hn : 0 < n) (s : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    Odd (marks hn s).card ∧ (marks hn s).card ≤ n ∧
    (∃ g : ℕ → ℕ, (∀ k ∈ marks hn s, g k ≤ n ∧ ∀ g', IsGap hn s k g' ↔ g' = g k) ∧
      ∑ k ∈ marks hn s, g k = n) ∧
    (Even n → Odd (evenGaps hn s) ∧ (¬ 3 ≤ evenGaps hn s → evenGaps hn s = 1)) ∧
    (3 ≤ evenGaps hn s → 6 ≤ n) ∧
    (n = 6 → (3 ≤ evenGaps hn s ↔
      (marks hn s).card = 3 ∧ ∀ k ∈ marks hn s, IsGap hn s k 2)) := by
  sorry

/-- **Single-matrix tying.** Let all widths equal `n ≥ 1`, so that one `n × n` matrix can serve as
every `W₂, …, W_L`; let the slopes be strictly increasing and the signs `±1`.

1. If one matrix `M` used at every layer attains `2 n (n + 1)^(L-1)` sectors at some depth
   `L = e + 2 ≥ 2` with some readout, then `n` is even, `n ≥ 6` and `E(s) ≥ 3`.
2. If `n` is even and `E(s) ≥ 3`, there are a rank-two `M`, a readout `v` and one radius `ε > 0`
   such that, at every depth `L = e + 2 ≥ 2`, all weights within `ε` of `M` and all readouts within
   `ε` of `v` in each entry give exactly `2 n (n + 1)^(L-1)` sectors. -/
theorem single_matrix_tying (n : ℕ) (hn : 0 < n) (t s : Fin n → ℝ) (ht : StrictMono t)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ((∃ (e : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
        sectors (net (fun _ => n) t s (fun _ => M) (e + 1) v) = 2 * n * (n + 1) ^ (e + 1)) →
      Even n ∧ 6 ≤ n ∧ 3 ≤ evenGaps hn s) ∧
    (Qualifies hn s →
      ∃ (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (ε : ℝ), M.rank = 2 ∧ 0 < ε ∧
        ∀ (e : ℕ) (W : Weights fun _ => n) (c : Fin n → ℝ),
          (∀ j, j ≤ e → ∀ a b, |W j a b - M a b| < ε) → (∀ i, |c i - v i| < ε) →
            sectors (net (fun _ => n) t s W (e + 1) c) = 2 * n * (n + 1) ^ (e + 1)) := by
  sorry

/-- **Recurrent tying with a free last width.** Let `n ≥ 1`, `k ≥ 4` and `m ≥ 2`, with strictly
increasing slopes and signs `±1`. The networks here have depth `L = e + 3 ≥ 3` and widths
`(n, k, …, k, m)`: the first layer, then layers `2, …, L - 1` of width `k` with the matrices
`W 0, …, W e`, then a last layer of width `m` with the matrix `V`, then the readout `c`. The number
`n` is even with `E(s) ≥ 3` if and only if there are rank-two matrices `Win`, `Wrec`, `Wout`, a
readout `v` and one radius `ε > 0` such that, at every such depth, all weights and readouts within
`ε` of these in each entry give exactly `2 n (k + 1)^(L-2) (m + 1)` sectors. -/
theorem recurrent_tying_free_last_width (n k m : ℕ) (hn : 0 < n) (hk : 4 ≤ k) (hm : 2 ≤ m)
    (t s : Fin n → ℝ) (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    Qualifies hn s ↔
      ∃ (Win : Matrix (Fin k) (Fin n) ℝ) (Wrec : Matrix (Fin k) (Fin k) ℝ)
        (Wout : Matrix (Fin m) (Fin k) ℝ) (v : Fin m → ℝ) (ε : ℝ),
        Win.rank = 2 ∧ Wrec.rank = 2 ∧ Wout.rank = 2 ∧ 0 < ε ∧
        ∀ (e : ℕ) (W : Weights (tiedWidth n k)) (V : Matrix (Fin m) (Fin k) ℝ) (c : Fin m → ℝ),
          (∀ a b, |W 0 a b - Win a b| < ε) →
          (∀ j, j < e → ∀ a b, |W (j + 1) a b - Wrec a b| < ε) →
          (∀ a b, |V a b - Wout a b| < ε) →
          (∀ i, |c i - v i| < ε) →
            sectors (fun z => ∑ i, c i *
                layer V (hiddenLayer (tiedWidth n k) W (firstLayer t s z) (e + 1)) i) =
              2 * n * (k + 1) ^ (e + 1) * (m + 1) := by
  sorry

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
  sorry

/-- **Last width one.** Let the depth be `L = e + 2 ≥ 2` with positive widths, strictly increasing
slopes, signs `±1` and `n_L = 1`. Every network has at most `3 n₁ ∏_{j=2}^{L-1} (n_j + 1)` sectors,
which is three quarters of the universal bound. If `n₁` is even with `E(s) ≥ 3` and every
intermediate width is at least `4`, this count is attained robustly at centers whose last matrix has
rank one and whose other matrices have rank two. -/
theorem last_width_one (w : ℕ → ℕ) (e : ℕ) (hw : ∀ j, j ≤ e + 1 → 0 < w j)
    (t s : Fin (w 0) → ℝ) (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h1 : w (e + 1) = 1) :
    (∀ (W : Weights w) (c : Fin (w (e + 1)) → ℝ), sectors (net w t s W (e + 1) c) ≤
      3 * w 0 * ∏ i ∈ Finset.range e, (w (i + 1) + 1)) ∧
    4 * (3 * w 0 * ∏ i ∈ Finset.range e, (w (i + 1) + 1)) = 3 * fullBound w (e + 1) ∧
    (Qualifies (hw 0 (Nat.zero_le (e + 1))) s → (∀ i, 1 ≤ i → i ≤ e → 4 ≤ w i) →
      ∃ (W₀ : Weights w) (c₀ : Fin (w (e + 1)) → ℝ),
        (∀ j, j < e → (W₀ j).rank = 2) ∧ (W₀ e).rank = 1 ∧
        RobustAt w t s (e + 1) W₀ c₀ (3 * w 0 * ∏ i ∈ Finset.range e, (w (i + 1) + 1))) := by
  sorry

/-- **Intermediate width one.** Let the depth be `L = d + 1` with positive widths, strictly
increasing slopes and signs `±1`, and let `n_j = w (q + 1) = 1` for an intermediate layer,
`j = q + 2 ≤ L - 1`. Every network has at most `3 n₁ ∏_{r=2}^{j-1} (n_r + 1)` sectors, whatever the
later widths. If `n₁` is even with `E(s) ≥ 3` and every intermediate width before layer `j` is at
least `4`, this count is attained robustly at some centers. -/
theorem intermediate_width_one (w : ℕ → ℕ) (d q : ℕ) (hq : q + 1 < d)
    (hw : ∀ j, j ≤ d → 0 < w j) (t s : Fin (w 0) → ℝ) (ht : StrictMono t)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h1 : w (q + 1) = 1) :
    (∀ (W : Weights w) (c : Fin (w d) → ℝ), sectors (net w t s W d c) ≤
      3 * w 0 * ∏ i ∈ Finset.range q, (w (i + 1) + 1)) ∧
    (Qualifies (hw 0 (Nat.zero_le d)) s → (∀ i, 1 ≤ i → i ≤ q → 4 ≤ w i) →
      ∃ (W₀ : Weights w) (c₀ : Fin (w d) → ℝ),
        RobustAt w t s d W₀ c₀ (3 * w 0 * ∏ i ∈ Finset.range q, (w (i + 1) + 1))) := by
  sorry

/-- **Intermediate width two.** Let the depth be `L = d + 1` with positive widths, strictly
increasing slopes and signs `±1`, and let `n_j = w (q + 1) = 2` for an intermediate layer,
`j = q + 2 ≤ L - 1`. Every network has at most
`2 n₁ ∏_{r=2}^{j-1} (n_r + 1) (2 + ∏_{r=j+1}^{L} (n_r + 1))` sectors. If `n₁` is even with
`E(s) ≥ 3`, every other intermediate width is at least `4` and the last width is at least `2`, this
count is attained robustly at centers whose matrices all have rank two. -/
theorem intermediate_width_two (w : ℕ → ℕ) (d q : ℕ) (hq : q + 1 < d)
    (hw : ∀ j, j ≤ d → 0 < w j) (t s : Fin (w 0) → ℝ) (ht : StrictMono t)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h2 : w (q + 1) = 2) :
    (∀ (W : Weights w) (c : Fin (w d) → ℝ), sectors (net w t s W d c) ≤
      2 * w 0 * (∏ i ∈ Finset.range q, (w (i + 1) + 1)) *
        (2 + ∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1))) ∧
    (Qualifies (hw 0 (Nat.zero_le d)) s → (∀ i, 1 ≤ i → i < d → i ≠ q + 1 → 4 ≤ w i) →
      2 ≤ w d →
      ∃ (W₀ : Weights w) (c₀ : Fin (w d) → ℝ), (∀ j, j < d → (W₀ j).rank = 2) ∧
        RobustAt w t s d W₀ c₀ (2 * w 0 * (∏ i ∈ Finset.range q, (w (i + 1) + 1)) *
          (2 + ∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1)))) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- **Depth one.** For `n ≥ 1`, strictly increasing slopes, signs `±1` and a readout `c` with no
zero entry, `cᵀ h₁` has exactly `2 n` sectors. -/
theorem depth_one_sectors (n : ℕ) (hn : 0 < n) (t s c : Fin n → ℝ) (ht : StrictMono t)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hc : ∀ i, c i ≠ 0) :
    sectors (fun z => ∑ i, c i * firstLayer t s z i) = 2 * n := by
  sorry

/-- **Regularity.** Every network, with an arbitrary first layer `A` or a canonical one with
arbitrary real `t` and `s`, is continuous and positively homogeneous of degree one. -/
theorem network_regularity (w : ℕ → ℕ) (A : Matrix (Fin (w 0)) (Fin 2) ℝ)
    (t s : Fin (w 0) → ℝ) (W : Weights w) (d : ℕ) (c : Fin (w d) → ℝ) :
    (Continuous (generalNet w A W d c) ∧
      ∀ (r : ℝ) (z : ℝ × ℝ), 0 ≤ r → generalNet w A W d c (r • z) = r * generalNet w A W d c z) ∧
    (Continuous (net w t s W d c) ∧
      ∀ (r : ℝ) (z : ℝ × ℝ), 0 ≤ r → net w t s W d c (r • z) = r * net w t s W d c z) := by
  sorry

/-- **Sectors as maximal arcs.** For a continuous `f` with finitely many break points, `sectors f`
is the number of maximal connected subsets of `S¹` on which `f` agrees with a single linear form. -/
theorem sectors_eq_maximal_arcs (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (hfin : (breakPoints f).Finite) :
    sectors f = {J : Set (ℝ × ℝ) | Maximal (fun J' => J' ⊆ unitCircle ∧ IsConnected J' ∧
      ∃ l : (ℝ × ℝ) →ₗ[ℝ] ℝ, Set.EqOn f l J') J}.ncard := by
  sorry

end

end PlanarReluRobustTiedSectorSaturation
