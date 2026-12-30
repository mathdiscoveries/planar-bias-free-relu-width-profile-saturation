/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.MaximalArcs
public import PlanarReluRobustTiedSectorSaturation.NarrowOneTwo
public import PlanarReluRobustTiedSectorSaturation.NarrowThree

/-!
# Main theorems: classification, narrow-width bounds, and depth-independent recurrent tying

Proves the remaining top-level theorems of `Challenge.lean`:
- `single_matrix_tying` (Theorem 1(III.2));
- `recurrent_tying_free_last_width` (Theorem 1(III.3));
- `planar_sector_saturation` (Theorem 1(I–III.1), and the exact maxima of Theorem 2(II.1–II.4) for a
  first layer with `n₁` even and `E(s) ≥ 3`);
- `widths_only_classification` (Corollary 1).

Together with the theorems already proved in imported modules, all 17 theorems of `Challenge.lean`
are exported from `PlanarReluRobustTiedSectorSaturation`.
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped BigOperators Topology
open Set

/-- A layer does not see how its widths are written; used to read a network with a separate last
matrix as one of the standard form. -/
theorem layer_heq_of_heq {a b a' b' : ℕ} (ha : a = a') (hb : b = b') {M : Matrix (Fin b) (Fin a) ℝ}
    {M' : Matrix (Fin b') (Fin a') ℝ} {x : Fin a → ℝ} {x' : Fin a' → ℝ} (hM : HEq M M')
    (hx : HEq x x') : HEq (layer M x) (layer M' x') := by
  subst ha
  subst hb
  cases hM
  cases hx
  rfl

/-- The same for the readout sum. -/
theorem sum_mul_eq_of_heq {a b : ℕ} (h : a = b) {u x : Fin a → ℝ} {u' x' : Fin b → ℝ}
    (hu : HEq u u') (hx : HEq x x') : ∑ i, u i * x i = ∑ i, u' i * x' i := by
  subst h
  cases hu
  cases hx
  rfl

/-! ## Theorem 1(III.2): `single_matrix_tying` -/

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
  constructor
  · rintro ⟨e, M, v, hsat⟩
    have hfb : fullBound (fun _ => n) (e + 1) = 2 * n * (n + 1) ^ (e + 1) := by
      simp [fullBound]
    have hq := qualifies_of_saturation (fun _ => n) (e + 1) (by omega) (fun _ _ => hn)
      t s ht hs (fun _ => M) v (by rwa [hfb])
    exact ⟨hq.1, (marks_and_gaps n hn s hs).2.2.2.2.1 hq.2, hq.2⟩
  · intro hq
    have hn6 : 6 ≤ n := (marks_and_gaps n hn s hs).2.2.2.2.1 hq.2
    obtain ⟨v₁, halt, hv₁⟩ := exists_normalized_alternating hn ht hs hq
    have hv₁_ne : ∀ i, v₁ i ≠ 0 := fun i h0 => by have := hv₁ i; rw [h0, mul_zero] at this; linarith
    obtain ⟨vmin, hvmin, hvmin_le⟩ := exists_vMin hn v₁ hv₁_ne
    obtain ⟨ξ₁, hξ₁, hcyc₁⟩ := altCycle_firstLayer hn ht hs hq halt hv₁
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    let ξ : ℝ := min ξ₁ (1 / (4 * (n : ℝ) ^ 2))
    have hξ : 0 < ξ := lt_min hξ₁ (by positivity)
    have hneg0 : v₁ ⟨0, hn⟩ < 0 := by have := hv₁ ⟨0, hn⟩; norm_num at this; linarith
    have hpos1 : 0 < v₁ ⟨1, by omega⟩ := by have := hv₁ ⟨1, by omega⟩; norm_num at this; linarith
    let M : Matrix (Fin n) (Fin n) ℝ := stepCenter v₁ v₁ ξ
    have hrank_M : M.rank = 2 :=
      stepCenter_rank_two (by omega) hξ ⟨⟨1, by omega⟩, hpos1⟩ ⟨⟨0, hn⟩, hneg0⟩ hv₁_ne
    have hvL1_pos : 0 < vL1 v₁ := by
      unfold vL1
      exact Finset.sum_pos (fun i _ => abs_pos.2 (hv₁_ne i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let ε : ℝ := min (vmin / (4 * vL1 v₁)) (ξ * vmin)
    have hε : 0 < ε := lt_min (by positivity) (mul_pos hξ hvmin)
    refine ⟨M, v₁, ε, hrank_M, hε, ?_⟩
    intro e W c hW hc
    have hcyc_r : ∀ r, r ≤ e + 1 →
        AltCycle (fun z => hiddenLayer (fun _ => n) W (firstLayer t s z) r) v₁ ξ (2 * n * (n + 1) ^ r) := by
      intro r
      induction r with
      | zero =>
        intro _
        simpa [hiddenLayer] using hcyc₁.weaken_margin (min_le_left _ _)
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have hWr : ∀ a b, |W r a b - M a b| < ε := fun a b => hW r (by omega) a b
        have hstep := altCycle_step (by omega : 4 ≤ n) (posHomogVec_hiddenLayer (fun _ => n) W t s r)
          hvmin hvmin_le hv₁ hξ (min_le_left _ _) hWr hprev
        have hweak := hstep.weaken_margin (min_le_right ξ₁ (1 / (4 * (n : ℝ) ^ 2)))
        have hpow : 2 * n * (n + 1) ^ r * (n + 1) = 2 * n * (n + 1) ^ (r + 1) := by ring
        rw [hpow] at hweak
        exact hweak
    have hcyc_end := hcyc_r (e + 1) le_rfl
    have hfb : fullBound (fun _ => n) (e + 1) = 2 * n * (n + 1) ^ (e + 1) := by simp [fullBound]
    have ⟨hfin, hub⟩ := net_finite_and_le_fullBound (fun _ => n) (e + 1) (by omega) (fun _ _ => hn) t s W c
    rw [hfb] at hub
    have hlow := altCycle_readout_lower (posHomogVec_hiddenLayer (fun _ => n) W t s (e + 1))
      hvmin hvmin_le hξ (fun i => lt_of_lt_of_le (hc i) (min_le_right _ _)) hcyc_end hfin
    have hsec_ge : (breakPoints (net (fun _ => n) t s W (e + 1) c)).ncard ≤
        sectors (net (fun _ => n) t s W (e + 1) c) := le_max_right _ _
    exact le_antisymm hub (hlow.trans hsec_ge)

/-! ## Theorem 1(III.3): `recurrent_tying_free_last_width` -/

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
  -- Helper packaging the free-last-width network as a standard `net w' t s W' (e + 2) c'`!
  have hnet_pack : ∀ (e : ℕ) (W : Weights (tiedWidth n k)) (V : Matrix (Fin m) (Fin k) ℝ) (c : Fin m → ℝ),
      let w' : ℕ → ℕ := fun j => if j = e + 2 then m else tiedWidth n k j
      ∃ (W' : Weights w') (c' : Fin (w' (e + 2)) → ℝ),
        (fun z => ∑ i, c i * layer V (hiddenLayer (tiedWidth n k) W (firstLayer t s z) (e + 1)) i) =
          net w' t s W' (e + 2) c' ∧
        (∀ j, j ≤ e + 2 → 0 < w' j) ∧
        fullBound w' (e + 2) = 2 * n * (k + 1) ^ (e + 1) * (m + 1) := by
    intro e W V c w'
    have hw'_0 : w' 0 = n := by simp [w', tiedWidth]
    have hw'_eq : ∀ j, j ≤ e + 1 → w' j = tiedWidth n k j := fun j hj => by
      dsimp [w']; rw [if_neg (by omega)]
    have hw'_last : w' (e + 2) = m := by simp [w']
    let W' : Weights w' := fun j =>
      if hj : j ≤ e then
        cast (by rw [hw'_eq j (by omega), hw'_eq (j + 1) (by omega)]) (W j)
      else if hje : j = e + 1 then
        cast (by rw [hje, hw'_eq (e + 1) le_rfl, hw'_last]; rfl) V
      else 0
    let c' : Fin (w' (e + 2)) → ℝ := cast (by rw [hw'_last]) c
    -- the two networks have the same layers up to layer `e + 1`
    have hstep : ∀ r ≤ e, HEq (W' r) (W r) := fun r hr => by
      have h : W' r = cast (by rw [hw'_eq r (by omega), hw'_eq (r + 1) (by omega)]) (W r) :=
        dif_pos hr
      rw [h]
      exact cast_heq _ _
    have hlastW : HEq (W' (e + 1)) V := by
      have h : W' (e + 1) = cast (by rw [hw'_eq (e + 1) le_rfl, hw'_last]; rfl) V :=
        (dif_neg (by omega)).trans (dif_pos rfl)
      rw [h]
      exact cast_heq _ _
    have hhid : ∀ r, r ≤ e + 1 → ∀ x : Fin n → ℝ,
        HEq (hiddenLayer w' W' x r) (hiddenLayer (tiedWidth n k) W x r) := by
      intro r
      induction r with
      | zero => exact fun _ x => HEq.rfl
      | succ r ih =>
        exact fun hr x => layer_heq_of_heq (hw'_eq r (by omega)) (hw'_eq (r + 1) hr)
          (hstep r (by omega)) (ih (by omega) x)
    refine ⟨W', c', ?_, ?_, ?_⟩
    · funext z
      exact (sum_mul_eq_of_heq hw'_last (cast_heq _ c)
        (layer_heq_of_heq (hw'_eq (e + 1) le_rfl) hw'_last hlastW
          (hhid (e + 1) le_rfl (firstLayer t s z)))).symm
    · intro j hj; dsimp [w']
      split_ifs with hje
      · omega
      · cases j with
        | zero => exact hn
        | succ j => simp [tiedWidth]; omega
    · unfold fullBound
      rw [hw'_0, Finset.prod_range_succ, hw'_last]
      have hprod : ∏ i ∈ Finset.range (e + 1), (w' (i + 1) + 1) = (k + 1) ^ (e + 1) := by
        have hcongr : ∀ i ∈ Finset.range (e + 1), w' (i + 1) + 1 = k + 1 := fun i hi => by
          have hi' : i < e + 1 := Finset.mem_range.1 hi
          rw [hw'_eq (i + 1) (by omega)]; rfl
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_range]
      rw [hprod]; ring
  constructor
  · intro hq
    have hn6 : 6 ≤ n := (marks_and_gaps n hn s hs).2.2.2.2.1 hq.2
    obtain ⟨v₁, halt, hv₁⟩ := exists_normalized_alternating hn ht hs hq
    have hv₁_ne : ∀ i, v₁ i ≠ 0 := fun i h0 => by have := hv₁ i; rw [h0, mul_zero] at this; linarith
    obtain ⟨vmin, hvmin, hvmin_le⟩ := exists_vMin hn v₁ hv₁_ne
    obtain ⟨ξ₁, hξ₁, hcyc₁⟩ := altCycle_firstLayer hn ht hs hq halt hv₁
    have hneg0 : v₁ ⟨0, hn⟩ < 0 := by have := hv₁ ⟨0, hn⟩; norm_num at this; linarith
    have hpos1 : 0 < v₁ ⟨1, by omega⟩ := by have := hv₁ ⟨1, by omega⟩; norm_num at this; linarith
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk4 : (4 : ℝ) ≤ k := Nat.cast_le.2 hk
    let v_k : Fin k → ℝ := altVec k
    let ξ_k : ℝ := 1 / (4 * (k : ℝ) ^ 2)
    have hξ_k : 0 < ξ_k := by dsimp [ξ_k]; positivity
    have hpos_k : ∃ i : Fin k, 0 < v_k i := ⟨⟨1, by omega⟩, by simp [v_k, altVec]⟩
    have hneg_k : ∃ i : Fin k, v_k i < 0 := ⟨⟨0, by omega⟩, by simp [v_k, altVec]⟩
    let Win : Matrix (Fin k) (Fin n) ℝ := stepCenter v₁ v_k ξ₁
    let Wrec : Matrix (Fin k) (Fin k) ℝ := stepCenter v_k v_k ξ_k
    let Wout : Matrix (Fin m) (Fin k) ℝ := finalCenter v_k ξ_k
    let v : Fin m → ℝ := finalReadout m
    let ε : ℝ := min (vmin / (4 * (k : ℝ))) (1 / (4 * (k : ℝ)))
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    refine ⟨Win, Wrec, Wout, v, ε,
      stepCenter_rank_two hk hξ₁ ⟨⟨1, by omega⟩, hpos1⟩ ⟨⟨0, hn⟩, hneg0⟩ (altVec_ne_zero k),
      stepCenter_rank_two hk hξ_k hpos_k hneg_k (altVec_ne_zero k),
      finalCenter_rank_two hm hξ_k hpos_k hneg_k, hε, ?_⟩
    intro e W V c hW0 hWrec hV hc
    -- Build AltCycle at depth r + 1 for all r ≤ e!
    have hcyc_r : ∀ r, r ≤ e →
        AltCycle (fun z => hiddenLayer (tiedWidth n k) W (firstLayer t s z) (r + 1)) v_k ξ_k
          (2 * n * (k + 1) ^ (r + 1)) := by
      intro r
      induction r with
      | zero =>
        intro _
        have hε_in : ε ≤ vmin / (4 * vL1 v_k) := by rw [vL1_altVec]; exact min_le_left _ _
        have hstep := altCycle_step hk (posHomogVec_firstLayer t s) hvmin hvmin_le
          (altVec_sign k) hξ₁ hε_in hW0 hcyc₁
        rw [show 2 * n * (k + 1) = 2 * n * (k + 1) ^ (0 + 1) by ring] at hstep
        exact hstep
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have hε_rec : ε ≤ 1 / (4 * vL1 v_k) := by rw [vL1_altVec]; exact min_le_right _ _
        have hstep := altCycle_step hk (posHomogVec_hiddenLayer (tiedWidth n k) W t s (r + 1))
          one_pos (fun i => (abs_altVec k i).ge) (altVec_sign k) hξ_k hε_rec
          (hWrec r (by omega)) hprev
        have hpow : 2 * n * (k + 1) ^ (r + 1) * (k + 1) = 2 * n * (k + 1) ^ (r + 2) := by ring
        rw [hpow] at hstep
        exact hstep
    have hcyc_end := hcyc_r e le_rfl
    have hε1 : ε ≤ 1 / 8 := by
      calc ε ≤ 1 / (4 * (k : ℝ)) := min_le_right _ _
        _ ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hε2 : ε ≤ 1 / 2 := hε1.trans (by norm_num)
    obtain ⟨W', c', hnet_eq, hw'_pos, hfb_eq⟩ := hnet_pack e W V c
    have ⟨hfin', hub'⟩ := net_finite_and_le_fullBound _ (e + 2) (by omega) hw'_pos t s W' c'
    rw [← hnet_eq] at hfin' hub'
    rw [hfb_eq] at hub'
    have hcont_h : Continuous fun z => hiddenLayer (tiedWidth n k) W (firstLayer t s z) (e + 1) :=
      (hiddenLayer_continuous (tiedWidth n k) W (e + 1)).comp (firstLayer_continuous t s)
    have hlow := altCycle_final_lower hm (posHomogVec_hiddenLayer (tiedWidth n k) W t s (e + 1))
      hcont_h one_pos (fun i => (abs_altVec k i).ge) hξ_k hε1 hε2 hV hc hcyc_end hfin'
    have hsec_ge : (breakPoints fun z => ∑ i, c i *
        layer V (hiddenLayer (tiedWidth n k) W (firstLayer t s z) (e + 1)) i).ncard ≤
      sectors fun z => ∑ i, c i *
        layer V (hiddenLayer (tiedWidth n k) W (firstLayer t s z) (e + 1)) i := le_max_right _ _
    rw [mul_comm (m + 1)] at hlow
    exact le_antisymm hub' (hlow.trans hsec_ge)
  · rintro ⟨Win, Wrec, Wout, v, ε, _, _, _, hε, hsat⟩
    let W : Weights (tiedWidth n k) := fun j =>
      match j with
      | 0 => Win
      | _ + 1 => Wrec
    have h0 := hsat 0 W Wout v (fun a b => by simp [W, hε]) (fun j hj => by omega)
      (fun a b => by simp [hε]) (fun i => by simp [hε])
    obtain ⟨W', c', hnet_eq, hw'_pos, hfb_eq⟩ := hnet_pack 0 W Wout v
    rw [hnet_eq, ← hfb_eq] at h0
    exact qualifies_of_saturation _ 2 (by omega) hw'_pos t s ht hs W' c' h0

/-! ## Theorem 1(I, II, III.1) and the maxima of Theorem 2(II): `planar_sector_saturation` -/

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
  refine ⟨fun W c => net_finite_and_le_fullBound w d hd hw t s W c, ?_, ?_, ?_⟩
  · -- Part 2: TFAE [(W), (U), (R)]
    tfae_have 1 → 3 := by
      rintro ⟨hq, h4, hlast⟩
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
      obtain ⟨W₀_pref, v_e, vmin_e, ξ_e, ε_pref, hrank_pref, hvmin_e, hv_e_min, _, hpos_e, hneg_e,
        hξ_e, hε_pref, hcyc_pref⟩ :=
        altCycle_prefix w e (fun j hj => hw j (by omega)) t s ht hs hq (fun i hi1 hie => h4 i hi1 (by omega))
      let M_last : Matrix (Fin (w (e + 1))) (Fin (w e)) ℝ := finalCenter v_e ξ_e
      have hrank_last : M_last.rank = 2 := finalCenter_rank_two hlast hξ_e hpos_e hneg_e
      let W₀ : Weights w := fun j => if hj : j = e then hj ▸ M_last else W₀_pref j
      let c₀ : Fin (w (e + 1)) → ℝ := finalReadout (w (e + 1))
      let ε := min ε_pref (min (vmin_e / 8) (1 / 2))
      have hε : 0 < ε := lt_min hε_pref (lt_min (by positivity) (by norm_num))
      refine ⟨W₀, c₀, ?_, ε, hε, ?_⟩
      · intro j hj
        by_cases hje : j = e
        · subst hje; simpa [W₀] using hrank_last
        · dsimp [W₀]; rw [dif_neg hje]; exact hrank_pref j (by omega)
      · intro W c hW hc
        have hW_pref : ∀ j, j < e → ∀ a b, |W j a b - W₀_pref j a b| < ε_pref := fun j hj a b => by
          have h := hW j (by omega) a b; dsimp [W₀] at h; rw [dif_neg (by omega : j ≠ e)] at h
          exact lt_of_lt_of_le h (min_le_left _ _)
        have hW_e : ∀ a b, |W e a b - M_last a b| < min (vmin_e / 8) (1 / 2) := fun a b => by
          have h := hW e (by omega) a b; simp only [W₀, ↓reduceDIte] at h
          exact lt_of_lt_of_le h (min_le_right _ _)
        have hc' : ∀ i, |c i - finalReadout (w (e + 1)) i| < min (vmin_e / 8) (1 / 2) := fun i =>
          lt_of_lt_of_le (hc i) (min_le_right _ _)
        have hcyc_e := hcyc_pref W hW_pref
        have ⟨hfin, hub⟩ := net_finite_and_le_fullBound w (e + 1) hd hw t s W c
        have hlow := altCycle_final_lower hlast (posHomogVec_hiddenLayer w W t s e)
          ((hiddenLayer_continuous w W e).comp (firstLayer_continuous t s)) hvmin_e hv_e_min hξ_e (min_le_left _ _)
          (min_le_right _ _) hW_e hc' hcyc_e hfin
        have hfb_eq : (w (e + 1) + 1) * (2 * w 0 * ∏ i ∈ Finset.range e, (w (i + 1) + 1)) =
            fullBound w (e + 1) := by
          rw [fullBound, Finset.prod_range_succ]; ring
        rw [hfb_eq] at hlow
        exact le_antisymm hub (hlow.trans (le_max_right _ _))
    tfae_have 3 → 2 := by
      rintro ⟨W₀, c₀, _, ε, hε, hrob⟩
      exact ⟨W₀, c₀, hrob W₀ c₀ (fun _ _ _ _ => by simp [hε]) (fun _ => by simp [hε])⟩
    tfae_have 2 → 1 := by
      rintro ⟨W, c, hsat⟩
      exact necessity_U_imp_W w d hd hw t s ht hs W c hsat
    tfae_finish
  · -- Part 3: One narrow layer (the maxima of Theorem 2(II.1–II.4))
    intro hq_s
    refine ⟨?_, ?_⟩
    · intro e hde hwd h4
      subst hde
      have hlw := last_width_one w e hw t s ht hs hwd
      obtain ⟨W₀, c₀, _, _, ε, hε, hrob⟩ := hlw.2.2 hq_s (fun i h1 h2 => h4 i h1 (by omega))
      refine ⟨⟨W₀, c₀, ?_⟩, ?_⟩
      · have h := hrob W₀ c₀ (fun _ _ _ _ => by simp [hε]) (fun _ => by simp [hε])
        simpa [mul_assoc] using h
      · rintro N ⟨W, c, rfl⟩
        simpa [mul_assoc] using hlw.1 W c
    · intro q hq
      refine ⟨?_, ?_⟩
      · intro h1 h4
        have hiw := intermediate_width_one w d q hq hw t s ht hs h1
        obtain ⟨W₀, c₀, ε, hε, hrob⟩ := hiw.2 hq_s h4
        refine ⟨⟨W₀, c₀, ?_⟩, ?_⟩
        · have h := hrob W₀ c₀ (fun _ _ _ _ => by simp [hε]) (fun _ => by simp [hε])
          simpa [mul_assoc] using h
        · rintro N ⟨W, c, rfl⟩
          simpa [mul_assoc] using hiw.1 W c
      · intro h4 hlast
        refine ⟨?_, ?_⟩
        · intro h2
          have hiw := intermediate_width_two w d q hq hw t s ht hs h2
          obtain ⟨W₀, c₀, _, ε, hε, hrob⟩ := hiw.2 hq_s h4 hlast
          refine ⟨⟨W₀, c₀, ?_⟩, ?_⟩
          · have h := hrob W₀ c₀ (fun _ _ _ _ => by simp [hε]) (fun _ => by simp [hε])
            simpa [mul_assoc] using h
          · rintro N ⟨W, c, rfl⟩
            simpa [mul_assoc] using hiw.1 W c
        · intro h3
          have hiw := intermediate_width_three w d q hq hw t s ht hs h3
          obtain ⟨W₀, c₀, _, ε, hε, hrob⟩ := hiw.2 hq_s h4 hlast
          refine ⟨⟨W₀, c₀, ?_⟩, ?_⟩
          · have h := hrob W₀ c₀ (fun _ _ _ _ => by simp [hε]) (fun _ => by simp [hε])
            simpa [mul_assoc] using h
          · rintro N ⟨W, c, rfl⟩
            simpa [mul_assoc] using hiw.1 W c
  · -- Part 4: All-depth recurrent tying (Theorem 1(III.1))
    intro k hk
    have hn0 : 0 < w 0 := hw 0 (Nat.zero_le d)
    constructor
    · intro hq
      have hn6 : 6 ≤ w 0 := (marks_and_gaps (w 0) hn0 s hs).2.2.2.2.1 hq.2
      obtain ⟨v₁, halt, hv₁⟩ := exists_normalized_alternating hn0 ht hs hq
      have hv₁_ne : ∀ i, v₁ i ≠ 0 := fun i h0 => by have := hv₁ i; rw [h0, mul_zero] at this; linarith
      obtain ⟨vmin, hvmin, hvmin_le⟩ := exists_vMin hn0 v₁ hv₁_ne
      obtain ⟨ξ₁, hξ₁, hcyc₁⟩ := altCycle_firstLayer hn0 ht hs hq halt hv₁
      have hneg0 : v₁ ⟨0, hn0⟩ < 0 := by have := hv₁ ⟨0, hn0⟩; norm_num at this; linarith
      have hpos1 : 0 < v₁ ⟨1, by omega⟩ := by have := hv₁ ⟨1, by omega⟩; norm_num at this; linarith
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hk4 : (4 : ℝ) ≤ k := Nat.cast_le.2 hk
      let v_k : Fin k → ℝ := altVec k
      let ξ_k : ℝ := 1 / (4 * (k : ℝ) ^ 2)
      have hξ_k : 0 < ξ_k := by dsimp [ξ_k]; positivity
      have hpos_k : ∃ i : Fin k, 0 < v_k i := ⟨⟨1, by omega⟩, by simp [v_k, altVec]⟩
      have hneg_k : ∃ i : Fin k, v_k i < 0 := ⟨⟨0, by omega⟩, by simp [v_k, altVec]⟩
      let Win : Matrix (Fin k) (Fin (w 0)) ℝ := stepCenter v₁ v_k ξ₁
      let Wrec : Matrix (Fin k) (Fin k) ℝ := stepCenter v_k v_k ξ_k
      let ε : ℝ := min (vmin / (4 * (k : ℝ))) (1 / (4 * (k : ℝ) ^ 2))
      have hε : 0 < ε := lt_min (by positivity) (by positivity)
      refine ⟨Win, Wrec, v_k, ε,
        stepCenter_rank_two hk hξ₁ ⟨⟨1, by omega⟩, hpos1⟩ ⟨⟨0, hn0⟩, hneg0⟩ (altVec_ne_zero k),
        stepCenter_rank_two hk hξ_k hpos_k hneg_k (altVec_ne_zero k), hε, ?_⟩
      intro e W c hW0 hWrec hc
      have hcyc_r : ∀ r, r ≤ e →
          AltCycle (fun z => hiddenLayer (tiedWidth (w 0) k) W (firstLayer t s z) (r + 1)) v_k ξ_k
            (2 * w 0 * (k + 1) ^ (r + 1)) := by
        intro r
        induction r with
        | zero =>
          intro _
          have hε_in : ε ≤ vmin / (4 * vL1 v_k) := by rw [vL1_altVec]; exact min_le_left _ _
          have hstep := altCycle_step hk (posHomogVec_firstLayer t s) hvmin hvmin_le
            (altVec_sign k) hξ₁ hε_in hW0 hcyc₁
          rw [show 2 * w 0 * (k + 1) = 2 * w 0 * (k + 1) ^ (0 + 1) by ring] at hstep
          exact hstep
        | succ r ih =>
          intro hr
          have hprev := ih (by omega)
          have hε_rec : ε ≤ 1 / (4 * vL1 v_k) := by
            rw [vL1_altVec]
            calc ε ≤ 1 / (4 * (k : ℝ) ^ 2) := min_le_right _ _
              _ ≤ 1 / (4 * (k : ℝ)) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          have hstep := altCycle_step hk (posHomogVec_hiddenLayer (tiedWidth (w 0) k) W t s (r + 1))
            one_pos (fun i => (abs_altVec k i).ge) (altVec_sign k) hξ_k hε_rec
            (hWrec r (by omega)) hprev
          have hpow : 2 * w 0 * (k + 1) ^ (r + 1) * (k + 1) = 2 * w 0 * (k + 1) ^ (r + 2) := by ring
          rw [hpow] at hstep
          exact hstep
      have hcyc_end := hcyc_r e le_rfl
      have hw_tw : ∀ j, j ≤ e + 1 → 0 < tiedWidth (w 0) k j := fun j _ => by
        cases j with | zero => exact hn0 | succ _ => simp [tiedWidth]; omega
      have hfb : fullBound (tiedWidth (w 0) k) (e + 1) = 2 * w 0 * (k + 1) ^ (e + 1) := by
        simp [fullBound, tiedWidth]
      have ⟨hfin, hub⟩ := net_finite_and_le_fullBound (tiedWidth (w 0) k) (e + 1) (by omega) hw_tw t s W c
      rw [hfb] at hub
      have hc' : ∀ i, |c i - v_k i| < ξ_k * 1 := fun i => by
        rw [mul_one]; exact lt_of_lt_of_le (hc i) (min_le_right _ _)
      have hlow := altCycle_readout_lower (posHomogVec_hiddenLayer (tiedWidth (w 0) k) W t s (e + 1))
        one_pos (fun i => (abs_altVec k i).ge) hξ_k hc' hcyc_end hfin
      have hsec_ge : (breakPoints (net (tiedWidth (w 0) k) t s W (e + 1) c)).ncard ≤
          sectors (net (tiedWidth (w 0) k) t s W (e + 1) c) := le_max_right _ _
      exact le_antisymm hub (hlow.trans hsec_ge)
    · rintro ⟨Win, Wrec, v, ε, _, _, hε, hsat⟩
      let W : Weights (tiedWidth (w 0) k) := fun j =>
        match j with
        | 0 => Win
        | _ + 1 => Wrec
      have h0 := hsat 0 W v (fun a b => by simp [W, hε]) (fun j hj => by omega) (fun i => by simp [hε])
      have hw_tw : ∀ j, j ≤ 1 → 0 < tiedWidth (w 0) k j := fun j _ => by
        cases j with | zero => exact hn0 | succ _ => simp [tiedWidth]; omega
      have hfb : fullBound (tiedWidth (w 0) k) 1 = 2 * w 0 * (k + 1) ^ 1 := by
        simp [fullBound, tiedWidth]
      rw [← hfb] at h0
      exact qualifies_of_saturation (tiedWidth (w 0) k) 1 le_rfl hw_tw t s ht hs W v h0

/-! ## Corollary 1: `widths_only_classification` -/

/-- **Widths-only classification.** For a depth `L = d + 1 ≥ 2` and positive widths `w 0, …, w d`,
some network of this width profile whose first layer has pairwise non-parallel rows attains
`2 n₁ ∏_{j=2}^{L} (n_j + 1)` sectors if and only if `n₁` is even and at least `6`, every
intermediate width is at least `4`, and the last width is at least `2`. -/
theorem widths_only_classification (w : ℕ → ℕ) (d : ℕ) (hd : 1 ≤ d)
    (hw : ∀ j, j ≤ d → 0 < w j) :
    (∃ (A : Matrix (Fin (w 0)) (Fin 2) ℝ) (W : Weights w) (c : Fin (w d) → ℝ),
      NonParallel A ∧ sectors (generalNet w A W d c) = fullBound w d) ↔
    Even (w 0) ∧ 6 ≤ w 0 ∧ (∀ i, 1 ≤ i → i < d → 4 ≤ w i) ∧ 2 ≤ w d := by
  constructor
  · rintro ⟨A, W, c, hA, hsat⟩
    obtain ⟨_, σ, α, t, s, _, ht, hs, _, _, _, hsec⟩ := canonical_first_layer w A hA
    rw [hsec W d hd c] at hsat
    have ⟨hq, h4, hlast⟩ := necessity_U_imp_W w d hd hw t s ht hs (absorb σ α W) c hsat
    exact ⟨hq.1, (marks_and_gaps (w 0) (hw 0 (Nat.zero_le d)) s hs).2.2.2.2.1 hq.2, h4, hlast⟩
  · rintro ⟨heven, h6, h4, hlast⟩
    have hn0 : 0 < w 0 := hw 0 (Nat.zero_le d)
    let t : Fin (w 0) → ℝ := fun i => (i.1 : ℝ)
    have ht : StrictMono t := fun a b hab => Nat.cast_lt.2 hab
    obtain ⟨s, hs, h3⟩ := exists_qualifying_signs (w 0) hn0 heven h6
    have hW : Qualifies hn0 s ∧ (∀ i, 1 ≤ i → i < d → 4 ≤ w i) ∧ 2 ≤ w d :=
      ⟨h3, h4, hlast⟩
    have hTFAE := (planar_sector_saturation w d hd hw t s ht hs).2.1
    obtain ⟨W, c, hsat⟩ := (hTFAE.out 1 2).1 hW
    refine ⟨canonMatrix t s, W, c, ?_, ?_⟩
    · refine ⟨fun i h0 => ?_, fun i j hij hdet => ?_⟩
      · have h1 := congrFun h0 1
        have h1' : s i = 0 := h1
        rcases hs i with h | h <;> rw [h1'] at h <;> norm_num at h
      · have hdet' : -(s i * t i) * s j = s i * -(s j * t j) := hdet
        have hsi : s i ≠ 0 := by rcases hs i with h | h <;> norm_num [h]
        have hsj : s j ≠ 0 := by rcases hs j with h | h <;> norm_num [h]
        have hti : t i = t j := by
          have : s i * s j * (t j - t i) = 0 := by linarith
          have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero hsi hsj)
          linarith
        exact hij (ht.injective hti)
    · rwa [← net_eq_generalNet]

end PlanarReluRobustTiedSectorSaturation
