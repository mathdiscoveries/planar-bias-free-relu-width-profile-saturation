/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.NarrowLayers

/-!
# Exact narrow-width bounds for widths one and two (Theorem 2(II.1–II.3))

The attainment below is for a first layer with `n₁` even and `E(s) ≥ 3` and for other widths at the
thresholds that each theorem states.

* `last_width_one`: the bound `3 n₁ ∏_{j=2}^{L-1} (n_j + 1)` and its robust attainment (Section 6.1).
* `intermediate_width_one`: the bound `3 n₁ ∏_{r=2}^{j-1} (n_r + 1)` and its robust attainment
  (Section 6.2). Both cases of width one share `robustAt_width_one`: a layer of width one is a
  single hinge, and the later layers only rescale it.
* `intermediate_width_two`: the bound
  `2 n₁ (∏_{r=2}^{j-1} (n_r + 1)) (2 + ∏_{r=j+1}^L (n_r + 1))` and its robust attainment
  (Section 6.3).

`robustAt_of_bridge` puts a prefix, a narrow layer and a tail together; width three uses it too.
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped BigOperators Topology
open Set

/-- A single hinge behind an `AltCycle` of `M` vertices has a break on each arc and at each vertex
where the row is positive, which is every second one (Section 6.1). -/
theorem altCycle_single_hinge_lower {n M : ℕ} {h : ℝ × ℝ → Fin n → ℝ} {v : Fin n → ℝ}
    {vmin ξ κ : ℝ} (hvmin : 0 < vmin) (hv : ∀ i, vmin ≤ |v i|) (hξ : 0 < ξ) (hκ : 0 < κ)
    {row : Fin n → ℝ} (hrow : ∀ i, |row i - v i| < ξ / 2 * vmin) (H : AltCycle h v ξ M)
    (hf : PosHomog fun z => κ * max 0 (row ⬝ᵥ h z))
    (hfin : (breakPoints fun z => κ * max 0 (row ⬝ᵥ h z)).Finite) :
    M / 2 + M ≤ (breakPoints fun z => κ * max 0 (row ⬝ᵥ h z)).ncard := by
  classical
  obtain ⟨hM, hMe, φ, η, hmono, hper, hgap2, haff, hpos, hη, halt⟩ := H
  have hgap : ∀ k, φ (k + 1) - φ k < Real.pi := fun k => by
    linarith [hgap2 k, hmono (show k + 1 < k + 2 by omega)]
  have hdet : ∀ j k, j < k → φ k - φ j < Real.pi → 0 < det2 (direction (φ j)) (direction (φ k)) :=
    fun j k hjk hlt => by
      rw [det2_direction]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hmono hjk]) hlt
  let g : ℕ → ℝ := fun k => row ⬝ᵥ h (direction (φ k))
  -- the row keeps the alternating signs of the margins
  have hsign : ∀ k, 0 < η * (-1 : ℝ) ^ k * g k := fun k => by
    have hA := absVec_dot_pos hvmin hv (hpos k).1 (hpos k).2
    have hr := row_near (a := 1) (b := 0) hvmin hv (hpos k).1 (hpos k).2 (half_pos hξ).le
      (row := row) (fun i => by simpa using hrow i)
    have hk := mul_le_mul_of_nonneg_left (halt k) hA.le
    have hp := mul_pos hA hξ
    rw [abs_le] at hr
    change 0 < η * (-1 : ℝ) ^ k * (row ⬝ᵥ h (direction (φ k)))
    rcases vertex_sign hη k with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at hk ⊢ <;>
      linarith [hr.1, hr.2]
  have hseg : ∀ k t, row ⬝ᵥ ((1 - t) • h (direction (φ k)) + t • h (direction (φ (k + 1)))) =
      (1 - t) * g k + t * g (k + 1) := fun k t => by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul]; rfl
  let K : Finset ℕ := (Finset.range M).filter fun k => η * (-1 : ℝ) ^ (k + 1) = 1
  have hKcard : M / 2 ≤ K.card := by
    obtain ⟨m, hm⟩ := hMe
    have hinj : ∀ b : ℕ, Function.Injective fun j : ℕ => 2 * j + b := fun b x y hxy => by
      have : 2 * x + b = 2 * y + b := hxy
      omega
    have hsub : ∃ b ≤ 1, (Finset.range m).image (fun j => 2 * j + b) ⊆ K := by
      rcases hη with rfl | rfl
      · refine ⟨1, le_rfl, fun k hk => ?_⟩
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
        have hj' := Finset.mem_range.1 hj
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
        rw [(show Even (2 * j + 1 + 1) from ⟨j + 1, by omega⟩).neg_one_pow, mul_one]
      · refine ⟨0, zero_le_one, fun k hk => ?_⟩
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
        have hj' := Finset.mem_range.1 hj
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
        rw [(show Odd (2 * j + 0 + 1) from ⟨j, by omega⟩).neg_one_pow]
        norm_num
    obtain ⟨b, -, hb⟩ := hsub
    have hle := Finset.card_le_card hb
    rw [Finset.card_image_of_injective _ (hinj b), Finset.card_range] at hle
    omega
  have hcount := cycle_count hf hfin (by omega) hmono hper hgap K (fun k hk => ?_) 1 fun k _ => ?_
  · rw [mul_one] at hcount
    omega
  · -- a vertex with a positive row
    obtain ⟨hkM, hk1⟩ := Finset.mem_filter.1 hk
    refine ⟨Finset.mem_range.1 hkM, ?_⟩
    have s1 := hsign (k + 1)
    rw [hk1, one_mul] at s1
    have s0 := hsign k
    rw [show η * (-1 : ℝ) ^ k = -1 by rw [pow_succ] at hk1; linarith] at s0
    have s2 := hsign (k + 2)
    rw [show η * (-1 : ℝ) ^ (k + 2) = -1 by rw [pow_succ, ← mul_assoc, hk1]; norm_num] at s2
    have hval : ∀ z, sumForm (fun i => κ * row i) z = κ * (row ⬝ᵥ z) := fun z => by
      change ∑ i, κ * row i * z i = κ * ∑ i, row i * z i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hform : ∀ z, 0 ≤ row ⬝ᵥ z →
        κ * max 0 (row ⬝ᵥ z) = sumForm (fun i => κ * row i) z := fun z hz => by
      rw [max_eq_right hz, hval]
    have hd₁ : 0 < g (k + 1) - g k := by linarith
    have hd₂ : 0 < g (k + 1) - g (k + 2) := by linarith
    refine vertex_mem_breakPoints (T := fun z => κ * max 0 (row ⬝ᵥ z)) hf
      (sumForm fun i => κ * row i) (direction_mem_unitCircle _)
      (hdet k (k + 1) (by omega) (hgap k)) (hdet (k + 1) (k + 2) (by omega) (hgap (k + 1)))
      (hdet k (k + 2) (by omega) (hgap2 k)) (haff k) (haff (k + 1))
      (div_pos s1 hd₁) (div_pos s1 hd₂) (fun t ht _ => hform _ ?_) (fun t ht _ => hform _ ?_)
      (hform _ s1.le) ?_ ?_ ?_
    · rw [hseg]
      have := (le_div_iff₀ hd₁).1 (show 1 - t ≤ g (k + 1) / (g (k + 1) - g k) by linarith [ht.1])
      linarith
    · rw [hseg (k + 1) t]
      have := (le_div_iff₀ hd₂).1 ht.2
      linarith
    · rw [hval]; exact mul_pos hκ s1
    · rw [hval]; exact mul_neg_of_pos_of_neg hκ (by linarith : g k < 0)
    · rw [hval]; exact mul_neg_of_pos_of_neg hκ (by linarith : g (k + 2) < 0)
  · -- the zero of the row on an arc
    have hprod : g k * g (k + 1) < 0 := by
      have s0 := hsign k
      have s1 := hsign (k + 1)
      rcases vertex_sign hη k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at s0 <;> rw [h2] at s1
      · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
      · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    obtain ⟨l, hl, hne, hlin⟩ := exists_knot hprod
    have hb : brk ((fun z => κ * max 0 (row ⬝ᵥ h z)) ∘
        chord (direction (φ k)) (direction (φ (k + 1)))) 0 1 =
        brk (fun t => κ * max 0 ((g (k + 1) - g k) * (t - l))) 0 1 :=
      brk_congr fun t ht => by
        change κ * max 0 (row ⬝ᵥ h (chord _ _ t)) = _
        rw [affOn_chord_eval (haff k) ⟨ht.1.le, ht.2.le⟩, hseg, hlin]
    have hmem : l ∈ brk (fun t => κ * max 0 ((g (k + 1) - g k) * (t - l))) 0 1 :=
      ⟨hl, not_affAt_of_hinge (δ := 1) (a := 0) (b := 0) one_pos hne hκ.ne' fun t _ => by ring⟩
    have hbf : (brk (fun t => κ * max 0 ((g (k + 1) - g k) * (t - l))) 0 1).Finite := by
      refine (Set.finite_singleton l).subset fun t ht => ?_
      by_contra hc
      refine ht.2 ?_
      have hcont : Continuous fun s : ℝ => (g (k + 1) - g k) * (s - l) := by fun_prop
      have hne' : (g (k + 1) - g k) * (t - l) ≠ 0 := mul_ne_zero hne (sub_ne_zero.2 hc)
      rcases lt_or_gt_of_ne hne' with hs | hs
      · refine ⟨0, 0, ?_⟩
        filter_upwards [(hcont.tendsto t).eventually (gt_mem_nhds hs)] with s hs'
        rw [max_eq_left (le_of_lt hs')]; simp
      · refine ⟨-(κ * (g (k + 1) - g k) * l), κ * (g (k + 1) - g k), ?_⟩
        filter_upwards [(hcont.tendsto t).eventually (lt_mem_nhds hs)] with s hs'
        rw [max_eq_right (le_of_lt hs')]; ring
    rw [hb]
    exact (Set.ncard_pos hbf).2 ⟨l, hmem⟩

/-- Width one at any position (Sections 6.1 and 6.2). The narrow row is the vector of the prefix,
and all later weights and the readout are near `1`, so the later layers multiply the single hinge by
a positive constant. -/
theorem robustAt_width_one (w : ℕ → ℕ) (q r : ℕ) (hw : ∀ j, j ≤ q + 1 + r → 0 < w j)
    (t s : Fin (w 0) → ℝ) (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h1 : w (q + 1) = 1) (hq : Qualifies (hw 0 (Nat.zero_le _)) s)
    (h4 : ∀ i, 1 ≤ i → i ≤ q → 4 ≤ w i)
    (hub : ∀ (W : Weights w) (c : Fin (w (q + 1 + r)) → ℝ), sectors (net w t s W (q + 1 + r) c) ≤
      3 * w 0 * ∏ i ∈ Finset.range q, (w (i + 1) + 1)) :
    ∃ (W₀ : Weights w) (c₀ : Fin (w (q + 1 + r)) → ℝ),
      (∀ j, j < q → (W₀ j).rank = 2) ∧ (W₀ q).rank = 1 ∧
      RobustAt w t s (q + 1 + r) W₀ c₀ (3 * w 0 * ∏ i ∈ Finset.range q, (w (i + 1) + 1)) := by
  obtain ⟨W₁, v, vmin, ξ, ε₁, hrank, hvmin, hv, _, ⟨j₀, hj₀⟩, _, hξ, hε₁, hcyc⟩ :=
    altCycle_prefix w q (fun j hj => hw j (by omega)) t s ht hs hq h4
  let C : Matrix (Fin (w (q + 1))) (Fin (w q)) ℝ := fun _ j => v j
  let W₀ : Weights w := fun j =>
    if j < q then W₁ j else if hj : j = q then hj ▸ C else fun _ _ => 1
  have hW₀q : W₀ q = C := by simp [W₀]
  have hW₀l : ∀ j, j < q → W₀ j = W₁ j := fun j hj => if_pos hj
  have hW₀g : ∀ j, q < j → W₀ j = fun _ _ => 1 := fun j hj =>
    (if_neg (show ¬ j < q by omega)).trans (dif_neg (show ¬ j = q by omega))
  let i₀ : Fin (w (q + 1)) := ⟨0, by omega⟩
  have hi₀ : ∀ i : Fin (w (q + 1)), i = i₀ := fun i => Fin.ext (show i.1 = 0 by
    have := i.2; omega)
  have hCrank : C.rank = 1 := by
    refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
    · have h := Matrix.rank_le_height C
      omega
    · rw [Matrix.rank_eq_finrank_span_row, Submodule.finrank_eq_zero, Submodule.span_eq_bot] at h0
      have h := congrFun (h0 (C.row i₀) ⟨i₀, rfl⟩) j₀
      exact hj₀.ne' h
  let ε : ℝ := min ε₁ (min (ξ / 2 * vmin) (1 / 2))
  have hεa : ε ≤ ε₁ := min_le_left _ _
  have hεb : ε ≤ ξ / 2 * vmin := (min_le_right _ _).trans (min_le_left _ _)
  have hεc : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hε : 0 < ε := lt_min hε₁ (lt_min (by positivity) (by norm_num))
  refine ⟨W₀, fun _ => 1, fun j hj => by rw [hW₀l j hj]; exact hrank j hj, by rw [hW₀q]; exact hCrank,
    ε, hε, fun W c hW hc => ?_⟩
  have hcycW := hcyc W fun j hj a b => by
    have h := hW j (by omega) a b
    rw [hW₀l j hj] at h
    exact h.trans_le hεa
  -- the later layers keep the constant vector positive
  have hones : ∀ p ≤ r, ∀ i, 0 < hiddenFrom w W (q + 1) p (fun _ => 1) i := by
    intro p
    induction p with
    | zero => intro _ i; exact one_pos
    | succ p ih =>
      intro hp i
      have hprev := ih (by omega)
      have hent : ∀ j, 0 < W (q + 1 + p) i j := fun j => by
        have h := hW (q + 1 + p) (by omega) i j
        rw [hW₀g _ (by omega)] at h
        linarith [(abs_lt.1 (h.trans_le hεc)).1]
      exact lt_max_of_lt_right (Finset.sum_pos (fun j _ => mul_pos (hent j) (hprev j))
        ⟨⟨0, hw (q + 1 + p) (by omega)⟩, Finset.mem_univ _⟩)
  let κ : ℝ := tailFrom w W (q + 1) r c fun _ => 1
  have hκ : 0 < κ := Finset.sum_pos (fun i _ => mul_pos
    (by linarith [(abs_lt.1 ((hc i).trans_le hεc)).1]) (hones r le_rfl i))
    ⟨⟨0, hw _ le_rfl⟩, Finset.mem_univ _⟩
  have hnet : net w t s W (q + 1 + r) c =
      fun z => κ * max 0 (W q i₀ ⬝ᵥ hiddenLayer w W (firstLayer t s z) q) := by
    funext z
    have h := tailFrom_hiddenLayer w W (q := q + 1) (r := r) rfl (HEq.refl c) (firstLayer t s z)
    have hv1 : hiddenLayer w W (firstLayer t s z) (q + 1) =
        max 0 (W q i₀ ⬝ᵥ hiddenLayer w W (firstLayer t s z) q) • fun _ => (1 : ℝ) := by
      funext i
      rw [hi₀ i, Pi.smul_apply, smul_eq_mul, mul_one]
      rfl
    rw [hv1, tailFrom_homog w W (q + 1) r c (le_max_left _ _), mul_comm] at h
    exact h.symm
  have hfin := (net_finite_and_le_fullBound w (q + 1 + r) (by omega) hw t s W c).1
  have hhom := posHomog_net w t s W (q + 1 + r) c
  rw [hnet] at hfin hhom
  have hlow := altCycle_single_hinge_lower hvmin hv hξ hκ (fun j => ?_) hcycW hhom hfin
  · rw [← hnet] at hlow
    have hup := hub W c
    have hsec : (breakPoints (net w t s W (q + 1 + r) c)).ncard ≤
        sectors (net w t s W (q + 1 + r) c) := le_max_right _ _
    rw [mul_assoc] at hlow hup ⊢
    omega
  · have h := hW q (by omega) i₀ j
    rw [hW₀q] at h
    exact h.trans_le hεb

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
  refine ⟨fun W c => last_width_one_ub w e hw t s ht h1 W c, ?_, fun hq h4 => ?_⟩
  · unfold fullBound
    rw [Finset.prod_range_succ, h1]; ring
  · exact robustAt_width_one w e 0 hw t s ht hs h1 hq h4 fun W c =>
      last_width_one_ub w e hw t s ht h1 W c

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
  refine ⟨fun W c => intermediate_width_one_ub w d q hq hw t s ht h1 W c, fun hq_s h4 => ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq.le
  obtain ⟨W₀, c₀, -, -, h⟩ := robustAt_width_one w q r hw t s ht hs h1 hq_s h4 fun W c =>
    intermediate_width_one_ub w (q + 1 + r) q hq hw t s ht h1 W c
  exact ⟨W₀, c₀, h⟩

/-- The common end of Sections 6.3 and 6.4. A prefix gives the `AltCycle` before the narrow layer,
the bridge gives the narrow centre, and `tailSpec_exists` gives the layers after it; the count of
`segGood_cycle` then meets the upper bound. -/
theorem robustAt_of_bridge (w : ℕ → ℕ) (d q : ℕ) (hq : q + 1 < d) (hw : ∀ j, j ≤ d → 0 < w j)
    (t s : Fin (w 0) → ℝ) (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hq_s : Qualifies (hw 0 (Nat.zero_le d)) s)
    (h4 : ∀ i, 1 ≤ i → i < d → i ≠ q + 1 → 4 ≤ w i) (hlast : 2 ≤ w d) (R : ℕ → ℕ)
    (hbridge : ∀ {v : Fin (w q) → ℝ} {vmin ξ : ℝ}, 0 < vmin → (∀ i, vmin ≤ |v i|) →
      (∃ i, 0 < v i) → (∃ i, v i < 0) → 0 < ξ →
      ∃ (C : Matrix (Fin (w (q + 1))) (Fin (w q)) ℝ) (v' : Fin (w (q + 1)) → ℝ) (ξ' ε : ℝ),
        C.rank = 2 ∧ 0 < ξ' ∧ 0 < ε ∧ (∀ i, 1 ≤ |v' i|) ∧ (∃ i, 0 < v' i) ∧ (∃ i, v' i < 0) ∧
        ∀ (A : Matrix (Fin (w (q + 1))) (Fin (w q)) ℝ) (T : (Fin (w (q + 1)) → ℝ) → ℝ) (N : ℕ),
          (∀ i j, |A i j - C i j| < ε) →
          (∀ x y, (brk (fun t => T ((1 - t) • x + t • y)) 0 1).Finite) →
          (∀ x y, (brk (fun t => T (layer A ((1 - t) • x + t • y))) 0 1).Finite) →
          SegGood T v' ξ' N → SegGood (fun z => T (layer A z)) v ξ (R N))
    (hub : ∀ (W : Weights w) (c : Fin (w d) → ℝ), sectors (net w t s W d c) ≤
      2 * w 0 * (∏ i ∈ Finset.range q, (w (i + 1) + 1)) *
        R (∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1))) :
    ∃ (W₀ : Weights w) (c₀ : Fin (w d) → ℝ), (∀ j, j < d → (W₀ j).rank = 2) ∧
      RobustAt w t s d W₀ c₀ (2 * w 0 * (∏ i ∈ Finset.range q, (w (i + 1) + 1)) *
        R (∏ i ∈ Finset.Ico (q + 1) d, (w (i + 1) + 1))) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq.le
  obtain ⟨W₁, v, vmin, ξ, ε₁, hrank₁, hvmin, hv, _, hvp, hvn, hξ, hε₁, hcyc⟩ :=
    altCycle_prefix w q (fun j hj => hw j (by omega)) t s ht hs hq_s
      fun i hi1 hi2 => h4 i hi1 (by omega) (by omega)
  obtain ⟨C, v', ξ', ε₂, hCrank, hξ', hε₂, hv', hvp', hvn', hC⟩ := hbridge hvmin hv hvp hvn hξ
  obtain ⟨W₂, c₀, ε₃, hrank₂, hε₃, htail⟩ := tailSpec_exists w (q + 1) r (by omega)
    (fun i hi1 hi2 => h4 i (by omega) hi2 (by omega)) hlast v' 1 ξ' one_pos hv' hvp' hvn' hξ'
  let W₀ : Weights w := fun j =>
    if j < q then W₁ j else if hj : j = q then hj ▸ C else W₂ j
  have hW₀q : W₀ q = C := by simp [W₀]
  have hW₀l : ∀ j, j < q → W₀ j = W₁ j := fun j hj => if_pos hj
  have hW₀g : ∀ j, q < j → W₀ j = W₂ j := fun j hj =>
    (if_neg (show ¬ j < q by omega)).trans (dif_neg (show ¬ j = q by omega))
  refine ⟨W₀, c₀, fun j hj => ?_, min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃),
    fun W c hW hc => ?_⟩
  · rcases lt_trichotomy j q with h | rfl | h
    · rw [hW₀l j h]; exact hrank₁ j h
    · rw [hW₀q]; exact hCrank
    · rw [hW₀g j h]; exact hrank₂ j (by omega) hj
  · have hea := min_le_left ε₁ (min ε₂ ε₃)
    have heb := (min_le_right ε₁ (min ε₂ ε₃)).trans (min_le_left _ _)
    have hec := (min_le_right ε₁ (min ε₂ ε₃)).trans (min_le_right _ _)
    have hcycW := hcyc W fun j hj a b => by
      have h := hW j (by omega) a b
      rw [hW₀l j hj] at h
      exact h.trans_le hea
    have hT : SegGood (tailFrom w W (q + 1) r c) v' ξ'
        (∏ i ∈ Finset.Ico (q + 1) (q + 1 + r), (w (i + 1) + 1)) :=
      htail W c (fun j hj1 hj2 a b => by
        have h := hW j hj2 a b
        rw [hW₀g j (by omega)] at h
        exact h.trans_le hec) fun i => (hc i).trans_le hec
    have hUB := UB_tailFrom w W (q + 1) r c
    have hS := hC (W q) (tailFrom w W (q + 1) r c) _ (fun a b => by
        have h := hW q (by omega) a b
        rw [hW₀q] at h
        exact h.trans_le heb)
      (fun x y => (hUB _ 0 1 zero_le_one (affOn_segment x y 0 1)).1)
      (fun x y => (hUB.layer (W q) _ 0 1 zero_le_one (affOn_segment x y 0 1)).1) hT
    have hnet : net w t s W (q + 1 + r) c = fun z =>
        tailFrom w W (q + 1) r c (layer (W q) (hiddenLayer w W (firstLayer t s z) q)) := by
      funext z
      exact (tailFrom_hiddenLayer w W (q := q + 1) (r := r) rfl (HEq.refl c)
        (firstLayer t s z)).symm
    have hfin := (net_finite_and_le_fullBound w (q + 1 + r) (by omega) hw t s W c).1
    have hhom := posHomog_net w t s W (q + 1 + r) c
    rw [hnet] at hfin hhom
    have hlow := segGood_cycle (T := fun z => tailFrom w W (q + 1) r c (layer (W q) z)) hhom hfin
      hcycW hS
    rw [← hnet] at hlow
    exact le_antisymm (hub W c) (hlow.trans (le_max_right _ _))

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
  refine ⟨fun W c => intermediate_width_two_ub w d q hq hw t s ht h2 W c, fun hq_s h4 hlast => ?_⟩
  exact robustAt_of_bridge w d q hq hw t s ht hs hq_s h4 hlast (fun N => 2 + N)
    (fun hvmin hv hvp hvn hξ => by
      simp only [Nat.add_comm 2]
      exact narrowStep_two h2 hvmin hv hvp hvn hξ)
    fun W c => intermediate_width_two_ub w d q hq hw t s ht h2 W c

end PlanarReluRobustTiedSectorSaturation
