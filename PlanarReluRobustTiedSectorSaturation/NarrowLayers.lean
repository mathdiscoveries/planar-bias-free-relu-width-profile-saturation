/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.CycleCount

/-!
# Layers of width two and three in front of a good tail

Let `x = (v · z) / (|v| · z)` be the normalized coordinate of the layer before the narrow one and
`β = ξ / 5`. All rows below are multiples of `|v| · z`.

* Width two: the rows `β - x` and `β + x`. Both are active exactly for `|x| < β`; there the layer
  runs from one side of the next coordinate to the other. With the two knots this gives `N + 2`
  breaks and vertices from a tail with `N` (`segGood_two`).
* Width three: the rows `-x`, `x + β` and `3 (x - β)`, followed by the signs `(-1, 1, -1)`. The
  layer crosses the next coordinate twice, once between the first two knots and once after the
  third, which gives `2 N + 2` (`segGood_three`).

The rows of both centres span a plane, so the centres have rank two, and all sign facts keep a
margin, so they survive small changes of every entry.
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped BigOperators Topology
open Set

/-- A row near `a v + b |v|` takes nearly the value `a x + b`, in units of `|v| · z`; every sign
fact about the narrow layers follows from this estimate. -/
theorem row_near {n : ℕ} {v z row : Fin n → ℝ} {vmin ε a b : ℝ} (hvmin : 0 < vmin)
    (hv : ∀ i, vmin ≤ |v i|) (hz : ∀ i, 0 ≤ z i) (hne : z ≠ 0) (hε : 0 ≤ ε)
    (hrow : ∀ i, |row i - (a * v i + b * |v i|)| < ε * vmin) :
    |row ⬝ᵥ z - (absVec v ⬝ᵥ z) * (a * normCoord v z + b)| ≤ ε * (absVec v ⬝ᵥ z) := by
  have hA : 0 < absVec v ⬝ᵥ z := absVec_dot_pos hvmin hv hz hne
  have hx : (absVec v ⬝ᵥ z) * normCoord v z = v ⬝ᵥ z := by
    unfold normCoord; field_simp
  have he : row ⬝ᵥ z - (absVec v ⬝ᵥ z) * (a * normCoord v z + b) =
      ∑ i, (row i - (a * v i + b * |v i|)) * z i := by
    have h1 : (absVec v ⬝ᵥ z) * (a * normCoord v z + b) =
        a * (v ⬝ᵥ z) + b * (absVec v ⬝ᵥ z) := by rw [← hx]; ring
    rw [h1]
    simp only [dotProduct, absVec, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  calc |∑ i, (row i - (a * v i + b * |v i|)) * z i|
      ≤ ∑ i, |(row i - (a * v i + b * |v i|)) * z i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (ε * vmin) * z i := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (hz i)]
        exact mul_le_mul_of_nonneg_right (hrow i).le (hz i)
    _ = ε * (vmin * ∑ i, z i) := by rw [← Finset.mul_sum]; ring
    _ ≤ ε * (absVec v ⬝ᵥ z) := mul_le_mul_of_nonneg_left (mul_sum_le_absVec_dot hv hz) hε

/-- A row that changes sign along a segment has one knot, and the row is its slope times the
distance from the knot. -/
theorem exists_knot {a b : ℝ} (h : a * b < 0) : ∃ l ∈ Ioo (0 : ℝ) 1, b - a ≠ 0 ∧
    ∀ t : ℝ, (1 - t) * a + t * b = (b - a) * (t - l) := by
  have hne : b - a ≠ 0 := fun e => by
    have : b = a := by linarith
    rw [this] at h
    linarith [mul_self_nonneg a]
  refine ⟨-a / (b - a), ?_, hne, fun t => by field_simp; ring⟩
  rcases mul_neg_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
      (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
  · exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- A knot adds one to the breaks on its two sides. -/
theorem ncard_brk_split_le {F : ℝ → ℝ} {u v w : ℝ} (huv : u < v) (hvw : v < w)
    (hfin : (brk F u w).Finite) (hv : ¬ AffAt F v) :
    (brk F u v).ncard + (brk F v w).ncard + 1 ≤ (brk F u w).ncard := by
  have hs := brk_split huv hvw hv
  refine (brk_split_ncard huv hvw hv (hfin.subset ?_) (hfin.subset ?_)).2.ge
  · rw [hs]; exact Set.subset_union_left
  · rw [hs]; exact (Set.subset_insert _ _).trans Set.subset_union_right

/-- Splits a linear functional of a layer into its hinges, so that the hinge of one row can be
treated apart from the others at a knot. -/
theorem linear_layer {m n : ℕ} (G : (Fin m → ℝ) →ₗ[ℝ] ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin n → ℝ) :
    G (layer A z) = ∑ i, max 0 (A.mulVec z i) * G (fun j => if i = j then 1 else 0) := by
  rw [LinearMap.pi_apply_eq_sum_univ G (layer A z)]
  rfl

/-- The same for a masked layer; gives the sign of an end functional at the far end. -/
theorem linear_maskMap {m n : ℕ} (G : (Fin m → ℝ) →ₗ[ℝ] ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) (z : Fin n → ℝ) :
    G (maskMap A S z) = ∑ i ∈ S, A.mulVec z i * G (fun j => if i = j then 1 else 0) := by
  rw [LinearMap.pi_apply_eq_sum_univ G (maskMap A S z)]
  change ∑ i, (if i ∈ S then A.mulVec z i else 0) * _ = _
  simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- Nonnegative nonzero vectors stay so along a segment, so the sign facts hold on all of it. -/
theorem segment_nonneg_ne_zero {n : ℕ} {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0)
    (hy : ∀ i, 0 ≤ y i) (hy0 : y ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ i, 0 ≤ ((1 - t) • x + t • y) i) ∧ (1 - t) • x + t • y ≠ 0 := by
  have h1 : ∀ i, 0 ≤ (1 - t) * x i := fun i => mul_nonneg (sub_nonneg.2 ht.2) (hx i)
  have h2 : ∀ i, 0 ≤ t * y i := fun i => mul_nonneg ht.1 (hy i)
  refine ⟨fun i => add_nonneg (h1 i) (h2 i), fun h => ?_⟩
  have h3 : ∀ i, (1 - t) * x i + t * y i = 0 := fun i => congrFun h i
  rcases ht.1.eq_or_lt with h0 | h0
  · refine hx0 (funext fun i => ?_)
    have := h3 i
    rw [← h0] at this
    simpa using this
  · refine hy0 (funext fun i => ?_)
    have h4 : t * y i = 0 := by linarith [h1 i, h2 i, h3 i]
    exact (mul_eq_zero.1 h4).resolve_left h0.ne'

/-- A layer is affine on a piece of a segment where no row changes sign. -/
theorem affOn_layer_segment {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {x y : Fin n → ℝ}
    (S : Finset (Fin m)) {u v : ℝ}
    (h1 : ∀ t ∈ Icc u v, ∀ i ∈ S, 0 ≤ A.mulVec ((1 - t) • x + t • y) i)
    (h2 : ∀ t ∈ Icc u v, ∀ i ∉ S, A.mulVec ((1 - t) • x + t • y) i ≤ 0) :
    AffOn (fun t => layer A ((1 - t) • x + t • y)) u v := by
  obtain ⟨p, q, hpq⟩ := (affOn_segment x y u v).map (maskMap A S)
  exact ⟨p, q, fun t ht => (layer_eq_maskMap (h1 t ht) (h2 t ht)).trans (hpq t ht)⟩

/-- Width two in front of a good tail. About the rows only sign facts are assumed; the breaks of the
tail, alone and behind the layer, are assumed finite on every segment. -/
theorem segGood_two {n N : ℕ} {A : Matrix (Fin 2) (Fin n) ℝ} {T : (Fin 2 → ℝ) → ℝ}
    {v : Fin n → ℝ} {ξ : ℝ} (hT : SegGood T ![-1, 1] 1 N)
    (hfin : ∀ x y, (brk (fun t => T ((1 - t) • x + t • y)) 0 1).Finite)
    (hfin' : ∀ x y, (brk (fun t => T (layer A ((1 - t) • x + t • y))) 0 1).Finite)
    (hneg : ∀ z, (∀ i, 0 ≤ z i) → z ≠ 0 → normCoord v z ≤ -ξ →
      0 < A.mulVec z 0 ∧ A.mulVec z 1 < 0)
    (hpos : ∀ z, (∀ i, 0 ≤ z i) → z ≠ 0 → ξ ≤ normCoord v z →
      A.mulVec z 0 < 0 ∧ 0 < A.mulVec z 1)
    (hknot : ∀ z, (∀ i, 0 ≤ z i) → z ≠ 0 → A.mulVec z 1 = 0 → 0 < A.mulVec z 0) :
    SegGood (fun z => T (layer A z)) v ξ (N + 2) := by
  obtain ⟨Gn, Gp, hTn, hTp, hTa⟩ := hT
  -- the layer with one active row
  have hone0 : ∀ z, 0 < A.mulVec z 0 → A.mulVec z 1 ≤ 0 →
      (∀ i, 0 ≤ layer A z i) ∧ layer A z ≠ 0 ∧ normCoord ![-1, 1] (layer A z) ≤ -1 := by
    intro z h0 h1
    have e0 : layer A z 0 = A.mulVec z 0 := max_eq_right h0.le
    have e1 : layer A z 1 = 0 := max_eq_left h1
    refine ⟨fun i => le_max_left _ _, fun h => h0.ne' (e0 ▸ congrFun h 0), le_of_eq ?_⟩
    simp only [normCoord, absVec, dotProduct, Fin.sum_univ_two, e0, e1, Matrix.cons_val_zero,
      Matrix.cons_val_one, abs_neg, abs_one]
    field_simp
    ring
  have hone1 : ∀ z, A.mulVec z 0 ≤ 0 → 0 < A.mulVec z 1 →
      (∀ i, 0 ≤ layer A z i) ∧ layer A z ≠ 0 ∧ 1 ≤ normCoord ![-1, 1] (layer A z) := by
    intro z h0 h1
    have e0 : layer A z 0 = 0 := max_eq_left h0
    have e1 : layer A z 1 = A.mulVec z 1 := max_eq_right h1.le
    refine ⟨fun i => le_max_left _ _, fun h => h1.ne' (e1 ▸ congrFun h 1), le_of_eq ?_⟩
    simp only [normCoord, absVec, dotProduct, Fin.sum_univ_two, e0, e1, Matrix.cons_val_zero,
      Matrix.cons_val_one, abs_neg, abs_one]
    field_simp
    ring
  have hTn' := fun z h0 h1 => hTn _ (hone0 z h0 h1).1 (hone0 z h0 h1).2.1 (hone0 z h0 h1).2.2
  have hTp' := fun z h0 h1 => hTp _ (hone1 z h0 h1).1 (hone1 z h0 h1).2.1 (hone1 z h0 h1).2.2
  let g : Fin 2 → ℝ := fun i => Gn fun j => if i = j then 1 else 0
  let g' : Fin 2 → ℝ := fun i => Gp fun j => if i = j then 1 else 0
  have hGn : ∀ z, Gn (layer A z) = max 0 (A.mulVec z 0) * g 0 + max 0 (A.mulVec z 1) * g 1 :=
    fun z => by rw [linear_layer, Fin.sum_univ_two]
  have hGp : ∀ z, Gp (layer A z) = max 0 (A.mulVec z 0) * g' 0 + max 0 (A.mulVec z 1) * g' 1 :=
    fun z => by rw [linear_layer, Fin.sum_univ_two]
  have hm0 : ∀ z, 0 ≤ A.mulVec z 0 → A.mulVec z 1 ≤ 0 → layer A z = maskMap A {0} z :=
    fun z h0 h1 => layer_eq_maskMap (by simpa using h0) (by
      intro i hi; fin_cases i
      · simp at hi
      · exact h1)
  have hm1 : ∀ z, A.mulVec z 0 ≤ 0 → 0 ≤ A.mulVec z 1 → layer A z = maskMap A {1} z :=
    fun z h0 h1 => layer_eq_maskMap (by simpa using h1) (by
      intro i hi; fin_cases i
      · exact h0
      · simp at hi)
  refine ⟨Gn.comp (maskMap A {0}), Gp.comp (maskMap A {1}), fun z hz hne hx => ?_,
    fun z hz hne hx => ?_, fun x y hx hxne hy hyne hxx hxy => ?_⟩
  · have h := hneg z hz hne hx
    rw [LinearMap.comp_apply, ← hm0 z h.1.le h.2.le]
    exact hTn' z h.1 h.2.le
  · have h := hpos z hz hne hx
    rw [LinearMap.comp_apply, ← hm1 z h.1.le h.2.le]
    exact hTp' z h.1.le h.2
  · let ch : ℝ → Fin n → ℝ := fun t => (1 - t) • x + t • y
    let F : ℝ → ℝ := fun t => T (layer A (ch t))
    obtain ⟨ha0, ha1⟩ := hneg x hx hxne hxx
    obtain ⟨hb0, hb1⟩ := hpos y hy hyne hxy
    obtain ⟨l₁, hl₁, hs₁, hR1⟩ := exists_knot (mul_neg_of_neg_of_pos ha1 hb1)
    obtain ⟨l₂, hl₂, hs₂, hR0⟩ := exists_knot (mul_neg_of_pos_of_neg ha0 hb0)
    have hr0 : ∀ t, A.mulVec (ch t) 0 = (A.mulVec y 0 - A.mulVec x 0) * (t - l₂) := fun t => by
      rw [← hR0 t]; exact mulVec_segment A x y t 0
    have hr1 : ∀ t, A.mulVec (ch t) 1 = (A.mulVec y 1 - A.mulVec x 1) * (t - l₁) := fun t => by
      rw [← hR1 t]; exact mulVec_segment A x y t 1
    have hd0 : A.mulVec y 0 - A.mulVec x 0 < 0 := by linarith
    have hd1 : 0 < A.mulVec y 1 - A.mulVec x 1 := by linarith
    have hch : ∀ t ∈ Icc (0 : ℝ) 1, (∀ i, 0 ≤ ch t i) ∧ ch t ≠ 0 := fun t ht =>
      segment_nonneg_ne_zero hx hxne hy hyne ht
    have hl : l₁ < l₂ := by
      have h := hknot (ch l₁) (hch l₁ ⟨hl₁.1.le, hl₁.2.le⟩).1 (hch l₁ ⟨hl₁.1.le, hl₁.2.le⟩).2
        (by rw [hr1, sub_self, mul_zero])
      rw [hr0] at h
      by_contra hc
      linarith [mul_nonpos_iff.2 (Or.inr ⟨hd0.le, sub_nonneg.2 (not_lt.1 hc)⟩)]
    have r0pos : ∀ t, t < l₂ → 0 < A.mulVec (ch t) 0 := fun t ht => by
      rw [hr0]; exact mul_pos_of_neg_of_neg hd0 (by linarith)
    have r0neg : ∀ t, l₂ ≤ t → A.mulVec (ch t) 0 ≤ 0 := fun t ht => by
      rw [hr0]; exact mul_nonpos_iff.2 (Or.inr ⟨hd0.le, by linarith⟩)
    have r1pos : ∀ t, l₁ < t → 0 < A.mulVec (ch t) 1 := fun t ht => by
      rw [hr1]; exact mul_pos hd1 (by linarith)
    have r1neg : ∀ t, t ≤ l₁ → A.mulVec (ch t) 1 ≤ 0 := fun t ht => by
      rw [hr1]; exact mul_nonpos_iff.2 (Or.inl ⟨hd1.le, by linarith⟩)
    have hvL := hTn' (ch l₁) (r0pos l₁ hl) (r1neg l₁ le_rfl)
    have hvR := hTp' (ch l₂) (r0neg l₂ le_rfl) (r1pos l₂ hl)
    -- the middle piece
    have haff : AffOn (fun t => layer A (ch t)) l₁ l₂ := by
      refine affOn_layer_segment Finset.univ (fun t ht i _ => ?_)
        fun t ht i hi => absurd (Finset.mem_univ i) hi
      fin_cases i
      · rcases ht.2.lt_or_eq with h | h
        · exact (r0pos t h).le
        · change 0 ≤ A.mulVec (ch t) 0; rw [hr0, h, sub_self, mul_zero]
      · rcases ht.1.lt_or_eq with h | h
        · exact (r1pos t h).le
        · change 0 ≤ A.mulVec (ch t) 1; rw [hr1, h, sub_self, mul_zero]
    have hL := hone0 (ch l₁) (r0pos l₁ hl) (r1neg l₁ le_rfl)
    have hR := hone1 (ch l₂) (r0neg l₂ le_rfl) (r1pos l₂ hl)
    have hmid : PieceGood F (fun t => layer A (ch t)) Gn Gp N l₁ l₂ :=
      ArcGood.piece (T := T) (H := fun t => layer A (ch t))
        (hTa _ _ hL.1 hL.2.1 hR.1 hR.2.1 hL.2.2 hR.2.2) (hfin _ _) hl haff fun _ _ => rfl
    have hg0 : 0 < g 0 := by
      have h := hvL.2
      rw [hGn, max_eq_left (r1neg l₁ le_rfl), zero_mul, add_zero] at h
      exact pos_of_mul_pos_right h (le_max_left _ _)
    have hg1' : 0 < g' 1 := by
      have h := hvR.2
      rw [hGp, max_eq_left (r0neg l₂ le_rfl), zero_mul, zero_add] at h
      exact pos_of_mul_pos_right h (le_max_left _ _)
    -- both knots are breaks
    have hbr1 : ¬ AffAt F l₁ := by
      obtain ⟨δ, hδ, hδl, heq, t₁, ht₁, -, hn⟩ := hmid.left
      have hg1 : g 1 ≠ 0 := fun h => by
        rw [hGn, h, mul_zero, add_zero] at hn
        linarith [mul_nonneg (le_max_left 0 (A.mulVec (ch t₁) 0)) hg0.le]
      refine not_affAt_of_hinge (a := -(A.mulVec y 0 - A.mulVec x 0) * l₂ * g 0)
        (b := (A.mulVec y 0 - A.mulVec x 0) * g 0) (g := g 1) hδ hd1.ne' hg1 fun t ht => ?_
      have ht2 : A.mulVec (ch t) 0 = _ := hr0 t
      have h0 : 0 ≤ A.mulVec (ch t) 0 := by
        rw [hr0]; exact mul_nonneg_iff.2 (Or.inr ⟨hd0.le, by linarith [ht.2]⟩)
      have hF : F t = Gn (layer A (ch t)) := by
        rcases le_or_gt l₁ t with h | h
        · exact heq t ⟨h, ht.2⟩
        · exact (hTn' (ch t) (r0pos t (h.trans hl)) (r1neg t h.le)).1
      rw [hF, hGn, max_eq_right h0, hr0, hr1]
      ring
    have hbr2 : ¬ AffAt F l₂ := by
      obtain ⟨δ, hδ, hδl, heq, t₂, ht₂, -, hn⟩ := hmid.right
      have hg0' : g' 0 ≠ 0 := fun h => by
        rw [hGp, h, mul_zero, zero_add] at hn
        linarith [mul_nonneg (le_max_left 0 (A.mulVec (ch t₂) 1)) hg1'.le]
      refine not_affAt_of_hinge (a := -(A.mulVec y 1 - A.mulVec x 1) * l₁ * g' 1)
        (b := (A.mulVec y 1 - A.mulVec x 1) * g' 1) (g := g' 0) hδ hd0.ne hg0' fun t ht => ?_
      have h1 : 0 ≤ A.mulVec (ch t) 1 := by
        rw [hr1]; exact mul_nonneg hd1.le (by linarith [ht.1])
      have hF : F t = Gp (layer A (ch t)) := by
        rcases le_or_gt t l₂ with h | h
        · exact heq t ⟨ht.1, h⟩
        · exact (hTp' (ch t) (r0neg t h.le) (r1pos t (hl.trans h))).1
      rw [hF, hGp, max_eq_right h1, hr0, hr1]
      ring
    have hf01 : (brk F 0 1).Finite := hfin' x y
    have hf1 : (brk F l₁ 1).Finite := hf01.subset fun s hs => ⟨⟨hl₁.1.trans hs.1.1, hs.1.2⟩, hs.2⟩
    have hc1 := ncard_brk_split_le hl₁.1 hl₁.2 hf01 hbr1
    have hc2 := ncard_brk_split_le hl hl₂.2 hf1 hbr2
    have hc3 := hmid.count
    have e0 : ch 0 = x := by simp [ch]
    have e1 : ch 1 = y := by simp [ch]
    refine ⟨?_, ⟨l₁, hl₁.1, hl₁.2.le, fun t ht => ?_, 1, ⟨zero_lt_one, le_rfl⟩, ?_⟩,
      1 - l₂, by linarith [hl₂.2], by linarith [hl₂.1], fun t ht => ?_, 0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
    · change N + 2 ≤ (brk F 0 1).ncard + 1
      omega
    · have h0 := r0pos t (ht.2.trans_lt hl)
      change T (layer A (ch t)) = Gn (maskMap A {0} (ch t))
      rw [← hm0 _ h0.le (r1neg t ht.2)]
      exact (hTn' _ h0 (r1neg t ht.2)).1
    · change Gn (maskMap A {0} (ch 1)) < 0
      rw [e1, linear_maskMap, Finset.sum_singleton]
      exact mul_neg_of_neg_of_pos hb0 hg0
    · have h1 := r1pos t (by linarith [ht.1])
      change T (layer A (ch t)) = Gp (maskMap A {1} (ch t))
      rw [← hm1 _ (r0neg t (by linarith [ht.1])) h1.le]
      exact (hTp' _ (r0neg t (by linarith [ht.1])) h1).1
    · change Gp (maskMap A {1} (ch 0)) < 0
      rw [e0, linear_maskMap, Finset.sum_singleton]
      exact mul_neg_of_neg_of_pos ha1 hg1'

/-- Width three in front of a good tail. About the rows only sign facts are assumed and, where the
coordinate is at least `ξ`, that five times row `1` is at most three times row `2`; the breaks of
the tail, alone and behind the layer, are assumed finite on every segment. -/
theorem segGood_three {n N : ℕ} {A : Matrix (Fin 3) (Fin n) ℝ} {T : (Fin 3 → ℝ) → ℝ}
    {v : Fin n → ℝ} {ξ : ℝ} (hT : SegGood T ![-1, 1, -1] (1 / 4) N)
    (hfin : ∀ x y, (brk (fun t => T ((1 - t) • x + t • y)) 0 1).Finite)
    (hfin' : ∀ x y, (brk (fun t => T (layer A ((1 - t) • x + t • y))) 0 1).Finite)
    (hneg : ∀ z, (∀ i, 0 ≤ z i) → z ≠ 0 → normCoord v z ≤ -ξ →
      0 < A.mulVec z 0 ∧ A.mulVec z 1 < 0 ∧ A.mulVec z 2 < 0)
    (hpos : ∀ z, (∀ i, 0 ≤ z i) → z ≠ 0 → ξ ≤ normCoord v z →
      A.mulVec z 0 < 0 ∧ 0 < A.mulVec z 1 ∧ 0 < A.mulVec z 2 ∧
        5 * A.mulVec z 1 ≤ 3 * A.mulVec z 2)
    (hknot₁ : ∀ z, (∀ i, 0 ≤ z i) → z ≠ 0 → A.mulVec z 1 = 0 → 0 < A.mulVec z 0)
    (hknot₂ : ∀ z, (∀ i, 0 ≤ z i) → z ≠ 0 → A.mulVec z 0 = 0 → A.mulVec z 2 < 0) :
    SegGood (fun z => T (layer A z)) v ξ (2 * N + 2) := by
  obtain ⟨Gn, Gp, hTn, hTp, hTa⟩ := hT
  -- the layer with only the first, only the second, or the last two rows active
  have hone0 : ∀ z, 0 < A.mulVec z 0 → A.mulVec z 1 ≤ 0 → A.mulVec z 2 ≤ 0 →
      (∀ i, 0 ≤ layer A z i) ∧ layer A z ≠ 0 ∧
        normCoord ![-1, 1, -1] (layer A z) ≤ -(1 / 4) := by
    intro z h0 h1 h2
    have e0 : layer A z 0 = A.mulVec z 0 := max_eq_right h0.le
    have e1 : layer A z 1 = 0 := max_eq_left h1
    have e2 : layer A z 2 = 0 := max_eq_left h2
    refine ⟨fun i => le_max_left _ _, fun h => h0.ne' (e0 ▸ congrFun h 0), ?_⟩
    have hc : normCoord ![-1, 1, -1] (layer A z) = -A.mulVec z 0 / A.mulVec z 0 := by
      simp [normCoord, absVec, dotProduct, Fin.sum_univ_three, e0, e1, e2]
    rw [hc, neg_div, div_self h0.ne']
    norm_num
  have hone1 : ∀ z, A.mulVec z 0 ≤ 0 → 0 < A.mulVec z 1 → A.mulVec z 2 ≤ 0 →
      (∀ i, 0 ≤ layer A z i) ∧ layer A z ≠ 0 ∧
        1 / 4 ≤ normCoord ![-1, 1, -1] (layer A z) := by
    intro z h0 h1 h2
    have e0 : layer A z 0 = 0 := max_eq_left h0
    have e1 : layer A z 1 = A.mulVec z 1 := max_eq_right h1.le
    have e2 : layer A z 2 = 0 := max_eq_left h2
    refine ⟨fun i => le_max_left _ _, fun h => h1.ne' (e1 ▸ congrFun h 1), ?_⟩
    have hc : normCoord ![-1, 1, -1] (layer A z) = A.mulVec z 1 / A.mulVec z 1 := by
      simp [normCoord, absVec, dotProduct, Fin.sum_univ_three, e0, e1, e2]
    rw [hc, div_self h1.ne']
    norm_num
  have htwo : ∀ z, A.mulVec z 0 ≤ 0 → 0 < A.mulVec z 1 → 0 < A.mulVec z 2 →
      5 * A.mulVec z 1 ≤ 3 * A.mulVec z 2 →
      (∀ i, 0 ≤ layer A z i) ∧ layer A z ≠ 0 ∧
        normCoord ![-1, 1, -1] (layer A z) ≤ -(1 / 4) := by
    intro z h0 h1 h2 h3
    have e0 : layer A z 0 = 0 := max_eq_left h0
    have e1 : layer A z 1 = A.mulVec z 1 := max_eq_right h1.le
    have e2 : layer A z 2 = A.mulVec z 2 := max_eq_right h2.le
    refine ⟨fun i => le_max_left _ _, fun h => h1.ne' (e1 ▸ congrFun h 1), ?_⟩
    have hc : normCoord ![-1, 1, -1] (layer A z) =
        (A.mulVec z 1 - A.mulVec z 2) / (A.mulVec z 1 + A.mulVec z 2) := by
      simp [normCoord, absVec, dotProduct, Fin.sum_univ_three, e0, e1, e2, sub_eq_add_neg]
    rw [hc, div_le_iff₀ (add_pos h1 h2)]
    linarith
  have hTn' := fun z h0 h1 h2 =>
    hTn _ (hone0 z h0 h1 h2).1 (hone0 z h0 h1 h2).2.1 (hone0 z h0 h1 h2).2.2
  have hTp' := fun z h0 h1 h2 =>
    hTp _ (hone1 z h0 h1 h2).1 (hone1 z h0 h1 h2).2.1 (hone1 z h0 h1 h2).2.2
  have hTt' := fun z h0 h1 h2 h3 =>
    hTn _ (htwo z h0 h1 h2 h3).1 (htwo z h0 h1 h2 h3).2.1 (htwo z h0 h1 h2 h3).2.2
  let g : Fin 3 → ℝ := fun i => Gn fun j => if i = j then 1 else 0
  let g' : Fin 3 → ℝ := fun i => Gp fun j => if i = j then 1 else 0
  have hGn : ∀ z, Gn (layer A z) = max 0 (A.mulVec z 0) * g 0 + max 0 (A.mulVec z 1) * g 1 +
      max 0 (A.mulVec z 2) * g 2 := fun z => by rw [linear_layer, Fin.sum_univ_three]
  have hGp : ∀ z, Gp (layer A z) = max 0 (A.mulVec z 0) * g' 0 + max 0 (A.mulVec z 1) * g' 1 +
      max 0 (A.mulVec z 2) * g' 2 := fun z => by rw [linear_layer, Fin.sum_univ_three]
  have hm0 : ∀ z, 0 ≤ A.mulVec z 0 → A.mulVec z 1 ≤ 0 → A.mulVec z 2 ≤ 0 →
      layer A z = maskMap A {0} z :=
    fun z h0 h1 h2 => layer_eq_maskMap (by simpa using h0) (by
      intro i hi; fin_cases i
      · simp at hi
      · exact h1
      · exact h2)
  have hm12 : ∀ z, A.mulVec z 0 ≤ 0 → 0 ≤ A.mulVec z 1 → 0 ≤ A.mulVec z 2 →
      layer A z = maskMap A {1, 2} z :=
    fun z h0 h1 h2 => layer_eq_maskMap (by
      intro i hi; fin_cases i
      · simp at hi
      · exact h1
      · exact h2) (by
      intro i hi; fin_cases i
      · exact h0
      · simp at hi
      · simp at hi)
  refine ⟨Gn.comp (maskMap A {0}), Gn.comp (maskMap A {1, 2}), fun z hz hne hx => ?_,
    fun z hz hne hx => ?_, fun x y hx hxne hy hyne hxx hxy => ?_⟩
  · have h := hneg z hz hne hx
    rw [LinearMap.comp_apply, ← hm0 z h.1.le h.2.1.le h.2.2.le]
    exact hTn' z h.1 h.2.1.le h.2.2.le
  · have h := hpos z hz hne hx
    rw [LinearMap.comp_apply, ← hm12 z h.1.le h.2.1.le h.2.2.1.le]
    exact hTt' z h.1.le h.2.1 h.2.2.1 h.2.2.2
  · let ch : ℝ → Fin n → ℝ := fun t => (1 - t) • x + t • y
    let F : ℝ → ℝ := fun t => T (layer A (ch t))
    have e0 : ch 0 = x := by simp [ch]
    have e1 : ch 1 = y := by simp [ch]
    obtain ⟨ha0, ha1, ha2⟩ := hneg x hx hxne hxx
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hpos y hy hyne hxy
    obtain ⟨l₁, hl₁, hs₁, hR1⟩ := exists_knot (mul_neg_of_neg_of_pos ha1 hb1)
    obtain ⟨l₂, hl₂, hs₂, hR0⟩ := exists_knot (mul_neg_of_pos_of_neg ha0 hb0)
    obtain ⟨l₃, hl₃, hs₃, hR2⟩ := exists_knot (mul_neg_of_neg_of_pos ha2 hb2)
    have hr0 : ∀ t, A.mulVec (ch t) 0 = (A.mulVec y 0 - A.mulVec x 0) * (t - l₂) := fun t => by
      rw [← hR0 t]; exact mulVec_segment A x y t 0
    have hr1 : ∀ t, A.mulVec (ch t) 1 = (A.mulVec y 1 - A.mulVec x 1) * (t - l₁) := fun t => by
      rw [← hR1 t]; exact mulVec_segment A x y t 1
    have hr2 : ∀ t, A.mulVec (ch t) 2 = (A.mulVec y 2 - A.mulVec x 2) * (t - l₃) := fun t => by
      rw [← hR2 t]; exact mulVec_segment A x y t 2
    have hd0 : A.mulVec y 0 - A.mulVec x 0 < 0 := by linarith
    have hd1 : 0 < A.mulVec y 1 - A.mulVec x 1 := by linarith
    have hd2 : 0 < A.mulVec y 2 - A.mulVec x 2 := by linarith
    have hch : ∀ t ∈ Ioo (0 : ℝ) 1, (∀ i, 0 ≤ ch t i) ∧ ch t ≠ 0 := fun t ht =>
      segment_nonneg_ne_zero hx hxne hy hyne ⟨ht.1.le, ht.2.le⟩
    have hl : l₁ < l₂ := by
      have h := hknot₁ (ch l₁) (hch l₁ hl₁).1 (hch l₁ hl₁).2 (by rw [hr1, sub_self, mul_zero])
      rw [hr0] at h
      by_contra hc
      linarith [mul_nonpos_iff.2 (Or.inr ⟨hd0.le, sub_nonneg.2 (not_lt.1 hc)⟩)]
    have hl' : l₂ < l₃ := by
      have h := hknot₂ (ch l₂) (hch l₂ hl₂).1 (hch l₂ hl₂).2 (by rw [hr0, sub_self, mul_zero])
      rw [hr2] at h
      by_contra hc
      linarith [mul_nonneg hd2.le (sub_nonneg.2 (not_lt.1 hc))]
    have r0pos : ∀ t, t < l₂ → 0 < A.mulVec (ch t) 0 := fun t ht => by
      rw [hr0]; exact mul_pos_of_neg_of_neg hd0 (by linarith)
    have r0neg : ∀ t, l₂ ≤ t → A.mulVec (ch t) 0 ≤ 0 := fun t ht => by
      rw [hr0]; exact mul_nonpos_iff.2 (Or.inr ⟨hd0.le, by linarith⟩)
    have r1pos : ∀ t, l₁ < t → 0 < A.mulVec (ch t) 1 := fun t ht => by
      rw [hr1]; exact mul_pos hd1 (by linarith)
    have r1neg : ∀ t, t ≤ l₁ → A.mulVec (ch t) 1 ≤ 0 := fun t ht => by
      rw [hr1]; exact mul_nonpos_iff.2 (Or.inl ⟨hd1.le, by linarith⟩)
    have r2nn : ∀ t, l₃ ≤ t → 0 ≤ A.mulVec (ch t) 2 := fun t ht => by
      rw [hr2]; exact mul_nonneg hd2.le (by linarith)
    have r2neg : ∀ t, t ≤ l₃ → A.mulVec (ch t) 2 ≤ 0 := fun t ht => by
      rw [hr2]; exact mul_nonpos_iff.2 (Or.inl ⟨hd2.le, by linarith⟩)
    have r0nn : ∀ t, t ≤ l₂ → 0 ≤ A.mulVec (ch t) 0 := fun t ht => by
      rw [hr0]; exact mul_nonneg_iff.2 (Or.inr ⟨hd0.le, by linarith⟩)
    have r1nn : ∀ t, l₁ ≤ t → 0 ≤ A.mulVec (ch t) 1 := fun t ht => by
      rw [hr1]; exact mul_nonneg hd1.le (by linarith)
    have hF1 : ∀ t ≤ l₁, F t = Gn (layer A (ch t)) := fun t ht =>
      (hTn' (ch t) (r0pos t (by linarith)) (r1neg t ht) (r2neg t (by linarith))).1
    have hF2 : ∀ t, l₂ ≤ t → t ≤ l₃ → F t = Gp (layer A (ch t)) := fun t ht ht' =>
      (hTp' (ch t) (r0neg t ht) (r1pos t (by linarith)) (r2neg t ht')).1
    have hvL := (hTn' (ch l₁) (r0pos l₁ hl) (r1neg l₁ le_rfl) (r2neg l₁ (by linarith))).2
    have hvR := (hTp' (ch l₂) (r0neg l₂ le_rfl) (r1pos l₂ hl) (r2neg l₂ hl'.le)).2
    -- the two pieces on which the next layer sees a change of sign
    have haff : AffOn (fun t => layer A (ch t)) l₁ l₂ := by
      refine affOn_layer_segment {0, 1} (fun t ht i hi => ?_) fun t ht i hi => ?_
      · fin_cases i
        · exact r0nn t ht.2
        · exact r1nn t ht.1
        · simp at hi
      · fin_cases i
        · simp at hi
        · simp at hi
        · exact r2neg t (by linarith [ht.2])
    have haff' : AffOn (fun t => layer A (ch t)) l₃ 1 := by
      refine affOn_layer_segment {1, 2} (fun t ht i hi => ?_) fun t ht i hi => ?_
      · fin_cases i
        · simp at hi
        · exact r1nn t (by linarith [ht.1])
        · exact r2nn t ht.1
      · fin_cases i
        · exact r0neg t (by linarith [ht.1])
        · simp at hi
        · simp at hi
    have hmid : PieceGood F (fun t => layer A (ch t)) Gn Gp N l₁ l₂ := by
      have hL := hone0 (ch l₁) (r0pos l₁ hl) (r1neg l₁ le_rfl) (r2neg l₁ (by linarith))
      have hR := hone1 (ch l₂) (r0neg l₂ le_rfl) (r1pos l₂ hl) (r2neg l₂ hl'.le)
      have harc := hTa _ _ hL.1 hL.2.1 hR.1 hR.2.1 hL.2.2 hR.2.2
      exact ArcGood.piece (T := T) (H := fun t => layer A (ch t)) harc (hfin _ _) hl haff
        fun _ _ => rfl
    have hlast : PieceGood F (fun t => layer A (ch t)) Gp Gn N l₃ 1 := by
      have hL := hone1 (ch l₃) (r0neg l₃ hl'.le) (r1pos l₃ (by linarith)) (r2neg l₃ le_rfl)
      have hR : (∀ i, 0 ≤ layer A (ch 1) i) ∧ layer A (ch 1) ≠ 0 ∧
          normCoord ![-1, 1, -1] (layer A (ch 1)) ≤ -(1 / 4) := by
        rw [e1]; exact htwo y hb0.le hb1 hb2 hb3
      have harc := (hTa _ _ hR.1 hR.2.1 hL.1 hL.2.1 hR.2.2 hL.2.2).symm
      exact ArcGood.piece (T := T) (H := fun t => layer A (ch t)) harc (hfin _ _) hl₃.2 haff'
        fun _ _ => rfl
    have hg0 : 0 < g 0 := by
      rw [hGn, max_eq_left (r1neg l₁ le_rfl), max_eq_left (r2neg l₁ (by linarith)), zero_mul,
        zero_mul, add_zero, add_zero] at hvL
      exact pos_of_mul_pos_right hvL (le_max_left _ _)
    have hg1' : 0 < g' 1 := by
      rw [hGp, max_eq_left (r0neg l₂ le_rfl), max_eq_left (r2neg l₂ hl'.le), zero_mul,
        zero_mul, zero_add, add_zero] at hvR
      exact pos_of_mul_pos_right hvR (le_max_left _ _)
    -- all three knots are breaks
    have hbr1 : ¬ AffAt F l₁ := by
      obtain ⟨δ, hδ, hδl, heq, t₁, ht₁, -, hn⟩ := hmid.left
      have hg1 : g 1 ≠ 0 := fun h => by
        rw [hGn, h, mul_zero, add_zero, max_eq_left (r2neg t₁ (by linarith [ht₁.2])), zero_mul,
          add_zero] at hn
        linarith [mul_nonneg (le_max_left 0 (A.mulVec (ch t₁) 0)) hg0.le]
      refine not_affAt_of_hinge (a := -(A.mulVec y 0 - A.mulVec x 0) * l₂ * g 0)
        (b := (A.mulVec y 0 - A.mulVec x 0) * g 0) (g := g 1) hδ hd1.ne' hg1 fun t ht => ?_
      have hF : F t = Gn (layer A (ch t)) := by
        rcases le_or_gt l₁ t with h | h
        · exact heq t ⟨h, ht.2⟩
        · exact hF1 t h.le
      rw [hF, hGn, max_eq_right (r0nn t (by linarith [ht.2])),
        max_eq_left (r2neg t (by linarith [ht.2])), hr0, hr1]
      ring
    have hbr2 : ¬ AffAt F l₂ := by
      obtain ⟨δ, hδ, hδl, heq, t₂, ht₂, -, hn⟩ := hmid.right
      have hg0' : g' 0 ≠ 0 := fun h => by
        rw [hGp, h, mul_zero, zero_add, max_eq_left (r2neg t₂ (by linarith [ht₂.2])), zero_mul,
          add_zero] at hn
        linarith [mul_nonneg (le_max_left 0 (A.mulVec (ch t₂) 1)) hg1'.le]
      refine not_affAt_of_hinge (δ := min δ (l₃ - l₂))
        (a := -(A.mulVec y 1 - A.mulVec x 1) * l₁ * g' 1)
        (b := (A.mulVec y 1 - A.mulVec x 1) * g' 1) (g := g' 0) (lt_min hδ (by linarith))
        hd0.ne hg0' fun t ht => ?_
      have m1 := min_le_left δ (l₃ - l₂)
      have m2 := min_le_right δ (l₃ - l₂)
      have hF : F t = Gp (layer A (ch t)) := by
        rcases le_or_gt t l₂ with h | h
        · exact heq t ⟨by linarith [ht.1], h⟩
        · exact hF2 t h.le (by linarith [ht.2])
      rw [hF, hGp, max_eq_right (r1nn t (by linarith [ht.1])),
        max_eq_left (r2neg t (by linarith [ht.2])), hr0, hr1]
      ring
    have hbr3 : ¬ AffAt F l₃ := by
      obtain ⟨δ, hδ, hδl, heq, t₁, ht₁, -, hn⟩ := hlast.left
      have hg2' : g' 2 ≠ 0 := fun h => by
        rw [hGp, h, mul_zero, add_zero, max_eq_left (r0neg t₁ (by linarith [ht₁.1])), zero_mul,
          zero_add] at hn
        linarith [mul_nonneg (le_max_left 0 (A.mulVec (ch t₁) 1)) hg1'.le]
      refine not_affAt_of_hinge (δ := min δ (l₃ - l₂))
        (a := -(A.mulVec y 1 - A.mulVec x 1) * l₁ * g' 1)
        (b := (A.mulVec y 1 - A.mulVec x 1) * g' 1) (g := g' 2) (lt_min hδ (by linarith))
        hd2.ne' hg2' fun t ht => ?_
      have m1 := min_le_left δ (l₃ - l₂)
      have m2 := min_le_right δ (l₃ - l₂)
      have hF : F t = Gp (layer A (ch t)) := by
        rcases le_or_gt l₃ t with h | h
        · exact heq t ⟨h, by linarith [ht.2]⟩
        · exact hF2 t (by linarith [ht.1]) h.le
      rw [hF, hGp, max_eq_left (r0neg t (by linarith [ht.1])),
        max_eq_right (r1nn t (by linarith [ht.1])), hr1, hr2]
      ring
    have hf0 : (brk F 0 1).Finite := hfin' x y
    have hf1 : (brk F l₁ 1).Finite := hf0.subset fun s hs => ⟨⟨hl₁.1.trans hs.1.1, hs.1.2⟩, hs.2⟩
    have hf2 : (brk F l₂ 1).Finite := hf0.subset fun s hs => ⟨⟨hl₂.1.trans hs.1.1, hs.1.2⟩, hs.2⟩
    have hc1 := ncard_brk_split_le hl₁.1 hl₁.2 hf0 hbr1
    have hc2 := ncard_brk_split_le hl hl₂.2 hf1 hbr2
    have hc3 := ncard_brk_split_le hl' hl₃.2 hf2 hbr3
    have hc4 := hmid.count
    have hc5 := hlast.count
    obtain ⟨δ, hδ, hδl, heq, t₂, ht₂, -, hn⟩ := hlast.right
    refine ⟨?_, ⟨l₁, hl₁.1, hl₁.2.le, fun t ht => ?_, 1, ⟨zero_lt_one, le_rfl⟩, ?_⟩,
      δ, hδ, by linarith [hl₃.1], fun t ht => ?_, t₂, ⟨by linarith [ht₂.1, hl₃.1], ht₂.2⟩, ?_⟩
    · change 2 * N + 2 ≤ (brk F 0 1).ncard + 1
      omega
    · change F t = Gn (maskMap A {0} (ch t))
      rw [← hm0 _ (r0nn t (by linarith [ht.2])) (r1neg t ht.2) (r2neg t (by linarith [ht.2]))]
      exact hF1 t ht.2
    · change Gn (maskMap A {0} (ch 1)) < 0
      rw [e1, linear_maskMap, Finset.sum_singleton]
      exact mul_neg_of_neg_of_pos hb0 hg0
    · change F t = Gn (maskMap A {1, 2} (ch t))
      rw [← hm12 _ (r0neg t (by linarith [ht.1])) (r1nn t (by linarith [ht.1]))
        (r2nn t (by linarith [ht.1]))]
      exact heq t ht
    · change Gn (maskMap A {1, 2} (ch t₂)) < 0
      rw [← hm12 _ (r0neg t₂ (by linarith [ht₂.1])) (r1nn t₂ (by linarith [ht₂.1]))
        (r2nn t₂ (by linarith [ht₂.1]))]
      exact hn

/-- The matrix with rows `a i • v + b i • |v|`; every narrow centre has this form. -/
def rowCenter {m n : ℕ} (v : Fin n → ℝ) (a b : Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => a i * v j + b i * |v j|

/-- Narrow centres have rank two as soon as two of their rows are independent. -/
theorem rowCenter_rank_two {m n : ℕ} {v : Fin n → ℝ} (hpos : ∃ i, 0 < v i) (hneg : ∃ i, v i < 0)
    {a b : Fin m → ℝ} (r₁ r₂ : Fin m) (h : a r₁ * b r₂ - b r₁ * a r₂ ≠ 0) :
    (rowCenter v a b).rank = 2 := by
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hneg
  exact rank_two_of_two_span _ v (absVec v) a b (fun _ => rfl) (linearIndep_vec_absVec hi hj)
    r₁ r₂ h

/-- The bridge of width two: a rank-two centre, a vector for the next layer and a radius within
which every layer raises the count of a good tail from `N` to `N + 2`. -/
theorem narrowStep_two {m n : ℕ} (hm : m = 2) {v : Fin n → ℝ} {vmin ξ : ℝ} (hvmin : 0 < vmin)
    (hv : ∀ i, vmin ≤ |v i|) (hpos : ∃ i, 0 < v i) (hneg : ∃ i, v i < 0) (hξ : 0 < ξ) :
    ∃ (C : Matrix (Fin m) (Fin n) ℝ) (v' : Fin m → ℝ) (ξ' ε : ℝ), C.rank = 2 ∧ 0 < ξ' ∧ 0 < ε ∧
      (∀ i, 1 ≤ |v' i|) ∧ (∃ i, 0 < v' i) ∧ (∃ i, v' i < 0) ∧
      ∀ (A : Matrix (Fin m) (Fin n) ℝ) (T : (Fin m → ℝ) → ℝ) (N : ℕ),
        (∀ i j, |A i j - C i j| < ε) →
        (∀ x y, (brk (fun t => T ((1 - t) • x + t • y)) 0 1).Finite) →
        (∀ x y, (brk (fun t => T (layer A ((1 - t) • x + t • y))) 0 1).Finite) →
        SegGood T v' ξ' N → SegGood (fun z => T (layer A z)) v ξ (N + 2) := by
  subst hm
  refine ⟨rowCenter v ![-1, 1] ![ξ / 5, ξ / 5], ![-1, 1], 1, ξ / 500 * vmin,
    rowCenter_rank_two hpos hneg 0 1 ?_, one_pos, by positivity, fun i => ?_, ⟨1, ?_⟩, ⟨0, ?_⟩,
    fun A T N hA hfin hfin' hT => ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ne_of_lt (by linarith)
  · fin_cases i <;> simp
  · simp
  · simp
  · have key : ∀ z, (∀ i, 0 ≤ z i) → z ≠ 0 → 0 < (absVec v ⬝ᵥ z) * ξ ∧
        |A.mulVec z 0 - (absVec v ⬝ᵥ z) * (-1 * normCoord v z + ξ / 5)| ≤
          ξ / 500 * (absVec v ⬝ᵥ z) ∧
        |A.mulVec z 1 - (absVec v ⬝ᵥ z) * (1 * normCoord v z + ξ / 5)| ≤
          ξ / 500 * (absVec v ⬝ᵥ z) := fun z hz hne =>
      ⟨mul_pos (absVec_dot_pos hvmin hv hz hne) hξ,
        row_near hvmin hv hz hne (by positivity) fun j => hA 0 j,
        row_near hvmin hv hz hne (by positivity) fun j => hA 1 j⟩
    refine segGood_two hT hfin hfin' (fun z hz hne hx => ?_) (fun z hz hne hx => ?_)
      fun z hz hne h1 => ?_
    all_goals
      obtain ⟨hp, k0, k1⟩ := key z hz hne
      have hW := absVec_dot_pos hvmin hv hz hne
      rw [abs_le] at k0 k1
    · have := mul_le_mul_of_nonneg_left hx hW.le
      constructor <;> linarith [k0.1, k0.2, k1.1, k1.2]
    · have := mul_le_mul_of_nonneg_left hx hW.le
      constructor <;> linarith [k0.1, k0.2, k1.1, k1.2]
    · rw [h1] at k1
      linarith [k0.1, k0.2, k1.1, k1.2]

/-- The bridge of width three: the same with the count `2 N + 2`. It serves every position of the
narrow layer, the last intermediate one included. -/
theorem narrowStep_three {m n : ℕ} (hm : m = 3) {v : Fin n → ℝ} {vmin ξ : ℝ} (hvmin : 0 < vmin)
    (hv : ∀ i, vmin ≤ |v i|) (hpos : ∃ i, 0 < v i) (hneg : ∃ i, v i < 0) (hξ : 0 < ξ) :
    ∃ (C : Matrix (Fin m) (Fin n) ℝ) (v' : Fin m → ℝ) (ξ' ε : ℝ), C.rank = 2 ∧ 0 < ξ' ∧ 0 < ε ∧
      (∀ i, 1 ≤ |v' i|) ∧ (∃ i, 0 < v' i) ∧ (∃ i, v' i < 0) ∧
      ∀ (A : Matrix (Fin m) (Fin n) ℝ) (T : (Fin m → ℝ) → ℝ) (N : ℕ),
        (∀ i j, |A i j - C i j| < ε) →
        (∀ x y, (brk (fun t => T ((1 - t) • x + t • y)) 0 1).Finite) →
        (∀ x y, (brk (fun t => T (layer A ((1 - t) • x + t • y))) 0 1).Finite) →
        SegGood T v' ξ' N → SegGood (fun z => T (layer A z)) v ξ (2 * N + 2) := by
  subst hm
  refine ⟨rowCenter v ![-1, 1, 3] ![0, ξ / 5, -(3 * ξ / 5)], ![-1, 1, -1], 1 / 4, ξ / 500 * vmin,
    rowCenter_rank_two hpos hneg 0 1 ?_, by norm_num, by positivity, fun i => ?_, ⟨1, ?_⟩,
    ⟨0, ?_⟩, fun A T N hA hfin hfin' hT => ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ne_of_lt (by linarith)
  · fin_cases i <;> simp
  · simp
  · simp
  · have key : ∀ z, (∀ i, 0 ≤ z i) → z ≠ 0 → 0 < (absVec v ⬝ᵥ z) * ξ ∧
        |A.mulVec z 0 - (absVec v ⬝ᵥ z) * (-1 * normCoord v z + 0)| ≤
          ξ / 500 * (absVec v ⬝ᵥ z) ∧
        |A.mulVec z 1 - (absVec v ⬝ᵥ z) * (1 * normCoord v z + ξ / 5)| ≤
          ξ / 500 * (absVec v ⬝ᵥ z) ∧
        |A.mulVec z 2 - (absVec v ⬝ᵥ z) * (3 * normCoord v z + -(3 * ξ / 5))| ≤
          ξ / 500 * (absVec v ⬝ᵥ z) := fun z hz hne =>
      ⟨mul_pos (absVec_dot_pos hvmin hv hz hne) hξ,
        row_near hvmin hv hz hne (by positivity) fun j => hA 0 j,
        row_near hvmin hv hz hne (by positivity) fun j => hA 1 j,
        row_near hvmin hv hz hne (by positivity) fun j => hA 2 j⟩
    refine segGood_three hT hfin hfin' (fun z hz hne hx => ?_) (fun z hz hne hx => ?_)
      (fun z hz hne h1 => ?_) fun z hz hne h0 => ?_
    all_goals
      obtain ⟨hp, k0, k1, k2⟩ := key z hz hne
      have hW := absVec_dot_pos hvmin hv hz hne
      rw [abs_le] at k0 k1 k2
    · have := mul_le_mul_of_nonneg_left hx hW.le
      refine ⟨?_, ?_, ?_⟩ <;> linarith [k0.1, k0.2, k1.1, k1.2, k2.1, k2.2]
    · have := mul_le_mul_of_nonneg_left hx hW.le
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [k0.1, k0.2, k1.1, k1.2, k2.1, k2.2]
    · rw [h1] at k1
      linarith [k0.1, k0.2, k1.1, k1.2]
    · rw [h0] at k0
      linarith [k0.1, k0.2, k2.1, k2.2]

end PlanarReluRobustTiedSectorSaturation
