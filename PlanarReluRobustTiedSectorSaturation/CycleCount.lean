/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.TailSpec

/-!
# Counting break points around a cycle

The lower bounds with a narrow layer all count in the same way: the vertices of an `AltCycle` that
are break points, plus the breaks on the open arcs between them (`cycle_count`). A vertex is a
break point when one linear functional describes the function on both sides of it, is positive at
the vertex and is negative at both neighbouring vertices (`vertex_mem_breakPoints`).

`SegGood T v ξ N` says that a readout `T` behind a layer has at least `N - 1` breaks on every
segment from the negative to the positive side of a normalized coordinate; `TailHolds` is the case
of a tail of a network. `segGood_cycle` turns it into a lower bound for the break points on the
circle.
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped BigOperators Topology
open Set

/-- Vertices and arcs of a cycle are disjoint, so their break points add up. -/
theorem cycle_count {f : ℝ × ℝ → ℝ} (hf : PosHomog f) (hfin : (breakPoints f).Finite)
    {φ : ℕ → ℝ} {M : ℕ} (hM : 2 ≤ M) (hmono : StrictMono φ)
    (hper : ∀ k, φ (k + M) = φ k + 2 * Real.pi) (hgap : ∀ k, φ (k + 1) - φ k < Real.pi)
    (K : Finset ℕ) (hK : ∀ k ∈ K, k < M ∧ direction (φ (k + 1)) ∈ breakPoints f) (a : ℕ)
    (ha : ∀ k < M,
      a ≤ (brk (f ∘ chord (direction (φ k)) (direction (φ (k + 1)))) 0 1).ncard) :
    K.card + M * a ≤ (breakPoints f).ncard := by
  let old : Set (ℝ × ℝ) := (fun k => direction (φ (k + 1))) '' (K : Set ℕ)
  let arc : ℕ → Set (ℝ × ℝ) := fun k =>
    breakPoints f ∩ openArc (direction (φ k)) (direction (φ (k + 1)))
  have harc_fin : ∀ k, (arc k).Finite := fun k => hfin.subset Set.inter_subset_left
  have hU_fin : ∀ A : Finset ℕ, (⋃ k ∈ A, arc k).Finite := fun A =>
    (Finset.finite_toSet A).biUnion fun k _ => harc_fin k
  have harc_card : ∀ k < M, a ≤ (arc k).ncard := fun k hk => by
    have hdet : 0 < det2 (direction (φ k)) (direction (φ (k + 1))) := by
      rw [det2_direction]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hmono (Nat.lt_succ_self k)]) (hgap k)
    have hinj : Function.Injective (chordProj (direction (φ k)) (direction (φ (k + 1)))) :=
      fun x y hxy => by
        have h := congrArg (chordParam (direction (φ k)) (direction (φ (k + 1)))) hxy
        rwa [chordParam_chordProj hdet, chordParam_chordProj hdet] at h
    change a ≤ (breakPoints f ∩ openArc _ _).ncard
    rw [breakPoints_inter_openArc_eq_image hf hdet, Set.ncard_image_of_injective _ hinj]
    exact ha k hk
  have hsum : ∀ A : Finset ℕ, (∀ k ∈ A, k < M) → A.card * a ≤ (⋃ k ∈ A, arc k).ncard := by
    intro A
    induction A using Finset.induction with
    | empty => intro _; simp
    | insert b A hb ih =>
      intro hlt
      have hu : (⋃ k ∈ insert b A, arc k) = arc b ∪ ⋃ k ∈ A, arc k := by ext z; simp
      have hd : Disjoint (arc b) (⋃ k ∈ A, arc k) := by
        rw [Set.disjoint_left]
        intro z hz hzA
        obtain ⟨k, hkA, hzk⟩ := mem_iUnion₂.1 hzA
        exact Set.disjoint_left.1 (openArc_disjoint_of_period hM hmono hper hgap
          (hlt b (Finset.mem_insert_self _ _)) (hlt k (Finset.mem_insert_of_mem hkA))
          (fun h => hb (h ▸ hkA))) hz.2 hzk.2
      rw [hu, Set.ncard_union_eq hd (harc_fin b) (hU_fin A), Finset.card_insert_of_notMem hb]
      have h1 := harc_card b (hlt b (Finset.mem_insert_self _ _))
      have h2 := ih fun k hk => hlt k (Finset.mem_insert_of_mem hk)
      rw [Nat.succ_mul]
      omega
  have hold : old.ncard = K.card := by
    have hinj : InjOn (fun k => direction (φ (k + 1))) (K : Set ℕ) :=
      (direction_injOn_of_period (φ := fun k => φ (k + 1)) (M := M)
        (fun i j hij => hmono (by omega))
        (fun k => by rw [show k + M + 1 = k + 1 + M by omega]; exact hper (k + 1))).mono
        fun k hk => Finset.mem_coe.2 (Finset.mem_range.2 (hK k (Finset.mem_coe.1 hk)).1)
    rw [(Set.ncard_image_iff (Finset.finite_toSet _)).2 hinj, Set.ncard_coe_finset]
  have hd : Disjoint old (⋃ k ∈ Finset.range M, arc k) := by
    rw [Set.disjoint_left]
    rintro z ⟨j, _, rfl⟩ hz
    obtain ⟨k, _, hzk⟩ := mem_iUnion₂.1 hz
    exact direction_not_mem_openArc hM hmono hper hgap (j + 1) k hzk.2
  have hsub : old ∪ (⋃ k ∈ Finset.range M, arc k) ⊆ breakPoints f := by
    refine Set.union_subset ?_ (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
    rintro _ ⟨k, hk, rfl⟩
    exact (hK k (Finset.mem_coe.1 hk)).2
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_union_eq hd ((Finset.finite_toSet _).image _) (hU_fin _), hold] at hle
  have h := hsum (Finset.range M) fun k hk => Finset.mem_range.1 hk
  rw [Finset.card_range] at h
  omega

/-- Near the end `p` of an arc its chord parameter is near `1`; turns a formula on a chord into one
on the circle. -/
theorem eventually_chordParam_gt {q p : ℝ × ℝ} (hd : 0 < det2 q p) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝[unitCircle] p, 1 - δ < chordParam q p z := by
  have h1 : Continuous fun z : ℝ × ℝ => det2 q z := by unfold det2; fun_prop
  have h2 : Continuous fun z : ℝ × ℝ => det2 z p := by unfold det2; fun_prop
  have hne : det2 q p + det2 p p ≠ 0 := by rw [det2_self, add_zero]; exact hd.ne'
  have hc : ContinuousAt (chordParam q p) p :=
    h1.continuousAt.div (h1.add h2).continuousAt hne
  have hv : chordParam q p p = 1 := by
    unfold chordParam; rw [det2_self, add_zero, div_self hd.ne']
  refine nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds ?_))
  rw [hv]; linarith

/-- The same at the start `p` of an arc, where the parameter is near `0`. -/
theorem eventually_chordParam_lt {p q : ℝ × ℝ} (hd : 0 < det2 p q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝[unitCircle] p, chordParam p q z < δ := by
  have h1 : Continuous fun z : ℝ × ℝ => det2 p z := by unfold det2; fun_prop
  have h2 : Continuous fun z : ℝ × ℝ => det2 z q := by unfold det2; fun_prop
  have hne : det2 p p + det2 p q ≠ 0 := by rw [det2_self, zero_add]; exact hd.ne'
  have hc : ContinuousAt (chordParam p q) p :=
    h1.continuousAt.div (h1.add h2).continuousAt hne
  have hv : chordParam p q p = 0 := by unfold chordParam; rw [det2_self, zero_div]
  refine nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds ?_))
  rw [hv]; exact hδ

/-- A positively homogeneous function that is linear on part of a chord is linear on the matching
part of the arc. -/
theorem eq_linear_of_chord {f : ℝ × ℝ → ℝ} (hf : PosHomog f) {p q : ℝ × ℝ} (hd : 0 < det2 p q)
    {l : (ℝ × ℝ) →ₗ[ℝ] ℝ} {z : ℝ × ℝ} (hz : z ∈ openArc p q)
    (h : f (chord p q (chordParam p q z)) = l (chord p q (chordParam p q z))) : f z = l z := by
  have hr : 0 ≤ (euclidNorm (chord p q (chordParam p q z)))⁻¹ :=
    (inv_pos.2 (euclidNorm_chord_pos hd _)).le
  rw [← chordProj_chordParam hd hz, chordProj, hf _ _ hr, h, map_smul, smul_eq_mul]

/-- The vertex case of the count: the functional `G` is positive at `h p`, describes the function
on both sides of `p` and is negative at both neighbours. -/
theorem vertex_mem_breakPoints {n : ℕ} {h : ℝ × ℝ → Fin n → ℝ} {T : (Fin n → ℝ) → ℝ}
    (hf : PosHomog fun z => T (h z)) (G : (Fin n → ℝ) →ₗ[ℝ] ℝ) {q₁ p q₂ : ℝ × ℝ}
    (hp : p ∈ unitCircle) (h1 : 0 < det2 q₁ p) (h2 : 0 < det2 p q₂) (h12 : 0 < det2 q₁ q₂)
    (ha₁ : AffOn (fun lam => h (chord q₁ p lam)) 0 1)
    (ha₂ : AffOn (fun lam => h (chord p q₂ lam)) 0 1) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (he₁ : ∀ t ∈ Icc (1 - δ₁) 1, t ∈ Icc (0 : ℝ) 1 →
      T ((1 - t) • h q₁ + t • h p) = G ((1 - t) • h q₁ + t • h p))
    (he₂ : ∀ t ∈ Icc 0 δ₂, t ∈ Icc (0 : ℝ) 1 →
      T ((1 - t) • h p + t • h q₂) = G ((1 - t) • h p + t • h q₂))
    (hTp : T (h p) = G (h p)) (hpos : 0 < G (h p)) (hn₁ : G (h q₁) < 0) (hn₂ : G (h q₂) < 0) :
    p ∈ breakPoints fun z => T (h z) := by
  have hl : ∀ {a b : ℝ × ℝ}, 0 < det2 a b → ∀ t,
      linOfValues a b (G (h a)) (G (h b)) (chord a b t) = G ((1 - t) • h a + t • h b) :=
    fun hab t => by
      simp only [chord, map_add, map_smul, linOfValues_left hab.ne', linOfValues_right hab.ne']
  refine mem_breakPoints_of_two_cones hp h1 h2 h12 (linOfValues q₁ p (G (h q₁)) (G (h p)))
    (linOfValues p q₂ (G (h p)) (G (h q₂))) ?_ ?_ ?_ ?_ (Or.inl ⟨?_, ?_, ?_⟩)
  · filter_upwards [eventually_chordParam_gt h1 hδ₁] with z hz harc
    have hm := chordParam_mem_Ioo harc.2
    refine eq_linear_of_chord hf h1 harc ?_
    have hm' : chordParam q₁ p z ∈ Icc (0 : ℝ) 1 := ⟨hm.1.le, hm.2.le⟩
    rw [hl h1, affOn_chord_eval ha₁ hm']
    exact he₁ _ ⟨hz.le, hm.2.le⟩ hm'
  · filter_upwards [eventually_chordParam_lt h2 hδ₂] with z hz harc
    have hm := chordParam_mem_Ioo harc.2
    refine eq_linear_of_chord hf h2 harc ?_
    have hm' : chordParam p q₂ z ∈ Icc (0 : ℝ) 1 := ⟨hm.1.le, hm.2.le⟩
    rw [hl h2, affOn_chord_eval ha₂ hm']
    exact he₂ _ ⟨hm.1.le, hz.le⟩ hm'
  · rw [linOfValues_right h1.ne']; exact hTp
  · rw [linOfValues_left h2.ne']; exact hTp
  · change 0 < T (h p); rw [hTp]; exact hpos
  · rw [linOfValues_left h1.ne']; exact hn₁
  · rw [linOfValues_right h2.ne']; exact hn₂

/-- The signs `η (-1) ^ k` of consecutive vertices are opposite. -/
theorem vertex_sign {η : ℝ} (hη : η = 1 ∨ η = -1) (k : ℕ) :
    (η * (-1 : ℝ) ^ k = 1 ∧ η * (-1 : ℝ) ^ (k + 1) = -1) ∨
      (η * (-1 : ℝ) ^ k = -1 ∧ η * (-1 : ℝ) ^ (k + 1) = 1) := by
  rcases hη with rfl | rfl <;> rcases Nat.even_or_odd k with he | ho
  · left; rw [pow_succ, he.neg_one_pow]; norm_num
  · right; rw [pow_succ, ho.neg_one_pow]; norm_num
  · right; rw [pow_succ, he.neg_one_pow]; norm_num
  · left; rw [pow_succ, ho.neg_one_pow]; norm_num

/-- The behaviour of a readout `T` on nonnegative vectors that the counts need: with the coordinate
`normCoord v`, `T` equals a linear functional with positive value where the coordinate is at most
`-ξ` and another one where it is at least `ξ`, and every segment from the first region to the
second is an `ArcGood` segment with count `N`. -/
def SegGood {m : ℕ} (T : (Fin m → ℝ) → ℝ) (v : Fin m → ℝ) (ξ : ℝ) (N : ℕ) : Prop :=
  ∃ Gn Gp : (Fin m → ℝ) →ₗ[ℝ] ℝ,
    (∀ z : Fin m → ℝ, (∀ i, 0 ≤ z i) → z ≠ 0 → normCoord v z ≤ -ξ → T z = Gn z ∧ 0 < Gn z) ∧
    (∀ z : Fin m → ℝ, (∀ i, 0 ≤ z i) → z ≠ 0 → ξ ≤ normCoord v z → T z = Gp z ∧ 0 < Gp z) ∧
    (∀ x y : Fin m → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → (∀ i, 0 ≤ y i) → y ≠ 0 →
      normCoord v x ≤ -ξ → ξ ≤ normCoord v y → ArcGood T Gn Gp N x y)

/-- The lower bound for the whole circle: each of the `M` arcs of an `AltCycle` and its last vertex
give `N` break points. -/
theorem segGood_cycle {n M N : ℕ} {h : ℝ × ℝ → Fin n → ℝ} {v : Fin n → ℝ} {ξ : ℝ}
    {T : (Fin n → ℝ) → ℝ} (hf : PosHomog fun z => T (h z))
    (hfin : (breakPoints fun z => T (h z)).Finite) (H : AltCycle h v ξ M)
    (hT : SegGood T v ξ N) : M * N ≤ (breakPoints fun z => T (h z)).ncard := by
  obtain ⟨hM, -, φ, η, hmono, hper, hgap2, haff, hpos, hη, halt⟩ := H
  obtain ⟨Gn, Gp, hTn, hTp, hTa⟩ := hT
  have hgap : ∀ k, φ (k + 1) - φ k < Real.pi := fun k => by
    linarith [hgap2 k, hmono (show k + 1 < k + 2 by omega)]
  have hdet : ∀ j k, j < k → φ k - φ j < Real.pi → 0 < det2 (direction (φ j)) (direction (φ k)) :=
    fun j k hjk hlt => by
      rw [det2_direction]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hmono hjk]) hlt
  -- the functional at each vertex
  have hG : ∃ G : ℕ → (Fin n → ℝ) →ₗ[ℝ] ℝ,
      (∀ k, T (h (direction (φ k))) = G k (h (direction (φ k))) ∧
        0 < G k (h (direction (φ k)))) ∧
      ∀ k, ArcGood T (G k) (G (k + 1)) N (h (direction (φ k))) (h (direction (φ (k + 1)))) := by
    classical
    let G : ℕ → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun k => if η * (-1 : ℝ) ^ k = -1 then Gn else Gp
    have hGn : ∀ k, η * (-1 : ℝ) ^ k = -1 → G k = Gn := fun k hk => if_pos hk
    have hGp : ∀ k, η * (-1 : ℝ) ^ k = 1 → G k = Gp := fun k hk =>
      if_neg (by rw [hk]; norm_num)
    refine ⟨G, fun k => ?_, fun k => ?_⟩
    · have hk := halt k
      rcases vertex_sign hη k with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1] at hk
        rw [hGp k h1]
        exact hTp _ (hpos k).1 (hpos k).2 (by linarith)
      · rw [h1] at hk
        rw [hGn k h1]
        exact hTn _ (hpos k).1 (hpos k).2 (by linarith)
    · have hk := halt k
      have hk' := halt (k + 1)
      rcases vertex_sign hη k with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hk
        rw [h2] at hk'
        rw [hGp k h1, hGn (k + 1) h2]
        exact (hTa _ _ (hpos (k + 1)).1 (hpos (k + 1)).2 (hpos k).1 (hpos k).2 (by linarith)
          (by linarith)).symm
      · rw [h1] at hk
        rw [h2] at hk'
        rw [hGn k h1, hGp (k + 1) h2]
        exact hTa _ _ (hpos k).1 (hpos k).2 (hpos (k + 1)).1 (hpos (k + 1)).2 (by linarith)
          (by linarith)
  obtain ⟨G, hGv, hGa⟩ := hG
  have hcount := cycle_count hf hfin (by omega) hmono hper hgap (Finset.range M)
    (fun k hk => ⟨Finset.mem_range.1 hk, ?_⟩) (N - 1) fun k _ => ?_
  · rw [Finset.card_range] at hcount
    calc M * N ≤ M * (N - 1 + 1) := Nat.mul_le_mul_left M (by omega)
      _ = M + M * (N - 1) := by ring
      _ ≤ _ := hcount
  · obtain ⟨-, -, δ₁, hδ₁, -, he₁, t₁, ht₁, hn₁⟩ := hGa k
    obtain ⟨-, ⟨δ₂, hδ₂, -, he₂, t₂, ht₂, hn₂⟩, -⟩ := hGa (k + 1)
    obtain ⟨hv, hvpos⟩ := hGv (k + 1)
    refine vertex_mem_breakPoints hf (G (k + 1)) (direction_mem_unitCircle _)
      (hdet k (k + 1) (by omega) (hgap k)) (hdet (k + 1) (k + 2) (by omega) (hgap (k + 1)))
      (hdet k (k + 2) (by omega) (hgap2 k)) (haff k) (haff (k + 1)) hδ₁ hδ₂
      (fun t ht _ => he₁ t ht) (fun t ht _ => he₂ t ht) hv hvpos ?_ ?_
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hn₁
      by_contra hc
      have a := mul_nonneg (sub_nonneg.2 ht₁.2.le) (not_lt.1 hc)
      have b := mul_nonneg ht₁.1 hvpos.le
      linarith
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hn₂
      by_contra hc
      have a := mul_nonneg (sub_nonneg.2 ht₂.2) hvpos.le
      have b := mul_nonneg ht₂.1.le (not_lt.1 hc)
      linarith
  · have hb : brk ((fun z => T (h z)) ∘ chord (direction (φ k)) (direction (φ (k + 1)))) 0 1 =
        brk (fun t => T ((1 - t) • h (direction (φ k)) + t • h (direction (φ (k + 1))))) 0 1 :=
      brk_congr fun t ht => by
        change T (h (chord _ _ t)) = _
        rw [affOn_chord_eval (haff k) ⟨ht.1.le, ht.2.le⟩]
    rw [hb]
    have := (hGa k).1
    omega

/-- A hinge term `g * max 0 (d (t - t₀))` added to an affine function breaks at `t₀`. -/
theorem not_affAt_of_hinge {F : ℝ → ℝ} {t₀ δ a b d g : ℝ} (hδ : 0 < δ) (hd : d ≠ 0) (hg : g ≠ 0)
    (hF : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), F t = a + b * t + g * max 0 (d * (t - t₀))) :
    ¬ AffAt F t₀ := by
  have hdg : g * d ≠ 0 := mul_ne_zero hg hd
  rcases lt_or_gt_of_ne hd with h | h
  · refine not_affAt_of_two_slopes (a₁ := a - g * d * t₀) (b₁ := b + g * d) (a₂ := a) (b₂ := b) hδ
      (fun e => hdg (by linarith)) (fun t ht => ?_) fun t ht => ?_
    · rw [hF t ⟨ht.1, by linarith [ht.2]⟩,
        max_eq_right (mul_nonneg_iff.2 (Or.inr ⟨h.le, by linarith [ht.2]⟩))]
      ring
    · rw [hF t ⟨by linarith [ht.1], ht.2⟩,
        max_eq_left (mul_nonpos_iff.2 (Or.inr ⟨h.le, by linarith [ht.1]⟩))]
      ring
  · refine not_affAt_of_two_slopes (a₁ := a) (b₁ := b) (a₂ := a - g * d * t₀) (b₂ := b + g * d) hδ
      (fun e => hdg (by linarith)) (fun t ht => ?_) fun t ht => ?_
    · rw [hF t ⟨ht.1, by linarith [ht.2]⟩,
        max_eq_left (mul_nonpos_iff.2 (Or.inl ⟨h.le, by linarith [ht.2]⟩))]
      ring
    · rw [hF t ⟨by linarith [ht.1], ht.2⟩, max_eq_right (mul_nonneg h.le (by linarith [ht.1]))]
      ring

end PlanarReluRobustTiedSectorSaturation
