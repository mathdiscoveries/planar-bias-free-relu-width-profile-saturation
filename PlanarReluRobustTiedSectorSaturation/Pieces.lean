/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.Local
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Gluing pieces of a one-dimensional path

A path `H` through a layer and a function `F` of the parameter are cut into pieces. On each piece
the record `PieceGood` keeps a lower bound for the breaks of `F` and says which linear functional
`F` equals at each end. Two neighbouring pieces with the same functional at the common point glue if
that functional is positive there, and that point is a new break (`PieceGood.join`,
`PieceGood.chain`). This is the counting step of the lower bounds with narrow layers.

`ArcGood` is the same record for one segment between two vectors, and `maskMap` is the linear map
that a `ReLU` layer equals where its set of active rows is fixed.
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped Topology
open Set

/-- A 1D function agreeing with `a₁ + b₁ t` on `(x₀ - δ, x₀]` and `a₂ + b₂ t` on `[x₀, x₀ + δ)`
with `b₁ ≠ b₂` is not affine at `x₀`. -/
theorem not_affAt_of_two_slopes {F : ℝ → ℝ} {x₀ δ a₁ b₁ a₂ b₂ : ℝ} (hδ : 0 < δ) (hb : b₁ ≠ b₂)
    (hL : ∀ t ∈ Icc (x₀ - δ) x₀, F t = a₁ + b₁ * t)
    (hR : ∀ t ∈ Icc x₀ (x₀ + δ), F t = a₂ + b₂ * t) : ¬ AffAt F x₀ := by
  rintro ⟨p, q, hpq⟩
  rw [Metric.eventually_nhds_iff] at hpq
  obtain ⟨r, hr, hball⟩ := hpq
  let s := min (δ / 2) (r / 2)
  have hs : 0 < s := lt_min (by linarith) (by linarith)
  have hsδ : s ≤ δ := (min_le_left _ _).trans (by linarith)
  have hsr : s < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have h0 : F x₀ = p + x₀ * q := hball (by rw [dist_self]; exact hr)
  have hminus : F (x₀ - s) = p + (x₀ - s) * q := hball (by
    rw [Real.dist_eq]; simp [abs_of_pos hs]; exact hsr)
  have hplus : F (x₀ + s) = p + (x₀ + s) * q := hball (by
    rw [Real.dist_eq]; simp [abs_of_pos hs]; exact hsr)
  have hL0 := hL x₀ ⟨by linarith, le_rfl⟩
  have hLs := hL (x₀ - s) ⟨by linarith, by linarith⟩
  have hR0 := hR x₀ ⟨le_rfl, by linarith⟩
  have hRs := hR (x₀ + s) ⟨by linarith, by linarith⟩
  have hq1 : b₁ * s = q * s := by linarith
  have hq2 : b₂ * s = q * s := by linarith
  have : (b₁ - b₂) * s = 0 := by linarith
  exact hb (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hs.ne'))

/-- Rescaling breaks from `(0, 1)` to `(u, v)` under `t ↦ u + t * (v - u)`. -/
theorem brk_affine_map {F G : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hFG : ∀ t ∈ Ioo (0 : ℝ) 1, G t = F (u + t * (v - u))) :
    (fun t => u + t * (v - u)) '' brk G 0 1 = brk F u v := by
  ext y
  constructor
  · rintro ⟨t, ⟨ht, hna⟩, rfl⟩
    refine ⟨⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, ?_⟩
    rintro ⟨a, b, hab⟩
    apply hna
    refine ⟨a + u * b, (v - u) * b, ?_⟩
    have hc : Continuous fun s : ℝ => u + s * (v - u) := by fun_prop
    have htend : Filter.Tendsto (fun s : ℝ => u + s * (v - u)) (𝓝 t) (𝓝 (u + t * (v - u))) :=
      hc.continuousAt
    filter_upwards [htend.eventually hab, isOpen_Ioo.mem_nhds ht] with s hs hsoo
    rw [hFG s hsoo, hs]; ring
  · rintro ⟨hy, hna⟩
    let t := (y - u) / (v - u)
    have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (by linarith [hy.1]) (by linarith),
      (div_lt_one (by linarith)).2 (by linarith [hy.2])⟩
    have hyt : u + t * (v - u) = y := by dsimp [t]; field_simp [(sub_pos.2 huv).ne']; ring
    refine ⟨t, ⟨ht, ?_⟩, hyt⟩
    rintro ⟨a, b, hab⟩
    apply hna
    refine ⟨a - u * b / (v - u), b / (v - u), ?_⟩
    have hc : Continuous fun x : ℝ => (x - u) / (v - u) := by fun_prop
    have htend : Filter.Tendsto (fun x : ℝ => (x - u) / (v - u)) (𝓝 y) (𝓝 t) := hc.continuousAt
    filter_upwards [htend.eventually hab, isOpen_Ioo.mem_nhds hy] with x hx hxoo
    have hx' : (x - u) / (v - u) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith [hxoo.1]) (by linarith), (div_lt_one (by linarith)).2 (by linarith [hxoo.2])⟩
    have hx_eq : u + ((x - u) / (v - u)) * (v - u) = x := by field_simp [(sub_pos.2 huv).ne']; ring
    have h1 := hFG _ hx'
    rw [hx_eq] at h1
    rw [← h1, hx]; field_simp [(sub_pos.2 huv).ne']; ring

/-- Reflection `t ↦ 1 - t` maps `brk G 0 1` bijectively onto `brk (fun t => G (1 - t)) 0 1`. -/
theorem brk_reflect (G : ℝ → ℝ) :
    (fun t => 1 - t) '' brk G 0 1 = brk (fun t => G (1 - t)) 0 1 := by
  ext y
  constructor
  · rintro ⟨t, ⟨ht, hna⟩, rfl⟩
    refine ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rintro ⟨a, b, hab⟩
    apply hna
    refine ⟨a + b, -b, ?_⟩
    have htend : Filter.Tendsto (fun s : ℝ => 1 - s) (𝓝 t) (𝓝 (1 - t)) :=
      (continuous_const.sub continuous_id).continuousAt
    filter_upwards [htend.eventually hab] with s hs
    have : G (1 - (1 - s)) = G s := by ring_nf
    rw [← this, hs]; ring
  · rintro ⟨hy, hna⟩
    refine ⟨1 - y, ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩, by ring⟩
    rintro ⟨a, b, hab⟩
    apply hna
    refine ⟨a + b, -b, ?_⟩
    have htend : Filter.Tendsto (fun s : ℝ => 1 - s) (𝓝 y) (𝓝 (1 - y)) :=
      (continuous_const.sub continuous_id).continuousAt
    filter_upwards [htend.eventually hab] with s hs
    rw [hs]; ring

/-- At a break point the breaks of the whole interval are those of both halves and the point itself;
the count of the glued piece rests on this. -/
theorem brk_split {F : ℝ → ℝ} {u v w : ℝ} (huv : u < v) (hvw : v < w) (hv : ¬ AffAt F v) :
    brk F u w = brk F u v ∪ insert v (brk F v w) := by
  ext x
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases lt_trichotomy x v with h | h | h
    · exact Or.inl ⟨⟨h1, h⟩, h3⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨⟨h, h2⟩, h3⟩)
  · rintro (⟨⟨h1, h2⟩, h3⟩ | h | ⟨⟨h1, h2⟩, h3⟩)
    · exact ⟨⟨h1, h2.trans hvw⟩, h3⟩
    · rw [h]; exact ⟨⟨huv, hvw⟩, hv⟩
    · exact ⟨⟨huv.trans h1, h2⟩, h3⟩

/-- The number form of `brk_split`, used in every count of glued pieces. -/
theorem brk_split_ncard {F : ℝ → ℝ} {u v w : ℝ} (huv : u < v) (hvw : v < w) (hv : ¬ AffAt F v)
    (h1 : (brk F u v).Finite) (h2 : (brk F v w).Finite) :
    (brk F u w).Finite ∧ (brk F u w).ncard = (brk F u v).ncard + (brk F v w).ncard + 1 := by
  rw [brk_split huv hvw hv]
  have hd : Disjoint (brk F u v) (insert v (brk F v w)) := by
    rw [Set.disjoint_left]
    rintro x hx (h | hx')
    · exact absurd hx.1.2 (by rw [h]; exact lt_irrefl v)
    · exact lt_asymm hx.1.2 hx'.1.1
  refine ⟨h1.union (h2.insert v), ?_⟩
  rw [Set.ncard_union_eq hd h1 (h2.insert v),
    Set.ncard_insert_of_notMem (fun h => lt_irrefl _ h.1.1) h2]
  omega

/-- The record of one piece `[u, v]` of a path `H`: `F` has at least `N - 1` breaks inside, equals
`GL ∘ H` near `u` and `GR ∘ H` near `v`, and each of these two functionals is negative at a point
of the piece up to which `H` is affine from that end. -/
structure PieceGood {m : ℕ} (F : ℝ → ℝ) (H : ℝ → Fin m → ℝ) (GL GR : (Fin m → ℝ) →ₗ[ℝ] ℝ)
    (N : ℕ) (u v : ℝ) : Prop where
  lt : u < v
  finite : (brk F u v).Finite
  count : N ≤ (brk F u v).ncard + 1
  left : ∃ δ : ℝ, 0 < δ ∧ δ ≤ v - u ∧ (∀ t ∈ Icc u (u + δ), F t = GL (H t)) ∧
    ∃ t₁ ∈ Ioc u v, AffOn H u t₁ ∧ GL (H t₁) < 0
  right : ∃ δ : ℝ, 0 < δ ∧ δ ≤ v - u ∧ (∀ t ∈ Icc (v - δ) v, F t = GR (H t)) ∧
    ∃ t₂ ∈ Ico u v, AffOn H t₂ v ∧ GR (H t₂) < 0

/-- Two pieces with the same positive functional at the common point glue. The functional rises to
that point and falls after it, so the point is a break. -/
theorem PieceGood.join {m : ℕ} {F : ℝ → ℝ} {H : ℝ → Fin m → ℝ}
    {GL G GR : (Fin m → ℝ) →ₗ[ℝ] ℝ} {N N' : ℕ} {u v w : ℝ} (h1 : PieceGood F H GL G N u v)
    (h2 : PieceGood F H G GR N' v w) (hpos : 0 < G (H v)) :
    PieceGood F H GL GR (N + N') u w := by
  obtain ⟨huv, hf1, hc1, ⟨δ₁, hδ₁, hδ₁', heq₁, s₁, hs₁, haff₁, hneg₁⟩,
    δL, hδL, _, heqL, t₂, ht₂, ⟨p, q, hpq⟩, hneg⟩ := h1
  obtain ⟨hvw, hf2, hc2, ⟨δR, hδR, _, heqR, t₁, ht₁, ⟨p', q', hpq'⟩, hneg'⟩,
    δ₂, hδ₂, hδ₂', heq₂, s₂, hs₂, haff₂, hneg₂⟩ := h2
  have hGL : ∀ t ∈ Icc t₂ v, G (H t) = G p + G q * t := fun t ht => by
    rw [hpq t ht, map_add, map_smul, smul_eq_mul, mul_comm]
  have hGR : ∀ t ∈ Icc v t₁, G (H t) = G p' + G q' * t := fun t ht => by
    rw [hpq' t ht, map_add, map_smul, smul_eq_mul, mul_comm]
  have hb₁ : 0 < G q := by
    have a := hGL t₂ ⟨le_rfl, ht₂.2.le⟩
    have b := hGL v ⟨ht₂.2.le, le_rfl⟩
    by_contra hle
    have := mul_nonpos_iff.2 (Or.inr ⟨not_lt.1 hle, (sub_pos.2 ht₂.2).le⟩)
    rw [mul_sub] at this
    linarith
  have hb₂ : G q' < 0 := by
    have a := hGR t₁ ⟨ht₁.1.le, le_rfl⟩
    have b := hGR v ⟨le_rfl, ht₁.1.le⟩
    by_contra hle
    have := mul_nonneg (not_lt.1 hle) (sub_pos.2 ht₁.1).le
    rw [mul_sub] at this
    linarith
  have hnot : ¬ AffAt F v := by
    refine not_affAt_of_two_slopes (a₁ := G p) (a₂ := G p') (δ := min (min δL (v - t₂)) (min δR (t₁ - v)))
      (lt_min (lt_min hδL (sub_pos.2 ht₂.2)) (lt_min hδR (sub_pos.2 ht₁.1)))
      (hb₂.trans hb₁).ne' (fun t ht => ?_) (fun t ht => ?_)
    · have e1 := (min_le_left (min δL (v - t₂)) (min δR (t₁ - v))).trans (min_le_left _ _)
      have e2 := (min_le_left (min δL (v - t₂)) (min δR (t₁ - v))).trans (min_le_right _ _)
      rw [heqL t ⟨by linarith [ht.1], ht.2⟩]
      exact hGL t ⟨by linarith [ht.1], ht.2⟩
    · have e1 := (min_le_right (min δL (v - t₂)) (min δR (t₁ - v))).trans (min_le_left _ _)
      have e2 := (min_le_right (min δL (v - t₂)) (min δR (t₁ - v))).trans (min_le_right _ _)
      rw [heqR t ⟨ht.1, by linarith [ht.2]⟩]
      exact hGR t ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨hf, hn⟩ := brk_split_ncard huv hvw hnot hf1 hf2
  exact ⟨huv.trans hvw, hf, by omega,
    ⟨δ₁, hδ₁, by linarith, heq₁, s₁, ⟨hs₁.1, hs₁.2.trans hvw.le⟩, haff₁, hneg₁⟩,
    ⟨δ₂, hδ₂, by linarith, heq₂, s₂, ⟨huv.le.trans hs₂.1, hs₂.2⟩, haff₂, hneg₂⟩⟩

/-- Gluing `n + 1` consecutive pieces, one for each interval between the knots of a layer. -/
theorem PieceGood.chain {m : ℕ} {F : ℝ → ℝ} {H : ℝ → Fin m → ℝ} {N : ℕ} {τ : ℕ → ℝ}
    {G : ℕ → (Fin m → ℝ) →ₗ[ℝ] ℝ} (n : ℕ)
    (h : ∀ s ≤ n, PieceGood F H (G s) (G (s + 1)) N (τ s) (τ (s + 1)))
    (hpos : ∀ s < n, 0 < G (s + 1) (H (τ (s + 1)))) :
    PieceGood F H (G 0) (G (n + 1)) ((n + 1) * N) (τ 0) (τ (n + 1)) := by
  induction n with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    have := (ih (fun s hs => h s (by omega)) (fun s hs => hpos s (by omega))).join
      (h (n + 1) le_rfl) (hpos n (by omega))
    rwa [show (n + 1) * N + N = (n + 1 + 1) * N by ring] at this

/-- The record of the segment from `x` to `y` under a readout `T`: at least `N - 1` breaks, `T`
equals `GL` near `x` and `GR` near `y`, and each functional is negative somewhere on the rest of
the segment. -/
def ArcGood {m : ℕ} (T : (Fin m → ℝ) → ℝ) (GL GR : (Fin m → ℝ) →ₗ[ℝ] ℝ) (N : ℕ)
    (x y : Fin m → ℝ) : Prop :=
  N ≤ (brk (fun t => T ((1 - t) • x + t • y)) 0 1).ncard + 1 ∧
  (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    (∀ t ∈ Icc (0 : ℝ) δ, T ((1 - t) • x + t • y) = GL ((1 - t) • x + t • y)) ∧
    ∃ t₁ ∈ Ioc (0 : ℝ) 1, GL ((1 - t₁) • x + t₁ • y) < 0) ∧
  (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    (∀ t ∈ Icc (1 - δ : ℝ) 1, T ((1 - t) • x + t • y) = GR ((1 - t) • x + t • y)) ∧
    ∃ t₂ ∈ Ico (0 : ℝ) 1, GR ((1 - t₂) • x + t₂ • y) < 0)

/-- Reading a segment backwards; needed because the margins alternate from knot to knot. -/
theorem ArcGood.symm {m : ℕ} {T : (Fin m → ℝ) → ℝ} {GL GR : (Fin m → ℝ) →ₗ[ℝ] ℝ} {N : ℕ}
    {x y : Fin m → ℝ} (h : ArcGood T GL GR N x y) : ArcGood T GR GL N y x := by
  have hrev : ∀ t : ℝ, (1 - t) • y + t • x = (1 - (1 - t)) • x + (1 - t) • y := fun t => by
    rw [sub_sub_cancel, add_comm]
  have hrev' : ∀ t : ℝ, (1 - (1 - t)) • y + (1 - t) • x = (1 - t) • x + t • y := fun t => by
    rw [sub_sub_cancel, add_comm]
  obtain ⟨hc, ⟨δ, h1, h2, h3, t₁, ht₁, h4⟩, δ', h1', h2', h3', t₂, ht₂, h4'⟩ := h
  refine ⟨?_, ⟨δ', h1', h2', fun t ht => ?_, 1 - t₂, ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩, ?_⟩,
    δ, h1, h2, fun t ht => ?_, 1 - t₁, ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩, ?_⟩
  · have e : brk (fun t => T ((1 - t) • y + t • x)) 0 1 =
        (fun t => 1 - t) '' brk (fun t => T ((1 - t) • x + t • y)) 0 1 := by
      rw [brk_reflect]
      congr 1
      funext t
      rw [hrev t]
    rw [e, Set.ncard_image_of_injective _ sub_right_injective]
    exact hc
  · rw [hrev t]; exact h3' (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [hrev' t₂]; exact h4'
  · rw [hrev t]; exact h3 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [hrev' t₁]; exact h4

/-- The value of an affine path at a proportional point; turns `AffOn` into a segment. -/
theorem AffOn.param {m : ℕ} {H : ℝ → Fin m → ℝ} {u v : ℝ} (h : AffOn H u v) (huv : u ≤ v) :
    ∀ θ ∈ Icc (0 : ℝ) 1, H (u + θ * (v - u)) = (1 - θ) • H u + θ • H v := by
  obtain ⟨p, q, hpq⟩ := h
  intro θ hθ
  have h0 := mul_nonneg hθ.1 (sub_nonneg.2 huv)
  have h1 := mul_le_mul_of_nonneg_right hθ.2 (sub_nonneg.2 huv)
  rw [hpq _ ⟨by linarith, by linarith⟩, hpq u ⟨le_rfl, huv⟩, hpq v ⟨huv, le_rfl⟩]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A good segment, run through at constant speed on `[u, v]`, is a good piece. -/
theorem ArcGood.piece {m : ℕ} {T : (Fin m → ℝ) → ℝ} {GL GR : (Fin m → ℝ) →ₗ[ℝ] ℝ} {N : ℕ}
    {F : ℝ → ℝ} {H : ℝ → Fin m → ℝ} {u v : ℝ} (h : ArcGood T GL GR N (H u) (H v))
    (hfin : (brk (fun t => T ((1 - t) • H u + t • H v)) 0 1).Finite) (huv : u < v)
    (haff : AffOn H u v) (hF : ∀ t ∈ Icc u v, F t = T (H t)) : PieceGood F H GL GR N u v := by
  have hl : 0 < v - u := sub_pos.2 huv
  have hH := haff.param huv.le
  have hmem : ∀ θ ∈ Icc (0 : ℝ) 1, u + θ * (v - u) ∈ Icc u v := fun θ hθ => by
    have h0 := mul_nonneg hθ.1 hl.le
    have h1 := mul_le_mul_of_nonneg_right hθ.2 hl.le
    exact ⟨by linarith, by linarith⟩
  have hval : ∀ θ ∈ Icc (0 : ℝ) 1, F (u + θ * (v - u)) = T ((1 - θ) • H u + θ • H v) :=
    fun θ hθ => by rw [hF _ (hmem θ hθ), hH θ hθ]
  have hpar : ∀ t, u + ((t - u) / (v - u)) * (v - u) = t := fun t => by
    rw [div_mul_cancel₀ _ hl.ne']; ring
  have him := brk_affine_map (F := F) (G := fun t => T ((1 - t) • H u + t • H v)) huv
    fun θ hθ => (hval θ ⟨hθ.1.le, hθ.2.le⟩).symm
  have hinj : Function.Injective fun t : ℝ => u + t * (v - u) := fun a b hab =>
    mul_right_cancel₀ hl.ne' (add_left_cancel hab)
  obtain ⟨hc, ⟨δ, h1, h2, h3, t₁, ht₁, h4⟩, δ', h1', h2', h3', t₂, ht₂, h4'⟩ := h
  refine ⟨huv, him ▸ hfin.image _, ?_, ?_, ?_⟩
  · rw [← him, Set.ncard_image_of_injective _ hinj]; exact hc
  · have hm := hmem t₁ ⟨ht₁.1.le, ht₁.2⟩
    refine ⟨δ * (v - u), mul_pos h1 hl, by nlinarith, fun t ht => ?_, u + t₁ * (v - u),
      ⟨by nlinarith [mul_pos ht₁.1 hl], hm.2⟩, haff.mono le_rfl hm.2, ?_⟩
    · have hθ : (t - u) / (v - u) ∈ Icc (0 : ℝ) δ :=
        ⟨div_nonneg (by linarith [ht.1]) hl.le, (div_le_iff₀ hl).2 (by linarith [ht.2])⟩
      have hθ' : (t - u) / (v - u) ∈ Icc (0 : ℝ) 1 := ⟨hθ.1, hθ.2.trans h2⟩
      rw [← hpar t, hval _ hθ', hH _ hθ']
      exact h3 _ hθ
    · rw [hH t₁ ⟨ht₁.1.le, ht₁.2⟩]; exact h4
  · have hm := hmem t₂ ⟨ht₂.1, ht₂.2.le⟩
    refine ⟨δ' * (v - u), mul_pos h1' hl, by nlinarith, fun t ht => ?_, u + t₂ * (v - u),
      ⟨hm.1, by nlinarith [mul_lt_mul_of_pos_right ht₂.2 hl]⟩, haff.mono hm.1 le_rfl, ?_⟩
    · have hθ : (t - u) / (v - u) ∈ Icc (1 - δ' : ℝ) 1 :=
        ⟨(le_div_iff₀ hl).2 (by linarith [ht.1]), (div_le_one hl).2 (by linarith [ht.2])⟩
      have hθ' : (t - u) / (v - u) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2⟩
      rw [← hpar t, hval _ hθ', hH _ hθ']
      exact h3' _ hθ
    · rw [hH t₂ ⟨ht₂.1, ht₂.2.le⟩]; exact h4'

/-- Affine paths that agree at two points agree; carries a formula valid near an end up to the
point where the end functional is negative. -/
theorem AffOn.eq_of_two {m : ℕ} {H K : ℝ → Fin m → ℝ} {a b c d : ℝ} (hH : AffOn H a b)
    (hK : AffOn K a b) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≠ d) (h1 : H c = K c)
    (h2 : H d = K d) : ∀ t ∈ Icc a b, H t = K t := by
  obtain ⟨p, q, hpq⟩ := hH
  obtain ⟨p', q', hpq'⟩ := hK
  intro t ht
  rw [hpq c hc, hpq' c hc] at h1
  rw [hpq d hd, hpq' d hd] at h2
  rw [hpq t ht, hpq' t ht]
  ext i
  have e1 := congrFun h1 i
  have e2 := congrFun h2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
  have hq : (c - d) * (q i - q' i) = 0 := by linear_combination e1 - e2
  have hq' : q i - q' i = 0 := (mul_eq_zero.1 hq).resolve_left (sub_ne_zero.2 hcd)
  linear_combination e1 + (t - c) * hq'

/-- The segment between two vectors is an affine path. -/
theorem affOn_segment {m : ℕ} (x y : Fin m → ℝ) (a b : ℝ) :
    AffOn (fun t => (1 - t) • x + t • y) a b :=
  ⟨x, y - x, fun t _ => by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring⟩

/-- A linear map keeps a path affine. -/
theorem AffOn.map {m n : ℕ} {H : ℝ → Fin n → ℝ} {a b : ℝ} (h : AffOn H a b)
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) : AffOn (fun t => L (H t)) a b := by
  obtain ⟨p, q, hpq⟩ := h
  exact ⟨L p, L q, fun t ht => by simp only [hpq t ht, map_add, map_smul]⟩

/-! ## Layers with a fixed set of active rows -/

/-- The linear map with the rows of `M` in `S` and zero in the other coordinates. -/
def maskMap {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin m)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun z i := if i ∈ S then M.mulVec z i else 0
  map_add' x y := by
    funext i
    by_cases h : i ∈ S <;> simp [h, Matrix.mulVec_add]
  map_smul' a x := by
    funext i
    by_cases h : i ∈ S <;> simp [h, Matrix.mulVec_smul]

/-- The linear form `z ↦ ∑ i, c i * z i`. -/
def sumForm {m : ℕ} (c : Fin m → ℝ) : (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ i, c i * z i
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- A readout after a masked layer sums over the active rows only. -/
theorem sumForm_maskMap {m n : ℕ} (c : Fin m → ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) (z : Fin n → ℝ) :
    sumForm c (maskMap M S z) = ∑ i ∈ S, c i * M.mulVec z i := by
  change ∑ i, c i * (if i ∈ S then M.mulVec z i else 0) = _
  simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]

/-- Where the signs of the rows are known, a layer is its masked linear map. -/
theorem layer_eq_maskMap {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {S : Finset (Fin m)}
    {z : Fin n → ℝ} (h1 : ∀ i ∈ S, 0 ≤ M.mulVec z i) (h2 : ∀ i ∉ S, M.mulVec z i ≤ 0) :
    layer M z = maskMap M S z := by
  funext i
  change max 0 (M.mulVec z i) = if i ∈ S then M.mulVec z i else 0
  split_ifs with h
  · exact max_eq_right (h1 i h)
  · exact max_eq_left (h2 i h)

/-- Each row is affine along a segment. -/
theorem mulVec_segment {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x y : Fin n → ℝ) (t : ℝ)
    (i : Fin m) :
    M.mulVec ((1 - t) • x + t • y) i = (1 - t) * M.mulVec x i + t * M.mulVec y i := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rfl

/-- Strict signs of the rows persist near a point, so the layer keeps its linear form there. -/
theorem layer_segment_near {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {S : Finset (Fin m)}
    {x y : Fin n → ℝ} {t₀ : ℝ} (h1 : ∀ i ∈ S, 0 < M.mulVec ((1 - t₀) • x + t₀ • y) i)
    (h2 : ∀ i ∉ S, M.mulVec ((1 - t₀) • x + t₀ • y) i < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t - t₀| < δ →
      layer M ((1 - t) • x + t • y) = maskMap M S ((1 - t) • x + t • y) := by
  have hc : ∀ i, Continuous fun t : ℝ => M.mulVec ((1 - t) • x + t • y) i := fun i => by
    simp only [mulVec_segment]; fun_prop
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ i, (i ∈ S → 0 < M.mulVec ((1 - t) • x + t • y) i) ∧
      (i ∉ S → M.mulVec ((1 - t) • x + t • y) i < 0) := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hi : i ∈ S
    · filter_upwards [((hc i).tendsto t₀).eventually (eventually_gt_nhds (h1 i hi))] with t ht
      exact ⟨fun _ => ht, fun h => absurd hi h⟩
    · filter_upwards [((hc i).tendsto t₀).eventually (eventually_lt_nhds (h2 i hi))] with t ht
      exact ⟨fun h => absurd h hi, fun _ => ht⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have h := hb (show dist t t₀ < δ by rwa [Real.dist_eq])
  exact layer_eq_maskMap (fun i hi => ((h i).1 hi).le) fun i hi => ((h i).2 hi).le

/-! ## The knots of one layer on a segment -/

/-- The knots `0, lam 0, …, lam (m - 1), 1` as a sequence. -/
noncomputable def knotSeq {m : ℕ} (lam : Fin m → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => if h : i < m then lam ⟨i, h⟩ else 1

/-- An inner entry of the sequence is a knot. -/
theorem knotSeq_succ {m : ℕ} (lam : Fin m → ℝ) (i : Fin m) : knotSeq lam (i.1 + 1) = lam i :=
  dif_pos i.2

/-- The last entry of the sequence is the end of the segment. -/
theorem knotSeq_last {m : ℕ} (lam : Fin m → ℝ) : knotSeq lam (m + 1) = 1 :=
  dif_neg (lt_irrefl m)

/-- The sequence of knots increases, so its pieces are proper intervals. -/
theorem knotSeq_lt {m : ℕ} {lam : Fin m → ℝ} (hm : StrictMono lam) (h01 : ∀ i, lam i ∈ Ioo (0 : ℝ) 1)
    {s : ℕ} (hs : s ≤ m) : knotSeq lam s < knotSeq lam (s + 1) := by
  rcases Nat.eq_or_lt_of_le hs with h | h
  · subst h
    rw [knotSeq_last]
    rcases s with _ | j
    · exact one_pos
    · exact (knotSeq_succ lam ⟨j, Nat.lt_succ_self j⟩).trans_lt (h01 _).2
  · rw [knotSeq_succ lam ⟨s, h⟩]
    rcases s with _ | j
    · exact (h01 _).1
    · exact (knotSeq_succ lam ⟨j, by omega⟩).trans_lt (hm (Fin.lt_def.2 (Nat.lt_succ_self j)))

/-- No knot lies strictly between consecutive entries, so no row vanishes inside a piece. -/
theorem knotSeq_free {m : ℕ} {lam : Fin m → ℝ} (hm : StrictMono lam) {s : ℕ} (hs : s ≤ m)
    (i : Fin m) : ¬ (knotSeq lam s < lam i ∧ lam i < knotSeq lam (s + 1)) := by
  rintro ⟨h1, h2⟩
  have hi : s ≤ i.1 := by
    rcases s with _ | j
    · exact Nat.zero_le _
    · rw [knotSeq_succ lam ⟨j, by omega⟩] at h1
      exact Fin.lt_def.1 (hm.lt_iff_lt.1 h1)
  rw [knotSeq_succ lam ⟨s, by have := i.2; omega⟩] at h2
  exact absurd (Fin.lt_def.1 (hm.lt_iff_lt.1 h2)) (not_lt.2 hi)

/-- The entries of the sequence stay in the unit interval. -/
theorem knotSeq_mem {m : ℕ} {lam : Fin m → ℝ} (h01 : ∀ i, lam i ∈ Ioo (0 : ℝ) 1) (s : ℕ) :
    knotSeq lam s ∈ Icc (0 : ℝ) 1 := by
  rcases s with _ | j
  · exact ⟨le_rfl, zero_le_one⟩
  · by_cases h : j < m
    · rw [knotSeq_succ lam ⟨j, h⟩]; exact ⟨(h01 _).1.le, (h01 _).2.le⟩
    · rw [show knotSeq lam (j + 1) = 1 from dif_neg h]; exact ⟨zero_le_one, le_rfl⟩

end PlanarReluRobustTiedSectorSaturation
