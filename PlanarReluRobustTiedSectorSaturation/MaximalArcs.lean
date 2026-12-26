/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Sectors as maximal connected linear arcs (`sectors_eq_maximal_arcs`)

Proves that for any continuous function `f : ℝ² → ℝ` with finitely many break points on `S¹`,
`sectors f` equals the number of maximal connected subsets of `S¹` on which `f` agrees with a
single linear form.
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped BigOperators Topology
open Set

/-! ## Angle parameterization and open arcs on `S¹` -/

theorem continuous_direction : Continuous direction := by
  unfold direction; fun_prop

theorem direction_add_two_pi (φ : ℝ) : direction (φ + 2 * Real.pi) = direction φ := by
  simp [direction, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem direction_add_int_two_pi (φ : ℝ) (k : ℤ) :
    direction (φ + k * (2 * Real.pi)) = direction φ := by
  simp only [direction]
  ext
  · exact Real.cos_add_int_mul_two_pi φ k
  · exact Real.sin_add_int_mul_two_pi φ k

/-- Angle in `[0, 2π)` of a point on `S¹`. -/
noncomputable def angleOf (z : ℝ × ℝ) : ℝ :=
  if 0 ≤ z.2 then Real.arccos z.1 else 2 * Real.pi - Real.arccos z.1

theorem angleOf_mem_Ico {z : ℝ × ℝ} (hz : z ∈ unitCircle) :
    angleOf z ∈ Ico 0 (2 * Real.pi) := by
  have hz1 : z.1 ^ 2 + z.2 ^ 2 = 1 := hz
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha0 : 0 ≤ Real.arccos z.1 := Real.arccos_nonneg z.1
  have hapi : Real.arccos z.1 ≤ Real.pi := Real.arccos_le_pi z.1
  unfold angleOf
  split_ifs with hy
  · exact ⟨ha0, by linarith⟩
  · have hylt : z.2 < 0 := not_le.1 hy
    have hxlt : z.1 < 1 := by nlinarith [sq_pos_of_neg hylt]
    have hxgt : -1 < z.1 := by nlinarith [sq_pos_of_neg hylt]
    have hapos : 0 < Real.arccos z.1 := by
      have := Real.arccos_lt_arccos (by nlinarith [sq_nonneg z.2] : -1 ≤ z.1) hxlt le_rfl
      rw [Real.arccos_one] at this
      exact this
    exact ⟨by linarith, by linarith⟩

theorem direction_angleOf {z : ℝ × ℝ} (hz : z ∈ unitCircle) : direction (angleOf z) = z := by
  have hz1 : z.1 ^ 2 + z.2 ^ 2 = 1 := hz
  have hxlo : -1 ≤ z.1 := by nlinarith [sq_nonneg z.2]
  have hxhi : z.1 ≤ 1 := by nlinarith [sq_nonneg z.2]
  have hsq : Real.sqrt (1 - z.1 ^ 2) = |z.2| := by
    rw [show 1 - z.1 ^ 2 = z.2 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  unfold angleOf direction
  split_ifs with hy
  · ext
    · exact Real.cos_arccos hxlo hxhi
    · rw [Real.sin_arccos, hsq, abs_of_nonneg hy]
  · have hylt : z.2 < 0 := not_le.1 hy
    ext
    · rw [Real.cos_two_pi_sub, Real.cos_arccos hxlo hxhi]
    · rw [Real.sin_two_pi_sub, Real.sin_arccos, hsq, abs_of_neg hylt, neg_neg]

/-- Within one turn a direction determines its angle. -/
theorem direction_inj_of_sub_lt_two_pi {φ ψ : ℝ} (h1 : φ ≤ ψ) (h2 : ψ < φ + 2 * Real.pi)
    (heq : direction φ = direction ψ) : φ = ψ := by
  have hcos : Real.cos (ψ - φ) = 1 := by
    have hc : Real.cos φ = Real.cos ψ := congrArg Prod.fst heq
    have hs : Real.sin φ = Real.sin ψ := congrArg Prod.snd heq
    rw [Real.cos_sub, ← hc, ← hs, ← pow_two, ← pow_two]
    exact Real.cos_sq_add_sin_sq φ
  have hsin : Real.sin (ψ - φ) = 0 := by
    have hc : Real.cos φ = Real.cos ψ := congrArg Prod.fst heq
    have hs : Real.sin φ = Real.sin ψ := congrArg Prod.snd heq
    rw [Real.sin_sub, ← hc, ← hs]; ring
  rcases h1.eq_or_lt with rfl | hlt
  · rfl
  · exfalso
    have hdiff_pos : 0 < ψ - φ := by linarith
    have hdiff_lt : ψ - φ < 2 * Real.pi := by linarith
    rcases lt_trichotomy (ψ - φ) Real.pi with hpi | hpi | hpi
    · linarith [Real.sin_pos_of_pos_of_lt_pi hdiff_pos hpi]
    · rw [hpi, Real.cos_pi] at hcos; norm_num at hcos
    · have hlt' : 0 < 2 * Real.pi - (ψ - φ) := by linarith
      have hlt'' : 2 * Real.pi - (ψ - φ) < Real.pi := by linarith
      have hs' := Real.sin_pos_of_pos_of_lt_pi hlt' hlt''
      rw [Real.sin_two_pi_sub] at hs'
      linarith

/-- Every point of `unitCircle` has a representative angle in `[a, a + 2π)`. -/
theorem exists_angle_in_Ico (a : ℝ) {z : ℝ × ℝ} (hz : z ∈ unitCircle) :
    ∃ φ ∈ Ico a (a + 2 * Real.pi), direction φ = z := by
  have hpi : 0 < 2 * Real.pi := by positivity
  let φ₀ := angleOf z
  let k : ℤ := ⌈(a - φ₀) / (2 * Real.pi)⌉
  refine ⟨φ₀ + k * (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · have hk : (a - φ₀) / (2 * Real.pi) ≤ k := Int.le_ceil _
    have := (div_le_iff₀ hpi).1 hk
    linarith
  · have hk : (k : ℝ) - 1 < (a - φ₀) / (2 * Real.pi) := by
      have := Int.ceil_lt_add_one ((a - φ₀) / (2 * Real.pi)); linarith
    have := (lt_div_iff₀ hpi).1 hk
    linarith
  · rw [direction_add_int_two_pi, direction_angleOf hz]

/-- An open arc is the complement of a closed one; used to see that it is open in the circle. -/
theorem direction_Ioo_eq_compl_Icc {a b : ℝ} (hab : a < b) (hba : b ≤ a + 2 * Real.pi) :
    direction '' Ioo a b = (direction '' Icc b (a + 2 * Real.pi))ᶜ ∩ unitCircle := by
  ext z
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨?_, direction_mem_unitCircle φ⟩
    rintro ⟨ψ, hψ, heq⟩
    have hlt : φ < ψ := lt_of_lt_of_le hφ.2 hψ.1
    have h2 : ψ < φ + 2 * Real.pi := by linarith [hφ.1, hψ.2]
    exact hlt.ne (direction_inj_of_sub_lt_two_pi hlt.le h2 heq.symm)
  · rintro ⟨hnot, hz⟩
    obtain ⟨φ, hφ, rfl⟩ := exists_angle_in_Ico a hz
    rcases lt_or_ge φ b with hlt | hge
    · rcases eq_or_lt_of_le hφ.1 with rfl | hgt
      · exfalso; apply hnot
        exact ⟨a + 2 * Real.pi, ⟨hba, le_rfl⟩, direction_add_two_pi a⟩
      · exact ⟨φ, ⟨hgt, hlt⟩, rfl⟩
    · exfalso; apply hnot
      exact ⟨φ, ⟨hge, hφ.2.le⟩, rfl⟩

theorem isOpen_in_unitCircle_direction_Ioo {a b : ℝ} (hab : a < b) (hba : b ≤ a + 2 * Real.pi) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ direction '' Ioo a b = V ∩ unitCircle := by
  refine ⟨(direction '' Icc b (a + 2 * Real.pi))ᶜ, ?_, direction_Ioo_eq_compl_Icc hab hba⟩
  exact (isCompact_Icc.image continuous_direction).isClosed.isOpen_compl

theorem mem_nhdsWithin_unitCircle_of_Ioo {a b φ : ℝ} (hba : b ≤ a + 2 * Real.pi)
    (hφ : φ ∈ Ioo a b) : direction '' Ioo a b ∈ 𝓝[unitCircle] (direction φ) := by
  obtain ⟨V, hVo, hVeq⟩ := isOpen_in_unitCircle_direction_Ioo (hφ.1.trans hφ.2) hba
  have hmem : direction φ ∈ V := ((hVeq ▸ ⟨φ, hφ, rfl⟩) : direction φ ∈ V ∩ unitCircle).1
  rw [hVeq]
  exact Filter.inter_mem (nhdsWithin_le_nhds (hVo.mem_nhds hmem)) self_mem_nhdsWithin

/-! ## Local-to-global linearity on open connected subsets of `S¹` -/

/-- Two linear forms agreeing on a `unitCircle`-neighbourhood of a point are equal. -/
theorem linearMap_eq_of_eventuallyEq_unitCircle {l₁ l₂ : (ℝ × ℝ) →ₗ[ℝ] ℝ} {p : ℝ × ℝ}
    (hp : p ∈ unitCircle) (h : ∀ᶠ z in 𝓝[unitCircle] p, l₁ z = l₂ z) : l₁ = l₂ := by
  let φ := angleOf p
  have hφ : direction φ = p := direction_angleOf hp
  have ht : Filter.Tendsto direction (𝓝 φ) (𝓝[unitCircle] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall direction_mem_unitCircle⟩
    rw [← hφ]; exact continuous_direction.continuousAt
  have hev := ht.eventually h
  have hIoo : ∀ᶠ ψ : ℝ in 𝓝[>] φ, ψ ∈ Ioo φ (φ + Real.pi) :=
    Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
  obtain ⟨ψ, hψeq, hψoo⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and hIoo).exists
  have hdet : det2 p (direction ψ) ≠ 0 := by
    rw [← hφ, det2_direction]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hψoo.1]) (by linarith [hψoo.2])).ne'
  exact linearMap_eq_of_det2_ne_zero hdet (h.self_of_nhdsWithin hp) hψeq

/-- The local linear forms agree along a connected open set without break points. -/
theorem eqOn_linear_of_connected_open_disjoint {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hUc : IsConnected U) (hUopen : ∃ V : Set (ℝ × ℝ), IsOpen V ∧ U = V ∩ unitCircle)
    (hdisj : Disjoint U (breakPoints f)) :
    ∃ l : (ℝ × ℝ) →ₗ[ℝ] ℝ, Set.EqOn f l U := by
  obtain ⟨V, hVo, hVeq⟩ := hUopen
  have hUsub : U ⊆ unitCircle := hVeq ▸ inter_subset_right
  have hloc : ∀ p ∈ U, ∃ l : (ℝ × ℝ) →ₗ[ℝ] ℝ, ∀ᶠ z in 𝓝[unitCircle] p, f z = l z := by
    intro p hp
    have hnb : p ∉ breakPoints f := Disjoint.notMem_of_mem_left hdisj hp
    unfold breakPoints at hnb
    simp only [mem_ofPred_eq, hUsub hp, true_and, not_not] at hnb
    exact hnb
  obtain ⟨p₀, hp₀⟩ := hUc.nonempty
  obtain ⟨l₀, hl₀⟩ := hloc p₀ hp₀
  -- Define open sets W₁, W₂ covering U
  let W₁ : Set (ℝ × ℝ) := {p | ∃ W : Set (ℝ × ℝ), IsOpen W ∧ p ∈ W ∧
    ∀ z ∈ W ∩ unitCircle, f z = l₀ z}
  let W₂ : Set (ℝ × ℝ) := {p | ∃ (l : (ℝ × ℝ) →ₗ[ℝ] ℝ) (W : Set (ℝ × ℝ)),
    l ≠ l₀ ∧ IsOpen W ∧ p ∈ W ∧ ∀ z ∈ W ∩ unitCircle, f z = l z}
  have hW₁o : IsOpen W₁ := by
    refine isOpen_iff_mem_nhds.2 fun p ⟨W, hWo, hpW, hWf⟩ => ?_
    exact Filter.mem_of_superset (hWo.mem_nhds hpW) fun q hq => ⟨W, hWo, hq, hWf⟩
  have hW₂o : IsOpen W₂ := by
    refine isOpen_iff_mem_nhds.2 fun p ⟨l, W, hne, hWo, hpW, hWf⟩ => ?_
    exact Filter.mem_of_superset (hWo.mem_nhds hpW) fun q hq => ⟨l, W, hne, hWo, hq, hWf⟩
  have hcov : U ⊆ W₁ ∪ W₂ := by
    intro p hp
    obtain ⟨l, hl⟩ := hloc p hp
    rw [eventually_nhdsWithin_iff] at hl
    obtain ⟨W, hWsub, hWo, hpW⟩ := mem_nhds_iff.1 hl
    have hWf : ∀ z ∈ W ∩ unitCircle, f z = l z := fun z ⟨hzW, hzc⟩ => hWsub hzW hzc
    by_cases heq : l = l₀
    · subst heq; exact Or.inl ⟨W, hWo, hpW, hWf⟩
    · exact Or.inr ⟨l, W, heq, hWo, hpW, hWf⟩
  have hdisjW : U ∩ (W₁ ∩ W₂) = ∅ := by
    ext p; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    rintro hpU ⟨W, hWo, hpW, hWf⟩ ⟨l, W', hne, hWo', hpW', hWf'⟩
    have hev : ∀ᶠ z in 𝓝[unitCircle] p, l z = l₀ z := by
      have hWW' : W ∩ W' ∈ 𝓝 p := (hWo.inter hWo').mem_nhds ⟨hpW, hpW'⟩
      filter_upwards [nhdsWithin_le_nhds hWW', self_mem_nhdsWithin] with z ⟨hz1, hz2⟩ hzc
      rw [← hWf' z ⟨hz2, hzc⟩, hWf z ⟨hz1, hzc⟩]
    exact hne (linearMap_eq_of_eventuallyEq_unitCircle (hUsub hpU) hev)
  have hp₀W₁ : (U ∩ W₁).Nonempty := by
    rw [eventually_nhdsWithin_iff] at hl₀
    obtain ⟨W, hWsub, hWo, hpW⟩ := mem_nhds_iff.1 hl₀
    exact ⟨p₀, hp₀, W, hWo, hpW, fun z ⟨hzW, hzc⟩ => hWsub hzW hzc⟩
  have hW₂empty : ¬ (U ∩ W₂).Nonempty := fun hne2 => by
    obtain ⟨x, hx⟩ := hUc.isPreconnected W₁ W₂ hW₁o hW₂o hcov hp₀W₁ hne2
    rw [hdisjW] at hx
    exact hx
  refine ⟨l₀, fun p hp => ?_⟩
  rcases hcov hp with ⟨W, _, hpW, hWf⟩ | h2
  · exact hWf p ⟨hpW, hUsub hp⟩
  · exact absurd ⟨p, hp, h2⟩ hW₂empty

/-- A connected set with two points of the circle contains one of the two arcs between them. -/
theorem connected_unitCircle_contains_arc {J : Set (ℝ × ℝ)} (hJsub : J ⊆ unitCircle)
    (hJc : IsConnected J) {α β : ℝ} (h1 : α < β) (h2 : β < α + 2 * Real.pi)
    (hα : direction α ∈ J) (hβ : direction β ∈ J) :
    direction '' Ioo α β ⊆ J ∨ direction '' Ioo β (α + 2 * Real.pi) ⊆ J := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hnot1, hnot2⟩ := hnot
  obtain ⟨a, ⟨φ₁, hφ₁, rfl⟩, haJ⟩ := Set.not_subset.1 hnot1
  obtain ⟨b, ⟨φ₂, hφ₂, rfl⟩, hbJ⟩ := Set.not_subset.1 hnot2
  -- φ₁ ∈ (α, β) and φ₂ ∈ (β, α + 2π), so φ₁ < φ₂ < φ₁ + 2π!
  have h12 : φ₁ < φ₂ := hφ₁.2.trans hφ₂.1
  have h21 : φ₂ < φ₁ + 2 * Real.pi := by linarith [hφ₁.1, hφ₂.2]
  obtain ⟨V₁, hV₁o, hV₁eq⟩ := isOpen_in_unitCircle_direction_Ioo h12 h21.le
  obtain ⟨V₂, hV₂o, hV₂eq⟩ := isOpen_in_unitCircle_direction_Ioo h21 (by linarith : φ₁ + 2 * Real.pi ≤ φ₂ + 2 * Real.pi)
  have hcov : J ⊆ V₁ ∪ V₂ := by
    intro z hzJ
    obtain ⟨ψ, hψ, rfl⟩ := exists_angle_in_Ico φ₁ (hJsub hzJ)
    rcases lt_trichotomy ψ φ₂ with hlt | rfl | hgt
    · rcases eq_or_lt_of_le hψ.1 with rfl | hgt1
      · exact absurd hzJ haJ
      · exact Or.inl ((hV₁eq ▸ ⟨ψ, ⟨hgt1, hlt⟩, rfl⟩) : direction ψ ∈ V₁ ∩ unitCircle).1
    · exact absurd hzJ hbJ
    · exact Or.inr ((hV₂eq ▸ ⟨ψ, ⟨hgt, hψ.2⟩, rfl⟩) : direction ψ ∈ V₂ ∩ unitCircle).1
  have hne1 : (J ∩ V₁).Nonempty :=
    ⟨direction β, hβ, ((hV₁eq ▸ ⟨β, ⟨hφ₁.2, hφ₂.1⟩, rfl⟩) : direction β ∈ V₁ ∩ unitCircle).1⟩
  have hne2 : (J ∩ V₂).Nonempty := by
    have hα' : direction (α + 2 * Real.pi) = direction α := direction_add_two_pi α
    refine ⟨direction α, hα, ?_⟩
    rw [← hα']
    exact ((hV₂eq ▸ ⟨α + 2 * Real.pi, ⟨hφ₂.2, by linarith [hφ₁.1]⟩, rfl⟩) :
      direction (α + 2 * Real.pi) ∈ V₂ ∩ unitCircle).1
  obtain ⟨z, hzJ, hz1, hz2⟩ := hJc.isPreconnected V₁ V₂ hV₁o hV₂o hcov hne1 hne2
  have hzU : z ∈ unitCircle := hJsub hzJ
  obtain ⟨ψ₁, hψ₁, heq1⟩ := (hV₁eq ▸ ⟨hz1, hzU⟩ : z ∈ direction '' Ioo φ₁ φ₂)
  obtain ⟨ψ₂, hψ₂, heq2⟩ := (hV₂eq ▸ ⟨hz2, hzU⟩ : z ∈ direction '' Ioo φ₂ (φ₁ + 2 * Real.pi))
  have hlt : ψ₁ < ψ₂ := hψ₁.2.trans hψ₂.1
  have h2' : ψ₂ < ψ₁ + 2 * Real.pi := by linarith [hψ₁.1, hψ₂.2]
  exact hlt.ne (direction_inj_of_sub_lt_two_pi hlt.le h2' (heq1.trans heq2.symm))

/-- **Sectors as maximal arcs.** For a continuous `f` with finitely many break points, `sectors f`
is the number of maximal connected subsets of `S¹` on which `f` agrees with a single linear form. -/
theorem sectors_eq_maximal_arcs (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (hfin : (breakPoints f).Finite) :
    sectors f = {J : Set (ℝ × ℝ) | Maximal (fun J' => J' ⊆ unitCircle ∧ IsConnected J' ∧
      ∃ l : (ℝ × ℝ) →ₗ[ℝ] ℝ, Set.EqOn f l J') J}.ncard := by
  classical
  let Good : Set (ℝ × ℝ) → Prop :=
    fun J' => J' ⊆ unitCircle ∧ IsConnected J' ∧ ∃ l : (ℝ × ℝ) →ₗ[ℝ] ℝ, Set.EqOn f l J'
  change sectors f = {J : Set (ℝ × ℝ) | Maximal Good J}.ncard
  have hunit_conn : IsConnected unitCircle := by
    have heq : unitCircle = Set.range direction := by
      ext z
      exact ⟨fun hz => ⟨angleOf z, direction_angleOf hz⟩,
        fun ⟨φ, hφ⟩ => hφ ▸ direction_mem_unitCircle φ⟩
    rw [heq]
    exact isConnected_range continuous_direction
  -- Case split on k = (breakPoints f).ncard
  set k := (breakPoints f).ncard with hk_def
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · -- k = 0 or k = 1
    interval_cases k
    · -- k = 0: breakPoints f = ∅
      have hempty : breakPoints f = ∅ := (Set.ncard_eq_zero hfin).1 hk_def.symm
      have hlin : ∃ l : (ℝ × ℝ) →ₗ[ℝ] ℝ, Set.EqOn f l unitCircle :=
        eqOn_linear_of_connected_open_disjoint hunit_conn
          ⟨Set.univ, isOpen_univ, by simp⟩ (by rw [hempty]; exact disjoint_empty _)
      have hGunit : Good unitCircle := ⟨Subset.rfl, hunit_conn, hlin⟩
      have hmax : {J | Maximal Good J} = {unitCircle} := by
        ext J
        simp only [mem_ofPred_eq, mem_singleton_iff]
        constructor
        · intro hJ; exact le_antisymm hJ.1.1 (hJ.2 hGunit hJ.1.1)
        · rintro rfl; exact ⟨hGunit, fun J' hJ' _ => hJ'.1⟩
      rw [sectors, ← hk_def, hmax, Set.ncard_singleton]; norm_num
    · -- k = 1: impossible for continuous f!
      exfalso
      obtain ⟨p₀, hp₀eq⟩ := (Set.ncard_eq_one (s := breakPoints f)).1 hk_def.symm
      have hp₀mem : p₀ ∈ breakPoints f := by rw [hp₀eq]; exact mem_singleton p₀
      let a := angleOf p₀
      have ha : direction a = p₀ := direction_angleOf hp₀mem.1
      let U := direction '' Ioo a (a + 2 * Real.pi)
      have hUeq : U = unitCircle \ {p₀} := by
        dsimp only [U]
        rw [direction_Ioo_eq_compl_Icc (by linarith [Real.pi_pos]) le_rfl]
        have hIcc : direction '' Icc (a + 2 * Real.pi) (a + 2 * Real.pi) = {p₀} := by
          simp [direction_add_two_pi, ha]
        rw [hIcc]; ext z; simp [and_comm]
      have hUconn : IsConnected U :=
        (isConnected_Ioo (by linarith [Real.pi_pos])).image direction continuous_direction.continuousOn
      have hUopen : ∃ V, IsOpen V ∧ U = V ∩ unitCircle :=
        isOpen_in_unitCircle_direction_Ioo (by linarith [Real.pi_pos]) le_rfl
      have hUdisj : Disjoint U (breakPoints f) := by
        rw [hUeq, hp₀eq]; exact disjoint_sdiff_self_left
      obtain ⟨l, hl⟩ := eqOn_linear_of_connected_open_disjoint hUconn hUopen hUdisj
      have hcont_l : Continuous l := by
        have : (l : ℝ × ℝ → ℝ) = fun z => z.1 * l (1, 0) + z.2 * l (0, 1) := funext fun z => by
          have hz : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
          conv_lhs => rw [hz]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        rw [this]; fun_prop
      -- Extend f = l to p₀ by continuity
      have hfp₀ : f p₀ = l p₀ := by
        have ht : Filter.Tendsto (fun φ => direction φ) (𝓝[>] a) (𝓝 p₀) := by
          rw [← ha]; exact continuous_direction.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hf1 : Filter.Tendsto (fun φ => f (direction φ)) (𝓝[>] a) (𝓝 (f p₀)) :=
          hf.continuousAt.tendsto.comp ht
        have hl1 : Filter.Tendsto (fun φ => l (direction φ)) (𝓝[>] a) (𝓝 (l p₀)) :=
          hcont_l.continuousAt.tendsto.comp ht
        have heq : ∀ᶠ φ in 𝓝[>] a, f (direction φ) = l (direction φ) := by
          filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : a < a + 2 * Real.pi)] with φ hφ
          exact hl ⟨φ, hφ, rfl⟩
        exact tendsto_nhds_unique (hf1.congr' heq) hl1
      apply hp₀mem.2
      refine ⟨l, eventually_nhdsWithin_of_forall fun z hz => ?_⟩
      by_cases hzp : z = p₀
      · subst hzp; exact hfp₀
      · exact hl (hUeq ▸ ⟨hz, hzp⟩)
  · -- k ≥ 2: sort the k break points by angle in [0, 2π)
    let Bfin : Finset (ℝ × ℝ) := hfin.toFinset
    have hBcard : Bfin.card = k := by
      rw [hk_def, Set.ncard_eq_toFinset_card _ hfin]
    let Afin : Finset ℝ := Bfin.image angleOf
    have hinjA : Set.InjOn angleOf (Bfin : Set (ℝ × ℝ)) := by
      intro x hx y hy hxy
      have hx' : x ∈ unitCircle := ((hfin.mem_toFinset).1 hx).1
      have hy' : y ∈ unitCircle := ((hfin.mem_toFinset).1 hy).1
      rw [← direction_angleOf hx', ← direction_angleOf hy', hxy]
    have hAcard : Afin.card = k := by
      rw [Finset.card_image_of_injOn hinjA, hBcard]
    let emb : Fin k ≃o Afin := Afin.orderIsoOfFin hAcard
    let θ : Fin k → ℝ := fun i => (emb i).1
    have hθ_strict : StrictMono θ := fun i j hij => emb.strictMono hij
    have hθ_Ico : ∀ i : Fin k, θ i ∈ Ico 0 (2 * Real.pi) := by
      intro i
      obtain ⟨z, hzB, hzA⟩ := Finset.mem_image.1 (emb i).2
      dsimp only [θ]; rw [← hzA]
      exact angleOf_mem_Ico ((hfin.mem_toFinset).1 hzB).1
    have hθ_range : Set.range (direction ∘ θ) = breakPoints f := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        obtain ⟨y, hyB, hyA⟩ := Finset.mem_image.1 (emb i).2
        have hy' : y ∈ breakPoints f := (hfin.mem_toFinset).1 hyB
        change direction (emb i).1 ∈ breakPoints f
        rw [← hyA, direction_angleOf hy'.1]
        exact hy'
      · intro hz
        have hzA : angleOf z ∈ Afin := Finset.mem_image.2 ⟨z, (hfin.mem_toFinset).2 hz, rfl⟩
        refine ⟨emb.symm ⟨angleOf z, hzA⟩, ?_⟩
        change direction (emb (emb.symm ⟨angleOf z, hzA⟩)).1 = z
        rw [OrderIso.apply_symm_apply]
        exact direction_angleOf hz.1
    -- Extended cyclic angle sequence θExt
    have hkpos : 0 < k := by omega
    let θExt : ℕ → ℝ := fun i => θ ⟨i % k, Nat.mod_lt i hkpos⟩ + (i / k : ℕ) * (2 * Real.pi)
    have hθExt_lt : ∀ i : ℕ, θExt i < θExt (i + 1) := by
      intro i
      by_cases hmod : i % k + 1 < k
      · have hd : (i + 1) / k = i / k := by
          have := Nat.div_add_mod i k
          have : i + 1 = k * (i / k) + (i % k + 1) := by omega
          rw [this, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hmod, add_zero]
        have hm : (i + 1) % k = i % k + 1 := by
          have := Nat.div_add_mod i k
          have : i + 1 = k * (i / k) + (i % k + 1) := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
        simp only [θExt, hd, hm]
        have hlt := hθ_strict (show (⟨i % k, Nat.mod_lt i hkpos⟩ : Fin k) < ⟨i % k + 1, hmod⟩ by
          exact Fin.mk_lt_mk.2 (by omega))
        linarith
      · have hmod' : i % k = k - 1 := by have := Nat.mod_lt i hkpos; omega
        have hstep : i + 1 = k * (i / k + 1) + 0 := by
          have := Nat.div_add_mod i k
          calc i + 1 = k * (i / k) + (i % k + 1) := by omega
            _ = k * (i / k) + k := by rw [hmod']; omega
            _ = k * (i / k + 1) + 0 := by ring
        have hd : (i + 1) / k = i / k + 1 := by
          rw [hstep, Nat.mul_add_div hkpos]; simp
        have hm : (i + 1) % k = 0 := by
          rw [hstep, Nat.mul_add_mod]; simp
        simp only [θExt, hd, hm, Nat.cast_add, Nat.cast_one]
        have hidx : (⟨i % k, Nat.mod_lt i hkpos⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hmod'
        rw [hidx]
        have h1 := (hθ_Ico ⟨k - 1, by omega⟩).2
        have h2 := (hθ_Ico ⟨0, hkpos⟩).1
        linarith
    have hθExt_gap : ∀ i : ℕ, θExt (i + 1) < θExt i + 2 * Real.pi := by
      intro i
      have h2 := hθExt_lt (i + 1)
      -- Use k ≥ 2: θExt (i + 1) < θExt (i + k) = θExt i + 2π
      have haddk : ∀ j, θExt (j + k) = θExt j + 2 * Real.pi := fun j => by
        simp only [θExt, Nat.add_div_right _ hkpos, Nat.add_mod_right, Nat.cast_add, Nat.cast_one]
        ring
      have hmono : StrictMono θExt := strictMono_nat_of_lt_succ hθExt_lt
      have hlt : θExt (i + 1) < θExt (i + k) := hmono (by omega)
      rwa [haddk i] at hlt
    have hθExt_dir : ∀ i : ℕ, direction (θExt i) ∈ breakPoints f := by
      intro i
      have h1 : direction (θExt i) = direction (θ ⟨i % k, Nat.mod_lt i hkpos⟩) := by
        have h := direction_add_int_two_pi (θ ⟨i % k, Nat.mod_lt i hkpos⟩) ((i / k : ℕ) : ℤ)
        rw [Int.cast_natCast] at h
        exact h
      rw [h1, ← hθ_range]
      exact ⟨⟨i % k, Nat.mod_lt i hkpos⟩, rfl⟩
    -- Define the k open arcs U i and closed arcs K i
    let U : Fin k → Set (ℝ × ℝ) := fun i => direction '' Ioo (θExt i.1) (θExt (i.1 + 1))
    let K : Fin k → Set (ℝ × ℝ) := fun i => direction '' Icc (θExt i.1) (θExt (i.1 + 1))
    have hU_disj_bp : ∀ i : Fin k, Disjoint (U i) (breakPoints f) := by
      intro i
      rw [Set.disjoint_iff]
      rintro z ⟨⟨φ, hφ, rfl⟩, hbp⟩
      rw [← hθ_range] at hbp
      obtain ⟨j, hj⟩ := hbp
      -- Shift θ j to [θExt i.1, θExt i.1 + 2π)
      have hθi : θExt i.1 = θ i := by
        simp [θExt, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]
      by_cases hji : θ i ≤ θ j
      · have h2pi : θ j < θ i + 2 * Real.pi := by linarith [(hθ_Ico j).2, (hθ_Ico i).1]
        have heq : φ = θ j := by
          rcases le_total φ (θ j) with hle | hle
          · exact direction_inj_of_sub_lt_two_pi hle (by linarith [hφ.1, hθi, h2pi]) hj.symm
          · exact (direction_inj_of_sub_lt_two_pi hle (by linarith [hφ.2, hθExt_gap i.1, hθi, hji]) hj).symm
        rw [heq] at hφ
        by_cases hi1 : i.1 + 1 < k
        · have hθi1 : θExt (i.1 + 1) = θ ⟨i.1 + 1, hi1⟩ := by
            simp [θExt, Nat.div_eq_of_lt hi1, Nat.mod_eq_of_lt hi1]
          rw [hθi, hθi1] at hφ
          have h1 : i.1 < j.1 := Fin.lt_def.1 (hθ_strict.lt_iff_lt.1 hφ.1)
          have h2 : j.1 < i.1 + 1 := Fin.lt_def.1 (hθ_strict.lt_iff_lt.1 hφ.2)
          omega
        · have hi_last : i.1 = k - 1 := by omega
          have hle_j : j.1 ≤ i.1 := by omega
          have hle_θ : θ j ≤ θ i := hθ_strict.monotone (Fin.le_def.2 hle_j)
          linarith [hφ.1, hθi]
      · have hlt_ji : θ j < θ i := not_le.1 hji
        have hshift : direction (θ j + 2 * Real.pi) = direction φ := by
          rw [direction_add_two_pi]; exact hj
        have hlt1 : θ i < θ j + 2 * Real.pi := by linarith [(hθ_Ico i).2, (hθ_Ico j).1]
        have h2pi : θ j + 2 * Real.pi < θ i + 2 * Real.pi := by linarith
        have heq : φ = θ j + 2 * Real.pi := by
          rcases le_total φ (θ j + 2 * Real.pi) with hle | hle
          · exact direction_inj_of_sub_lt_two_pi hle (by linarith [hφ.1, hθi, h2pi]) hshift.symm
          · exact (direction_inj_of_sub_lt_two_pi hle (by linarith [hφ.2, hθExt_gap i.1, hθi, hlt1]) hshift).symm
        rw [heq] at hφ
        by_cases hi1 : i.1 + 1 < k
        · have hθi1 : θExt (i.1 + 1) = θ ⟨i.1 + 1, hi1⟩ := by
            simp [θExt, Nat.div_eq_of_lt hi1, Nat.mod_eq_of_lt hi1]
          rw [hθi1] at hφ
          linarith [(hθ_Ico ⟨i.1 + 1, hi1⟩).2, (hθ_Ico j).1, hφ.2]
        · have hi_last : i.1 = k - 1 := by omega
          have hθi1 : θExt (i.1 + 1) = θ ⟨0, hkpos⟩ + 2 * Real.pi := by
            have heq_k : i.1 + 1 = k := by omega
            simp only [θExt, heq_k, Nat.mod_self, Nat.div_self hkpos, Nat.cast_one, one_mul]
          rw [hθi1] at hφ
          have hle0 : θ ⟨0, hkpos⟩ ≤ θ j := hθ_strict.monotone (Fin.le_def.2 (Nat.zero_le j.1))
          linarith [hφ.2]
    have hU_disj : ∀ i j : Fin k, i ≠ j → Disjoint (U i) (K j) := by
      intro i j hij
      rw [Set.disjoint_iff]
      rintro z ⟨⟨φ, hφ, rfl⟩, ⟨ψ, hψ, heq⟩⟩
      -- Shift ψ by 0 or ±2π? Easier: θExt i.1 ∈ [0, 2π), θExt j.1 ∈ [0, 2π)
      have hθi : θExt i.1 = θ i := by simp [θExt, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]
      have hθj : θExt j.1 = θ j := by simp [θExt, Nat.div_eq_of_lt j.2, Nat.mod_eq_of_lt j.2]
      have hmono : StrictMono θExt := strictMono_nat_of_lt_succ hθExt_lt
      have haddk : ∀ m, θExt (m + k) = θExt m + 2 * Real.pi := fun m => by
        simp only [θExt, Nat.add_div_right _ hkpos, Nat.add_mod_right, Nat.cast_add, Nat.cast_one]; ring
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · -- i < j, so i.1 + 1 ≤ j.1 and j.1 + 1 ≤ i.1 + k
        have h1 : θExt (i.1 + 1) ≤ θExt j.1 := hmono.monotone (by exact Fin.lt_def.1 hlt)
        have h2 : θExt (j.1 + 1) ≤ θExt (i.1 + k) := hmono.monotone (by have := j.2; omega)
        rw [haddk i.1] at h2
        have hlt' : φ < ψ := lt_of_lt_of_le hφ.2 (h1.trans hψ.1)
        have hlt2 : ψ < φ + 2 * Real.pi := by linarith [hφ.1, hψ.2, h2]
        exact hlt'.ne (direction_inj_of_sub_lt_two_pi hlt'.le hlt2 heq.symm)
      · -- j < i, so j.1 + 1 ≤ i.1 and i.1 + 1 ≤ j.1 + k
        have h1 : θExt (j.1 + 1) ≤ θExt i.1 := hmono.monotone (by exact Fin.lt_def.1 hlt)
        have h2 : θExt (i.1 + 1) ≤ θExt (j.1 + k) := hmono.monotone (by have := i.2; omega)
        rw [haddk j.1] at h2
        have hlt' : ψ < φ := lt_of_le_of_lt hψ.2 (lt_of_le_of_lt h1 hφ.1)
        have hlt2 : φ < ψ + 2 * Real.pi := by linarith [hψ.1, hφ.2, h2]
        exact hlt'.ne (direction_inj_of_sub_lt_two_pi hlt'.le hlt2 heq)
    -- Each K i satisfies Good
    have hK_good : ∀ i : Fin k, Good (K i) := by
      intro i
      have hUi_conn : IsConnected (U i) :=
        (isConnected_Ioo (hθExt_lt i.1)).image direction continuous_direction.continuousOn
      have hUi_open : ∃ V, IsOpen V ∧ U i = V ∩ unitCircle :=
        isOpen_in_unitCircle_direction_Ioo (hθExt_lt i.1) (hθExt_gap i.1).le
      obtain ⟨l, hl⟩ := eqOn_linear_of_connected_open_disjoint hUi_conn hUi_open (hU_disj_bp i)
      refine ⟨by rintro z ⟨φ, _, rfl⟩; exact direction_mem_unitCircle φ,
        (isConnected_Icc (hθExt_lt i.1).le).image direction continuous_direction.continuousOn,
        l, ?_⟩
      rintro z ⟨φ, hφ, rfl⟩
      have hmem_cl : φ ∈ closure (Ioo (θExt i.1) (θExt (i.1 + 1))) := by
        rw [closure_Ioo (hθExt_lt i.1).ne]; exact hφ
      have hcont_l : Continuous l := by
        have : (l : ℝ × ℝ → ℝ) = fun z => z.1 * l (1, 0) + z.2 * l (0, 1) := funext fun z => by
          have hz : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
          conv_lhs => rw [hz]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        rw [this]; fun_prop
      have hf1 : Continuous fun t => f (direction t) := hf.comp continuous_direction
      have hl1 : Continuous fun t => l (direction t) :=
        hcont_l.comp continuous_direction
      have hclosed : IsClosed {t : ℝ | f (direction t) = l (direction t)} :=
        isClosed_eq hf1 hl1
      have hsub : Ioo (θExt i.1) (θExt (i.1 + 1)) ⊆ {t : ℝ | f (direction t) = l (direction t)} :=
        fun t ht => hl ⟨t, ht, rfl⟩
      exact hclosed.closure_subset_iff.2 hsub hmem_cl
    -- Every Good J is contained in some K i!
    have hGood_sub : ∀ J, Good J → ∃ i : Fin k, J ⊆ K i := by
      intro J ⟨hJsub, hJc, l, hl⟩
      -- First: J cannot contain a unitCircle-neighbourhood of any break point
      have hno_nhds : ∀ p ∈ breakPoints f, ¬ (J ∈ 𝓝[unitCircle] p) := fun p hp hmem =>
        hp.2 ⟨l, Filter.mem_of_superset hmem hl⟩
      -- Helper: every point of unitCircle \ breakPoints f lies in some U i
      have hcov_U : ∀ z ∈ unitCircle, z ∉ breakPoints f → ∃ i : Fin k, z ∈ U i := by
        intro z hz hnb
        obtain ⟨φ, hφ, rfl⟩ := exists_angle_in_Ico (θ ⟨0, hkpos⟩) hz
        -- Find largest i : Fin k with θ i ≤ φ
        have hex : ∃ i : Fin k, θ i ≤ φ := ⟨⟨0, hkpos⟩, hφ.1⟩
        let S : Finset (Fin k) := Finset.univ.filter fun i => θ i ≤ φ
        have hSne : S.Nonempty := ⟨⟨0, hkpos⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ.1⟩⟩
        let i := S.max' hSne
        have hi_le : θ i ≤ φ := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
        have hθi : θExt i.1 = θ i := by simp [θExt, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]
        have hi_lt : θExt i.1 < φ := by
          rcases eq_or_lt_of_le hi_le with heq | hlt
          · exfalso; apply hnb; rw [← heq, ← hθ_range]; exact ⟨i, rfl⟩
          · rwa [hθi]
        have hi_upper : φ < θExt (i.1 + 1) := by
          by_cases hi1 : i.1 + 1 < k
          · have hθi1 : θExt (i.1 + 1) = θ ⟨i.1 + 1, hi1⟩ := by
              simp [θExt, Nat.div_eq_of_lt hi1, Nat.mod_eq_of_lt hi1]
            rw [hθi1]
            by_contra hge
            push Not at hge
            have hmem : (⟨i.1 + 1, hi1⟩ : Fin k) ∈ S :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩
            have hle : i.1 + 1 ≤ i.1 := Fin.le_def.1 (Finset.le_max' S ⟨i.1 + 1, hi1⟩ hmem)
            omega
          · have hi_last : i.1 = k - 1 := by omega
            have hθi1 : θExt (i.1 + 1) = θ ⟨0, hkpos⟩ + 2 * Real.pi := by
              simp [θExt, show i.1 + 1 = k by omega, Nat.div_self hkpos]
            rw [hθi1]; exact hφ.2
        exact ⟨i, φ, ⟨hi_lt, hi_upper⟩, rfl⟩
      -- Case split on whether J meets any U i
      by_cases hmeet : ∃ i : Fin k, (J ∩ U i).Nonempty
      · obtain ⟨i, x, hxJ, hxU⟩ := hmeet
        -- Claim: J meets no U j for j ≠ i!
        have hno_other : ∀ j : Fin k, j ≠ i → (J ∩ U j) = ∅ := by
          intro j hji
          by_contra hne
          obtain ⟨y, hyJ, hyU⟩ := nonempty_iff_ne_empty.2 hne
          obtain ⟨α, hα, rfl⟩ := hxU
          obtain ⟨β, hβ, rfl⟩ := hyU
          -- Ensure α < β < α + 2π by shifting β by 0 or +2π
          have hpair : ∃ α' β', α' < β' ∧ β' < α' + 2 * Real.pi ∧
              direction α' ∈ J ∧ direction β' ∈ J ∧
              (∃ p₁ ∈ breakPoints f, p₁ ∈ direction '' Ioo α' β') ∧
              (∃ p₂ ∈ breakPoints f, p₂ ∈ direction '' Ioo β' (α' + 2 * Real.pi)) := by
            have hmono : StrictMono θExt := strictMono_nat_of_lt_succ hθExt_lt
            have haddk : ∀ m, θExt (m + k) = θExt m + 2 * Real.pi := fun m => by
              simp only [θExt, Nat.add_div_right _ hkpos, Nat.add_mod_right, Nat.cast_add, Nat.cast_one]
              ring
            rcases lt_or_gt_of_ne hji with hlt | hlt
            · -- j < i, swap roles of β and α: β < θExt (j+1) ≤ θExt i < α < θExt (i+1) ≤ θExt (j+k) < β + 2π
              have h1 : θExt (j.1 + 1) ≤ θExt i.1 := hmono.monotone (Fin.lt_def.1 hlt)
              have h2 : θExt (i.1 + 1) ≤ θExt (j.1 + k) := hmono.monotone (by have := i.2; omega)
              rw [haddk j.1] at h2
              refine ⟨β, α, by linarith [hβ.2, h1, hα.1], by linarith [hα.2, h2, hβ.1], hyJ, hxJ,
                ⟨direction (θExt i.1), hθExt_dir i.1, θExt i.1, ⟨by linarith [hβ.2, h1], hα.1⟩, rfl⟩,
                ⟨direction (θExt (i.1 + 1)), hθExt_dir (i.1 + 1), θExt (i.1 + 1),
                  ⟨hα.2, by linarith [h2, hβ.1]⟩, rfl⟩⟩
            · -- i < j: α < θExt (i+1) ≤ θExt j < β < θExt (j+1) ≤ θExt (i+k) < α + 2π
              have h1 : θExt (i.1 + 1) ≤ θExt j.1 := hmono.monotone (Fin.lt_def.1 hlt)
              have h2 : θExt (j.1 + 1) ≤ θExt (i.1 + k) := hmono.monotone (by have := j.2; omega)
              rw [haddk i.1] at h2
              refine ⟨α, β, by linarith [hα.2, h1, hβ.1], by linarith [hβ.2, h2, hα.1], hxJ, hyJ,
                ⟨direction (θExt (i.1 + 1)), hθExt_dir (i.1 + 1), θExt (i.1 + 1),
                  ⟨hα.2, by linarith [h1, hβ.1]⟩, rfl⟩,
                ⟨direction (θExt (j.1 + 1)), hθExt_dir (j.1 + 1), θExt (j.1 + 1),
                  ⟨hβ.2, by linarith [h2, hα.1]⟩, rfl⟩⟩
          obtain ⟨α', β', h1, h2, hαJ, hβJ, ⟨p₁, hp₁bp, γ₁, hγ₁, rfl⟩, ⟨p₂, hp₂bp, γ₂, hγ₂, rfl⟩⟩ := hpair
          rcases connected_unitCircle_contains_arc hJsub hJc h1 h2 hαJ hβJ with hsub1 | hsub2
          · exact hno_nhds _ hp₁bp (Filter.mem_of_superset
              (mem_nhdsWithin_unitCircle_of_Ioo h2.le hγ₁) hsub1)
          · exact hno_nhds _ hp₂bp (Filter.mem_of_superset
              (mem_nhdsWithin_unitCircle_of_Ioo (by linarith) hγ₂) hsub2)
        -- Therefore J ⊆ U i ∪ breakPoints f; and no break point outside K i can lie in J!
        refine ⟨i, fun z hzJ => ?_⟩
        by_cases hzbp : z ∈ breakPoints f
        · -- If z ∉ K i, separate z from K i by an open arc around z containing no point of U i ∪ (breakPoints f \ {z})
          by_contra hzK
          rw [← hθ_range] at hzbp
          obtain ⟨m, rfl⟩ := hzbp
          -- Let open arc around θ m be (θExt (m + k - 1), θExt (m + k + 1)) which avoids K i!
          let m' := m.1 + k
          have hm'_dir : direction (θExt m') = direction (θ m) := by
            simp only [θExt, m', Nat.add_div_right _ hkpos, Nat.add_mod_right,
              Nat.div_eq_of_lt m.2, Nat.mod_eq_of_lt m.2, zero_add, Nat.cast_one, one_mul]
            exact direction_add_two_pi _
          have hleft : θExt (m' - 1) < θExt m' := by
            simpa [show m' - 1 + 1 = m' by omega] using hθExt_lt (m' - 1)
          have hright : θExt m' < θExt (m' + 1) := hθExt_lt m'
          have hmid_l : θExt (m' - 1) < (θExt (m' - 1) + θExt m') / 2 := by linarith
          have hmid_r : (θExt m' + θExt (m' + 1)) / 2 < θExt (m' + 1) := by linarith
          let a₁ := (θExt (m' - 1) + θExt m') / 2
          let b₁ := (θExt m' + θExt (m' + 1)) / 2
          have hab₁ : a₁ < b₁ := by dsimp [a₁, b₁]; linarith
          have hba₁ : b₁ ≤ a₁ + 2 * Real.pi := by
            have h1 : θExt m' < θExt (m' - 1) + 2 * Real.pi := by
              simpa [show m' - 1 + 1 = m' by omega] using hθExt_gap (m' - 1)
            have h2 : θExt (m' + 1) < θExt m' + 2 * Real.pi := hθExt_gap m'
            dsimp [a₁, b₁]; linarith
          -- Open arc W := direction '' Ioo a₁ b₁ contains direction (θ m) and meets J ONLY at direction (θ m)!
          obtain ⟨W, hWo, hWeq⟩ := isOpen_in_unitCircle_direction_Ioo hab₁ hba₁
          have hW_only : J ∩ W ⊆ {direction (θ m)} := by
            intro y ⟨hyJ, hyW⟩
            have hyArc : y ∈ direction '' Ioo a₁ b₁ := hWeq ▸ ⟨hyW, hJsub hyJ⟩
            obtain ⟨ψ, hψ, rfl⟩ := hyArc
            rcases lt_trichotomy ψ (θExt m') with hlt | rfl | hgt
            · -- ψ ∈ (θExt (m'-1), θExt m'), so direction ψ ∈ U ⟨(m'-1) % k⟩
              let j : Fin k := ⟨(m' - 1) % k, Nat.mod_lt _ hkpos⟩
              have hjU : direction ψ ∈ U j := by
                have hdiv : (m' - 1) / k = (m' - 1) / k := rfl
                have hsh : θExt (m' - 1) = θExt j.1 + ((m' - 1) / k : ℕ) * (2 * Real.pi) := by
                  simp only [θExt, j, Nat.div_eq_of_lt (Nat.mod_lt (m' - 1) hkpos),
                    Nat.mod_eq_of_lt (Nat.mod_lt (m' - 1) hkpos), Nat.cast_zero, zero_mul, add_zero]
                have hsh2 : θExt m' = θExt (j.1 + 1) + ((m' - 1) / k : ℕ) * (2 * Real.pi) := by
                  have hmk : (m' - 1) = ((m' - 1) / k) * k + (m' - 1) % k := by
                    rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
                  have hadd : ∀ q r, θExt (r + q * k) = θExt r + (q : ℕ) * (2 * Real.pi) := by
                    intro q r; induction q with
                    | zero => simp
                    | succ q ih =>
                      rw [show r + (q + 1) * k = (r + q * k) + k by ring]
                      have haddk : θExt (r + q * k + k) = θExt (r + q * k) + 2 * Real.pi := by
                        simp only [θExt, Nat.add_div_right _ hkpos, Nat.add_mod_right,
                          Nat.cast_add, Nat.cast_one]; ring
                      rw [haddk, ih, Nat.cast_add, Nat.cast_one]; ring
                  have heq' : m' = (j.1 + 1) + ((m' - 1) / k) * k := by dsimp [j]; omega
                  conv_lhs => rw [heq']
                  exact hadd ((m' - 1) / k) (j.1 + 1)
                refine ⟨ψ - ((m' - 1) / k : ℕ) * (2 * Real.pi), ⟨by dsimp [a₁] at hψ; linarith [hψ.1, hmid_l], by linarith⟩, ?_⟩
                have h := direction_add_int_two_pi ψ (-(((m' - 1) / k : ℕ) : ℤ))
                rw [Int.cast_neg, Int.cast_natCast, neg_mul, ← sub_eq_add_neg] at h
                exact h
              have hji : j ≠ i := by
                intro heq_ji
                -- Then direction (θExt m') = direction (θExt (i.1 + 1)) ∈ K i!
                apply hzK
                change direction (θ m) ∈ K i
                rw [← hm'_dir]
                have heq' : direction (θExt m') = direction (θExt (i.1 + 1)) := by
                  have hmk : m' = (i.1 + 1) + ((m' - 1) / k) * k := by
                    have hdiv : ((m' - 1) / k) * k + (m' - 1) % k = m' - 1 := by
                      rw [mul_comm]; exact Nat.div_add_mod (m' - 1) k
                    have hi_eq : (m' - 1) % k = i.1 := congrArg Fin.val heq_ji
                    omega
                  have hadd : ∀ q r, θExt (r + q * k) = θExt r + (q : ℕ) * (2 * Real.pi) := by
                    intro q r; induction q with
                    | zero => simp
                    | succ q ih =>
                      rw [show r + (q + 1) * k = (r + q * k) + k by ring]
                      have haddk : θExt (r + q * k + k) = θExt (r + q * k) + 2 * Real.pi := by
                        simp only [θExt, Nat.add_div_right _ hkpos, Nat.add_mod_right,
                          Nat.cast_add, Nat.cast_one]; ring
                      rw [haddk, ih, Nat.cast_add, Nat.cast_one]; ring
                  rw [hmk, hadd]
                  have h := direction_add_int_two_pi (θExt (i.1 + 1)) (((m' - 1) / k : ℕ) : ℤ)
                  rw [Int.cast_natCast] at h
                  exact h
                rw [heq']
                exact ⟨θExt (i.1 + 1), ⟨(hθExt_lt i.1).le, le_rfl⟩, rfl⟩
              have hem := hno_other j hji
              have : direction ψ ∈ J ∩ U j := ⟨hyJ, hjU⟩
              rw [hem] at this; exact False.elim this
            · exact mem_singleton_iff.2 hm'_dir
            · -- ψ ∈ (θExt m', θExt (m'+1)), so direction ψ ∈ U m
              have hmU : direction ψ ∈ U m := by
                have hsh : θExt m' = θExt m.1 + 2 * Real.pi := by
                  simp only [θExt, m', Nat.add_div_right _ hkpos, Nat.add_mod_right,
                    Nat.cast_add, Nat.cast_one]; ring
                have hsh2 : θExt (m' + 1) = θExt (m.1 + 1) + 2 * Real.pi := by
                  simp only [θExt, m', show m.1 + k + 1 = (m.1 + 1) + k by omega,
                    Nat.add_div_right _ hkpos, Nat.add_mod_right, Nat.cast_add, Nat.cast_one]; ring
                refine ⟨ψ - 2 * Real.pi, ⟨by linarith, by dsimp [b₁] at hψ; linarith [hψ.2, hmid_r]⟩, ?_⟩
                simpa [sub_eq_add_neg] using direction_add_int_two_pi ψ (-1)
              have hmi : m ≠ i := by
                rintro rfl
                apply hzK
                exact ⟨θExt m.1, ⟨le_rfl, (hθExt_lt m.1).le⟩, by
                  simp [θExt, Nat.div_eq_of_lt m.2, Nat.mod_eq_of_lt m.2]⟩
              have hem := hno_other m hmi
              have : direction ψ ∈ J ∩ U m := ⟨hyJ, hmU⟩
              rw [hem] at this; exact False.elim this
          -- Now W and ({direction (θ m)}ᶜ) separate J into {direction (θ m)} and J \ {direction (θ m)}!
          have hcovJ : J ⊆ W ∪ ({direction (θ m)}ᶜ) := by
            intro y hyJ
            by_cases hym : y = direction (θ m)
            · subst hym
              exact Or.inl ((hWeq ▸ ⟨θExt m', ⟨by dsimp [a₁]; linarith, by dsimp [b₁]; linarith⟩,
                hm'_dir⟩) : direction (θ m) ∈ W ∩ unitCircle).1
            · exact Or.inr hym
          have hne1 : (J ∩ W).Nonempty := ⟨direction (θ m), hzJ,
            ((hWeq ▸ ⟨θExt m', ⟨by dsimp [a₁]; linarith, by dsimp [b₁]; linarith⟩, hm'_dir⟩) :
              direction (θ m) ∈ W ∩ unitCircle).1⟩
          have hne2 : (J ∩ {direction (θ m)}ᶜ).Nonempty := by
            refine ⟨x, hxJ, ?_⟩
            intro hxm
            exact Disjoint.notMem_of_mem_left (hU_disj_bp i) hxU
              (hxm ▸ (hθ_range ▸ ⟨m, rfl⟩))
          obtain ⟨y, hyJ, hyW, hynm⟩ :=
            hJc.isPreconnected W ({direction (θ m)}ᶜ) hWo isClosed_singleton.isOpen_compl hcovJ hne1 hne2
          exact hynm (mem_singleton_iff.1 (hW_only ⟨hyJ, hyW⟩))
        · obtain ⟨j, hjU⟩ := hcov_U z (hJsub hzJ) hzbp
          by_cases hji : j = i
          · subst hji
            obtain ⟨φ, hφ, rfl⟩ := hjU
            exact ⟨φ, ⟨hφ.1.le, hφ.2.le⟩, rfl⟩
          · have hem := hno_other j hji
            have : z ∈ J ∩ U j := ⟨hzJ, hjU⟩
            rw [hem] at this; exact False.elim this
      · -- J meets no U i, so J ⊆ breakPoints f (finite, discrete!)
        have hJbp : J ⊆ breakPoints f := by
          intro z hzJ
          by_contra hnb
          obtain ⟨i, hiU⟩ := hcov_U z (hJsub hzJ) hnb
          exact hmeet ⟨i, z, hzJ, hiU⟩
        obtain ⟨p, hpJ⟩ := hJc.nonempty
        -- Every q ∈ J equals p (otherwise {p} and (breakPoints f \ {p}) separate J, both closed in ℝ²)
        have hJeq : J = {p} := by
          ext q
          refine ⟨fun hqJ => ?_, fun hq => by rw [mem_singleton_iff.1 hq]; exact hpJ⟩
          by_contra hqp
          have hcl : IsClosed (breakPoints f \ {p}) := (hfin.subset diff_subset).isClosed
          have hcov : J ⊆ ({p}ᶜ) ∪ (breakPoints f \ {p})ᶜ := by
            intro y hyJ
            by_cases hyp : y = p
            · exact Or.inr fun h => h.2 hyp
            · exact Or.inl hyp
          have hne1 : (J ∩ {p}ᶜ).Nonempty := ⟨q, hqJ, hqp⟩
          have hne2 : (J ∩ (breakPoints f \ {p})ᶜ).Nonempty := ⟨p, hpJ, fun h => h.2 rfl⟩
          obtain ⟨y, hyJ, hyp, hy2⟩ := hJc.isPreconnected _ _ isClosed_singleton.isOpen_compl
            hcl.isOpen_compl hcov hne1 hne2
          exact hy2 ⟨hJbp hyJ, hyp⟩
        rw [hJeq]
        have hpbp : p ∈ breakPoints f := hJbp hpJ
        rw [← hθ_range] at hpbp
        obtain ⟨i, rfl⟩ := hpbp
        refine ⟨i, Set.singleton_subset_iff.2 ⟨θExt i.1, ⟨le_rfl, (hθExt_lt i.1).le⟩, ?_⟩⟩
        simp [θExt, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]
    -- Now {J | Maximal Good J} = Set.range K!
    have hmax_eq : {J | Maximal Good J} = Set.range K := by
      ext J
      constructor
      · intro hJ
        obtain ⟨i, hJK⟩ := hGood_sub J hJ.1
        exact ⟨i, (le_antisymm hJK (hJ.2 (hK_good i) hJK)).symm⟩
      · rintro ⟨i, rfl⟩
        refine ⟨hK_good i, fun J' hJ' hKJ => ?_⟩
        obtain ⟨j, hJ'K⟩ := hGood_sub J' hJ'
        have hij : i = j := by
          by_contra hne
          -- Pick midpoint of U i
          let mid := direction ((θExt i.1 + θExt (i.1 + 1)) / 2)
          have hmidU : mid ∈ U i :=
            ⟨(θExt i.1 + θExt (i.1 + 1)) / 2, ⟨by linarith [hθExt_lt i.1], by linarith [hθExt_lt i.1]⟩, rfl⟩
          have hmidK : mid ∈ K i :=
            ⟨(θExt i.1 + θExt (i.1 + 1)) / 2, ⟨by linarith [hθExt_lt i.1], by linarith [hθExt_lt i.1]⟩, rfl⟩
          exact Disjoint.notMem_of_mem_left (hU_disj i j hne) hmidU (hJ'K (hKJ hmidK))
        subst hij
        exact hJ'K
    have hK_inj : Function.Injective K := by
      intro i j hij
      by_contra hne
      let mid := direction ((θExt i.1 + θExt (i.1 + 1)) / 2)
      have hmidU : mid ∈ U i :=
        ⟨(θExt i.1 + θExt (i.1 + 1)) / 2, ⟨by linarith [hθExt_lt i.1], by linarith [hθExt_lt i.1]⟩, rfl⟩
      have hmidK : mid ∈ K i :=
        ⟨(θExt i.1 + θExt (i.1 + 1)) / 2, ⟨by linarith [hθExt_lt i.1], by linarith [hθExt_lt i.1]⟩, rfl⟩
      exact Disjoint.notMem_of_mem_left (hU_disj i j hne) hmidU (hij ▸ hmidK)
    rw [sectors, ← hk_def, hmax_eq, Set.ncard_range_of_injective hK_inj, Nat.card_fin]
    omega

end PlanarReluRobustTiedSectorSaturation
