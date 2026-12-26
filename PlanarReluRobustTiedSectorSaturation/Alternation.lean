/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.Circle
public import PlanarReluRobustTiedSectorSaturation.Marks

/-!
# First-layer alternation lemma (Section 2)

Proves Proposition 2.4 of the written proof: for any canonical first layer with `n ≥ 1`, strictly
increasing slopes `t` and signs `s i ∈ {1, -1}`, an alternating vector `v : Fin n → ℝ` exists if
and only if `n` is even and `E(s) ≥ 3` (`Qualifies hn s`). Also proves Lemma 2.3 (kink signs),
so when an alternating vector exists there is one with nonzero, strictly alternating entries and
`v 0 < 0`, and the last sentence of Proposition 2.4: there is one with vanishing odd part.
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped BigOperators

/-- A vector `v : Fin n → ℝ` is alternating for `(t, s)` if `v · h₁(r_k)` strictly changes sign
between consecutive rays `r_k` and `r_{k+1}` for all `k`. -/
def Alternating {n : ℕ} (hn : 0 < n) (t s : Fin n → ℝ) (v : Fin n → ℝ) : Prop :=
  ∀ k : ℕ, (∑ i, v i * firstLayer t s (ray hn t k) i) *
    (∑ i, v i * firstLayer t s (ray hn t (k + 1)) i) < 0

/-- Functional `φ(z) = v · h₁(z)`. -/
def phiFun {n : ℕ} (t s v : Fin n → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ i, v i * firstLayer t s z i

/-- Odd linear part `B(z) = ∑ i, v_i s_i (z.2 - t_i z.1)`. -/
def oddPart {n : ℕ} (t s v : Fin n → ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin n, (v i * s i) • (LinearMap.snd ℝ ℝ ℝ - t i • LinearMap.fst ℝ ℝ ℝ)

/-- Even piecewise-linear part `A(z) = ∑ i, v_i |z.2 - t_i z.1|`. -/
def evenPart {n : ℕ} (t v : Fin n → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ i, v i * |z.2 - t i * z.1|

theorem alternating_iff_exists_eta {n : ℕ} (hn : 0 < n) (t s v : Fin n → ℝ) :
    Alternating hn t s v ↔
      ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ ∀ k : ℕ, 0 < η * (-1 : ℝ) ^ k * phiFun t s v (ray hn t k) := by
  constructor
  · intro halt
    have h0ne : phiFun t s v (ray hn t 0) ≠ 0 := by
      have h0 := halt 0
      intro hc; rw [show ∑ i, v i * firstLayer t s (ray hn t 0) i = 0 from hc, zero_mul] at h0
      linarith
    let η : ℝ := if 0 < phiFun t s v (ray hn t 0) then 1 else -1
    refine ⟨η, by dsimp [η]; split_ifs <;> simp, fun k => ?_⟩
    induction k with
    | zero =>
      dsimp [η]
      split_ifs with hpos
      · simpa using hpos
      · have hneg : phiFun t s v (ray hn t 0) < 0 := lt_of_le_of_ne (not_lt.1 hpos) h0ne
        simpa using neg_pos.2 hneg
    | succ k ih =>
      have hk := halt k
      change phiFun t s v (ray hn t k) * phiFun t s v (ray hn t (k + 1)) < 0 at hk
      have hprod : (η * (-1 : ℝ) ^ k * phiFun t s v (ray hn t k)) *
          (η * (-1 : ℝ) ^ (k + 1) * phiFun t s v (ray hn t (k + 1))) =
          -(η ^ 2 * ((-1 : ℝ) ^ k) ^ 2 *
            (phiFun t s v (ray hn t k) * phiFun t s v (ray hn t (k + 1)))) := by
        rw [pow_succ]; ring
      have hη2 : η ^ 2 = 1 := by dsimp [η]; split_ifs <;> norm_num
      have hpow2 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hpos : 0 < (η * (-1 : ℝ) ^ k * phiFun t s v (ray hn t k)) *
          (η * (-1 : ℝ) ^ (k + 1) * phiFun t s v (ray hn t (k + 1))) := by
        rw [hprod, hη2, hpow2]; linarith
      nlinarith
  · rintro ⟨η, hη, hpos⟩ k
    have h1 := hpos k
    have h2 := hpos (k + 1)
    have hη2 : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
    have hpow2 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hprod : (η * (-1 : ℝ) ^ k * phiFun t s v (ray hn t k)) *
        (η * (-1 : ℝ) ^ (k + 1) * phiFun t s v (ray hn t (k + 1))) =
        -(η ^ 2 * ((-1 : ℝ) ^ k) ^ 2 *
          (phiFun t s v (ray hn t k) * phiFun t s v (ray hn t (k + 1)))) := by
      rw [pow_succ]; ring
    have hp := mul_pos h1 h2
    rw [hprod, hη2, hpow2] at hp
    change phiFun t s v (ray hn t k) * phiFun t s v (ray hn t (k + 1)) < 0
    linarith

/-- `(2.1)`: `φ(z) - φ(-z) = B(z)` and `φ(z) + φ(-z) = A(z)`. -/
theorem phi_sub_and_add {n : ℕ} (t s v : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) (z : ℝ × ℝ) :
    phiFun t s v z - phiFun t s v (-z) = oddPart t s v z ∧
    phiFun t s v z + phiFun t s v (-z) = evenPart t v z := by
  have h1 : ∀ x : ℝ, max 0 x - max 0 (-x) = x := fun x => by
    rcases le_total 0 x with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have h2 : ∀ x : ℝ, max 0 x + max 0 (-x) = |x| := fun x => by
    rcases le_total 0 x with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonpos h]; ring
  constructor
  · simp only [phiFun, oddPart, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.snd_apply, LinearMap.fst_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib, firstLayer]
    refine Finset.sum_congr rfl fun i _ => ?_
    have harg : s i * ((-z).2 - t i * (-z).1) = -(s i * (z.2 - t i * z.1)) := by
      change s i * (-z.2 - t i * -z.1) = -(s i * (z.2 - t i * z.1)); ring
    rw [harg, ← mul_sub, h1]; ring
  · simp only [phiFun, evenPart, ← Finset.sum_add_distrib, firstLayer]
    refine Finset.sum_congr rfl fun i _ => ?_
    have harg : s i * ((-z).2 - t i * (-z).1) = -(s i * (z.2 - t i * z.1)) := by
      change s i * (-z.2 - t i * -z.1) = -(s i * (z.2 - t i * z.1)); ring
    have habs : |s i| = 1 := by rcases hs i with h | h <;> simp [h]
    rw [harg, ← mul_add, h2, abs_mul, habs, one_mul]

theorem evenPart_neg {n : ℕ} (t v : Fin n → ℝ) (z : ℝ × ℝ) :
    evenPart t v (-z) = evenPart t v z := by
  simp only [evenPart]
  refine Finset.sum_congr rfl fun i _ => ?_
  have harg : (-z).2 - t i * (-z).1 = -(z.2 - t i * z.1) := by
    change -z.2 - t i * -z.1 = -(z.2 - t i * z.1); ring
  rw [harg, abs_neg]

theorem evenPart_ray_add_n {n : ℕ} (hn : 0 < n) (t v : Fin n → ℝ) (k : ℕ) :
    evenPart t v (ray hn t (k + n)) = evenPart t v (ray hn t k) := by
  rw [ray_add_n, evenPart_neg]

/-- Sign of `L_i = det2 (ray i) ·` on the cone `C_k` between `ray k` and `ray (k + 1)`. -/
noncomputable def coneSign {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (k : ℕ) (i : Fin n) : ℝ :=
  if 0 < det2 (ray hn t i.1) (ray hn t k) + det2 (ray hn t i.1) (ray hn t (k + 1)) then 1 else -1

/-- The linear form `A_k` agreeing with `A` on `C_k`. -/
noncomputable def AForm {n : ℕ} (hn : 0 < n) (t v : Fin n → ℝ) (k : ℕ) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin n, (v i * coneSign hn t k i) • det2RightLM (ray hn t i.1)

/-- The linear form `U_k` agreeing with `φ` on `C_k`. -/
noncomputable def UForm {n : ℕ} (hn : 0 < n) (t s v : Fin n → ℝ) (k : ℕ) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin n, (if 0 < s i * coneSign hn t k i then (v i * s i) • det2RightLM (ray hn t i.1) else 0)

/-- The signs in (1.3). -/
theorem coneSign_spec {n : ℕ} (hn : 2 ≤ n) {t : Fin n → ℝ} (ht : StrictMono t) (k : ℕ) (i : Fin n) :
    0 ≤ coneSign (by omega) t k i * det2 (ray (by omega) t i.1) (ray (by omega) t k) ∧
    0 ≤ coneSign (by omega) t k i * det2 (ray (by omega) t i.1) (ray (by omega) t (k + 1)) := by
  have hn0 : 0 < n := by omega
  let a := det2 (ray hn0 t i.1) (ray hn0 t k)
  let b := det2 (ray hn0 t i.1) (ray hn0 t (k + 1))
  -- First show a * b ≥ 0 and (a ≠ 0 ∨ b ≠ 0)
  have hab_nonneg : 0 ≤ a * b := by
    have hmod_r : ∀ m, ray hn0 t (m % (2 * n)) = ray hn0 t m := by
      intro m
      have hdiv := Nat.div_add_mod m (2 * n)
      have : ∀ q r, ray hn0 t (r + 2 * n * q) = ray hn0 t r := by
        intro q r; induction q with
        | zero => simp
        | succ q ih =>
          rw [show r + 2 * n * (q + 1) = (r + 2 * n * q) + 2 * n by ring, ray_add_two_n, ih]
      conv_rhs => rw [← hdiv, add_comm]
      exact (this (m / (2 * n)) (m % (2 * n))).symm
    let j := k % (2 * n)
    have ha : a = det2 (ray hn0 t i.1) (ray hn0 t j) := by dsimp [a]; rw [hmod_r]
    have hb : b = det2 (ray hn0 t i.1) (ray hn0 t (j + 1)) := by
      dsimp [b]; rw [← hmod_r (k + 1), ← hmod_r (j + 1)]; congr 2; simp [j, Nat.add_mod]
    rw [ha, hb]
    have hjlt : j < 2 * n := Nat.mod_lt k (by omega)
    by_cases h1 : j = i.1
    · rw [h1, det2_self, zero_mul]
    · by_cases h2 : j = i.1 + n
      · rw [h2, ray_add_n, det2_neg_right, det2_self, neg_zero, zero_mul]
      · by_cases h3 : j + 1 = i.1
        · rw [h3, det2_self, mul_zero]
        · by_cases h4 : j + 1 = i.1 + n
          · rw [h4, ray_add_n, det2_neg_right, det2_self, neg_zero, mul_zero]
          · by_cases h5 : j + 1 = i.1 + 2 * n
            · rw [h5, ray_add_two_n, det2_self, mul_zero]
            · by_cases hlt1 : i.1 < j ∧ j + 1 < i.1 + n
              · exact mul_nonneg (det2_ray_pos hn0 ht hlt1.1 (by omega)).le
                  (det2_ray_pos hn0 ht (by omega) hlt1.2).le
              · by_cases hlt2 : i.1 + n < j ∧ j + 1 < i.1 + 2 * n
                · have ha' : det2 (ray hn0 t i.1) (ray hn0 t j) < 0 := by
                    have := det2_ray_pos hn0 ht (j := i.1 + n) (k := j) hlt2.1 (by omega)
                    rw [ray_add_n, det2_neg_left] at this; linarith
                  have hb' : det2 (ray hn0 t i.1) (ray hn0 t (j + 1)) < 0 := by
                    have := det2_ray_pos hn0 ht (j := i.1 + n) (k := j + 1) (by omega) (by omega)
                    rw [ray_add_n, det2_neg_left] at this; linarith
                  exact mul_nonneg_of_nonpos_of_nonpos ha'.le hb'.le
                · have hj_lt_i : j + 1 < i.1 := by omega
                  have ha' : det2 (ray hn0 t i.1) (ray hn0 t j) < 0 := by
                    have := det2_ray_pos hn0 ht (j := j) (k := i.1) (by omega) (by omega)
                    rw [det2_antisymm] at this; linarith
                  have hb' : det2 (ray hn0 t i.1) (ray hn0 t (j + 1)) < 0 := by
                    have := det2_ray_pos hn0 ht (j := j + 1) (k := i.1) hj_lt_i (by omega)
                    rw [det2_antisymm] at this; linarith
                  exact mul_nonneg_of_nonpos_of_nonpos ha'.le hb'.le
  unfold coneSign
  split_ifs with hpos
  · constructor <;> [nlinarith; nlinarith]
  · constructor <;> [nlinarith; nlinarith]

theorem coneSign_add_n {n : ℕ} (hn : 2 ≤ n) {t : Fin n → ℝ} (ht : StrictMono t) (k : ℕ) (i : Fin n) :
    coneSign (by omega) t (k + n) i = -coneSign (by omega) t k i := by
  have hn0 : 0 < n := by omega
  have hsum_ne : det2 (ray hn0 t i.1) (ray hn0 t k) + det2 (ray hn0 t i.1) (ray hn0 t (k + 1)) ≠ 0 := by
    have hsp := coneSign_spec hn ht k i
    intro h0
    have ha : det2 (ray hn0 t i.1) (ray hn0 t k) = 0 := by
      rcases eq_or_ne (coneSign hn0 t k i) 1 with h1 | h1
      · rw [h1, one_mul] at hsp; linarith
      · have hm1 : coneSign hn0 t k i = -1 := by
          unfold coneSign at h1 ⊢
          split_ifs at h1 ⊢
          · exact absurd rfl h1
          · rfl
        rw [hm1] at hsp; linarith
    have hb : det2 (ray hn0 t i.1) (ray hn0 t (k + 1)) = 0 := by linarith
    -- Both det2 (ray i) (ray k) = 0 and det2 (ray i) (ray (k+1)) = 0 contradicts det2 (ray k) (ray (k+1)) > 0!
    have hpos : 0 < det2 (ray hn0 t k) (ray hn0 t (k + 1)) := det2_ray_pos hn0 ht (by omega) (by omega)
    have h1 := cramer_id (ray hn0 t k) (ray hn0 t i.1) (ray hn0 t (k + 1))
    have hka : det2 (ray hn0 t k) (ray hn0 t i.1) = 0 := by
      rw [det2_antisymm, ha, neg_zero]
    rw [hka, hb, zero_smul, zero_smul, add_zero] at h1
    have h0' : ray hn0 t i.1 = 0 := (smul_eq_zero.1 h1).resolve_left hpos.ne'
    exact ray_ne_zero hn0 t i.1 h0'
  unfold coneSign
  rw [show k + n + 1 = (k + 1) + n by omega, ray_add_n, ray_add_n, det2_neg_right, det2_neg_right]
  split_ifs with h1 h2
  · linarith
  · norm_num
  · rfl
  · exfalso; apply hsum_ne; linarith

theorem AForm_apply_ray {n : ℕ} (hn : 2 ≤ n) {t : Fin n → ℝ} (ht : StrictMono t)
    (v : Fin n → ℝ) (k : ℕ) :
    AForm (by omega) t v k (ray (by omega) t k) = evenPart t v (ray (by omega) t k) ∧
    AForm (by omega) t v k (ray (by omega) t (k + 1)) = evenPart t v (ray (by omega) t (k + 1)) := by
  have hn0 : 0 < n := by omega
  have hcs_abs : ∀ i, |coneSign hn0 t k i| = 1 := fun i => by unfold coneSign; split_ifs <;> norm_num
  constructor
  · simp only [AForm, evenPart, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, det2RightLM, LinearMap.coe_mk, AddHom.coe_mk, sub_slope_eq_det2_ray hn0 t]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnn := (coneSign_spec hn ht k i).1
    have h1 : |det2 (ray hn0 t i.1) (ray hn0 t k)| =
        coneSign hn0 t k i * det2 (ray hn0 t i.1) (ray hn0 t k) := by
      rw [← abs_of_nonneg hnn, abs_mul, hcs_abs, one_mul]
    rw [h1]; ring
  · simp only [AForm, evenPart, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, det2RightLM, LinearMap.coe_mk, AddHom.coe_mk, sub_slope_eq_det2_ray hn0 t]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnn := (coneSign_spec hn ht k i).2
    have h1 : |det2 (ray hn0 t i.1) (ray hn0 t (k + 1))| =
        coneSign hn0 t k i * det2 (ray hn0 t i.1) (ray hn0 t (k + 1)) := by
      rw [← abs_of_nonneg hnn, abs_mul, hcs_abs, one_mul]
    rw [h1]; ring

theorem UForm_apply_ray {n : ℕ} (hn : 2 ≤ n) {t s : Fin n → ℝ} (ht : StrictMono t)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (v : Fin n → ℝ) (k : ℕ) :
    UForm (by omega) t s v k (ray (by omega) t k) = phiFun t s v (ray (by omega) t k) ∧
    UForm (by omega) t s v k (ray (by omega) t (k + 1)) = phiFun t s v (ray (by omega) t (k + 1)) := by
  have hn0 : 0 < n := by omega
  have hcheck : ∀ z (hnn : ∀ i, 0 ≤ coneSign hn0 t k i * det2 (ray hn0 t i.1) z),
      UForm hn0 t s v k z = phiFun t s v z := by
    intro z hnn
    simp only [UForm, phiFun, firstLayer, LinearMap.coe_sum, Finset.sum_apply,
      sub_slope_eq_det2_ray hn0 t]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsi : s i = 1 ∨ s i = -1 := hs i
    have hci : coneSign hn0 t k i = 1 ∨ coneSign hn0 t k i = -1 := by
      unfold coneSign; split_ifs <;> simp
    have hni := hnn i
    split_ifs with hpos
    · simp only [LinearMap.smul_apply, smul_eq_mul, det2RightLM, LinearMap.coe_mk, AddHom.coe_mk]
      have hge : 0 ≤ s i * det2 (ray hn0 t i.1) z := by
        rcases hsi with h1 | h1 <;> rcases hci with h2 | h2 <;> simp_all <;> linarith
      rw [max_eq_right hge]; ring
    · simp only [LinearMap.zero_apply]
      have hle : s i * det2 (ray hn0 t i.1) z ≤ 0 := by
        rcases hsi with h1 | h1 <;> rcases hci with h2 | h2 <;> simp_all <;> linarith
      rw [max_eq_left hle, mul_zero]
  exact ⟨hcheck _ fun i => (coneSign_spec hn ht k i).1,
         hcheck _ fun i => (coneSign_spec hn ht k i).2⟩

theorem AForm_add_n {n : ℕ} (hn : 2 ≤ n) {t : Fin n → ℝ} (ht : StrictMono t) (v : Fin n → ℝ)
    (k : ℕ) : AForm (by omega) t v (k + n) = -AForm (by omega) t v k := by
  refine LinearMap.ext fun z => ?_
  simp only [AForm, LinearMap.neg_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, coneSign_add_n hn ht, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- The formula (2.3). -/
theorem AForm_eq_linOfValues {n : ℕ} (hn : 2 ≤ n) {t : Fin n → ℝ} (ht : StrictMono t)
    (v : Fin n → ℝ) (k : ℕ) :
    AForm (by omega) t v k =
      linOfValues (ray (by omega) t k) (ray (by omega) t (k + 1))
        (evenPart t v (ray (by omega) t k)) (evenPart t v (ray (by omega) t (k + 1))) := by
  have hn0 : 0 < n := by omega
  have hdet : det2 (ray hn0 t k) (ray hn0 t (k + 1)) ≠ 0 :=
    (det2_ray_pos hn0 ht (by omega) (by omega)).ne'
  have happ := AForm_apply_ray hn ht v k
  exact linearMap_eq_of_det2_ne_zero hdet
    (by rw [happ.1, linOfValues_left hdet])
    (by rw [happ.2, linOfValues_right hdet])

/-- The step behind (2.2): from one cone to the next only one of the forms changes sign. -/
theorem coneSign_succ_diff {n : ℕ} (hn : 2 ≤ n) {t : Fin n → ℝ} (ht : StrictMono t)
    (k : ℕ) (i : Fin n) :
    coneSign (by omega) t (k + 1) i - coneSign (by omega) t k i =
      if i.1 = (k + 1) % n then 2 * (-1 : ℝ) ^ ((k + 1) / n) else 0 := by
  have hn0 : 0 < n := by omega
  by_cases hi : i.1 = (k + 1) % n
  · simp only [hi, ↓reduceIte]
    have hray_eq : ray hn0 t (k + 1) = (-1 : ℝ) ^ ((k + 1) / n) • ray hn0 t i.1 := by
      simp [ray, hi]
    have hzero : det2 (ray hn0 t i.1) (ray hn0 t (k + 1)) = 0 := by
      rw [hray_eq, det2_smul_right, det2_self, mul_zero]
    have hprev : det2 (ray hn0 t i.1) (ray hn0 t k) =
        -((-1 : ℝ) ^ ((k + 1) / n)) * det2 (ray hn0 t k) (ray hn0 t (k + 1)) := by
      have h1 : det2 (ray hn0 t k) (ray hn0 t (k + 1)) =
          (-1 : ℝ) ^ ((k + 1) / n) * det2 (ray hn0 t k) (ray hn0 t i.1) := by
        rw [hray_eq, det2_smul_right]
      have hpow2 : ((-1 : ℝ) ^ ((k + 1) / n)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc det2 (ray hn0 t i.1) (ray hn0 t k)
          = -det2 (ray hn0 t k) (ray hn0 t i.1) := det2_antisymm _ _
        _ = -(((-1 : ℝ) ^ ((k + 1) / n)) ^ 2 * det2 (ray hn0 t k) (ray hn0 t i.1)) := by
            rw [hpow2, one_mul]
        _ = -((-1 : ℝ) ^ ((k + 1) / n)) *
              ((-1 : ℝ) ^ ((k + 1) / n) * det2 (ray hn0 t k) (ray hn0 t i.1)) := by ring
        _ = -((-1 : ℝ) ^ ((k + 1) / n)) * det2 (ray hn0 t k) (ray hn0 t (k + 1)) := by rw [← h1]
    have hnext : det2 (ray hn0 t i.1) (ray hn0 t (k + 2)) =
        (-1 : ℝ) ^ ((k + 1) / n) * det2 (ray hn0 t (k + 1)) (ray hn0 t (k + 2)) := by
      have h1 : det2 (ray hn0 t (k + 1)) (ray hn0 t (k + 2)) =
          (-1 : ℝ) ^ ((k + 1) / n) * det2 (ray hn0 t i.1) (ray hn0 t (k + 2)) := by
        rw [hray_eq, det2_smul_left]
      have hpow2 : ((-1 : ℝ) ^ ((k + 1) / n)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc det2 (ray hn0 t i.1) (ray hn0 t (k + 2))
          = ((-1 : ℝ) ^ ((k + 1) / n)) ^ 2 * det2 (ray hn0 t i.1) (ray hn0 t (k + 2)) := by
            rw [hpow2, one_mul]
        _ = (-1 : ℝ) ^ ((k + 1) / n) *
              ((-1 : ℝ) ^ ((k + 1) / n) * det2 (ray hn0 t i.1) (ray hn0 t (k + 2))) := by ring
        _ = (-1 : ℝ) ^ ((k + 1) / n) * det2 (ray hn0 t (k + 1)) (ray hn0 t (k + 2)) := by rw [← h1]
    have hp1 : 0 < det2 (ray hn0 t k) (ray hn0 t (k + 1)) := det2_ray_pos hn0 ht (by omega) (by omega)
    have hp2 : 0 < det2 (ray hn0 t (k + 1)) (ray hn0 t (k + 2)) := det2_ray_pos hn0 ht (by omega) (by omega)
    unfold coneSign
    rw [hzero, add_zero, zero_add, hprev, hnext]
    rcases Nat.even_or_odd ((k + 1) / n) with he | ho
    · rw [he.neg_one_pow]
      split_ifs <;> linarith
    · rw [ho.neg_one_pow]
      split_ifs <;> linarith
  · simp only [hi, ↓reduceIte]
    -- det2 (ray i) (ray (k+1)) ≠ 0, so it determines both coneSign k i and coneSign (k+1) i!
    have hne : det2 (ray hn0 t i.1) (ray hn0 t (k + 1)) ≠ 0 := by
      unfold ray
      rw [det2_smul_left, det2_smul_right]
      refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
      simp only [det2, one_mul, mul_one, Nat.mod_eq_of_lt i.2]
      exact sub_ne_zero.2 fun h => hi (congrArg Fin.val (ht.injective h.symm))
    have h1 := (coneSign_spec hn ht k i).2
    have h2 := (coneSign_spec hn ht (k + 1) i).1
    have hcs1 : coneSign hn0 t k i = 1 ∨ coneSign hn0 t k i = -1 := by unfold coneSign; split_ifs <;> simp
    have hcs2 : coneSign hn0 t (k + 1) i = 1 ∨ coneSign hn0 t (k + 1) i = -1 := by
      unfold coneSign; split_ifs <;> simp
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : coneSign hn0 t k i = -1 := by rcases hcs1 with h | h <;> [nlinarith; exact h]
      have : coneSign hn0 t (k + 1) i = -1 := by rcases hcs2 with h | h <;> [nlinarith; exact h]
      linarith
    · have : coneSign hn0 t k i = 1 := by rcases hcs1 with h | h <;> [exact h; nlinarith]
      have : coneSign hn0 t (k + 1) i = 1 := by rcases hcs2 with h | h <;> [exact h; nlinarith]
      linarith

theorem AForm_succ_sub {n : ℕ} (hn : 2 ≤ n) {t : Fin n → ℝ} (ht : StrictMono t)
    (v : Fin n → ℝ) (k : ℕ) :
    AForm (by omega) t v (k + 1) - AForm (by omega) t v k =
      (2 * v ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩) • det2RightLM (ray (by omega) t (k + 1)) := by
  have hn0 : 0 < n := by omega
  refine LinearMap.ext fun z => ?_
  simp only [AForm, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, ← Finset.sum_sub_distrib, det2RightLM, LinearMap.coe_mk, AddHom.coe_mk]
  have hrew : ∀ i : Fin n,
      v i * coneSign hn0 t (k + 1) i * det2 (ray hn0 t i.1) z -
        v i * coneSign hn0 t k i * det2 (ray hn0 t i.1) z =
      v i * (coneSign hn0 t (k + 1) i - coneSign hn0 t k i) * det2 (ray hn0 t i.1) z := fun _ => by ring
  simp_rw [hrew, coneSign_succ_diff hn ht k]
  let idx : Fin n := ⟨(k + 1) % n, Nat.mod_lt _ hn0⟩
  rw [Finset.sum_eq_single idx]
  · simp only [idx, ↓reduceIte]
    have hray : ray hn0 t (k + 1) = (-1 : ℝ) ^ ((k + 1) / n) • ray hn0 t idx.1 := by
      simp [ray, idx, Nat.div_eq_of_lt (Nat.mod_lt (k + 1) hn0),
        Nat.mod_eq_of_lt (Nat.mod_lt (k + 1) hn0)]
    rw [hray, det2_smul_left]; ring
  · intro i _ hi
    have hne : i.1 ≠ (k + 1) % n := fun h => hi (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ idx) h

theorem UForm_succ_sub {n : ℕ} (hn : 2 ≤ n) {t s : Fin n → ℝ} (ht : StrictMono t)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (v : Fin n → ℝ) (k : ℕ) :
    UForm (by omega) t s v (k + 1) - UForm (by omega) t s v k =
      v ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ • det2RightLM (ray (by omega) t (k + 1)) := by
  have hn0 : 0 < n := by omega
  refine LinearMap.ext fun z => ?_
  simp only [UForm, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, ← Finset.sum_sub_distrib, det2RightLM, LinearMap.coe_mk, AddHom.coe_mk]
  let idx : Fin n := ⟨(k + 1) % n, Nat.mod_lt _ hn0⟩
  change _ = v idx * det2 (ray hn0 t (k + 1)) z
  rw [Finset.sum_eq_single idx]
  · have hdiff := coneSign_succ_diff hn ht k idx
    simp only [idx, ↓reduceIte] at hdiff
    have hsi := hs idx
    have hcs1 : coneSign hn0 t k idx = 1 ∨ coneSign hn0 t k idx = -1 := by unfold coneSign; split_ifs <;> simp
    have hcs2 : coneSign hn0 t (k + 1) idx = 1 ∨ coneSign hn0 t (k + 1) idx = -1 := by
      unfold coneSign; split_ifs <;> simp
    have hray : ray hn0 t (k + 1) = (-1 : ℝ) ^ ((k + 1) / n) • ray hn0 t idx.1 := by
      simp [ray, idx, Nat.div_eq_of_lt (Nat.mod_lt (k + 1) hn0),
        Nat.mod_eq_of_lt (Nat.mod_lt (k + 1) hn0)]
    rw [hray, det2_smul_left]
    rcases Nat.even_or_odd ((k + 1) / n) with he | ho
    · rw [he.neg_one_pow] at hdiff ⊢
      have hc2 : coneSign hn0 t (k + 1) idx = 1 := by rcases hcs1 with h | h <;> rcases hcs2 with h' | h' <;> linarith
      have hc1 : coneSign hn0 t k idx = -1 := by linarith
      rw [hc1, hc2]; rcases hsi with h | h <;> simp [h] <;> norm_num
    · rw [ho.neg_one_pow] at hdiff ⊢
      have hc2 : coneSign hn0 t (k + 1) idx = -1 := by rcases hcs1 with h | h <;> rcases hcs2 with h' | h' <;> linarith
      have hc1 : coneSign hn0 t k idx = 1 := by linarith
      rw [hc1, hc2]; rcases hsi with h | h <;> simp [h] <;> norm_num
  · intro i _ hi
    have hdiff := coneSign_succ_diff hn ht k i
    have hne : i.1 ≠ (k + 1) % n := fun h => hi (Fin.ext h)
    simp only [hne, ↓reduceIte] at hdiff
    have heq : coneSign hn0 t (k + 1) i = coneSign hn0 t k i := by linarith
    rw [heq, sub_self]
  · intro h; exact absurd (Finset.mem_univ idx) h

/-- Lemma 2.1 (Mark Identity). -/
theorem mark_identity {n : ℕ} (hn : 2 ≤ n) {t s : Fin n → ℝ} (ht : StrictMono t)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (v : Fin n → ℝ) :
    oddPart t s v = ∑ k ∈ marks (by omega) s, signExt (by omega) s k • AForm (by omega) t v k := by
  classical
  have hn0 : 0 < n := by omega
  -- Telescope ∑_{k=0}^{n-1} s_{k+1} (A_{k+1} - A_k) = 2 * B
  have hsum1 : ∑ k ∈ Finset.range n,
      signExt hn0 s (k + 1) • (AForm hn0 t v (k + 1) - AForm hn0 t v k) = (2 : ℝ) • oddPart t s v := by
    have hterm : ∀ k ∈ Finset.range n,
        signExt hn0 s (k + 1) • (AForm hn0 t v (k + 1) - AForm hn0 t v k) =
        (2 * v ⟨(k + 1) % n, Nat.mod_lt _ hn0⟩ * s ⟨(k + 1) % n, Nat.mod_lt _ hn0⟩) •
          det2RightLM (ray hn0 t ((k + 1) % n)) := by
      intro k _
      rw [AForm_succ_sub hn ht v k, smul_smul]
      have hray : ray hn0 t (k + 1) = (-1 : ℝ) ^ ((k + 1) / n) • ray hn0 t ((k + 1) % n) := by
        simp [ray, Nat.div_eq_of_lt (Nat.mod_lt (k + 1) hn0),
          Nat.mod_eq_of_lt (Nat.mod_lt (k + 1) hn0)]
      refine LinearMap.ext fun z => ?_
      simp only [LinearMap.smul_apply, smul_eq_mul, det2RightLM, LinearMap.coe_mk, AddHom.coe_mk,
        signExt, hray, det2_smul_left]
      have hpow2 : ((-1 : ℝ) ^ ((k + 1) / n)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc _ = ((-1 : ℝ) ^ ((k + 1) / n)) ^ 2 *
            (2 * v ⟨(k + 1) % n, Nat.mod_lt _ hn0⟩ * s ⟨(k + 1) % n, Nat.mod_lt _ hn0⟩ *
              det2 (ray hn0 t ((k + 1) % n)) z) := by ring
        _ = _ := by rw [hpow2, one_mul]
    rw [Finset.sum_congr rfl hterm]
    -- Reindex k ↦ (k + 1) % n is a bijection from range n to Fin n
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, oddPart,
      LinearMap.sub_apply, LinearMap.snd_apply, LinearMap.fst_apply, det2RightLM,
      LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => (⟨(k + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb heq
      have ha' := Finset.mem_range.1 ha
      have hb' := Finset.mem_range.1 hb
      have h1 : (a + 1) % n = (b + 1) % n := congrArg Fin.val heq
      by_cases ha1 : a + 1 = n <;> by_cases hb1 : b + 1 = n
      · omega
      · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    · intro i _
      by_cases hi : i.1 = 0
      · exact ⟨n - 1, Finset.mem_range.2 (by omega),
          Fin.ext (by change (n - 1 + 1) % n = i.1; rw [show n - 1 + 1 = n by omega, Nat.mod_self, hi])⟩
      · exact ⟨i.1 - 1, Finset.mem_range.2 (by omega),
          Fin.ext (by change (i.1 - 1 + 1) % n = i.1; rw [show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2])⟩
    · intro k _
      rw [← sub_slope_eq_det2_ray hn0 t ⟨(k + 1) % n, Nat.mod_lt _ hn0⟩ z]
      ring
  -- On the other hand, shift index in ∑_{k=0}^{n-1} s_{k+1} A_{k+1} - ∑_{k=0}^{n-1} s_{k+1} A_k
  have hsum2 : ∑ k ∈ Finset.range n,
      signExt hn0 s (k + 1) • (AForm hn0 t v (k + 1) - AForm hn0 t v k) =
      ∑ k ∈ Finset.range n, (signExt hn0 s k - signExt hn0 s (k + 1)) • AForm hn0 t v k := by
    have hshift : ∑ k ∈ Finset.range n, signExt hn0 s (k + 1) • AForm hn0 t v (k + 1) =
        ∑ k ∈ Finset.range n, signExt hn0 s k • AForm hn0 t v k := by
      have h1 := Finset.sum_range_succ (fun k => signExt hn0 s k • AForm hn0 t v k) n
      have h2 := Finset.sum_range_succ' (fun k => signExt hn0 s k • AForm hn0 t v k) n
      have hper : signExt hn0 s n • AForm hn0 t v n = signExt hn0 s 0 • AForm hn0 t v 0 := by
        have hs' : signExt hn0 s n = -signExt hn0 s 0 := by simpa using signExt_add_n hn0 s 0
        have hA' : AForm hn0 t v n = -AForm hn0 t v 0 := by simpa using AForm_add_n hn ht v 0
        rw [hs', hA', smul_neg, neg_smul, neg_neg]
      rw [hper] at h1
      exact add_right_cancel (h2.symm.trans h1)
    calc ∑ k ∈ Finset.range n, signExt hn0 s (k + 1) • (AForm hn0 t v (k + 1) - AForm hn0 t v k)
        = ∑ k ∈ Finset.range n,
            (signExt hn0 s (k + 1) • AForm hn0 t v (k + 1) -
              signExt hn0 s (k + 1) • AForm hn0 t v k) :=
          Finset.sum_congr rfl fun k _ => smul_sub _ _ _
      _ = (∑ k ∈ Finset.range n, signExt hn0 s (k + 1) • AForm hn0 t v (k + 1)) -
            (∑ k ∈ Finset.range n, signExt hn0 s (k + 1) • AForm hn0 t v k) :=
          Finset.sum_sub_distrib _ _
      _ = (∑ k ∈ Finset.range n, signExt hn0 s k • AForm hn0 t v k) -
            (∑ k ∈ Finset.range n, signExt hn0 s (k + 1) • AForm hn0 t v k) := by rw [hshift]
      _ = ∑ k ∈ Finset.range n,
            (signExt hn0 s k • AForm hn0 t v k - signExt hn0 s (k + 1) • AForm hn0 t v k) :=
          (Finset.sum_sub_distrib _ _).symm
      _ = ∑ k ∈ Finset.range n, (signExt hn0 s k - signExt hn0 s (k + 1)) • AForm hn0 t v k :=
          Finset.sum_congr rfl fun k _ => LinearMap.ext fun z => by
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  have hsum3 : ∑ k ∈ Finset.range n, (signExt hn0 s k - signExt hn0 s (k + 1)) • AForm hn0 t v k =
      (2 : ℝ) • ∑ k ∈ marks hn0 s, signExt hn0 s k • AForm hn0 t v k := by
    rw [Finset.smul_sum, marks, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hm : Mark hn0 s k
    · simp only [hm, ↓reduceIte]
      rw [signExt_succ_of_mark hn0 s hs hm, sub_neg_eq_add, ← two_mul, mul_smul]
    · simp only [hm, ↓reduceIte, signExt_succ_of_not_mark hn0 s hm, sub_self, zero_smul, smul_zero]
  have h2eq : (2 : ℝ) • oddPart t s v =
      (2 : ℝ) • ∑ k ∈ marks hn0 s, signExt hn0 s k • AForm hn0 t v k := by
    rw [← hsum1, hsum2, hsum3]
  exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h2eq

/-- Lemma 2.2 (Interpolation). -/
theorem exists_evenPart_eq {n : ℕ} (hn : 2 ≤ n) {t : Fin n → ℝ} (ht : StrictMono t)
    (α : ℕ → ℝ) (hper : ∀ k, α (k + n) = α k) :
    ∃ v : Fin n → ℝ, ∀ k, evenPart t v (ray (by omega) t k) = α k := by
  have hn0 : 0 < n := by omega
  let Atilde : ℕ → (ℝ × ℝ) →ₗ[ℝ] ℝ := fun k =>
    linOfValues (ray hn0 t k) (ray hn0 t (k + 1)) (α k) (α (k + 1))
  have hdet : ∀ k, det2 (ray hn0 t k) (ray hn0 t (k + 1)) ≠ 0 := fun k =>
    (det2_ray_pos hn0 ht (by omega) (by omega)).ne'
  have hAtilde_add_n : ∀ k, Atilde (k + n) = -Atilde k := fun k => by
    refine linearMap_eq_of_det2_ne_zero (hdet k) ?_ ?_
    · have h1 : Atilde (k + n) (ray hn0 t (k + n)) = α k := by
        simp only [Atilde, linOfValues_left (hdet (k + n)), hper k]
      rw [ray_add_n, map_neg] at h1
      simp only [LinearMap.neg_apply, Atilde, linOfValues_left (hdet k)]
      linarith
    · have h1 : Atilde (k + n) (ray hn0 t (k + n + 1)) = α (k + 1) := by
        dsimp only [Atilde]
        rw [linOfValues_right (hdet (k + n)), show k + n + 1 = (k + 1) + n by omega, hper]
      rw [show k + n + 1 = (k + 1) + n by omega, ray_add_n, map_neg] at h1
      simp only [LinearMap.neg_apply, Atilde, linOfValues_right (hdet k)]
      linarith
  -- For each k, Atilde (k + 1) - Atilde k vanishes at ray (k + 1), hence = c_k • det2RightLM (ray (k + 1))
  have hdiff_prop : ∀ k, ∃ c : ℝ,
      Atilde (k + 1) - Atilde k = c • det2RightLM (ray hn0 t (k + 1)) := by
    intro k
    let D := Atilde (k + 1) - Atilde k
    let c := D (ray hn0 t (k + 2)) / det2 (ray hn0 t (k + 1)) (ray hn0 t (k + 2))
    refine ⟨c, linearMap_eq_of_det2_ne_zero (hdet (k + 1)) ?_ ?_⟩
    · simp only [LinearMap.sub_apply, Atilde, linOfValues_left (hdet (k + 1)),
        linOfValues_right (hdet k), sub_self, LinearMap.smul_apply, smul_eq_mul,
        det2RightLM, LinearMap.coe_mk, AddHom.coe_mk, det2_self, mul_zero]
    · simp only [LinearMap.smul_apply, smul_eq_mul, det2RightLM, LinearMap.coe_mk, AddHom.coe_mk,
        c, D, show k + 1 + 1 = k + 2 by omega]
      exact (div_mul_cancel₀ _
        (show det2 (ray hn0 t (k + 1)) (ray hn0 t (k + 2)) ≠ 0 from hdet (k + 1))).symm
  choose c hc using hdiff_prop
  -- Show c (k + n) = c k
  have hc_per : ∀ k, c (k + n) = c k := by
    intro k
    have h1 := hc (k + n)
    rw [show k + n + 1 = (k + 1) + n by omega, hAtilde_add_n (k + 1), hAtilde_add_n k,
      ray_add_n] at h1
    have h2 : (-Atilde (k + 1) - -Atilde k) = -(Atilde (k + 1) - Atilde k) :=
      LinearMap.ext fun z => by simp; ring
    have h3 : det2RightLM (-ray hn0 t (k + 1)) = -det2RightLM (ray hn0 t (k + 1)) :=
      LinearMap.ext fun z => by simp [det2RightLM, det2_neg_left]
    rw [h2, h3, hc k, smul_neg, neg_inj] at h1
    have hval := congrArg (fun f : (ℝ × ℝ) →ₗ[ℝ] ℝ => f (ray hn0 t (k + 2))) h1
    simp only [LinearMap.smul_apply, smul_eq_mul, det2RightLM,
      LinearMap.coe_mk, AddHom.coe_mk] at hval
    have hne : det2 (ray hn0 t (k + 1)) (ray hn0 t (k + 2)) ≠ 0 := hdet (k + 1)
    exact (mul_right_cancel₀ hne hval).symm
  -- Define v i := c (i.1 + n - 1) / 2 so that 2 * v ((k + 1) % n) = c k!
  let v : Fin n → ℝ := fun i => c (i.1 + n - 1) / 2
  have hv_eq : ∀ k, 2 * v ⟨(k + 1) % n, Nat.mod_lt _ hn0⟩ = c k := by
    intro k
    dsimp [v]
    have hmod_c : ∀ m, c (m % n) = c m := by
      intro m
      have hdiv := Nat.div_add_mod m n
      have hstep : ∀ q r, c (r + n * q) = c r := by
        intro q r; induction q with
        | zero => simp
        | succ q ih => rw [show r + n * (q + 1) = (r + n * q) + n by ring, hc_per, ih]
      conv_rhs => rw [← hdiv, add_comm]
      exact (hstep (m / n) (m % n)).symm
    have h1 : ((k + 1) % n + n - 1) % n = k % n := by
      have hlt : k % n < n := Nat.mod_lt k hn0
      by_cases hlast : k % n = n - 1
      · have hmod1 : (k + 1) % n = 0 := by
          rw [Nat.add_mod, hlast, Nat.mod_eq_of_lt (by omega : 1 < n),
            show n - 1 + 1 = n by omega, Nat.mod_self]
        rw [hmod1, zero_add, hlast, Nat.mod_eq_of_lt (by omega)]
      · have hmod1 : (k + 1) % n = k % n + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, show k % n + 1 + n - 1 = k % n + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [← hmod_c, h1, hmod_c]; ring
  -- Now AForm k - Atilde k is independent of k
  have hconst : ∀ k, AForm hn0 t v k - Atilde k = AForm hn0 t v 0 - Atilde 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 : AForm hn0 t v (k + 1) - AForm hn0 t v k = Atilde (k + 1) - Atilde k := by
        rw [AForm_succ_sub hn ht v k, hc k, hv_eq k]
      refine LinearMap.ext fun z => ?_
      have hz1 := congrArg (fun f : (ℝ × ℝ) →ₗ[ℝ] ℝ => f z) h1
      have hz2 := congrArg (fun f : (ℝ × ℝ) →ₗ[ℝ] ℝ => f z) ih
      simp only [LinearMap.sub_apply] at hz1 hz2 ⊢
      linarith
  have hzero : AForm hn0 t v 0 - Atilde 0 = 0 := by
    have h1 := hconst n
    have hAn : AForm hn0 t v n = -AForm hn0 t v 0 := by simpa using AForm_add_n hn ht v 0
    have hAtn : Atilde n = -Atilde 0 := by simpa using hAtilde_add_n 0
    rw [hAn, hAtn] at h1
    refine LinearMap.ext fun z => ?_
    have hz := congrArg (fun f : (ℝ × ℝ) →ₗ[ℝ] ℝ => f z) h1
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.zero_apply] at hz ⊢
    linarith
  refine ⟨v, fun k => ?_⟩
  have heq : AForm hn0 t v k = Atilde k := sub_eq_zero.1 ((hconst k).trans hzero)
  rw [← (AForm_apply_ray hn ht v k).1, heq]
  exact linOfValues_left (hdet k) (α k) (α (k + 1))

/-- Lemma 2.3 (Kink Signs). -/
theorem kink_signs {n : ℕ} (hn : 3 ≤ n) {t s : Fin n → ℝ} (ht : StrictMono t)
    (hs : ∀ i, s i = 1 ∨ s i = -1) {v : Fin n → ℝ} (halt : Alternating (by omega) t s v) :
    ∀ k : ℕ, v ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ * phiFun t s v (ray (by omega) t (k + 1)) < 0 := by
  have hn0 : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  intro k
  have h12 : 0 < det2 (ray hn0 t k) (ray hn0 t (k + 1)) := det2_ray_pos hn0 ht (by omega) (by omega)
  have h23 : 0 < det2 (ray hn0 t (k + 1)) (ray hn0 t (k + 2)) := det2_ray_pos hn0 ht (by omega) (by omega)
  have h13 : 0 < det2 (ray hn0 t k) (ray hn0 t (k + 2)) := det2_ray_pos hn0 ht (by omega) (by omega)
  -- Apply UForm k to Cramer's identity: [r_k, r_{k+2}] r_{k+1} = [r_{k+1}, r_{k+2}] r_k + [r_k, r_{k+1}] r_{k+2}
  have hcr := congrArg (UForm hn0 t s v k) (cramer_id (ray hn0 t k) (ray hn0 t (k + 1)) (ray hn0 t (k + 2)))
  simp only [map_add, map_smul, smul_eq_mul] at hcr
  have hUk1 := (UForm_apply_ray hn2 ht hs v k).1
  have hUk2 := (UForm_apply_ray hn2 ht hs v k).2
  have hUk3 := (UForm_apply_ray hn2 ht hs v (k + 1)).2
  have hjump := congrArg (fun f : (ℝ × ℝ) →ₗ[ℝ] ℝ => f (ray hn0 t (k + 2))) (UForm_succ_sub hn2 ht hs v k)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, det2RightLM,
    LinearMap.coe_mk, AddHom.coe_mk, hUk3] at hjump
  rw [hUk1, hUk2] at hcr
  -- From hcr and hjump: [r_k, r_{k+1}] * [r_{k+1}, r_{k+2}] * v_{k+1}
  --   = [r_k, r_{k+1}] * φ(r_{k+2}) + [r_{k+1}, r_{k+2}] * φ(r_k) - [r_k, r_{k+2}] * φ(r_{k+1})
  have hformula : det2 (ray hn0 t k) (ray hn0 t (k + 1)) *
      det2 (ray hn0 t (k + 1)) (ray hn0 t (k + 2)) *
      v ⟨(k + 1) % n, Nat.mod_lt _ hn0⟩ =
      det2 (ray hn0 t k) (ray hn0 t (k + 1)) * phiFun t s v (ray hn0 t (k + 2)) +
      det2 (ray hn0 t (k + 1)) (ray hn0 t (k + 2)) * phiFun t s v (ray hn0 t k) -
      det2 (ray hn0 t k) (ray hn0 t (k + 2)) * phiFun t s v (ray hn0 t (k + 1)) := by
    have : det2 (ray hn0 t k) (ray hn0 t (k + 1)) * UForm hn0 t s v k (ray hn0 t (k + 2)) =
        det2 (ray hn0 t k) (ray hn0 t (k + 2)) * phiFun t s v (ray hn0 t (k + 1)) -
        det2 (ray hn0 t (k + 1)) (ray hn0 t (k + 2)) * phiFun t s v (ray hn0 t k) := by linarith
    have : det2 (ray hn0 t k) (ray hn0 t (k + 1)) *
        (phiFun t s v (ray hn0 t (k + 2)) - UForm hn0 t s v k (ray hn0 t (k + 2))) =
        det2 (ray hn0 t k) (ray hn0 t (k + 1)) *
          (v ⟨(k + 1) % n, Nat.mod_lt _ hn0⟩ * det2 (ray hn0 t (k + 1)) (ray hn0 t (k + 2))) :=
      congrArg (det2 (ray hn0 t k) (ray hn0 t (k + 1)) * ·) hjump
    linarith
  have hk1 : phiFun t s v (ray hn0 t k) * phiFun t s v (ray hn0 t (k + 1)) < 0 := halt k
  have hk2 : phiFun t s v (ray hn0 t (k + 1)) * phiFun t s v (ray hn0 t (k + 2)) < 0 := halt (k + 1)
  have hprod_pos : 0 < det2 (ray hn0 t k) (ray hn0 t (k + 1)) *
      det2 (ray hn0 t (k + 1)) (ray hn0 t (k + 2)) := mul_pos h12 h23
  have hmul : (det2 (ray hn0 t k) (ray hn0 t (k + 1)) *
      det2 (ray hn0 t (k + 1)) (ray hn0 t (k + 2))) *
      (v ⟨(k + 1) % n, Nat.mod_lt _ hn0⟩ * phiFun t s v (ray hn0 t (k + 1))) < 0 := by
    have hrew : (det2 (ray hn0 t k) (ray hn0 t (k + 1)) *
        det2 (ray hn0 t (k + 1)) (ray hn0 t (k + 2))) *
        (v ⟨(k + 1) % n, Nat.mod_lt _ hn0⟩ * phiFun t s v (ray hn0 t (k + 1))) =
        det2 (ray hn0 t k) (ray hn0 t (k + 1)) *
          (phiFun t s v (ray hn0 t (k + 1)) * phiFun t s v (ray hn0 t (k + 2))) +
        det2 (ray hn0 t (k + 1)) (ray hn0 t (k + 2)) *
          (phiFun t s v (ray hn0 t k) * phiFun t s v (ray hn0 t (k + 1))) -
        det2 (ray hn0 t k) (ray hn0 t (k + 2)) * (phiFun t s v (ray hn0 t (k + 1))) ^ 2 := by
      calc _ = (det2 (ray hn0 t k) (ray hn0 t (k + 1)) *
            det2 (ray hn0 t (k + 1)) (ray hn0 t (k + 2)) *
            v ⟨(k + 1) % n, Nat.mod_lt _ hn0⟩) * phiFun t s v (ray hn0 t (k + 1)) := by ring
        _ = _ := by rw [hformula]; ring
    rw [hrew]
    have hsq : 0 ≤ (phiFun t s v (ray hn0 t (k + 1))) ^ 2 := sq_nonneg _
    nlinarith
  nlinarith

private theorem omega_step_count {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) [DecidablePred fun j => ¬ Mark hn s j] (k m : ℕ) :
    signExt hn s (k + m) * (-1 : ℝ) ^ (k + m) =
      (-1 : ℝ) ^ ((Finset.Ico k (k + m)).filter fun j => ¬ Mark hn s j).card *
        (signExt hn s k * (-1 : ℝ) ^ k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Ico k (k + m + 1) = insert (k + m) (Finset.Ico k (k + m)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : k + m ∉ Finset.Ico k (k + m) := by simp
    rw [show k + (m + 1) = k + m + 1 by omega, hsplit, Finset.filter_insert]
    by_cases hm : Mark hn s (k + m)
    · simp only [hm, not_true_eq_false, ↓reduceIte]
      rw [signExt_succ_of_mark hn s hs hm, pow_succ]
      calc -(signExt hn s (k + m)) * ((-1 : ℝ) ^ (k + m) * -1)
          = signExt hn s (k + m) * (-1 : ℝ) ^ (k + m) := by ring
        _ = _ := ih
    · simp only [hm, not_false_eq_true, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [hnotmem]),
        signExt_succ_of_not_mark hn s hm, pow_succ, pow_succ]
      calc signExt hn s (k + m) * ((-1 : ℝ) ^ (k + m) * -1)
          = -(signExt hn s (k + m) * (-1 : ℝ) ^ (k + m)) := by ring
        _ = -((-1 : ℝ) ^ ((Finset.Ico k (k + m)).filter fun j => ¬ Mark hn s j).card *
              (signExt hn s k * (-1 : ℝ) ^ k)) := by rw [ih]
        _ = _ := by ring

private theorem exists_alternating_imp_qualifies {n : ℕ} (hn3 : 3 ≤ n) {t s : Fin n → ℝ}
    (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1) {v : Fin n → ℝ}
    (halt : Alternating (by omega) t s v) : Qualifies (by omega) s := by
  classical
  have hn : 0 < n := by omega
  have hn2' : 2 ≤ n := by omega
  let ω : ℕ → ℝ := fun k => signExt hn s k * (-1 : ℝ) ^ k
  have hω_step_count : ∀ k m, ω (k + m) =
      (-1 : ℝ) ^ ((Finset.Ico k (k + m)).filter fun j => ¬ Mark hn s j).card * ω k :=
    fun k m => omega_step_count hn s hs k m
  obtain ⟨η, hη, hpos⟩ := (alternating_iff_exists_eta hn t s v).1 halt
  -- Case 1: n cannot be odd
  have hn_even : Even n := by
    by_contra hodd_n
    have hodd : Odd n := Nat.not_even_iff_odd.1 hodd_n
    have hB : ∀ k, 0 < η * (-1 : ℝ) ^ k * oddPart t s v (ray hn t k) := by
      intro k
      have hsub := (phi_sub_and_add t s v hs (ray hn t k)).1
      rw [← ray_add_n] at hsub
      have h1 := hpos k
      have h2 := hpos (k + n)
      rw [pow_add, hodd.neg_one_pow] at h2
      rw [← hsub]; nlinarith
    have hB0 := hB 0
    have hB1 := hB 1
    have hB2 := hB 2
    have h12 : 0 < det2 (ray hn t 0) (ray hn t 1) := det2_ray_pos hn ht (by omega) (by omega)
    have h23 : 0 < det2 (ray hn t 1) (ray hn t 2) := det2_ray_pos hn ht (by omega) (by omega)
    have h13 : 0 < det2 (ray hn t 0) (ray hn t 2) := det2_ray_pos hn ht (by omega) (by omega)
    have hcr := congrArg (oddPart t s v) (cramer_id (ray hn t 0) (ray hn t 1) (ray hn t 2))
    simp only [map_add, map_smul, smul_eq_mul] at hcr
    simp only [pow_zero, mul_one, pow_one, mul_neg, neg_mul] at hB0 hB1 hB2
    norm_num at hB2
    rcases hη with rfl | rfl <;> nlinarith
  refine ⟨hn_even, ?_⟩
  -- Case 2: n even, cannot have E(s) < 3 (so E(s) = 1)
  by_contra hlt3
  have hE1 : evenGaps hn s = 1 := (marks_and_gaps n hn s hs).2.2.2.1 hn_even |>.2 hlt3
  let β : ℕ → ℝ := fun k => η * (-1 : ℝ) ^ k * evenPart t v (ray hn t k)
  have hβ_pos : ∀ k, 0 < β k := by
    intro k
    have hadd := (phi_sub_and_add t s v hs (ray hn t k)).2
    rw [← ray_add_n] at hadd
    have h1 := hpos k
    have h2 := hpos (k + n)
    rw [pow_add, hn_even.neg_one_pow, mul_one] at h2
    dsimp [β]; rw [← hadd]; nlinarith
  have hB_lt_β : ∀ k, |oddPart t s v (ray hn t k)| < β k := by
    intro k
    have h1 := (phi_sub_and_add t s v hs (ray hn t k)).1
    have h2 := (phi_sub_and_add t s v hs (ray hn t k)).2
    rw [← ray_add_n] at h1 h2
    have hp1 := hpos k
    have hp2 := hpos (k + n)
    rw [pow_add, hn_even.neg_one_pow, mul_one] at hp2
    dsimp [β]
    rw [← h1, ← h2]
    have hsgn : η * (-1 : ℝ) ^ k = 1 ∨ η * (-1 : ℝ) ^ k = -1 := by
      rcases hη with rfl | rfl <;> rcases Nat.even_or_odd k with he | ho
      · left; rw [he.neg_one_pow]; norm_num
      · right; rw [ho.neg_one_pow]; norm_num
      · right; rw [he.neg_one_pow]; norm_num
      · left; rw [ho.neg_one_pow]; norm_num
    rw [abs_lt]
    rcases hsgn with hsgn | hsgn <;> rw [hsgn] at hp1 hp2 ⊢ <;> constructor <;> linarith
  -- Find the unique mark k₀ ∈ marks with even gap d = nextGap k₀ ≥ 2
  have hEcard : ((marks hn s).filter fun k => Even (nextGap hn s hs k)).card = 1 := by
    rw [← hE1, evenGaps_eq_card_filter hn s hs]
    congr 1; ext k; simp
  obtain ⟨k₀, hk₀eq⟩ := Finset.card_eq_one.1 hEcard
  have hk₀mem : k₀ ∈ (marks hn s).filter fun k => Even (nextGap hn s hs k) := by
    rw [hk₀eq]; exact Finset.mem_singleton_self k₀
  have hk₀mark : k₀ ∈ marks hn s := (Finset.mem_filter.1 hk₀mem).1
  have hd_even : Even (nextGap hn s hs k₀) := (Finset.mem_filter.1 hk₀mem).2
  let d := nextGap hn s hs k₀
  have hd_ge2 : 2 ≤ d := by
    have hp := (nextGap_isGap hn s hs k₀).1
    obtain ⟨r, hr⟩ := hd_even; omega
  let k₁ := k₀ + d
  let rep : ℕ → ℕ := fun k =>
    if k₁ % n ≤ k then k + (k₁ / n) * n else k + (k₁ / n + 1) * n
  have hrep_mod : ∀ k ∈ marks hn s, rep k % n = k := by
    intro k hk
    have hkn := ((mem_marks_iff hn s).1 hk).1
    dsimp [rep]; split_ifs <;> rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hkn]
  have hrep_range : ∀ k ∈ marks hn s, k₁ ≤ rep k ∧ rep k ≤ k₁ + n - d := by
    intro k hk
    have hkn := ((mem_marks_iff hn s).1 hk).1
    have hdiv : (k₁ / n) * n + k₁ % n = k₁ := by rw [mul_comm]; exact Nat.div_add_mod k₁ n
    have hmod_lt : k₁ % n < n := Nat.mod_lt k₁ hn
    have hlo : k₁ ≤ rep k := by
      dsimp [rep]; split_ifs with h
      · omega
      · rw [add_mul, one_mul]; omega
    have hlt_n : rep k < k₁ + n := by
      dsimp [rep]; split_ifs with h
      · omega
      · rw [add_mul, one_mul]; omega
    refine ⟨hlo, ?_⟩
    by_contra hgt
    push Not at hgt
    have hgap := nextGap_isGap hn s hs k₀
    have he1 : 0 < rep k - (k₀ + n) := by omega
    have he2 : rep k - (k₀ + n) < d := by omega
    have hm_rep : Mark hn s (rep k) := (mark_congr_mod hn s (by rw [hrep_mod k hk, Nat.mod_eq_of_lt hkn])).2
      ((mem_marks_iff hn s).1 hk).2
    have hm_shift : Mark hn s (k₀ + (rep k - (k₀ + n))) := by
      rw [← mark_add_n hn s, show k₀ + (rep k - (k₀ + n)) + n = rep k by omega]
      exact hm_rep
    exact hgap.2.2 _ he1 he2 hm_shift
  -- Show every mark k ∈ marks has ω (rep k) = ω k₁!
  have hω_const : ∀ k ∈ marks hn s, ω (rep k) = ω k₁ := by
    intro k hk
    have hlo := (hrep_range k hk).1
    have hhi := (hrep_range k hk).2
    have hwalk : ∀ m, k₁ ≤ m → m ≤ k₁ + n - d → Mark hn s m → ω m = ω k₁ := by
      intro m hm1 hm2 hmm
      induction hdiff : m - k₁ using Nat.strong_induction_on generalizing m with
      | _ len ih =>
        by_cases heq : m = k₁
        · rw [heq]
        · have hex : ∃ p, k₁ ≤ p ∧ p < m ∧ Mark hn s p :=
            ⟨k₁, le_rfl, by omega, (nextGap_isGap hn s hs k₀).2.1⟩
          let S := (Finset.Ico k₁ m).filter (Mark hn s)
          have hSne : S.Nonempty := by
            obtain ⟨p, hp1, hp2, hpm⟩ := hex
            exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hp1, hp2⟩, hpm⟩⟩
          let p := S.max' hSne
          have hpS := Finset.max'_mem S hSne
          have hp_lo : k₁ ≤ p := (Finset.mem_Ico.1 (Finset.mem_filter.1 hpS).1).1
          have hp_lt : p < m := (Finset.mem_Ico.1 (Finset.mem_filter.1 hpS).1).2
          have hp_mark : Mark hn s p := (Finset.mem_filter.1 hpS).2
          have hp_gap : IsGap hn s p (m - p) := by
            refine ⟨by omega, by rwa [Nat.add_sub_cancel' hp_lt.le], fun e he1 he2 hmpe => ?_⟩
            have hmem : p + e ∈ S :=
              Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, hmpe⟩
            have hle := Finset.le_max' S (p + e) hmem
            omega
          have hp_mod_mem : p % n ∈ marks hn s :=
            (mem_marks_iff hn s).2 ⟨Nat.mod_lt p hn, (mark_mod hn s p).2 hp_mark⟩
          have hp_ne_k0 : p % n ≠ k₀ := by
            intro heq0
            have hlt_k0 : k₀ < n := ((mem_marks_iff hn s).1 hk₀mark).1
            have hdiv := Nat.div_add_mod p n
            have hq_lt2 : p / n < 2 := by
              by_contra hge
              have hle : 2 * n ≤ n * (p / n) := by
                rw [mul_comm 2 n]; exact Nat.mul_le_mul_left n (Nat.not_lt.1 hge)
              omega
            have hq : p / n = 0 ∨ p / n = 1 := by
              generalize p / n = q at hq_lt2 ⊢; omega
            rcases hq with h0 | h1
            · rw [h0, mul_zero, zero_add, heq0] at hdiv; omega
            · rw [h1, mul_one, heq0] at hdiv; omega
          have hgap_odd : Odd (m - p) := by
            have hg_eq : nextGap hn s hs (p % n) = m - p := by
              have hgap_mod : IsGap hn s (p % n) (m - p) := by
                refine ⟨hp_gap.1, ?_, fun e he1 he2 hm' => ?_⟩
                · have hmod : (p % n + (m - p)) % n = (p + (m - p)) % n := by
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  exact (mark_congr_mod hn s hmod).2 hp_gap.2.1
                · have hmod : (p % n + e) % n = (p + e) % n := by
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  exact hp_gap.2.2 e he1 he2 ((mark_congr_mod hn s hmod).1 hm')
              exact ((isGap_iff_eq_nextGap hn s hs (p % n) (m - p)).1 hgap_mod).symm
            by_contra hnotodd
            have heven : Even (nextGap hn s hs (p % n)) := by
              rw [hg_eq]; exact Nat.not_odd_iff_even.1 hnotodd
            have hmemE : p % n ∈ (marks hn s).filter fun j => Even (nextGap hn s hs j) :=
              Finset.mem_filter.2 ⟨hp_mod_mem, heven⟩
            rw [hk₀eq] at hmemE
            exact hp_ne_k0 (Finset.mem_singleton.1 hmemE)
          have hunm_eq : (Finset.Ico p m).filter (fun j => ¬ Mark hn s j) = Finset.Ico (p + 1) m := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_Ico]
            constructor
            · rintro ⟨⟨hj1, hj2⟩, hnm⟩
              have : j ≠ p := fun h => hnm (h ▸ hp_mark)
              omega
            · rintro ⟨hj1, hj2⟩
              refine ⟨⟨by omega, hj2⟩, ?_⟩
              have := hp_gap.2.2 (j - p) (by omega) (by omega)
              rwa [Nat.add_sub_cancel' (by omega)] at this
          have hω_pm : ω m = ω p := by
            have hst := hω_step_count p (m - p)
            rw [Nat.add_sub_cancel' hp_lt.le, hunm_eq, Nat.card_Ico] at hst
            have heven_cnt : Even (m - (p + 1)) := by obtain ⟨r, hr⟩ := hgap_odd; exact ⟨r, by omega⟩
            rw [heven_cnt.neg_one_pow, one_mul] at hst
            exact hst
          rw [hω_pm]
          exact ih (p - k₁) (by omega) p hp_lo (by omega) hp_mark rfl
    have hkn := ((mem_marks_iff hn s).1 hk).1
    have hm_rep : Mark hn s (rep k) :=
      (mark_congr_mod hn s (by rw [hrep_mod k hk, Nat.mod_eq_of_lt hkn])).2 ((mem_marks_iff hn s).1 hk).2
    exact hwalk (rep k) hlo hhi hm_rep
  -- Evaluate mark_identity at ray k₁, shifting each summand from k to rep k!
  have hmi := congrArg (fun f : (ℝ × ℝ) →ₗ[ℝ] ℝ => f (ray hn t k₁)) (mark_identity hn2' ht hs v)
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hmi
  have hterm_eq : ∀ k ∈ marks hn s,
      signExt hn s k * AForm hn t v k (ray hn t k₁) =
      signExt hn s (rep k) * AForm hn t v (rep k) (ray hn t k₁) := by
    intro k hk
    have hper_sA : ∀ q m, signExt hn s (m + q * n) * AForm hn t v (m + q * n) (ray hn t k₁) =
        signExt hn s m * AForm hn t v m (ray hn t k₁) := by
      intro q m; induction q with
      | zero => simp
      | succ q ih =>
        rw [show m + (q + 1) * n = (m + q * n) + n by ring, signExt_add_n, AForm_add_n hn2' ht]
        simp only [LinearMap.neg_apply, neg_mul, mul_neg, neg_neg, ih]
    dsimp [rep]; split_ifs <;> exact (hper_sA _ k).symm
  rw [Finset.sum_congr rfl hterm_eq] at hmi
  -- Multiply by η * ω k₁: every term is nonnegative, and the k₁%n term equals β k₁!
  have hη2 : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hωk1_sq : (ω k₁) ^ 2 = 1 := by
    dsimp [ω]; rw [mul_pow]
    have h1 : (signExt hn s k₁) ^ 2 = 1 := by rcases signExt_eq_one_or_neg_one hn s hs k₁ with h | h <;> simp [h]
    have h2 : ((-1 : ℝ) ^ k₁) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h1, h2, mul_one]
  have hterm_val : ∀ k ∈ marks hn s,
      η * ω k₁ * (signExt hn s (rep k) * AForm hn t v (rep k) (ray hn t k₁)) =
      (β (rep k) * det2 (ray hn t k₁) (ray hn t (rep k + 1)) +
        β (rep k + 1) * det2 (ray hn t k₁) (ray hn t (rep k))) /
      det2 (ray hn t (rep k)) (ray hn t (rep k + 1)) := by
    intro k hk
    rw [AForm_eq_linOfValues hn2' ht v (rep k), linOfValues_apply]
    have hωr : ω (rep k) = ω k₁ := hω_const k hk
    have hpow2 : ((-1 : ℝ) ^ (rep k)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h1 : evenPart t v (ray hn t (rep k)) = η * (-1 : ℝ) ^ (rep k) * β (rep k) := by
      dsimp [β]
      calc evenPart t v (ray hn t (rep k))
          = η ^ 2 * ((-1 : ℝ) ^ (rep k)) ^ 2 * evenPart t v (ray hn t (rep k)) := by
            rw [hη2, hpow2, one_mul, one_mul]
        _ = _ := by ring
    have h2 : evenPart t v (ray hn t (rep k + 1)) = -η * (-1 : ℝ) ^ (rep k) * β (rep k + 1) := by
      dsimp [β]; rw [pow_succ]
      calc evenPart t v (ray hn t (rep k + 1))
          = η ^ 2 * ((-1 : ℝ) ^ (rep k)) ^ 2 * evenPart t v (ray hn t (rep k + 1)) := by
            rw [hη2, hpow2, one_mul, one_mul]
        _ = _ := by ring
    have hs1 : η * ω k₁ * signExt hn s (rep k) * (η * (-1 : ℝ) ^ (rep k)) = 1 := by
      have : ω (rep k) = signExt hn s (rep k) * (-1 : ℝ) ^ (rep k) := rfl
      calc _ = η ^ 2 * (ω k₁ * ω (rep k)) := by rw [this]; ring
        _ = 1 * (ω k₁) ^ 2 := by rw [hη2, hωr]; ring
        _ = 1 := by rw [hωk1_sq, mul_one]
    have hs2 : η * ω k₁ * signExt hn s (rep k) * (-η * (-1 : ℝ) ^ (rep k)) = -1 := by linarith
    rw [h1, h2, det2_antisymm (ray hn t k₁) (ray hn t (rep k))]
    field_simp [(det2_ray_pos hn ht (by omega : rep k < rep k + 1) (by omega)).ne']
    calc _ = (η * ω k₁ * signExt hn s (rep k) * (η * (-1 : ℝ) ^ (rep k))) *
            (β (rep k) * det2 (ray hn t k₁) (ray hn t (rep k + 1))) +
          (η * ω k₁ * signExt hn s (rep k) * (-η * (-1 : ℝ) ^ (rep k))) *
            (β (rep k + 1) * -det2 (ray hn t k₁) (ray hn t (rep k))) := by ring
      _ = _ := by rw [hs1, hs2]; ring
  have hsum_ge : β k₁ ≤ η * ω k₁ * oddPart t s v (ray hn t k₁) := by
    rw [hmi, Finset.mul_sum, Finset.sum_congr rfl hterm_val]
    have hk1_mem : k₁ % n ∈ marks hn s :=
      (mem_marks_iff hn s).2 ⟨Nat.mod_lt k₁ hn, (mark_mod hn s k₁).2 (nextGap_isGap hn s hs k₀).2.1⟩
    have hrep_k1 : rep (k₁ % n) = k₁ := by
      dsimp [rep]; simp only [le_refl, ↓reduceIte]; rw [mul_comm, add_comm, Nat.div_add_mod]
    have hsingle : (β (rep (k₁ % n)) * det2 (ray hn t k₁) (ray hn t (rep (k₁ % n) + 1)) +
          β (rep (k₁ % n) + 1) * det2 (ray hn t k₁) (ray hn t (rep (k₁ % n)))) /
        det2 (ray hn t (rep (k₁ % n))) (ray hn t (rep (k₁ % n) + 1)) = β k₁ := by
      rw [hrep_k1, det2_self, mul_zero, add_zero]
      exact mul_div_cancel_right₀ _
        (det2_ray_pos hn ht (by omega : k₁ < k₁ + 1) (by omega)).ne'
    rw [← hsingle]
    refine Finset.single_le_sum (f := fun k =>
      (β (rep k) * det2 (ray hn t k₁) (ray hn t (rep k + 1)) +
        β (rep k + 1) * det2 (ray hn t k₁) (ray hn t (rep k))) /
      det2 (ray hn t (rep k)) (ray hn t (rep k + 1))) (fun k hk => ?_) hk1_mem
    have hr := hrep_range k hk
    have hden : 0 < det2 (ray hn t (rep k)) (ray hn t (rep k + 1)) :=
      det2_ray_pos hn ht (by omega) (by omega)
    have hd1 : 0 < det2 (ray hn t k₁) (ray hn t (rep k + 1)) :=
      det2_ray_pos hn ht (by omega) (by omega)
    have hd2 : 0 ≤ det2 (ray hn t k₁) (ray hn t (rep k)) := by
      rcases eq_or_lt_of_le hr.1 with heq | hlt
      · simp [heq, det2_self]
      · exact (det2_ray_pos hn ht hlt (by omega)).le
    exact div_nonneg (add_nonneg (mul_nonneg (hβ_pos _).le hd1.le) (mul_nonneg (hβ_pos _).le hd2))
      hden.le
  have habs_le : η * ω k₁ * oddPart t s v (ray hn t k₁) ≤ |oddPart t s v (ray hn t k₁)| := by
    have h1 : |η * ω k₁| = 1 := by
      rw [abs_mul]
      have ha : |η| = 1 := by rcases hη with rfl | rfl <;> norm_num
      have hb : |ω k₁| = 1 := by
        have := sq_eq_one_iff.1 hωk1_sq
        rcases this with h | h <;> simp [h]
      rw [ha, hb, mul_one]
    calc η * ω k₁ * oddPart t s v (ray hn t k₁) ≤ |η * ω k₁ * oddPart t s v (ray hn t k₁)| :=
          le_abs_self _
      _ = |η * ω k₁| * |oddPart t s v (ray hn t k₁)| := abs_mul _ _
      _ = |oddPart t s v (ray hn t k₁)| := by rw [h1, one_mul]
  linarith [hB_lt_β k₁]

private theorem qualifies_imp_exists_alternating {n : ℕ} (hn3 : 3 ≤ n) {t s : Fin n → ℝ}
    (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1) (hq : Qualifies (by omega) s) :
    ∃ v : Fin n → ℝ, Alternating (by omega) t s v ∧ oddPart t s v = 0 := by
  classical
  have hn : 0 < n := by omega
  have hn2' : 2 ≤ n := by omega
  obtain ⟨hn_even, hE3⟩ := hq
  let ω : ℕ → ℝ := fun k => signExt hn s k * (-1 : ℝ) ^ k
  have hω_step_count : ∀ k m, ω (k + m) =
      (-1 : ℝ) ^ ((Finset.Ico k (k + m)).filter fun j => ¬ Mark hn s j).card * ω k :=
    fun k m => omega_step_count hn s hs k m
  have hω_add_n : ∀ m, ω (m + n) = -ω m := fun m => by
    dsimp [ω]; rw [signExt_add_n, pow_add, hn_even.neg_one_pow]; ring
  -- Pick the three smallest marks a₁ < a₂ < a₃ in Em = {k ∈ marks | Even (nextGap k)}
  let Em := (marks hn s).filter fun k => Even (nextGap hn s hs k)
  have hEm_card : 3 ≤ Em.card := by
    have hEq : evenGaps hn s = Em.card := by
      rw [evenGaps_eq_card_filter hn s hs]
      congr 1; ext k; simp [Em]
    omega
  let emb : Fin Em.card ≃o Em := Em.orderIsoOfFin rfl
  let a₁ : ℕ := (emb ⟨0, by omega⟩).1
  let a₂ : ℕ := (emb ⟨1, by omega⟩).1
  let a₃ : ℕ := (emb ⟨2, by omega⟩).1
  have ha12 : a₁ < a₂ :=
    emb.strictMono (show (⟨0, by omega⟩ : Fin Em.card) < ⟨1, by omega⟩ from Fin.mk_lt_mk.2 (by omega))
  have ha23 : a₂ < a₃ :=
    emb.strictMono (show (⟨1, by omega⟩ : Fin Em.card) < ⟨2, by omega⟩ from Fin.mk_lt_mk.2 (by omega))
  have ha1_Em : a₁ ∈ Em := (emb ⟨0, by omega⟩).2
  have ha2_Em : a₂ ∈ Em := (emb ⟨1, by omega⟩).2
  have ha3_Em : a₃ ∈ Em := (emb ⟨2, by omega⟩).2
  have ha1_m := (Finset.mem_filter.1 ha1_Em).1
  have ha2_m := (Finset.mem_filter.1 ha2_Em).1
  have ha3_m := (Finset.mem_filter.1 ha3_Em).1
  have ha1_lt : a₁ < n := ((mem_marks_iff hn s).1 ha1_m).1
  have ha2_lt : a₂ < n := ((mem_marks_iff hn s).1 ha2_m).1
  have ha3_lt : a₃ < n := ((mem_marks_iff hn s).1 ha3_m).1
  let b₁ : ℕ := a₁ + nextGap hn s hs a₁
  let b₂ : ℕ := a₂ + nextGap hn s hs a₂
  let b₃ : ℕ := a₃ + nextGap hn s hs a₃
  have hg1 := nextGap_isGap hn s hs a₁
  have hg2 := nextGap_isGap hn s hs a₂
  have hg3 := nextGap_isGap hn s hs a₃
  have hb1_le : b₁ ≤ a₂ := by
    by_contra hgt; push Not at hgt
    exact hg1.2.2 (a₂ - a₁) (by omega) (by omega)
      (by rw [Nat.add_sub_cancel' ha12.le]; exact ((mem_marks_iff hn s).1 ha2_m).2)
  have hb2_le : b₂ ≤ a₃ := by
    by_contra hgt; push Not at hgt
    exact hg2.2.2 (a₃ - a₂) (by omega) (by omega)
      (by rw [Nat.add_sub_cancel' ha23.le]; exact ((mem_marks_iff hn s).1 ha3_m).2)
  have hb3_le : b₃ ≤ a₁ + n := by
    by_contra hgt; push Not at hgt
    exact hg3.2.2 (a₁ + n - a₃) (by omega) (by omega)
      (by rw [Nat.add_sub_cancel' (by omega), mark_add_n]; exact ((mem_marks_iff hn s).1 ha1_m).2)
  have hge2_1 : 2 ≤ nextGap hn s hs a₁ := by
    obtain ⟨r, hr⟩ := (Finset.mem_filter.1 ha1_Em).2; have := hg1.1; omega
  have hge2_2 : 2 ≤ nextGap hn s hs a₂ := by
    obtain ⟨r, hr⟩ := (Finset.mem_filter.1 ha2_Em).2; have := hg2.1; omega
  have hge2_3 : 2 ≤ nextGap hn s hs a₃ := by
    obtain ⟨r, hr⟩ := (Finset.mem_filter.1 ha3_Em).2; have := hg3.1; omega
  have hb_mark : Mark hn s b₁ ∧ Mark hn s b₂ ∧ Mark hn s b₃ := ⟨hg1.2.1, hg2.2.1, hg3.2.1⟩
  have hb_prev_unm : ¬ Mark hn s (b₁ - 1) ∧ ¬ Mark hn s (b₂ - 1) ∧ ¬ Mark hn s (b₃ - 1) := by
    refine ⟨?_, ?_, ?_⟩
    · have := hg1.2.2 (nextGap hn s hs a₁ - 1) (by omega) (by omega)
      rwa [show a₁ + (nextGap hn s hs a₁ - 1) = b₁ - 1 by omega] at this
    · have := hg2.2.2 (nextGap hn s hs a₂ - 1) (by omega) (by omega)
      rwa [show a₂ + (nextGap hn s hs a₂ - 1) = b₂ - 1 by omega] at this
    · have := hg3.2.2 (nextGap hn s hs a₃ - 1) (by omega) (by omega)
      rwa [show a₃ + (nextGap hn s hs a₃ - 1) = b₃ - 1 by omega] at this
  have hno_Em_1 : ∀ p, b₁ ≤ p → p < a₂ → p ∉ Em := by
    intro p hp1 hp2 hpEm
    let j := emb.symm ⟨p, hpEm⟩
    have hj_eq : (emb j).1 = p := congrArg Subtype.val (OrderIso.apply_symm_apply emb ⟨p, hpEm⟩)
    have h0j : (⟨0, by omega⟩ : Fin Em.card) < j :=
      emb.strictMono.lt_iff_lt.1 (show a₁ < (emb j).1 by rw [hj_eq]; omega)
    have hj1 : j < ⟨1, by omega⟩ :=
      emb.strictMono.lt_iff_lt.1 (show (emb j).1 < a₂ by rw [hj_eq]; exact hp2)
    have h0j' : 0 < j.1 := h0j
    have hj1' : j.1 < 1 := hj1
    omega
  have hno_Em_2 : ∀ p, b₂ ≤ p → p < a₃ → p ∉ Em := by
    intro p hp1 hp2 hpEm
    let j := emb.symm ⟨p, hpEm⟩
    have hj_eq : (emb j).1 = p := congrArg Subtype.val (OrderIso.apply_symm_apply emb ⟨p, hpEm⟩)
    have h1j : (⟨1, by omega⟩ : Fin Em.card) < j :=
      emb.strictMono.lt_iff_lt.1 (show a₂ < (emb j).1 by rw [hj_eq]; omega)
    have hj2 : j < ⟨2, by omega⟩ :=
      emb.strictMono.lt_iff_lt.1 (show (emb j).1 < a₃ by rw [hj_eq]; exact hp2)
    have h1j' : 1 < j.1 := h1j
    have hj2' : j.1 < 2 := hj2
    omega
  have hwalk_odd : ∀ u w, u ≤ w → w < n → Mark hn s u → Mark hn s w →
      (∀ p, u ≤ p → p < w → p ∉ Em) → ω w = ω u := by
    intro u w huw hwn hmu hmw hno
    induction hlen : w - u using Nat.strong_induction_on generalizing w with
    | _ len ih =>
      by_cases heq : w = u
      · rw [heq]
      · let S := (Finset.Ico u w).filter (Mark hn s)
        have hSne : S.Nonempty := ⟨u, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, by omega⟩, hmu⟩⟩
        let p := S.max' hSne
        have hpS := Finset.max'_mem S hSne
        have hp1 : u ≤ p := (Finset.mem_Ico.1 (Finset.mem_filter.1 hpS).1).1
        have hp2 : p < w := (Finset.mem_Ico.1 (Finset.mem_filter.1 hpS).1).2
        have hpm : Mark hn s p := (Finset.mem_filter.1 hpS).2
        have hpgap : IsGap hn s p (w - p) := by
          refine ⟨by omega, by rwa [Nat.add_sub_cancel' hp2.le], fun e he1 he2 hmpe => ?_⟩
          have := Finset.le_max' S (p + e)
            (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, hmpe⟩)
          omega
        have hodd : Odd (w - p) := by
          by_contra hne
          have hev : Even (nextGap hn s hs p) := by
            rw [← (isGap_iff_eq_nextGap hn s hs p (w - p)).1 hpgap]
            exact Nat.not_odd_iff_even.1 hne
          exact hno p hp1 hp2 (Finset.mem_filter.2 ⟨(mem_marks_iff hn s).2 ⟨by omega, hpm⟩, hev⟩)
        have hunm : (Finset.Ico p w).filter (fun j => ¬ Mark hn s j) = Finset.Ico (p + 1) w := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Ico]
          constructor
          · rintro ⟨⟨hj1, hj2⟩, hnm⟩; have : j ≠ p := fun h => hnm (h ▸ hpm); omega
          · rintro ⟨hj1, hj2⟩
            refine ⟨⟨by omega, hj2⟩, ?_⟩
            have := hpgap.2.2 (j - p) (by omega) (by omega)
            rwa [Nat.add_sub_cancel' (by omega)] at this
        have hstep := hω_step_count p (w - p)
        rw [Nat.add_sub_cancel' hp2.le, hunm, Nat.card_Ico] at hstep
        have hev_cnt : Even (w - (p + 1)) := by obtain ⟨r, hr⟩ := hodd; exact ⟨r, by omega⟩
        rw [hev_cnt.neg_one_pow, one_mul] at hstep
        rw [hstep]
        exact ih (p - u) (by omega) p hp1 (by omega) hpm (fun q hq1 hq2 => hno q hq1 (by omega)) rfl
  have hflip_even : ∀ a, a ∈ Em → ω (a + nextGap hn s hs a) = -ω a := by
    intro a haEm
    have hga := nextGap_isGap hn s hs a
    have ha_m := ((mem_marks_iff hn s).1 (Finset.mem_filter.1 haEm).1).2
    have ha_ev := (Finset.mem_filter.1 haEm).2
    have hunm : (Finset.Ico a (a + nextGap hn s hs a)).filter (fun j => ¬ Mark hn s j) =
        Finset.Ico (a + 1) (a + nextGap hn s hs a) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hj1, hj2⟩, hnm⟩; have : j ≠ a := fun h => hnm (h ▸ ha_m); omega
      · rintro ⟨hj1, hj2⟩
        refine ⟨⟨by omega, hj2⟩, ?_⟩
        have := hga.2.2 (j - a) (by omega) (by omega)
        rwa [Nat.add_sub_cancel' (by omega)] at this
    have hstep := hω_step_count a (nextGap hn s hs a)
    rw [hunm, Nat.card_Ico] at hstep
    have hodd_cnt : Odd (a + nextGap hn s hs a - (a + 1)) := by
      obtain ⟨r, hr⟩ := ha_ev; have := hga.1; exact ⟨r - 1, by omega⟩
    rw [hodd_cnt.neg_one_pow] at hstep
    linarith
  have hω_b2 : ω b₂ = -ω b₁ := by
    rw [hflip_even a₂ ha2_Em,
      hwalk_odd b₁ a₂ hb1_le ha2_lt hb_mark.1 ((mem_marks_iff hn s).1 ha2_m).2 hno_Em_1]
  have hω_b3 : ω b₃ = ω b₁ := by
    rw [hflip_even a₃ ha3_Em,
      hwalk_odd b₂ a₃ hb2_le ha3_lt hb_mark.2.1 ((mem_marks_iff hn s).1 ha3_m).2 hno_Em_2,
      hω_b2, neg_neg]
  let prevIdx : Fin n → ℕ := fun j => if j.1 = 0 then n - 1 else j.1 - 1
  let g : Fin n → ℝ × ℝ := fun j =>
    (if Mark hn s j.1 then
      (ω j.1 / det2 (ray hn t j.1) (ray hn t (j.1 + 1))) • ray hn t (j.1 + 1) else 0) +
    (if Mark hn s (prevIdx j) then
      (ω (prevIdx j) / det2 (ray hn t (prevIdx j)) (ray hn t (prevIdx j + 1))) •
        ray hn t (prevIdx j) else 0)
  let j₁ : Fin n := ⟨b₁ % n, Nat.mod_lt _ hn⟩
  let j₂ : Fin n := ⟨b₂ % n, Nat.mod_lt _ hn⟩
  let j₃ : Fin n := ⟨b₃ % n, Nat.mod_lt _ hn⟩
  have hj_eq : ∀ b, b ≤ a₁ + n → Mark hn s b → ¬ Mark hn s (b - 1) → 1 ≤ b →
      g ⟨b % n, Nat.mod_lt _ hn⟩ =
        (ω b / det2 (ray hn t b) (ray hn t (b + 1))) • ray hn t (b + 1) := by
    intro b hble hmb hnb hb1
    have hbm : Mark hn s (b % n) := (mark_mod hn s b).2 hmb
    have hprev_mod : prevIdx ⟨b % n, Nat.mod_lt _ hn⟩ % n = (b - 1) % n := by
      dsimp [prevIdx]
      have hm_lt : (b - 1) % n < n := Nat.mod_lt _ hn
      have hb_eq : b = (b - 1) + 1 := by omega
      by_cases hlast : (b - 1) % n = n - 1
      · have hbmod : b % n = 0 := by
          rw [hb_eq, Nat.add_mod, hlast, Nat.mod_eq_of_lt (by omega : 1 < n),
            show n - 1 + 1 = n by omega, Nat.mod_self]
        simp only [hbmod, ↓reduceIte, hlast, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      · have hbmod : b % n = (b - 1) % n + 1 := by
          conv_lhs => rw [hb_eq]
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)]
        simp only [hbmod, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.mod_eq_of_lt hm_lt]
    have hprev_unm : ¬ Mark hn s (prevIdx ⟨b % n, Nat.mod_lt _ hn⟩) := by
      rw [mark_congr_mod hn s hprev_mod]; exact hnb
    dsimp [g]
    simp only [hbm, hprev_unm, ↓reduceIte, add_zero]
    have hdiv := Nat.div_add_mod b n
    have hb_div_lt : b / n < 2 := by
      by_contra hge
      have hle : 2 * n ≤ n * (b / n) := by
        rw [mul_comm 2 n]; exact Nat.mul_le_mul_left n (Nat.not_lt.1 hge)
      omega
    have hb_div : b / n = 0 ∨ b / n = 1 := by
      generalize b / n = q at hb_div_lt ⊢; omega
    rcases hb_div with h0 | h1
    · rw [h0, mul_zero, zero_add] at hdiv
      simp [hdiv]
    · rw [h1, mul_one] at hdiv
      have hbe : b = b % n + n := by omega
      conv_rhs => rw [hbe, hω_add_n, show b % n + n + 1 = (b % n + 1) + n by omega,
        ray_add_n, ray_add_n, det2_neg_left, det2_neg_right, neg_neg, neg_div, smul_neg,
        neg_smul, neg_neg]
  have hg1_eq : g j₁ = (ω b₁ / det2 (ray hn t b₁) (ray hn t (b₁ + 1))) • ray hn t (b₁ + 1) :=
    hj_eq b₁ (by omega) hb_mark.1 hb_prev_unm.1 (by omega)
  have hg2_eq : g j₂ = (ω b₂ / det2 (ray hn t b₂) (ray hn t (b₂ + 1))) • ray hn t (b₂ + 1) :=
    hj_eq b₂ (by omega) hb_mark.2.1 hb_prev_unm.2.1 (by omega)
  have hg3_eq : g j₃ = (ω b₃ / det2 (ray hn t b₃) (ray hn t (b₃ + 1))) • ray hn t (b₃ + 1) :=
    hj_eq b₃ hb3_le hb_mark.2.2 hb_prev_unm.2.2 (by omega)
  have hlt12 : b₁ + 1 < b₂ + 1 := by omega
  have hlt23 : b₂ + 1 < b₃ + 1 := by omega
  have hlt31 : b₃ + 1 < b₁ + 1 + n := by omega
  have hmod_ne : ∀ {u w : ℕ}, u < w → w < u + n → u % n ≠ w % n := by
    intro u w huw hwu hmod
    have h1 := Nat.div_add_mod u n
    have h2 := Nat.div_add_mod w n
    have hq : u / n + 1 ≤ w / n := by
      by_contra hle
      have := Nat.mul_le_mul_left n (show w / n ≤ u / n by omega)
      omega
    have := Nat.mul_le_mul_left n hq
    rw [mul_add, mul_one] at this
    omega
  have hj_ne12 : j₁ ≠ j₂ := fun h => hmod_ne (by omega) (by omega) (congrArg Fin.val h)
  have hj_ne13 : j₁ ≠ j₃ := fun h => hmod_ne (by omega) (by omega) (congrArg Fin.val h)
  have hj_ne23 : j₂ ≠ j₃ := fun h => hmod_ne (by omega) (by omega) (congrArg Fin.val h)
  have hD1 : 0 < det2 (ray hn t b₁) (ray hn t (b₁ + 1)) := det2_ray_pos hn ht (by omega) (by omega)
  have hD2 : 0 < det2 (ray hn t b₂) (ray hn t (b₂ + 1)) := det2_ray_pos hn ht (by omega) (by omega)
  have hD3 : 0 < det2 (ray hn t b₃) (ray hn t (b₃ + 1)) := det2_ray_pos hn ht (by omega) (by omega)
  have hd12 : 0 < det2 (ray hn t (b₁ + 1)) (ray hn t (b₂ + 1)) := det2_ray_pos hn ht hlt12 (by omega)
  have hd23 : 0 < det2 (ray hn t (b₂ + 1)) (ray hn t (b₃ + 1)) := det2_ray_pos hn ht hlt23 (by omega)
  have hd13 : 0 < det2 (ray hn t (b₁ + 1)) (ray hn t (b₃ + 1)) := det2_ray_pos hn ht (by omega) hlt31
  have hω1_ne : ω b₁ ≠ 0 := by
    dsimp [ω]
    exact mul_ne_zero (signExt_ne_zero hn s hs b₁) (pow_ne_zero _ (by norm_num))
  -- Positive linear dependence (2.6): c1 • g j₁ + c2 • g j₂ + c3 • g j₃ = 0 with c1, c2, c3 > 0
  let c₁ : ℝ := det2 (ray hn t (b₂ + 1)) (ray hn t (b₃ + 1)) * det2 (ray hn t b₁) (ray hn t (b₁ + 1))
  let c₂ : ℝ := det2 (ray hn t (b₁ + 1)) (ray hn t (b₃ + 1)) * det2 (ray hn t b₂) (ray hn t (b₂ + 1))
  let c₃ : ℝ := det2 (ray hn t (b₁ + 1)) (ray hn t (b₂ + 1)) * det2 (ray hn t b₃) (ray hn t (b₃ + 1))
  have hc_pos : 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ := ⟨mul_pos hd23 hD1, mul_pos hd13 hD2, mul_pos hd12 hD3⟩
  have hdep : c₁ • g j₁ + c₂ • g j₂ + c₃ • g j₃ = 0 := by
    rw [hg1_eq, hg2_eq, hg3_eq, hω_b2, hω_b3, smul_smul, smul_smul, smul_smul]
    have h1 : c₁ * (ω b₁ / det2 (ray hn t b₁) (ray hn t (b₁ + 1))) =
        ω b₁ * det2 (ray hn t (b₂ + 1)) (ray hn t (b₃ + 1)) := by dsimp [c₁]; field_simp [hD1.ne']
    have h2 : c₂ * (-ω b₁ / det2 (ray hn t b₂) (ray hn t (b₂ + 1))) =
        -(ω b₁ * det2 (ray hn t (b₁ + 1)) (ray hn t (b₃ + 1))) := by dsimp [c₂]; field_simp [hD2.ne']
    have h3 : c₃ * (ω b₁ / det2 (ray hn t b₃) (ray hn t (b₃ + 1))) =
        ω b₁ * det2 (ray hn t (b₁ + 1)) (ray hn t (b₂ + 1)) := by dsimp [c₃]; field_simp [hD3.ne']
    rw [h1, h2, h3]
    have hcr := congrArg (ω b₁ • ·)
      (cramer_id (ray hn t (b₁ + 1)) (ray hn t (b₂ + 1)) (ray hn t (b₃ + 1)))
    rw [smul_add, smul_smul, smul_smul, smul_smul] at hcr
    rw [neg_smul, add_right_comm, ← hcr]
    simp
  -- Express -R (sum of g j over j ∉ {j₁, j₂, j₃}) as x₁ • g j₁ + x₃ • g j₃!
  let rest := (Finset.univ.erase j₁).erase j₂ |>.erase j₃
  let R : ℝ × ℝ := ∑ j ∈ rest, g j
  have hg13_det : det2 (g j₁) (g j₃) ≠ 0 := by
    rw [hg1_eq, hg3_eq, hω_b3, det2_smul_left, det2_smul_right]
    exact mul_ne_zero (div_ne_zero hω1_ne hD1.ne') (mul_ne_zero (div_ne_zero hω1_ne hD3.ne') hd13.ne')
  let x₁ : ℝ := det2 (-R) (g j₃) / det2 (g j₁) (g j₃)
  let x₃ : ℝ := det2 (g j₁) (-R) / det2 (g j₁) (g j₃)
  have hR_eq : -R = x₁ • g j₁ + x₃ • g j₃ := by
    have hcr := congrArg ((det2 (g j₁) (g j₃))⁻¹ • ·) (cramer_id (g j₁) (-R) (g j₃))
    rw [smul_smul, inv_mul_cancel₀ hg13_det, one_smul, smul_add, smul_smul, smul_smul] at hcr
    have hx1 : (det2 (g j₁) (g j₃))⁻¹ * det2 (-R) (g j₃) = x₁ := by dsimp [x₁]; ring
    have hx3 : (det2 (g j₁) (g j₃))⁻¹ * det2 (g j₁) (-R) = x₃ := by dsimp [x₃]; ring
    rw [hcr, hx1, hx3]
  let T : ℝ := max 1 (max ((-x₁ + 1) / c₁) ((-x₃ + 1) / c₃))
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
  let βFin : Fin n → ℝ := fun j =>
    if j = j₁ then x₁ + T * c₁
    else if j = j₂ then T * c₂
    else if j = j₃ then x₃ + T * c₃
    else 1
  have hβ_pos : ∀ j : Fin n, 0 < βFin j := by
    intro j
    dsimp [βFin]
    split_ifs
    · have h1 : (-x₁ + 1) / c₁ ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
      have h2 := (div_le_iff₀ hc_pos.1).1 h1
      linarith
    · exact mul_pos hT_pos hc_pos.2.1
    · have h1 : (-x₃ + 1) / c₃ ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
      have h2 := (div_le_iff₀ hc_pos.2.2).1 h1
      linarith
    · exact one_pos
  have hsum_βg : ∑ j : Fin n, βFin j • g j = 0 := by
    have huniv : (Finset.univ : Finset (Fin n)) = insert j₁ (insert j₂ (insert j₃ rest)) := by
      ext j; simp only [rest, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, and_true, true_iff]
      by_cases h1 : j = j₁
      · exact Or.inl h1
      · by_cases h2 : j = j₂
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : j = j₃
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr ⟨h3, h2, h1⟩))
    have hnot1 : j₁ ∉ insert j₂ (insert j₃ rest) := by
      simp [rest, hj_ne12, hj_ne13]
    have hnot2 : j₂ ∉ insert j₃ rest := by
      simp [rest, hj_ne23]
    have hnot3 : j₃ ∉ rest := by simp [rest]
    rw [huniv, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_insert hnot3]
    have hrest_sum : ∑ j ∈ rest, βFin j • g j = R := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne1 : j ≠ j₁ := by simp [rest] at hj; exact hj.2.2
      have hne2 : j ≠ j₂ := by simp [rest] at hj; exact hj.2.1
      have hne3 : j ≠ j₃ := by simp [rest] at hj; exact hj.1
      simp [βFin, hne1, hne2, hne3]
    rw [hrest_sum]
    have hb1v : βFin j₁ = x₁ + T * c₁ := by simp [βFin]
    have hb2v : βFin j₂ = T * c₂ := by simp [βFin, hj_ne12.symm]
    have hb3v : βFin j₃ = x₃ + T * c₃ := by simp [βFin, hj_ne13.symm, hj_ne23.symm]
    rw [hb1v, hb2v, hb3v]
    calc (x₁ + T * c₁) • g j₁ + ((T * c₂) • g j₂ + ((x₃ + T * c₃) • g j₃ + R))
        = (x₁ • g j₁ + x₃ • g j₃ + R) + T • (c₁ • g j₁ + c₂ • g j₂ + c₃ • g j₃) := by
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] <;> ring
      _ = (-R + R) + T • 0 := by rw [← hR_eq, hdep]
      _ = 0 := by simp
  -- Interpolate α_k = (-1)^k βFin (k % n), which is n-periodic since n is even!
  let α : ℕ → ℝ := fun k => (-1 : ℝ) ^ k * βFin ⟨k % n, Nat.mod_lt k hn⟩
  have hα_per : ∀ k, α (k + n) = α k := fun k => by
    dsimp [α]
    have hidx : (⟨(k + n) % n, Nat.mod_lt (k + n) hn⟩ : Fin n) = ⟨k % n, Nat.mod_lt k hn⟩ :=
      Fin.ext (Nat.add_mod_right k n)
    rw [pow_add, hn_even.neg_one_pow, mul_one, hidx]
  obtain ⟨v, hv⟩ := exists_evenPart_eq hn2' ht α hα_per
  -- Show oddPart t s v = 0 using mark_identity and hsum_βg!
  have hB_zero : oddPart t s v = 0 := by
    rw [mark_identity hn2' ht hs v]
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply]
    have hterm : ∀ k ∈ marks hn s,
        signExt hn s k * AForm hn t v k z =
        det2 z ((ω k / det2 (ray hn t k) (ray hn t (k + 1))) •
          (βFin ⟨k % n, Nat.mod_lt k hn⟩ • ray hn t (k + 1) +
           βFin ⟨(k + 1) % n, Nat.mod_lt _ hn⟩ • ray hn t k)) := by
      intro k _
      rw [AForm_eq_linOfValues hn2' ht v k, linOfValues_apply, hv k, hv (k + 1)]
      dsimp [α, ω]
      rw [det2_smul_right, det2_add_right, det2_smul_right, det2_smul_right,
        det2_antisymm z (ray hn t k), pow_succ]
      field_simp [(det2_ray_pos hn ht (by omega : k < k + 1) (by omega)).ne']
    rw [Finset.sum_congr rfl hterm]
    have hdet_sum : ∀ (S : Finset ℕ) (f : ℕ → ℝ × ℝ),
        ∑ k ∈ S, det2 z (f k) = det2 z (∑ k ∈ S, f k) := by
      intro S f
      induction S using Finset.induction with
      | empty => simp [det2]
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, det2_add_right, ih]
    rw [hdet_sum]
    have hvec_eq : ∑ k ∈ marks hn s,
        (ω k / det2 (ray hn t k) (ray hn t (k + 1))) •
          (βFin ⟨k % n, Nat.mod_lt k hn⟩ • ray hn t (k + 1) +
           βFin ⟨(k + 1) % n, Nat.mod_lt _ hn⟩ • ray hn t k) =
        ∑ j : Fin n, βFin j • g j := by
      simp_rw [smul_add, Finset.sum_add_distrib, smul_smul]
      have hpart1 : ∑ k ∈ marks hn s,
          (ω k / det2 (ray hn t k) (ray hn t (k + 1)) * βFin ⟨k % n, Nat.mod_lt k hn⟩) •
            ray hn t (k + 1) =
          ∑ j : Fin n, βFin j • (if Mark hn s j.1 then
            (ω j.1 / det2 (ray hn t j.1) (ray hn t (j.1 + 1))) • ray hn t (j.1 + 1) else 0) := by
        rw [marks, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hm : Mark hn s j.1
        · simp only [hm, ↓reduceIte, smul_smul]
          congr 1
          have : (⟨j.1 % n, Nat.mod_lt j.1 hn⟩ : Fin n) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
          rw [this]; ring
        · simp only [hm, ↓reduceIte, smul_zero]
      have hpart2 : ∑ k ∈ marks hn s,
          (ω k / det2 (ray hn t k) (ray hn t (k + 1)) * βFin ⟨(k + 1) % n, Nat.mod_lt _ hn⟩) •
            ray hn t k =
          ∑ j : Fin n, βFin j • (if Mark hn s (prevIdx j) then
            (ω (prevIdx j) / det2 (ray hn t (prevIdx j)) (ray hn t (prevIdx j + 1))) •
              ray hn t (prevIdx j) else 0) := by
        rw [marks, Finset.sum_filter]
        refine Finset.sum_bij (fun k _ => (⟨(k + 1) % n, Nat.mod_lt _ hn⟩ : Fin n))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro a ha b hb heq
          have ha' := Finset.mem_range.1 ha
          have hb' := Finset.mem_range.1 hb
          have h1 : (a + 1) % n = (b + 1) % n := congrArg Fin.val heq
          by_cases ha1 : a + 1 = n <;> by_cases hb1 : b + 1 = n
          · omega
          · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
        · intro j _
          by_cases hj : j.1 = 0
          · exact ⟨n - 1, Finset.mem_range.2 (by omega),
              Fin.ext (by change (n - 1 + 1) % n = j.1; rw [show n - 1 + 1 = n by omega, Nat.mod_self, hj])⟩
          · exact ⟨j.1 - 1, Finset.mem_range.2 (by omega),
              Fin.ext (by change (j.1 - 1 + 1) % n = j.1; rw [show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2])⟩
        · intro k hk
          have hklt := Finset.mem_range.1 hk
          have hprev_eq : prevIdx ⟨(k + 1) % n, Nat.mod_lt _ hn⟩ = k := by
            change (if (k + 1) % n = 0 then n - 1 else (k + 1) % n - 1) = k
            by_cases hk1 : k + 1 = n
            · simp [hk1]; omega
            · have hlt : k + 1 < n := by omega
              rw [Nat.mod_eq_of_lt hlt]
              simp only [Nat.succ_ne_zero, ↓reduceIte]; omega
          rw [hprev_eq]
          by_cases hm : Mark hn s k
          · simp only [hm, ↓reduceIte, smul_smul]; congr 1; ring
          · simp only [hm, ↓reduceIte, smul_zero]
      rw [hpart1, hpart2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp [g]; rw [smul_add]
    rw [hvec_eq, hsum_βg]; simp [det2]
  -- Now φ(r_k) = A(r_k) / 2 = (-1)^k βFin (k % n) / 2, which strictly alternates!
  refine ⟨v, (alternating_iff_exists_eta hn t s v).2 ⟨1, Or.inl rfl, fun k => ?_⟩, hB_zero⟩
  have h1 := (phi_sub_and_add t s v hs (ray hn t k)).1
  have h2 := (phi_sub_and_add t s v hs (ray hn t k)).2
  rw [hB_zero, LinearMap.zero_apply] at h1
  rw [hv k] at h2
  have hphi : phiFun t s v (ray hn t k) = α k / 2 := by linarith
  rw [one_mul, hphi]
  dsimp [α]
  have hpow2 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hrew : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * βFin ⟨k % n, Nat.mod_lt k hn⟩ / 2) =
      ((-1 : ℝ) ^ k) ^ 2 * (βFin ⟨k % n, Nat.mod_lt k hn⟩ / 2) := by ring
  rw [hrew, hpow2, one_mul]
  exact div_pos (hβ_pos _) two_pos

/-- Last sentence of Proposition 2.4: the vector built in Case 3 of its proof has `B = 0`. -/
theorem exists_alternating_oddPart_eq_zero {n : ℕ} (hn : 0 < n) {t s : Fin n → ℝ}
    (ht : StrictMono t) (hs : ∀ i, s i = 1 ∨ s i = -1) (hq : Qualifies hn s) :
    ∃ v : Fin n → ℝ, Alternating hn t s v ∧ oddPart t s v = 0 := by
  have hn6 : 6 ≤ n := (marks_and_gaps n hn s hs).2.2.2.2.1 hq.2
  exact qualifies_imp_exists_alternating (by omega) ht hs hq

/-- The equivalence of Proposition 2.4, the Alternation Lemma. -/
theorem exists_alternating_iff {n : ℕ} (hn : 0 < n) {t s : Fin n → ℝ} (ht : StrictMono t)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (∃ v : Fin n → ℝ, Alternating hn t s v) ↔ Qualifies hn s := by
  by_cases hn1 : n = 1
  · subst hn1
    constructor
    · rintro ⟨v, halt⟩
      have h0 := halt 0
      have hzero : firstLayer t s (ray hn t 0) 0 = 0 := by
        simp [firstLayer, ray]
      simp [hzero] at h0
    · rintro ⟨he, _⟩; exact absurd he (by decide)
  by_cases hn2 : n = 2
  · subst hn2
    constructor
    · rintro ⟨v, halt⟩
      have hlt : t 0 < t 1 := ht (by decide : (0 : Fin 2) < 1)
      rcases hs 1 with hs1 | hs1
      · have h0 := halt 0
        have hfl0 : ∀ i : Fin 2, firstLayer t s (ray hn t 0) i = 0 := by
          intro i; fin_cases i
          · simp [firstLayer, ray]
          · change max 0 (s 1 * ((ray hn t 0).2 - t 1 * (ray hn t 0).1)) = 0
            rw [hs1]; apply max_eq_left; simp [ray]; linarith
        simp [hfl0] at h0
      · have h2 := halt 2
        have hfl2 : ∀ i : Fin 2, firstLayer t s (ray hn t 2) i = 0 := by
          intro i; fin_cases i
          · simp [firstLayer, ray]
          · change max 0 (s 1 * ((ray hn t 2).2 - t 1 * (ray hn t 2).1)) = 0
            rw [hs1]; apply max_eq_left; simp [ray]; linarith
        simp [hfl2] at h2
    · rintro ⟨_, h3⟩
      have h6 := (marks_and_gaps 2 hn s hs).2.2.2.2.1 h3
      omega
  have hn3 : 3 ≤ n := by omega
  exact ⟨fun ⟨_, halt⟩ => exists_alternating_imp_qualifies hn3 ht hs halt,
    fun hq => (qualifies_imp_exists_alternating hn3 ht hs hq).imp fun _ h => h.1⟩

/-- The vector `v₁` of Section 5.1, with the signs `-, +, -, …` that Lemma 2.3 allows. -/
theorem exists_normalized_alternating {n : ℕ} (hn : 0 < n) {t s : Fin n → ℝ} (ht : StrictMono t)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hq : Qualifies hn s) :
    ∃ v : Fin n → ℝ, Alternating hn t s v ∧
      ∀ i : Fin n, 0 < (-1 : ℝ) ^ (i.1 + 1) * v i := by
  obtain ⟨v, halt⟩ := (exists_alternating_iff hn ht hs).2 hq
  have hn6 : 6 ≤ n := (marks_and_gaps n hn s hs).2.2.2.2.1 hq.2
  have hn3 : 3 ≤ n := by omega
  obtain ⟨η, hη, hpos⟩ := (alternating_iff_exists_eta hn t s v).1 halt
  have hkink := kink_signs hn3 ht hs halt
  -- Check sign of v i from kink_signs: at k = i + n - 1, (k + 1) % n = i and φ(r_{k+1}) has sign η (-1)^{i+n} = η (-1)^i!
  have hv_sign : ∀ i : Fin n, η * (-1 : ℝ) ^ i.1 * v i < 0 := by
    intro i
    have hk := hkink (i.1 + n - 1)
    have hidx : (⟨(i.1 + n - 1 + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
      apply Fin.ext
      change (i.1 + n - 1 + 1) % n = i.1
      rw [show i.1 + n - 1 + 1 = i.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    rw [hidx, show i.1 + n - 1 + 1 = i.1 + n by omega] at hk
    have hp := hpos (i.1 + n)
    rw [pow_add, hq.1.neg_one_pow, mul_one] at hp
    have hmul := mul_neg_of_pos_of_neg hp hk
    have hsq : 0 < (phiFun t s v (ray hn t (i.1 + n))) ^ 2 := by
      have hne : phiFun t s v (ray hn t (i.1 + n)) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hp; linarith
      exact sq_pos_of_ne_zero hne
    have hrew : η * (-1 : ℝ) ^ i.1 * phiFun t s v (ray hn t (i.1 + n)) *
        (v i * phiFun t s v (ray hn t (i.1 + n))) =
        (η * (-1 : ℝ) ^ i.1 * v i) * (phiFun t s v (ray hn t (i.1 + n))) ^ 2 := by ring
    rw [hrew] at hmul
    by_contra h
    push Not at h
    linarith [mul_nonneg h hsq.le]
  -- If η = 1, keep v; if η = -1, take -v!
  rcases hη with rfl | rfl
  · refine ⟨v, halt, fun i => ?_⟩
    have := hv_sign i
    rw [one_mul] at this
    rw [pow_succ]; linarith
  · refine ⟨-v, ?_, fun i => ?_⟩
    · intro k
      have hk := halt k
      have hneg : ∀ m, ∑ i, (-v) i * firstLayer t s (ray hn t m) i =
          -(∑ i, v i * firstLayer t s (ray hn t m) i) := fun m => by
        simp [← Finset.sum_neg_distrib]
      rw [hneg k, hneg (k + 1), neg_mul_neg]
      exact hk
    · have := hv_sign i
      simp only [Pi.neg_apply, pow_succ] at this ⊢
      linarith

end PlanarReluRobustTiedSectorSaturation
