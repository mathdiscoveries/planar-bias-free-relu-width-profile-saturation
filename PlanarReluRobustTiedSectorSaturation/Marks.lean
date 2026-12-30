/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarReluRobustTiedSectorSaturation.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Find

/-!
# Marks and cyclic gaps of the first-layer sign pattern

Antiperiodicity of `signExt`, periodicity of `Mark`, oddness of the mark count, existence and
uniqueness of the cyclic distances between consecutive marks, their sum equal to `n`, the parity of
`E(s)` for even `n`, the distances `(2, 2, 2)` as the only ones with `E(s) ≥ 3` at `n = 6`, and the
existence of a qualifying sign vector for every even `n ≥ 6`.
-/

@[expose] public section

namespace PlanarReluRobustTiedSectorSaturation

open scoped BigOperators

section MarksBasic

variable {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ)

theorem signExt_lt {k : ℕ} (hk : k < n) : signExt hn s k = s ⟨k, hk⟩ := by
  simp [signExt, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]

theorem signExt_add_n (k : ℕ) : signExt hn s (k + n) = -signExt hn s k := by
  simp only [signExt, Nat.add_div_right _ hn, Nat.add_mod_right, pow_succ]
  ring

theorem signExt_add_two_mul_n (k : ℕ) : signExt hn s (k + 2 * n) = signExt hn s k := by
  rw [show k + 2 * n = (k + n) + n by omega, signExt_add_n, signExt_add_n, neg_neg]

theorem signExt_eq_one_or_neg_one (hs : ∀ i, s i = 1 ∨ s i = -1) (k : ℕ) :
    signExt hn s k = 1 ∨ signExt hn s k = -1 := by
  unfold signExt
  rcases Nat.even_or_odd (k / n) with he | ho <;> rcases hs ⟨k % n, Nat.mod_lt k hn⟩ with h | h
  · left; rw [he.neg_one_pow, h, one_mul]
  · right; rw [he.neg_one_pow, h, one_mul]
  · right; rw [ho.neg_one_pow, h, mul_one]
  · left; rw [ho.neg_one_pow, h]; norm_num

theorem signExt_ne_zero (hs : ∀ i, s i = 1 ∨ s i = -1) (k : ℕ) : signExt hn s k ≠ 0 := by
  rcases signExt_eq_one_or_neg_one hn s hs k with h | h <;> simp [h]

theorem mark_add_n (k : ℕ) : Mark hn s (k + n) ↔ Mark hn s k := by
  simp only [Mark, show k + n + 1 = (k + 1) + n by omega, signExt_add_n, ne_eq, neg_inj]

theorem mark_add_mul_n (k q : ℕ) : Mark hn s (k + q * n) ↔ Mark hn s k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show k + (q + 1) * n = (k + q * n) + n by ring, mark_add_n, ih]

theorem mark_mod (k : ℕ) : Mark hn s (k % n) ↔ Mark hn s k := by
  have h : k % n + (k / n) * n = k := by
    rw [mul_comm]; exact Nat.mod_add_div k n
  conv_rhs => rw [← h]
  exact (mark_add_mul_n hn s (k % n) (k / n)).symm

theorem mark_congr_mod {a b : ℕ} (hab : a % n = b % n) : Mark hn s a ↔ Mark hn s b := by
  rw [← mark_mod hn s a, ← mark_mod hn s b, hab]

theorem signExt_succ_of_mark (hs : ∀ i, s i = 1 ∨ s i = -1) {k : ℕ} (hm : Mark hn s k) :
    signExt hn s (k + 1) = -signExt hn s k := by
  rcases signExt_eq_one_or_neg_one hn s hs k with h1 | h1 <;>
    rcases signExt_eq_one_or_neg_one hn s hs (k + 1) with h2 | h2
  · exact absurd (h1.trans h2.symm) hm
  · rw [h1, h2]
  · rw [h1, h2]; norm_num
  · exact absurd (h1.trans h2.symm) hm

theorem signExt_succ_of_not_mark {k : ℕ} (hm : ¬ Mark hn s k) :
    signExt hn s (k + 1) = signExt hn s k :=
  (not_ne_iff.1 hm).symm

/-- Crossing `m` steps multiplies `signExt` by `(-1)` raised to the number of marks crossed. -/
theorem signExt_add_eq_pow_marks (hs : ∀ i, s i = 1 ∨ s i = -1) (k m : ℕ) :
    letI := Classical.propDecidable
    signExt hn s (k + m) =
      (-1 : ℝ) ^ ((Finset.Ico k (k + m)).filter (Mark hn s)).card * signExt hn s k := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Ico k (k + m + 1) = insert (k + m) (Finset.Ico k (k + m)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : k + m ∉ Finset.Ico k (k + m) := by simp
    rw [show k + (m + 1) = k + m + 1 by omega, hsplit, Finset.filter_insert]
    by_cases hm : Mark hn s (k + m)
    · have hcard_ins : (insert (k + m) ((Finset.Ico k (k + m)).filter (Mark hn s))).card =
          ((Finset.Ico k (k + m)).filter (Mark hn s)).card + 1 :=
        Finset.card_insert_of_notMem (by simp [hnotmem])
      rw [if_pos hm, hcard_ins, signExt_succ_of_mark hn s hs hm, ih, pow_succ]
      ring
    · rw [if_neg hm, signExt_succ_of_not_mark hn s hm, ih]

theorem odd_marks_card (hs : ∀ i, s i = 1 ∨ s i = -1) : Odd (marks hn s).card := by
  classical
  have h1 := signExt_add_eq_pow_marks hn s hs 0 n
  simp only [zero_add, Nat.Ico_zero_eq_range] at h1
  have h2 : signExt hn s n = -signExt hn s 0 := by
    simpa using signExt_add_n hn s 0
  rw [h2] at h1
  have hne : signExt hn s 0 ≠ 0 := signExt_ne_zero hn s hs 0
  have hcard_eq : (marks hn s).card = ((Finset.range n).filter (Mark hn s)).card := by
    unfold marks; congr 1
  have hpow : (-1 : ℝ) ^ (marks hn s).card = -1 := by
    rw [hcard_eq]
    have : ((-1 : ℝ) ^ ((Finset.range n).filter (Mark hn s)).card - (-1 : ℝ)) * signExt hn s 0 = 0 := by
      rw [sub_mul, ← h1]; ring
    have := (mul_eq_zero.1 this).resolve_right hne
    linarith
  rcases Nat.even_or_odd (marks hn s).card with he | ho
  · rw [he.neg_one_pow] at hpow; norm_num at hpow
  · exact ho

theorem marks_nonempty (hs : ∀ i, s i = 1 ∨ s i = -1) : (marks hn s).Nonempty := by
  have ho := odd_marks_card hn s hs
  exact Finset.card_pos.1 (by obtain ⟨k, hk⟩ := ho; omega)

theorem mem_marks_iff {k : ℕ} : k ∈ marks hn s ↔ k < n ∧ Mark hn s k := by
  classical
  simp [marks]

theorem exists_next_mark (hs : ∀ i, s i = 1 ∨ s i = -1) (k : ℕ) :
    ∃ g, 0 < g ∧ Mark hn s (k + g) := by
  obtain ⟨m, hm⟩ := marks_nonempty hn s hs
  have hm' := (mem_marks_iff hn s).1 hm
  have hlt : k % n < n := Nat.mod_lt k hn
  refine ⟨n - k % n + m, by omega, ?_⟩
  have hmod : (k + (n - k % n + m)) % n = m % n := by
    have hk : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
    have hmul : k + (n - k % n + m) = m + (k / n + 1) * n := by
      calc k + (n - k % n + m) = n * (k / n) + (k % n + (n - k % n)) + m := by omega
        _ = n * (k / n) + n + m := by rw [Nat.add_sub_of_le hlt.le]
        _ = m + (k / n + 1) * n := by ring
    rw [hmul, Nat.add_mul_mod_self_right]
  exact (mark_congr_mod hn s hmod).2 hm'.2

/-- The distance from `k` to the next mark after it. -/
noncomputable def nextGap (hs : ∀ i, s i = 1 ∨ s i = -1) (k : ℕ) : ℕ :=
  @Nat.find (fun g => 0 < g ∧ Mark hn s (k + g)) (fun _ => Classical.propDecidable _)
    (exists_next_mark hn s hs k)

theorem nextGap_isGap (hs : ∀ i, s i = 1 ∨ s i = -1) (k : ℕ) :
    IsGap hn s k (nextGap hn s hs k) := by
  have hspec := @Nat.find_spec (fun g => 0 < g ∧ Mark hn s (k + g))
    (fun _ => Classical.propDecidable _) (exists_next_mark hn s hs k)
  refine ⟨hspec.1, hspec.2, fun e he hlt hm => ?_⟩
  exact @Nat.find_min (fun g => 0 < g ∧ Mark hn s (k + g))
    (fun _ => Classical.propDecidable _) (exists_next_mark hn s hs k) _ hlt ⟨he, hm⟩

theorem isGap_unique {k g₁ g₂ : ℕ} (h1 : IsGap hn s k g₁) (h2 : IsGap hn s k g₂) : g₁ = g₂ := by
  rcases lt_trichotomy g₁ g₂ with h | h | h
  · exact absurd h1.2.1 (h2.2.2 g₁ h1.1 h)
  · exact h
  · exact absurd h2.2.1 (h1.2.2 g₂ h2.1 h)

theorem isGap_iff_eq_nextGap (hs : ∀ i, s i = 1 ∨ s i = -1) (k g : ℕ) :
    IsGap hn s k g ↔ g = nextGap hn s hs k :=
  ⟨fun h => isGap_unique hn s h (nextGap_isGap hn s hs k),
   fun h => h ▸ nextGap_isGap hn s hs k⟩

theorem nextGap_le_n (hs : ∀ i, s i = 1 ∨ s i = -1) {k : ℕ} (hk : Mark hn s k) :
    nextGap hn s hs k ≤ n := by
  by_contra hgt; push Not at hgt
  exact @Nat.find_min (fun g => 0 < g ∧ Mark hn s (k + g)) (fun _ => Classical.propDecidable _)
    (exists_next_mark hn s hs k) n hgt ⟨hn, (mark_add_n hn s k).2 hk⟩

/-- The cyclic distances between consecutive marks sum to `n`. -/
theorem sum_nextGap_eq (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ∑ k ∈ marks hn s, nextGap hn s hs k = n := by
  classical
  let S : Finset (Σ _ : ℕ, ℕ) := (marks hn s).sigma fun k => Finset.range (nextGap hn s hs k)
  have hcardS : S.card = ∑ k ∈ marks hn s, nextGap hn s hs k := by
    simp [S]
  rw [← hcardS]
  symm
  rw [← Finset.card_range n]
  refine Finset.card_bij (fun p _ => (p.1 + p.2) % n) ?_ ?_ ?_ |>.symm
  · intro p _
    exact Finset.mem_range.2 (Nat.mod_lt _ hn)
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [S, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have hk₁ := (mem_marks_iff hn s).1 hp₁.1
    have hk₂ := (mem_marks_iff hn s).1 hp₂.1
    have hg₁ := nextGap_isGap hn s hs p₁.1
    have hg₂ := nextGap_isGap hn s hs p₂.1
    have he : p₁.2 = p₂.2 := by
      rcases lt_trichotomy p₁.2 p₂.2 with hlt | heq' | hlt
      · exfalso
        have hmod : (p₂.1 + (p₂.2 - p₁.2)) % n = p₁.1 % n := by
          have : p₂.1 + (p₂.2 - p₁.2) + p₁.2 = p₂.1 + p₂.2 := by omega
          have h1 : (p₂.1 + (p₂.2 - p₁.2) + p₁.2) % n = (p₁.1 + p₁.2) % n := by
            rw [this]; exact heq.symm
          exact Nat.ModEq.add_right_cancel' p₁.2 h1
        have hm := (mark_congr_mod hn s hmod).2 hk₁.2
        exact hg₂.2.2 (p₂.2 - p₁.2) (by omega) (by omega) hm
      · exact heq'
      · exfalso
        have hmod : (p₁.1 + (p₁.2 - p₂.2)) % n = p₂.1 % n := by
          have : p₁.1 + (p₁.2 - p₂.2) + p₂.2 = p₁.1 + p₁.2 := by omega
          have h1 : (p₁.1 + (p₁.2 - p₂.2) + p₂.2) % n = (p₂.1 + p₂.2) % n := by
            rw [this]; exact heq
          exact Nat.ModEq.add_right_cancel' p₂.2 h1
        have hm := (mark_congr_mod hn s hmod).2 hk₂.2
        exact hg₁.2.2 (p₁.2 - p₂.2) (by omega) (by omega) hm
    have hk : p₁.1 = p₂.1 := by
      rw [he] at heq
      have hmod : p₁.1 % n = p₂.1 % n := Nat.ModEq.add_right_cancel' p₂.2 heq
      rw [Nat.mod_eq_of_lt hk₁.1, Nat.mod_eq_of_lt hk₂.1] at hmod
      exact hmod
    cases p₁; cases p₂; simp only at hk he; subst hk; subst he; rfl
  · intro j hj
    have hjlt : j < n := Finset.mem_range.1 hj
    have hex : ∃ e, e < n ∧ Mark hn s (j + n - e) := by
      obtain ⟨m, hm⟩ := marks_nonempty hn s hs
      have hm' := (mem_marks_iff hn s).1 hm
      by_cases hjm : m ≤ j
      · refine ⟨j - m, by omega, ?_⟩
        rw [show j + n - (j - m) = m + n by omega, mark_add_n]
        exact hm'.2
      · refine ⟨j + n - m, by omega, ?_⟩
        rw [show j + n - (j + n - m) = m by omega]
        exact hm'.2
    let e := Nat.find hex
    have hespec := Nat.find_spec hex
    have heltn : e < n := hespec.1
    have hmark : Mark hn s (j + n - e) := hespec.2
    let k := (j + n - e) % n
    have hkmem : k ∈ marks hn s := (mem_marks_iff hn s).2
      ⟨Nat.mod_lt _ hn, (mark_mod hn s _).2 hmark⟩
    have heltg : e < nextGap hn s hs k := by
      by_contra hle
      push Not at hle
      have hg := nextGap_isGap hn s hs k
      have hgpos : 0 < nextGap hn s hs k := hg.1
      have hle' : e - nextGap hn s hs k < e := by omega
      have hnot := Nat.find_min hex hle'
      apply hnot
      refine ⟨by omega, ?_⟩
      have hmod : (j + n - (e - nextGap hn s hs k)) % n = (k + nextGap hn s hs k) % n := by
        have h1 : j + n - (e - nextGap hn s hs k) = (j + n - e) + nextGap hn s hs k := by omega
        rw [h1, Nat.add_mod (j + n - e), Nat.add_mod k]
        simp [k]
      exact (mark_congr_mod hn s hmod).2 hg.2.1
    refine ⟨⟨k, e⟩, by simp [S, hkmem, heltg], ?_⟩
    have h1 : (k + e) % n = ((j + n - e) + e) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, show j + n - e + e = j + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]

theorem evenGaps_eq_card_filter (hs : ∀ i, s i = 1 ∨ s i = -1) :
    letI := Classical.propDecidable
    evenGaps hn s = ((marks hn s).filter fun k => Even (nextGap hn s hs k)).card := by
  classical
  unfold evenGaps
  congr 1
  ext k
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨g, hge, hgis⟩
    rwa [← (isGap_iff_eq_nextGap hn s hs k g).1 hgis]
  · intro he
    exact ⟨nextGap hn s hs k, he, nextGap_isGap hn s hs k⟩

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
  classical
  have hodd_m := odd_marks_card hn s hs
  have hle_m : (marks hn s).card ≤ n := by
    calc (marks hn s).card ≤ (Finset.range n).card := Finset.card_filter_le _ _
      _ = n := Finset.card_range n
  have hsum := sum_nextGap_eq hn s hs
  have heven_eq := evenGaps_eq_card_filter hn s hs
  let E := (marks hn s).filter fun k => Even (nextGap hn s hs k)
  let O := (marks hn s).filter fun k => ¬ Even (nextGap hn s hs k)
  have hE_ge2 : ∀ k ∈ E, 2 ≤ nextGap hn s hs k := by
    intro k hk
    have hge := (Finset.mem_filter.1 hk).2
    have hpos := (nextGap_isGap hn s hs k).1
    obtain ⟨r, hr⟩ := hge
    omega
  have hsum_split : ∑ k ∈ E, nextGap hn s hs k + ∑ k ∈ O, nextGap hn s hs k = n := by
    rw [Finset.sum_filter_add_sum_filter_not, hsum]
  have hcard_split : E.card + O.card = (marks hn s).card :=
    Finset.card_filter_add_card_filter_not _
  have heven_E : evenGaps hn s = E.card := by
    rw [heven_eq]; congr 1; ext k; simp [E]
  refine ⟨hodd_m, hle_m,
    ⟨nextGap hn s hs,
      fun k hk => ⟨nextGap_le_n hn s hs ((mem_marks_iff hn s).1 hk).2,
        isGap_iff_eq_nextGap hn s hs k⟩,
      hsum⟩,
    ?_, ?_, ?_⟩
  · intro hn_even
    have hsumE_even : Even (∑ k ∈ E, nextGap hn s hs k) :=
      Finset.even_sum _ fun k hk => (Finset.mem_filter.1 hk).2
    have hsumO_mod : (∑ k ∈ O, nextGap hn s hs k) % 2 = O.card % 2 := by
      have : ∀ S : Finset ℕ, (∀ k ∈ S, Odd (nextGap hn s hs k)) →
          (∑ k ∈ S, nextGap hn s hs k) % 2 = S.card % 2 := by
        intro S hS
        induction S using Finset.induction with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
          have haO := hS a (Finset.mem_insert_self _ _)
          have hih := ih fun k hk => hS k (Finset.mem_insert_of_mem hk)
          obtain ⟨r, hr⟩ := haO
          omega
      exact this O fun k hk => Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hk).2
    have hO_even : Even O.card := by
      obtain ⟨r1, hr1⟩ := hn_even
      obtain ⟨r2, hr2⟩ := hsumE_even
      have h1 : (∑ k ∈ O, nextGap hn s hs k) % 2 = 0 := by omega
      rw [hsumO_mod] at h1
      exact Nat.even_iff.2 h1
    have hE_odd : Odd E.card := by
      obtain ⟨r1, hr1⟩ := hodd_m
      obtain ⟨r2, hr2⟩ := hO_even
      exact ⟨r1 - r2, by omega⟩
    rw [heven_E]
    refine ⟨hE_odd, fun hlt => ?_⟩
    obtain ⟨r, hr⟩ := hE_odd
    omega
  · intro h3
    rw [heven_E] at h3
    have h1 : 2 * E.card ≤ ∑ k ∈ E, nextGap hn s hs k := by
      calc 2 * E.card = ∑ _k ∈ E, 2 := by simp [mul_comm]
        _ ≤ ∑ k ∈ E, nextGap hn s hs k := Finset.sum_le_sum hE_ge2
    omega
  · intro hn6
    rw [heven_E]
    constructor
    · intro h3
      have h1 : 2 * E.card ≤ ∑ k ∈ E, nextGap hn s hs k := by
        calc 2 * E.card = ∑ _k ∈ E, 2 := by simp [mul_comm]
          _ ≤ ∑ k ∈ E, nextGap hn s hs k := Finset.sum_le_sum hE_ge2
      have hE3 : E.card = 3 := by
        have hsumE_le : ∑ k ∈ E, nextGap hn s hs k ≤ 6 := by omega
        omega
      have hsumE6 : ∑ k ∈ E, nextGap hn s hs k = 6 := by omega
      have hsumO0 : ∑ k ∈ O, nextGap hn s hs k = 0 := by omega
      have hOempty : O = ∅ := by
        by_contra hne
        obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.2 hne
        have hpos := (nextGap_isGap hn s hs k).1
        have hle := Finset.single_le_sum (f := nextGap hn s hs) (fun _ _ => Nat.zero_le _) hk
        omega
      have hmarks_eq : marks hn s = E := by
        have hcardO : O.card = 0 := by simp [hOempty]
        exact (Finset.eq_of_subset_of_card_le (s := E) (t := marks hn s)
          (Finset.filter_subset _ _) (by omega)).symm
      refine ⟨by rw [hmarks_eq, hE3], fun k hk => ?_⟩
      rw [hmarks_eq] at hk
      have hge2 := hE_ge2 k hk
      have hle2 : nextGap hn s hs k ≤ 2 := by
        by_contra hgt
        push Not at hgt
        have hrest : 2 * (E.erase k).card ≤ ∑ j ∈ E.erase k, nextGap hn s hs j := by
          calc 2 * (E.erase k).card = ∑ _j ∈ E.erase k, 2 := by simp [mul_comm]
            _ ≤ ∑ j ∈ E.erase k, nextGap hn s hs j :=
              Finset.sum_le_sum fun j hj => hE_ge2 j (Finset.mem_of_mem_erase hj)
        have hcard_er : (E.erase k).card = 2 := by rw [Finset.card_erase_of_mem hk, hE3]
        have hsum_er := Finset.add_sum_erase E (nextGap hn s hs) hk
        omega
      have h2 : nextGap hn s hs k = 2 := by omega
      exact (isGap_iff_eq_nextGap hn s hs k 2).2 h2.symm
    · rintro ⟨hcard3, hall2⟩
      have hsub : marks hn s ⊆ E := by
        intro k hk
        refine Finset.mem_filter.2 ⟨hk, ?_⟩
        rw [← (isGap_iff_eq_nextGap hn s hs k 2).1 (hall2 k hk)]
        exact even_two
      have heq : E = marks hn s := Finset.Subset.antisymm (Finset.filter_subset _ _) hsub
      rw [heq, hcard3]

end MarksBasic

/-- For every even `n ≥ 6` some sign vector qualifies. The proof uses `s = (+, +, -, -, +, ..., +)`. -/
theorem exists_qualifying_signs (n : ℕ) (hn : 0 < n) (he : Even n) (h6 : 6 ≤ n) :
    ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ Qualifies hn s := by
  classical
  let s : Fin n → ℝ := fun i => if i.1 = 2 ∨ i.1 = 3 then -1 else 1
  have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i => by
    dsimp [s]; split_ifs <;> simp
  have hsval : ∀ k, k < n → signExt hn s k = if k = 2 ∨ k = 3 then -1 else 1 := fun k hk => by
    rw [signExt_lt hn s hk]
  have hmark : ∀ k, k < n → (Mark hn s k ↔ k = 1 ∨ k = 3 ∨ k = n - 1) := by
    intro k hk
    unfold Mark
    by_cases hlast : k = n - 1
    · subst hlast
      have h1 : signExt hn s (n - 1) = 1 := by
        rw [hsval (n - 1) (by omega)]; split_ifs <;> [omega; rfl]
      have h2 : signExt hn s (n - 1 + 1) = -1 := by
        rw [show n - 1 + 1 = 0 + n by omega, signExt_add_n, hsval 0 hn]; norm_num
      rw [h1, h2]; norm_num
    · rw [hsval k hk, hsval (k + 1) (by omega)]
      split_ifs <;> norm_num <;> omega
  have hmarks : marks hn s = {1, 3, n - 1} := by
    ext k
    simp only [mem_marks_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, hm⟩; exact (hmark k hk).1 hm
    · rintro (rfl | rfl | rfl) <;> refine ⟨by omega, (hmark _ (by omega)).2 (by omega)⟩
  have hgap1 : IsGap hn s 1 2 := by
    refine ⟨by omega, (hmark 3 (by omega)).2 (by omega), fun e he1 he2 => ?_⟩
    obtain rfl : e = 1 := by omega
    rw [hmark 2 (by omega)]; omega
  have hgap3 : IsGap hn s 3 (n - 4) := by
    refine ⟨by omega, ?_, fun e he1 he2 => ?_⟩
    · rw [show 3 + (n - 4) = n - 1 by omega]; exact (hmark (n - 1) (by omega)).2 (by omega)
    · rw [hmark (3 + e) (by omega)]; omega
  have hgapn : IsGap hn s (n - 1) 2 := by
    refine ⟨by omega, ?_, fun e he1 he2 => ?_⟩
    · rw [show n - 1 + 2 = 1 + n by omega, mark_add_n]; exact (hmark 1 (by omega)).2 (by omega)
    · obtain rfl : e = 1 := by omega
      rw [show n - 1 + 1 = 0 + n by omega, mark_add_n, hmark 0 hn]; omega
  refine ⟨s, hs, he, ?_⟩
  have hsub : ({1, 3, n - 1} : Finset ℕ) ⊆
      (marks hn s).filter (fun k => ∃ g, Even g ∧ IsGap hn s k g) := by
    intro k hk
    rw [Finset.mem_filter, hmarks]
    refine ⟨hk, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨2, even_two, hgap1⟩
    · exact ⟨n - 4, by obtain ⟨r, hr⟩ := he; exact ⟨r - 2, by omega⟩, hgap3⟩
    · exact ⟨2, even_two, hgapn⟩
  have hcard : ({1, 3, n - 1} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp; omega
    · simp; omega
  calc 3 = ({1, 3, n - 1} : Finset ℕ).card := hcard.symm
    _ ≤ evenGaps hn s := Finset.card_le_card hsub

end PlanarReluRobustTiedSectorSaturation
