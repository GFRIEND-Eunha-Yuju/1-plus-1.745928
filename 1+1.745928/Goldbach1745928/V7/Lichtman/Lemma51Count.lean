import Goldbach1745928.V7.Lichtman.Lemma51CS
import Goldbach1745928.V7.Lichtman.Lemma44Bilinear

/-!
# Lemma 5.1, step 3b: counting the Cauchy–Schwarz support `#O ≤ 128 N²R²S`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem card_qSet_le {a : ℤ} {Q Q' : ℝ} (hQ : 0 ≤ Q) (hQ' : Q' ≤ 2 * Q) :
    ((qSet a Q Q').card : ℝ) ≤ Q + 1 := by
  unfold qSet
  refine (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans ?_
  rw [Nat.card_Icc]
  have h1 : (⌊Q'⌋₊ : ℝ) ≤ max Q' 0 := by
    rcases le_total 0 Q' with h | h
    · rw [max_eq_left h]; exact Nat.floor_le h
    · rw [Nat.floor_eq_zero.mpr (by linarith)]; simp
  have h2 : Q ≤ (⌈Q⌉₊ : ℝ) := Nat.le_ceil Q
  rcases le_total (⌊Q'⌋₊ + 1) ⌈Q⌉₊ with h | h
  · rw [Nat.sub_eq_zero_of_le h]; push_cast; linarith
  · rw [Nat.cast_sub h]; push_cast
    have : max Q' 0 ≤ 2 * Q := max_le hQ' (by linarith)
    linarith

theorem card_dyadic_modEq_le {N : ℝ} (hN : 0 ≤ N) {q : ℕ} (hq : 0 < q) (v : ℕ) :
    (((dyadic N).filter (fun m => m ≡ v [MOD q])).card : ℝ) ≤ (N + 1) / q + 1 := by
  unfold dyadic
  rcases le_total ⌊N⌋₊ ⌊2 * N⌋₊ with h | h
  · refine (card_Ioc_filter_modEq_le _ _ q v hq h).trans ?_
    have h1 : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
    have h2 : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
    have : ((⌊2 * N⌋₊ : ℝ) - ⌊N⌋₊) / q ≤ (N + 1) / q :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    positivity

theorem card_dyadic_le_two_mul {R : ℝ} (hR : 1 / 2 ≤ R) : ((dyadic R).card : ℝ) ≤ 2 * R := by
  rcases lt_or_ge R 1 with h | h
  · have e : dyadic R = {1} := by
      unfold dyadic
      rw [Nat.floor_eq_zero.mpr h, show ⌊2 * R⌋₊ = 1 from
        Nat.floor_eq_iff (by linarith) |>.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩]
      rfl
    rw [e]; simp; linarith
  · have := card_dyadic_le (N := R) (by linarith); linarith

/-- **Count of the Cauchy–Schwarz support.** -/
theorem card_O_le (a : ℤ) (d : ℕ) (N Q Q' R S B₂ Cl x : ℝ) (𝒩 : Set (ℕ × ℕ))
    (hN : 1 ≤ N) (hQ : 1 / 2 ≤ Q) (hQN : Q ≤ N) (hQ' : Q' ≤ 2 * Q) (hR : 1 / 2 ≤ R) (hS : 1 ≤ S) :
    (((oBox a N Q Q' R S).filter (outerO a d N B₂ Cl x 𝒩)).card : ℝ) ≤
      128 * N ^ 2 * R ^ 2 * S := by
  have hcm : ∀ o ∈ oBox a N Q Q' R S, (if outerO a d N B₂ Cl x 𝒩 o then (1 : ℝ) else 0) ≤
      if o.2.2.2.2.2 ≡ o.2.2.2.2.1 [MOD o.1] then 1 else 0 := by
    intro o _
    by_cases h : outerO a d N B₂ Cl x 𝒩 o
    · have hm : o.2.2.2.2.2 ≡ o.2.2.2.2.1 [MOD o.1] :=
        (Nat.ModEq.of_mul_right d h.2.2.2.1).symm
      rw [if_pos h, if_pos hm]
    · rw [if_neg h]; split_ifs <;> norm_num
  rw [Finset.card_filter, Nat.cast_sum]
  push_cast
  refine (Finset.sum_le_sum hcm).trans ?_
  set c : ℝ := (N + 1) / Q + 1
  have hinner : ∀ q ∈ qSet a Q Q', ∀ n₁ : ℕ,
      ∑ n₂ ∈ dyadic N, (if n₂ ≡ n₁ [MOD q] then (1 : ℝ) else 0) ≤ c := by
    intro q hq n₁
    unfold qSet at hq
    have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hQq : Q ≤ (q : ℝ) := (Nat.le_ceil Q).trans (by exact_mod_cast hq1)
    have hq0 : 0 < q := by
      have : (0 : ℝ) < q := by linarith
      exact_mod_cast this
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
    refine (card_dyadic_modEq_le (by linarith) hq0 n₁).trans ?_
    have : (N + 1) / q ≤ (N + 1) / Q := div_le_div_of_nonneg_left (by linarith) (by linarith) hQq
    simp only [c]; linarith
  have hdN := card_dyadic_le (N := N) (by linarith)
  have hdR := card_dyadic_le_two_mul hR
  have hdS := card_dyadic_le (N := S) (by linarith)
  have hqS := card_qSet_le (a := a) (by linarith) hQ'
  have hc0 : 0 ≤ c := by positivity
  unfold oBox
  simp only [Finset.sum_product]
  calc _ ≤ ∑ q ∈ qSet a Q Q', ∑ r₁ ∈ dyadic R, ∑ r₂ ∈ dyadic R, ∑ s₂ ∈ dyadic S,
        ∑ n₁ ∈ dyadic N, c := by
        gcongr with q hq r₁ _ r₂ _ s₂ _ n₁ _
        exact hinner q hq n₁
    _ = (qSet a Q Q').card * ((dyadic R).card * ((dyadic R).card * ((dyadic S).card *
          ((dyadic N).card * c)))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q + 1) * ((2 * R) * ((2 * R) * ((S + 1) * ((N + 1) * c)))) := by
        gcongr
    _ ≤ 128 * N ^ 2 * R ^ 2 * S := by
        have hQc : (Q + 1) * c ≤ 8 * N := by
          simp only [c]
          have hQ0 : 0 < Q := by linarith
          have : (Q + 1) * ((N + 1) / Q + 1) = (N + 1) + (N + 1) / Q + Q + 1 := by
            field_simp; ring
          rw [this]
          have : (N + 1) / Q ≤ 4 * N := by
            rw [div_le_iff₀ hQ0]; nlinarith
          linarith
        have e : (Q + 1) * ((2 * R) * ((2 * R) * ((S + 1) * ((N + 1) * c)))) =
            ((Q + 1) * c) * ((2 * R) * (2 * R) * (S + 1) * (N + 1)) := by ring
        rw [e]
        have h2 : (2 * R) * (2 * R) * (S + 1) * (N + 1) ≤ (2 * R) * (2 * R) * (2 * S) * (2 * N) := by
          have : 0 ≤ (2 * R) * (2 * R) := by positivity
          gcongr <;> linarith
        calc _ ≤ (8 * N) * ((2 * R) * (2 * R) * (2 * S) * (2 * N)) :=
              mul_le_mul hQc h2 (by positivity) (by positivity)
          _ = 128 * N ^ 2 * R ^ 2 * S := by ring

end

end Goldbach1745928.V7.Lichtman
