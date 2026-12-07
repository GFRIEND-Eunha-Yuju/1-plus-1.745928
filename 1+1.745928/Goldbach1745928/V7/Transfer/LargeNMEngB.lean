import Goldbach1745928.V7.Transfer.LargeNMRough
import Goldbach1745928.V7.Transfer.LargeNMRect

/-!
# V7 `lem:no-medium-slot`: helper lemmas for `eng_main` (bounds)

* `raw_nonneg`, `raw_le_log`, `raw_shift_mono`: the non-Möbius slot weights.
* `eng_term`: one rectangle `u·[a₁,a₁+L₁)·[a₂,a₂+L₂)` via a rectangle bound.
* `abs_lamT_double_le`: summing over the two truncated Möbius variables.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem raw_nonneg {k : SlotKind} (hk : k ≠ .mob) (n : ℕ) : 0 ≤ k.raw n := by
  cases k
  · simp [SlotKind.raw]
  · exact absurd rfl hk
  · simp only [SlotKind.raw]; exact Real.log_natCast_nonneg n

theorem raw_le_log {k : SlotKind} (hk : k ≠ .mob) {n M : ℕ} (hn : 1 ≤ n) (hM : n ≤ M) :
    k.raw n ≤ 1 + Real.log M := by
  have hl : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  cases k
  · simp only [SlotKind.raw]; linarith
  · exact absurd rfl hk
  · simp only [SlotKind.raw]
    have : Real.log n ≤ Real.log M :=
      Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hM)
    linarith

theorem raw_shift_mono {k : SlotKind} (hk : k ≠ .mob) {e a : ℕ} (he : 1 ≤ e) (ha : 1 ≤ a) :
    Monotone fun i => k.raw (e * (a + i)) := by
  intro i j hij
  cases k
  · simp [SlotKind.raw]
  · exact absurd rfl hk
  · simp only [SlotKind.raw]
    have h1 : 1 ≤ e * (a + i) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2 : e * (a + i) ≤ e * (a + j) := Nat.mul_le_mul_left e (by omega)
    exact Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem eng_term (N Q : ℕ) (c : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) {k₁ k₂ : SlotKind}
    (hk₁ : k₁ ≠ .mob) (hk₂ : k₂ ≠ .mob) (u a₁ a₂ e₁ e₂ L₁ L₂ : ℕ)
    (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hrect : ∀ (w v : ℕ → ℝ), Monotone w → Monotone v → 0 ≤ w 0 → 0 ≤ v 0 →
      |∑ d ∈ Icc 1 Q, c d * ∑ i ∈ range L₁, ∑ j ∈ range L₂,
          w i * (v j * kern N d (u * (a₁ + i) * (a₂ + j)))| ≤ K * w L₁ * v L₂)
    (hbox : 0 < L₁ → 0 < L₂ → e₁ * (a₁ + L₁) ≤ 2 * N ∧ e₂ * (a₂ + L₂) ≤ 2 * N) :
    |∑ d ∈ Icc 1 Q, c d * ∑ i ∈ range L₁, ∑ j ∈ range L₂,
        k₁.raw (e₁ * (a₁ + i)) * (k₂.raw (e₂ * (a₂ + j)) * kern N d (u * (a₁ + i) * (a₂ + j)))| ≤
      K * (1 + Real.log (2 * N)) ^ 2 := by
  have hX : 0 ≤ 1 + Real.log (2 * N) := by
    have := Real.log_natCast_nonneg (2 * N); push_cast at this; linarith
  rcases Nat.eq_zero_or_pos L₁ with h1 | h1
  · subst h1; simp only [range_zero, sum_empty, mul_zero, sum_const_zero, abs_zero]
    positivity
  rcases Nat.eq_zero_or_pos L₂ with h2 | h2
  · subst h2; simp only [range_zero, sum_empty, sum_const_zero, mul_zero, abs_zero]
    positivity
  obtain ⟨hb1, hb2⟩ := hbox h1 h2
  refine (hrect _ _ (raw_shift_mono hk₁ he₁ ha₁) (raw_shift_mono hk₂ he₂ ha₂)
    (raw_nonneg hk₁ _) (raw_nonneg hk₂ _)).trans ?_
  have hw1 : k₁.raw (e₁ * (a₁ + L₁)) ≤ 1 + Real.log (2 * N) := by
    have := raw_le_log hk₁ (n := e₁ * (a₁ + L₁)) (M := 2 * N)
      (Nat.one_le_iff_ne_zero.2 (by positivity)) hb1
    push_cast at this; exact this
  have hw2 : k₂.raw (e₂ * (a₂ + L₂)) ≤ 1 + Real.log (2 * N) := by
    have := raw_le_log hk₂ (n := e₂ * (a₂ + L₂)) (M := 2 * N)
      (Nat.one_le_iff_ne_zero.2 (by positivity)) hb2
    push_cast at this; exact this
  rw [mul_assoc, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hw1 hw2 (raw_nonneg hk₂ _) hX) hK

theorem abs_lamT_double_le (z : ℝ) {E : ℝ} (hE : 0 ≤ E) (s₁ s₂ : Finset ℕ) (K : ℝ) (hK : 0 ≤ K)
    (T : ℕ → ℕ → ℝ) (hT : ∀ e₁ ∈ s₁, ∀ e₂ ∈ s₂, |T e₁ e₂| ≤ K) :
    |∑ e₁ ∈ s₁, ∑ e₂ ∈ s₂, lamT z E e₁ * lamT z E e₂ * T e₁ e₂| ≤ E ^ 2 * K := by
  calc |∑ e₁ ∈ s₁, ∑ e₂ ∈ s₂, lamT z E e₁ * lamT z E e₂ * T e₁ e₂|
      ≤ ∑ e₁ ∈ s₁, ∑ e₂ ∈ s₂, |lamT z E e₁| * |lamT z E e₂| * K := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e₁ h₁ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e₂ h₂ => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hT e₁ h₁ e₂ h₂) (by positivity)
    _ = (∑ e₁ ∈ s₁, |lamT z E e₁|) * (∑ e₂ ∈ s₂, |lamT z E e₂|) * K := by
        rw [sum_mul_sum, sum_mul]
        refine sum_congr rfl fun e₁ _ => ?_
        rw [sum_mul]
    _ ≤ E * E * K := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        exact mul_le_mul (sum_abs_lamT_le z hE s₁) (sum_abs_lamT_le z hE s₂)
          (sum_nonneg fun _ _ => abs_nonneg _) hE
    _ = E ^ 2 * K := by ring

end Goldbach1745928.V7.Transfer
