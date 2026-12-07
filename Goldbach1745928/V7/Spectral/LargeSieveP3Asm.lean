import Goldbach1745928.V7.Spectral.LargeSieveP3Exp
import Goldbach1745928.V7.Spectral.LargeSieveP3Ram

/-!
# P3 leaf: bounding the expansion (spec1)

Split `∑_{x₁,x₂}` into the diagonal (a Ramanujan sum times `C(0, β)`) and the off-diagonal
(`x̄₁ - x̄₂ = k` with `0 < |k| < c`).
-/

open Finset Complex

namespace Goldbach1745928.V7.Spectral.P3

lemma invMod_inj {c x1 x2 : ℕ} (hc : 0 < c) (h1 : x1 ∈ unitsBelow c) (h2 : x2 ∈ unitsBelow c)
    (h : invMod x1 c = invMod x2 c) : x1 = x2 := by
  have : NeZero c := ⟨hc.ne'⟩
  simp only [unitsBelow, mem_filter, mem_range] at h1 h2
  have e1 := Kl.inv_mul c x1 hc h1.2
  have e2 := Kl.inv_mul c x2 hc h2.2
  rw [h] at e1
  have : (x1 : ZMod c) = x2 := by
    calc (x1 : ZMod c) = x1 * (((invMod x2 c : ℕ) : ZMod c) * x2) := by
          rw [mul_comm ((invMod x2 c : ℕ) : ZMod c), e2, mul_one]
      _ = (x1 * ((invMod x2 c : ℕ) : ZMod c)) * x2 := by ring
      _ = x2 := by rw [e1, one_mul]
  have := congrArg ZMod.val this
  rwa [ZMod.val_cast_of_lt h1.1, ZMod.val_cast_of_lt h2.1] at this

lemma invMod_diff {c x1 x2 : ℕ} (hc : 0 < c) (h1 : x1 ∈ unitsBelow c) (h2 : x2 ∈ unitsBelow c)
    (hne : x1 ≠ x2) :
    ((invMod x1 c : ℤ) - (invMod x2 c : ℤ)) ≠ 0 ∧
      |(invMod x1 c : ℤ) - (invMod x2 c : ℤ)| < c := by
  have l1 := Kl.invMod_lt c x1 hc
  have l2 := Kl.invMod_lt c x2 hc
  refine ⟨fun h => hne (invMod_inj hc h1 h2 (by omega)), ?_⟩
  rw [abs_lt]; constructor <;> omega

/-- Diagonal/off-diagonal split of the `x`-sums. -/
theorem xsum_bound (c : ℕ) (hc : 0 < c) (m1 m2 : ℤ) (F : ℤ → ℂ) {Eoff : ℝ} (hE : 0 ≤ Eoff)
    (hoff : ∀ k : ℤ, k ≠ 0 → |k| < c → ‖F k‖ ≤ Eoff) :
    ‖∑ x1 ∈ unitsBelow c, ∑ x2 ∈ unitsBelow c,
        eAdd (((m1 : ℝ) * x1 - (m2 : ℝ) * x2) / c) * F ((invMod x1 c : ℤ) - (invMod x2 c : ℤ))‖ ≤
      (c : ℝ) ^ 2 * Eoff +
        (∑ e ∈ c.divisors.filter (· ∣ (m1 - m2).natAbs), (e : ℝ)) * ‖F 0‖ := by
  have hsplit : ∀ x1 ∈ unitsBelow c, ∑ x2 ∈ unitsBelow c,
      eAdd (((m1 : ℝ) * x1 - (m2 : ℝ) * x2) / c) * F ((invMod x1 c : ℤ) - (invMod x2 c : ℤ)) =
      eAdd ((x1 : ℝ) * ((m1 - m2 : ℤ) : ℝ) / c) * F 0 +
      ∑ x2 ∈ (unitsBelow c).erase x1,
        eAdd (((m1 : ℝ) * x1 - (m2 : ℝ) * x2) / c) * F ((invMod x1 c : ℤ) - (invMod x2 c : ℤ)) := by
    intro x1 hx1
    rw [← add_sum_erase _ _ hx1, sub_self,
      show ((m1 : ℝ) * x1 - m2 * x1) / c = (x1 : ℝ) * ((m1 - m2 : ℤ) : ℝ) / c by push_cast; ring]
  rw [sum_congr rfl hsplit, sum_add_distrib, ← sum_mul]
  refine (norm_add_le _ _).trans ?_
  rw [add_comm]
  refine add_le_add ?_ ?_
  · refine (norm_sum_le _ _).trans ?_
    have hcard : ((unitsBelow c).card : ℝ) ≤ c := by
      have : (unitsBelow c).card ≤ c := by
        unfold unitsBelow; exact (card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    have hin : ∀ x1 ∈ unitsBelow c, ‖∑ x2 ∈ (unitsBelow c).erase x1,
        eAdd (((m1 : ℝ) * x1 - (m2 : ℝ) * x2) / c) *
          F ((invMod x1 c : ℤ) - (invMod x2 c : ℤ))‖ ≤ ((unitsBelow c).erase x1).card * Eoff := by
      intro x1 hx1
      refine (norm_sum_le _ _).trans ?_
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun x2 hx2 => ?_
      rw [norm_mul, Kl.norm_eAdd, one_mul]
      obtain ⟨h0, hlt⟩ := invMod_diff hc hx1 (mem_of_mem_erase hx2) (ne_of_mem_erase hx2).symm
      exact hoff _ h0 hlt
    refine (sum_le_sum hin).trans ?_
    calc ∑ x1 ∈ unitsBelow c, (((unitsBelow c).erase x1).card : ℝ) * Eoff
        ≤ ∑ x1 ∈ unitsBelow c, (c : ℝ) * Eoff := by
          refine sum_le_sum fun x1 _ => mul_le_mul_of_nonneg_right ?_ hE
          exact (Nat.cast_le.mpr (card_erase_le)).trans hcard
      _ ≤ (c : ℝ) ^ 2 * Eoff := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, sq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity)) hE
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact ramanujan_int_le c hc (m1 - m2)

/-- The P3 bilinear form. -/
noncomputable def P3form (c : ℕ) (θ' : ℝ) (Mu Mv : Finset ℤ) (u v : ℤ → ℂ) : ℂ :=
  ∑ m ∈ Mu, ∑ n ∈ Mv, u m * v n * kloosterman m n c * eAdd (θ' * Real.sqrt m * Real.sqrt n)

lemma P3form_eq (c : ℕ) (θ' : ℝ) (Mu Mv : Finset ℤ) (u v : ℤ → ℂ) :
    P3form c θ' Mu Mv u v = ∑ n ∈ Mv, v n * Lsum c θ' Mu u n := by
  unfold P3form Lsum
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun m _ => ?_; ring

/-- **Abstract P3**: Cauchy–Schwarz in `n` with the smooth majorant `η`, expansion, and the
diagonal/off-diagonal split. -/
theorem p3_abstract (c : ℕ) (hc : 0 < c) (θ' : ℝ) {Mu Mv R : Finset ℤ} (hMR : Mv ⊆ R)
    (u v : ℤ → ℂ) {η : ℤ → ℝ} (hη0 : ∀ n ∈ R, 0 ≤ η n) (hη1 : ∀ n ∈ Mv, 1 ≤ η n)
    {Eoff : ℝ} (hE : 0 ≤ Eoff) (Ed : ℤ → ℤ → ℝ)
    (hoff : ∀ m1 ∈ Mu, ∀ m2 ∈ Mu, ∀ k : ℤ, k ≠ 0 → |k| < c →
      ‖Csum c R η k (θ' * (Real.sqrt m1 - Real.sqrt m2))‖ ≤ Eoff)
    (hdiag : ∀ m1 ∈ Mu, ∀ m2 ∈ Mu, ‖Csum c R η 0 (θ' * (Real.sqrt m1 - Real.sqrt m2))‖ ≤ Ed m1 m2) :
    ‖P3form c θ' Mu Mv u v‖ ^ 2 ≤ (∑ n ∈ Mv, ‖v n‖ ^ 2) *
      ∑ m1 ∈ Mu, ∑ m2 ∈ Mu, ‖u m1‖ * ‖u m2‖ * ((c : ℝ) ^ 2 * Eoff +
        (∑ e ∈ c.divisors.filter (· ∣ (m1 - m2).natAbs), (e : ℝ)) * Ed m1 m2) := by
  set L := Lsum c θ' Mu u
  have h1 : ‖P3form c θ' Mu Mv u v‖ ^ 2 ≤ (∑ n ∈ Mv, ‖v n‖ ^ 2) * ∑ n ∈ Mv, ‖L n‖ ^ 2 := by
    rw [P3form_eq]
    have hn : ‖∑ n ∈ Mv, v n * L n‖ ≤ ∑ n ∈ Mv, ‖v n‖ * ‖L n‖ :=
      (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun n _ => norm_mul _ _))
    calc ‖∑ n ∈ Mv, v n * L n‖ ^ 2 ≤ (∑ n ∈ Mv, ‖v n‖ * ‖L n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 : ∑ n ∈ Mv, ‖L n‖ ^ 2 ≤ ∑ n ∈ R, η n * ‖L n‖ ^ 2 := by
    calc ∑ n ∈ Mv, ‖L n‖ ^ 2 ≤ ∑ n ∈ Mv, η n * ‖L n‖ ^ 2 :=
          sum_le_sum fun n hn => le_mul_of_one_le_left (by positivity) (hη1 n hn)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hMR fun n hn _ =>
          mul_nonneg (hη0 n hn) (by positivity)
  have h3 : ∑ n ∈ R, η n * ‖L n‖ ^ 2 =
      ‖∑ n ∈ R, (η n : ℂ) * (L n * (starRingEnd ℂ) (L n))‖ := by
    have : ∑ n ∈ R, (η n : ℂ) * (L n * (starRingEnd ℂ) (L n)) =
        ((∑ n ∈ R, η n * ‖L n‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine sum_congr rfl fun n _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact sum_nonneg fun n hn => mul_nonneg (hη0 n hn) (by positivity)
  have h4 : ‖∑ n ∈ R, (η n : ℂ) * (L n * (starRingEnd ℂ) (L n))‖ ≤
      ∑ m1 ∈ Mu, ∑ m2 ∈ Mu, ‖u m1‖ * ‖u m2‖ * ((c : ℝ) ^ 2 * Eoff +
        (∑ e ∈ c.divisors.filter (· ∣ (m1 - m2).natAbs), (e : ℝ)) * Ed m1 m2) := by
    rw [expand_eq]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m1 hm1 => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun m2 hm2 => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (xsum_bound c hc m1 m2 _ hE (hoff m1 hm1 m2 hm2)).trans ?_
    gcongr
    exact hdiag m1 hm1 m2 hm2
  calc ‖P3form c θ' Mu Mv u v‖ ^ 2 ≤ (∑ n ∈ Mv, ‖v n‖ ^ 2) * ∑ n ∈ Mv, ‖L n‖ ^ 2 := h1
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => by positivity)
      exact h2.trans (h3.le.trans h4)

end Goldbach1745928.V7.Spectral.P3
