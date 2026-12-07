import Goldbach1745928.V7.Spectral.Thm102Mellin

/-!
# Spectral layer, Theorem 10.2: Fourier expansion in the logarithmic variable (owner: yuju)

Variant of `mellin_expansion` for a function `G` of `ℓ = log x` given directly:
`G` smooth, `G = 0` outside `(a, b)`; then for `x ∈ [e^a, e^b]`,
`G(log x) = ∑_k α_k x^{iωk}`, `ω = 2π/(b-a)`, with
`∑_k |α_k| (1+|k|)³ ≤ wSum · (sup|G| + (b-a)⁵ sup|G⁽⁵⁾|)` (`log_expansion`).
-/

noncomputable section

open Complex Set

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

theorem log_expansion {f : ℝ → ℂ} (hfc : ContDiff ℝ (⊤ : ℕ∞) f) {a b : ℝ} (hab : a < b)
    (hfz : ∀ ℓ, ℓ ∉ Ioo a b → f ℓ = 0) {B0 S : ℝ}
    (hB0 : ∀ ℓ, ‖f ℓ‖ ≤ B0) (hS : ∀ ℓ, ‖iteratedDeriv 5 f ℓ‖ ≤ S) :
    ∃ α : ℤ → ℂ,
      (∀ x, Real.exp a ≤ x → x ≤ Real.exp b →
        HasSum (fun k : ℤ => α k * eT (2 * Real.pi * k / (b - a)) x) (f (Real.log x))) ∧
      Summable (fun k : ℤ => ‖α k‖ * (1 + |(k : ℝ)|) ^ 3) ∧
      ∑' k : ℤ, ‖α k‖ * (1 + |(k : ℝ)|) ^ 3 ≤ wSum * (B0 + (b - a) ^ 5 * S) := by
  have hf4 : ∀ ℓ, ‖iteratedDeriv 5 f ℓ‖ ≤ S := hS
  have hf0 : ∀ ℓ, ‖f ℓ‖ ≤ B0 := hB0
  have hB0n : 0 ≤ B0 := (norm_nonneg _).trans (hf0 0)
  have hSn : 0 ≤ S := (norm_nonneg _).trans (hf4 0)
  -- a bound for the second derivative (compact support)
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) ?_
    intro ℓ hℓ; by_contra h; apply hℓ; apply hfz
    intro h'; exact h (Ioo_subset_Icc_self h')
  have hcs2 : HasCompactSupport (iteratedDeriv 2 f) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hcs.deriv.deriv
  obtain ⟨B2, hB2⟩ := (ContDiff.continuous_iteratedDeriv' 2 (hfc.of_le (WithTop.coe_le_coe.mpr (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤)))).bounded_above_of_compact_support
    hcs2
  refine ⟨fun k => fourierCoeffOn hab f k, ?_, ?_⟩
  · intro x hx1 hx2
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos a) hx1
    have hmem : Real.log x ∈ Icc a b :=
      ⟨(Real.le_log_iff_exp_le hx0).mpr hx1, (Real.log_le_iff_le_exp hx0).mpr hx2⟩
    have h := Fou.hasSum_expansion hab hfc hfz hB2 hmem
    convert h using 2 with k
    unfold eT; congr 1; push_cast; ring_nf
  -- termwise bound
  have hterm : ∀ k : ℤ, ‖fourierCoeffOn hab f k‖ * (1 + |(k : ℝ)|) ^ 3 ≤
      (B0 + (b - a) ^ 5 * S) * wK k := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp only [wK, if_true, Int.cast_zero, abs_zero, add_zero, one_pow, mul_one]
      have := Fou.norm_coeff_le hab hf0 0
      nlinarith [mul_nonneg (pow_nonneg (by linarith : (0:ℝ) ≤ b - a) 5) hSn]
    · have h4 := Fou.norm_coeff_le_pow hab hfc hfz 5 hf4 hk
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
      have hkpos : 0 < |(k : ℝ)| := by linarith
      simp only [wK, hk, if_false]
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hba : 0 < b - a := by linarith
      have hbig : (1 + |(k : ℝ)|) ^ 3 ≤ 8 * |(k : ℝ)| ^ 3 := by
        have : 1 + |(k : ℝ)| ≤ 2 * |(k : ℝ)| := by linarith
        calc (1 + |(k : ℝ)|) ^ 3 ≤ (2 * |(k : ℝ)|) ^ 3 := by gcongr
          _ = 8 * |(k : ℝ)| ^ 3 := by ring
      have e : ((b - a) / (2 * Real.pi * |(k : ℝ)|)) ^ 5 =
          (b - a) ^ 5 / ((2 * Real.pi) ^ 5 * |(k : ℝ)| ^ 5) := by
        rw [div_pow, mul_pow]
      rw [e] at h4
      have hpi4 : 16 ≤ (2 * Real.pi) ^ 5 / 8 := by
        have : (6:ℝ) ^ 5 ≤ (2 * Real.pi) ^ 5 := by gcongr; linarith
        nlinarith
      calc ‖fourierCoeffOn hab f k‖ * (1 + |(k : ℝ)|) ^ 3
          ≤ (b - a) ^ 5 / ((2 * Real.pi) ^ 5 * |(k : ℝ)| ^ 5) * S * (8 * |(k : ℝ)| ^ 3) :=
            mul_le_mul h4 hbig (by positivity) (by positivity)
        _ = (b - a) ^ 5 * S * (1 / (k : ℝ) ^ 2) / ((2 * Real.pi) ^ 5 / 8) := by
            rw [← sq_abs (k : ℝ)]; field_simp
        _ ≤ (b - a) ^ 5 * S * (1 / (k : ℝ) ^ 2) := by
            apply div_le_self (by positivity); linarith
        _ ≤ (B0 + (b - a) ^ 5 * S) * (1 / (k : ℝ) ^ 2) := by
            gcongr; linarith
  have hs : Summable (fun k : ℤ => (B0 + (b - a) ^ 5 * S) * wK k) := wK_summable.mul_left _
  have hsum : Summable (fun k : ℤ => ‖fourierCoeffOn hab f k‖ * (1 + |(k : ℝ)|) ^ 3) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hterm hs
  refine ⟨hsum, ?_⟩
  calc ∑' k : ℤ, ‖fourierCoeffOn hab f k‖ * (1 + |(k : ℝ)|) ^ 3
      ≤ ∑' k : ℤ, (B0 + (b - a) ^ 5 * S) * wK k := hsum.tsum_le_tsum hterm hs
    _ = wSum * (B0 + (b - a) ^ 5 * S) := by rw [tsum_mul_left, wSum, mul_comm]

end Thm102S

end Goldbach1745928.V7.Spectral
