import Goldbach1745928.V7.Spectral.Thm102Fourier
import Goldbach1745928.V7.Spectral.Thm102Euler
import Goldbach1745928.V7.Spectral.Thm102Test

/-!
# Spectral layer, Theorem 10.2: discrete Mellin expansion on a window (owner: yuju)

For `F` smooth on `ℝ`, vanishing on `(0, A₁) ∪ (A₂, ∞)`, and a window `a < log A₁`,
`log A₂ < b`: for `x ∈ [e^a, e^b]`,
`F(x) = ∑_{k∈ℤ} α_k x^{iωk}`, `ω = 2π/(b-a)` (`x^{iτ} = eT τ x`), with
`∑_k |α_k| (1+|k|)² ≤ wSum · (B₀ + (b-a)⁴ S)`, where `B₀ = sup_{x>0} |F|`,
`S = sup_{x>0} |θ⁴F|` (`θ = x d/dx`) and `wSum = ∑_{k∈ℤ} w_k` an absolute constant.
-/

noncomputable section

open Complex Set

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- `w 0 = 1`, `w k = 1/k²`. -/
def wK (k : ℤ) : ℝ := if k = 0 then 1 else 1 / (k : ℝ) ^ 2

lemma wK_summable : Summable wK := by
  have h := (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2))
  have h2 : Summable (fun k : ℤ => (if k = 0 then (1 : ℝ) else 0)) :=
    summable_of_ne_finset_zero (s := {0}) (by intro k hk; simp at hk; simp [hk])
  refine (h.add h2).congr ?_
  intro k; by_cases hk : k = 0 <;> simp [wK, hk]

/-- The absolute constant `∑_k w_k`. -/
def wSum : ℝ := ∑' k, wK k

lemma wK_nonneg (k : ℤ) : 0 ≤ wK k := by unfold wK; split_ifs <;> positivity

theorem mellin_expansion {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) {a b A1 A2 : ℝ}
    (hA1 : 0 < A1) (ha : a < Real.log A1) (hb : Real.log A2 < b) (hab : a < b)
    (hz : ∀ x, 0 < x → (x < A1 ∨ A2 < x) → F x = 0) {B0 S : ℝ}
    (hB0 : ∀ x, 0 < x → ‖F x‖ ≤ B0) (hS : ∀ x, 0 < x → ‖(eulerOp^[4] F) x‖ ≤ S) :
    ∃ α : ℤ → ℂ,
      (∀ x, Real.exp a ≤ x → x ≤ Real.exp b →
        HasSum (fun k : ℤ => α k * eT (2 * Real.pi * k / (b - a)) x) (F x)) ∧
      Summable (fun k : ℤ => ‖α k‖ * (1 + |(k : ℝ)|) ^ 2) ∧
      ∑' k : ℤ, ‖α k‖ * (1 + |(k : ℝ)|) ^ 2 ≤ wSum * (B0 + (b - a) ^ 4 * S) := by
  set f : ℝ → ℂ := fun ℓ => F (Real.exp ℓ) with hf
  have hfc : ContDiff ℝ (⊤ : ℕ∞) f := hF.comp Real.contDiff_exp
  have hfz : ∀ ℓ, ℓ ∉ Ioo a b → f ℓ = 0 := by
    intro ℓ hℓ
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hℓ
    apply hz _ (Real.exp_pos ℓ)
    rcases hℓ with h | h
    · left; calc Real.exp ℓ ≤ Real.exp a := Real.exp_le_exp.mpr h
        _ < A1 := by rwa [← Real.lt_log_iff_exp_lt hA1]
    · right
      have hA2 : 0 < A2 ∨ A2 ≤ 0 := lt_or_ge 0 A2
      rcases hA2 with hA2 | hA2
      · calc A2 < Real.exp b := by rwa [← Real.log_lt_iff_lt_exp hA2]
          _ ≤ Real.exp ℓ := Real.exp_le_exp.mpr h
      · exact lt_of_le_of_lt hA2 (Real.exp_pos ℓ)
  have hf4 : ∀ ℓ, ‖iteratedDeriv 4 f ℓ‖ ≤ S := by
    intro ℓ; rw [hf, iteratedDeriv_comp_exp hF 4]; exact hS _ (Real.exp_pos ℓ)
  have hf0 : ∀ ℓ, ‖f ℓ‖ ≤ B0 := fun ℓ => hB0 _ (Real.exp_pos ℓ)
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
    rw [hf] at h; simp only [Real.exp_log hx0] at h
    convert h using 2 with k
    unfold eT; congr 1; push_cast; ring_nf
  -- termwise bound
  have hterm : ∀ k : ℤ, ‖fourierCoeffOn hab f k‖ * (1 + |(k : ℝ)|) ^ 2 ≤
      (B0 + (b - a) ^ 4 * S) * wK k := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp only [wK, if_true, Int.cast_zero, abs_zero, add_zero, one_pow, mul_one]
      have := Fou.norm_coeff_le hab hf0 0
      nlinarith [mul_nonneg (pow_nonneg (by linarith : (0:ℝ) ≤ b - a) 4) hSn]
    · have h4 := Fou.norm_coeff_le_pow hab hfc hfz 4 hf4 hk
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
      have hkpos : 0 < |(k : ℝ)| := by linarith
      simp only [wK, hk, if_false]
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hba : 0 < b - a := by linarith
      have hbig : (1 + |(k : ℝ)|) ^ 2 ≤ 4 * |(k : ℝ)| ^ 2 := by nlinarith
      have e : ((b - a) / (2 * Real.pi * |(k : ℝ)|)) ^ 4 =
          (b - a) ^ 4 / ((2 * Real.pi) ^ 4 * |(k : ℝ)| ^ 4) := by
        rw [div_pow, mul_pow]
      rw [e] at h4
      have hpi4 : 16 ≤ (2 * Real.pi) ^ 4 / 4 := by
        have : (6:ℝ) ^ 4 ≤ (2 * Real.pi) ^ 4 := by gcongr; linarith
        nlinarith
      calc ‖fourierCoeffOn hab f k‖ * (1 + |(k : ℝ)|) ^ 2
          ≤ (b - a) ^ 4 / ((2 * Real.pi) ^ 4 * |(k : ℝ)| ^ 4) * S * (4 * |(k : ℝ)| ^ 2) :=
            mul_le_mul h4 hbig (by positivity) (by positivity)
        _ = (b - a) ^ 4 * S * (1 / (k : ℝ) ^ 2) / ((2 * Real.pi) ^ 4 / 4) := by
            rw [← sq_abs (k : ℝ)]; field_simp
        _ ≤ (b - a) ^ 4 * S * (1 / (k : ℝ) ^ 2) := by
            apply div_le_self (by positivity); linarith
        _ ≤ (B0 + (b - a) ^ 4 * S) * (1 / (k : ℝ) ^ 2) := by
            gcongr; linarith
  have hs : Summable (fun k : ℤ => (B0 + (b - a) ^ 4 * S) * wK k) := wK_summable.mul_left _
  have hsum : Summable (fun k : ℤ => ‖fourierCoeffOn hab f k‖ * (1 + |(k : ℝ)|) ^ 2) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hterm hs
  refine ⟨hsum, ?_⟩
  calc ∑' k : ℤ, ‖fourierCoeffOn hab f k‖ * (1 + |(k : ℝ)|) ^ 2
      ≤ ∑' k : ℤ, (B0 + (b - a) ^ 4 * S) * wK k := hsum.tsum_le_tsum hterm hs
    _ = wSum * (B0 + (b - a) ^ 4 * S) := by rw [tsum_mul_left, wSum, mul_comm]

end Thm102S

end Goldbach1745928.V7.Spectral
