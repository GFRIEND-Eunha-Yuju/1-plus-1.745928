import Goldbach1745928.V7.Spectral.Thm102LogExp
import Goldbach1745928.V7.Spectral.Thm102EulerLow
import Goldbach1745928.V7.Spectral.Thm102UBound

/-!
# Spectral layer, Theorem 10.2: windowed Mellin expansion (owner: yuju)

`windowed_expansion`: if `f` is smooth and `|x^p f^{(p)}(x)| ≤ A` (`p ≤ 5`) for
`x ∈ [e^{ℓ₀-4}, e^{ℓ₀+4}]`, then on `[e^{ℓ₀-3}, e^{ℓ₀+3}]`,
`f(ξ) = ∑_k β_k ξ^{2πik/10}` with `∑_k |β_k| (1+|k|)³ ≤ K_w A`, `K_w` absolute.
No support condition on `f`: it is multiplied by a fixed bump in `log ξ` (`ContDiffBump`).
This is used for `v̂`, which is not compactly supported.
-/

noncomputable section

open Complex Set

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- The fixed bump: `1` on `[-3, 3]`, support `(-4, 4)`. -/
def bumpE : ContDiffBump (0 : ℝ) := ⟨3, 4, by norm_num, by norm_num⟩

/-- Its complexification. -/
def bumpC (y : ℝ) : ℂ := ((bumpE : ℝ → ℝ) y : ℂ)

lemma bumpC_contDiff : ContDiff ℝ (⊤ : ℕ∞) bumpC :=
  Complex.ofRealCLM.contDiff.comp bumpE.contDiff

lemma tsupport_bumpC : tsupport bumpC ⊆ Metric.closedBall 0 4 := by
  have : tsupport bumpC ⊆ tsupport (bumpE : ℝ → ℝ) := by
    apply closure_mono
    intro y hy; simp only [Function.mem_support, bumpC, ne_eq, Complex.ofReal_eq_zero] at hy ⊢
    exact hy
  rw [bumpE.tsupport_eq] at this
  exact this

lemma bumpC_deriv_bound : ∃ BE : ℝ, 0 ≤ BE ∧ ∀ k : ℕ, k ≤ 5 → ∀ y,
    ‖iteratedDeriv k bumpC y‖ ≤ BE := by
  have hcs : HasCompactSupport bumpC :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 4) (isClosed_tsupport _) tsupport_bumpC
  have h : ∀ k : ℕ, ∃ B : ℝ, ∀ y, ‖iteratedDeriv k bumpC y‖ ≤ B := by
    intro k
    have hc : Continuous (iteratedDeriv k bumpC) :=
      bumpC_contDiff.continuous_iteratedDeriv k (by exact_mod_cast le_top)
    have hs : HasCompactSupport (iteratedDeriv k bumpC) := by
      induction k with
      | zero => simpa using hcs
      | succ k ih =>
        rw [iteratedDeriv_succ]
        exact (ih (bumpC_contDiff.continuous_iteratedDeriv k (by exact_mod_cast le_top))).deriv
    simpa using hc.norm.bounded_above_of_compact_support hs.norm
  choose Bf hBf using h
  refine ⟨∑ k ∈ Finset.range 6, |Bf k|, by positivity, fun k hk y => ?_⟩
  calc ‖iteratedDeriv k bumpC y‖ ≤ |Bf k| := (hBf k y).trans (le_abs_self _)
    _ ≤ ∑ k ∈ Finset.range 6, |Bf k| :=
      Finset.single_le_sum (f := fun k => |Bf k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))

lemma bumpC_eq_one {y : ℝ} (hy : |y| ≤ 3) : bumpC y = 1 := by
  have : (bumpE : ℝ → ℝ) y = 1 :=
    bumpE.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hy)
  simp [bumpC, this]

lemma bumpC_norm_le (y : ℝ) : ‖bumpC y‖ ≤ 1 := by
  rw [bumpC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bumpE.nonneg]
  exact bumpE.le_one

theorem windowed_expansion : ∃ Kw : ℝ, 0 ≤ Kw ∧ ∀ f : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f →
    ∀ ℓ0 A : ℝ, (∀ x, Real.exp (ℓ0 - 4) ≤ x → x ≤ Real.exp (ℓ0 + 4) → ∀ p : ℕ, p ≤ 5 →
      ‖(x : ℂ) ^ p * iteratedDeriv p f x‖ ≤ A) →
    ∃ β : ℤ → ℂ,
      (∀ ξ, Real.exp (ℓ0 - 3) ≤ ξ → ξ ≤ Real.exp (ℓ0 + 3) →
        HasSum (fun k : ℤ => β k * eT (2 * Real.pi * k / 10) ξ) (f ξ)) ∧
      Summable (fun k : ℤ => ‖β k‖ * (1 + |(k : ℝ)|) ^ 3) ∧
      ∑' k : ℤ, ‖β k‖ * (1 + |(k : ℝ)|) ^ 3 ≤ Kw * A := by
  obtain ⟨BE, hBE0, hBE⟩ := bumpC_deriv_bound
  have hw : 0 ≤ wSum := tsum_nonneg wK_nonneg
  refine ⟨wSum * (1 + 10 ^ 5 * (1664 * BE)), by positivity, ?_⟩
  intro f hf ℓ0 A hA
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA (Real.exp ℓ0)
    (Real.exp_le_exp.2 (by linarith)) (Real.exp_le_exp.2 (by linarith)) 0 (by norm_num))
  set G : ℝ → ℂ := fun ℓ => f (Real.exp ℓ) * bumpC (ℓ - ℓ0) with hG
  have hfe : ContDiff ℝ (⊤ : ℕ∞) (fun ℓ => f (Real.exp ℓ)) := hf.comp Real.contDiff_exp
  have hEc : ContDiff ℝ (⊤ : ℕ∞) (fun ℓ => bumpC (ℓ - ℓ0)) :=
    bumpC_contDiff.comp (contDiff_id.sub contDiff_const)
  have hGc : ContDiff ℝ (⊤ : ℕ∞) G := hfe.mul hEc
  have hball : ∀ ℓ, ℓ ∈ Metric.closedBall ℓ0 4 ↔ |ℓ - ℓ0| ≤ 4 := fun ℓ => by
    rw [Metric.mem_closedBall, Real.dist_eq]
  have hout : ∀ ℓ, ℓ ∉ Metric.closedBall ℓ0 4 → ∀ k,
      iteratedDeriv k (fun ℓ => bumpC (ℓ - ℓ0)) ℓ = 0 := by
    intro ℓ hℓ k
    rw [iteratedDeriv_comp_sub_const]
    apply iteratedDeriv_eq_zero_of_not_mem_tsupport
    intro h; apply hℓ
    have := tsupport_bumpC h
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    exact (hball ℓ).2 this
  have hin : ∀ ℓ, ℓ ∈ Metric.closedBall ℓ0 4 →
      Real.exp (ℓ0 - 4) ≤ Real.exp ℓ ∧ Real.exp ℓ ≤ Real.exp (ℓ0 + 4) := by
    intro ℓ hℓ
    have := abs_le.1 ((hball ℓ).1 hℓ)
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  have hz : ∀ ℓ, ℓ ∉ Ioo (ℓ0 - 5) (ℓ0 + 5) → G ℓ = 0 := by
    intro ℓ hℓ
    have hnb : ℓ ∉ Metric.closedBall ℓ0 4 := by
      intro h; apply hℓ; have := abs_le.1 ((hball ℓ).1 h); constructor <;> linarith
    have := hout ℓ hnb 0
    simp only [iteratedDeriv_zero] at this
    simp [hG, this]
  have hB0 : ∀ ℓ, ‖G ℓ‖ ≤ A := by
    intro ℓ
    by_cases hℓ : ℓ ∈ Metric.closedBall ℓ0 4
    · obtain ⟨e1, e2⟩ := hin ℓ hℓ
      have h0 := hA _ e1 e2 0 (by norm_num)
      simp only [pow_zero, one_mul, iteratedDeriv_zero] at h0
      rw [hG, norm_mul]
      calc ‖f (Real.exp ℓ)‖ * ‖bumpC (ℓ - ℓ0)‖ ≤ A * 1 :=
            mul_le_mul h0 (bumpC_norm_le _) (norm_nonneg _) hA0
        _ = A := mul_one A
    · have := hout ℓ hℓ 0
      simp only [iteratedDeriv_zero] at this
      simp [hG, this, hA0]
  have hS : ∀ ℓ, ‖iteratedDeriv 5 G ℓ‖ ≤ 1664 * BE * A := by
    intro ℓ
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (norm_iteratedFDeriv_mul_le hfe hEc ℓ (WithTop.coe_le_coe.mpr (le_top : ((5 : ℕ) : ℕ∞) ≤ ⊤))).trans ?_
    simp_rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    by_cases hℓ : ℓ ∈ Metric.closedBall ℓ0 4
    · obtain ⟨e1, e2⟩ := hin ℓ hℓ
      calc ∑ i ∈ Finset.range (5 + 1), ((Nat.choose 5 i : ℕ) : ℝ) *
            ‖iteratedDeriv i (fun ℓ => f (Real.exp ℓ)) ℓ‖ *
            ‖iteratedDeriv (5 - i) (fun ℓ => bumpC (ℓ - ℓ0)) ℓ‖
          ≤ ∑ i ∈ Finset.range (5 + 1), ((Nat.choose 5 i : ℕ) : ℝ) * (52 * A) * BE := by
            apply Finset.sum_le_sum
            intro i hi
            have hi4 : i ≤ 5 := by simp at hi; omega
            have t1 : ‖iteratedDeriv i (fun ℓ => f (Real.exp ℓ)) ℓ‖ ≤ 52 * A := by
              rw [iteratedDeriv_comp_exp hf i]
              exact eulerOp_iter_bound hf (hA _ e1 e2) i hi4
            have t2 : ‖iteratedDeriv (5 - i) (fun ℓ => bumpC (ℓ - ℓ0)) ℓ‖ ≤ BE := by
              rw [iteratedDeriv_comp_sub_const]; exact hBE _ (by omega) _
            gcongr
        _ = 1664 * BE * A := by
            simp [Finset.sum_range_succ, Nat.choose]; ring
    · have : ∀ i ∈ Finset.range (5 + 1), ((Nat.choose 5 i : ℕ) : ℝ) *
          ‖iteratedDeriv i (fun ℓ => f (Real.exp ℓ)) ℓ‖ *
          ‖iteratedDeriv (5 - i) (fun ℓ => bumpC (ℓ - ℓ0)) ℓ‖ = 0 := by
        intro i _; rw [hout ℓ hℓ, norm_zero, mul_zero]
      rw [Finset.sum_eq_zero this]; positivity
  obtain ⟨β, h1, h2, h3⟩ := log_expansion hGc (a := ℓ0 - 5) (b := ℓ0 + 5) (by linarith) hz hB0 hS
  have hb : (ℓ0 + 5) - (ℓ0 - 5) = (10 : ℝ) := by ring
  rw [hb] at h1 h3
  refine ⟨β, ?_, h2, ?_⟩
  · intro ξ hξ1 hξ2
    have hξ0 : 0 < ξ := lt_of_lt_of_le (Real.exp_pos _) hξ1
    have := h1 ξ (le_trans (Real.exp_le_exp.2 (by linarith)) hξ1)
      (hξ2.trans (Real.exp_le_exp.2 (by linarith)))
    have l1 := (Real.le_log_iff_exp_le hξ0).2 hξ1
    have l2 := (Real.log_le_iff_le_exp hξ0).2 hξ2
    have hlog : |Real.log ξ - ℓ0| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
    simpa [hG, Real.exp_log hξ0, bumpC_eq_one hlog] using this
  · refine h3.trans (le_of_eq ?_)
    ring

end Thm102S

end Goldbach1745928.V7.Spectral
