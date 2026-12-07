import Goldbach1745928.V7.Spectral.LargeSieveKernel

/-!
# Spectral layer, Theorem 10.2: measurability of Eisenstein bilinear forms (owner: yuju)

Plan step (d5d).  The Eisenstein data `eis` is abstract, but the Kuznetsov formula of the
second kind asserts integrability of `t ↦ conj(eis c σ m t) eis c σ n t h(t)` for the
Gaussian `h = lsKernel 1` (spec1), which never vanishes on `ℝ`.  Hence every product
`conj(eis c σ m t) eis c σ n t` (`m, n ≥ 1`), and every `|∑_{n∼N} a_n eis c σ n t|²`, is
a.e.-strongly measurable.
-/

noncomputable section

open Finset MeasureTheory ComplexConjugate

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

lemma eis_prod_aesm {D : SpectralFamily} (h2 : KuznetsovSecondKind D) {q : ℕ} (hq : 1 ≤ q)
    {σ : SL2R} (hσ : IsScalingMatrix q σ) (c : (D q).CuspIdx) {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) :
    AEStronglyMeasurable (fun t : ℝ => conj ((D q).eis c σ m t) * (D q).eis c σ n t) := by
  obtain ⟨α, β, -, -, h⟩ := h2
  have hint := (h q hq σ hσ m n hm hn (lsKernel 1) (lsKernel_test 1 le_rfl)).2.1 c
  have hm' : AEStronglyMeasurable (fun t : ℝ => eisTerm2 (D q) σ m n (lsKernel 1) c t *
      Complex.exp ((t : ℂ) ^ 2)) :=
    hint.aestronglyMeasurable.mul (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp ((t : ℂ) ^ 2)).aestronglyMeasurable
  refine hm'.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [eisTerm2, lsKernel]
  have : Complex.exp (-((t : ℂ) ^ 2) / ((1 : ℝ) : ℂ) ^ 2) * Complex.exp ((t : ℂ) ^ 2) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [mul_assoc, this, mul_one]

/-- `|∑_{n∼N} a_n eis c σ n t|²` is a.e.-strongly measurable. -/
lemma eisLin_sq_aesm {D : SpectralFamily} (h2 : KuznetsovSecondKind D) {q : ℕ} (hq : 1 ≤ q)
    {σ : SL2R} (hσ : IsScalingMatrix q σ) (c : (D q).CuspIdx) (N : ℝ) (a : ℕ → ℂ) :
    AEStronglyMeasurable (fun t : ℝ => ‖eisLin (D q) c σ N a t‖ ^ 2) := by
  have e : (fun t : ℝ => Complex.ofReal (‖eisLin (D q) c σ N a t‖ ^ 2)) = fun t =>
      ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, (conj (a m) * a n) *
        (conj ((D q).eis c σ m t) * (D q).eis c σ n t) := by
    funext t
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm]
    unfold eisLin
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    simp only [map_mul]; ring
  have hc : AEStronglyMeasurable (fun t : ℝ => Complex.ofReal (‖eisLin (D q) c σ N a t‖ ^ 2)) := by
    rw [e]
    refine Finset.aestronglyMeasurable_fun_sum _ fun m hm => ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun n hn => ?_
    exact (eis_prod_aesm h2 hq hσ c (by simp only [dyadic, Finset.mem_Ioc] at hm; omega)
      (by simp only [dyadic, Finset.mem_Ioc] at hn; omega)).const_mul _
  have := Complex.continuous_re.comp_aestronglyMeasurable hc
  simpa only [Function.comp_def, Complex.ofReal_re] using this

end Thm102S

end Goldbach1745928.V7.Spectral
