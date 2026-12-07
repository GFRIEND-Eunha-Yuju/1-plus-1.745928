import Mathlib

/-!
# Exceptional spectrum: abstract summation lemmas (owner: spec2)
-/

noncomputable section

open Finset Filter Topology

namespace Goldbach1745928.V7.Spectral

lemma norm_tsum_le_of_finset {ι : Type*} {f : ι → ℂ} (hf : Summable f) {B : ℝ}
    (hB : ∀ G : Finset ι, ∑ j ∈ G, ‖f j‖ ≤ B) : ‖∑' j, f j‖ ≤ B := by
  have ht := hf.hasSum.norm
  refine le_of_tendsto' ht fun G => (norm_sum_le _ _).trans (hB G)

lemma abs_sgn_re_le {sgn : ℝ} (hs : sgn = 1 ∨ sgn = -1) (z : ℂ) : |sgn * z.re| ≤ ‖z‖ := by
  rcases hs with rfl | rfl <;> simp [Complex.abs_re_le_norm]

/-- Positive part of a summable family dominated by the full sum plus the norm of the rest. -/
lemma sum_pos_part_le {ι : Type*} {f : ι → ℂ} (hf : Summable f) (P : ι → Prop)
    [DecidablePred P] {sgn : ℝ} (hs : sgn = 1 ∨ sgn = -1)
    (hP : ∀ j, P j → 0 ≤ sgn * (f j).re) {B : ℝ}
    (hB : ∀ G : Finset ι, ∑ j ∈ G.filter (fun j => ¬ P j), ‖f j‖ ≤ B) (F : Finset ι) :
    ∑ j ∈ F.filter P, sgn * (f j).re ≤ sgn * (∑' j, f j).re + B := by
  have ht : Tendsto (fun G : Finset ι => sgn * (∑ j ∈ G, f j).re) atTop
      (𝓝 (sgn * (∑' j, f j).re)) :=
    ((Complex.continuous_re.tendsto _).comp hf.hasSum).const_mul sgn
  have hev : ∀ᶠ G : Finset ι in atTop,
      ∑ j ∈ F.filter P, sgn * (f j).re - B ≤ sgn * (∑ j ∈ G, f j).re := by
    filter_upwards [eventually_ge_atTop F] with G hG
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not G P]
    have h1 : ∑ j ∈ F.filter P, sgn * (f j).re ≤ ∑ j ∈ G.filter P, sgn * (f j).re :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hG)
        fun j hj _ => hP j (Finset.mem_filter.mp hj).2
    have h2 : -B ≤ ∑ j ∈ G.filter (fun j => ¬ P j), sgn * (f j).re := by
      have := hB G
      have h3 : -(∑ j ∈ G.filter (fun j => ¬ P j), ‖f j‖) ≤
          ∑ j ∈ G.filter (fun j => ¬ P j), sgn * (f j).re := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun j _ => neg_le_of_abs_le (abs_sgn_re_le hs (f j))
      linarith
    linarith
  have := ge_of_tendsto ht hev
  linarith

/-- `X^θ (μ N^{1+ε(1-θ)}) = (μNX)^θ (μN^{1+ε})^{1-θ}`. -/
lemma rpow_split {μ N X θ ε : ℝ} (hμ : 0 < μ) (hN : 0 < N) (hX : 0 < X) :
    X ^ θ * (μ * N ^ (1 + ε * (1 - θ))) =
      (μ * N * X) ^ θ * (μ * N ^ (1 + ε)) ^ (1 - θ) := by
  rw [Real.mul_rpow (by positivity) hX.le, Real.mul_rpow hμ.le hN.le,
    Real.mul_rpow hμ.le (by positivity), ← Real.rpow_mul hN.le]
  have e1 : μ = μ ^ θ * μ ^ (1 - θ) := by
    rw [← Real.rpow_add hμ]; simp
  have e2 : N ^ (1 + ε * (1 - θ)) = N ^ θ * N ^ ((1 + ε) * (1 - θ)) := by
    rw [← Real.rpow_add hN]; ring_nf
  rw [e2]
  conv_lhs => rw [e1]
  ring

end Goldbach1745928.V7.Spectral
