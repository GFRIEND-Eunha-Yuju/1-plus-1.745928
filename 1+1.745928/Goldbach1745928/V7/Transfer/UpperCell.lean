import Goldbach1745928.V7.Transfer.UpperBoxMean
import Goldbach1745928.V7.Transfer.LowerFLAnalytic

/-!
# Upper certificate (A), E1: box weights

`resW_eq_prod`: `resW N ν B = ∏_i ∑_{p ∈ (N^{a_i}, N^{b_i}]} ν_N(p)`;
`tendsto_resW`: `resW N ν B → ∏ log(b_i/a_i)`;
`log_ratio_grid_le`: `log((idx+1)/idx) ≤ 1/idx`.
-/

open Filter Finset
open scoped Topology Classical

namespace Goldbach1745928.V7.Transfer

open AnalyticNumberTheory.Sieve PrimeReciprocalMass

theorem resW_eq_prod {r N : ℕ} (hN : 1 < N) (B : EBox r) (hb : ∀ i, B.b i ≤ 1) :
    resW N (goldbachNu : ℕ → ℝ) B =
      ∏ i, ∑ p ∈ exponentPrimes N (B.a i) (B.b i), localDensity N p := by
  simp_rw [← cellSum_eq hN (hb _)]
  rw [Finset.prod_univ_sum, resW, EBox.tuples_eq_pi]
  refine Finset.sum_congr rfl fun ℓ hℓ => Finset.prod_congr rfl fun i _ => ?_
  have := Fintype.mem_piFinset.mp hℓ i
  exact nu_prime (prime_of_allowed (Finset.mem_filter.mp this).1)

theorem tendsto_resW {r : ℕ} (B : EBox r) (hb : ∀ i, B.b i ≤ 1)
    (ha : ∀ i, 0 < B.a i ∧ B.a i ≤ B.b i) :
    Tendsto (fun N : ℕ => resW N (goldbachNu : ℕ → ℝ) B) atTop
      (𝓝 (∏ i, Real.log (B.b i / B.a i))) := by
  have h := tendsto_finsetProd (Finset.univ : Finset (Fin r)) fun i _ =>
    exponent_local_density_tendsto (ha i).1 (ha i).2
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  exact (resW_eq_prod hN B hb).symm

theorem log_ratio_grid_le {n idx : ℕ} (hn : 0 < n) (hidx : 0 < idx) :
    Real.log (((idx : ℝ) + 1) / n / ((idx : ℝ) / n)) ≤ 1 / idx := by
  have hi : (0 : ℝ) < idx := by exact_mod_cast hidx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show ((idx : ℝ) + 1) / n / ((idx : ℝ) / n) = 1 + 1 / idx by field_simp]
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / idx by positivity)
  linarith

/-- Limit weight of a residual grid box: at most `m₀^{-j}`. -/
theorem grid_limit_le {j n m₀ : ℕ} (hn : 0 < n) (hm₀ : 1 ≤ m₀) (idx : Fin j → ℕ)
    (hidx : ∀ i, m₀ ≤ idx i) :
    ∏ i, Real.log ((gridBox n idx).b i / (gridBox n idx).a i) ≤ (1 / (m₀ : ℝ)) ^ j := by
  have hm : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  rw [← Fin.prod_const]
  refine Finset.prod_le_prod (fun i _ => ?_) fun i _ => ?_
  · have hi : (0 : ℝ) < idx i := by exact_mod_cast (show 0 < idx i by have := hidx i; omega)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine Real.log_nonneg ?_
    simp only [gridBox]
    rw [le_div_iff₀ (by positivity), one_mul]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  · have h0 : 0 < idx i := by have := hidx i; omega
    refine (log_ratio_grid_le hn h0).trans ?_
    exact one_div_le_one_div_of_le hm (by exact_mod_cast hidx i)

end Goldbach1745928.V7.Transfer
