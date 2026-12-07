import Goldbach1745928.V7.Spectral.LargeSieveL8E

/-!
# L8f: restricted cosine sums and the unified difference bound

`‖∑∑ ā a ∑'_{γ>T} γ⁻¹ S (cosW θ − cosW 1)‖ ≤ 4C(1 + 16πN/T) μ N^{1+δ} (θ−1) θ^δ ‖a‖²`
for all `θ ≥ 1`.
-/

noncomputable section

open Finset ComplexConjugate AnalyticNumberTheory.LargeSieve

namespace Goldbach1745928.V7.Spectral

/-- The restricted cosine term. -/
def rTerm (q : ℕ) (σ : SL2R) (T θ : ℝ) (m n : ℤ) (γ : ℝ) : ℂ :=
  if T < γ then (((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * cosW θ m n γ else 0

lemma summable_rTerm {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (T θ : ℝ) (m n : ℤ) :
    Summable (fun γ : modulusSet q σ σ => rTerm q σ T θ m n γ) := by
  refine Summable.of_norm_bounded (summable_cos_term hq hσ hll hdi θ m n).norm fun γ => ?_
  unfold rTerm
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; positivity

lemma dTerm_eq (q : ℕ) (σ : SL2R) (T θ : ℝ) (m n : ℤ) (γ : ℝ) :
    dTerm q σ T θ m n γ = rTerm q σ T θ m n γ - rTerm q σ T 1 m n γ := by
  unfold dTerm rTerm; split_ifs <;> ring

theorem sigmaR_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 / 2 ≤ N → ∀ T : ℝ,
      ∀ θ : ℝ, 1 ≤ θ → ∀ a : ℕ → ℂ,
        ‖∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
            ∑' γ : modulusSet q σ σ, rTerm q σ T θ m n γ‖ ≤
          C * μ * (θ * N) ^ (1 + δ) * l2sq N a := by
  obtain ⟨C, hC0, hC⟩ := block_sum_le δ hδ hδ1
  refine ⟨C, hC0, fun q σ μ hc N hN T θ hθ1 a => ?_⟩
  obtain ⟨hq, hσ, hll, hdi⟩ := lichtmanCusp_props hc
  rw [lichtmanCusp_mu hc]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set g : ℝ → ℂ := fun γ => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
    rTerm q σ T θ m n γ with hg
  have hsm := fun (m n : ℕ) => summable_rTerm hq hσ hll hdi T θ m n
  have hswap : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      ∑' γ : modulusSet q σ σ, rTerm q σ T θ m n γ = ∑' γ : modulusSet q σ σ, g γ := by
    simp only [hg]
    symm
    rw [Summable.tsum_finsetSum fun m _ => summable_sum fun n _ => (hsm m n).mul_left _]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Summable.tsum_finsetSum fun n _ => (hsm m n).mul_left _]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [tsum_mul_left]
  rw [hswap]
  have hgs : Summable (fun γ : modulusSet q σ σ => g γ) :=
    summable_sum fun m _ => summable_sum fun n _ => (hsm m n).mul_left _
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun _ _ => by positivity
  refine tsum_blocks_le hq hll g hgs
    (fun k => blockMaj q N θ ((q : ℝ) * 2 ^ (k + 1)) * l2sq N a) ?_ _ ?_
  · intro k C' hC'
    classical
    set G : ℝ := (q : ℝ) * 2 ^ (k + 1)
    have hG : 0 < G := by positivity
    have e : ∑ γ ∈ C', g γ = ∑ γ ∈ C'.filter (fun γ => T < γ), ∑ m ∈ dyadic N,
        ∑ n ∈ dyadic N, conj (a m) * a n * ((((1 : ℝ) / γ : ℝ) : ℂ) *
          kloostermanSum q σ σ m n γ * cosW θ m n γ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [hg, rTerm]
      split_ifs <;> simp
    rw [e]
    exact block_le hq hσ hll hdi _ hG (fun γ hγ => hC' γ (Finset.mem_filter.mp hγ).1) N θ hN
      (by linarith) a
  · intro S
    rw [← Finset.sum_mul]
    have h := hC q hq N θ hN hθ1 S
    calc (∑ k ∈ S, blockMaj q N θ ((q : ℝ) * 2 ^ (k + 1))) * l2sq N a
        ≤ (C * (θ * N) ^ (1 + δ) / q) * l2sq N a := by gcongr
      _ = _ := by ring

/-- **Unified difference bound** (`γ > T`, all `θ ≥ 1`). -/
theorem sigmaU_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 / 2 ≤ N → ∀ T : ℝ, 0 < T →
      ∀ θ : ℝ, 1 ≤ θ → ∀ a : ℕ → ℂ,
        ‖∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
            ∑' γ : modulusSet q σ σ, dTerm q σ T θ m n γ‖ ≤
          C * (1 + 16 * Real.pi * N / T) * μ * N ^ (1 + δ) * ((θ - 1) * θ ^ δ) * l2sq N a := by
  obtain ⟨C1, hC10, hC1⟩ := sigmaD_bound δ hδ hδ1
  obtain ⟨C2, hC20, hC2⟩ := sigmaR_bound δ hδ hδ1
  refine ⟨4 * (C1 + C2), by positivity, fun q σ μ hc N hN T hT θ hθ1 a => ?_⟩
  have hμ : 0 ≤ μ := by rw [lichtmanCusp_mu hc]; positivity
  have hN0 : 0 < N := by linarith
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun _ _ => by positivity
  have hTf : 1 ≤ 1 + 16 * Real.pi * N / T := by
    have : 0 ≤ 16 * Real.pi * N / T := by positivity
    linarith
  have hNd : 0 < N ^ (1 + δ) := by positivity
  have hθδ : 1 ≤ θ ^ δ := Real.one_le_rpow hθ1 hδ.le
  have h2d : (2 : ℝ) ^ (1 + δ) ≤ 4 := by
    calc (2 : ℝ) ^ (1 + δ) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by norm_num
  rcases le_or_gt θ 2 with hθ2 | hθ2
  · refine (hC1 q σ μ hc N hN T hT θ hθ1 hθ2 a).trans ?_
    rw [Real.mul_rpow (by norm_num) hN0.le]
    have hθ0 : 0 ≤ θ - 1 := by linarith
    have e1 : (θ - 1) * (1 + 16 * Real.pi * N / T) * (C1 * μ * (2 ^ (1 + δ) * N ^ (1 + δ))) *
        l2sq N a = (C1 * 2 ^ (1 + δ)) * ((1 + 16 * Real.pi * N / T) * μ * N ^ (1 + δ) *
          (θ - 1) * l2sq N a) := by ring
    have e2 : 4 * (C1 + C2) * (1 + 16 * Real.pi * N / T) * μ * N ^ (1 + δ) *
        ((θ - 1) * θ ^ δ) * l2sq N a = (4 * (C1 + C2) * θ ^ δ) *
          ((1 + 16 * Real.pi * N / T) * μ * N ^ (1 + δ) * (θ - 1) * l2sq N a) := by ring
    rw [e1, e2]
    have hX : 0 ≤ (1 + 16 * Real.pi * N / T) * μ * N ^ (1 + δ) * (θ - 1) * l2sq N a := by
      positivity
    refine mul_le_mul_of_nonneg_right ?_ hX
    have : C1 * 2 ^ (1 + δ) ≤ 4 * C1 := by nlinarith
    nlinarith
  · have hsplit : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
          ∑' γ : modulusSet q σ σ, dTerm q σ T θ m n γ =
        ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
          ∑' γ : modulusSet q σ σ, rTerm q σ T θ m n γ -
        ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
          ∑' γ : modulusSet q σ σ, rTerm q σ T 1 m n γ := by
      obtain ⟨hq, hσ, hll, hdi⟩ := lichtmanCusp_props hc
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← mul_sub]
      congr 1
      simp_rw [dTerm_eq]
      exact (summable_rTerm hq hσ hll hdi T θ m n).tsum_sub (summable_rTerm hq hσ hll hdi T 1 m n)
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    have hA := hC2 q σ μ hc N hN T θ hθ1 a
    have hB := hC2 q σ μ hc N hN T 1 le_rfl a
    rw [one_mul] at hB
    have hθN : (θ * N) ^ (1 + δ) = θ * θ ^ δ * N ^ (1 + δ) := by
      rw [Real.mul_rpow (by linarith) hN0.le, Real.rpow_add (by linarith), Real.rpow_one]
    rw [hθN] at hA
    have hX : 0 ≤ μ * N ^ (1 + δ) * l2sq N a := by positivity
    have key : C2 * μ * (θ * θ ^ δ * N ^ (1 + δ)) * l2sq N a + C2 * μ * N ^ (1 + δ) * l2sq N a
        ≤ 4 * (C1 + C2) * (1 + 16 * Real.pi * N / T) * μ * N ^ (1 + δ) * ((θ - 1) * θ ^ δ) *
          l2sq N a := by
      have e1 : C2 * μ * (θ * θ ^ δ * N ^ (1 + δ)) * l2sq N a + C2 * μ * N ^ (1 + δ) * l2sq N a
          = (C2 * (θ * θ ^ δ + 1)) * (μ * N ^ (1 + δ) * l2sq N a) := by ring
      have e2 : 4 * (C1 + C2) * (1 + 16 * Real.pi * N / T) * μ * N ^ (1 + δ) *
          ((θ - 1) * θ ^ δ) * l2sq N a = (4 * (C1 + C2) * (1 + 16 * Real.pi * N / T) *
            ((θ - 1) * θ ^ δ)) * (μ * N ^ (1 + δ) * l2sq N a) := by ring
      rw [e1, e2]
      refine mul_le_mul_of_nonneg_right ?_ hX
      have h1 : θ * θ ^ δ + 1 ≤ 4 * ((θ - 1) * θ ^ δ) := by nlinarith
      have h2 : 4 * ((θ - 1) * θ ^ δ) ≤ 4 * ((θ - 1) * θ ^ δ) * (1 + 16 * Real.pi * N / T) := by
        have : 0 ≤ 4 * ((θ - 1) * θ ^ δ) := by
          have : 0 ≤ θ - 1 := by linarith
          positivity
        nlinarith
      nlinarith
    linarith

end Goldbach1745928.V7.Spectral
