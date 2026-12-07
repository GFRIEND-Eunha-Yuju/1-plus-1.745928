import Goldbach1745928.V7.Spectral.LargeSieveL8HDiff
import Goldbach1745928.V7.Spectral.LargeSieveHCx5

/-!
# L8h: assembly of the large-modulus bound (owner: spec3)

`‖∑_F ∑∑ ā a klTerm‖ = (4/π²)‖∫_0^∞ H(u) D(u) du‖` and, pointwise,
`|H(u)|‖D(u)‖ ≤ M e^{-u/2}`:
* `u ≤ 1`: `|H| ≤ hC/u²`, `‖D‖ ≤ (cosh u − 1)·sup_{[1,2]} ‖T_F‖ ≤ u²·B1` (`TF_bound`);
* `u > 1`: `|H| ≤ hC2 e^{-5u/2}`, `‖D‖ ≤ 2 Cσ μ cosh²u N^{1+ε}‖a‖²` (`sigmaF_bound`).
-/

open Real MeasureTheory Set Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral.L8

open L6 L6c L7

lemma hC2_nonneg : 0 ≤ hC2 := by
  have h := (norm_nonneg _).trans (ksH_le_exp_inv_sq (K := 1) le_rfl one_pos)
  rw [one_pow, div_one] at h
  nlinarith [Real.exp_pos (-(5 / 2 * (1 : ℝ)))]

lemma abs_ksHr_le_exp {K : ℝ} (hK : 1 ≤ K) {u : ℝ} (hu : 1 ≤ u) :
    |ksHr K u| ≤ hC2 * Real.exp (-(5 / 2) * u) := by
  have h := ksH_le_exp_inv_sq hK (by linarith : 0 < u)
  rw [ksH_eq_ksHr, Complex.norm_real, Real.norm_eq_abs] at h
  refine h.trans ?_
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have e : Real.exp (-(5 / 2 * u)) = Real.exp (-(5 / 2) * u) := by ring_nf
  rw [e]
  exact div_le_self (mul_nonneg hC2_nonneg (Real.exp_pos _).le) hu2

set_option maxHeartbeats 1000000 in
theorem large_modulus_bound_proved {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C N0 : ℝ, 0 < C ∧ ∀ {D : SpectralFamily}, KuznetsovHyp D →
    ∀ {q : ℕ} {σ : SL2R} {μ : ℝ}, LichtmanCusp q σ μ → ∀ {N : ℝ}, N0 ≤ N →
    ∀ {K : ℝ}, 1 ≤ K → ∀ a : ℕ → ℂ, ∀ F : Finset (modulusSet q σ σ),
    (∀ γ ∈ F, N ^ (1 - ε) < (γ : ℝ)) →
    ‖∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * klTerm q σ K m n γ‖ ≤
      C * μ * N ^ (1 + 2 * ε) * l2sq N a := by
  obtain ⟨Cσ, hCσ0, hσ⟩ := sigmaF_bound ε hε hε1
  obtain ⟨CT, hCT0, hT⟩ := TF_bound ε hε hε1
  set I := ∫ u in Ioi (0 : ℝ), Real.exp (-(1 / 2) * u) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  have hexp := exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)
  have hC0 : 0 ≤ hC := hC_nonneg
  have hC20 := hC2_nonneg
  set C := 4 / π ^ 2 * ((Real.exp (1 / 2) * hC * (4 * CT) + 2 * hC2 * Cσ) * I) + 1 with hCdef
  refine ⟨C, 1, by positivity, ?_⟩
  intro D hKz q σ μ hc N hN K hK a F hF
  have hμ : 0 ≤ μ := by rw [lichtmanCusp_mu hc]; positivity
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun _ _ => by positivity
  have hN0 : 0 < N := by linarith
  set B1 := CT * N ^ ε * μ * (2 * N) ^ (1 + ε) * l2sq N a with hB1
  set B2 := Cσ * μ * N ^ (1 + ε) * l2sq N a with hB2
  have hB10 : 0 ≤ B1 := by positivity
  have hB20 : 0 ≤ B2 := by positivity
  set M := Real.exp (1 / 2) * hC * B1 + 2 * hC2 * B2 with hM
  have hpt : ∀ u ∈ Ioi (0 : ℝ), ‖(ksHr K u : ℂ) * Dsum q σ N a F u‖ ≤
      M * Real.exp (-(1 / 2) * u) := by
    intro u hu
    have hu0 : 0 < u := hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt u 1 with hu1 | hu1
    · have hH := abs_ksHr_le hK hu0
      have hcs := cosh_sub_one_le hu0.le hu1
      have hcosh : Real.cosh u ≤ 2 := by nlinarith
      have hD := Dsum_le_small q σ N a F B1 (fun s hs1 hs2 => by
        refine (hT q σ μ hc N hN ε hε.le s hs1 a F hF).trans ?_
        have : (s * N) ^ (1 + ε) ≤ (2 * N) ^ (1 + ε) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
        rw [hB1]; gcongr) hcosh
      have hc1 : 0 ≤ Real.cosh u - 1 := by linarith [Real.one_le_cosh u]
      calc |ksHr K u| * ‖Dsum q σ N a F u‖
          ≤ (hC / u ^ 2) * (B1 * (Real.cosh u - 1)) :=
            mul_le_mul hH hD (norm_nonneg _) (by positivity)
        _ ≤ (hC / u ^ 2) * (B1 * u ^ 2) := by gcongr
        _ = hC * B1 := by field_simp
        _ ≤ Real.exp (1 / 2) * hC * B1 * Real.exp (-(1 / 2) * u) := by
            have : 1 ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2) * u) := by
              rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
            nlinarith [mul_nonneg hC0 hB10]
        _ ≤ M * Real.exp (-(1 / 2) * u) := by
            rw [hM]
            have : 0 ≤ 2 * hC2 * B2 * Real.exp (-(1 / 2) * u) := by positivity
            nlinarith
    · have hH := abs_ksHr_le_exp hK hu1.le
      have hc1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
      have hcs2 : 1 ≤ Real.cosh u ^ 2 := by nlinarith
      have hD : ‖Dsum q σ N a F u‖ ≤ 2 * (Real.cosh u ^ 2 * B2) := by
        rw [Dsum_eq_sub]
        refine (norm_sub_le _ _).trans ?_
        have h1 := hσ q σ μ hc N (by linarith) (Real.cosh u) hc1 a F
        have h2 := hσ q σ μ hc N (by linarith) 1 le_rfl a F
        have hp1 : (Real.cosh u * N) ^ (1 + ε) ≤ Real.cosh u ^ 2 * N ^ (1 + ε) := by
          rw [Real.mul_rpow (by linarith) hN0.le]
          gcongr
          calc Real.cosh u ^ (1 + ε) ≤ Real.cosh u ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)
            _ = Real.cosh u ^ 2 := by norm_cast
        have hp2 : ((1 : ℝ) * N) ^ (1 + ε) ≤ Real.cosh u ^ 2 * N ^ (1 + ε) := by
          rw [one_mul]
          have : 0 ≤ N ^ (1 + ε) := by positivity
          nlinarith
        have e1 : ‖Sig q σ N a F (Real.cosh u)‖ ≤ Cσ * μ * (Real.cosh u * N) ^ (1 + ε) * l2sq N a :=
          h1
        have e2 : ‖Sig q σ N a F 1‖ ≤ Cσ * μ * ((1 : ℝ) * N) ^ (1 + ε) * l2sq N a := h2
        have hk : 0 ≤ Cσ * μ := by positivity
        have f1 : Cσ * μ * (Real.cosh u * N) ^ (1 + ε) * l2sq N a ≤ Real.cosh u ^ 2 * B2 := by
          rw [hB2]
          calc Cσ * μ * (Real.cosh u * N) ^ (1 + ε) * l2sq N a
              ≤ Cσ * μ * (Real.cosh u ^ 2 * N ^ (1 + ε)) * l2sq N a := by gcongr
            _ = _ := by ring
        have f2 : Cσ * μ * ((1 : ℝ) * N) ^ (1 + ε) * l2sq N a ≤ Real.cosh u ^ 2 * B2 := by
          rw [hB2]
          calc Cσ * μ * ((1 : ℝ) * N) ^ (1 + ε) * l2sq N a
              ≤ Cσ * μ * (Real.cosh u ^ 2 * N ^ (1 + ε)) * l2sq N a := by gcongr
            _ = _ := by ring
        linarith
      have hE := Spectral.cosh_sq_mul_exp_le hu0.le
      calc |ksHr K u| * ‖Dsum q σ N a F u‖
          ≤ (hC2 * Real.exp (-(5 / 2) * u)) * (2 * (Real.cosh u ^ 2 * B2)) :=
            mul_le_mul hH hD (norm_nonneg _) (by positivity)
        _ = 2 * hC2 * B2 * (Real.cosh u ^ 2 * Real.exp (-(5 / 2) * u)) := by ring
        _ ≤ 2 * hC2 * B2 * Real.exp (-(1 / 2) * u) :=
            mul_le_mul_of_nonneg_left hE (mul_nonneg (mul_nonneg zero_le_two hC20) hB20)
        _ ≤ M * Real.exp (-(1 / 2) * u) := by
            rw [hM]
            have : 0 ≤ Real.exp (1 / 2) * hC * B1 * Real.exp (-(1 / 2) * u) := by positivity
            nlinarith
  rw [sum_klTerm_eq hKz hK hc N a F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have hint : ‖∫ u in Ioi (0 : ℝ), (ksHr K u : ℂ) * Dsum q σ N a F u‖ ≤ M * I := by
    rw [hI, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hexp.const_mul M)
      (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
  -- numerics
  have hNe : N ^ ε * N ^ (1 + ε) = N ^ (1 + 2 * ε) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have h2N : (2 * N) ^ (1 + ε) ≤ 4 * N ^ (1 + ε) := by
    rw [Real.mul_rpow (by norm_num) hN0.le]
    have : (2 : ℝ) ^ (1 + ε) ≤ 2 ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    have : 0 ≤ N ^ (1 + ε) := by positivity
    nlinarith
  have hNN : N ^ (1 + ε) ≤ N ^ (1 + 2 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hB1' : B1 ≤ 4 * CT * μ * N ^ (1 + 2 * ε) * l2sq N a := by
    rw [hB1, ← hNe]
    have : 0 ≤ CT * N ^ ε * μ * l2sq N a := by positivity
    calc CT * N ^ ε * μ * (2 * N) ^ (1 + ε) * l2sq N a
        = (CT * N ^ ε * μ * l2sq N a) * (2 * N) ^ (1 + ε) := by ring
      _ ≤ (CT * N ^ ε * μ * l2sq N a) * (4 * N ^ (1 + ε)) := by gcongr
      _ = _ := by ring
  have hB2' : B2 ≤ Cσ * μ * N ^ (1 + 2 * ε) * l2sq N a := by
    rw [hB2]; gcongr
  have hMb : M ≤ (Real.exp (1 / 2) * hC * (4 * CT) + 2 * hC2 * Cσ) *
      (μ * N ^ (1 + 2 * ε) * l2sq N a) := by
    rw [hM]
    have h1 : Real.exp (1 / 2) * hC * B1 ≤
        Real.exp (1 / 2) * hC * (4 * CT * μ * N ^ (1 + 2 * ε) * l2sq N a) := by gcongr
    have h2 : 2 * hC2 * B2 ≤ 2 * hC2 * (Cσ * μ * N ^ (1 + 2 * ε) * l2sq N a) := by gcongr
    nlinarith
  have hX : 0 ≤ μ * N ^ (1 + 2 * ε) * l2sq N a := by positivity
  calc 4 / π ^ 2 * ‖∫ u in Ioi (0 : ℝ), (ksHr K u : ℂ) * Dsum q σ N a F u‖
      ≤ 4 / π ^ 2 * (M * I) := by gcongr
    _ ≤ 4 / π ^ 2 * (((Real.exp (1 / 2) * hC * (4 * CT) + 2 * hC2 * Cσ) *
          (μ * N ^ (1 + 2 * ε) * l2sq N a)) * I) := by gcongr
    _ = (C - 1) * (μ * N ^ (1 + 2 * ε) * l2sq N a) := by rw [hCdef]; ring
    _ ≤ C * (μ * N ^ (1 + 2 * ε) * l2sq N a) := by nlinarith
    _ = C * μ * N ^ (1 + 2 * ε) * l2sq N a := by ring

end Goldbach1745928.V7.Spectral.L8
