import Goldbach1745928.V7.Spectral.LargeSieveReductionKS
import Goldbach1745928.V7.Spectral.LargeSieveFubini

/-!
# Spectral large sieve, Maass part: assembly (owner: spec1)

`spectralLargeSieve_maass_proved` (the statement of `spectralLargeSieve_maass` in
`Proof.lean`) from

* `maass_le_diag_kloosterman_ks`: Kuznetsov second kind with the Kim–Sarnak kernel
  `h_K(z) = (z²+1/4)/(z²+4) e^{-z²/K²}`, which is `≥ e⁻¹/16` on `|κ_j| ≤ K` because
  `Im κ_j ≤ 7/64` (`KimSarnakHyp`);
* `kloostermanBilin_ks_le`: the Kloosterman side is `≤ C K² μ N^{1+δ} ‖a‖²` (Mehler–Sonine,
  dyadic γ-blocks, bilinear large sieve for Kloosterman fractions).

The bound is `C_ε K² (1 + μ N^{1+ε}) ‖a‖²`, weaker than DI's `K² + μN^{1+ε}` by the factor
`K²` on the second term (see notes/spec1.md, session 5 (a): enough for Lichtman §10).
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

/-- Lichtman Theorem 8.2 (DI Theorem 2), Maass part, weak form, from `KuznetsovHyp` and
`KimSarnakHyp`. -/
theorem spectralLargeSieve_maass_proved {D : SpectralFamily} (hK : KuznetsovHyp D)
    (hKS : KimSarnakHyp D) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
        ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
            ‖maassLin (D q) j σ N a‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ ≤
          Cε * K ^ 2 * (1 + μ * N ^ (1 + ε)) * l2sq N a := by
  intro ε hε
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  obtain ⟨α, β, hα, H⟩ := maass_le_diag_kloosterman_ks hK.secondKind hKS
  obtain ⟨C, hC0, hC⟩ := kloostermanBilin_ks_le hK δ hδ0 hδ1
  have hg : 0 ≤ gaussC := MeasureTheory.integral_nonneg fun u => by positivity
  have hc0 : 0 < ksC0 := by unfold ksC0; positivity
  refine ⟨ksC0⁻¹ * (α * gaussC + |β| * C), fun q σ μ hc K hK1 N hN a F => ?_⟩
  obtain ⟨hq, hσ, -, -⟩ := lichtmanCusp_props hc
  have hμ : μ = 1 / (q : ℝ) := lichtmanCusp_mu hc
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hμ1 : μ ≤ 1 := by
    rw [hμ]; exact div_le_one_of_le₀ (by exact_mod_cast hq) (by positivity)
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
  have hN0 : 0 < N := by linarith
  have hpow : μ * N ^ (1 + δ) ≤ 1 + μ * N ^ (1 + ε) := by
    rcases le_or_gt 1 N with h1 | h1
    · have : N ^ (1 + δ) ≤ N ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      have : 0 ≤ μ * N ^ (1 + ε) := by positivity
      nlinarith
    · have : N ^ (1 + δ) ≤ 1 := Real.rpow_le_one hN0.le h1.le (by linarith)
      have : 0 ≤ μ * N ^ (1 + ε) := by positivity
      nlinarith
  refine (H q hq σ hσ K hK1 N a F).trans ?_
  have hb := hC q σ μ hc K hK1 N hN a
  have hK2 : 0 ≤ K ^ 2 := by positivity
  have h1 : α * gaussC * K ^ 2 * l2sq N a ≤ α * gaussC * K ^ 2 * (1 + μ * N ^ (1 + ε)) * l2sq N a := by
    have : 0 ≤ μ * N ^ (1 + ε) := by positivity
    have : 0 ≤ α * gaussC * K ^ 2 * l2sq N a := by positivity
    nlinarith
  have h2 : |β| * ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖ ≤
      |β| * C * K ^ 2 * (1 + μ * N ^ (1 + ε)) * l2sq N a := by
    calc |β| * ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖
        ≤ |β| * (C * K ^ 2 * μ * N ^ (1 + δ) * l2sq N a) :=
          mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = |β| * C * K ^ 2 * (μ * N ^ (1 + δ)) * l2sq N a := by ring
      _ ≤ |β| * C * K ^ 2 * (1 + μ * N ^ (1 + ε)) * l2sq N a := by gcongr
  calc ksC0⁻¹ * (α * gaussC * K ^ 2 * l2sq N a +
        |β| * ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖)
      ≤ ksC0⁻¹ * (α * gaussC * K ^ 2 * (1 + μ * N ^ (1 + ε)) * l2sq N a +
        |β| * C * K ^ 2 * (1 + μ * N ^ (1 + ε)) * l2sq N a) := by gcongr
    _ = ksC0⁻¹ * (α * gaussC + |β| * C) * K ^ 2 * (1 + μ * N ^ (1 + ε)) * l2sq N a := by ring

end Goldbach1745928.V7.Spectral
