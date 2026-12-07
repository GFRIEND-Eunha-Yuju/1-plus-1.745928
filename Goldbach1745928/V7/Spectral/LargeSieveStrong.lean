import Goldbach1745928.V7.Spectral.LargeSieveL9D
import Goldbach1745928.V7.Spectral.LargeSieveEis

/-!
# DI Theorem 2, STRONG form: Maass and Eisenstein parts (owner: spec1)

`Cε (K² + μ N^{1+ε}) ‖a‖²`, from `maass_le_diag_kloosterman_ks` / `eis_le_diag_kloosterman_ks`
and the `K`-uniform Kloosterman bound `kloostermanBilin_strong`.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

theorem spectralLargeSieve_maass_strong {D : SpectralFamily} (hK : KuznetsovHyp D)
    (hKS : KimSarnakHyp D) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
        ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
            ‖maassLin (D q) j σ N a‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ ≤
          Cε * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by
  intro ε hε
  obtain ⟨α, β, hα, H⟩ := maass_le_diag_kloosterman_ks hK.secondKind hKS
  obtain ⟨C, hC0, hC⟩ := kloostermanBilin_strong hK ε hε
  have hg : 0 ≤ gaussC := MeasureTheory.integral_nonneg fun u => by positivity
  have hc0 : 0 < ksC0 := by unfold ksC0; positivity
  refine ⟨ksC0⁻¹ * (α * gaussC + |β| * C), fun q σ μ hc K hK1 N hN a F => ?_⟩
  obtain ⟨hq, hσ, -, -⟩ := lichtmanCusp_props hc
  have hμ0 : 0 ≤ μ := by rw [lichtmanCusp_mu hc]; positivity
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
  refine (H q hq σ hσ K hK1 N a F).trans ?_
  have hb := hC q σ μ hc K hK1 N hN a
  have hX : 0 ≤ μ * N ^ (1 + ε) := by positivity
  have hK2 : 0 ≤ K ^ 2 := by positivity
  have h1 : α * gaussC * K ^ 2 * l2sq N a ≤ α * gaussC * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by
    gcongr; linarith
  have h2 : |β| * ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖ ≤
      |β| * (C * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a) :=
    mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hci : 0 ≤ ksC0⁻¹ := by positivity
  calc ksC0⁻¹ * (α * gaussC * K ^ 2 * l2sq N a +
        |β| * ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖)
      ≤ ksC0⁻¹ * (α * gaussC * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a +
        |β| * (C * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a)) := by gcongr
    _ = _ := by ring

theorem spectralLargeSieve_eis_strong {D : SpectralFamily} (hK : KuznetsovHyp D) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
        (∀ c, MeasureTheory.IntegrableOn (fun r => ‖eisLin (D q) c σ N a r‖ ^ 2)
          (Set.Icc (-K) K)) ∧
        ∑ c, ∫ r in (-K)..K, ‖eisLin (D q) c σ N a r‖ ^ 2 ≤
          Cε * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by
  intro ε hε
  obtain ⟨α, β, hα, H⟩ := eis_le_diag_kloosterman_ks hK.secondKind
  obtain ⟨C, hC0, hC⟩ := kloostermanBilin_strong hK ε hε
  have hg : 0 ≤ gaussC := MeasureTheory.integral_nonneg fun u => by positivity
  have hc0 : 0 < ksC0 := by unfold ksC0; positivity
  refine ⟨Real.pi * ksC0⁻¹ * (α * gaussC + |β| * C), fun q σ μ hc K hK1 N hN a => ?_⟩
  obtain ⟨hq, hσ, -, -⟩ := lichtmanCusp_props hc
  have hμ0 : 0 ≤ μ := by rw [lichtmanCusp_mu hc]; positivity
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
  obtain ⟨hI, hB⟩ := H q hq σ hσ K hK1 N a
  refine ⟨hI, hB.trans ?_⟩
  have hb := hC q σ μ hc K hK1 N hN a
  have hX : 0 ≤ μ * N ^ (1 + ε) := by positivity
  have hK2 : 0 ≤ K ^ 2 := by positivity
  have h1 : α * gaussC * K ^ 2 * l2sq N a ≤ α * gaussC * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by
    gcongr; linarith
  have h2 : |β| * ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖ ≤
      |β| * (C * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a) :=
    mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hci : 0 ≤ Real.pi * ksC0⁻¹ := by positivity
  calc Real.pi * ksC0⁻¹ * (α * gaussC * K ^ 2 * l2sq N a +
        |β| * ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖)
      ≤ Real.pi * ksC0⁻¹ * (α * gaussC * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a +
        |β| * (C * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a)) := by gcongr
    _ = _ := by ring

end Goldbach1745928.V7.Spectral
