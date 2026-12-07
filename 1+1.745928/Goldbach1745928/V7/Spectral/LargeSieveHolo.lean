import Goldbach1745928.V7.Spectral.LargeSieveHoloBilin
import Goldbach1745928.V7.Spectral.LargeSieveMain

/-!
# Spectral large sieve, holomorphic part: assembly (owner: spec1)

`spectralLargeSieve_holo_proved`: weak form `C_ε K² (1 + μ N^{1+ε}) ‖a‖²` from
`holo_reduction` (Petersson) and `holoBilin_le` (per-weight bound, uniform in `k`):
`∑_{k ≤ K even} (k − 1) ≤ K²`.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

lemma sum_km1_le (K : ℝ) (hK : 1 ≤ K) :
    ∑ k ∈ (Finset.Icc 1 ⌊K⌋₊).filter Even, ((k - 1 : ℕ) : ℝ) ≤ K ^ 2 := by
  have hK0 : 0 ≤ K := by linarith
  have hfl : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le hK0
  calc ∑ k ∈ (Finset.Icc 1 ⌊K⌋₊).filter Even, ((k - 1 : ℕ) : ℝ)
      ≤ ∑ k ∈ (Finset.Icc 1 ⌊K⌋₊).filter Even, K := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
        have : ((k - 1 : ℕ) : ℝ) ≤ (⌊K⌋₊ : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ ⌊K⌋₊)
        linarith
    _ = ((Finset.Icc 1 ⌊K⌋₊).filter Even).card * K := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K * K := by
        gcongr
        calc (((Finset.Icc 1 ⌊K⌋₊).filter Even).card : ℝ) ≤ (Finset.Icc 1 ⌊K⌋₊).card := by
              exact_mod_cast Finset.card_filter_le _ _
          _ = ⌊K⌋₊ := by simp
          _ ≤ K := hfl
    _ = K ^ 2 := by ring

/-- Lichtman Theorem 8.2 (DI Theorem 2), holomorphic part, weak form. -/
theorem spectralLargeSieve_holo_proved {D : SpectralFamily} (hK : KuznetsovHyp D) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
        ∑ k ∈ (Finset.Icc 1 ⌊K⌋₊).filter Even, ∑ j : Fin ((D q).holoDim k),
            ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
              ‖holoLin (D q) k j σ N a‖ ^ 2 ≤
          Cε * K ^ 2 * (1 + μ * N ^ (1 + ε)) * l2sq N a := by
  intro ε hε
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  obtain ⟨α, β, hα, H⟩ := holo_reduction hK
  obtain ⟨C, hC0, hC⟩ := holoBilin_le δ hδ0 hδ1
  obtain ⟨αP, βP, -, -, HP⟩ := hK.petersson
  have hpi := Real.pi_pos
  refine ⟨α + 4 * Real.pi * |β| * C, fun q σ μ hc K hK1 N hN a => ?_⟩
  obtain ⟨hq, hσ, -, -⟩ := lichtmanCusp_props hc
  have hμ : μ = 1 / (q : ℝ) := lichtmanCusp_mu hc
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
  have hN0 : 0 < N := by linarith
  have hμ1 : μ ≤ 1 := by
    rw [hμ]; exact div_le_one_of_le₀ (by exact_mod_cast hq) (by positivity)
  have hpow : 1 + μ * N ^ (1 + δ) ≤ 2 * (1 + μ * N ^ (1 + ε)) := by
    have : 0 ≤ μ * N ^ (1 + ε) := by positivity
    rcases le_or_gt 1 N with h1 | h1
    · have : N ^ (1 + δ) ≤ N ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      nlinarith
    · have : N ^ (1 + δ) ≤ 1 := Real.rpow_le_one hN0.le h1.le (by linarith)
      nlinarith
  set B : ℝ := (α + 4 * Real.pi * |β| * C) * (1 + μ * N ^ (1 + ε)) * l2sq N a with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ μ * N ^ (1 + ε) := by positivity
    positivity
  have hterm : ∀ k ∈ (Finset.Icc 1 ⌊K⌋₊).filter Even,
      ∑ j : Fin ((D q).holoDim k), ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
        ‖holoLin (D q) k j σ N a‖ ^ 2 ≤ ((k - 1 : ℕ) : ℝ) * B := by
    intro k hk
    obtain ⟨hk1, hke⟩ := Finset.mem_filter.mp hk
    have hk2 : 2 ≤ k := by
      obtain ⟨r, hr⟩ := hke
      have := (Finset.mem_Icc.mp hk1).1
      omega
    rw [← Finset.mul_sum]
    refine (H q hq σ hσ k hke hk2 N a).trans ?_
    gcongr
    have hb := hC q σ μ hc k hke hk2 N hN a fun m n hm hn => (HP q hq σ hσ k hke hk2 m n hm hn).1
    have : 0 ≤ μ * N ^ (1 + ε) := by positivity
    have h1 : α * l2sq N a ≤ α * (1 + μ * N ^ (1 + ε)) * l2sq N a := by
      have : α * l2sq N a * (μ * N ^ (1 + ε)) ≥ 0 := by positivity
      nlinarith
    have h2 : 2 * Real.pi * |β| * ‖kloostermanBilin q σ N a (besselJ ((k : ℂ) - 1))‖ ≤
        2 * Real.pi * |β| * (2 * C * (1 + μ * N ^ (1 + ε)) * l2sq N a) := by
      gcongr
      refine hb.trans ?_
      calc C * (1 + μ * N ^ (1 + δ)) * l2sq N a ≤ C * (2 * (1 + μ * N ^ (1 + ε))) * l2sq N a := by
            gcongr
        _ = _ := by ring
    rw [hB]; nlinarith
  calc _ ≤ ∑ k ∈ (Finset.Icc 1 ⌊K⌋₊).filter Even, ((k - 1 : ℕ) : ℝ) * B :=
        Finset.sum_le_sum hterm
    _ = (∑ k ∈ (Finset.Icc 1 ⌊K⌋₊).filter Even, ((k - 1 : ℕ) : ℝ)) * B := by
        rw [Finset.sum_mul]
    _ ≤ K ^ 2 * B := by gcongr; exact sum_km1_le K hK1
    _ = _ := by rw [hB]; ring

end Goldbach1745928.V7.Spectral
