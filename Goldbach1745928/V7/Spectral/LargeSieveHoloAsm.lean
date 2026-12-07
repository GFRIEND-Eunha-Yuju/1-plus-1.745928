import Goldbach1745928.V7.Spectral.LargeSieveHoloG
import Goldbach1745928.V7.Spectral.LargeSieveHolo
import Goldbach1745928.V7.Spectral.LargeSieveHoloK5

/-!
# Holomorphic strong large sieve: assembly (owner: yuju)

`spectralLargeSieve_holo_strong_proved` from `holo_weighted` (positivity + Petersson), the
weight lemmas of `LargeSieveHoloG`, and the analytic core `holoKer_bilin_le` (proved, LargeSieveHoloK1–K5):
`‖B(holoKer (holoS n) w_K)‖ ≪_ε (K² + μN^{1+ε}) ‖a‖²` (open, notes/yuju.md H4–H6).
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

/-- **Analytic core**: the bilinear Kloosterman form of the weighted holomorphic kernel
(proved in LargeSieveHoloK5.lean from K1–K4). -/
theorem holoKer_bilin_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ n : ℕ, (n : ℝ) * (Real.exp (-1 / K) ^ 2) ^ n ≤ 1 →
      ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      (∀ k ∈ holoS n, ∀ m n : ℕ, 0 < m → 0 < n → Summable (fun γ : modulusSet q σ σ =>
          (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
            besselJ ((k : ℂ) - 1) (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ))) →
        ‖kloostermanBilin q σ N a (holoKer (holoS n) (holoWt K))‖ ≤
          C * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by
  exact holoKer_bilin_le_proved

theorem spectralLargeSieve_holo_strong_proved {D : SpectralFamily} (hK : KuznetsovHyp D) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
    ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      ∑ k ∈ (Finset.Icc 1 ⌊K⌋₊).filter Even, ∑ j : Fin ((D q).holoDim k),
          ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
            ‖holoLin (D q) k j σ N a‖ ^ 2 ≤
        Cε * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by
  intro ε hε
  obtain ⟨α, β, hα, H⟩ := holo_weighted hK
  obtain ⟨α0, β0, -, -, HP⟩ := hK.petersson
  obtain ⟨C, hC0, HC⟩ := holoKer_bilin_le ε hε
  have hpi := Real.pi_pos
  refine ⟨α * (18 * Real.exp 1) + 2 * Real.pi * |β| * C, fun q σ μ hc K hK1 N hN a => ?_⟩
  obtain ⟨hq, hσ, -, -⟩ := lichtmanCusp_props hc
  have hμ0 : 0 ≤ μ := by rw [lichtmanCusp_mu hc]; positivity
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
  have hK0 : 0 < K := by linarith
  obtain ⟨n, hnK, hn⟩ := exists_holoN K hK0 ⌊K⌋₊
  set T : ℕ → ℝ := fun k => ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
      ∑ j : Fin ((D q).holoDim k), ‖holoLin (D q) k j σ N a‖ ^ 2 with hT
  have hT0 : ∀ k, 0 ≤ T k := fun k => by rw [hT]; positivity
  -- sharp sum ≤ weighted sum
  have h1 : ∑ k ∈ (Finset.Icc 1 ⌊K⌋₊).filter Even, ∑ j : Fin ((D q).holoDim k),
      ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) * ‖holoLin (D q) k j σ N a‖ ^ 2 ≤
      ∑ k ∈ holoS n, holoWt K k * T k := by
    have e : ∀ k, ∑ j : Fin ((D q).holoDim k),
        ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) * ‖holoLin (D q) k j σ N a‖ ^ 2 = T k :=
      fun k => by simp only [hT, Finset.mul_sum]
    simp_rw [e]
    have hsub : (Finset.Icc 1 ⌊K⌋₊).filter Even ⊆ holoS n := by
      intro k hk
      obtain ⟨hk1, ⟨r, hr⟩⟩ := Finset.mem_filter.mp hk
      have hk1' := Finset.mem_Icc.mp hk1
      refine Finset.mem_image.mpr ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
      mul_nonneg (holoWt_nonneg K k) (hT0 k)).trans' (Finset.sum_le_sum fun k hk => ?_)
    have hk1' := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
    have : ((k - 1 : ℕ) : ℝ) ≤ K := by
      have : ((k - 1 : ℕ) : ℝ) ≤ (⌊K⌋₊ : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ ⌊K⌋₊)
      linarith [Nat.floor_le hK0.le]
    have hw := holoWt_ge_one K hK0 k this
    nlinarith [hT0 k]
  have h2 := H q hq σ hσ (holoS n) (holoS_spec n) (holoWt K) (holoWt_nonneg K) N a
  have h3 := HC q σ μ hc K hK1 n hn N hN a fun k hk m n' hm hn' =>
    (HP q hq σ hσ k (holoS_spec n k hk).1 (holoS_spec n k hk).2 m n' hm hn').1
  have hws := holoWt_sum K hK0 n hn
  have hr := one_sub_r_sq K hK1
  have hws' : ∑ k ∈ holoS n, holoWt K k * ((k - 1 : ℕ) : ℝ) ≤ 18 * Real.exp 1 * K ^ 2 := by
    refine hws.trans ?_
    have hp : (2 / (3 * K)) ^ 2 ≤ (1 - Real.exp (-1 / K) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hr 2
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hp)]
    calc 8 * Real.exp 1 = 18 * Real.exp 1 * K ^ 2 * (2 / (3 * K)) ^ 2 := by field_simp; ring
      _ ≤ _ := by gcongr
  have hX : 0 ≤ μ * N ^ (1 + ε) := by positivity
  calc _ ≤ ∑ k ∈ holoS n, holoWt K k * T k := h1
    _ ≤ α * (∑ k ∈ holoS n, holoWt K k * ((k - 1 : ℕ) : ℝ)) * l2sq N a +
          2 * Real.pi * |β| * ‖kloostermanBilin q σ N a (holoKer (holoS n) (holoWt K))‖ := h2
    _ ≤ α * (18 * Real.exp 1 * K ^ 2) * l2sq N a +
          2 * Real.pi * |β| * (C * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a) := by gcongr
    _ ≤ _ := by
        have : α * (18 * Real.exp 1 * K ^ 2) * l2sq N a ≤
            α * (18 * Real.exp 1) * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by
          have : 0 ≤ α * (18 * Real.exp 1) * (μ * N ^ (1 + ε)) * l2sq N a := by positivity
          nlinarith
        nlinarith

end Goldbach1745928.V7.Spectral
