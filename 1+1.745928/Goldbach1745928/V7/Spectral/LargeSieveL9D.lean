import Goldbach1745928.V7.Spectral.LargeSieveL9C

/-!
# L9d: the strong bound for the Kloosterman side of the Kuznetsov formula

`‖kloostermanBilin q σ N a h_K⁺‖ ≤ C_ε (K² + μ N^{1+ε}) ‖a‖²`, uniformly in `K ≥ 1`.
Small moduli `γ ≤ T = N^{1−e}` by `small_modulus_bound` (P3), large moduli by `kBilinL_le`.
-/

noncomputable section

open Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

lemma log_sqrt_le {N e Cd : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1) (hCd : 0 ≤ Cd) :
    Real.sqrt (Cd * (N ^ (1 - e)) ^ e) * (1 + Real.log (N ^ (1 - e))) ≤
      Real.sqrt Cd * (1 + 2 / e) * N ^ e := by
  have hN0 : 0 < N := by linarith
  have hT1 : N ^ (1 - e) ≤ N := by
    calc N ^ (1 - e) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = N := Real.rpow_one N
  have hT0 : 0 ≤ N ^ (1 - e) := Real.rpow_nonneg hN0.le _
  have hTe : (N ^ (1 - e)) ^ e ≤ N ^ e := Real.rpow_le_rpow hT0 hT1 he.le
  have hh : 0 ≤ N ^ (e / 2) := Real.rpow_nonneg hN0.le _
  have hsq : Real.sqrt (N ^ e) = N ^ (e / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; ring_nf
  have h1 : Real.sqrt (Cd * (N ^ (1 - e)) ^ e) ≤ Real.sqrt Cd * N ^ (e / 2) := by
    rw [← hsq, ← Real.sqrt_mul hCd]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hTe hCd)
  have hlogT : Real.log (N ^ (1 - e)) ≤ Real.log N := Real.log_le_log (by positivity) hT1
  have hlogN : Real.log N ≤ N ^ (e / 2) / (e / 2) := Real.log_le_rpow_div hN0.le (by linarith)
  have hone : 1 ≤ N ^ (e / 2) := Real.one_le_rpow hN (by linarith)
  have h2 : 1 + Real.log (N ^ (1 - e)) ≤ (1 + 2 / e) * N ^ (e / 2) := by
    have : N ^ (e / 2) / (e / 2) = 2 / e * N ^ (e / 2) := by field_simp
    nlinarith
  have hlog0 : 0 ≤ 1 + Real.log (N ^ (1 - e)) := by
    have := Real.log_nonneg (Real.one_le_rpow hN (by linarith : 0 ≤ 1 - e)); linarith
  have hee : N ^ (e / 2) * N ^ (e / 2) = N ^ e := by rw [← Real.rpow_add hN0]; ring_nf
  calc Real.sqrt (Cd * (N ^ (1 - e)) ^ e) * (1 + Real.log (N ^ (1 - e)))
      ≤ (Real.sqrt Cd * N ^ (e / 2)) * ((1 + 2 / e) * N ^ (e / 2)) :=
        mul_le_mul h1 h2 hlog0 (by positivity)
    _ = Real.sqrt Cd * (1 + 2 / e) * (N ^ (e / 2) * N ^ (e / 2)) := by ring
    _ = _ := by rw [hee]

lemma bilin_split {D : SpectralFamily} (hKz : KuznetsovHyp D) (K : ℝ) (hK : 1 ≤ K)
    {q : ℕ} {σ : SL2R} {μ : ℝ} (hc : LichtmanCusp q σ μ) (T N : ℝ) (a : ℕ → ℂ) :
    kloostermanBilin q σ N a (plusTransform (ksKernel K)) =
      kBilinS q σ T N a (plusTransform (ksKernel K)) +
        kBilinL q σ T N a (plusTransform (ksKernel K)) := by
  unfold kloostermanBilin kBilinS kBilinL
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hm0 := mem_dyadic_pos hm
  have hn0 := mem_dyadic_pos hn
  have hmn : ((m : ℤ) : ℝ) * ((n : ℤ) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm0
    have : (0 : ℝ) < n := by exact_mod_cast hn0
    push_cast; positivity
  rw [side_split hKz K hK hc T m n hmn, mul_add]

/-- **Strong bound for the Kloosterman side** (`K`-uniform). -/
theorem kloostermanBilin_strong {D : SpectralFamily} (hKz : KuznetsovHyp D) (ε : ℝ)
    (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
        ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖ ≤
          C * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by
  set e := min ε 1 / 4 with he
  have he0 : 0 < e := by rw [he]; have := lt_min hε one_pos; positivity
  have he1 : e ≤ 1 / 4 := by rw [he]; have := min_le_right ε 1; linarith
  have heε : 4 * e ≤ ε := by rw [he]; have := min_le_left ε 1; linarith
  obtain ⟨Cs, N0, hCs, hS⟩ := L7.small_modulus_bound (ε := e) he0 (by linarith)
  obtain ⟨Cd, hCd, hτ⟩ := Divisor.divisor_bound e he0
  obtain ⟨CL, hCL, hL⟩ := kBilinL_le hKz e he0 (by linarith)
  obtain ⟨Cw, hCw, hW⟩ := kloostermanBilin_ks_le hKz e he0 (by linarith)
  set N1 := max N0 2 with hN1def
  have hN12 : 2 ≤ N1 := le_max_right _ _
  have hpi := Real.pi_pos
  refine ⟨Cw * N1 ^ 2 + Cs * Real.sqrt Cd * (1 + 2 / e) + CL * (1 + 16 * Real.pi),
    by positivity, ?_⟩
  intro q σ μ hc K hK N hN a
  obtain ⟨hq, hσ, hll, hdi⟩ := lichtmanCusp_props hc
  have hμ := lichtmanCusp_mu hc
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hμ1 : μ ≤ 1 := by rw [hμ, div_le_one (by linarith)]; exact hq1
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun _ _ => by positivity
  have hN0 : 0 < N := by linarith
  have hK2 : 0 ≤ K ^ 2 := by positivity
  have hX : 0 ≤ μ * N ^ (1 + ε) := by positivity
  set C2 := Cs * Real.sqrt Cd * (1 + 2 / e) + CL * (1 + 16 * Real.pi)
  have hC2 : 0 ≤ C2 := by positivity
  by_cases hNs : N < N1
  · refine (hW q σ μ hc K hK N hN a).trans ?_
    have hp : N ^ (1 + e) ≤ N1 ^ 2 := by
      calc N ^ (1 + e) ≤ N1 ^ (1 + e) := Real.rpow_le_rpow hN0.le hNs.le (by linarith)
        _ ≤ N1 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = N1 ^ 2 := by norm_cast
    calc Cw * K ^ 2 * μ * N ^ (1 + e) * l2sq N a ≤ Cw * K ^ 2 * 1 * N1 ^ 2 * l2sq N a := by
          gcongr
      _ = (Cw * N1 ^ 2) * K ^ 2 * l2sq N a := by ring
      _ ≤ (Cw * N1 ^ 2 + C2) * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by
          gcongr
          · linarith
          · linarith
      _ = _ := by ring
  push Not at hNs
  have hNN0 : N0 ≤ N := (le_max_left _ _).trans hNs
  have hN2 : 2 ≤ N := hN12.trans hNs
  have hN1 : 1 ≤ N := by linarith
  set T := N ^ (1 - e) with hTdef
  have hT1 : 1 ≤ T := Real.one_le_rpow hN1 (by linarith)
  have hT0 : 0 < T := by linarith
  rw [bilin_split hKz K hK hc T N a]
  refine (norm_add_le _ _).trans ?_
  -- small moduli
  set B : ℕ → ℝ := fun c => if (c : ℝ) ≤ T then Cs * N * Real.sqrt (c.divisors.card) * l2sq N a
    else 0
  have hB0 : ∀ c, 0 ≤ B c := fun c => by
    simp only [B]; split_ifs
    · positivity
    · exact le_rfl
  have hsmall := kBilinS_le hq hll T N a (plusTransform (ksKernel K)) B hB0 (fun z hz h => by
    simp only [B, if_pos h, modSum]
    exact hS hKz hc hNN0 (c := q * z) (by positivity) h (dvd_mul_right q z) hK a)
  have hsum := small_sum_le hq hT1 hCs.le hCd.le he0.le hl N hN0.le hτ
  have hls := log_sqrt_le hN1 he0 (by linarith) hCd.le
  have hNe : N * N ^ e = N ^ (1 + e) := by rw [Real.rpow_add hN0, Real.rpow_one]
  have hS1 : ‖kBilinS q σ T N a (plusTransform (ksKernel K))‖ ≤
      Cs * Real.sqrt Cd * (1 + 2 / e) * μ * N ^ (1 + e) * l2sq N a := by
    refine hsmall.trans (hsum.trans ?_)
    rw [hμ, ← hNe]
    have : Cs * N * Real.sqrt (Cd * T ^ e) * l2sq N a / q * (1 + Real.log T) =
        Cs * N * l2sq N a / q * (Real.sqrt (Cd * T ^ e) * (1 + Real.log T)) := by ring
    rw [this]
    calc Cs * N * l2sq N a / q * (Real.sqrt (Cd * T ^ e) * (1 + Real.log T))
        ≤ Cs * N * l2sq N a / q * (Real.sqrt Cd * (1 + 2 / e) * N ^ e) := by gcongr
      _ = _ := by ring
  -- large moduli
  have hL1 := hL q σ μ hc K hK N hN T hT0 a
  have hNT : N / T = N ^ e := by
    rw [hTdef, Real.rpow_sub hN0, Real.rpow_one]
    have : 0 < N ^ e := Real.rpow_pos_of_pos hN0 e
    field_simp
  have hNe1 : 1 ≤ N ^ e := Real.one_le_rpow hN1 he0.le
  have hL2 : ‖kBilinL q σ T N a (plusTransform (ksKernel K))‖ ≤
      CL * (1 + 16 * Real.pi) * μ * N ^ (1 + 2 * e) * l2sq N a := by
    refine hL1.trans ?_
    rw [mul_div_assoc, hNT]
    have h2e : N ^ (1 + 2 * e) = N ^ e * N ^ (1 + e) := by
      rw [← Real.rpow_add hN0]; ring_nf
    rw [h2e]
    have : 1 + 16 * Real.pi * N ^ e ≤ (1 + 16 * Real.pi) * N ^ e := by nlinarith
    have h0 : 0 ≤ μ * N ^ (1 + e) * l2sq N a := by positivity
    calc CL * (1 + 16 * Real.pi * N ^ e) * μ * N ^ (1 + e) * l2sq N a
        = CL * (1 + 16 * Real.pi * N ^ e) * (μ * N ^ (1 + e) * l2sq N a) := by ring
      _ ≤ CL * ((1 + 16 * Real.pi) * N ^ e) * (μ * N ^ (1 + e) * l2sq N a) := by gcongr
      _ = _ := by ring
  have hp1 : N ^ (1 + e) ≤ N ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hp2 : N ^ (1 + 2 * e) ≤ N ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hA : 0 ≤ Cs * Real.sqrt Cd * (1 + 2 / e) := by positivity
  have hB' : 0 ≤ CL * (1 + 16 * Real.pi) := by positivity
  calc ‖kBilinS q σ T N a (plusTransform (ksKernel K))‖ +
        ‖kBilinL q σ T N a (plusTransform (ksKernel K))‖
      ≤ Cs * Real.sqrt Cd * (1 + 2 / e) * μ * N ^ (1 + e) * l2sq N a +
        CL * (1 + 16 * Real.pi) * μ * N ^ (1 + 2 * e) * l2sq N a := add_le_add hS1 hL2
    _ ≤ Cs * Real.sqrt Cd * (1 + 2 / e) * μ * N ^ (1 + ε) * l2sq N a +
        CL * (1 + 16 * Real.pi) * μ * N ^ (1 + ε) * l2sq N a := by gcongr
    _ = C2 * (μ * N ^ (1 + ε)) * l2sq N a := by ring
    _ ≤ (Cw * N1 ^ 2 + C2) * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by
        gcongr
        · have : 0 ≤ Cw * N1 ^ 2 := by positivity
          linarith
        · linarith
    _ = _ := by ring

end Goldbach1745928.V7.Spectral
