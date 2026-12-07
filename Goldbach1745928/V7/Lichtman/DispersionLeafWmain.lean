import Goldbach1745928.V7.Lichtman.DispersionAssemble
import Goldbach1745928.V7.Lichtman.DispersionDivMoment
import Goldbach1745928.V7.Lichtman.DispersionBDH
import Goldbach1745928.V7.Lichtman.DispersionWmAux16

/-! # Dispersion leaf `LeafWmain` (see DispersionWDefs.lean and notes/sinb2.md)

Route (DispersionWmAux3–16): per tuple, `Y_t - X_t` splits into the variance
`κ V(ℓ)/(ℓρ₁ρ₂)` (`V(ℓ) = Σ_b (S_b - A/φ(ℓ))²`), the pairs removed by `goodK`, `A(ℓρ) - A(ℓ)`,
and the non-generic tuples (`wm_tuple_le`); summing over the tuples (`wm_total_le`,
`wm_layerC`), the variance sum is handled with multiplicities `≤ τ(ℓ)³` and BDH (`bdh_sw`,
`wm_main_le`), everything else saves `1/z₀`, `(log x)^{-Cl}` or `x^{-ε/2}`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

theorem leafWmain_proved : LeafWmain := by
  refine ⟨1, one_pos, fun ε hε hε1 c₀ hc₀ B K A hA Cl hCl => ?_⟩
  set τ : ℝ := (64 : ℝ) + 2 * A with hτ
  have hτ0 : 0 ≤ τ := by linarith
  obtain ⟨Cb, K₀, N₀, hbdh⟩ := bdh_sw B K (τ + 2 * A) (by linarith)
  set Cb' := max Cb 0
  set K₁ := max K₀ 0
  have hCb' : 0 ≤ Cb' := le_max_right _ _
  have hK₁ : 0 ≤ K₁ := le_max_right _ _
  obtain ⟨X₁, hX₁⟩ := eventually_mul_log_rpow_le_rpow (648 * Cb' * 2 ^ K₁) (τ + K₁ + 2 * A)
    (ε / 2) (by positivity)
  obtain ⟨X₂, hX₂⟩ := eventually_mul_log_rpow_le_rpow 50 (2 * A + 1) (ε / 2) (by positivity)
  obtain ⟨X₃, hX₃⟩ := wb_log_pow_le_z0 192 (2 * A + 1) (by norm_num)
  obtain ⟨X₄, hX₄⟩ := wb_log_pow_le_z0 (544 * 12 * 9 ^ 5) (2 * A + 11) (by norm_num)
  obtain ⟨X₅, hX₅⟩ := eventually_mul_log_rpow_le_rpow (2 * |N₀| + 16) 0 (ε / 2) (by positivity)
  set Bm := max (max (Real.log c₀ + 1) (2 * Real.log 2 / ε)) (max (2 / ε) 1)
  set D₁ := (2 / ε) ^ (τ + 2 * A)
  set Kc := 81 * Cb' * D₁ + 1 + 486 * 2 ^ 64 + 81 * 27 * 6 + 1
  have hD₁ : 0 ≤ D₁ := by positivity
  have hKc : 0 ≤ Kc := by positivity
  refine ⟨Kc * dyadicCutoffMass * c₀ ^ 2,
    max (max (max X₁ X₂) (max X₃ X₄)) (max (max X₅ (384 * c₀)) (max 16 (Real.exp Bm))),
    by have := dyadicCutoffMass_nonneg; positivity,
    fun x hx N M Q E F S R a hs α β γ c c' hcc hsw => ?_⟩
  have hxX₁ : X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hx)
  have hxX₂ : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hx)
  have hxX₃ : X₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hx)
  have hxX₄ : X₄ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hx)
  have hxX₅ : X₅ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) hx)
  have hxc : 384 * c₀ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) hx)
  have hx16 : 16 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) hx)
  have hxB : Real.exp Bm ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) hx)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set L := Real.log x with hLdef
  have hLB : Bm ≤ L := (Real.le_log_iff_exp_le hx0).mpr hxB
  have hLc : Real.log c₀ + 1 ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLB
  have hL2 : 2 * Real.log 2 / ε ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLB
  have hLe : 2 / ε ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLB
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLB
  have hL0 : 0 < L := by linarith
  have hlc0 : 0 ≤ Real.log c₀ := Real.log_nonneg hc₀
  obtain ⟨hα, -, -, hc, hc', hαr, -, hcs, hc'r⟩ := hcc
  have hN := hs.hN; have hM := hs.hM; have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF
  have hS := hs.hS; have hR := hs.hR
  obtain ⟨hN', hQ', hE', hF', hS', hR'⟩ := wm_sizes hx1 hε hε1 hs
  obtain ⟨hWn, hWρ, hWℓ⟩ := wm_W_all hx1 hε hε1 hs hc₀ hxc
  have hxx : 8 * c₀ * x ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show 8 * c₀ ≤ x by linarith) hx0.le
    rw [sq]; linarith
  have hcx : x ≤ c₀ * x := le_mul_of_one_le_left hx0.le hc₀
  have hΛQ := wm_Lam_le hx0 hL1 hQ (by linarith)
  have hΛE := wm_Lam_le hx0 hL1 hE (by linarith)
  have hΛF := wm_Lam_le hx0 hL1 hF (by linarith)
  have hΛS := wm_Lam_le hx0 hL1 hS (by linarith)
  have hΛR := wm_Lam_le hx0 hL1 hR (by linarith)
  set P := Q * E * F with hPdef
  have hP : 0 < P := by positivity
  have hV := wb_V_ge hx1 hε hs
  have h5 := hX₅ x hxX₅
  rw [Real.rpow_zero, mul_one] at h5
  have hP1 : 1 ≤ 8 * P := by
    have : 1 / 8 ≤ P := by
      have := mul_le_mul hQ hE (by norm_num) (by linarith)
      have := mul_le_mul this hF (by norm_num) (by positivity)
      linarith
    linarith
  have hPN : 8 * P ≤ N := by
    have : 16 ≤ N / P := by linarith [abs_nonneg N₀]
    rw [le_div_iff₀ hP] at this; linarith
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 _
  have hxe2 : x ^ (ε / 2) ≤ x ^ ε := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hNQ : Q * x ^ ε < N := by have := hs.hQN; rwa [lt_div_iff₀ hxe] at this
  have hNlow : x ^ ε / 2 ≤ N := by
    have := mul_le_mul_of_nonneg_right hQ hxe.le
    linarith
  have hN₀ : N₀ ≤ N := by
    have := le_abs_self N₀
    linarith
  set lN := Real.log N with hlNdef
  have hεL : 2 * Real.log 2 ≤ ε * L := by
    have := (div_le_iff₀ hε).mp hL2; linarith
  have hεL' : 2 ≤ ε * L := by have := (div_le_iff₀ hε).mp hLe; linarith
  have hlN1 : ε / 2 * L ≤ lN := by
    have h := Real.log_le_log (by positivity) hNlow
    rw [Real.log_div hxe.ne' (by norm_num), Real.log_rpow hx0] at h
    linarith
  have hlN1' : 1 ≤ lN := by linarith
  have hlogc : Real.log (c₀ * x) = Real.log c₀ + L := Real.log_mul (by linarith) hx0.ne'
  have hlN2 : lN ≤ 2 * L := by
    have h := Real.log_le_log (by linarith) hN'
    rw [hlogc] at h; linarith
  have hB0 := hbdh N hN₀ (8 * P) hP1 hPN α hα hsw
  have hlNA : 0 < lN ^ (τ + 2 * A) := Real.rpow_pos_of_pos (by linarith) _
  have hB : ∑ ℓ ∈ Icc 1 ⌊8 * P⌋₊, wmV α N ℓ ≤
      Cb' * N ^ 2 / lN ^ (τ + 2 * A) + Cb' * (8 * P) * N * lN ^ K₁ := by
    refine le_trans hB0 (add_le_add ?_ ?_)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) hlNA.le
    · have k1 : lN ^ K₀ ≤ lN ^ K₁ := Real.rpow_le_rpow_of_exponent_le hlN1' (le_max_left _ _)
      have k2 : Cb * (8 * P) * N ≤ Cb' * (8 * P) * N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity)) (by positivity)
      calc Cb * (8 * P) * N * lN ^ K₀ ≤ Cb' * (8 * P) * N * lN ^ K₀ :=
            mul_le_mul_of_nonneg_right k2 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left k1 (by positivity)
  have h1 := wm_r1 hL1 hε hlN1 hτ0 hA.le
  have h2 := wm_r2 (τ := τ) (A := A) hL1 hlN1' hlN2 hK₁ hCb' hP hV (hX₁ x hxX₁)
  have hG0 : 0 ≤ 1 + Real.log (8 * P) := by have := Real.log_nonneg hP1; linarith
  have hG : 1 + Real.log (8 * P) ≤ 2 * L := by
    have h := Real.log_le_log (by linarith) (hPN.trans hN')
    rw [hlogc] at h; linarith
  have h3 := wm_r3 (A := A) hL1 hG0 hG
  have h4 := wm_r4 hL1 hP hV (hX₂ x hxX₂)
  have h6 := wm_r6 hL1 (hX₃ x hxX₃)
  have h7 := wm_r7 hL1 (hX₄ x hxX₄)
  have hLC : L ^ (2 * A) ≤ L ^ Cl := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hm := dyadicCutoffMass_nonneg
  have fin := wm_combine α c c' a N M Q E F S R Cl x hN hQ hE hF hS hR
    (Real.rpow_pos_of_pos hx0 _) hα hαr hc hc' hcs hc'r (mul_nonneg (by linarith) hm)
    (Real.rpow_pos_of_pos hL0 _) (W := 12 * L) (Λ := 9 * L ^ 2) (by positivity)
    hWn hWρ hWℓ hΛQ hΛE hΛF hΛS hΛR hP1 hPN (T := L ^ τ) (Real.rpow_pos_of_pos hL0 _) hCb'
    hlNA (Real.rpow_pos_of_pos hL0 _) hLC hB h1 h2 h3 h4 h6 h7
  refine fin.trans ?_
  have hMN : M * N ≤ c₀ * x := by have := hs.hx₂; linarith [mul_comm N M]
  have hMN2 : (M * N) ^ 2 ≤ (c₀ * x) ^ 2 := pow_le_pow_left₀ (by positivity) hMN 2
  have hL₂ : 0 < L ^ (2 * A) := Real.rpow_pos_of_pos hL0 _
  have key : M * dyadicCutoffMass * N ^ 2 / (P * L ^ (2 * A)) ≤
      dyadicCutoffMass * c₀ ^ 2 * x ^ 2 / (P * M * L ^ (2 * A)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : M * dyadicCutoffMass * N ^ 2 * (P * M * L ^ (2 * A)) =
        dyadicCutoffMass * (P * L ^ (2 * A)) * (M * N) ^ 2 := by ring
    have e2 : dyadicCutoffMass * c₀ ^ 2 * x ^ 2 * (P * L ^ (2 * A)) =
        dyadicCutoffMass * (P * L ^ (2 * A)) * (c₀ * x) ^ 2 := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hMN2 (by positivity)
  calc Kc * (M * dyadicCutoffMass * N ^ 2 / (P * L ^ (2 * A)))
      ≤ Kc * (dyadicCutoffMass * c₀ ^ 2 * x ^ 2 / (P * M * L ^ (2 * A))) :=
        mul_le_mul_of_nonneg_left key hKc
    _ = Kc * dyadicCutoffMass * c₀ ^ 2 * x ^ 2 / (Q * E * F * M * L ^ (2 * A)) := by ring

end

end Goldbach1745928.V7.Lichtman
