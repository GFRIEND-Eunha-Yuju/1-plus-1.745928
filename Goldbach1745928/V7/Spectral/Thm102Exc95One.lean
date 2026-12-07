import Goldbach1745928.V7.Spectral.Thm102Exc95OneH

/-!
# Lichtman Theorem 9.5, the single-point case `N = 1/2`

`exc95_one`: for the coefficient vector `1_{\{1\}}` (dyadic scale `N = 1/2`,
`dyadic (1/2) = Ioc 0 1 = {1}`):
`∑_{Q<q≤16Q} ∑_{λ_j<1/4} X^{4t_j} |ρ_{j∞}(1)|² ≪_ε Q^ε (1 + (X²/Q²)^θ) Q`.

Proof: as in spec2's `excS_95`; since `N = 1/2 < Q^{1-2η}` always, only the branch
"interpolate to `Y₀ = Q^{2-2η}/N` and use (9.21)" is needed, with (9.21) for `N ≥ 1/2`
(`e1_excS_921`, adapted from spec2's `excS_921`).
-/

noncomputable section

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Spectral

lemma e1_point_sum (v : ℕ → ℂ) :
    ∑ n ∈ dyadic (1 / 2 : ℝ), indC ⌊(1 / 2 : ℝ)⌋₊ 1 n * v n = v 1 := by
  have h0 : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have h1 : ⌊2 * (1 / 2 : ℝ)⌋₊ = 1 := by norm_num
  have hI : Ioc 0 1 = ({1} : Finset ℕ) := by decide
  unfold dyadic
  rw [h0, h1, hI, Finset.sum_singleton]
  simp [indC]

/-- Theorem 9.5 for `excS` at `N = 1/2`, `a = 1_{\{1\}}`. -/
theorem e1_excS_one {D : SpectralFamily} (hK : KuznetsovHyp D) (hKS : KimSarnakHyp D)
    (hM : MaassLS D) (hH : HoloLS D) (hE : EisLS D) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ Q Y : ℝ, 1 ≤ Q → 1 ≤ Y →
      excS D Q Y (1 / 2) (indC ⌊(1 / 2 : ℝ)⌋₊ 1) ≤
        C * Q ^ ε * (1 + (Y / Q ^ 2) ^ (7 / 32 : ℝ)) * Q := by
  intro ε hε
  set η := min ε 1 / 16
  have hη0 : 0 < η := by positivity
  have hη : η ≤ 1 / 16 := by
    have := min_le_right ε 1; simp only [η]; linarith
  have hηε : 6 * η ≤ ε := by
    have := min_le_left ε 1; simp only [η]; linarith
  obtain ⟨Cs, hCs, h921⟩ := e1_excS_921 hK hKS hM hH hE η hη0 hη
  refine ⟨Cs, hCs, fun Q Y hQ hY => ?_⟩
  set N : ℝ := 1 / 2 with hNdef
  have hN : 1 / 2 ≤ N := le_rfl
  have hN0 : 0 < N := by norm_num [N]
  have hN1 : N ≤ 1 := by norm_num [N]
  have hQ0 : 0 < Q := by linarith
  have hY0 : 0 < Y := by linarith
  have hNQ : N ≤ Q := by linarith
  have hfl : ⌊N⌋₊ < 1 := by rw [e1_floor_zero (by norm_num [N])]; norm_num
  have hfl2 : 1 ≤ ⌊2 * N⌋₊ := by norm_num [N]
  have hY01 := one_le_rpow_div hQ (by linarith : (1 : ℝ) ≤ 2 - 2 * η) hN0 hNQ
  set Y0 := Q ^ (2 - 2 * η) / N
  have hint := excS_interp hKS hM hQ0.le hY hY01 (N := N) hN (indC ⌊N⌋₊ 1)
  have h21 := h921 Q N hQ hN hNQ 1 hfl hfl2
  set z := Y / Q ^ 2
  have hz0 : 0 ≤ z := by positivity
  have hQ2η : 1 ≤ Q ^ (2 * η) := Real.one_le_rpow hQ (by positivity)
  have hratio : Y / Y0 ≤ Q ^ (2 * η) * z := by
    have e : Q ^ (2 - 2 * η) = Q ^ 2 / Q ^ (2 * η) := by
      rw [Real.rpow_sub hQ0, Real.rpow_two]
    have e2 : Y / Y0 = N * (Q ^ (2 * η) * z) := by
      simp only [Y0, z]; rw [e]; field_simp
    rw [e2]
    have : 0 ≤ Q ^ (2 * η) * z := by positivity
    nlinarith
  have hfac : 1 + (Y / Y0) ^ (7 / 32 : ℝ) ≤ Q ^ (2 * η) * (1 + z ^ (7 / 32 : ℝ)) := by
    have h1' : (Y / Y0) ^ (7 / 32 : ℝ) ≤ (Q ^ (2 * η) * z) ^ (7 / 32 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hratio (by norm_num)
    have h2' := theta_mul_le hQ2η hz0
    have : 0 ≤ z ^ (7 / 32 : ℝ) := by positivity
    nlinarith
  have hS0 := excS_nonneg D Q (Y := Y0) (by positivity) N (indC ⌊N⌋₊ 1)
  have hQ4 : Q ^ (1 + 4 * η) = Q ^ (4 * η) * Q := by
    rw [Real.rpow_add hQ0, Real.rpow_one]; ring
  have hQe : Q ^ (2 * η) * Q ^ (4 * η) ≤ Q ^ ε := by
    rw [← Real.rpow_add hQ0]
    exact rpow_mono_exp hQ (by linarith)
  have hR : 0 ≤ (1 + z ^ (7 / 32 : ℝ)) * Q := by positivity
  calc excS D Q Y N (indC ⌊N⌋₊ 1)
      ≤ (1 + (Y / Y0) ^ (7 / 32 : ℝ)) * excS D Q Y0 N (indC ⌊N⌋₊ 1) := hint
    _ ≤ (Q ^ (2 * η) * (1 + z ^ (7 / 32 : ℝ))) * (Cs * Q ^ (1 + 4 * η) * N) :=
        mul_le_mul hfac h21 hS0 (by positivity)
    _ = Cs * (Q ^ (2 * η) * Q ^ (4 * η)) * ((1 + z ^ (7 / 32 : ℝ)) * Q) * N := by
        rw [hQ4]; ring
    _ ≤ Cs * Q ^ ε * ((1 + z ^ (7 / 32 : ℝ)) * Q) * 1 := by gcongr
    _ = _ := by ring

/-- **Lichtman Theorem 9.5, single-point case** (`N = 1/2`, coefficients `1_{\{1\}}`). -/
theorem exc95_one {D : SpectralFamily} (hK : KuznetsovHyp D) (hKS : KimSarnakHyp D)
    (hM : MaassLS D) (hH : HoloLS D) (hE : EisLS D) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ Q X : ℝ, 1 ≤ Q → 1 ≤ X →
      ∀ F : (q : ℕ) → Finset (D q).MaassIdx,
      ∑ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊, ∑ j ∈ (F q).filter (fun j => (D q).IsExceptional j),
          X ^ (4 * ((D q).κ j).im) * ‖(D q).ρ j 1 1‖ ^ 2 ≤
        Cε * Q ^ ε * (1 + (X ^ 2 / Q ^ 2) ^ (7 / 32 : ℝ)) * Q := by
  intro ε hε
  obtain ⟨C, -, hC⟩ := e1_excS_one hK hKS hM hH hE ε hε
  refine ⟨C, fun Q X hQ hX F => ?_⟩
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  refine le_trans ?_ (hC Q (X ^ 2) hQ hX2)
  unfold excS
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨hq1, -⟩ := mem_levels (by linarith) hq
  refine le_trans (le_of_eq ?_) (sum_le_tsum_excTerm hKS hM hq1 hX2 (1 / 2) le_rfl
    (indC ⌊(1 / 2 : ℝ)⌋₊ 1) (F q))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rpow_four_eq (by linarith) _, e1_point_sum, Nat.cast_one]

end Goldbach1745928.V7.Spectral
