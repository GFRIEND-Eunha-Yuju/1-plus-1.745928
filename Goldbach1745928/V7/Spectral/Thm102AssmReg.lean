import Goldbach1745928.V7.Spectral.Thm102AssmReg3

/-!
# Thm 10.2 assembly: proofs of `asG2_eq` and `reg_rs` (owner: yuju)
-/

noncomputable section

open Complex Finset ComplexConjugate
open scoped Classical

namespace Goldbach1745928.V7.Spectral
namespace Thm102S

/-- `(1/(CS))² L₁² M = G2`. -/
theorem asG2_eq_proved (a : ℤ) {C M N R S : ℝ} (hC : 0 < C) (hM : 0 < M) (hN : 0 < N)
    (hR : 0 < R) (hS : 0 < S) (b : ℕ → ℕ → ℕ → ℂ) :
    (1 / (C * S)) ^ 2 * (lichtmanL1sq a C M N R S b * M) = asG2 a C M N R S b := by
  have key : ∀ Q : ℝ, (1 / (C * S)) ^ 2 *
      (C ^ 4 * S ^ 3 * R / (|(a : ℝ)| * M * N + C ^ 2 * S ^ 2 * R) * Q * M) =
      M / (S * (1 + |(a : ℝ)| * M * N / (C ^ 2 * S ^ 2 * R))) * Q := by
    intro Q
    have h1 : 0 < |(a : ℝ)| * M * N + C ^ 2 * S ^ 2 * R := by positivity
    have h2 : 0 < C ^ 2 * S ^ 2 * R := by positivity
    have h3 : 1 + |(a : ℝ)| * M * N / (C ^ 2 * S ^ 2 * R) =
        (|(a : ℝ)| * M * N + C ^ 2 * S ^ 2 * R) / (C ^ 2 * S ^ 2 * R) := by
      field_simp; ring
    rw [h3]
    field_simp
  unfold lichtmanL1sq asG2 asF1 asF2 asAm asW
  exact key _

/-- **Regular-type leaf**: Cauchy–Schwarz-ready bound for the two `(r,s)`-sums of `regBd`. -/
theorem reg_rs_proved (Cb Cε e : ℝ) (hCb : 0 ≤ Cb) (hCε : 0 ≤ Cε) (he : 0 < e) (_he1 : e ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : ℤ) (C D N R S ε0 M : ℝ), AsCtx a C D N R S ε0 M →
    ∀ ℓ : ℕ, ℓ ≤ 2 → ∀ τ : ℝ, ∀ y : ℕ → ℕ → ℕ → ℂ, ∀ n'' : ℕ, 1 ≤ n'' → ∀ T : ℝ,
    rsSum R S (fun r s => l2sq (N / 2 / n'') (y r s)) ≤ T →
    2 * R * rsSum R S (fun r s => regBd Cb (Z0 a C M N r s * 2 ^ ℓ) Cε (1 / ((r * s : ℕ) : ℝ)) e M
        (l2sq M (fun m => conj (eT τ (Real.sqrt m))))) *
      rsSum R S (fun r s => regBd Cb (Z0 a C M N r s * 2 ^ ℓ) Cε (1 / ((r * s : ℕ) : ℝ)) e
        (N / 2 / n'') (l2sq (N / 2 / n'') (y r s))) ≤
    K * (2 * asX a C D N R S) ^ (10 * e) * (M / (S * (1 + asW a C M N R S))) *
      ((N / n'' + R * S + asAm a C M N S) * (M + R * S + asAm a C M N S) * T) := by
  refine ⟨54 * (64 * Cb * Cε) ^ 2 * (163 + 1 / e) ^ 2 * 160 ^ 2, by positivity, ?_⟩
  intro a C D N R S ε0 M hctx ℓ hℓ τ y n'' hn'' T hT
  obtain ⟨hC, hM, hN, hR, hS, hY1, hMY, hNY, hWY, hWY'⟩ := asCtx_facts hctx
  have ha : a ≠ 0 := hctx.1
  have hR1 : 1 / 2 ≤ R := by linarith [hctx.2.2.2.2.1]
  have hS1 : 1 / 2 ≤ S := hctx.2.2.2.2.2.1
  have hM1 : 1 / 2 ≤ M := hctx.2.2.2.2.2.2.2.2.1
  have hn1 : (1 : ℝ) ≤ n'' := by exact_mod_cast hn''
  have hN' : 0 ≤ N / 2 / n'' := by positivity
  have hl2 : ∀ (L : ℝ) (A : ℕ → ℂ), 0 ≤ l2sq L A := fun L A => by unfold l2sq; positivity
  have hT0 : 0 ≤ T := le_trans (rsSum_nonneg fun r _ s _ => hl2 _ _) hT
  have hl1 : l2sq M (fun m => conj (eT τ (Real.sqrt m))) ≤ 3 * M :=
    l2sq_unimod hM1 _ (fun m => by simp [norm_eT])
  obtain ⟨hZW1, hZW2⟩ := Zh_sq_bounds a hC hM.le hN.le hR hS hℓ
  have ha0 : 0 < |(a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ha)
  have hW0 : 0 < asW a C M N R S := by unfold asW; positivity
  have hZ0 : 0 ≤ Zh a C M N R S ℓ := Zh_nonneg a hC hM.le hN.le hR hS ℓ
  have hZ : 0 < Zh a C M N R S ℓ := by
    rcases hZ0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hZW1; norm_num at hZW1; linarith
  have hY0 : 0 < 2 * asX a C D N R S := by linarith
  have hY3 : 0 < (2 * asX a C D N R S) ^ 3 := by positivity
  have hLg := log_scale_le hY1 hZ he (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_right hZW1 hY3.le])
  set Y := 2 * asX a C D N R S with hYdef
  set Z := Zh a C M N R S ℓ with hZdef
  set Lg := 3 + |Real.log Z| with hLgdef
  have hRS : 0 < R * S := by positivity
  have hLg0 : 0 ≤ Lg := by positivity
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (?_ : _ ≤ 9 * (R * S) * (64 * Cb * Lg * ((R * S * (1 + Z) ^ 2 + 3 * M ^ (1 + e)) /
      (R * S * (1 + Z))) * (Cε * (3 * M)))) (by positivity))
    (?_ : _ ≤ 64 * Cb * Lg * ((R * S * (1 + Z) ^ 2 + 3 * (N / 2 / n'') ^ (1 + e)) /
      (R * S * (1 + Z))) * Cε * T) ?_ (by positivity)) ?_
  · apply rsSum_le_const hR1 hS1 (by positivity)
    intro r hr s hs
    refine (regBd_rs_le ha hC hM hN hR hS hCb hCε (hl2 _ _) hM.le ℓ hr hs).2.trans ?_
    gcongr
  · refine (rsSum_le_mul (g := fun r s => l2sq (N / 2 / n'') (y r s))
      (c := 64 * Cb * Lg * ((R * S * (1 + Z) ^ 2 + 3 * (N / 2 / n'') ^ (1 + e)) /
        (R * S * (1 + Z))) * Cε)
      fun r hr s hs => ?_).trans ?_
    · refine (regBd_rs_le ha hC hM hN hR hS hCb hCε (hl2 _ _) hN' ℓ hr hs).2.trans
        (le_of_eq ?_)
      ring
    · exact mul_le_mul_of_nonneg_left hT (by positivity)
  · exact rsSum_nonneg fun r hr s hs =>
      (regBd_rs_le ha hC hM hN hR hS hCb hCε (hl2 _ _) hN' ℓ hr hs).1
  · exact reg_rs_final he hY1 hR hS hZ0 hM.le hN' hT0 hLg0 hLg
      (RS_one_add_Zh_sq a hC hM.le hN.le hR hS hℓ) (inv_one_add_Zh_sq a hC hM.le hN.le hR hS ℓ)
      hMY (by have := div_le_self (by positivity : 0 ≤ N / 2) hn1; linarith)
      (by unfold asAm; positivity) hW0.le
      (by rw [div_le_div_iff_of_pos_right (by positivity)]; linarith)

end Thm102S
end Goldbach1745928.V7.Spectral
