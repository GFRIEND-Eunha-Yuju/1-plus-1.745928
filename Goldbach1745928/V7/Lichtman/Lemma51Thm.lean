import Goldbach1745928.V7.Lichtman.Lemma51Main
import Goldbach1745928.V7.Lichtman.Lemma51Outer

/-!
# **Lichtman, Lemma 5.1, from Theorem 1.8 (`q₀ = 1`).**
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real Goldbach1745928.V7.Spectral

noncomputable section

theorem c6_of_large {c₀ ε x : ℝ} (hc₀ : 1 ≤ c₀) (hε : 0 < ε) (hx : c₀ ^ (1 / (6 * ε)) ≤ x) :
    c₀ ≤ x ^ (6 * ε) := by
  have h0 : 0 ≤ c₀ ^ (1 / (6 * ε)) := by positivity
  have := Real.rpow_le_rpow h0 hx (by positivity : (0 : ℝ) ≤ 6 * ε)
  rw [← Real.rpow_mul (by linarith), one_div_mul_cancel (by positivity), Real.rpow_one] at this
  exact this

/-- **Lichtman, Lemma 5.1, from Theorem 1.8 with `q₀ = 1`.** -/
theorem lemma51_of_thm18 (h : Spectral.LichtmanThm18Q1) : LichtmanLemma51 := by
  obtain ⟨K0, hK0, hT18⟩ := h
  refine ⟨1 / 100, by norm_num, fun ε hε hε1 c₀ hc₀ Cl => ?_⟩
  have hε0 : 0 < min 1 (ε / (1000 * (K0 + 1))) := lt_min one_pos (by positivity)
  have hε01 : min 1 (ε / (1000 * (K0 + 1))) ≤ 1 := min_le_left _ _
  have hKε : K0 * min 1 (ε / (1000 * (K0 + 1))) ≤ ε / 1000 := by
    have h1 : min 1 (ε / (1000 * (K0 + 1))) ≤ ε / (1000 * (K0 + 1)) := min_le_right _ _
    calc K0 * min 1 (ε / (1000 * (K0 + 1))) ≤ (K0 + 1) * (ε / (1000 * (K0 + 1))) :=
          mul_le_mul (by linarith) h1 hε0.le (by linarith)
      _ = ε / 1000 := by field_simp
  obtain ⟨Cst, hCst⟩ := hT18 (ε / 1000) (by positivity) _ hε0 lB
  obtain ⟨A1, hA1, hτ⟩ := tau_const2 (η := ε / 1000) (by positivity)
  obtain ⟨A2, hA2, hnsd⟩ := nsd_const (η := ε / 1000) (by positivity)
  obtain ⟨Kl, hKl, hlog⟩ := log_const (η := ε / 1000) (by positivity) (by linarith)
  refine ⟨Kl * Real.sqrt (3072 * A3c A1 A2 c₀ (max Cst 0)), max 410 (c₀ ^ (1 / (6 * ε))),
    fun x hx N M Q Q' R S H' B₁ B₂ hN hM hQ hR hS hxNM _ hQN hQ' hH' h51 a ha haX h52 h53
      d hd _ 𝒩 _ α γ lam hα hγ hlam => ?_⟩
  have hx410 : 410 ≤ x := le_trans (le_max_left _ _) hx
  have hc6 := c6_of_large hc₀ hε (le_trans (le_max_right _ _) hx)
  have hK : 0 ≤ Kl * Real.sqrt (3072 * A3c A1 A2 c₀ (max Cst 0)) := by positivity
  have hQ0 : 0 < Q := by linarith
  have hxe : 0 < x ^ ε := by positivity
  rcases lt_or_ge H' 1 with hH1 | hH1
  · rw [lemma51W_eq_zero α γ lam a d N Q Q' R S H' B₁ B₂ Cl x 𝒩 hH1, norm_zero]
    positivity
  have key := lemma51_fixed hK0 hε hε1 hε0 hε01 hKε (le_max_right Cst 0)
    (h18_nonneg (hCst)) hτ hnsd hlog hA1 hc₀ Cl hx410 hc6 hN hM hQ (by linarith)
    (one_le_mul_of_one_le_of_one_le hN hR) hS hxNM hQN hQ' hH' hH1
    h51 ha haX h52 h53 hd 𝒩 (B₁ := B₁) (B₂ := B₂)
  have key := key.1 α γ lam hα hγ hlam
  rw [← le_div_iff₀ hxe] at key
  calc _ ≤ _ := key
    _ = _ := by field_simp

theorem lemma51Outer_eq_zero (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℂ) (l : ℕ → ℂ) (η : ℤ → ℂ) (a : ℤ)
    (d : ℕ) (N Q Q' R S H : ℝ) (hH : H < 1) : lemma51Outer w l η a d N Q Q' R S H = 0 := by
  unfold lemma51Outer lemma51Ieta
  simp [hRange_eq_empty hH]

theorem w_bound_oBox {a : ℤ} {N Q Q' R S : ℝ} (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S)
    {w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℂ}
    (hw : ∀ o, ‖w o‖ ≤ 1 / (((o.1 * o.2.1 * o.2.2.1 * o.2.2.2.1 : ℕ) : ℝ) * S))
    (o : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (ho : o ∈ oBox a N Q Q' R S) :
    ‖w o‖ ≤ 1 / (R ^ 2 * S ^ 2 * Q) := by
  refine (hw o).trans ?_
  obtain ⟨q, r₁, r₂, s₂, n₁, n₂⟩ := o
  simp only [oBox, Finset.mem_product] at ho
  obtain ⟨hq, hr₁, hr₂, hs₂, -, -⟩ := ho
  have hq' : Q ≤ (q : ℝ) := by
    unfold qSet at hq
    exact (Nat.le_ceil Q).trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1)
  have hr₁' := ((mem_dyadic hR.le).mp hr₁).1
  have hr₂' := ((mem_dyadic hR.le).mp hr₂).1
  have hs₂' := ((mem_dyadic hS.le).mp hs₂).1
  have hden : R ^ 2 * S ^ 2 * Q ≤ ((q * r₁ * r₂ * s₂ : ℕ) : ℝ) * S := by
    push_cast
    have := mul_le_mul hr₁'.le hr₂'.le hR.le (by linarith)
    have := mul_le_mul this hs₂'.le hS.le (by positivity)
    have := mul_le_mul this hq' hQ.le (by positivity)
    nlinarith
  exact one_div_le_one_div_of_le (by positivity) hden

/-- **Lichtman, Lemma 5.1, general outer form, from Theorem 1.8 with `q₀ = 1`.** -/
theorem lemma51O_of_thm18 (h : Spectral.LichtmanThm18Q1) : LichtmanLemma51O := by
  obtain ⟨K0, hK0, hT18⟩ := h
  refine ⟨1 / 100, by norm_num, fun ε hε hε1 c₀ hc₀ Cl => ?_⟩
  have hε0 : 0 < min 1 (ε / (1000 * (K0 + 1))) := lt_min one_pos (by positivity)
  have hε01 : min 1 (ε / (1000 * (K0 + 1))) ≤ 1 := min_le_left _ _
  have hKε : K0 * min 1 (ε / (1000 * (K0 + 1))) ≤ ε / 1000 := by
    have h1 : min 1 (ε / (1000 * (K0 + 1))) ≤ ε / (1000 * (K0 + 1)) := min_le_right _ _
    calc K0 * min 1 (ε / (1000 * (K0 + 1))) ≤ (K0 + 1) * (ε / (1000 * (K0 + 1))) :=
          mul_le_mul (by linarith) h1 hε0.le (by linarith)
      _ = ε / 1000 := by field_simp
  obtain ⟨Cst, hCst⟩ := hT18 (ε / 1000) (by positivity) _ hε0 lB
  obtain ⟨A1, hA1, hτ⟩ := tau_const2 (η := ε / 1000) (by positivity)
  obtain ⟨A2, hA2, hnsd⟩ := nsd_const (η := ε / 1000) (by positivity)
  obtain ⟨Kl, hKl, hlog⟩ := log_const (η := ε / 1000) (by positivity) (by linarith)
  refine ⟨Real.sqrt (3072 * A3c A1 A2 c₀ (max Cst 0)),
    max (max 410 (c₀ ^ (1 / (6 * ε)))) ((4 : ℝ) ^ (1 / ε)),
    fun x hx N M Q Q' R S H' B₂ hN hM hQ hR hS hxNM _ hQN hQ' hH' h51 a ha haX h52 h53
      d hd _ 𝒩 _ w l η hw hsupp hl hη => ?_⟩
  have hx' : max 410 (c₀ ^ (1 / (6 * ε))) ≤ x := le_trans (le_max_left _ _) hx
  have hx410 : 410 ≤ x := le_trans (le_max_left _ _) hx'
  have hc6 := c6_of_large hc₀ hε (le_trans (le_max_right _ _) hx')
  have hx4 : (4 : ℝ) ≤ x ^ ε := by
    have h0 : 0 ≤ (4 : ℝ) ^ (1 / ε) := by positivity
    have := Real.rpow_le_rpow h0 (le_trans (le_max_right _ _) hx) hε.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at this
  have hN2 : 2 ≤ N := by
    have hxp : 0 < x ^ ε := by positivity
    have := (lt_div_iff₀ hxp).mp hQN
    nlinarith
  have hNR : 1 ≤ N * R := by nlinarith
  have hQ0 : 0 < Q := by linarith
  have hxe : 0 < x ^ ε := by positivity
  rcases lt_or_ge H' 1 with hH1 | hH1
  · rw [lemma51Outer_eq_zero w l η a d N Q Q' R S H' hH1, norm_zero]
    positivity
  have key := lemma51_fixed hK0 hε hε1 hε0 hε01 hKε (le_max_right Cst 0)
    (h18_nonneg (hCst)) hτ hnsd hlog hA1 hc₀ Cl hx410 hc6 hN hM hQ hR hNR hS hxNM hQN hQ' hH' hH1
    h51 ha haX h52 h53 hd 𝒩 (B₁ := 0) (B₂ := B₂)
  have key := key.2 w l η (w_bound_oBox hQ0 (by linarith) (by linarith) hw) hsupp hl hη
  rw [← le_div_iff₀ hxe] at key
  calc _ ≤ _ := key
    _ = _ := by field_simp

end

end Goldbach1745928.V7.Lichtman
