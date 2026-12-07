import Goldbach1745928.V7.Lichtman.Lemma51Exps

/-!
# Lichtman, Lemma 5.1, from Theorem 1.8 with `q₀ = 1`: `lemma51_of_thm18`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real Goldbach1745928.V7.Spectral

noncomputable section

theorem hRange_eq_empty {H : ℝ} (hH : H < 1) : hRange H = ∅ := by
  unfold hRange
  have : ⌊H⌋₊ = 0 := Nat.floor_eq_zero.mpr hH
  rw [this]
  ext h; simp

theorem lemma51W_eq_zero (α γ lam : ℕ → ℂ) (a : ℤ) (d : ℕ) (N Q Q' R S H B₁ B₂ Cl x : ℝ)
    (𝒩 : Set (ℕ × ℕ)) (hH : H < 1) : lemma51W α γ lam a d N Q Q' R S H B₁ B₂ Cl x 𝒩 = 0 := by
  unfold lemma51W lemma51Inner
  simp [hRange_eq_empty hH]

theorem upow {x : ℝ} (hx : 0 ≤ x) (ε : ℝ) (n : ℕ) (c : ℝ) (hc : ε / 1000 * n = c) :
    (x ^ (ε / 1000)) ^ n = x ^ c := by
  rw [rpow_pow_nat hx, hc]

/-- Theorem 1.8 with a nonnegative constant. -/
theorem h18_nonneg {K0 εT ε0 Cst : ℝ}
    (h : ∀ C D N R S : ℝ, 1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 / 2 ≤ S →
      ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b →
      ∀ g : (Fin 5 → ℝ) → ℂ, Thm18Weight C D ε0 lB g → IsProdWeight g →
      ∀ a : ℤ, a ≠ 0 → QuintCoprime a b →
        ‖quintSum a 1 0 0 C D N R S b g‖ ≤
          Cst * (|(a : ℝ)| * (1 : ℕ) * C * D * N * R * S) ^ (εT + K0 * ε0) *
            ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (lichtmanJsq (7 / 32) a 1 C D N R S b)) :
    ∀ C D N R S : ℝ, 1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 / 2 ≤ S →
      ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b →
      ∀ g : (Fin 5 → ℝ) → ℂ, Thm18Weight C D ε0 lB g → IsProdWeight g →
      ∀ a : ℤ, a ≠ 0 → QuintCoprime a b →
        ‖quintSum a 1 0 0 C D N R S b g‖ ≤
          max Cst 0 * (|(a : ℝ)| * (1 : ℕ) * C * D * N * R * S) ^ (εT + K0 * ε0) *
            ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (lichtmanJsq (7 / 32) a 1 C D N R S b) := by
  intro C D N R S h1 h2 h3 h4 h5 b hb g hg hpg a ha hab
  refine (h C D N R S h1 h2 h3 h4 h5 b hb g hg hpg a ha hab).trans ?_
  have h0 : 0 ≤ (|(a : ℝ)| * (1 : ℕ) * C * D * N * R * S) ^ (εT + K0 * ε0) *
      ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have := mul_le_mul_of_nonneg_right (le_max_left Cst 0) h0
  have e : ∀ c : ℝ, c * (|(a : ℝ)| * (1 : ℕ) * C * D * N * R * S) ^ (εT + K0 * ε0) *
      ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (lichtmanJsq (7 / 32) a 1 C D N R S b) =
      c * ((|(a : ℝ)| * (1 : ℕ) * C * D * N * R * S) ^ (εT + K0 * ε0) *
      ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) * Real.sqrt (lichtmanJsq (7 / 32) a 1 C D N R S b) :=
    fun c => by ring
  rw [e, e]
  exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)

set_option maxHeartbeats 4000000 in
/-- **Lemma 5.1 for fixed `ε` and `x`, case `H' ≥ 1`.** -/
theorem lemma51_fixed {K0 ε0 ε Cst A1 A2 Kl c₀ : ℝ} (hK0 : 0 ≤ K0) (hε : 0 < ε) (hε1 : ε < 1 / 100)
    (hε0 : 0 < ε0) (hε01 : ε0 ≤ 1) (hKε : K0 * ε0 ≤ ε / 1000) (hCst : 0 ≤ Cst)
    (h18 : ∀ C D N R S : ℝ, 1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 / 2 ≤ S →
      ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b →
      ∀ g : (Fin 5 → ℝ) → ℂ, Thm18Weight C D ε0 lB g → IsProdWeight g →
      ∀ a : ℤ, a ≠ 0 → QuintCoprime a b →
        ‖quintSum a 1 0 0 C D N R S b g‖ ≤
          Cst * (|(a : ℝ)| * (1 : ℕ) * C * D * N * R * S) ^ (ε / 1000 + K0 * ε0) *
            ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (lichtmanJsq (7 / 32) a 1 C D N R S b))
    (hτ : ∀ x : ℝ, 1 ≤ x → ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 100 * x ^ 2 →
      (m.divisors.card : ℝ) ≤ A1 * (x ^ (ε / 1000)) ^ 3)
    (hnsd : ∀ x : ℝ, 1 ≤ x → ∀ a : ℤ, a ≠ 0 → ∀ M' : ℝ, 1 ≤ M' →
      |(a : ℝ)| * M' ≤ 10 * x ^ 4 →
      ((smoothDivisors a M').card : ℝ) ≤ A2 * (x ^ (ε / 1000)) ^ 4)
    (hlog : ∀ x : ℝ, 1 ≤ x → ∀ S : ℝ, 1 ≤ S → S ≤ x →
      3 + 2 * Real.log ((⌊2 * S⌋₊ + 1 : ℕ) : ℝ) ≤ Kl * x ^ (ε / 1000))
    (hA1 : 0 ≤ A1) (hc₀ : 1 ≤ c₀) (Cl : ℝ) {x : ℝ} (hx410 : 410 ≤ x) (hc6 : c₀ ≤ x ^ (6 * ε))
    {N M Q Q' R S H' B₁ B₂ : ℝ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hQ : 1 / 2 ≤ Q) (hR : 1 / 2 ≤ R) (hNR : 1 ≤ N * R)
    (hS : 1 ≤ S) (hxNM : x ≤ c₀ * (N * M)) (hQN : Q < N / x ^ ε) (hQ' : Q' ≤ 2 * Q)
    (hH' : H' ≤ x ^ (ε / 100) * Q * R ^ 2 * S ^ 2 / M) (hH1 : 1 ≤ H')
    (h51 : N ^ 2 * R ^ 2 * S < x ^ (1 - 7 * ε))
    {a : ℤ} (ha : a ≠ 0) (haX : |(a : ℝ)| < x ^ (1 + ε))
    (h52 : |(a : ℝ)| ^ lichtmanTheta * N * R ^ 2 * S ^ 5 * Q < x ^ (2 - 14 * ε))
    (h53 : (N * R / S) ^ (2 * lichtmanTheta) * N * R ^ 2 * S ^ 5 * Q < x ^ (2 - 14 * ε))
    {d : ℕ} (hd : 1 ≤ d) (𝒩 : Set (ℕ × ℕ)) :
    (∀ α γ lam : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → (∀ n, ‖lam n‖ ≤ 1) →
      ‖lemma51W α γ lam a d N Q Q' R S H' B₁ B₂ Cl x 𝒩‖ * x ^ ε ≤
        Kl * Real.sqrt (3072 * A3c A1 A2 c₀ Cst) * (N ^ 2 / Q)) ∧
    (∀ (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℂ) (l : ℕ → ℂ) (η : ℤ → ℂ),
      (∀ o ∈ oBox a N Q Q' R S, ‖w o‖ ≤ 1 / (R ^ 2 * S ^ 2 * Q)) →
      (∀ o, w o ≠ 0 → outerO a d N B₂ Cl x 𝒩 o) → (∀ s, ‖l s‖ ≤ 1) → (∀ h, ‖η h‖ ≤ 1) →
      ‖lemma51Outer w l η a d N Q Q' R S H'‖ * x ^ ε ≤
        Real.sqrt (3072 * A3c A1 A2 c₀ Cst) * (N ^ 2 / Q)) := by
  have hx1 : 1 < x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hxp : 0 < x := by linarith
  have hN0 : 0 < N := by linarith
  have hR0 : 0 < R := by linarith
  have hS0 : 0 < S := by linarith
  have hM0 : 0 < M := by linarith
  have hQ0 : 0 < Q := by linarith
  have hxe1 : 1 ≤ x ^ ε := Real.one_le_rpow hx1.le hε.le
  have hQNle : Q ≤ N := le_trans hQN.le (div_le_self hN0.le hxe1)
  have hNQ1 : 1 ≤ N / Q := by rw [le_div_iff₀ hQ0]; linarith
  -- `N²R²S ≤ x`, `S ≤ x`
  have hx17 : x ^ (1 - 7 * ε) ≤ x := by
    calc x ^ (1 - 7 * ε) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      _ = x := Real.rpow_one x
  have hNRS2 : N ^ 2 * R ^ 2 * S ≤ x := by linarith
  have hNR1 : 1 ≤ N ^ 2 * R ^ 2 := by
    have : N ^ 2 * R ^ 2 = (N * R) ^ 2 := by ring
    rw [this]; exact one_le_pow₀ hNR
  have hSx : S ≤ x := le_trans (le_mul_of_one_le_left hS0.le hNR1) hNRS2
  have hNRSx : N * R * S ≤ x := by
    refine le_trans ?_ hNRS2
    have h1 : N * R ≤ N ^ 2 * R ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 hS0.le
  have hS2 : S ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hS0.le hSx 2
  have hG := G_bound hN0 hM0 hR0 hS0 hxp hxNM h51
  obtain ⟨hHS, hNQH⟩ := H_bounds hN0 hM0 hQ0 hR0 hS0 hx1.le hε.le hc6 hG hQN hH'
  have hY : N / Q * (4 * H' * S) = 4 * S * (N / Q * H') := by ring
  have hNQH1 : 1 ≤ N / Q * H' := one_le_mul_of_one_le_of_one_le hNQ1 hH1
  have hY1 : 1 ≤ N / Q * (4 * H' * S) := by
    rw [hY]; have : 1 ≤ 4 * S := by linarith
    exact one_le_mul_of_one_le_of_one_le this hNQH1
  have hY4 : N / Q * (4 * H' * S) ≤ 4 * S ^ 2 := by
    rw [hY]
    calc 4 * S * (N / Q * H') ≤ 4 * S * S := mul_le_mul_of_nonneg_left hNQH (by positivity)
      _ = 4 * S ^ 2 := by ring
  have hax2 : |(a : ℝ)| ≤ x ^ 2 := by
    have : x ^ (1 + ε) ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    rw [Real.rpow_two] at this; linarith
  have hu1 : 1 ≤ x ^ (ε / 1000) := Real.one_le_rpow hx1.le (by positivity)
  have hHq : H' ≤ x ^ (ε / 100) * (Q * R ^ 2 * S ^ 2 / M) := by
    calc H' ≤ x ^ (ε / 100) * Q * R ^ 2 * S ^ 2 / M := hH'
      _ = _ := by ring
  have hT0 : 0 ≤ A1 * (x ^ (ε / 1000)) ^ 3 := by positivity
  have hLz : 4 * S ^ 2 ≤ 100 * x ^ 2 := by linarith
  have hL : 4 * H' * S ≤ 100 * x ^ 2 := by nlinarith
  have hYL : 2 * (N / Q * (4 * H' * S)) ≤ 100 * x ^ 2 := by linarith
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hL8 : 8 * (N * R * S) ≤ 100 * x ^ 2 := by linarith
  have hA : |(a : ℝ)| ≤ x * x ^ ε := by
    have : x ^ (1 + ε) = x * x ^ ε := by rw [Real.rpow_add hxp, Real.rpow_one]
    linarith
  have hZ : (|(a : ℝ)| ^ ((7 : ℝ) / 32) + (N * R / S) ^ (2 * ((7 : ℝ) / 32))) *
      (N * R ^ 2 * S ^ 5 * Q) ≤ 2 * x ^ (2 - 14 * ε) := by
    unfold lichtmanTheta at h52 h53
    have e : (|(a : ℝ)| ^ ((7 : ℝ) / 32) + (N * R / S) ^ (2 * ((7 : ℝ) / 32))) *
      (N * R ^ 2 * S ^ 5 * Q) = |(a : ℝ)| ^ ((7 : ℝ) / 32) * N * R ^ 2 * S ^ 5 * Q +
        (N * R / S) ^ (2 * ((7 : ℝ) / 32)) * N * R ^ 2 * S ^ 5 * Q := by ring
    rw [e]; linarith
  have hX : ∀ Tb Tc : ℝ, 0 ≤ Tb → 0 ≤ Tc → Tb ≤ 8 * (N * R) → Tc ≤ 16 * (N * R * S) →
      |(a : ℝ)| * (4 / 5 * Tc) * (4 / 5 * Tb) * (N / Q * (4 * H' * S)) * S ^ 2 ≤ x ^ (8 : ℝ) := by
    intro Tb Tc hTb hTc hTb' hTc'
    have hTT : Tc * Tb ≤ 128 * x := by
      have := mul_le_mul hTc' hTb' hTb (by positivity)
      have e : 16 * (N * R * S) * (8 * (N * R)) = 128 * (N ^ 2 * R ^ 2 * S) := by ring
      nlinarith
    have hYx : N / Q * (4 * H' * S) ≤ 4 * x ^ 2 := by linarith
    have e8 : x ^ (8 : ℝ) = x ^ 8 := by exact_mod_cast Real.rpow_natCast x 8
    rw [e8]
    have hY0 : 0 ≤ N / Q * (4 * H' * S) := by linarith
    calc |(a : ℝ)| * (4 / 5 * Tc) * (4 / 5 * Tb) * (N / Q * (4 * H' * S)) * S ^ 2
        = 16 / 25 * (|(a : ℝ)| * (Tc * Tb) * (N / Q * (4 * H' * S)) * S ^ 2) := by ring
      _ ≤ 16 / 25 * (x ^ 2 * (128 * x) * (4 * x ^ 2) * x ^ 2) := by gcongr
      _ = 1310.72 / 4 * x ^ 7 * 1 := by ring
      _ ≤ x ^ 7 * x := by nlinarith [pow_pos hxp 7]
      _ = x ^ 8 := by ring
  have hEu : x ^ (ε / 100) ≤ (x ^ (ε / 1000)) ^ 10 := by
    rw [upow hx0 ε 10 (ε / 100) (by push_cast; ring)]
  have hGu : N * R ^ 2 * S / M * (x ^ (ε / 1000)) ^ 7000 ≤ c₀ := by
    rw [upow hx0 ε 7000 (7 * ε) (by push_cast; ring)]; exact hG
  have hXe : (x ^ (8 : ℝ)) ^ (ε / 1000 + K0 * ε0) ≤ 455 * (x ^ (ε / 1000)) ^ 16 := by
    rw [upow hx0 ε 16 (16 * ε / 1000) (by push_cast; ring), ← Real.rpow_mul hx0]
    have : x ^ (8 * (ε / 1000 + K0 * ε0)) ≤ x ^ (16 * ε / 1000) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    have : 0 ≤ x ^ (16 * ε / 1000) := by positivity
    linarith
  have hxε : x ^ ε ≤ (x ^ (ε / 1000)) ^ 1000 := by
    rw [upow hx0 ε 1000 ε (by push_cast; ring)]
  have hn : ((smoothDivisors a (2 * (N / Q * (4 * H' * S)))).card : ℝ) ≤
      A2 * (x ^ (ε / 1000)) ^ 4 := by
    refine hnsd x hx1.le a ha _ (by linarith) ?_
    have h2 : 2 * (N / Q * (4 * H' * S)) ≤ 8 * x ^ 2 := by linarith
    have : x ^ 2 * x ^ 2 = x ^ 4 := by ring
    calc |(a : ℝ)| * (2 * (N / Q * (4 * H' * S))) ≤ x ^ 2 * (8 * x ^ 2) := by
          gcongr
      _ ≤ 10 * x ^ 4 := by nlinarith [pow_pos hxp 4]
  have hZr : x ^ (2 - 14 * ε) / x ^ 2 * (x ^ (ε / 1000)) ^ 14000 ≤ 1 := by
    rw [upow hx0 ε 14000 (14 * ε) (by push_cast; ring)]
    have e : x ^ (2 - 14 * ε) * x ^ (14 * ε) = x ^ 2 := by
      rw [← Real.rpow_add hxp]; norm_num
    rw [div_mul_eq_mul_div, e, div_self (by positivity)]
  have key := final_step (εT := ε / 1000) hK0 (by positivity) hε0 hε01 hCst h18 ha hd 𝒩 (B₁ := B₁) (B₂ := B₂) (Cl := Cl) hN hR hNR hS hM0 hQ hQNle hQ' hx1 hε.le
    (by linarith) (Real.one_le_rpow hx1.le (by positivity)) (by linarith) hHS hHq
    hY1 (by linarith) hT0 (hτ x hx1.le) hLz hL hYL hL8 hA hxNM hZ hX hu1 le_rfl hEu hGu hXe
    hxε hn hZr (hlog x hx1.le S hS hSx)
  rw [upow hx0 ε 1000 ε (by push_cast; ring)] at key
  exact key

end

end Goldbach1745928.V7.Lichtman
