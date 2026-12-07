import Goldbach1745928.V7.Spectral.LargeSieveP3Diag
import Goldbach1745928.V7.Spectral.LargeSieveP3DiagSum
import Goldbach1745928.V7.Spectral.LargeSieveP3Asm

/-!
# P3 (DI Proposition 3 with amplitude `1`), assembled (spec1)

`|∑_{m ∈ Mu} ∑_{n ∈ Mv} u_m v_n S(m,n;c) e(θ'√m√n)|² ≤ ‖u‖²‖v‖² · (off + diag)` with the
off-diagonal term `|Mu| c² · 3NK(Kc/N)^A` and the diagonal term `9Nσ(c) + 6τ(c)√(XY)`,
`X = 3N`, `Y = 8KN/θ'²`.  The `m`-set `Mu` must have small spread
(`|θ'|·|√m₁ - √m₂| ≤ √N/(2c)`); the consumer splits `(N, 2N]` into short pieces.
-/

open Finset

namespace Goldbach1745928.V7.Spectral.P3

open NSP

lemma csum_boxR_zero {N : ℝ} (hN : 0 < N) (A : ℕ) (c : ℕ) (k : ℤ) (β : ℝ) :
    Csum c (boxR N A) (fun n => etaR N n) k β = Csum c (boxR N 0) (fun n => etaR N n) k β := by
  unfold Csum
  symm
  refine sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
  · simp only [boxR, mem_Icc] at hn ⊢; omega
  · have hb : boxB N < n := by simp only [boxR, mem_Icc] at hn hn'; omega
    have hb' : 5 * N / 2 ≤ (n : ℝ) := by
      have : (boxB N : ℝ) < n := by exact_mod_cast hb
      have := Int.le_ceil (5 * N / 2); simp only [boxB] at *; linarith
    have : etaR N (n : ℝ) = 0 := etaR_zero hN (fun h => by linarith [h.2])
    simp only [this, Complex.ofReal_zero, zero_mul]

lemma sqrt_diff_sq_ge {N : ℝ} {m1 m2 : ℤ} (h1 : N ≤ m1 ∧ (m1 : ℝ) ≤ 2 * N)
    (h2 : N ≤ m2 ∧ (m2 : ℝ) ≤ 2 * N) (hN : 0 < N) :
    ((m1 - m2 : ℤ) : ℝ) ^ 2 / (8 * N) ≤ (Real.sqrt m1 - Real.sqrt m2) ^ 2 := by
  have p1 : (0 : ℝ) ≤ m1 := by linarith
  have p2 : (0 : ℝ) ≤ m2 := by linarith
  have s1 := Real.sq_sqrt p1
  have s2 := Real.sq_sqrt p2
  have hs : Real.sqrt m1 + Real.sqrt m2 ≤ 2 * Real.sqrt (2 * N) := by
    have := Real.sqrt_le_sqrt h1.2; have := Real.sqrt_le_sqrt h2.2; linarith
  have h8 : (Real.sqrt m1 + Real.sqrt m2) ^ 2 ≤ 8 * N := by
    have h0 : 0 ≤ Real.sqrt m1 + Real.sqrt m2 := by positivity
    calc (Real.sqrt m1 + Real.sqrt m2) ^ 2 ≤ (2 * Real.sqrt (2 * N)) ^ 2 :=
          pow_le_pow_left₀ h0 hs 2
      _ = 8 * N := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hid : ((m1 - m2 : ℤ) : ℝ) ^ 2 =
      (Real.sqrt m1 - Real.sqrt m2) ^ 2 * (Real.sqrt m1 + Real.sqrt m2) ^ 2 := by
    push_cast; rw [← mul_pow]
    have : (Real.sqrt m1 - Real.sqrt m2) * (Real.sqrt m1 + Real.sqrt m2) = (m1 : ℝ) - m2 := by
      nlinarith
    rw [this]
  rw [hid, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left h8 (sq_nonneg _)

/-- Diagonal hypothesis for `p3_abstract`: `‖C(0, β)‖ ≤ gW (3N) (8KN/θ'²) |m₁ - m₂|`. -/
lemma p3_diag_gW {K2 : ℝ} (hK2 : 0 < K2) (hd : ∀ {N : ℝ}, 80 ≤ N → ∀ (c : ℕ), ∀ {β : ℝ}, β ≠ 0 →
      |β| ≤ Real.sqrt N / 2 → ‖Csum c (boxR N 2) (fun n => etaR N n) 0 β‖ ≤ K2 / β ^ 2)
    {N : ℝ} (hN : 80 ≤ N) (A c : ℕ) (hc : 0 < c) {θ' : ℝ} (hθ : θ' ≠ 0) {m1 m2 : ℤ}
    (h1 : N ≤ m1 ∧ (m1 : ℝ) ≤ 2 * N) (h2 : N ≤ m2 ∧ (m2 : ℝ) ≤ 2 * N)
    (hβ : |θ'| * |Real.sqrt m1 - Real.sqrt m2| ≤ Real.sqrt N / (2 * c)) :
    ‖Csum c (boxR N A) (fun n => etaR N n) 0 (θ' * (Real.sqrt m1 - Real.sqrt m2))‖ ≤
      gW (3 * N) (8 * K2 * N / θ' ^ 2) (m1 - m2).natAbs := by
  have hN0 : 0 < N := by linarith
  rw [csum_boxR_zero hN0 A, ← csum_boxR_zero hN0 2]
  have htriv := csum_triv c (N := N) (by norm_num; linarith) 0 (θ' * (Real.sqrt m1 - Real.sqrt m2))
  unfold gW
  split_ifs with h0
  · exact htriv
  refine le_min htriv ?_
  have hne : m1 ≠ m2 := fun h => h0 (by rw [h, sub_self]; rfl)
  have hs : Real.sqrt m1 - Real.sqrt m2 ≠ 0 := by
    intro h
    have : Real.sqrt m1 = Real.sqrt m2 := by linarith
    have := (Real.sqrt_inj (by linarith) (by linarith)).1 this
    exact hne (by exact_mod_cast this)
  have hβ0 : θ' * (Real.sqrt m1 - Real.sqrt m2) ≠ 0 := mul_ne_zero hθ hs
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hβ2 : |θ' * (Real.sqrt m1 - Real.sqrt m2)| ≤ Real.sqrt N / 2 := by
    rw [abs_mul]; refine hβ.trans ?_
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) (by linarith)
  refine (hd hN c hβ0 hβ2).trans ?_
  have hsq := sqrt_diff_sq_ge h1 h2 hN0
  have hh : ((m1 - m2 : ℤ) : ℝ) ^ 2 = (((m1 - m2).natAbs : ℕ) : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [← hh]
  have hh0 : 0 < ((m1 - m2 : ℤ) : ℝ) ^ 2 := by
    have : ((m1 - m2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hne
    positivity
  have hθ2 : 0 < θ' ^ 2 := by positivity
  rw [mul_pow, div_le_div_iff₀ (by positivity) hh0]
  have : K2 * ((m1 - m2 : ℤ) : ℝ) ^ 2 ≤ K2 * (8 * N * (Real.sqrt m1 - Real.sqrt m2) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hK2.le
    rwa [div_le_iff₀ (by positivity), mul_comm] at hsq
  calc K2 * ((m1 - m2 : ℤ) : ℝ) ^ 2 ≤ K2 * (8 * N * (Real.sqrt m1 - Real.sqrt m2) ^ 2) := this
    _ = 8 * K2 * N / θ' ^ 2 * (θ' ^ 2 * (Real.sqrt m1 - Real.sqrt m2) ^ 2) := by
        field_simp

end Goldbach1745928.V7.Spectral.P3
