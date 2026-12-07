import Goldbach1745928.V7.Spectral.ExceptionalTq
import Goldbach1745928.V7.Spectral.ExceptionalTwistTest

/-!
# Lemma 9.2: the level-`c` Kloosterman form after Fourier separation (owner: spec2)

`Fc ξ = ∑_{c ∣ k} e(ξ log(k/(cQ))) A_k / k` (the `c`-th switched sum, for fixed frequency `ξ`)
equals `P · ∑_{m,n} m^{iπξ} n^{iπξ} KS_c(m,n; ψ_ξ)` with `ψ_ξ(x) = (xY)^{-2πiξ} w(xY)`.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

/-- The switched sum at level `c`, frequency `ξ`. -/
def Fc (w : ℝ → ℂ) (Y Q : ℝ) (a N1 K0 c : ℕ) (ξ : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 K0, if c ∣ k then
    Complex.exp (((2 * Real.pi * ξ * Real.log ((k : ℝ) / c / Q) : ℝ) : ℂ) * I) *
      ((((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * Ak w Y a N1 k) else 0

/-- The twisted test function `ψ_ξ(x) = (xY)^{-2πiξ} w(xY)`. -/
def psi (w : ℝ → ℂ) (Y ξ : ℝ) : ℝ → ℂ := fun x => kfun 1 (-(2 * Real.pi * ξ)) w (x / (1 / Y))

lemma exp_log_split (ξ : ℝ) {Q Y : ℝ} (hQ : 0 < Q) (hY : 0 < Y) {k m n c : ℕ} (hk : 1 ≤ k)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hc : 1 ≤ c) :
    Complex.exp (((2 * Real.pi * ξ * Real.log ((k : ℝ) / c / Q) : ℝ) : ℂ) * I) =
      phase (2 * Real.pi * ξ) (4 * Real.pi * Y / (c * Q)) * phase (Real.pi * ξ) m *
        phase (Real.pi * ξ) n *
        phase (-(2 * Real.pi * ξ)) (4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hpi := Real.pi_pos
  have l1 : Real.log ((k : ℝ) / c / Q) = Real.log k - Real.log c - Real.log Q := by
    rw [Real.log_div (by positivity) hQ.ne', Real.log_div hk0.ne' hc0.ne']
  have l2 : Real.log (4 * Real.pi * Y / (c * Q)) =
      Real.log (4 * Real.pi * Y) - Real.log c - Real.log Q := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hc0.ne' hQ.ne']; ring
  have l3 : Real.log (4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n)) =
      Real.log (4 * Real.pi * Y) - Real.log k + (Real.log m + Real.log n) / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) hk0.ne',
      Real.log_sqrt (by positivity), Real.log_mul hm0.ne' hn0.ne']
  unfold phase
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [l1, l2, l3]
  push_cast
  ring

lemma psi_arg (w : ℝ → ℂ) (Y ξ : ℝ) (m n k : ℕ) :
    psi w Y ξ (4 * Real.pi * Real.sqrt (|(((m : ℕ) : ℤ) : ℝ) * (((n : ℕ) : ℤ) : ℝ)|) / k) =
      phase (-(2 * Real.pi * ξ)) (4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n)) *
        w (4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n)) := by
  unfold psi kfun phase
  rw [show ∀ x : ℝ, x / (1 / Y) = x * Y from fun x => by rw [div_div_eq_mul_div, div_one],
    arg_eq, one_mul]

/-- The pointwise identity: `Fc ξ = P_c(ξ) ∑_{m,n} m^{iπξ} n^{iπξ} KS_c(m,n;ψ_ξ)`. -/
lemma Fc_eq {w : ℝ → ℂ} (hsupp : Function.support w ⊆ Set.Icc 1 2) {Y Q : ℝ} (hY : 0 < Y)
    (hQ : 0 < Q) (a N1 K0 : ℕ) (hK0 : 4 * Real.pi * Y * N1 < K0 + 1) {c : ℕ} (hc : 1 ≤ c)
    (ξ : ℝ) :
    Fc w Y Q a N1 K0 c ξ = phase (2 * Real.pi * ξ) (4 * Real.pi * Y / (c * Q)) *
      ∑ m ∈ Ioc a N1, ∑ n ∈ Ioc a N1, phase (Real.pi * ξ) m * phase (Real.pi * ξ) n *
        kloostermanSide c 1 1 (m : ℤ) (n : ℤ) (psi w Y ξ) := by
  have hks : ∀ m ∈ Ioc a N1, ∀ n ∈ Ioc a N1,
      kloostermanSide c 1 1 (m : ℤ) (n : ℤ) (psi w Y ξ) =
        ∑ k ∈ Icc 1 K0, if c ∣ k then (((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * kloosterman m n k *
          (phase (-(2 * Real.pi * ξ)) (4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n)) *
            w (4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n))) else 0 := by
    intro m hm n hn
    rw [kloostermanSide_infty (m : ℤ) (n : ℤ) _ K0, Finset.sum_filter]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [psi_arg]
    · intro k hk
      rw [psi_arg]
      have : w (4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n)) = 0 := by
        apply Function.notMem_support.mp
        intro hmem
        have h1 := (hsupp hmem).1
        have hk' : (K0 : ℝ) + 1 ≤ k := by exact_mod_cast hk
        have hs := (sqrt_mn_le hm hn).2
        have hkpos : (0 : ℝ) < k := by linarith [show (0 : ℝ) ≤ K0 by positivity]
        have : 4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n) < 1 := by
          rw [div_mul_eq_mul_div, div_lt_one hkpos]
          have := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4 * Real.pi * Y)
          linarith
        linarith
      rw [this, mul_zero]
  rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => by rw [hks m hm n hn]]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  unfold Fc
  conv_rhs => arg 2; ext m; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (Finset.mem_Icc.mp hk).1
  split_ifs with hck
  · unfold Ak
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    rw [exp_log_split ξ hQ hY hk1 hm1 hn1 hc]
    ring
  · simp

end Goldbach1745928.V7.Spectral
