import Goldbach1745928.V7.Spectral.LargeSieveL9B
import Goldbach1745928.V7.Spectral.LargeSieveDivisor

/-!
# L9c: numerics of the small-moduli sum
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral

lemma sum_Icc_inv_le (n : ℕ) : ∑ z ∈ Finset.Icc 1 n, (1 : ℝ) / z ≤ 1 + Real.log n := by
  have e : ∀ n : ℕ, ∑ z ∈ Finset.Icc 1 n, (1 : ℝ) / z = (harmonic n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ]
      push_cast; ring
  rw [e n]; exact_mod_cast harmonic_le_one_add_log n

lemma small_sum_le {q : ℕ} (hq : 1 ≤ q) {T Cs Cd η l : ℝ} (hT : 1 ≤ T) (hCs : 0 ≤ Cs)
    (hCd : 0 ≤ Cd) (hη : 0 ≤ η) (hl : 0 ≤ l) (N : ℝ) (hN : 0 ≤ N)
    (hτ : ∀ c : ℕ, (c.divisors.card : ℝ) ≤ Cd * (c : ℝ) ^ η) :
    ∑ z ∈ Finset.Icc 1 ⌊T⌋₊, (if ((q * z : ℕ) : ℝ) ≤ T then
        Cs * N * Real.sqrt ((q * z).divisors.card) * l else 0) / (q * z : ℕ) ≤
      Cs * N * Real.sqrt (Cd * T ^ η) * l / q * (1 + Real.log T) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set M := Cs * N * Real.sqrt (Cd * T ^ η) * l
  have hM : 0 ≤ M := by positivity
  have hterm : ∀ z ∈ Finset.Icc 1 ⌊T⌋₊, (if ((q * z : ℕ) : ℝ) ≤ T then
      Cs * N * Real.sqrt ((q * z).divisors.card) * l else 0) / (q * z : ℕ) ≤ M / q * (1 / z) := by
    intro z hz
    have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (Finset.mem_Icc.mp hz).1
    have hqz : ((q * z : ℕ) : ℝ) = q * z := by push_cast; ring
    split_ifs with h
    · have hτ' : ((q * z).divisors.card : ℝ) ≤ Cd * T ^ η := by
        refine (hτ _).trans ?_
        gcongr
      have : Cs * N * Real.sqrt ((q * z).divisors.card) * l ≤ M := by
        simp only [M]; gcongr
      rw [hqz, div_le_iff₀ (by positivity)]
      calc Cs * N * Real.sqrt ((q * z).divisors.card) * l ≤ M := this
        _ = M / q * (1 / z) * (q * z) := by field_simp
    · rw [zero_div]; positivity
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hlog : 1 + Real.log ⌊T⌋₊ ≤ 1 + Real.log T := by
    have h1 : (1 : ℝ) ≤ ⌊T⌋₊ := by exact_mod_cast Nat.one_le_floor_iff _ |>.mpr hT
    have := Real.log_le_log (by linarith) (Nat.floor_le (by linarith : (0:ℝ) ≤ T))
    linarith
  calc M / q * ∑ z ∈ Finset.Icc 1 ⌊T⌋₊, (1 : ℝ) / z ≤ M / q * (1 + Real.log ⌊T⌋₊) := by
        gcongr; exact sum_Icc_inv_le _
    _ ≤ M / q * (1 + Real.log T) := by gcongr

end Goldbach1745928.V7.Spectral
