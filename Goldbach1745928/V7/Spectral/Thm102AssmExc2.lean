import Goldbach1745928.V7.Spectral.Thm102AssmExc

/-!
# Thm 10.2 assembly: context bounds for the exceptional leaf (owner: yuju)

* `exc_mul4_le`: monotonicity of a product of four nonnegative factors.
* `exc_w91_nonneg`.
* `exc_ctx_bounds`: under `AsCtx`, with `E = (2X)^e`: `(4RS)^e ≤ 2E`, `(QM)^e ≤ E³`,
  `1 + log 4RS ≤ (1+2/e)E`, `N^e ≤ E`, `1 ≤ E`, `(2X)^{10e} = E^{10}`.
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral
namespace Thm102S

lemma exc_mul4_le {a b c d a' b' c' d' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d')
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) : a * b * c * d ≤ a' * b' * c' * d' := by
  have ha' : 0 ≤ a' := ha0.trans ha
  have hb' : 0 ≤ b' := hb0.trans hb
  have hc' : 0 ≤ c' := hc0.trans hc
  exact mul_le_mul (mul_le_mul (mul_le_mul ha hb hb0 ha') hc hc0 (mul_nonneg ha' hb')) hd hd0
    (mul_nonneg (mul_nonneg ha' hb') hc')

lemma exc_w91_nonneg {Cε e X0 N' l : ℝ} {r s : ℕ} (hCε : 0 ≤ Cε) (hl : 0 ≤ l) (hX0 : 0 ≤ X0)
    (hN' : 0 ≤ N') (hrs : 0 < r * s) : 0 ≤ w91 Cε e r s X0 N' l := by
  unfold w91
  have h1 : (1 : ℝ) ≤ ((r * s : ℕ) : ℝ) := by exact_mod_cast hrs
  have h2 : 0 ≤ 1 + Real.log ((r * s : ℕ) : ℝ) := by have := Real.log_nonneg h1; linarith
  have h3 : 0 ≤ 1 + (1 / ((r * s : ℕ) : ℝ) * N' * X0) ^ (7 / 32 : ℝ) := by positivity
  have h4 : 0 ≤ 1 + (1 / ((r * s : ℕ) : ℝ) * N' ^ (1 + e)) ^ (1 - 7 / 32 : ℝ) := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCε h2) h3) h4) hl

lemma exc_ctx_bounds {a : ℤ} {C D N R S ε0 M e : ℝ} (h : AsCtx a C D N R S ε0 M) (he : 0 < e)
    (he1 : e ≤ 1) :
    (4 * R * S) ^ e ≤ 2 * (2 * asX a C D N R S) ^ e ∧
    (max (R * S) 1 * M) ^ e ≤ ((2 * asX a C D N R S) ^ e) ^ 3 ∧
    1 + Real.log (4 * R * S) ≤ (1 + 2 / e) * (2 * asX a C D N R S) ^ e ∧
    N ^ e ≤ (2 * asX a C D N R S) ^ e ∧ 1 ≤ (2 * asX a C D N R S) ^ e ∧
    (2 * asX a C D N R S) ^ (10 * e) = ((2 * asX a C D N R S) ^ e) ^ 10 := by
  obtain ⟨ha, hC, hD, hN, hR, hS, hε0, hε0', hM, hMX⟩ := h
  have hA1 : (1 : ℝ) ≤ |(a : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha
  set X := asX a C D N R S with hX
  have hX1 : 1 ≤ |(a : ℝ)| * C * D * N := by
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hA1 hC) hD) hN
    exact this
  have hX2 : 1 ≤ |(a : ℝ)| * C * D * R := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hA1 hC) hD) hR
  have hX3 : 1 ≤ |(a : ℝ)| * D * N * R := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hA1 hD) hN) hR
  have hRS0 : 0 < R * S := by positivity
  have hRSX : R * S ≤ X := by
    rw [hX, asX, show |(a : ℝ)| * C * D * N * R * S = (|(a : ℝ)| * C * D * N) * (R * S) by ring]
    exact le_mul_of_one_le_left hRS0.le hX1
  have hNX : N ≤ 2 * X := by
    rw [hX, asX, show 2 * (|(a : ℝ)| * C * D * N * R * S) =
      N * (|(a : ℝ)| * C * D * R * (2 * S)) by ring]
    exact le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le hX2 (by linarith))
  have hCSX : C * S ≤ X := by
    rw [hX, asX, show |(a : ℝ)| * C * D * N * R * S = (C * S) * (|(a : ℝ)| * D * N * R) by ring]
    exact le_mul_of_one_le_right (by positivity) hX3
  have h2X : 1 ≤ 2 * X := by nlinarith
  have hX0 : 0 ≤ 2 * X := by linarith
  have hE1 : 1 ≤ (2 * X) ^ e := Real.one_le_rpow h2X he.le
  have hM2 : M ≤ (2 * X) ^ 2 := by
    have h1 : C * S / D ≤ 2 * X := by
      have := div_le_self (by positivity : 0 ≤ C * S) hD; linarith
    have h2 : X ^ (2 * ε0) ≤ 2 * X := by
      calc X ^ (2 * ε0) ≤ (2 * X) ^ (2 * ε0) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        _ ≤ (2 * X) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2X (by linarith)
        _ = 2 * X := Real.rpow_one _
    calc M ≤ C * S / D * X ^ (2 * ε0) := hMX
      _ ≤ (2 * X) * (2 * X) := mul_le_mul h1 h2 (Real.rpow_nonneg (by nlinarith) _) hX0
      _ = _ := by ring
  have h2e : (2 : ℝ) ^ e ≤ 2 := by
    calc (2 : ℝ) ^ e ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
      _ = 2 := Real.rpow_one 2
  have hE1' : (4 * R * S) ^ e ≤ 2 * (2 * X) ^ e := by
    calc (4 * R * S) ^ e ≤ (2 * (2 * X)) ^ e :=
          Real.rpow_le_rpow (by nlinarith) (by nlinarith) he.le
      _ = 2 ^ e * (2 * X) ^ e := Real.mul_rpow (by norm_num) hX0
      _ ≤ 2 * (2 * X) ^ e := by gcongr
  refine ⟨hE1', ?_, ?_, Real.rpow_le_rpow (by linarith) hNX he.le, hE1, ?_⟩
  · have hQ : max (R * S) 1 ≤ 2 * X := max_le (by linarith) h2X
    have hQ0 : 0 ≤ max (R * S) 1 := le_trans zero_le_one (le_max_right _ _)
    calc (max (R * S) 1 * M) ^ e ≤ ((2 * X) ^ 3) ^ e := by
          apply Real.rpow_le_rpow (by positivity) _ he.le
          calc max (R * S) 1 * M ≤ (2 * X) * (2 * X) ^ 2 :=
                mul_le_mul hQ hM2 (by linarith) hX0
            _ = (2 * X) ^ 3 := by ring
      _ = ((2 * X) ^ e) ^ 3 := (Real.rpow_pow_comm hX0 e 3).symm
  · have hlog := Real.log_le_rpow_div (by nlinarith : (0 : ℝ) ≤ 4 * R * S) he
    have : (4 * R * S) ^ e / e ≤ 2 * (2 * X) ^ e / e := by gcongr
    have e2 : 2 * (2 * X) ^ e / e = 2 / e * (2 * X) ^ e := by ring
    nlinarith
  · rw [show 10 * e = e * ((10 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul_natCast hX0]

end Thm102S
end Goldbach1745928.V7.Spectral
