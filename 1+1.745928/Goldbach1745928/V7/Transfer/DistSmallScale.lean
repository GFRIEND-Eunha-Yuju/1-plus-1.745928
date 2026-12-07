import Goldbach1745928.V7.Lichtman.Prop52Statement
import Goldbach1745928.ModulusFactorization

/-!
# V7 §3.6: Proposition 5.2's scale conditions from `FactorBounds` (pure real arithmetic)

With `U = N^u`, `Qⱼ < N^{aⱼ}`, `N^{1-ε/8} ≤ x ≤ N`, `|a| = N`, `ε ≤ δ/100`, the bounds
`FactorBounds δ (1+δ) (u-δ) a b c` give `Prop52Scales ε x U Q₁ Q₂ Q₃ a` and `|a| < x^{1+ε/4}`.
-/

namespace Goldbach1745928.V7.Transfer

/-- `N^e ≤ x^s` once `e ≤ (1-ε/8)s`, for `s ≥ 0`. -/
theorem npow_le_xpow {ε N x e s : ℝ} (hN : 1 < N) (hs : 0 ≤ s)
    (hxlo : N ^ (1 - ε / 8) ≤ x) (he : e ≤ (1 - ε / 8) * s) : N ^ e ≤ x ^ s := by
  calc N ^ e ≤ N ^ ((1 - ε / 8) * s) := Real.rpow_le_rpow_of_exponent_le hN.le he
    _ = (N ^ (1 - ε / 8)) ^ s := Real.rpow_mul (by linarith) _ _
    _ ≤ x ^ s := Real.rpow_le_rpow (by positivity) hxlo hs

theorem prop52Scales_of_bounds {δ ε N x U Q₁ Q₂ Q₃ u a b c : ℝ} {aZ : ℤ}
    (_hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hεδ : ε ≤ δ / 100) (hN : 1 < N) (hU : U = N ^ u)
    (hfb : ModulusFactorization.FactorBounds δ (1 + δ) (u - δ) a b c)
    (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂) (hQ₃ : 0 < Q₃)
    (h₁ : Q₁ < N ^ a) (h₂ : Q₂ < N ^ b) (h₃ : Q₃ < N ^ c)
    (hxN : x ≤ N) (hxlo : N ^ (1 - ε / 8) ≤ x) (haZ : |(aZ : ℝ)| = N) :
    Lichtman.Prop52Scales ε x U Q₁ Q₂ Q₃ aZ := by
  obtain ⟨f1, f2, f3, f4⟩ := hfb
  simp only [ModulusFactorization.theta] at f1 f2 f3 f4
  have hN0 : 0 < N := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hxlo
  have hU0 : 0 < U := hU ▸ by positivity
  have pw : ∀ (y : ℝ) (k : ℕ), (N ^ y) ^ k = N ^ ((k : ℝ) * y) := fun y k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, mul_comm]
  have pr : ∀ (y : ℝ) (r : ℝ), (N ^ y) ^ r = N ^ (r * y) := fun y r => by
    rw [← Real.rpow_mul hN0.le, mul_comm]
  have ad : ∀ y z : ℝ, N ^ y * N ^ z = N ^ (y + z) := fun y z => (Real.rpow_add hN0 y z).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- q1
    have hxe : x ^ ε ≤ N ^ ε := Real.rpow_le_rpow hx0.le hxN hε.le
    calc Q₁ < N ^ a := h₁
      _ ≤ N ^ (u - ε) := Real.rpow_le_rpow_of_exponent_le hN.le (by linarith)
      _ = U / N ^ ε := by rw [Real.rpow_sub hN0, hU]
      _ ≤ U / x ^ ε := div_le_div_of_nonneg_left hU0.le (by positivity) hxe
  · -- q23
    calc U ^ 2 * Q₂ * Q₃ ^ 2 < U ^ 2 * N ^ b * (N ^ c) ^ 2 := by gcongr
      _ = N ^ (2 * u + b + 2 * c) := by
        rw [hU, pw, pw, ad, ad]; push_cast; ring_nf
      _ ≤ x ^ (1 - 8 * ε) := npow_le_xpow hN (by linarith) hxlo (by nlinarith)
  · -- resid
    rw [haZ]
    calc N ^ Lichtman.lichtmanTheta * U * Q₁ * Q₂ ^ 5 * Q₃ ^ 2
        < N ^ Lichtman.lichtmanTheta * U * N ^ a * (N ^ b) ^ 5 * (N ^ c) ^ 2 := by
          have : 0 < N ^ Lichtman.lichtmanTheta * U := by positivity
          gcongr
      _ = N ^ (7 / 32 + u + a + 5 * b + 2 * c) := by
        rw [hU, pw, pw, ad, ad, ad, ad, Lichtman.lichtmanTheta]; push_cast; ring_nf
      _ ≤ x ^ (2 - 15 * ε) := npow_le_xpow hN (by linarith) hxlo (by nlinarith)
  · -- spec
    rw [Lichtman.spec_term_eq_v7 hU0 hQ₂ hQ₃, Lichtman.lichtmanTheta]
    calc U ^ (1 + 2 * (7 / 32 : ℝ)) * Q₁ * Q₂ ^ ((5 : ℝ) - 2 * (7 / 32)) *
          Q₃ ^ ((2 : ℝ) + 2 * (7 / 32))
        < U ^ (1 + 2 * (7 / 32 : ℝ)) * N ^ a * (N ^ b) ^ ((5 : ℝ) - 2 * (7 / 32)) *
          (N ^ c) ^ ((2 : ℝ) + 2 * (7 / 32)) := by
          have : 0 < U ^ (1 + 2 * (7 / 32 : ℝ)) := by positivity
          gcongr
      _ = N ^ ((1 + 2 * (7 / 32)) * u + a + (5 - 2 * (7 / 32)) * b +
            (2 + 2 * (7 / 32)) * c) := by
        rw [hU, pr, pr, pr, ad, ad, ad]
      _ ≤ x ^ (2 - 15 * ε) := npow_le_xpow hN (by linarith) hxlo (by nlinarith)

theorem lt_rpow_of_lower {ε N x : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hN : 1 < N)
    (hxlo : N ^ (1 - ε / 8) ≤ x) : N < x ^ (1 + ε / 4) := by
  calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
    _ < N ^ ((1 - ε / 8) * (1 + ε / 4)) :=
        Real.rpow_lt_rpow_of_exponent_lt hN (by nlinarith)
    _ ≤ x ^ (1 + ε / 4) := npow_le_xpow hN (by linarith) hxlo le_rfl

end Goldbach1745928.V7.Transfer
