import Goldbach1745928.V7.Lichtman.Prop52Proof
import Goldbach1745928.V7.Spectral.Statements

/-!
# Lichtman Lemma 5.1 from Theorem 1.8 (`q₀ = 1`): proof skeleton

Lichtman arXiv:2309.08522v1, pp. 14–19.  Steps:
1. change of variables `f dq = n₁ - n₂` (`cov_exp`, proved): the phase
   `ah(n₁-n₂)\overline{n₂r₁s₁dq}/(n₁r₂s₂)` becomes `ahf\overline{n₂r₁s₁}/(n₁r₂s₂)`;
2. Fourier removal of `r₁s₁ ≤ B₁` (`W ≪ log x · sup_u |W₂(u)|`);
3. Cauchy–Schwarz in `f,n₁,n₂,r₁,r₂,s₂` (`W₂ ≪ (NRS/(QR²S²))^{1/2} log² x · W₃^{1/2}`);
4. divisor bound + smooth majorant (`W₃ ≤ x^{o(1)} sup W₄`);
5. expand the square, `k = h₁s₁ - h₂s₂`; `k = 0` by counting (`kzero_arith`, proved);
6. `k ≠ 0` by `Spectral.LichtmanThm18Q1` with `(C,D,N,R,S) → (C,B,Y,Z,1)`;
7. bounds (5.10)–(5.13) for `‖b̃(n'')‖²` and the exponent check (5.14)–(5.16)
   (`exponent_check`, proved).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

/-- `e(t)` is `1`-periodic. -/
theorem eC_add_int (t : ℝ) (k : ℤ) : eC (t + k) = eC t := by
  unfold eC
  have : (2 * (π : ℂ) * Complex.I * ((t + k : ℝ) : ℂ)) =
      2 * π * Complex.I * (t : ℂ) + (k : ℂ) * (2 * π * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `e(A/m)` only depends on `A mod m`. -/
theorem eC_div_congr {A B : ℤ} {m : ℕ} (hm : 0 < m) (h : (A : ZMod m) = (B : ZMod m)) :
    eC ((A : ℝ) / m) = eC ((B : ℝ) / m) := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub A B m).mp h
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have : (B : ℝ) / m = (A : ℝ) / m + (k : ℤ) := by
    have hk' : (B : ℝ) - A = (m : ℝ) * k := by exact_mod_cast hk
    field_simp
    linarith
  rw [this, eC_add_int]

/-- In `ZMod m`, `w · \overline{u w} = \overline{u}` when `(uw, m) = 1`. -/
theorem invMod_mul_cancel {u w m : ℕ} (hm : 0 < m) (h : (u * w).Coprime m) :
    ((w * invMod (u * w) m : ℕ) : ZMod m) = ((invMod u m : ℕ) : ZMod m) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hu : u.Coprime m := Nat.Coprime.coprime_mul_right h
  have h1 := invMod_spec hm h
  have h2 := invMod_spec hm hu
  push_cast at h1 h2 ⊢
  calc (w : ZMod m) * (invMod (u * w) m : ZMod m)
      = ((u : ZMod m) * (invMod u m : ZMod m)) * ((w : ZMod m) * (invMod (u * w) m)) := by
        rw [h2, one_mul]
    _ = (invMod u m : ZMod m) * ((u : ZMod m) * w * (invMod (u * w) m)) := by ring
    _ = (invMod u m : ZMod m) := by rw [h1, mul_one]

/-- **Step 1 (change of variables), Lichtman p. 15.**  If `n₁ - n₂ = f·dq` and
`(n₂r₁s₁dq, n₁r₂s₂) = 1`, then
`e(ah(n₁-n₂)\overline{n₂r₁s₁dq}/(n₁r₂s₂)) = e(ahf\overline{n₂r₁s₁}/(n₁r₂s₂))`. -/
theorem cov_exp (a h f : ℤ) (n₁ n₂ r₁ s₁ r₂ s₂ d q : ℕ) (hm : 0 < n₁ * r₂ * s₂)
    (hcop : (n₂ * r₁ * s₁ * d * q).Coprime (n₁ * r₂ * s₂))
    (hf : (n₁ : ℤ) - n₂ = f * (d * q)) :
    eC ((a : ℝ) * h * ((n₁ : ℝ) - n₂) * invMod (n₂ * r₁ * s₁ * d * q) (n₁ * r₂ * s₂) /
        (n₁ * r₂ * s₂ : ℕ)) =
      eC ((a : ℝ) * h * f * invMod (n₂ * r₁ * s₁) (n₁ * r₂ * s₂) / (n₁ * r₂ * s₂ : ℕ)) := by
  set m := n₁ * r₂ * s₂
  set X := n₂ * r₁ * s₁
  have hX : n₂ * r₁ * s₁ * d * q = X * (d * q) := by simp only [X]; ring
  have hcop' : (X * (d * q)).Coprime m := hX ▸ hcop
  have key := invMod_mul_cancel hm hcop'
  have hreal : (n₁ : ℝ) - n₂ = (f : ℝ) * ((d * q : ℕ) : ℝ) := by
    have : ((n₁ : ℤ) - n₂ : ℤ) = f * ((d * q : ℕ) : ℤ) := by push_cast; exact hf
    exact_mod_cast this
  have eA : (a : ℝ) * h * ((n₁ : ℝ) - n₂) * (invMod (n₂ * r₁ * s₁ * d * q) m : ℕ) =
      ((a * h * f * ((d * q * invMod (X * (d * q)) m : ℕ) : ℤ) : ℤ) : ℝ) := by
    rw [hreal, hX]; push_cast; ring
  have eB : (a : ℝ) * h * f * (invMod X m : ℕ) = ((a * h * f * (invMod X m : ℕ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [eA, eB]
  apply eC_div_congr hm
  have key' : ((d * q : ℕ) : ZMod m) * (invMod (X * (d * q)) m : ZMod m) =
      (invMod X m : ZMod m) := by exact_mod_cast key
  push_cast at key' ⊢
  rw [← key']

/-- **Step 5, `k = 0` arithmetic** (Lichtman p. 17): with `H = QR²S²/M`, `B = NR`,
`F = N/Q`, `C = NRS` and `x = NM`, `HS·B·F·C = (N²R²S)·(N²R²S³)/x`, so (5.1)
`N²R²S < x·E` gives `HSBFC < N²R²S³·E`. -/
theorem kzero_arith {N R S Q M x E : ℝ} (hN : 0 < N) (hR : 0 < R) (hS : 0 < S)
    (hQ : 0 < Q) (hM : 0 < M) (hx : x = N * M) (h51 : N ^ 2 * R ^ 2 * S < x * E) :
    (Q * R ^ 2 * S ^ 2 / M) * S * (N * R) * (N / Q) * (N * R * S) <
      (N ^ 2 * R ^ 2 * S ^ 3) * E := by
  subst hx
  have hK : 0 < N ^ 2 * R ^ 2 * S ^ 3 / (N * M) := by positivity
  have e1 : (Q * R ^ 2 * S ^ 2 / M) * S * (N * R) * (N / Q) * (N * R * S) =
      (N ^ 2 * R ^ 2 * S) * (N ^ 2 * R ^ 2 * S ^ 3 / (N * M)) := by
    field_simp
  have e2 : (N ^ 2 * R ^ 2 * S ^ 3) * E =
      (N * M * E) * (N ^ 2 * R ^ 2 * S ^ 3 / (N * M)) := by
    field_simp
  rw [e1, e2]
  exact mul_lt_mul_of_pos_right h51 hK

/-- **Step 7, exponent check** (Lichtman (5.14)–(5.16)).  Write `A = |a|^θ`,
`P = (NR/S)^{2θ} = (C/Z)^{2θ}`, `C = NRS`, `B = NR`, `Z = S²`, `Y = NR²S³/M`,
`H = QR²S²/M`, `F = N/Q`, `x = NM`.  Then (5.2) `A·NR²S⁵Q < x²E` and (5.3)
`P·NR²S⁵Q < x²E` give `(A·xY + CBZ·P)·Z(HS)²F < 2E(N²R²S³)²`, i.e. the bound (5.14)
for `J²` is below the square of the target `N²R²S³` (up to `E = x^{-14ε}` and `x^{O(ε)}`). -/
theorem exponent_check {A P N R S Q M x E : ℝ} (hN : 0 < N) (hR : 0 < R) (hS : 0 < S)
    (hQ : 0 < Q) (hM : 0 < M) (hx : x = N * M)
    (h52 : A * N * R ^ 2 * S ^ 5 * Q < x ^ 2 * E)
    (h53 : P * N * R ^ 2 * S ^ 5 * Q < x ^ 2 * E) :
    (A * x * (N * R ^ 2 * S ^ 3 / M) + (N * R * S) * (N * R) * S ^ 2 * P) *
        (S ^ 2 * (Q * R ^ 2 * S ^ 2 / M * S) ^ 2 * (N / Q)) <
      2 * E * (N ^ 2 * R ^ 2 * S ^ 3) ^ 2 := by
  subst hx
  have hK : 0 < N ^ 2 * R ^ 4 * S ^ 6 / M ^ 2 := by positivity
  have e1 : (A * (N * M) * (N * R ^ 2 * S ^ 3 / M) + (N * R * S) * (N * R) * S ^ 2 * P) *
        (S ^ 2 * (Q * R ^ 2 * S ^ 2 / M * S) ^ 2 * (N / Q)) =
      (A * N * R ^ 2 * S ^ 5 * Q + P * N * R ^ 2 * S ^ 5 * Q) *
        (N ^ 2 * R ^ 4 * S ^ 6 / M ^ 2) := by
    field_simp
    try ring
  have e2 : 2 * E * (N ^ 2 * R ^ 2 * S ^ 3) ^ 2 =
      ((N * M) ^ 2 * E + (N * M) ^ 2 * E) * (N ^ 2 * R ^ 4 * S ^ 6 / M ^ 2) := by
    field_simp
    ring
  rw [e1, e2]
  exact mul_lt_mul_of_pos_right (add_lt_add h52 h53) hK

-- `lemma51_of_thm18` is proved in `Lichtman/Lemma51Thm.lean`.

end

end Goldbach1745928.V7.Lichtman
