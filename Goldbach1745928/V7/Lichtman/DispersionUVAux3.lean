import Goldbach1745928.V7.Lichtman.DispersionUVAux2

/-!
# Helpers for the leaves `LeafU`, `LeafV`: moduli bounds and the final algebra

With `P = Q(EF)(SR) < kᵢ ≤ 64x`, `y = (64x)^{ε/100}`, `T = Cφ y/P`, `D = Cτ y²`:
* `U`: `#tuples · T²(4ND + 4N²CuD) ≪ N² y⁴/(QEF) ≪ x²/(QEFM x^ε)` (`N ≤ 8x^{1-15ε/2}`);
* `V`: `#tuples · T(4ND + 4N²CvD) ≪ SR N² y³ ≪ x²/(QEFM x^ε)` (`Q x^ε < N`, `N²SR ≤ 2N²R²S`).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

open scoped Classical

theorem modulus_gt {Q E F S R : ℝ} (hQ : 1 / 2 ≤ Q) (hE : 1 / 2 ≤ E) (hF : 1 / 2 ≤ F)
    (hS : 1 / 2 ≤ S) (hR : 1 / 2 ≤ R) {q e f s r : ℕ} (hq : q ∈ dyadic Q)
    (he : e ∈ dyadic E) (hf : f ∈ dyadic F) (hs : s ∈ dyadic S) (hr : r ∈ dyadic R) :
    Q * (E * F) * (S * R) < ((q * (e * f) * (s * r) : ℕ) : ℝ) := by
  have hq' := ((mem_dyadic (by linarith)).mp hq).1
  have he' := ((mem_dyadic (by linarith)).mp he).1
  have hf' := ((mem_dyadic (by linarith)).mp hf).1
  have hs' := ((mem_dyadic (by linarith)).mp hs).1
  have hr' := ((mem_dyadic (by linarith)).mp hr).1
  push_cast
  have h1 : E * F < (e : ℝ) * f := mul_lt_mul'' he' hf' (by linarith) (by linarith)
  have h2 : S * R < (s : ℝ) * r := mul_lt_mul'' hs' hr' (by linarith) (by linarith)
  have h3 : Q * (E * F) < (q : ℝ) * (e * f) := mul_lt_mul'' hq' h1 (by linarith) (by positivity)
  exact mul_lt_mul'' h3 h2 (by positivity) (by positivity)

theorem inv_totient_tuple {Cφ δ : ℝ} (hδ : 0 ≤ δ) (hCφ : 0 < Cφ)
    (hφ : ∀ k : ℕ, 0 < k → (1 : ℝ) / k.totient ≤ Cφ * (k : ℝ) ^ δ / k) {P x : ℝ} {k : ℕ}
    (hP : 0 < P) (hPk : P < k) (hk : (k : ℝ) ≤ 64 * x) :
    (1 : ℝ) / k.totient ≤ Cφ * (64 * x) ^ δ / P := by
  have hk0 : (0 : ℝ) < k := hP.trans hPk
  refine (hφ k (by exact_mod_cast hk0)).trans ?_
  have : (k : ℝ) ^ δ ≤ (64 * x) ^ δ := Real.rpow_le_rpow hk0.le hk hδ
  have h0 : 0 ≤ Cφ * (64 * x) ^ δ :=
    mul_nonneg hCφ.le ((Real.rpow_nonneg (Nat.cast_nonneg _) _).trans this)
  calc Cφ * (k : ℝ) ^ δ / k ≤ Cφ * (64 * x) ^ δ / k := by gcongr
    _ ≤ _ := div_le_div_of_nonneg_left h0 hP hPk.le

theorem tau_le {Cτ δ : ℝ} (hδ : 0 ≤ δ) (hCτ : 0 < Cτ)
    (hτ : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ δ) {n : ℕ} {Z : ℝ}
    (hn : 0 < n) (hZ : (n : ℝ) ≤ Z) : (n.divisors.card : ℝ) ≤ Cτ * Z ^ δ := by
  refine (hτ n hn).trans ?_
  have : (n : ℝ) ^ δ ≤ Z ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg _) hZ hδ
  gcongr

theorem xpow_le_one {x : ℝ} (hx : 1 ≤ x) (u v w : ℝ) (h : u + v + w ≤ 0) :
    x ^ u * x ^ v * x ^ w ≤ 1 := by
  have hx0 : 0 < x := by linarith
  rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
  exact Real.rpow_le_one_of_one_le_of_nonpos hx h

theorem rpow_pow_eq {x : ℝ} (hx : 0 ≤ x) (δ : ℝ) (n : ℕ) : (x ^ δ) ^ n = x ^ (n * δ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm]

/-- From the power saving to the log saving. -/
theorem final_log {K Z W L x ε : ℝ} (hZ : 0 ≤ Z) (hW : 0 < W) (hL : 0 < L) (hx : 0 < x)
    (hKL : K * L ≤ x ^ ε) : K * Z / (W * x ^ ε) ≤ 1 * Z / (W * L) := by
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : W * Z * (K * L) ≤ W * Z * x ^ ε := mul_le_mul_of_nonneg_left hKL (by positivity)
  calc K * Z * (W * L) = W * Z * (K * L) := by ring
    _ ≤ W * Z * x ^ ε := this
    _ = _ := by ring

theorem xpow_le_x {x : ℝ} (hx : 1 ≤ x) (u v w : ℝ) (h : u + v + w ≤ 1) :
    x ^ u * x ^ v * x ^ w ≤ x := by
  have hx0 : 0 < x := by linarith
  rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
  calc x ^ (u + v + w) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx h
    _ = x := Real.rpow_one x

theorem c0_nonneg {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hx : 1 ≤ x)
    (hs : CoreScales ε c₀ x N M Q E F S R a) : 0 ≤ c₀ := by
  have h1 := hs.hx₁; have hN := hs.hN; have hM := hs.hM
  by_contra h
  push Not at h
  have : c₀ * (N * M) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (by positivity)
  linarith

/-- `N²M y⁴ x^ε ≤ 8c₀x²` (for `U`). -/
theorem keyU {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hx : 1 ≤ x) (hε : 0 < ε)
    (hs : CoreScales ε c₀ x N M Q E F S R a) :
    N ^ 2 * M * (x ^ (ε / 100)) ^ 4 * x ^ ε ≤ 8 * c₀ * x ^ 2 := by
  have hS := hs.hS; have hR := hs.hR; have hN := hs.hN; have hM := hs.hM
  have hx0 : 0 < x := by linarith
  have h8 : 1 ≤ 8 * (R ^ 2 * S) := by
    have h4 : 1 / 4 ≤ R ^ 2 := by
      have := mul_le_mul hR hR (by norm_num) (by linarith); rw [← sq] at this; linarith
    have := mul_le_mul h4 hS (by norm_num) (by positivity); linarith
  have hN8 : N ≤ 8 * x ^ (1 - 15 * ε / 2) := by
    have h1 := hs.h51a
    have h2 : N ≤ N ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hN
    have h3 : N ^ 2 ≤ N ^ 2 * (8 * (R ^ 2 * S)) := le_mul_of_one_le_right (by positivity) h8
    have h4 : N ^ 2 * (8 * (R ^ 2 * S)) = 8 * (N ^ 2 * R ^ 2 * S) := by ring
    linarith
  have hxp := xpow_le_x hx (1 - 15 * ε / 2) (((4 : ℕ) : ℝ) * (ε / 100)) ε (by push_cast; linarith)
  rw [rpow_pow_eq hx0.le]
  have hNM := hs.hx₂
  calc N ^ 2 * M * x ^ (((4 : ℕ) : ℝ) * (ε / 100)) * x ^ ε
      = N * (N * M) * (x ^ (((4 : ℕ) : ℝ) * (ε / 100)) * x ^ ε) := by ring
    _ ≤ (8 * x ^ (1 - 15 * ε / 2)) * (c₀ * x) * (x ^ (((4 : ℕ) : ℝ) * (ε / 100)) * x ^ ε) := by
        gcongr
    _ = 8 * c₀ * x * (x ^ (1 - 15 * ε / 2) * x ^ (((4 : ℕ) : ℝ) * (ε / 100)) * x ^ ε) := by ring
    _ ≤ 8 * c₀ * x * x := by
        have : 0 ≤ c₀ := c0_nonneg hx hs
        gcongr
    _ = _ := by ring

/-- `SR N² QEFM y³ x^ε ≤ 2c₀x²` (for `V`). -/
theorem keyV {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hx : 1 ≤ x) (hε : 0 < ε)
    (hs : CoreScales ε c₀ x N M Q E F S R a) :
    S * R * N ^ 2 * Q * E * F * M * (x ^ (ε / 100)) ^ 3 * x ^ ε ≤ 2 * c₀ * x ^ 2 := by
  have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF
  have hS := hs.hS; have hR := hs.hR; have hN := hs.hN; have hM := hs.hM
  have hx0 : 0 < x := by linarith
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 _
  have hQx : Q * x ^ ε ≤ N := by
    have := hs.hQN; rw [lt_div_iff₀ hxe] at this; exact this.le
  have hNSR : N ^ 2 * (S * R) ≤ 2 * x ^ (1 - 15 * ε / 2) := by
    have := hs.h51a
    have : N ^ 2 * (S * R) ≤ N ^ 2 * R ^ 2 * S * 2 := by
      have h0 : 0 ≤ N ^ 2 * (S * R) * (2 * R - 1) :=
        mul_nonneg (by positivity) (by linarith)
      have : N ^ 2 * R ^ 2 * S * 2 - N ^ 2 * (S * R) = N ^ 2 * (S * R) * (2 * R - 1) := by ring
      linarith
    linarith
  have hxp := xpow_le_x hx (1 - 15 * ε / 2) (ε / 1000) (((3 : ℕ) : ℝ) * (ε / 100))
    (by push_cast; linarith)
  rw [rpow_pow_eq hx0.le]
  have hNM := hs.hx₂
  have hEF := hs.hEF
  have hc0 : 0 ≤ c₀ := c0_nonneg hx hs
  calc S * R * N ^ 2 * Q * E * F * M * x ^ (((3 : ℕ) : ℝ) * (ε / 100)) * x ^ ε
      = (Q * x ^ ε) * (N * (S * R)) * (E * F) * (N * M) *
          x ^ (((3 : ℕ) : ℝ) * (ε / 100)) := by ring
    _ ≤ N * (N * (S * R)) * x ^ (ε / 1000) * (c₀ * x) *
          x ^ (((3 : ℕ) : ℝ) * (ε / 100)) := by gcongr
    _ = (N ^ 2 * (S * R)) * (c₀ * x) * (x ^ (ε / 1000) * x ^ (((3 : ℕ) : ℝ) * (ε / 100))) := by
        ring
    _ ≤ (2 * x ^ (1 - 15 * ε / 2)) * (c₀ * x) *
          (x ^ (ε / 1000) * x ^ (((3 : ℕ) : ℝ) * (ε / 100))) := by gcongr
    _ = 2 * c₀ * x * (x ^ (1 - 15 * ε / 2) * x ^ (ε / 1000) * x ^ (((3 : ℕ) : ℝ) * (ε / 100))) := by
        ring
    _ ≤ 2 * c₀ * x * x := by gcongr
    _ = _ := by ring

-- PLACEHOLDER_FINAL

end

end Goldbach1745928.V7.Lichtman
