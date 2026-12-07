import Goldbach1745928.V7.Lichtman.DispersionWgAux6
import Goldbach1745928.V7.Lichtman.DispersionUVAux4

/-! # `LeafWgood`, auxiliary 7: summing the pointwise errors -/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

open scoped Classical

/-- Seven-fold tuple sums with a uniform bound. -/
theorem abs_tuples_le (a : ℤ) (Q E F S R : ℝ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ q ∈ qSetA a Q, ∀ e ∈ dyadic E, ∀ f ∈ dyadic F, ∀ s₁ ∈ dyadic S, ∀ r₁ ∈ dyadic R,
      ∀ s₂ ∈ dyadic S, ∀ r₂ ∈ dyadic R, |g q e f s₁ r₁ s₂ r₂| ≤ B) :
    |∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
        ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
          g q e f s₁ r₁ s₂ r₂| ≤
      ((qSetA a Q).card * (dyadic E).card * (dyadic F).card * (dyadic S).card *
        (dyadic R).card * (dyadic S).card * (dyadic R).card : ℝ) * B := by
  have key : |∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
        ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
          g q e f s₁ r₁ s₂ r₂| ≤
      (qSetA a Q).card * ((dyadic E).card * ((dyadic F).card * ((dyadic S).card *
        ((dyadic R).card * ((dyadic S).card * ((dyadic R).card * B)))))) := by
    refine abs_sum_le_card_mul fun q hq => ?_
    refine abs_sum_le_card_mul fun e he => ?_
    refine abs_sum_le_card_mul fun f hf => ?_
    refine abs_sum_le_card_mul fun s₁ hs₁ => ?_
    refine abs_sum_le_card_mul fun r₁ hr₁ => ?_
    refine abs_sum_le_card_mul fun s₂ hs₂ => ?_
    refine abs_sum_le_card_mul fun r₂ hr₂ => ?_
    exact h q hq e he f hf s₁ hs₁ r₁ hr₁ s₂ hs₂ r₂ hr₂
  refine key.trans (le_of_eq ?_)
  ring

/-- One tuple: `|λ ∑∑ αα err| ≤ 4N²τ₀ + 8N²/P`. -/
theorem wg_inner_le {N : ℝ} (hN : 1 / 2 ≤ N) (α : ℕ → ℝ) (hα : ∀ n, |α n| ≤ 1) {lam : ℝ}
    (hlam : |lam| ≤ 1) (err D : ℕ → ℕ → ℝ) {τ₀ P : ℝ} (hτ₀ : 0 ≤ τ₀) (hP : 0 < P)
    (herr : ∀ n₁ ∈ dyadic N, ∀ n₂ ∈ dyadic N, |err n₁ n₂| ≤ τ₀ + D n₁ n₂)
    (hD : ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, D n₁ n₂ ≤ 8 * N ^ 2 / P) :
    |lam * ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ * err n₁ n₂| ≤
      4 * N ^ 2 * τ₀ + 8 * N ^ 2 / P := by
  have hc := card_dyadic_le_two hN
  have h1 : |∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ * err n₁ n₂| ≤
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, (τ₀ + D n₁ n₂) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n₁ hn₁ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n₂ hn₂ => ?_)
    rw [abs_mul, abs_mul]
    have := herr n₁ hn₁ n₂ hn₂
    have h0 : 0 ≤ |err n₁ n₂| := abs_nonneg _
    have ha1 := hα n₁; have ha2 := hα n₂
    calc |α n₁| * |α n₂| * |err n₁ n₂| ≤ 1 * 1 * |err n₁ n₂| := by gcongr
      _ ≤ τ₀ + D n₁ n₂ := by linarith
  have h2 : ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, (τ₀ + D n₁ n₂) ≤
      4 * N ^ 2 * τ₀ + 8 * N ^ 2 / P := by
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
    have : ((dyadic N).card : ℝ) * ((dyadic N).card * τ₀) ≤ (2 * N) * ((2 * N) * τ₀) := by
      gcongr
    nlinarith
  rw [abs_mul]
  calc |lam| * |∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ * err n₁ n₂|
      ≤ 1 * (4 * N ^ 2 * τ₀ + 8 * N ^ 2 / P) := by
        gcongr
        exact h1.trans h2
    _ = _ := one_mul _

/-- The tuple moduli are `≤ 128 Q E F (SR)²`. -/
theorem wg_K_le {Q E F S R : ℝ} (hQ : 1 / 2 ≤ Q) (hE : 1 / 2 ≤ E) (hF : 1 / 2 ≤ F)
    (hS : 1 / 2 ≤ S) (hR : 1 / 2 ≤ R) {q e f s₁ r₁ s₂ r₂ : ℕ} (hq : q ∈ dyadic Q)
    (he : e ∈ dyadic E) (hf : f ∈ dyadic F) (hs₁ : s₁ ∈ dyadic S) (hr₁ : r₁ ∈ dyadic R)
    (hs₂ : s₂ ∈ dyadic S) (hr₂ : r₂ ∈ dyadic R) :
    ((q * (e * f) * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℝ) ≤ 128 * Q * E * F * (S * R) ^ 2 := by
  have h1 := ((mem_dyadic (by linarith)).mp hq).2
  have h2 := ((mem_dyadic (by linarith)).mp he).2
  have h3 := ((mem_dyadic (by linarith)).mp hf).2
  have h4 := ((mem_dyadic (by linarith)).mp hs₁).2
  have h5 := ((mem_dyadic (by linarith)).mp hr₁).2
  have h6 := ((mem_dyadic (by linarith)).mp hs₂).2
  have h7 := ((mem_dyadic (by linarith)).mp hr₂).2
  push_cast
  calc (q : ℝ) * (e * f) * (s₁ * r₁) * (s₂ * r₂)
      ≤ (2 * Q) * ((2 * E) * (2 * F)) * ((2 * S) * (2 * R)) * ((2 * S) * (2 * R)) := by
        gcongr
    _ = 128 * Q * E * F * (S * R) ^ 2 := by ring

/-- Tail: `C/(1 + (M/K) H₂)^k ≤ C/(x^{ε/1000})^k`. -/
theorem wg_tail_le {x ε M Q E F S R K Ct : ℝ} (k : ℕ) (hx : 1 ≤ x) (hM : 0 < M)
    (hQ : 0 < Q) (hE : 0 < E) (hF : 0 < F) (hS : 0 < S) (hR : 0 < R) (hK : 0 < K)
    (hKle : K ≤ 128 * Q * E * F * (S * R) ^ 2) (hCt : 0 ≤ Ct) :
    Ct / (1 + M / K * dispH2 ε x M Q E F S R) ^ k ≤ Ct / (x ^ (ε / 1000)) ^ k := by
  have hxe : 0 < x ^ (ε / 1000) := Real.rpow_pos_of_pos (by linarith) _
  have h1 : x ^ (ε / 1000) ≤ M / K * dispH2 ε x M Q E F S R := by
    unfold dispH2
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    have : x ^ (ε / 1000) * (K * M) ≤ x ^ (ε / 1000) * (128 * Q * E * F * (S * R) ^ 2 * M) := by
      gcongr
    nlinarith
  apply div_le_div_of_nonneg_left hCt (by positivity)
  exact pow_le_pow_left₀ hxe.le (by linarith) k

/-- Diagonal part of the final algebra. -/
theorem algWg_diag {ε c₀ x N M Q E F S R L : ℝ} {a : ℤ} (hx : 1 ≤ x) (hε : 0 < ε)
    (hs : CoreScales ε c₀ x N M Q E F S R a) (hL : 0 < L)
    (hKL : 1024 * (8 * c₀) * L ≤ x ^ ε) :
    (2 * Q) * (2 * E) * (2 * F) * (2 * S) * (2 * R) * (2 * S) * (2 * R) *
        (8 * N ^ 2 / (Q * (E * F) * (S * R))) ≤ 1 * x ^ 2 / (Q * E * F * M * L) := by
  have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF; have hS := hs.hS; have hR := hs.hR
  have hN := hs.hN; have hM := hs.hM
  have hc0 : 0 < c₀ := by
    by_contra h
    push_neg at h
    have := mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ N * M by positivity)
    linarith [hs.hx₁]
  have heq : (2 * Q) * (2 * E) * (2 * F) * (2 * S) * (2 * R) * (2 * S) * (2 * R) *
      (8 * N ^ 2 / (Q * (E * F) * (S * R))) = 1024 * (S * R * N ^ 2) := by
    field_simp; ring
  rw [heq, le_div_iff₀ (by positivity)]
  have hk := keyV hx hε hs
  have hy : 1 ≤ (x ^ (ε / 100)) ^ 3 := one_le_pow₀ (Real.one_le_rpow hx (by positivity))
  have hZ : S * R * N ^ 2 * Q * E * F * M * x ^ ε ≤ 8 * c₀ * x ^ 2 := by
    have h0 : 0 ≤ S * R * N ^ 2 * Q * E * F * M * x ^ ε := by positivity
    nlinarith
  have := last_step (K₀ := 1024) (Z := S * R * N ^ 2 * Q * E * F * M) (by norm_num)
    (by positivity) hc0 hZ hKL
  nlinarith

/-- Crude size bound for the tail part. -/
theorem wg_crude {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hx : 1 ≤ x) (hε : 0 < ε) (hε1 : ε < 1)
    (hs : CoreScales ε c₀ x N M Q E F S R a) :
    Q ^ 2 * E ^ 2 * F ^ 2 * S ^ 2 * R ^ 2 * N ^ 2 * M ≤ 4096 * c₀ ^ 5 * x ^ 13 := by
  have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF; have hS := hs.hS; have hR := hs.hR
  have hN := hs.hN; have hM := hs.hM
  have hx0 : 0 < x := by linarith
  have hNM := hs.hx₂
  have hNx : N ≤ c₀ * x := by nlinarith
  have hMx : M ≤ c₀ * x := by nlinarith
  have hxe : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have hQN : Q ≤ N := by
    have := hs.hQN
    have : N / x ^ ε ≤ N := div_le_self (by linarith) hxe
    linarith
  have hEF : E * F ≤ x := by
    have h1 := hs.hEF
    have : x ^ (ε / 1000) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    rw [Real.rpow_one] at this; linarith
  have hEx : E ≤ 2 * x := by nlinarith
  have hFx : F ≤ 2 * x := by nlinarith
  have h51 : N ^ 2 * R ^ 2 * S ≤ x := by
    have h1 := hs.h51a
    have : x ^ (1 - 15 * ε / 2) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    rw [Real.rpow_one] at this; linarith
  have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN
  have hR2S : R ^ 2 * S ≤ x := by nlinarith
  have hR2 : 1 / 4 ≤ R ^ 2 := by nlinarith
  have hSx : S ≤ 4 * x := by
    have := mul_le_mul_of_nonneg_right hR2 (show 0 ≤ S by linarith)
    linarith
  have hRx : R ≤ 4 * x := by
    have h1 : R * (1 / 4) ≤ R * (R * S) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    have : R * (R * S) = R ^ 2 * S := by ring
    linarith
  have hc0 : 0 ≤ c₀ := c0_nonneg hx hs
  calc Q ^ 2 * E ^ 2 * F ^ 2 * S ^ 2 * R ^ 2 * N ^ 2 * M
      ≤ (c₀ * x) ^ 2 * (2 * x) ^ 2 * (2 * x) ^ 2 * (4 * x) ^ 2 * (4 * x) ^ 2 * (c₀ * x) ^ 2 *
          (c₀ * x) := by
        have hQx : Q ≤ c₀ * x := hQN.trans hNx
        gcongr
    _ = 4096 * c₀ ^ 5 * x ^ 13 := by ring

/-- Tail part of the final algebra. -/
theorem algWg_tail {ε c₀ x N M Q E F S R L Ct τ : ℝ} {a : ℤ} (hx : 1 ≤ x) (hε : 0 < ε)
    (hε1 : ε < 1) (hs : CoreScales ε c₀ x N M Q E F S R a) (hL : 0 < L) (hCt : 0 ≤ Ct)
    (hτ : τ * x ^ 12 ≤ Ct) (hτ0 : 0 ≤ τ) (hKL : 512 * Ct * (4096 * c₀ ^ 5) * L ≤ x ^ (1 : ℝ)) :
    (2 * Q) * (2 * E) * (2 * F) * (2 * S) * (2 * R) * (2 * S) * (2 * R) *
        (4 * N ^ 2 * τ) ≤ 1 * x ^ 2 / (Q * E * F * M * L) := by
  have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF; have hS := hs.hS; have hR := hs.hR
  have hN := hs.hN; have hM := hs.hM
  have hc0 : 0 ≤ c₀ := c0_nonneg hx hs
  rw [Real.rpow_one] at hKL
  rw [le_div_iff₀ (by positivity)]
  have hcr := wg_crude hx hε hε1 hs
  set Z := Q ^ 2 * E ^ 2 * F ^ 2 * S ^ 2 * R ^ 2 * N ^ 2 * M with hZ
  have heq : (2 * Q) * (2 * E) * (2 * F) * (2 * S) * (2 * R) * (2 * S) * (2 * R) *
      (4 * N ^ 2 * τ) * (Q * E * F * M * L) = 512 * Z * L * τ := by
    rw [hZ]; ring
  rw [heq]
  have hZ0 : 0 ≤ Z := by positivity
  have hx12 : 0 < x ^ 12 := by positivity
  -- 512 Z L τ x^12 ≤ 512 Z L Ct ≤ 512 (4096 c₀^5 x^13) L Ct ≤ x^14
  have h1 : 512 * Z * L * τ * x ^ 12 ≤ 512 * Z * L * Ct := by
    have := mul_le_mul_of_nonneg_left hτ (show 0 ≤ 512 * Z * L by positivity)
    nlinarith
  have h2 : 512 * Z * L * Ct ≤ 512 * (4096 * c₀ ^ 5 * x ^ 13) * L * Ct := by
    have := mul_le_mul_of_nonneg_right hcr (show 0 ≤ 512 * L * Ct by positivity)
    nlinarith
  have h3 : 512 * (4096 * c₀ ^ 5 * x ^ 13) * L * Ct ≤ x * x ^ 13 := by
    have := mul_le_mul_of_nonneg_right hKL (show 0 ≤ x ^ 13 by positivity)
    nlinarith
  have h4 : 512 * Z * L * τ * x ^ 12 ≤ x ^ 2 * x ^ 12 := by
    have : x * x ^ 13 = x ^ 2 * x ^ 12 := by ring
    linarith
  have h5 := le_of_mul_le_mul_right h4 hx12
  linarith

-- PLACEHOLDER_WG7

end

end Goldbach1745928.V7.Lichtman
