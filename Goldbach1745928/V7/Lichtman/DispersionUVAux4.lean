import Goldbach1745928.V7.Lichtman.DispersionUVAux3

/-!
# Helpers for the leaves `LeafU`, `LeafV`: tuple facts and the final real algebra
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

open scoped Classical

/-- Number of tuples. -/
theorem card_tuples_le {a : ℤ} {Q E F S R : ℝ} (hQ : 1 / 2 ≤ Q) (hE : 1 / 2 ≤ E)
    (hF : 1 / 2 ≤ F) (hS : 1 / 2 ≤ S) (hR : 1 / 2 ≤ R) :
    ((qSetA a Q).card * (dyadic E).card * (dyadic F).card * (dyadic S).card *
        (dyadic R).card * (dyadic S).card * (dyadic R).card : ℝ) ≤
      (2 * Q) * (2 * E) * (2 * F) * (2 * S) * (2 * R) * (2 * S) * (2 * R) := by
  have hq : ((qSetA a Q).card : ℝ) ≤ 2 * Q :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (card_dyadic_le_two hQ)
  have := card_dyadic_le_two hE; have := card_dyadic_le_two hF
  have := card_dyadic_le_two hS; have := card_dyadic_le_two hR
  gcongr

/-- Facts about one modulus `k = q(ef)(sr)`. -/
theorem tuple_mod {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hx : 1 ≤ x) (hε : 0 < ε)
    (hs : CoreScales ε c₀ x N M Q E F S R a) {δ Cφ : ℝ} (hδ : 0 ≤ δ) (hCφ : 0 < Cφ)
    (hφ : ∀ k : ℕ, 0 < k → (1 : ℝ) / k.totient ≤ Cφ * (k : ℝ) ^ δ / k)
    {q e f s r : ℕ} (hq : q ∈ dyadic Q) (he : e ∈ dyadic E) (hf : f ∈ dyadic F)
    (hs' : s ∈ dyadic S) (hr : r ∈ dyadic R) :
    q * (e * f) * (s * r) ≠ 0 ∧
    (1 : ℝ) / (q * (e * f) * (s * r)).totient ≤
      Cφ * (64 * x) ^ δ / (Q * (E * F) * (S * R)) ∧
    ((q * (e * f) * (s * r) : ℕ) : ℝ) ≤ 64 * x := by
  have hgt := modulus_gt hs.hQ hs.hE hs.hF hs.hS hs.hR hq he hf hs' hr
  have hle := modulus_le hx hε hs hq he hf hs' hr
  have hP : 0 < Q * (E * F) * (S * R) := by
    have := hs.hQ; have := hs.hE; have := hs.hF; have := hs.hS; have := hs.hR; positivity
  refine ⟨?_, inv_totient_tuple hδ hCφ hφ hP hgt hle, hle⟩
  intro h0
  rw [h0, Nat.cast_zero] at hgt
  linarith

/-- `τ(|a|) ≤ Cτ (64x·64x)^δ`. -/
theorem tau_a_le {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hx : 1 ≤ x) (hε : ε < 1)
    (hs : CoreScales ε c₀ x N M Q E F S R a) {δ Cτ : ℝ} (hδ : 0 ≤ δ) (hCτ : 0 < Cτ)
    (hτ : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ δ) :
    (a.natAbs.divisors.card : ℝ) ≤ Cτ * (64 * x * (64 * x)) ^ δ := by
  refine tau_le hδ hCτ hτ (Int.natAbs_pos.mpr hs.ha₀) ?_
  rw [Nat.cast_natAbs, Int.cast_abs]
  have h1 := hs.ha
  have h2 : x ^ (1 + ε / 4) ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  rw [Real.rpow_two] at h2
  nlinarith

/-- `τ(k₁k₂) ≤ Cτ (64x·64x)^δ`. -/
theorem tau_prod_le {x : ℝ} {k₁ k₂ : ℕ} (h1 : k₁ ≠ 0) (h2 : k₂ ≠ 0) (hk₁ : (k₁ : ℝ) ≤ 64 * x)
    (hk₂ : (k₂ : ℝ) ≤ 64 * x) {δ Cτ : ℝ} (hδ : 0 ≤ δ) (hCτ : 0 < Cτ)
    (hτ : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ δ) :
    ((k₁ * k₂).divisors.card : ℝ) ≤ Cτ * (64 * x * (64 * x)) ^ δ := by
  refine tau_le hδ hCτ hτ (Nat.pos_of_ne_zero (mul_ne_zero h1 h2)) ?_
  push_cast
  exact mul_le_mul hk₁ hk₂ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hk₁)

theorem y_le {x δ : ℝ} (hx : 1 ≤ x) (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (64 * x) ^ δ ≤ 64 * x ^ δ := by
  rw [Real.mul_rpow (by norm_num) (by linarith)]
  have : (64 : ℝ) ^ δ ≤ 64 ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
  rw [Real.rpow_one] at this
  exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (by linarith) _)

/-- From `K₀·Z·L·8c₀ ≤ ...`: the common last step. -/
theorem last_step {K₀ Z L c₀ x ε : ℝ} (_hK₀ : 0 ≤ K₀) (hZ : 0 ≤ Z) (hc₀ : 0 < c₀)
    (hkey : Z * x ^ ε ≤ 8 * c₀ * x ^ 2) (hKL : K₀ * (8 * c₀) * L ≤ x ^ ε) :
    K₀ * Z * L ≤ x ^ 2 := by
  have h1 : Z * (K₀ * (8 * c₀) * L) ≤ Z * x ^ ε := mul_le_mul_of_nonneg_left hKL hZ
  have h2 : (K₀ * Z * L) * (8 * c₀) ≤ x ^ 2 * (8 * c₀) := by nlinarith
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- Final algebra for `U`. -/
theorem algU {x ε N M Q E F S R Cφ Cτ Cu c₀ δ L : ℝ} (hx : 1 ≤ x) (hN : 1 ≤ N) (hM : 0 < M)
    (hQ : 0 < Q) (hE : 0 < E) (hF : 0 < F) (hS : 0 < S) (hR : 0 < R) (hCφ : 0 < Cφ)
    (hCτ : 0 < Cτ) (hCu : 0 ≤ Cu) (hc₀ : 0 < c₀) (hL : 0 < L) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hkey : N ^ 2 * M * (x ^ δ) ^ 4 * x ^ ε ≤ 8 * c₀ * x ^ 2)
    (hKL : (512 * 64 ^ 4 * Cφ ^ 2 * Cτ * (1 + Cu)) * (8 * c₀) * L ≤ x ^ ε) :
    (2 * Q) * (2 * E) * (2 * F) * (2 * S) * (2 * R) * (2 * S) * (2 * R) *
      (Cφ * (64 * x) ^ δ / (Q * (E * F) * (S * R)) *
        (Cφ * (64 * x) ^ δ / (Q * (E * F) * (S * R))) *
        (4 * N * (Cτ * (64 * x * (64 * x)) ^ δ) +
          4 * N ^ 2 * Cu * (Cτ * (64 * x * (64 * x)) ^ δ))) ≤
      1 * x ^ 2 / (Q * E * F * M * L) := by
  set y := (64 * x) ^ δ with hy
  have hD : (64 * x * (64 * x)) ^ δ = y * y := Real.mul_rpow (by positivity) (by positivity)
  have hyle : y ≤ 64 * x ^ δ := y_le hx hδ0 hδ1
  have hy0 : 0 ≤ y := Real.rpow_nonneg (by positivity) _
  have hxd : 0 ≤ x ^ δ := Real.rpow_nonneg (by positivity) _
  rw [hD]
  have heq : (2 * Q) * (2 * E) * (2 * F) * (2 * S) * (2 * R) * (2 * S) * (2 * R) *
      (Cφ * y / (Q * (E * F) * (S * R)) * (Cφ * y / (Q * (E * F) * (S * R))) *
        (4 * N * (Cτ * (y * y)) + 4 * N ^ 2 * Cu * (Cτ * (y * y)))) =
      512 * Cφ ^ 2 * Cτ * y ^ 4 * (N + N ^ 2 * Cu) / (Q * E * F) := by
    field_simp
    ring
  rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hy4 : y ^ 4 ≤ 64 ^ 4 * (x ^ δ) ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hy0 hyle 4
  have hNN : N + N ^ 2 * Cu ≤ N ^ 2 * (1 + Cu) := by nlinarith
  have hmain : 512 * Cφ ^ 2 * Cτ * y ^ 4 * (N + N ^ 2 * Cu) * M * L ≤
      (512 * 64 ^ 4 * Cφ ^ 2 * Cτ * (1 + Cu)) * (N ^ 2 * M * (x ^ δ) ^ 4) * L := by
    have h1 : y ^ 4 * (N + N ^ 2 * Cu) ≤ 64 ^ 4 * (x ^ δ) ^ 4 * (N ^ 2 * (1 + Cu)) :=
      mul_le_mul hy4 hNN (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 512 * Cφ ^ 2 * Cτ * M * L by positivity)
    nlinarith
  have hfin := last_step (K₀ := 512 * 64 ^ 4 * Cφ ^ 2 * Cτ * (1 + Cu))
    (Z := N ^ 2 * M * (x ^ δ) ^ 4) (by positivity) (by positivity) hc₀ hkey hKL
  have hQEF : 0 < Q * E * F := by positivity
  calc 512 * Cφ ^ 2 * Cτ * y ^ 4 * (N + N ^ 2 * Cu) * (Q * E * F * M * L)
      = (512 * Cφ ^ 2 * Cτ * y ^ 4 * (N + N ^ 2 * Cu) * M * L) * (Q * E * F) := by ring
    _ ≤ x ^ 2 * (Q * E * F) := mul_le_mul_of_nonneg_right (hmain.trans hfin) hQEF.le
    _ = 1 * x ^ 2 * (Q * E * F) := by ring

/-- Final algebra for `V`. -/
theorem algV {x ε N M Q E F S R Cφ Cτ Cv c₀ δ L : ℝ} (hx : 1 ≤ x) (hN : 1 ≤ N) (hM : 0 < M)
    (hQ : 0 < Q) (hE : 0 < E) (hF : 0 < F) (hS : 0 < S) (hR : 0 < R) (hCφ : 0 < Cφ)
    (hCτ : 0 < Cτ) (hCv : 0 ≤ Cv) (hc₀ : 0 < c₀) (hL : 0 < L) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hkey : S * R * N ^ 2 * Q * E * F * M * (x ^ δ) ^ 3 * x ^ ε ≤ 2 * c₀ * x ^ 2)
    (hKL : (512 * 64 ^ 3 * Cφ * Cτ * (1 + Cv)) * (8 * c₀) * L ≤ x ^ ε) :
    (2 * Q) * (2 * E) * (2 * F) * (2 * S) * (2 * R) * (2 * S) * (2 * R) *
      (Cφ * (64 * x) ^ δ / (Q * (E * F) * (S * R)) *
        (4 * N * (Cτ * (64 * x * (64 * x)) ^ δ) +
          4 * N ^ 2 * Cv * (Cτ * (64 * x * (64 * x)) ^ δ))) ≤
      1 * x ^ 2 / (Q * E * F * M * L) := by
  set y := (64 * x) ^ δ with hy
  have hD : (64 * x * (64 * x)) ^ δ = y * y := Real.mul_rpow (by positivity) (by positivity)
  have hyle : y ≤ 64 * x ^ δ := y_le hx hδ0 hδ1
  have hy0 : 0 ≤ y := Real.rpow_nonneg (by positivity) _
  have hxd : 0 ≤ x ^ δ := Real.rpow_nonneg (by positivity) _
  rw [hD]
  have heq : (2 * Q) * (2 * E) * (2 * F) * (2 * S) * (2 * R) * (2 * S) * (2 * R) *
      (Cφ * y / (Q * (E * F) * (S * R)) *
        (4 * N * (Cτ * (y * y)) + 4 * N ^ 2 * Cv * (Cτ * (y * y)))) =
      512 * Cφ * Cτ * (S * R) * y ^ 3 * (N + N ^ 2 * Cv) := by
    field_simp
    ring
  rw [heq, le_div_iff₀ (by positivity)]
  have hy3 : y ^ 3 ≤ 64 ^ 3 * (x ^ δ) ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hy0 hyle 3
  have hNN : N + N ^ 2 * Cv ≤ N ^ 2 * (1 + Cv) := by nlinarith
  have hmain : 512 * Cφ * Cτ * (S * R) * y ^ 3 * (N + N ^ 2 * Cv) * (Q * E * F * M * L) ≤
      (512 * 64 ^ 3 * Cφ * Cτ * (1 + Cv)) *
        (S * R * N ^ 2 * Q * E * F * M * (x ^ δ) ^ 3) * L := by
    have h1 : y ^ 3 * (N + N ^ 2 * Cv) ≤ 64 ^ 3 * (x ^ δ) ^ 3 * (N ^ 2 * (1 + Cv)) :=
      mul_le_mul hy3 hNN (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ 512 * Cφ * Cτ * (S * R) * (Q * E * F * M * L) by positivity)
    nlinarith
  have hkey' : S * R * N ^ 2 * Q * E * F * M * (x ^ δ) ^ 3 * x ^ ε ≤ 8 * c₀ * x ^ 2 := by
    nlinarith
  have hfin := last_step (K₀ := 512 * 64 ^ 3 * Cφ * Cτ * (1 + Cv))
    (Z := S * R * N ^ 2 * Q * E * F * M * (x ^ δ) ^ 3) (by positivity) (by positivity) hc₀
    hkey' hKL
  linarith

theorem Xmain_eq (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R : ℝ) :
    Xmain α c c' a N M Q E F S R =
      ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
        ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
          (c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)) *
            (mainT M (q * (e * f) * (s₁ * r₁)) (q * (e * f) * (s₂ * r₂)) *
              (aCop α N (q * (e * f) * (s₁ * r₁)) * aCop α N (q * (e * f) * (s₂ * r₂)))) := by
  unfold Xmain mainT
  simp only [mul_assoc]

end

end Goldbach1745928.V7.Lichtman
