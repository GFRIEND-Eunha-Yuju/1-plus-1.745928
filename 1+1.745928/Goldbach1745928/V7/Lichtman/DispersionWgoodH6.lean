import Goldbach1745928.V7.Lichtman.DispersionWgoodH5

/-! # `LeafWgood`, H6: assembly -/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

open scoped Classical

private theorem wgh_m2 {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    a * c ≤ b * d := mul_le_mul hab hcd hc (ha.trans hab)

/-- The tail factor: `Cₖ/(1 + (M/K)H₂)^k ≤ Cₖ/x³` when `k ≥ 3000/ε`. -/
theorem wgh_tail_le {ε x M Q E F S R Ck : ℝ} {k : ℕ} {K : ℕ} (hε : 0 < ε) (hx : 1 ≤ x)
    (hM : 0 < M) (hCk : 0 ≤ Ck)
    (hk : 3000 / ε ≤ k) (hK0 : 0 < (K : ℝ)) (hK : (K : ℝ) ≤ 128 * (Q * E * F * (S * R) ^ 2)) :
    Ck / (1 + M / (K : ℝ) * dispH2 ε x M Q E F S R) ^ k ≤ Ck / x ^ 3 := by
  have hx0 : 0 < x := by linarith
  have hy : x ^ (ε / 1000) ≤ M / (K : ℝ) * dispH2 ε x M Q E F S R := by
    have e : M / (K : ℝ) * dispH2 ε x M Q E F S R =
        x ^ (ε / 1000) * (128 * (Q * E * F * (S * R) ^ 2) / K) := by
      unfold dispH2; field_simp
    rw [e]
    have : 1 ≤ 128 * (Q * E * F * (S * R) ^ 2) / K := by rw [le_div_iff₀ hK0]; linarith
    nlinarith [rpow_pos_of_pos hx0 (ε / 1000)]
  have h3 : x ^ 3 ≤ (x ^ (ε / 1000)) ^ k := by
    rw [show (x ^ (ε / 1000)) ^ k = x ^ (ε / 1000 * k) by rw [← rpow_natCast, ← rpow_mul hx0.le],
      show x ^ 3 = x ^ (3 : ℝ) by norm_cast]
    refine rpow_le_rpow_of_exponent_le hx ?_
    have : 3000 ≤ ε * k := by rwa [div_le_iff₀ hε, mul_comm] at hk
    linarith
  have h4 : (x ^ (ε / 1000)) ^ k ≤ (1 + M / (K : ℝ) * dispH2 ε x M Q E F S R) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith) k
  exact div_le_div_of_nonneg_left hCk (by positivity) (h3.trans h4)

set_option maxHeartbeats 1000000 in
/-- **`LeafWgood`**. -/
theorem wgh_leafWgood : LeafWgood := by
  refine ⟨1, one_pos, fun ε hε hε1 c₀ hc₀ A hA Cl => ?_⟩
  obtain ⟨Ck, hCk, htup⟩ := wgh_tuple ⌈3000 / ε⌉₊
  obtain ⟨X₁, hX₁⟩ := eventually_mul_log_rpow_le_rpow 1 (2 * A) ε hε
  refine ⟨2 ^ 14 * Ck * c₀ + 2 ^ 11 * c₀, max X₁ 2, by positivity,
    fun x hx N M Q E F S R a hs α β γ c c' hc => ?_⟩
  have hx2 : 2 ≤ x := le_of_max_le_right hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hL : Real.log x ^ (2 * A) ≤ x ^ ε := by simpa using hX₁ x (le_of_max_le_left hx)
  have hL0 : 0 < Real.log x ^ (2 * A) := rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hQ0 : 0 < Q := by linarith [hs.hQ]
  have hE0 : 0 < E := by linarith [hs.hE]
  have hF0 : 0 < F := by linarith [hs.hF]
  have hS0 : 0 < S := by linarith [hs.hS]
  have hR0 : 0 < R := by linarith [hs.hR]
  have hN1 : 1 ≤ N := hs.hN
  have hM1 : 1 ≤ M := hs.hM
  have hM0 : 0 < M := by linarith
  have hH0 : 0 ≤ dispH2 ε x M Q E F S R := by
    unfold dispH2
    have := rpow_pos_of_pos hx0 (ε / 1000)
    exact (div_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 128)
      this) hQ0) hE0) hF0) (pow_pos (mul_pos hS0 hR0) 2)) hM0).le
  have hD0 : 0 < Q * E * F * (S * R) := by positivity
  have hB0 : 0 ≤ 4 * N ^ 2 * (Ck / x ^ 3) + 8 * N ^ 2 / (Q * E * F * (S * R)) :=
    add_nonneg (mul_nonneg (by positivity) (div_nonneg hCk.le (by positivity)))
      (div_nonneg (by positivity) hD0.le)
  have htb : ∀ q ∈ qSetA a Q, ∀ e ∈ dyadic E, ∀ f ∈ dyadic F, ∀ s₁ ∈ dyadic S,
      ∀ r₁ ∈ dyadic R, ∀ s₂ ∈ dyadic S, ∀ r₂ ∈ dyadic R,
      c e s₁ * c' f r₁ * (c e s₂ * c' f r₂) ≠ 0 →
      |kInner α N M (ΦWG a N Cl x) (q * (e * f)) (s₁ * r₁) (s₂ * r₂) -
          wghX α a N Cl x M (dispH2 ε x M Q E F S R) (q * (e * f)) (s₁ * r₁) (s₂ * r₂)| ≤
        4 * N ^ 2 * (Ck / x ^ 3) + 8 * N ^ 2 / (Q * E * F * (S * R)) := by
    intro q hq e he f hf s₁ hs₁ r₁ hr₁ s₂ hs₂ r₂ hr₂ hlam
    obtain ⟨hqa, hqb, hq0⟩ := wgh_mem hs.hQ (mem_filter.mp hq).1
    obtain ⟨hea, heb, he0⟩ := wgh_mem hs.hE he
    obtain ⟨hfa, hfb, hf0⟩ := wgh_mem hs.hF hf
    obtain ⟨hs₁a, hs₁b, hs₁0⟩ := wgh_mem hs.hS hs₁
    obtain ⟨hr₁a, hr₁b, hr₁0⟩ := wgh_mem hs.hR hr₁
    obtain ⟨hs₂a, hs₂b, hs₂0⟩ := wgh_mem hs.hS hs₂
    obtain ⟨hr₂a, hr₂b, hr₂0⟩ := wgh_mem hs.hR hr₂
    have hqc : q.Coprime a.natAbs := (mem_filter.mp hq).2
    have hc1 : c e s₁ ≠ 0 := fun h => hlam (by rw [h]; ring)
    have hc2 : c' f r₁ ≠ 0 := fun h => hlam (by rw [h]; ring)
    have hec : e.Coprime a.natAbs :=
      Nat.Coprime.coprime_dvd_left (dvd_mul_right e s₁) (hc.hcs e s₁ hc1).2
    have hfc : f.Coprime a.natAbs :=
      Nat.Coprime.coprime_dvd_left (dvd_mul_right f r₁) (hc.hc'r f r₁ hc2).2
    have hℓa : (q * (e * f)).Coprime a.natAbs := Nat.Coprime.mul_left hqc (Nat.Coprime.mul_left hec hfc)
    have hQEF : Q * (E * F) ≤ (q : ℝ) * ((e : ℝ) * f) :=
      wgh_m2 hQ0.le hqa.le (by positivity) (wgh_m2 hE0.le hea.le hF0.le hfa.le)
    have hD1 : Q * E * F * (S * R) ≤ ((q * (e * f) * (s₁ * r₁) : ℕ) : ℝ) := by
      push_cast
      rw [show Q * E * F * (S * R) = Q * (E * F) * (S * R) by ring]
      exact wgh_m2 (by positivity) hQEF (by positivity) (wgh_m2 hS0.le hs₁a.le hR0.le hr₁a.le)
    have hD2 : Q * E * F * (S * R) ≤ ((q * (e * f) * (s₂ * r₂) : ℕ) : ℝ) := by
      push_cast
      rw [show Q * E * F * (S * R) = Q * (E * F) * (S * R) by ring]
      exact wgh_m2 (by positivity) hQEF (by positivity) (wgh_m2 hS0.le hs₂a.le hR0.le hr₂a.le)
    have hK0 : (0 : ℝ) < ((q * (e * f) * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℝ) := by
      have : 0 < q * (e * f) * (s₁ * r₁) * (s₂ * r₂) := by positivity
      exact_mod_cast this
    have hK : ((q * (e * f) * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℝ) ≤
        128 * (Q * E * F * (S * R) ^ 2) := by
      push_cast
      have h1 : (q : ℝ) * ((e : ℝ) * f) ≤ (2 * Q) * ((2 * E) * (2 * F)) :=
        wgh_m2 (by positivity) hqb (by positivity) (wgh_m2 (by positivity) heb (by positivity) hfb)
      have h2 : (s₁ : ℝ) * r₁ ≤ (2 * S) * (2 * R) := wgh_m2 (by positivity) hs₁b (by positivity) hr₁b
      have h3 : (s₂ : ℝ) * r₂ ≤ (2 * S) * (2 * R) := wgh_m2 (by positivity) hs₂b (by positivity) hr₂b
      have := wgh_m2 (by positivity) (wgh_m2 (by positivity) h1 (by positivity) h2)
        (by positivity) h3
      calc _ ≤ _ := this
        _ = _ := by ring
    exact htup α hc.hα a N Cl x M (dispH2 ε x M Q E F S R) hN1 hM0 hH0 _ _ _ (by positivity)
      (by positivity) (by positivity) hℓa _ _ hD0 hD1 hD2
      (wgh_tail_le hε hx1 hM0 hCk.le (Nat.le_ceil _) hK0 hK)
  have hb := abs_kSum_sub_le α c c' a N M Q E F S R (ΦWG a N Cl x)
    (fun q e f s₁ r₁ s₂ r₂ =>
      wghX α a N Cl x M (dispH2 ε x M Q E F S R) (q * (e * f)) (s₁ * r₁) (s₂ * r₂)) _ hB0
    hc.hc hc.hc' htb
  beta_reduce at hb
  rw [wgh_sum_X] at hb
  have hcQ : ((qSetA a Q).card : ℝ) ≤ 2 * Q :=
    (by exact_mod_cast card_filter_le _ _ : ((qSetA a Q).card : ℝ) ≤ (dyadic Q).card).trans
      (card_dyadic_le_two hs.hQ)
  have hcE := card_dyadic_le_two hs.hE
  have hcF := card_dyadic_le_two hs.hF
  have hcS := card_dyadic_le_two hs.hS
  have hcR := card_dyadic_le_two hs.hR
  have hcard : ((qSetA a Q).card * (dyadic E).card * (dyadic F).card * (dyadic S).card *
      (dyadic R).card * (dyadic S).card * (dyadic R).card : ℝ) ≤
      2 * Q * (2 * E) * (2 * F) * (2 * S) * (2 * R) * (2 * S) * (2 * R) := by
    refine wgh_m2 (by positivity) (wgh_m2 (by positivity) (wgh_m2 (by positivity)
      (wgh_m2 (by positivity) (wgh_m2 (by positivity) (wgh_m2 (by positivity) hcQ
      (by positivity) hcE) (by positivity) hcF) (by positivity) hcS) (by positivity) hcR)
      (by positivity) hcS) (by positivity) hcR
  have hre : |(((M : ℝ) : ℂ) * dispE2 α c c' a N M Q E F S R (dispH2 ε x M Q E F S R) Cl x).re|
      ≤ M * ‖dispE2 α c c' a N M Q E F S R (dispH2 ε x M Q E F S R) Cl x‖ := by
    rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos hM0]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hM0.le
  have hfin := wgh_final (u := Q * E * F) (v := S * R) (L := Real.log x ^ (2 * A)) (by positivity)
    (by nlinarith [hs.hS, hs.hR]) hN1 hM1 hL0 hx1 hCk.le hc₀ hε hε1 (wgh_P_le hs hε hx1)
    hs.hx₂ hL
  set Z := (((M : ℝ) : ℂ) * dispE2 α c c' a N M Q E F S R (dispH2 ε x M Q E F S R) Cl x).re
  set B := 4 * N ^ 2 * (Ck / x ^ 3) + 8 * N ^ 2 / (Q * E * F * (S * R))
  calc _ = |(kSum α c c' a N M Q E F S R (ΦWG a N Cl x) -
          (Ymain α c c' a N M Q E F S R Cl x + Z)) + Z| := by congr 1; ring
    _ ≤ _ + |Z| := abs_add_le _ _
    _ ≤ (2 * Q * (2 * E) * (2 * F) * (2 * S) * (2 * R) * (2 * S) * (2 * R)) * B +
          M * ‖dispE2 α c c' a N M Q E F S R (dispH2 ε x M Q E F S R) Cl x‖ :=
        add_le_add (hb.trans (mul_le_mul_of_nonneg_right hcard hB0)) hre
    _ = 2 ^ 7 * (Q * E * F) * (S * R) ^ 2 * B +
          M * ‖dispE2 α c c' a N M Q E F S R (dispH2 ε x M Q E F S R) Cl x‖ := by ring
    _ ≤ _ := by
        gcongr

end

end Goldbach1745928.V7.Lichtman
