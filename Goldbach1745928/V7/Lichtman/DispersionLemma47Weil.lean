import Goldbach1745928.V7.Lichtman.DispersionE1Term

/-!
# Lichtman Lemma 4.7 (`E₁ ≪ N²/(QEFx^ε)`), Weil route — proof

`E₁` with the `q`-sum innermost (`dispE1_eq_qSum`); each `q`-sum is bounded by partial
summation and the Weil bound for incomplete Kloosterman sums (`qSum_term_bound`); the
`√gcd(n₁, ah)` factor is summed over `n₁` (`sum_sqrt_gcd_le`).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

theorem card_hRange_le {H : ℝ} (hH : 0 ≤ H) : ((hRange H).card : ℝ) ≤ 2 * H := by
  unfold hRange
  rw [Finset.filter_ne', Finset.card_erase_of_mem (by simp), Int.card_Icc]
  have : ((⌊H⌋₊ : ℤ) + 1 - -(⌊H⌋₊ : ℤ)).toNat = 2 * ⌊H⌋₊ + 1 := by omega
  rw [this]
  push_cast
  simp
  have := Nat.floor_le hH
  linarith

/-- `∑_{n₁, n₂, h} Y √gcd(n₁, ah) ≤ (2N)(2H) Y 2N T` when `τ(ah) ≤ T`. -/
theorem sum_n_h_le {N H Y T : ℝ} (hN1 : 1 ≤ N) (hH : 0 ≤ H) (hY : 0 ≤ Y) (a : ℤ) (ha : a ≠ 0) (hT0 : 0 ≤ T)
    (hT : ∀ h ∈ hRange H, ((a * h).natAbs.divisors.card : ℝ) ≤ T) :
    ∑ n₁ ∈ dyadic N, ∑ _n₂ ∈ dyadic N, ∑ h ∈ hRange H, Y * Real.sqrt (n₁.gcd (a * h).natAbs) ≤
      (2 * N) * (2 * H) * (Y * (2 * N * T)) := by
  have hN : 0 ≤ N := by linarith
  rw [Finset.sum_comm]
  have hNc : ((dyadic N).card : ℝ) ≤ 2 * N := by
    have := card_dyadic_le hN; linarith
  calc _ = ∑ n₂ ∈ dyadic N, ∑ h ∈ hRange H, Y * ∑ n₁ ∈ dyadic N,
        Real.sqrt (n₁.gcd (a * h).natAbs) := by
        refine sum_congr rfl fun n₂ _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ n₂ ∈ dyadic N, ∑ h ∈ hRange H, Y * (2 * N * T) := by
        refine sum_le_sum fun n₂ _ => sum_le_sum fun h hh => ?_
        apply mul_le_mul_of_nonneg_left _ hY
        have hne : (a * h).natAbs ≠ 0 := by
          have := (Finset.mem_filter.mp hh).2
          exact Int.natAbs_ne_zero.mpr (mul_ne_zero ha this)
        exact (sum_sqrt_gcd_le hN hne).trans
          (mul_le_mul_of_nonneg_left (hT h hh) (by positivity))
    _ = ((dyadic N).card : ℝ) * ((hRange H).card : ℝ) * (Y * (2 * N * T)) := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * N) * (2 * H) * (Y * (2 * N * T)) := by
        gcongr
        exact card_hRange_le hH

theorem abs_coef_le_one {x : ℝ} {a : ℤ} {α β γ : ℕ → ℝ} {c c' : ℕ → ℕ → ℝ}
    (hcf : CoreCoeffs x a α β γ c c') (e f s₁ r₁ s₂ r₂ n₁ n₂ : ℕ) :
    |c e s₁ * c' f r₁ * c e s₂ * c' f r₂ * (α n₁ * α n₂)| ≤ 1 := by
  simp only [abs_mul]
  have h1 := hcf.hc e s₁; have h2 := hcf.hc' f r₁; have h3 := hcf.hc e s₂
  have h4 := hcf.hc' f r₂; have h5 := hcf.hα n₁; have h6 := hcf.hα n₂
  have := mul_le_one₀ h1 (abs_nonneg _) h2
  have := mul_le_one₀ this (by positivity) h3
  have := mul_le_one₀ this (by positivity) h4
  have h56 := mul_le_one₀ h5 (abs_nonneg _) h6
  exact mul_le_one₀ this (by positivity) h56

/-- Bound `‖E₁‖` by the sum of the pointwise bounds. -/
theorem norm_dispE1_le_sum {x : ℝ} {a : ℤ} {α β γ : ℕ → ℝ} {c c' : ℕ → ℕ → ℝ}
    (hcf : CoreCoeffs x a α β γ c c') (N M Q E F S R H : ℝ) (G : ℕ → ℤ → ℝ)
    (hG : ∀ e ∈ dyadic E, ∀ f ∈ dyadic F, ∀ s₁ ∈ dyadic S, ∀ r₁ ∈ dyadic R,
      ∀ s₂ ∈ dyadic S, ∀ r₂ ∈ dyadic R, ∀ n₁ ∈ dyadic N, ∀ n₂ ∈ dyadic N, ∀ h ∈ hRange H,
        ‖qSum a h M Q (e * f * (s₁ * r₁)) (e * f * (s₂ * r₂)) n₁ n₂‖ ≤ G n₁ h) :
    ‖dispE1 α c c' a N M Q E F S R H‖ ≤
      ∑ _e ∈ dyadic E, ∑ _f ∈ dyadic F,
      ∑ _s₁ ∈ dyadic S, ∑ _r₁ ∈ dyadic R, ∑ _s₂ ∈ dyadic S, ∑ _r₂ ∈ dyadic R,
      ∑ n₁ ∈ dyadic N, ∑ _n₂ ∈ dyadic N, ∑ h ∈ hRange H, G n₁ h := by
  rw [dispE1_eq_qSum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e he => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun f hf => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun s₁ hs₁ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun r₁ hr₁ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun s₂ hs₂ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun r₂ hr₂ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun n₁ hn₁ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun n₂ hn₂ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := abs_coef_le_one hcf e f s₁ r₁ s₂ r₂ n₁ n₂
  have h2 := hG e he f hf s₁ hs₁ r₁ hr₁ s₂ hs₂ r₂ hr₂ n₁ hn₁ n₂ hn₂ h hh
  calc _ ≤ 1 * ‖qSum a h M Q (e * f * (s₁ * r₁)) (e * f * (s₂ * r₂)) n₁ n₂‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ G n₁ h := by rw [one_mul]; exact h2

/-- Exponent bookkeeping for the final step. -/
theorem final_xpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    x ^ (ε / 3) * (x ^ 4) ^ (ε / 100) * x ^ (ε / 1000) * (x ^ (1 - 15 * ε / 2) / x) *
      x ^ ε * x ^ (ε / 1000) ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have e2 : (x ^ 4) ^ (ε / 100) = x ^ (4 * (ε / 100)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; push_cast; ring_nf
  have e3 : x ^ (1 - 15 * ε / 2) / x = x ^ (1 - 15 * ε / 2 - 1) :=
    (Real.rpow_sub_one hx0.ne' _).symm
  rw [e2, e3, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0,
    ← Real.rpow_add hx0, ← Real.rpow_add hx0]
  exact Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)

/-- The final algebra: `(2E)(2F)(2S)²(2R)²(2N)(2H) Y (2N) T ≤ K N²/(QEFx^ε)`. -/
theorem final_algebra {ε c₀ x N M Q E F S R K₀ Cτ : ℝ} {a : ℤ} (hx : 1 ≤ x) (hε : 0 < ε)
    (hs : CoreScales ε c₀ x N M Q E F S R a) (hK₀ : 0 < K₀) (hCτ : 0 < Cτ) :
    (2 * E) * ((2 * F) * ((2 * S) * ((2 * R) * ((2 * S) * ((2 * R) *
      ((2 * N) * (2 * dispH1 ε x M Q E F S R) *
        (K₀ * x ^ (ε / 3) * Real.sqrt N / ((E * F * (S * R)) ^ 2 * Q ^ 2) *
          (2 * N * (Cτ * 64 ^ (ε / 100) * (x ^ 4) ^ (ε / 100)))))))))) ≤
      (2 * c₀ * (16384 * K₀ * Cτ * 64 ^ (ε / 100))) * N ^ 2 / (Q * E * F * x ^ ε) := by
  have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF; have hS := hs.hS; have hR := hs.hR
  have hN := hs.hN; have hM := hs.hM
  have hx0 : 0 < x := by linarith
  obtain ⟨-, -, -, h32, -⟩ := coreScales_facts hx hε hs
  have hsq : N ^ ((3 : ℝ) / 2) = N * Real.sqrt N := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hsq] at h32
  set W := x ^ (ε / 3) * (x ^ 4) ^ (ε / 100) * x ^ (ε / 1000) with hW
  set Kc := 16384 * K₀ * Cτ * 64 ^ (ε / 100) with hKc
  have hKc0 : 0 < Kc := by positivity
  have hW0 : 0 ≤ W := by positivity
  have e1 : (2 * E) * ((2 * F) * ((2 * S) * ((2 * R) * ((2 * S) * ((2 * R) *
      ((2 * N) * (2 * dispH1 ε x M Q E F S R) *
        (K₀ * x ^ (ε / 3) * Real.sqrt N / ((E * F * (S * R)) ^ 2 * Q ^ 2) *
          (2 * N * (Cτ * 64 ^ (ε / 100) * (x ^ 4) ^ (ε / 100)))))))))) =
      Kc * W * (N ^ 2 / Q) * (Real.sqrt N * (S * R) / M) := by
    unfold dispH1
    rw [hKc, hW]
    have : E ≠ 0 := by positivity
    have : F ≠ 0 := by positivity
    have : S ≠ 0 := by positivity
    have : R ≠ 0 := by positivity
    have : Q ≠ 0 := by positivity
    have : M ≠ 0 := by positivity
    field_simp
    ring
  rw [e1]
  have hNM : x ≤ c₀ * (N * M) := hs.hx₁
  have hb : Real.sqrt N * (S * R) / M ≤ 2 * c₀ * (x ^ (1 - 15 * ε / 2) / x) := by
    have hMp : 0 < M := by linarith
    rw [div_le_iff₀ hMp]
    have h1 : Real.sqrt N * (S * R) * x ≤ Real.sqrt N * (S * R) * (c₀ * (N * M)) :=
      mul_le_mul_of_nonneg_left hNM (by positivity)
    have h2 : Real.sqrt N * (S * R) * (c₀ * (N * M)) = c₀ * M * (N * Real.sqrt N * (S * R)) := by
      ring
    have h3 : c₀ * M * (N * Real.sqrt N * (S * R)) ≤ c₀ * M * (2 * x ^ (1 - 15 * ε / 2)) :=
      mul_le_mul_of_nonneg_left h32 (by have := hs.hx₂; nlinarith)
    have h4 : 2 * c₀ * (x ^ (1 - 15 * ε / 2) / x) * M * x = c₀ * M * (2 * x ^ (1 - 15 * ε / 2)) := by
      field_simp
    have h5 : Real.sqrt N * (S * R) ≤ 2 * c₀ * (x ^ (1 - 15 * ε / 2) / x) * M := by
      have hxp : 0 < x := hx0
      by_contra hcon
      rw [not_le] at hcon
      have := mul_lt_mul_of_pos_right hcon hxp
      nlinarith
    exact h5
  have hEF : E * F ≤ x ^ (ε / 1000) := hs.hEF
  have hfx := final_xpow hx hε
  rw [← hW] at hfx
  -- target: Kc W (N²/Q) b ≤ 2c₀ Kc N²/(Q E F x^ε)
  have hQp : 0 < Q := by linarith
  have hEFp : 0 < E * F := by positivity
  have hxe : 0 < x ^ ε := by positivity
  calc Kc * W * (N ^ 2 / Q) * (Real.sqrt N * (S * R) / M)
      ≤ Kc * W * (N ^ 2 / Q) * (2 * c₀ * (x ^ (1 - 15 * ε / 2) / x)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (2 * c₀ * Kc * N ^ 2 / (Q * E * F * x ^ ε)) *
          (W * (x ^ (1 - 15 * ε / 2) / x) * x ^ ε * (E * F)) := by
        field_simp
    _ ≤ (2 * c₀ * Kc * N ^ 2 / (Q * E * F * x ^ ε)) * 1 := by
        have hc0 : 0 < c₀ := by
          by_contra hc
          have : c₀ * (N * M) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (by positivity)
          linarith
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc W * (x ^ (1 - 15 * ε / 2) / x) * x ^ ε * (E * F)
            ≤ W * (x ^ (1 - 15 * ε / 2) / x) * x ^ ε * x ^ (ε / 1000) :=
              mul_le_mul_of_nonneg_left hEF (by positivity)
          _ ≤ 1 := hfx
    _ = _ := by ring

/-- **Lichtman Lemma 4.7** (Maynard II Lemma 6.10): `E₁ ≪ N²/(QEFx^ε)`. -/
theorem lemma47_proved : Lemma47 := by
  refine ⟨1 / 2, by norm_num, fun ε hε hε1 c₀ hc₀ => ?_⟩
  obtain ⟨K₀, hK₀, hterm⟩ := qSum_term_bound hε (by linarith) hc₀
  obtain ⟨Cτ, hCτ, hτ⟩ := card_divisors_le_rpow (δ := ε / 100) (by positivity)
  refine ⟨2 * c₀ * (16384 * K₀ * Cτ * 64 ^ (ε / 100)), 1,
    fun x hx N M Q E F S R a hs α β γ c c' hcf => ?_⟩
  have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF; have hS := hs.hS; have hR := hs.hR
  have hN := hs.hN; have hM := hs.hM
  have hx0 : 0 < x := by linarith
  obtain ⟨-, -, hQEFSR, -, -⟩ := coreScales_facts hx hε hs
  set H := dispH1 ε x M Q E F S R with hHdef
  have hH0 : 0 ≤ H := by rw [hHdef]; unfold dispH1; positivity
  set Y := K₀ * x ^ (ε / 3) * Real.sqrt N / ((E * F * (S * R)) ^ 2 * Q ^ 2) with hY
  have hY0 : 0 ≤ Y := by positivity
  set T := Cτ * 64 ^ (ε / 100) * (x ^ 4) ^ (ε / 100) with hT
  have hT0 : 0 ≤ T := by positivity
  have hHx : H ≤ 64 * x ^ 2 := by
    rw [hHdef]; unfold dispH1
    have h1 : x ^ (ε / 1000) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hx (show ε / 1000 ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    have hMp : 0 < M := by linarith
    rw [div_le_iff₀ hMp]
    have h2 : Q * E * F * S * R ≤ 2 * x := by
      have : Q * E * F * S * R = Q * (E * F) * (S * R) := by ring
      linarith
    have h3 : 0 ≤ Q * E * F * S * R := by positivity
    calc 32 * x ^ (ε / 1000) * Q * E * F * S * R = 32 * x ^ (ε / 1000) * (Q * E * F * S * R) := by
          ring
      _ ≤ 32 * x * (2 * x) := by gcongr
      _ = 64 * x ^ 2 * 1 := by ring
      _ ≤ 64 * x ^ 2 * M := by gcongr
  have hτah : ∀ h ∈ hRange H, ((a * h).natAbs.divisors.card : ℝ) ≤ T := by
    intro h hh
    obtain ⟨hhH, hh0⟩ := abs_le_of_mem_hRange hh hH0
    have hpos : 0 < (a * h).natAbs := Int.natAbs_pos.mpr (mul_ne_zero hs.ha₀ hh0)
    refine (hτ _ hpos).trans ?_
    rw [hT, mul_assoc Cτ, ← Real.mul_rpow (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hCτ.le
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul]
    have ha1 : |(a : ℝ)| ≤ x ^ 2 := by
      have := hs.ha.le
      have h2 : x ^ (1 + ε / 4) ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      rw [show x ^ (2 : ℝ) = x ^ 2 by norm_cast] at h2
      linarith
    calc |(a : ℝ)| * |(h : ℝ)| ≤ x ^ 2 * (64 * x ^ 2) :=
          mul_le_mul ha1 (hhH.trans hHx) (abs_nonneg _) (by positivity)
      _ = 64 * x ^ 4 := by ring
  refine (norm_dispE1_le_sum hcf N M Q E F S R H (fun n₁ h => Y * Real.sqrt (n₁.gcd (a * h).natAbs))
    (fun e he f hf s₁ hs₁ r₁ hr₁ s₂ hs₂ r₂ hr₂ n₁ hn₁ n₂ hn₂ h hh =>
      hterm x hx N M Q E F S R a hs e he f hf s₁ hs₁ r₁ hr₁ s₂ hs₂ r₂ hr₂ n₁ hn₁ n₂ hn₂ h hh)).trans ?_
  have hinner := sum_n_h_le hN hH0 hY0 a hs.ha₀ hT0 hτah
  set Z := (2 * N) * (2 * H) * (Y * (2 * N * T)) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hcE := card_dyadic_le_two hE; have hcF := card_dyadic_le_two hF
  have hcS := card_dyadic_le_two hS; have hcR := card_dyadic_le_two hR
  calc _ ≤ ∑ _e ∈ dyadic E, ∑ _f ∈ dyadic F,
        ∑ _s₁ ∈ dyadic S, ∑ _r₁ ∈ dyadic R, ∑ _s₂ ∈ dyadic S, ∑ _r₂ ∈ dyadic R, Z := by
        gcongr with e _ f _ s₁ _ r₁ _ s₂ _ r₂ _
    _ = ((dyadic E).card : ℝ) * (((dyadic F).card : ℝ) * (((dyadic S).card : ℝ) *
          (((dyadic R).card : ℝ) * (((dyadic S).card : ℝ) * (((dyadic R).card : ℝ) * Z))))) := by
        simp only [sum_const, nsmul_eq_mul]
    _ ≤ (2 * E) * ((2 * F) * ((2 * S) * ((2 * R) * ((2 * S) * ((2 * R) * Z))))) := by
        gcongr
    _ ≤ _ := by
        rw [hZ, hY, hT, hHdef]
        exact final_algebra hx hε hs hK₀ hCτ

end

end Goldbach1745928.V7.Lichtman
