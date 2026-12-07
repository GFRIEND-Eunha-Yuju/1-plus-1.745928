import Goldbach1745928.V7.Lichtman.DispersionL46Cells

/-!
# Lemma 4.6, auxiliary facts: prime-factor counts of rough numbers, vanishing cases of `E₃`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem rough_mul {z : ℝ} {m n : ℕ} (hm : AllPrimeFactorsGt z m) (hn : AllPrimeFactorsGt z n) :
    AllPrimeFactorsGt z (m * n) := by
  intro p hp hpd
  rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
  · exact hm p hp h
  · exact hn p hp h

/-- A `z`-rough `n ≥ 1` has at most `log n / log z` distinct prime factors. -/
theorem card_primeFactors_mul_log_le {z : ℝ} {n : ℕ} (hz : 1 < z) (hn : 0 < n)
    (hr : AllPrimeFactorsGt z n) :
    (n.primeFactors.card : ℝ) * Real.log z ≤ Real.log n := by
  have hz0 : 0 < z := by linarith
  have h1 : z ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, (p : ℝ) := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => hz0.le) (fun p hp => ?_)
    exact (hr p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).le
  have h2 : (∏ p ∈ n.primeFactors, (p : ℝ)) ≤ n := by
    have := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    have e : ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
      push_cast; rfl
    rw [← e]; exact_mod_cast this
  have h3 := h1.trans h2
  have := Real.log_le_log (by positivity) h3
  rwa [Real.log_pow] at this

theorem hRange_empty_of_lt_one {H : ℝ} (hH : H < 1) : hRange H = ∅ := by
  unfold hRange
  have : ⌊H⌋₊ = 0 := Nat.floor_eq_zero.mpr hH
  rw [this]
  ext h; simp

theorem dispE3_eq_zero_of_H (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (e f : ℕ)
    (N M Q S R H Cl x : ℝ) (hH : H < 1) : dispE3 α c c' a e f N M Q S R H Cl x = 0 := by
  unfold dispE3
  rw [hRange_empty_of_lt_one hH]
  simp

theorem dispE3_eq_zero_of_coef (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (e f : ℕ)
    (N M Q S R H Cl x : ℝ) (h : ∀ s₁ r₁ s₂ r₂, c e s₁ * c' f r₁ * c e s₂ * c' f r₂ = 0) :
    dispE3 α c c' a e f N M Q S R H Cl x = 0 := by
  unfold dispE3
  refine Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun s₁ _ =>
    Finset.sum_eq_zero (fun r₁ _ => Finset.sum_eq_zero (fun s₂ _ =>
    Finset.sum_eq_zero (fun r₂ _ => ?_)))))
  split_ifs
  · rw [h s₁ r₁ s₂ r₂]; simp
  · rfl

/-- `(log log x)³ ≤ 2 (log x)^{1/5}` eventually. -/
theorem eventually_loglog_cube_le :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log (Real.log x) ^ 3 ≤ 2 * Real.log x ^ (1 / 5 : ℝ) := by
  have h1 : (fun u : ℝ => Real.log u ^ 3) =o[Filter.atTop] (fun u : ℝ => u ^ (1 / 5 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop 3 (by norm_num) |>.congr_left (fun u => by norm_num)
  have h2 := Real.tendsto_log_atTop.eventually (h1.bound (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h2, Filter.eventually_ge_atTop (Real.exp 1)] with x hx hx1
  have hl : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx1
  have hp : 0 ≤ Real.log x ^ (1 / 5 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp, one_mul] at hx
  linarith [le_abs_self (Real.log (Real.log x) ^ 3)]

theorem norm_w46_le {α : ℕ → ℝ} {c c' : ℕ → ℕ → ℝ} (a : ℤ) (e f : ℕ) {N Q S R Cl x : ℝ}
    (𝒩 : Set (ℕ × ℕ)) (hα : ∀ n, |α n| ≤ 1) (hc : ∀ e s, |c e s| ≤ 1)
    (hc' : ∀ f r, |c' f r| ≤ 1) (hS : 0 < S) (o : O6) :
    ‖w46 α c c' a e f N Q S R Cl x 𝒩 o‖ ≤
      1 / (((o.1 * o.2.1 * o.2.2.1 * o.2.2.2.1 : ℕ) : ℝ) * S) := by
  unfold w46
  split_ifs
  · have hden : ‖((o.1 * o.2.1 * o.2.2.1 * o.2.2.2.1 : ℕ) : ℂ) * (S : ℂ)‖ =
        ((o.1 * o.2.1 * o.2.2.1 * o.2.2.2.1 : ℕ) : ℝ) * S := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS]
    rw [norm_div, hden, Complex.norm_real, Real.norm_eq_abs]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have := hc' f o.2.1; have := hc e o.2.2.2.1; have := hc' f o.2.2.1
    have := hα o.2.2.2.2.1; have := hα o.2.2.2.2.2
    have h1 : |c' f o.2.1| * |c e o.2.2.2.1| ≤ 1 := by
      nlinarith [abs_nonneg (c' f o.2.1), abs_nonneg (c e o.2.2.2.1)]
    have h2 : |c' f o.2.1| * |c e o.2.2.2.1| * |c' f o.2.2.1| ≤ 1 := by
      nlinarith [abs_nonneg (c' f o.2.2.1), abs_nonneg (c' f o.2.1), abs_nonneg (c e o.2.2.2.1)]
    have h3 : |c' f o.2.1| * |c e o.2.2.2.1| * |c' f o.2.2.1| * |α o.2.2.2.2.1| ≤ 1 := by
      nlinarith [abs_nonneg (α o.2.2.2.2.1), mul_nonneg (mul_nonneg (abs_nonneg (c' f o.2.1))
        (abs_nonneg (c e o.2.2.2.1))) (abs_nonneg (c' f o.2.2.1))]
    nlinarith [abs_nonneg (α o.2.2.2.2.2), mul_nonneg (mul_nonneg (mul_nonneg
      (abs_nonneg (c' f o.2.1)) (abs_nonneg (c e o.2.2.2.1))) (abs_nonneg (c' f o.2.2.1)))
      (abs_nonneg (α o.2.2.2.2.1))]
  · simp; positivity

theorem w46_support {α : ℕ → ℝ} {c c' : ℕ → ℕ → ℝ} {a : ℤ} {e f : ℕ} {N Q S R Cl x : ℝ}
    {𝒩 : Set (ℕ × ℕ)} (o : O6) (h : w46 α c c' a e f N Q S R Cl x 𝒩 o ≠ 0) :
    outerO a (e * f) N (4 * R * S) Cl x 𝒩 o := by
  unfold w46 at h
  split_ifs at h with h'
  · exact h'.1
  · exact absurd rfl h

theorem norm_l46_le {c : ℕ → ℕ → ℝ} (e : ℕ) {S : ℝ} (hc : ∀ e s, |c e s| ≤ 1) (hS : 0 < S)
    (s : ℕ) : ‖l46 c e S s‖ ≤ 1 := by
  unfold l46
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hS,
      abs_of_pos (hS.trans h), div_le_one (hS.trans h)]
    calc |c e s| * S ≤ 1 * S := by gcongr; exact hc e s
      _ ≤ s := by linarith
  · simp

/-- `κ_o = M/D_o`, `D_o = qd·r₁·s₂r₂`. -/
def kap46 (e f : ℕ) (M : ℝ) (o : O6) : ℝ :=
  M / ((o.1 * (e * f) * o.2.1 * (o.2.2.2.1 * o.2.2.1) : ℕ) : ℝ)

/-- `β_o = a/(Mn₁)`. -/
def bet46 (a : ℤ) (M : ℝ) (o : O6) : ℝ := (a : ℝ) / (M * o.2.2.2.2.1)

theorem W46_eq (a : ℤ) (e f : ℕ) {M : ℝ} (hM : M ≠ 0) (o : O6) (s : ℕ) (σ : ℤ) (k : ℕ) :
    W46 a e f M o s (σ * k) = wPhase ((σ : ℝ) * kap46 e f M o) (bet46 a M o) s k := by
  unfold W46 wPhase kap46 bet46
  set D : ℝ := ((o.1 * (e * f) * o.2.1 * (o.2.2.2.1 * o.2.2.1) : ℕ) : ℝ)
  have hP : ((o.1 * (e * f) * (s * o.2.1) * (o.2.2.2.1 * o.2.2.1) : ℕ) : ℝ) = D * s := by
    simp only [D]; push_cast; ring
  rw [hP]
  congr 1
  · congr 1
    rcases eq_or_ne D 0 with hD | hD
    · simp [hD]
    rcases eq_or_ne (s : ℝ) 0 with hs | hs
    · simp [hs]
    push_cast; field_simp
  · congr 1
    rcases eq_or_ne D 0 with hD | hD
    · simp [hD]
    rcases eq_or_ne (s : ℝ) 0 with hs | hs
    · simp [hs]
    rcases eq_or_ne (o.2.2.2.2.1 : ℝ) 0 with hn | hn
    · simp [hn]
    push_cast; field_simp

end

end Goldbach1745928.V7.Lichtman
