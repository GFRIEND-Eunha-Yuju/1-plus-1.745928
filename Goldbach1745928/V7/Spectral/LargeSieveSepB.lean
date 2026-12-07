import Goldbach1745928.V7.Spectral.LargeSieveSepA

/-!
# One cell of the large-argument γ-blocks (owner: spec1)

On a cell `m ∈ (A, A+ℓ₁]`, `n ∈ (B, B+ℓ₂]` with reference points `m₀ = A+ℓ₁`, `n₀ = B+ℓ₂`,
`a = √(m/m₀)`, `b = √(n/n₀)`, `Φ₀(γ) = 4πθ√(m₀n₀)/γ`:
`e^{isΦ} = e^{isΦ₀} · e^{isΦ₀(a−1)b} · e^{isΦ₀(b−1)}`, a double power series whose pieces
separate `m`, `n`, `γ` with total cost `e^{2Yε}` (`|a−1|, |b−1| ≤ ε`, `|Φ₀| ≤ Y = 16πθN/G`).
-/

noncomputable section

open Finset AnalyticNumberTheory.LargeSieve Complex

namespace Goldbach1745928.V7.Spectral

/-- The weight `e^{i s 4π√|mn| θ/γ}`. -/
def expW (s θ : ℝ) (m n : ℤ) (γ : ℝ) : ℂ :=
  Complex.exp (I * ((s * (4 * Real.pi * Real.sqrt |(m : ℝ) * n| / γ * θ) : ℝ) : ℂ))

lemma cexp_hasSum (z : ℂ) : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
  have := NormedSpace.expSeries_div_hasSum_exp z
  rw [← Complex.exp_eq_exp_ℂ] at this
  exact this

lemma rexp_hasSum (x : ℝ) : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  have := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at this
  exact this

lemma cexp_norm_summable (z : ℂ) : Summable (fun n : ℕ => ‖z ^ n / (n.factorial : ℂ)‖) :=
  (Real.summable_pow_div_factorial ‖z‖).congr fun n => by
    rw [norm_div, norm_pow, Complex.norm_natCast]

lemma rexp_norm_summable (x : ℝ) : Summable (fun n : ℕ => ‖x ^ n / (n.factorial : ℝ)‖) :=
  (Real.summable_pow_div_factorial ‖x‖).congr fun n => by
    rw [norm_div, norm_pow, Real.norm_natCast]

lemma cexp_mul_hasSum (z₁ z₂ : ℂ) :
    HasSum (fun p : ℕ × ℕ => z₁ ^ p.1 / (p.1.factorial : ℂ) * (z₂ ^ p.2 / (p.2.factorial : ℂ)))
      (Complex.exp z₁ * Complex.exp z₂) := by
  have hs : Summable (fun p : ℕ × ℕ =>
      z₁ ^ p.1 / (p.1.factorial : ℂ) * (z₂ ^ p.2 / (p.2.factorial : ℂ))) :=
    summable_mul_of_summable_norm (f := fun n : ℕ => z₁ ^ n / (n.factorial : ℂ))
      (g := fun n : ℕ => z₂ ^ n / (n.factorial : ℂ)) (cexp_norm_summable z₁)
      (cexp_norm_summable z₂)
  exact HasSum.mul (f := fun n : ℕ => z₁ ^ n / (n.factorial : ℂ))
    (g := fun n : ℕ => z₂ ^ n / (n.factorial : ℂ)) (cexp_hasSum z₁) (cexp_hasSum z₂) hs

lemma rexp_mul_hasSum (x : ℝ) :
    HasSum (fun p : ℕ × ℕ => x ^ p.1 / (p.1.factorial : ℝ) * (x ^ p.2 / (p.2.factorial : ℝ)))
      (Real.exp (2 * x)) := by
  have hs : Summable (fun p : ℕ × ℕ =>
      x ^ p.1 / (p.1.factorial : ℝ) * (x ^ p.2 / (p.2.factorial : ℝ))) :=
    summable_mul_of_summable_norm (f := fun n : ℕ => x ^ n / (n.factorial : ℝ))
      (g := fun n : ℕ => x ^ n / (n.factorial : ℝ)) (rexp_norm_summable x)
      (rexp_norm_summable x)
  have := HasSum.mul (f := fun n : ℕ => x ^ n / (n.factorial : ℝ))
    (g := fun n : ℕ => x ^ n / (n.factorial : ℝ)) (rexp_hasSum x) (rexp_hasSum x) hs
  rwa [← Real.exp_add, ← two_mul] at this

lemma mul_div_of_imp {Y Z : ℂ} (h : Y = 0 → Z = 0) : Y * (Z / Y) = Z := by
  by_cases hY : Y = 0
  · rw [hY, h hY]; simp
  · field_simp

lemma ring_term (Y Z ε x y b : ℂ) (k l : ℕ) :
    (Y * Z * (ε * x) * b) ^ k / (k.factorial : ℂ) * ((Y * Z * (ε * y)) ^ l / (l.factorial : ℂ)) =
      (Y * ε) ^ k / (k.factorial : ℂ) * ((Y * ε) ^ l / (l.factorial : ℂ)) * x ^ k *
        (b ^ k * y ^ l) * Z ^ (k + l) := by
  ring

/-- `0 ≤ 1 − √(m/m₀) ≤ ε` for `m₀ − (ℓ−1) ≤ m ≤ m₀`, `N ≤ m₀`, `ℓ − 1 ≤ εN`. -/
lemma sqrt_ratio_bounds {m m₀ N ε ℓ : ℝ} (hN : 0 < N) (hm0 : N ≤ m₀) (hm : 0 ≤ m)
    (hmm : m ≤ m₀) (hml : m₀ - (ℓ - 1) ≤ m) (hε : ℓ - 1 ≤ ε * N) :
    0 ≤ Real.sqrt (m / m₀) ∧ Real.sqrt (m / m₀) ≤ 1 ∧ |Real.sqrt (m / m₀) - 1| ≤ ε := by
  have hm0p : 0 < m₀ := lt_of_lt_of_le hN hm0
  set x := m / m₀ with hx
  have hx0 : 0 ≤ x := div_nonneg hm hm0p.le
  have hx1 : x ≤ 1 := (div_le_one hm0p).mpr hmm
  have hs1 : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx1
  have hsx : x ≤ Real.sqrt x := by
    have h := Real.mul_self_sqrt hx0
    have h0 := Real.sqrt_nonneg x
    nlinarith
  have h1x : 1 - x ≤ ε := by
    rw [hx, one_sub_div hm0p.ne', div_le_iff₀ hm0p]
    have : 0 ≤ ε := by
      by_contra h
      push Not at h
      nlinarith
    nlinarith
  refine ⟨Real.sqrt_nonneg _, hs1, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

lemma rmul_div_of_imp {Y Z : ℝ} (h : Y = 0 → Z = 0) : Y * (Z / Y) = Z := by
  by_cases hY : Y = 0
  · rw [hY, h hY]; simp
  · field_simp

/-- The phase identity `Φ₀ a b = 4π√|mn|θ/γ`. -/
lemma phase_eq {m n m₀ n₀ θ γ : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hm₀ : 0 < m₀) (hn₀ : 0 < n₀) :
    4 * Real.pi * θ * Real.sqrt (m₀ * n₀) / γ * (Real.sqrt (m / m₀) * Real.sqrt (n / n₀)) =
      4 * Real.pi * Real.sqrt |m * n| / γ * θ := by
  have e : Real.sqrt (m₀ * n₀) * (Real.sqrt (m / m₀) * Real.sqrt (n / n₀)) =
      Real.sqrt |m * n| := by
    rw [← Real.sqrt_mul (div_nonneg hm hm₀.le), ← Real.sqrt_mul (by positivity),
      abs_of_nonneg (mul_nonneg hm hn)]
    congr 1
    field_simp
  calc 4 * Real.pi * θ * Real.sqrt (m₀ * n₀) / γ * (Real.sqrt (m / m₀) * Real.sqrt (n / n₀))
      = 4 * Real.pi * θ * (Real.sqrt (m₀ * n₀) * (Real.sqrt (m / m₀) * Real.sqrt (n / n₀))) / γ :=
        by ring
    _ = _ := by rw [e]; ring

/-- **One cell.** -/
theorem cellBound {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (A B : ℤ) (ℓ₁ ℓ₂ : ℕ) (N θ ε s : ℝ) (hN : 0 < N)
    (hθ : 0 ≤ θ) (hs : |s| ≤ 1)
    (hA1 : N ≤ (A : ℝ) + 1) (hA2 : (A : ℝ) + ℓ₁ ≤ 2 * N) (hAε : (ℓ₁ : ℝ) - 1 ≤ ε * N)
    (hB1 : N ≤ (B : ℝ) + 1) (hB2 : (B : ℝ) + ℓ₂ ≤ 2 * N) (hBε : (ℓ₂ : ℝ) - 1 ≤ ε * N)
    (α β : ℤ → ℂ) :
    ‖∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (A + 1) (A + ℓ₁), ∑ n ∈ Finset.Icc (B + 1) (B + ℓ₂),
          α m * β n * kloostermanSum q σ σ m n γ * expW s θ m n γ‖ ≤
      Real.exp (2 * (16 * Real.pi * θ * N / G * ε)) * (2 / G) *
        Real.sqrt (largeSieveBound ℓ₁ ((q : ℝ) / G ^ 2)) *
        Real.sqrt (largeSieveBound ℓ₂ ((q : ℝ) / G ^ 2)) * l2I A ℓ₁ α * l2I B ℓ₂ β := by
  have hR : 0 ≤ Real.exp (2 * (16 * Real.pi * θ * N / G * ε)) * (2 / G) *
      Real.sqrt (largeSieveBound ℓ₁ ((q : ℝ) / G ^ 2)) *
      Real.sqrt (largeSieveBound ℓ₂ ((q : ℝ) / G ^ 2)) * l2I A ℓ₁ α * l2I B ℓ₂ β := by
    have := l2I_nonneg A ℓ₁ α
    have := l2I_nonneg B ℓ₂ β
    positivity
  rcases Nat.eq_zero_or_pos ℓ₁ with h0 | hℓ₁
  · subst h0; simpa using hR
  rcases Nat.eq_zero_or_pos ℓ₂ with h0 | hℓ₂
  · subst h0; simpa using hR
  have hε : 0 ≤ ε := by
    have : (0 : ℝ) ≤ ℓ₁ - 1 := by
      have : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast hℓ₁
      linarith
    by_contra h
    push Not at h
    nlinarith
  set m₀ : ℝ := (A : ℝ) + ℓ₁ with hm₀
  set n₀ : ℝ := (B : ℝ) + ℓ₂ with hn₀
  have hℓ₁r : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast hℓ₁
  have hℓ₂r : (1 : ℝ) ≤ ℓ₂ := by exact_mod_cast hℓ₂
  have hm₀N : N ≤ m₀ := by linarith
  have hn₀N : N ≤ n₀ := by linarith
  have hm₀p : 0 < m₀ := by linarith
  have hn₀p : 0 < n₀ := by linarith
  set Y := 16 * Real.pi * θ * N / G with hY
  set Φ₀ : ℝ → ℝ := fun γ => 4 * Real.pi * θ * Real.sqrt (m₀ * n₀) / γ with hΦ₀
  set a : ℤ → ℝ := fun m => Real.sqrt ((m : ℝ) / m₀) with ha
  set b : ℤ → ℝ := fun n => Real.sqrt ((n : ℝ) / n₀) with hb
  -- bounds on the cell
  have hab : ∀ m ∈ Finset.Icc (A + 1) (A + ℓ₁), 0 ≤ (m : ℝ) ∧
      0 ≤ a m ∧ a m ≤ 1 ∧ |a m - 1| ≤ ε := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have h1 : (A : ℝ) + 1 ≤ m := by exact_mod_cast hm.1
    have h2 : (m : ℝ) ≤ A + ℓ₁ := by exact_mod_cast hm.2
    have hm0 : 0 ≤ (m : ℝ) := by linarith
    exact ⟨hm0, sqrt_ratio_bounds hN hm₀N hm0 h2 (by rw [hm₀]; linarith) hAε⟩
  have hbb : ∀ n ∈ Finset.Icc (B + 1) (B + ℓ₂), 0 ≤ (n : ℝ) ∧
      0 ≤ b n ∧ b n ≤ 1 ∧ |b n - 1| ≤ ε := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have h1 : (B : ℝ) + 1 ≤ n := by exact_mod_cast hn.1
    have h2 : (n : ℝ) ≤ B + ℓ₂ := by exact_mod_cast hn.2
    have hn0 : 0 ≤ (n : ℝ) := by linarith
    exact ⟨hn0, sqrt_ratio_bounds hN hn₀N hn0 h2 (by rw [hn₀]; linarith) hBε⟩
  have hsq : Real.sqrt (m₀ * n₀) ≤ 2 * N := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hΦ : ∀ γ ∈ C, 0 ≤ Φ₀ γ ∧ Φ₀ γ ≤ Y := by
    intro γ hγ
    obtain ⟨h1, -⟩ := hC γ hγ
    have hγ0 : 0 < γ := by linarith
    refine ⟨by simp only [hΦ₀]; positivity, ?_⟩
    simp only [hΦ₀, hY]
    rw [div_le_div_iff₀ hγ0 hG]
    have h4 : 0 ≤ 4 * Real.pi * θ := by positivity
    have : 4 * Real.pi * θ * Real.sqrt (m₀ * n₀) * G ≤ 4 * Real.pi * θ * (2 * N) * (2 * γ) := by
      gcongr; linarith
    nlinarith
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hYz : Y = 0 → θ = 0 := by
    intro h
    rw [hY, div_eq_zero_iff] at h
    rcases h with h | h
    · have : (0 : ℝ) < 16 * Real.pi := by positivity
      rcases mul_eq_zero.mp h with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · linarith
        · exact h''
      · linarith
    · linarith
  set c : ℕ × ℕ → ℝ := fun p => (Y * ε) ^ p.1 / (p.1.factorial : ℝ) *
    ((Y * ε) ^ p.2 / (p.2.factorial : ℝ)) with hc
  have hcs := rexp_mul_hasSum (Y * ε)
  have hW : (0 : ℝ) ≤ 2 / G := by positivity
  have key := bilinKl_series hq hσ hll hdi C (fun γ hγ => (hC γ hγ).2) A B ℓ₁ ℓ₂ α β
    (fun γ => (((1 : ℝ) / γ : ℝ) : ℂ)) (2 / G) hW
    (fun γ hγ => by
      obtain ⟨h1, -⟩ := hC γ hγ
      have hγ0 : 0 < γ := by linarith
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ hγ0 hG]
      linarith)
    c (fun p => by simp only [hc]; positivity) hcs.summable
    (fun p m => ((((a m - 1) / ε) ^ p.1 : ℝ) : ℂ))
    (fun p n => (((b n) ^ p.1 * ((b n - 1) / ε) ^ p.2 : ℝ) : ℂ))
    (fun p γ => (I * ((s * Φ₀ γ / Y : ℝ) : ℂ)) ^ (p.1 + p.2) *
      Complex.exp (I * ((s * Φ₀ γ : ℝ) : ℂ)))
    (fun p m hm => by
      obtain ⟨-, -, -, h3⟩ := hab m hm
      rw [Complex.norm_real, Real.norm_eq_abs, abs_pow]
      refine pow_le_one₀ (abs_nonneg _) ?_
      rw [abs_div, abs_of_nonneg hε]
      rcases eq_or_lt_of_le hε with he | he
      · rw [← he]; simp
      · exact (div_le_one he).mpr h3)
    (fun p n hn => by
      obtain ⟨-, h1, h2, h3⟩ := hbb n hn
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
      have e1 : |b n| ^ p.1 ≤ 1 := pow_le_one₀ (abs_nonneg _) (by rw [abs_of_nonneg h1]; exact h2)
      have e2 : |(b n - 1) / ε| ^ p.2 ≤ 1 := by
        refine pow_le_one₀ (abs_nonneg _) ?_
        rw [abs_div, abs_of_nonneg hε]
        rcases eq_or_lt_of_le hε with he | he
        · rw [← he]; simp
        · exact (div_le_one he).mpr h3
      have := abs_nonneg (b n)
      calc |b n| ^ p.1 * |(b n - 1) / ε| ^ p.2 ≤ 1 * 1 := by gcongr
        _ = 1 := by ring)
    (fun p γ hγ => by
      obtain ⟨h1, h2⟩ := hΦ γ hγ
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_exp_I_mul_ofReal, mul_one, Real.norm_eq_abs]
      refine pow_le_one₀ (abs_nonneg _) ?_
      rw [abs_div, abs_mul, abs_of_nonneg h1, abs_of_nonneg hY0]
      rcases eq_or_lt_of_le hY0 with he | he
      · rw [← he]; simp
      · rw [div_le_one he]
        calc |s| * Φ₀ γ ≤ 1 * Y := by gcongr
          _ = Y := one_mul _)
    (expW s θ)
    (fun γ hγ m hm n hn => by
      obtain ⟨hm0, ha0, -, ha1⟩ := hab m hm
      obtain ⟨hn0, hb0, -, hb1⟩ := hbb n hn
      obtain ⟨hΦ0, -⟩ := hΦ γ hγ
      -- real factorizations
      have e1 : Y * (s * Φ₀ γ / Y) = s * Φ₀ γ := rmul_div_of_imp fun h => by
        simp only [hΦ₀, hYz h]; ring
      have e2 : ε * ((a m - 1) / ε) = a m - 1 := rmul_div_of_imp fun h => by
        rw [h] at ha1; exact abs_nonpos_iff.mp ha1
      have e3 : ε * ((b n - 1) / ε) = b n - 1 := rmul_div_of_imp fun h => by
        rw [h] at hb1; exact abs_nonpos_iff.mp hb1
      set z₁ : ℂ := I * ((s * Φ₀ γ : ℝ) : ℂ) * (((a m - 1) * b n : ℝ) : ℂ)
      set z₂ : ℂ := I * ((s * Φ₀ γ : ℝ) : ℂ) * ((b n - 1 : ℝ) : ℂ)
      set e₀ : ℂ := Complex.exp (I * ((s * Φ₀ γ : ℝ) : ℂ))
      have H := (cexp_mul_hasSum z₁ z₂).mul_right e₀
      have htot : Complex.exp z₁ * Complex.exp z₂ * e₀ = expW s θ m n γ := by
        simp only [e₀, expW, ← Complex.exp_add]
        congr 1
        have hph := phase_eq (θ := θ) (γ := γ) hm0 hn0 hm₀p hn₀p
        have : s * Φ₀ γ * ((a m - 1) * b n) + s * Φ₀ γ * (b n - 1) + s * Φ₀ γ =
            s * (4 * Real.pi * Real.sqrt |(m : ℝ) * n| / γ * θ) := by
          rw [← hph]; simp only [hΦ₀, ha, hb]; ring
        simp only [z₁, z₂]
        rw [← this]; push_cast; ring
      rw [← htot]
      refine H.congr_fun fun p => ?_
      have hz₁ : z₁ = (Y : ℂ) * (I * ((s * Φ₀ γ / Y : ℝ) : ℂ)) *
          ((ε : ℂ) * (((a m - 1) / ε : ℝ) : ℂ)) * ((b n : ℝ) : ℂ) := by
        have h1 : (Y : ℂ) * ((s * Φ₀ γ / Y : ℝ) : ℂ) = ((s * Φ₀ γ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, e1]
        have h2 : (ε : ℂ) * (((a m - 1) / ε : ℝ) : ℂ) = ((a m - 1 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, e2]
        calc z₁ = I * ((Y : ℂ) * ((s * Φ₀ γ / Y : ℝ) : ℂ)) *
              ((ε : ℂ) * (((a m - 1) / ε : ℝ) : ℂ) * ((b n : ℝ) : ℂ)) := by
              rw [h1, h2]; simp only [z₁]; push_cast; ring
          _ = _ := by ring
      have hz₂ : z₂ = (Y : ℂ) * (I * ((s * Φ₀ γ / Y : ℝ) : ℂ)) *
          ((ε : ℂ) * (((b n - 1) / ε : ℝ) : ℂ)) := by
        have h1 : (Y : ℂ) * ((s * Φ₀ γ / Y : ℝ) : ℂ) = ((s * Φ₀ γ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, e1]
        have h3 : (ε : ℂ) * (((b n - 1) / ε : ℝ) : ℂ) = ((b n - 1 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, e3]
        calc z₂ = I * ((Y : ℂ) * ((s * Φ₀ γ / Y : ℝ) : ℂ)) *
              ((ε : ℂ) * (((b n - 1) / ε : ℝ) : ℂ)) := by
              rw [h1, h3]
          _ = _ := by ring
      show _ = z₁ ^ p.1 / (p.1.factorial : ℂ) * (z₂ ^ p.2 / (p.2.factorial : ℂ)) * e₀
      rw [hz₁, hz₂, ring_term]
      simp only [hc, e₀]
      push_cast
      ring)
  refine key.trans (le_of_eq ?_)
  rw [hcs.tsum_eq]

end Goldbach1745928.V7.Spectral
