import Goldbach1745928.V7.Spectral.LargeSieveSepB2

/-!
# L8a: cells with a general γ-weight (owner: spec3)

`cellBound` / `cellsBound` (LargeSieveSepB, SepB2) with the weight `1/γ` replaced by any
`ω` with `‖ω γ‖ ≤ W` on the block (copies of spec1's proofs).
-/

noncomputable section

open Finset AnalyticNumberTheory.LargeSieve Complex

namespace Goldbach1745928.V7.Spectral


/-- **One cell.** -/
theorem cellBoundW {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (A B : ℤ) (ℓ₁ ℓ₂ : ℕ) (N θ ε s : ℝ) (hN : 0 < N)
    (hθ : 0 ≤ θ) (hs : |s| ≤ 1)
    (hA1 : N ≤ (A : ℝ) + 1) (hA2 : (A : ℝ) + ℓ₁ ≤ 2 * N) (hAε : (ℓ₁ : ℝ) - 1 ≤ ε * N)
    (hB1 : N ≤ (B : ℝ) + 1) (hB2 : (B : ℝ) + ℓ₂ ≤ 2 * N) (hBε : (ℓ₂ : ℝ) - 1 ≤ ε * N)
    (α β : ℤ → ℂ) (ω : ℝ → ℂ) (W : ℝ) (hW : 0 ≤ W) (hω : ∀ γ ∈ C, ‖ω γ‖ ≤ W) :
    ‖∑ γ ∈ C, ω γ *
        ∑ m ∈ Finset.Icc (A + 1) (A + ℓ₁), ∑ n ∈ Finset.Icc (B + 1) (B + ℓ₂),
          α m * β n * kloostermanSum q σ σ m n γ * expW s θ m n γ‖ ≤
      Real.exp (2 * (16 * Real.pi * θ * N / G * ε)) * W *
        Real.sqrt (largeSieveBound ℓ₁ ((q : ℝ) / G ^ 2)) *
        Real.sqrt (largeSieveBound ℓ₂ ((q : ℝ) / G ^ 2)) * l2I A ℓ₁ α * l2I B ℓ₂ β := by
  have hR : 0 ≤ Real.exp (2 * (16 * Real.pi * θ * N / G * ε)) * W *
      Real.sqrt (largeSieveBound ℓ₁ ((q : ℝ) / G ^ 2)) *
      Real.sqrt (largeSieveBound ℓ₂ ((q : ℝ) / G ^ 2)) * l2I A ℓ₁ α * l2I B ℓ₂ β := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hW)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (l2I_nonneg _ _ _)) (l2I_nonneg _ _ _)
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
  have key := bilinKl_series hq hσ hll hdi C (fun γ hγ => (hC γ hγ).2) A B ℓ₁ ℓ₂ α β
    ω W hW hω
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

set_option maxHeartbeats 1000000 in
/-- All cell pairs for `e^{isΦ}`. -/
theorem cellsBoundW {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (M : ℤ) (L : ℕ) (N θ s : ℝ) (hN : 0 < N)
    (hθ : 0 ≤ θ) (hs : |s| ≤ 1) (hI1 : N ≤ (M : ℝ) + 1) (hI2 : (M : ℝ) + L ≤ 2 * N)
    (P ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hPℓ : L ≤ P * ℓ) (α β : ℤ → ℂ) (ω : ℝ → ℂ) (W : ℝ) (hW : 0 ≤ W) (hω : ∀ γ ∈ C, ‖ω γ‖ ≤ W) :
    ‖∑ γ ∈ C, ω γ *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          α m * β n * kloostermanSum q σ σ m n γ * expW s θ m n γ‖ ≤
      Real.exp (2 * (16 * Real.pi * θ * N / G * (((ℓ : ℝ) - 1) / N))) * W *
        largeSieveBound ℓ ((q : ℝ) / G ^ 2) * P * l2I M L α * l2I M L β := by
  set E := Real.exp (2 * (16 * Real.pi * θ * N / G * (((ℓ : ℝ) - 1) / N)))
  set Λ := largeSieveBound ℓ ((q : ℝ) / G ^ 2)
  set ε := ((ℓ : ℝ) - 1) / N
  set A : ℕ → ℤ := fun i => M + cellEnd ℓ L i
  set ln : ℕ → ℕ := fun i => cellEnd ℓ L (i + 1) - cellEnd ℓ L i
  set T : ℕ → ℕ → ℂ := fun i j => ∑ γ ∈ C, ω γ *
      ∑ m ∈ Finset.Icc (A i + 1) (A i + ln i), ∑ n ∈ Finset.Icc (A j + 1) (A j + ln j),
        α m * β n * kloostermanSum q σ σ m n γ * expW s θ m n γ
  have hsplit : ∑ γ ∈ C, ω γ *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          α m * β n * kloostermanSum q σ σ m n γ * expW s θ m n γ =
      ∑ i ∈ Finset.range P, ∑ j ∈ Finset.range P, T i j := by
    simp only [T]
    simp_rw [sum_cells2 _ M ℓ L P hPℓ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [hsplit]
  have hcell : ∀ i ∈ Finset.range P, ∀ j ∈ Finset.range P,
      ‖T i j‖ ≤ E * W * Λ * (l2I (A i) (ln i) α * l2I (A j) (ln j) β) := by
    intro i _ j _
    have hmi := cellEnd_mono ℓ L i
    have hmj := cellEnd_mono ℓ L j
    have hLi : cellEnd ℓ L (i + 1) ≤ L := min_le_right _ _
    have hLj : cellEnd ℓ L (j + 1) ≤ L := min_le_right _ _
    have hli : ln i ≤ ℓ := by
      have : (i + 1) * ℓ = i * ℓ + ℓ := by ring
      simp only [ln, cellEnd]; rw [this]; omega
    have hlj : ln j ≤ ℓ := by
      have : (j + 1) * ℓ = j * ℓ + ℓ := by ring
      simp only [ln, cellEnd]; rw [this]; omega
    have eAi : (A i : ℝ) + ln i = M + cellEnd ℓ L (i + 1) := by
      simp only [A, ln]; push_cast [Nat.cast_sub hmi]; ring
    have eAj : (A j : ℝ) + ln j = M + cellEnd ℓ L (j + 1) := by
      simp only [A, ln]; push_cast [Nat.cast_sub hmj]; ring
    have hLr : ∀ k, (cellEnd ℓ L k : ℝ) ≤ L := fun k => by
      exact_mod_cast (min_le_right _ _ : cellEnd ℓ L k ≤ L)
    have hεN : ((ℓ : ℝ) - 1) = ε * N := by simp only [ε]; field_simp
    have hlir : (ln i : ℝ) ≤ ℓ := by exact_mod_cast hli
    have hljr : (ln j : ℝ) ≤ ℓ := by exact_mod_cast hlj
    have h := cellBoundW hq hσ hll hdi C hG hC (A i) (A j) (ln i) (ln j) N θ ε s hN hθ hs
      (by simp only [A]; push_cast; have := (Nat.cast_nonneg (cellEnd ℓ L i) : (0:ℝ) ≤ _); linarith)
      (by rw [eAi]; have := hLr (i + 1); linarith)
      (by linarith)
      (by simp only [A]; push_cast; have := (Nat.cast_nonneg (cellEnd ℓ L j) : (0:ℝ) ≤ _); linarith)
      (by rw [eAj]; have := hLr (j + 1); linarith)
      (by linarith) α β ω W hW hω
    refine h.trans ?_
    have h1 : Real.sqrt (largeSieveBound (ln i) ((q : ℝ) / G ^ 2)) *
        Real.sqrt (largeSieveBound (ln j) ((q : ℝ) / G ^ 2)) ≤ Λ := by
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
      have hδ : (0 : ℝ) < (q : ℝ) / G ^ 2 := by positivity
      calc _ ≤ Real.sqrt Λ * Real.sqrt Λ := by
            gcongr
            · exact largeSieveBound_mono hli _
            · exact largeSieveBound_mono hlj _
        _ = Λ := Real.mul_self_sqrt (largeSieveBound_nonneg ℓ hδ)
    have := l2I_nonneg (A i) (ln i) α
    have := l2I_nonneg (A j) (ln j) β
    have hE : 0 ≤ E * W := mul_nonneg (Real.exp_pos _).le hW
    calc E * W * Real.sqrt (largeSieveBound (ln i) ((q : ℝ) / G ^ 2)) *
          Real.sqrt (largeSieveBound (ln j) ((q : ℝ) / G ^ 2)) * l2I (A i) (ln i) α *
          l2I (A j) (ln j) β
        = E * W * (Real.sqrt (largeSieveBound (ln i) ((q : ℝ) / G ^ 2)) *
          Real.sqrt (largeSieveBound (ln j) ((q : ℝ) / G ^ 2))) *
          (l2I (A i) (ln i) α * l2I (A j) (ln j) β) := by ring
      _ ≤ _ := by gcongr
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => hcell i hi j hj))).trans ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hA := sum_l2_cells M ℓ L P hPℓ α
  have hB := sum_l2_cells M ℓ L P hPℓ β
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hδ : (0 : ℝ) < (q : ℝ) / G ^ 2 := by positivity
  have hΛ : 0 ≤ Λ := largeSieveBound_nonneg ℓ hδ
  have hK : 0 ≤ E * W * Λ := mul_nonneg (mul_nonneg (Real.exp_pos _).le hW) hΛ
  have h0 : 0 ≤ ∑ i ∈ Finset.range P, l2I (A i) (ln i) α :=
    Finset.sum_nonneg fun i _ => l2I_nonneg _ _ _
  have h0' : 0 ≤ ∑ i ∈ Finset.range P, l2I (A i) (ln i) β :=
    Finset.sum_nonneg fun i _ => l2I_nonneg _ _ _
  have hP : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc E * W * Λ * ((∑ i ∈ Finset.range P, l2I (A i) (ln i) α) *
        ∑ i ∈ Finset.range P, l2I (A i) (ln i) β)
      ≤ E * W * Λ * ((Real.sqrt P * l2I M L α) * (Real.sqrt P * l2I M L β)) := by
        have := l2I_nonneg M L α
        have := Real.sqrt_nonneg (P : ℝ)
        gcongr
    _ = E * W * Λ * P * l2I M L α * l2I M L β := by
        conv_rhs => rw [← hP]
        ring


end Goldbach1745928.V7.Spectral
