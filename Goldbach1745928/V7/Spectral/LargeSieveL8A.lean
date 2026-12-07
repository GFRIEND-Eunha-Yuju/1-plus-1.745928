import Goldbach1745928.V7.Spectral.LargeSieveSepA

/-!
# L8a: far γ-blocks for the difference kernel `cos(θx) − cos x`

For `γ ∈ [G/2, G]`, `m, n ∈ [0, 2N]`, `θ ≥ 1` and `16πθN ≤ G`:
`cos(θx) − cos x = ∑_j (−1)^{j+1} (θ^{2j+2} − 1) x^{2j+2}/(2j+2)!` separates `m, n, γ` with
total cost `≤ 2(θ−1) Y_θ Y_1`, `Y_θ = 16πθN/G`.
-/

noncomputable section

open Finset AnalyticNumberTheory.LargeSieve

namespace Goldbach1745928.V7.Spectral

lemma pow_sub_one_le_mul {θ : ℝ} (hθ : 1 ≤ θ) (n : ℕ) :
    θ ^ (n + 1) - 1 ≤ (θ - 1) * ((n + 1) * θ ^ n) := by
  have h := geom_sum_mul θ (n + 1)
  have hs : ∑ i ∈ Finset.range (n + 1), θ ^ i ≤ (n + 1) * θ ^ n := by
    have := Finset.sum_le_card_nsmul (Finset.range (n + 1)) (fun i => θ ^ i) (θ ^ n)
      (fun i hi => pow_le_pow_right₀ hθ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    simpa [nsmul_eq_mul] using this
  rw [← h, mul_comm]
  exact mul_le_mul_of_nonneg_left hs (by linarith)

lemma factorial_odd_ge (j : ℕ) : (2 : ℝ) ^ j ≤ ((2 * j + 1).factorial : ℝ) := by
  have h := Nat.two_pow_mul_factorial_le_factorial_two_mul j
  have h1 : 1 ≤ j.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (2 * j).factorial ≤ (2 * j + 1).factorial := Nat.factorial_le (by omega)
  have : 2 ^ j ≤ (2 * j + 1).factorial := le_trans (Nat.le_mul_of_pos_right _ h1) (h.trans h2)
  exact_mod_cast this

lemma coefD_le {θ Y : ℝ} (hθ : 1 ≤ θ) (hY0 : 0 ≤ Y) (hY : θ * Y ≤ 1) (j : ℕ) :
    Y ^ (2 * j + 2) * (θ ^ (2 * j + 2) - 1) / ((2 * j + 2).factorial : ℝ) ≤
      (θ - 1) * (θ * Y) * Y / 2 ^ j := by
  have h1 := pow_sub_one_le_mul hθ (2 * j + 1)
  have hf : ((2 * j + 2).factorial : ℝ) = (2 * j + 2) * ((2 * j + 1).factorial : ℝ) := by
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, Nat.factorial_succ]; push_cast; ring
  have hf1 := factorial_odd_ge j
  have hF : (0 : ℝ) < ((2 * j + 1).factorial : ℝ) := by positivity
  have hθ0 : 0 ≤ θ - 1 := by linarith
  have hTY : 0 ≤ θ * Y := by positivity
  have hp : (θ * Y) ^ (2 * j + 1) ≤ θ * Y := by
    calc (θ * Y) ^ (2 * j + 1) ≤ (θ * Y) ^ 1 := pow_le_pow_of_le_one hTY hY (by omega)
      _ = θ * Y := pow_one _
  rw [hf, div_le_div_iff₀ (by positivity) (by positivity)]
  have e : Y ^ (2 * j + 2) * ((θ - 1) * ((↑(2 * j + 1) + 1) * θ ^ (2 * j + 1))) =
      (θ - 1) * (2 * j + 2) * ((θ * Y) ^ (2 * j + 1) * Y) := by push_cast; ring
  calc Y ^ (2 * j + 2) * (θ ^ (2 * j + 2) - 1) * 2 ^ j
      ≤ Y ^ (2 * j + 2) * ((θ - 1) * ((↑(2 * j + 1) + 1) * θ ^ (2 * j + 1))) * 2 ^ j := by
        gcongr
    _ = (θ - 1) * (2 * j + 2) * ((θ * Y) ^ (2 * j + 1) * Y) * 2 ^ j := by rw [e]
    _ ≤ (θ - 1) * (2 * j + 2) * ((θ * Y) * Y) * ((2 * j + 1).factorial : ℝ) := by
        gcongr
    _ = _ := by ring

lemma termD_eq (j : ℕ) (x θ Y a b g : ℝ) (h : x ^ 2 = Y ^ 2 * a * b * g ^ 2) :
    (-1) ^ (j + 1) * (x * θ) ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) -
      (-1) ^ (j + 1) * (x * 1) ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) =
      Y ^ (2 * j + 2) * (θ ^ (2 * j + 2) - 1) / ((2 * j + 2).factorial : ℝ) *
        a ^ (j + 1) * b ^ (j + 1) * ((-1) ^ (j + 1) * g ^ (2 * j + 2)) := by
  rw [mul_one, mul_pow, pow_mul, h, show 2 * (j + 1) = 2 * j + 2 by ring]
  have : (Y ^ 2 * a * b * g ^ 2) ^ (j + 1) = Y ^ (2 * j + 2) * a ^ (j + 1) * b ^ (j + 1) *
      g ^ (2 * j + 2) := by
    rw [show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul, pow_mul, mul_pow, mul_pow, mul_pow]
  rw [this]
  ring

/-- **Far block for the difference kernel** (`16πθN ≤ G`, `θ ≥ 1`). -/
theorem blockAD {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (M : ℤ) (L : ℕ) (N θ : ℝ) (hN : 0 < N) (hθ : 1 ≤ θ)
    (hI : ∀ m ∈ Finset.Icc (M + 1) (M + L), 0 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * N)
    (hY : 16 * Real.pi * θ * N ≤ G) (α β : ℤ → ℂ) :
    ‖∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          α m * β n * kloostermanSum q σ σ m n γ * (cosW θ m n γ - cosW 1 m n γ)‖ ≤
      2 * (θ - 1) * θ * (16 * Real.pi * N / G) ^ 2 * (2 / G) *
        Real.sqrt (largeSieveBound L ((q : ℝ) / G ^ 2)) *
        Real.sqrt (largeSieveBound L ((q : ℝ) / G ^ 2)) * l2I M L α * l2I M L β := by
  set Y := 16 * Real.pi * N / G with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hY1 : θ * Y ≤ 1 := by
    rw [hYdef, mul_div_assoc', div_le_one hG]; linarith
  set c : ℕ → ℝ := fun j => Y ^ (2 * j + 2) * (θ ^ (2 * j + 2) - 1) / ((2 * j + 2).factorial : ℝ)
  have hc0 : ∀ j, 0 ≤ c j := fun j => by
    have : 1 ≤ θ ^ (2 * j + 2) := one_le_pow₀ hθ
    have : 0 ≤ θ ^ (2 * j + 2) - 1 := by linarith
    positivity
  have hcle : ∀ j, c j ≤ (θ - 1) * (θ * Y) * Y / 2 ^ j := coefD_le hθ hY0 hY1
  have hgeo : Summable (fun j : ℕ => (θ - 1) * (θ * Y) * Y / 2 ^ j) := by
    simpa [div_eq_mul_inv] using (summable_geometric_two).mul_left ((θ - 1) * (θ * Y) * Y)
  have hc : Summable c := Summable.of_nonneg_of_le hc0 hcle hgeo
  have hcs : ∑' j, c j ≤ 2 * (θ - 1) * θ * Y ^ 2 := by
    calc ∑' j, c j ≤ ∑' j : ℕ, (θ - 1) * (θ * Y) * Y / 2 ^ j := hc.tsum_le_tsum hcle hgeo
      _ = 2 * (θ - 1) * θ * Y ^ 2 := by
        simp only [div_eq_mul_inv, tsum_mul_left, ← inv_pow, tsum_geometric_inv_two]; ring
  have hW : (0 : ℝ) ≤ 2 / G := by positivity
  have key := bilinKl_series hq hσ hll hdi C (fun γ hγ => (hC γ hγ).2) M M L L α β
    (fun γ => (((1 : ℝ) / γ : ℝ) : ℂ)) (2 / G) hW
    (fun γ hγ => by
      obtain ⟨h1, -⟩ := hC γ hγ
      have hγ0 : 0 < γ := by linarith
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ hγ0 hG]
      linarith)
    c hc0 hc
    (fun j m => ((((m : ℝ) / (2 * N)) ^ (j + 1) : ℝ) : ℂ))
    (fun j n => ((((n : ℝ) / (2 * N)) ^ (j + 1) : ℝ) : ℂ))
    (fun j γ => ((((-1) ^ (j + 1) * (G / (2 * γ)) ^ (2 * j + 2)) : ℝ) : ℂ))
    (fun j m hm => by
      obtain ⟨h0, h1⟩ := hI m hm
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; exact h1))
    (fun j n hn => by
      obtain ⟨h0, h1⟩ := hI n hn
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; exact h1))
    (fun j γ hγ => by
      obtain ⟨h1, h2⟩ := hC γ hγ
      have hγ0 : 0 < γ := by linarith
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith))
    (fun m n γ => cosW θ m n γ - cosW 1 m n γ)
    (fun γ hγ m hm n hn => by
      obtain ⟨h1, -⟩ := hC γ hγ
      have hγ0 : 0 < γ := by linarith
      obtain ⟨hm0, -⟩ := hI m hm
      obtain ⟨hn0, -⟩ := hI n hn
      unfold cosW
      rw [← Complex.ofReal_sub]
      refine (Complex.hasSum_ofReal.mpr ((cos_sub_one_hasSum _).sub
        (cos_sub_one_hasSum _))).congr_fun fun j => ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      simp only [c]
      rw [termD_eq j _ θ Y ((m : ℝ) / (2 * N)) ((n : ℝ) / (2 * N)) (G / (2 * γ))]
      · rw [div_pow, mul_pow, Real.sq_sqrt (abs_nonneg _),
          abs_of_nonneg (mul_nonneg hm0 hn0), hYdef]
        field_simp
        ring)
  refine key.trans ?_
  have := l2I_nonneg M L α
  have := l2I_nonneg M L β
  have := Real.sqrt_nonneg (largeSieveBound L ((q : ℝ) / G ^ 2))
  gcongr

end Goldbach1745928.V7.Spectral
