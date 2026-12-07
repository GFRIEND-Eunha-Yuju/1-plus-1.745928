import Goldbach1745928.V7.Spectral.LargeSieveSepGlue

/-!
# γ-blocks with small argument (owner: spec1)

For `γ ∈ [G/2, G]`, `m, n ∈ [0, 2N]` and `Y = 16πθN/G ≤ 1`, the weight
`cos(4π√(mn)θ/γ) − 1 = ∑_{j≥0} (−1)^{j+1} x^{2j+2}/(2j+2)!` separates `m`, `n`, `γ` with
total cost `∑_j Y^{2j+2}/(2j+2)! ≤ Y²`, so the block is `≤ Y² (2/G) Λ ‖α‖ ‖β‖`.
-/

noncomputable section

open Finset AnalyticNumberTheory.LargeSieve

namespace Goldbach1745928.V7.Spectral

/-- The weight `cos(4π√|mn|/γ · θ) − 1`. -/
def cosW (θ : ℝ) (m n : ℤ) (γ : ℝ) : ℂ :=
  ((Real.cos (4 * Real.pi * Real.sqrt |(m : ℝ) * n| / γ * θ) - 1 : ℝ) : ℂ)

lemma cos_sub_one_hasSum (x : ℝ) :
    HasSum (fun j : ℕ => (-1) ^ (j + 1) * x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ))
      (Real.cos x - 1) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cos x)
  simpa using h

lemma term_eq (j : ℕ) (x Y a b g : ℝ) (h : x ^ 2 = Y ^ 2 * a * b * g ^ 2) :
    (-1) ^ (j + 1) * x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) =
      Y ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ) * a ^ (j + 1) * b ^ (j + 1) *
        ((-1) ^ (j + 1) * g ^ (2 * j + 2)) := by
  rw [pow_mul, h, show 2 * (j + 1) = 2 * j + 2 by ring]
  ring

lemma factorial_ge_two_pow (j : ℕ) : (2 : ℝ) ^ (j + 1) ≤ ((2 * j + 2).factorial : ℝ) := by
  have h := Nat.two_pow_mul_factorial_le_factorial_two_mul (j + 1)
  have h1 : 1 ≤ (j + 1).factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [show 2 * (j + 1) = 2 * j + 2 by ring] at h
  have : 2 ^ (j + 1) ≤ (2 * j + 2).factorial := le_trans (Nat.le_mul_of_pos_right _ h1) h
  exact_mod_cast this

lemma coef_le (Y : ℝ) (hY0 : 0 ≤ Y) (hY : Y ≤ 1) (j : ℕ) :
    Y ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ) ≤ Y ^ 2 / 2 / 2 ^ j := by
  have hf := factorial_ge_two_pow j
  have hp : Y ^ (2 * j + 2) ≤ Y ^ 2 := pow_le_pow_of_le_one hY0 hY (by omega)
  have h2 : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  calc Y ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ) ≤ Y ^ 2 / 2 ^ (j + 1) := by
        gcongr
    _ = Y ^ 2 / 2 / 2 ^ j := by rw [pow_succ]; ring

/-- **Block with small argument** (`Y = 16πθN/G ≤ 1`). -/
theorem blockA {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (M : ℤ) (L : ℕ) (N θ : ℝ) (hN : 0 < N) (hθ : 0 ≤ θ)
    (hI : ∀ m ∈ Finset.Icc (M + 1) (M + L), 0 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * N)
    (hY : 16 * Real.pi * θ * N ≤ G) (α β : ℤ → ℂ) :
    ‖∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          α m * β n * kloostermanSum q σ σ m n γ * cosW θ m n γ‖ ≤
      (16 * Real.pi * θ * N / G) ^ 2 * (2 / G) *
        Real.sqrt (largeSieveBound L ((q : ℝ) / G ^ 2)) *
        Real.sqrt (largeSieveBound L ((q : ℝ) / G ^ 2)) * l2I M L α * l2I M L β := by
  set Y := 16 * Real.pi * θ * N / G with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hY1 : Y ≤ 1 := by rw [hYdef, div_le_one hG]; exact hY
  set c : ℕ → ℝ := fun j => Y ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ)
  have hc0 : ∀ j, 0 ≤ c j := fun j => by positivity
  have hcle : ∀ j, c j ≤ Y ^ 2 / 2 / 2 ^ j := coef_le Y hY0 hY1
  have hc : Summable c := Summable.of_nonneg_of_le hc0 hcle (summable_geometric_two' _)
  have hcs : ∑' j, c j ≤ Y ^ 2 := by
    calc ∑' j, c j ≤ ∑' j : ℕ, Y ^ 2 / 2 / 2 ^ j :=
          hc.tsum_le_tsum hcle (summable_geometric_two' _)
      _ = Y ^ 2 := tsum_geometric_two' _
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
    (cosW θ)
    (fun γ hγ m hm n hn => by
      obtain ⟨h1, -⟩ := hC γ hγ
      have hγ0 : 0 < γ := by linarith
      obtain ⟨hm0, -⟩ := hI m hm
      obtain ⟨hn0, -⟩ := hI n hn
      unfold cosW
      refine (Complex.hasSum_ofReal.mpr (cos_sub_one_hasSum _)).congr_fun fun j => ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      simp only [c]
      rw [term_eq j _ Y ((m : ℝ) / (2 * N)) ((n : ℝ) / (2 * N)) (G / (2 * γ))]
      · rw [div_mul_eq_mul_div, div_pow, mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _),
          abs_of_nonneg (mul_nonneg hm0 hn0), hYdef]
        field_simp
        ring)
  refine key.trans ?_
  have := l2I_nonneg M L α
  have := l2I_nonneg M L β
  have := Real.sqrt_nonneg (largeSieveBound L ((q : ℝ) / G ^ 2))
  gcongr

end Goldbach1745928.V7.Spectral
