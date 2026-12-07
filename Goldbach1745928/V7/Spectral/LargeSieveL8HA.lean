import Goldbach1745928.V7.Spectral.LargeSieveL8HCell

/-!
# L8b: the derivative kernel `x sin(sx)` on blocks with small argument (owner: spec3)

`x = 4π√|mn|/γ`.  For `γ ∈ [G/2, G]`, `m, n ∈ [0, 2N]`, `Y₀ = 16πN/G`, `s Y₀ ≤ 1`:
`x sin(sx) = ∑_j (−1)^j s^{2j+1} x^{2j+2}/(2j+1)!` separates with cost `≤ 2 Y₀ (s Y₀)`.
-/

noncomputable section

open Finset AnalyticNumberTheory.LargeSieve

namespace Goldbach1745928.V7.Spectral

/-- The `θ`-derivative kernel `x sin(s x)`, `x = 4π√|mn|/γ` (so `∂_s cos(sx) = −xsW`). -/
def xsW (s : ℝ) (m n : ℤ) (γ : ℝ) : ℂ :=
  ((4 * Real.pi * Real.sqrt |(m : ℝ) * n| / γ *
    Real.sin (s * (4 * Real.pi * Real.sqrt |(m : ℝ) * n| / γ)) : ℝ) : ℂ)

lemma s3_factorial_odd_ge (j : ℕ) : (2 : ℝ) ^ j ≤ ((2 * j + 1).factorial : ℝ) := by
  have h := Nat.two_pow_mul_factorial_le_factorial_two_mul j
  have h1 : 1 ≤ j.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (2 * j).factorial ≤ (2 * j + 1).factorial :=
    Nat.factorial_le (Nat.le_succ _)
  have : 2 ^ j ≤ (2 * j + 1).factorial := le_trans (Nat.le_mul_of_pos_right _ h1) (h.trans h2)
  exact_mod_cast this

lemma coefS_le (Y : ℝ) (hY0 : 0 ≤ Y) (hY : Y ≤ 1) (j : ℕ) :
    Y ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) ≤ Y / 2 ^ j := by
  have hf := s3_factorial_odd_ge j
  have hp : Y ^ (2 * j + 1) ≤ Y := pow_le_of_le_one hY0 hY (by omega)
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  calc Y ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) ≤ Y / 2 ^ j := by gcongr

lemma xsW_hasSum (s x : ℝ) :
    HasSum (fun j : ℕ => (-1) ^ j * (s * x) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) * x)
      (x * Real.sin (s * x)) := by
  rw [mul_comm x]
  exact (Real.hasSum_sin (s * x)).mul_right x

/-- **Block with small argument for `x sin(sx)`** (`16π s N ≤ G`). -/
theorem blockAT {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (M : ℤ) (L : ℕ) (N s : ℝ) (hN : 0 < N) (hs : 0 ≤ s)
    (hI : ∀ m ∈ Finset.Icc (M + 1) (M + L), 0 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * N)
    (hY : 16 * Real.pi * s * N ≤ G) (α β : ℤ → ℂ) :
    ‖∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          α m * β n * kloostermanSum q σ σ m n γ * xsW s m n γ‖ ≤
      2 * (16 * Real.pi * N / G) * (16 * Real.pi * s * N / G) * (2 / G) *
        Real.sqrt (largeSieveBound L ((q : ℝ) / G ^ 2)) *
        Real.sqrt (largeSieveBound L ((q : ℝ) / G ^ 2)) * l2I M L α * l2I M L β := by
  set Y₀ := 16 * Real.pi * N / G with hY₀def
  set Y := 16 * Real.pi * s * N / G with hYdef
  have hY₀0 : 0 ≤ Y₀ := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hY1 : Y ≤ 1 := by rw [hYdef, div_le_one hG]; exact hY
  have hYs : Y = s * Y₀ := by rw [hYdef, hY₀def]; ring
  set c : ℕ → ℝ := fun j => Y₀ * (Y ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
  have hc0 : ∀ j, 0 ≤ c j := fun j => by positivity
  have hcle : ∀ j, c j ≤ Y₀ * Y / 2 ^ j := fun j => by
    have := coefS_le Y hY0 hY1 j
    calc c j ≤ Y₀ * (Y / 2 ^ j) := mul_le_mul_of_nonneg_left this hY₀0
      _ = _ := by ring
  have hgeo : Summable (fun j : ℕ => Y₀ * Y / 2 ^ j) := by
    simpa [div_eq_mul_inv] using (summable_geometric_two).mul_left (Y₀ * Y)
  have hc : Summable c := Summable.of_nonneg_of_le hc0 hcle hgeo
  have hcs : ∑' j, c j ≤ 2 * Y₀ * Y := by
    calc ∑' j, c j ≤ ∑' j : ℕ, Y₀ * Y / 2 ^ j := hc.tsum_le_tsum hcle hgeo
      _ = 2 * Y₀ * Y := by
        simp only [div_eq_mul_inv, ← inv_pow]
        rw [tsum_mul_left, tsum_geometric_inv_two]; ring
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
    (fun j γ => ((((-1) ^ j * (G / (2 * γ)) ^ (2 * j + 2)) : ℝ) : ℂ))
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
    (xsW s)
    (fun γ hγ m hm n hn => by
      obtain ⟨h1, -⟩ := hC γ hγ
      have hγ0 : 0 < γ := by linarith
      obtain ⟨hm0, -⟩ := hI m hm
      obtain ⟨hn0, -⟩ := hI n hn
      unfold xsW
      refine (Complex.hasSum_ofReal.mpr (xsW_hasSum s _)).congr_fun fun j => ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      simp only [c]
      set x := 4 * Real.pi * Real.sqrt |(m : ℝ) * n| / γ with hx
      have hx2 : x ^ 2 = Y₀ ^ 2 * ((m : ℝ) / (2 * N)) * ((n : ℝ) / (2 * N)) *
          (G / (2 * γ)) ^ 2 := by
        rw [hx, div_pow, mul_pow, Real.sq_sqrt (abs_nonneg _),
          abs_of_nonneg (mul_nonneg hm0 hn0), hY₀def]
        field_simp
        ring
      have e1 : (s * x) ^ (2 * j + 1) * x = s ^ (2 * j + 1) * (x ^ 2) ^ (j + 1) := by
        rw [mul_pow, ← pow_mul]; ring
      have e2 : Y ^ (2 * j + 1) * Y₀ = s ^ (2 * j + 1) * (Y₀ ^ 2) ^ (j + 1) := by
        rw [hYs, mul_pow, ← pow_mul]; ring
      symm
      calc (-1) ^ j * (s * x) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) * x
          = (-1) ^ j * ((s * x) ^ (2 * j + 1) * x) / ((2 * j + 1).factorial : ℝ) := by ring
        _ = _ := by
          rw [e1, hx2]
          have e3 : Y₀ * (Y ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) =
              (Y ^ (2 * j + 1) * Y₀) / ((2 * j + 1).factorial : ℝ) := by ring
          rw [e3, e2, show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul]
          generalize (m : ℝ) / (2 * N) = A
          generalize (n : ℝ) / (2 * N) = B
          generalize (G / (2 * γ)) ^ 2 = Γ
          rw [mul_pow, mul_pow, mul_pow]
          ring)
  refine key.trans ?_
  have := l2I_nonneg M L α
  have := l2I_nonneg M L β
  have := Real.sqrt_nonneg (largeSieveBound L ((q : ℝ) / G ^ 2))
  gcongr

end Goldbach1745928.V7.Spectral
