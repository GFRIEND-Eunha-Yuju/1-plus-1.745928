import Goldbach1745928.V7.Spectral.LargeSieveHoloRemBlock

/-!
# Holomorphic part, `k = 2` linear term: one dyadic block (owner: spec1)

The weight `x/2`, `x = 4π√|mn|/γ`, is `(Y/2)·√(m/2N)·√(n/2N)·(G/2γ)` with `Y = 16πN/G`;
one term of `bilinKl_series` gives `≤ (Y/G)(3N + λ(G)G²/q) ‖a‖²` (`linMaj`).
-/

noncomputable section

open Complex Finset ComplexConjugate AnalyticNumberTheory.LargeSieve

namespace Goldbach1745928.V7.Spectral

/-- The linear weight `x/2`, `x = 4π√|mn|/γ`. -/
def linW (m n : ℤ) (γ : ℝ) : ℂ :=
  (((4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ) / 2 : ℝ) : ℂ)

/-- The per-block majorant of the linear term. -/
def linMaj (q : ℕ) (N G : ℝ) : ℝ :=
  (16 * Real.pi * N / G) / G * (3 * N + lsLam q G * (G ^ 2 / q))

lemma linW_hasSum {N G γ : ℝ} (hN : 0 < N) (hG : 0 < G) (hγ : 0 < γ) {m n : ℤ}
    (hm0 : 0 ≤ (m : ℝ)) (hn0 : 0 ≤ (n : ℝ)) :
    HasSum (fun _ : Unit => (((16 * Real.pi * N / G / 2) : ℝ) : ℂ) *
      ((Real.sqrt ((m : ℝ) / (2 * N)) : ℝ) : ℂ) *
      ((Real.sqrt ((n : ℝ) / (2 * N)) : ℝ) : ℂ) * (((G / (2 * γ)) : ℝ) : ℂ)) (linW m n γ) := by
  have hs : Real.sqrt ((m : ℝ) / (2 * N)) * Real.sqrt ((n : ℝ) / (2 * N)) =
      Real.sqrt (|(m : ℝ) * n|) / (2 * N) := by
    rw [← Real.sqrt_mul (div_nonneg hm0 (by positivity)), abs_of_nonneg (mul_nonneg hm0 hn0),
      show (m : ℝ) / (2 * N) * (n / (2 * N)) = (m * n) / (2 * N) ^ 2 by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  convert hasSum_fintype _ using 1
  rw [Fintype.sum_unique]
  unfold linW
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [mul_assoc (16 * Real.pi * N / G / 2), hs]
  field_simp
  ring

/-- **One dyadic block** of the linear term, `16πN ≤ G`. -/
theorem linBlock1 {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (N : ℝ) (hN : 1 / 2 ≤ N) (hNG : 16 * Real.pi * N ≤ G)
    (a : ℕ → ℂ) :
    ‖∑ γ ∈ C, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * linW m n γ)‖ ≤
      linMaj q N G * l2sq N a := by
  have hN0 : 0 ≤ N := by linarith
  have hN0' : 0 < N := by linarith
  set M : ℤ := (⌊N⌋₊ : ℤ)
  set L : ℕ := ⌊2 * N⌋₊ - ⌊N⌋₊
  set α : ℤ → ℂ := fun z => conj (a z.toNat)
  set β : ℤ → ℂ := fun z => a z.toNat
  set I := Finset.Icc (M + 1) (M + L)
  have hle : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_le_floor (by linarith)
  have hML : (M : ℝ) + L = ⌊2 * N⌋₊ := by
    simp only [M, L]; push_cast [Nat.cast_sub hle]; ring
  have hI2 : (M : ℝ) + L ≤ 2 * N := by rw [hML]; exact Nat.floor_le (by linarith)
  have hL3 : (L : ℝ) ≤ 3 * N := by
    have h1 : (M : ℝ) + 1 > N := by simp only [M]; push_cast; exact Nat.lt_floor_add_one N
    linarith
  have hIm : ∀ m ∈ I, 0 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * N := by
    intro m hm
    simp only [I, Finset.mem_Icc] at hm
    have h1 : (M : ℝ) + 1 ≤ m := by exact_mod_cast hm.1
    have h2 : (m : ℝ) ≤ M + L := by exact_mod_cast hm.2
    have : (0 : ℝ) ≤ M := by simp only [M]; positivity
    constructor <;> linarith
  have hconv : ∑ γ ∈ C, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * linW m n γ) =
      ∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) * ∑ m ∈ I, ∑ n ∈ I,
        α m * β n * kloostermanSum q σ σ m n γ * linW m n γ := by
    refine Finset.sum_congr rfl fun γ _ => ?_
    have e1 := sum_dyadic_eq N hN0 (fun z => ∑ n ∈ dyadic N, α z * β n *
      ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z n γ * linW z n γ))
    have e2 : ∀ z : ℤ, ∑ n ∈ dyadic N, α z * β n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z n γ * linW z n γ) =
        ∑ w ∈ I, α z * β w *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z w γ * linW z w γ) := fun z =>
      sum_dyadic_eq N hN0 (fun w => α z * β w *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z w γ * linW z w γ))
    simp only [α, β, Int.toNat_natCast] at e1 e2
    rw [e1]
    simp only [α, β] at e2 ⊢
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [hconv]
  have hl2 : l2I M L α * l2I M L β = l2sq N a := by
    rw [l2sq_eq N hN0 a]
    simp only [α, l2I_conj]
    ring
  rw [← hl2]
  have hl0 := l2I_nonneg M L α
  have hl0' := l2I_nonneg M L β
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlam : 0 ≤ lsLam q G := by unfold lsLam; positivity
  set Y := 16 * Real.pi * N / G with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hY1 : Y ≤ 1 := by rw [hYdef, div_le_one hG]; exact hNG
  set c : Unit → ℝ := fun _ => 16 * Real.pi * N / G / 2 with hcdef
  have hc0 : ∀ k, 0 ≤ c k := fun k => by simp only [c]; positivity
  have hc : Summable c := (hasSum_fintype c).summable
  have hcs : ∑' k, c k = Y / 2 := by rw [tsum_fintype, Fintype.sum_unique]
  have hW : (0 : ℝ) ≤ 2 / G := by positivity
  have key := bilinKl_series hq hσ hll hdi C (fun γ hγ => (hC γ hγ).2) M M L L α β
    (fun γ => (((1 : ℝ) / γ : ℝ) : ℂ)) (2 / G) hW
    (fun γ hγ => by
      obtain ⟨h1, -⟩ := hC γ hγ
      have hγ0 : 0 < γ := by linarith
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ hγ0 hG]
      linarith)
    c hc0 hc
    (fun _ m => ((Real.sqrt ((m : ℝ) / (2 * N)) : ℝ) : ℂ))
    (fun _ n => ((Real.sqrt ((n : ℝ) / (2 * N)) : ℝ) : ℂ))
    (fun _ γ => (((G / (2 * γ)) : ℝ) : ℂ))
    (fun k m hm => by
      obtain ⟨h0, h1⟩ := hIm m hm
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [Real.sqrt_le_one]
      rw [div_le_one (by positivity)]; exact h1)
    (fun k n hn => by
      obtain ⟨h0, h1⟩ := hIm n hn
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [Real.sqrt_le_one]
      rw [div_le_one (by positivity)]; exact h1)
    (fun k γ hγ => by
      obtain ⟨h1, h2⟩ := hC γ hγ
      have hγ0 : 0 < γ := by linarith
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [div_le_one (by positivity)]; linarith)
    linW
    (fun γ hγ m hm n hn => by
      obtain ⟨h1, -⟩ := hC γ hγ
      have hγ0 : 0 < γ := by linarith
      exact linW_hasSum hN0' hG hγ0 (hIm m hm).1 (hIm n hn).1)
  refine key.trans ?_
  have hΛ := largeSieveBound_eq L q G
  have hΛn : 0 ≤ largeSieveBound L ((q : ℝ) / G ^ 2) := by rw [hΛ]; positivity
  rw [mul_assoc ((∑' k, c k) * (2 / G)), Real.mul_self_sqrt hΛn, hΛ]
  have hnum : (∑' k, c k) * (2 / G) * (L + lsLam q G * (G ^ 2 / q)) ≤ linMaj q N G := by
    unfold linMaj
    rw [← hYdef, hcs]
    have h1 : (L : ℝ) + lsLam q G * (G ^ 2 / q) ≤ 3 * N + lsLam q G * (G ^ 2 / q) := by
      linarith
    have h2 : (0 : ℝ) ≤ L + lsLam q G * (G ^ 2 / q) := by positivity
    calc (Y / 2) * (2 / G) * (L + lsLam q G * (G ^ 2 / q))
        ≤ (Y / 2) * (2 / G) * (3 * N + lsLam q G * (G ^ 2 / q)) := by
          gcongr
      _ = Y / G * (3 * N + lsLam q G * (G ^ 2 / q)) := by field_simp
  calc (∑' k, c k) * (2 / G) * (L + lsLam q G * (G ^ 2 / q)) * l2I M L α * l2I M L β
      = ((∑' k, c k) * (2 / G) * (L + lsLam q G * (G ^ 2 / q))) *
          (l2I M L α * l2I M L β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum (mul_nonneg hl0 hl0')

end Goldbach1745928.V7.Spectral
