import Goldbach1745928.V7.Spectral.LargeSieveSigma

/-!
# Holomorphic part: one dyadic block for the exponential kernel (owner: spec1)

`expBlock1`: `‖∑_{γ∼G} ∑_{m,n} ā a γ⁻¹ S e^{isθΦ}‖ ≤ expMaj · ‖a‖²` with
`expMaj = (2/G) e⁶ (3N + 1 + 2Y + (1 + 2Y) λ(G) G²/q)`, `Y = 16πθN/G`
(`cellsBound` with `P = max 1 ⌈Y⌉` cells).
-/

noncomputable section

open Complex Finset ComplexConjugate AnalyticNumberTheory.LargeSieve

namespace Goldbach1745928.V7.Spectral

/-- The per-block majorant for the exponential kernel. -/
def expMaj (q : ℕ) (N θ G : ℝ) : ℝ :=
  (2 / G) * Real.exp 6 * (3 * N + 1 + 2 * (16 * Real.pi * θ * N / G) +
    (1 + 2 * (16 * Real.pi * θ * N / G)) * lsLam q G * (G ^ 2 / q))

set_option maxHeartbeats 1000000 in
theorem expBlock1 {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (N θ s : ℝ) (hN : 1 / 2 ≤ N) (hθ : 0 ≤ θ) (hs : |s| ≤ 1) (a : ℕ → ℂ) :
    ‖∑ γ ∈ C, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * expW s θ m n γ)‖ ≤
      expMaj q N θ G * l2sq N a := by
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
  have hI1 : N ≤ (M : ℝ) + 1 := by simp only [M]; push_cast; exact (Nat.lt_floor_add_one N).le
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
  -- rewrite the form over ℤ
  have hconv : ∑ γ ∈ C, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * expW s θ m n γ) =
      ∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) * ∑ m ∈ I, ∑ n ∈ I,
        α m * β n * kloostermanSum q σ σ m n γ * expW s θ m n γ := by
    refine Finset.sum_congr rfl fun γ _ => ?_
    have e1 := sum_dyadic_eq N hN0 (fun z => ∑ n ∈ dyadic N, α z * β n *
      ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z n γ * expW s θ z n γ))
    have e2 : ∀ z : ℤ, ∑ n ∈ dyadic N, α z * β n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z n γ * expW s θ z n γ) =
        ∑ w ∈ I, α z * β w *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z w γ * expW s θ z w γ) := fun z =>
      sum_dyadic_eq N hN0 (fun w => α z * β w *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z w γ * expW s θ z w γ))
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
  set X := 16 * Real.pi * θ * N with hX
  have hX0 : 0 ≤ X := by positivity
  set Y := X / G with hY
  have hY0 : 0 ≤ Y := by positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlam : 0 ≤ lsLam q G := by unfold lsLam; positivity
  set P : ℕ := max 1 ⌈Y⌉₊ with hPdef
  have hP1 : 1 ≤ P := le_max_left _ _
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP1
  have hPY : Y ≤ P := (Nat.le_ceil Y).trans (by exact_mod_cast le_max_right _ _)
  have hP2 : (P : ℝ) ≤ 1 + Y := by
    rcases le_total ⌈Y⌉₊ 1 with h | h
    · rw [hPdef, max_eq_left h]; push_cast; linarith
    · rw [hPdef, max_eq_right h]
      have := Nat.ceil_lt_add_one hY0; linarith
  set ℓ : ℕ := max 1 ⌈(L : ℝ) / P⌉₊
  have hℓ1 : 1 ≤ ℓ := le_max_left _ _
  have hℓ : (ℓ : ℝ) - 1 ≤ L / P := by
    rcases le_total ⌈(L : ℝ) / P⌉₊ 1 with h | h
    · have : ℓ = 1 := max_eq_left h
      rw [this]; simp; positivity
    · have : ℓ = ⌈(L : ℝ) / P⌉₊ := max_eq_right h
      rw [this]
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ L / P); linarith
  have hPℓ : L ≤ P * ℓ := by
    have h1 : (L : ℝ) / P ≤ ℓ := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have : (L : ℝ) ≤ P * ℓ := by rw [div_le_iff₀ hPr] at h1; linarith
    exact_mod_cast this
  have hPℓr : (P : ℝ) * ℓ ≤ L + P := by
    have : (P : ℝ) * ((ℓ : ℝ) - 1) ≤ L := by
      calc (P : ℝ) * ((ℓ : ℝ) - 1) ≤ P * (L / P) := by gcongr
        _ = L := by field_simp
    linarith
  have h := cellsBound hq hσ hll hdi C hG hC M L N θ s hN0' hθ hs hI1 hI2 P ℓ hℓ1 hPℓ α β
  rw [← hX, largeSieveBound_eq] at h
  refine h.trans ?_
  set E := Real.exp (2 * (X / G * (((ℓ : ℝ) - 1) / N)))
  have hE : E ≤ Real.exp 6 := by
    apply Real.exp_le_exp.mpr
    have h1 : X / G * ((ℓ : ℝ) - 1) ≤ L := by
      calc X / G * ((ℓ : ℝ) - 1) ≤ P * (L / P) := by
            have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
            apply mul_le_mul hPY hℓ (by linarith) (by positivity)
        _ = L := by field_simp
    have : X / G * (((ℓ : ℝ) - 1) / N) ≤ 3 := by
      rw [← mul_div_assoc, div_le_iff₀ hN0']; linarith
    linarith
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hG2 : 0 ≤ lsLam q G * (G ^ 2 / q) := by positivity
  have hnum : E * (2 / G) * (ℓ + lsLam q G * (G ^ 2 / q)) * P ≤ expMaj q N θ G := by
    unfold expMaj
    rw [← hX, ← hY]
    have hG2' : 0 < 2 / G := by positivity
    have hin : (ℓ + lsLam q G * (G ^ 2 / q)) * P ≤
        3 * N + 1 + 2 * Y + (1 + 2 * Y) * lsLam q G * (G ^ 2 / q) := by
      have : (P : ℝ) * ℓ ≤ 3 * N + 1 + Y := by linarith
      nlinarith
    calc E * (2 / G) * (ℓ + lsLam q G * (G ^ 2 / q)) * P
        = E * ((2 / G) * ((ℓ + lsLam q G * (G ^ 2 / q)) * P)) := by ring
      _ ≤ Real.exp 6 * ((2 / G) * (3 * N + 1 + 2 * Y + (1 + 2 * Y) * lsLam q G * (G ^ 2 / q))) := by
          apply mul_le_mul hE (by gcongr) (by positivity) (Real.exp_pos _).le
      _ = _ := by ring
  calc E * (2 / G) * (ℓ + lsLam q G * (G ^ 2 / q)) * P * l2I M L α * l2I M L β
      = (E * (2 / G) * (ℓ + lsLam q G * (G ^ 2 / q)) * P) * (l2I M L α * l2I M L β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum (mul_nonneg hl0 hl0')

end Goldbach1745928.V7.Spectral
