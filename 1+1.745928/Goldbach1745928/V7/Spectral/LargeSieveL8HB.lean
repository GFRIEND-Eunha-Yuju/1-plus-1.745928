import Goldbach1745928.V7.Spectral.LargeSieveL8HA

/-!
# L8c: the derivative kernel `x sin(sx)` on blocks with large argument (owner: spec3)

`x sin(sx) = (4π/γ²)·√m·√n·(e^{isx} − e^{−isx})/(2i)`: two applications of `cellsBoundW`
with the γ-weight `4π/γ² ≤ 16π/G²`, and `√m, √n ≤ √(2N)` absorbed into the coefficients.
-/

noncomputable section

open Finset AnalyticNumberTheory.LargeSieve Complex

namespace Goldbach1745928.V7.Spectral

lemma sin_ofReal_eq_expW (s : ℝ) (m n : ℤ) (γ : ℝ) :
    ((Real.sin (s * (4 * Real.pi * Real.sqrt |(m : ℝ) * n| / γ)) : ℝ) : ℂ) =
      (expW 1 s m n γ - expW (-1) s m n γ) / (2 * I) := by
  set x := 4 * Real.pi * Real.sqrt |(m : ℝ) * n| / γ
  unfold expW
  rw [Complex.ofReal_sin, Complex.sin]
  have e1 : I * (((1 : ℝ) * (x * s) : ℝ) : ℂ) = ((s * x : ℝ) : ℂ) * I := by push_cast; ring
  have e2 : I * (((-1 : ℝ) * (x * s) : ℝ) : ℂ) = -(((s * x : ℝ) : ℂ) * I) := by push_cast; ring
  rw [e1, e2]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

lemma xsW_eq (s : ℝ) {m n : ℤ} (hm : 0 ≤ (m : ℝ)) (hn : 0 ≤ (n : ℝ)) (γ : ℝ) :
    xsW s m n γ = ((4 * Real.pi / γ : ℝ) : ℂ) * ((Real.sqrt m : ℝ) : ℂ) * ((Real.sqrt n : ℝ) : ℂ) *
      ((expW 1 s m n γ - expW (-1) s m n γ) / (2 * I)) := by
  unfold xsW
  rw [Complex.ofReal_mul, sin_ofReal_eq_expW]
  have : Real.sqrt |(m : ℝ) * n| = Real.sqrt m * Real.sqrt n := by
    rw [abs_of_nonneg (mul_nonneg hm hn), Real.sqrt_mul hm]
  rw [this]
  push_cast
  ring

lemma s3_l2I_sqrt_le (M : ℤ) (L : ℕ) (N : ℝ) (hN : 0 ≤ N)
    (hI : ∀ m ∈ Finset.Icc (M + 1) (M + L), 0 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * N) (α : ℤ → ℂ) :
    l2I M L (fun m => α m * ((Real.sqrt m : ℝ) : ℂ)) ≤ Real.sqrt (2 * N) * l2I M L α := by
  unfold l2I
  rw [← Real.sqrt_mul (by linarith)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  obtain ⟨h0, h1⟩ := hI m hm
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt h0]
  have := sq_nonneg ‖α m‖
  nlinarith

/-- **Block with large argument for `x sin(sx)`.** -/
theorem blockBT {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (M : ℤ) (L : ℕ) (N s : ℝ) (hN : 0 < N)
    (hs : 0 ≤ s) (hI1 : N ≤ (M : ℝ) + 1) (hI2 : (M : ℝ) + L ≤ 2 * N)
    (hI : ∀ m ∈ Finset.Icc (M + 1) (M + L), 0 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * N)
    (P ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hPℓ : L ≤ P * ℓ) (α β : ℤ → ℂ) :
    ‖∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          α m * β n * kloostermanSum q σ σ m n γ * xsW s m n γ‖ ≤
      (16 * Real.pi * N / G) * ((2 / G) *
        (Real.exp (2 * (16 * Real.pi * s * N / G * (((ℓ : ℝ) - 1) / N))) * P *
          largeSieveBound ℓ ((q : ℝ) / G ^ 2))) * l2I M L α * l2I M L β := by
  set I' := Finset.Icc (M + 1) (M + L)
  set ω : ℝ → ℂ := fun γ => ((4 * Real.pi / γ ^ 2 : ℝ) : ℂ)
  set α' : ℤ → ℂ := fun m => α m * ((Real.sqrt m : ℝ) : ℂ)
  set β' : ℤ → ℂ := fun n => β n * ((Real.sqrt n : ℝ) : ℂ)
  set T : ℝ → ℂ := fun s' => ∑ γ ∈ C, ω γ * ∑ m ∈ I', ∑ n ∈ I',
    α' m * β' n * kloostermanSum q σ σ m n γ * expW s' s m n γ
  have hW : (0 : ℝ) ≤ 16 * Real.pi / G ^ 2 := by positivity
  have hω : ∀ γ ∈ C, ‖ω γ‖ ≤ 16 * Real.pi / G ^ 2 := fun γ hγ => by
    obtain ⟨h1, -⟩ := hC γ hγ
    have hγ0 : 0 < γ := by linarith
    simp only [ω]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have : G ^ 2 ≤ 4 * γ ^ 2 := by nlinarith
    nlinarith [Real.pi_pos]
  have hT : ∀ s' : ℝ, |s'| ≤ 1 → ‖T s'‖ ≤
      Real.exp (2 * (16 * Real.pi * s * N / G * (((ℓ : ℝ) - 1) / N))) * (16 * Real.pi / G ^ 2) *
        largeSieveBound ℓ ((q : ℝ) / G ^ 2) * P * l2I M L α' * l2I M L β' := fun s' hs' =>
    cellsBoundW hq hσ hll hdi C hG hC M L N s s' hN hs hs' hI1 hI2 P ℓ hℓ hPℓ α' β' ω _ hW hω
  have heq : ∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) * ∑ m ∈ I', ∑ n ∈ I',
      α m * β n * kloostermanSum q σ σ m n γ * xsW s m n γ = (T 1 - T (-1)) / (2 * I) := by
    simp only [T, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ hγ => Finset.sum_congr rfl fun m hm =>
      Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨h1, -⟩ := hC γ hγ
    have hγ0 : γ ≠ 0 := by linarith
    rw [xsW_eq s (hI m hm).1 (hI n hn).1]
    simp only [ω, α', β']
    have : ((4 * Real.pi / γ ^ 2 : ℝ) : ℂ) = (((1 : ℝ) / γ : ℝ) : ℂ) * ((4 * Real.pi / γ : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [this]
    ring
  rw [heq, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have hA := s3_l2I_sqrt_le M L N hN.le hI α
  have hB := s3_l2I_sqrt_le M L N hN.le hI β
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hΛ : 0 ≤ largeSieveBound ℓ ((q : ℝ) / G ^ 2) := largeSieveBound_nonneg ℓ (by positivity)
  set E := Real.exp (2 * (16 * Real.pi * s * N / G * (((ℓ : ℝ) - 1) / N)))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hK : 0 ≤ E * (16 * Real.pi / G ^ 2) * largeSieveBound ℓ ((q : ℝ) / G ^ 2) * P := by
    positivity
  have h1 := hT 1 (by norm_num)
  have h2 := hT (-1) (by norm_num)
  have hab : l2I M L α' * l2I M L β' ≤ (2 * N) * (l2I M L α * l2I M L β) := by
    have := l2I_nonneg M L α'
    have := l2I_nonneg M L β'
    have hs2 : Real.sqrt (2 * N) * Real.sqrt (2 * N) = 2 * N := Real.mul_self_sqrt (by linarith)
    calc l2I M L α' * l2I M L β'
        ≤ (Real.sqrt (2 * N) * l2I M L α) * (Real.sqrt (2 * N) * l2I M L β) :=
          mul_le_mul hA hB (l2I_nonneg _ _ _) (mul_nonneg (Real.sqrt_nonneg _) (l2I_nonneg _ _ _))
      _ = _ := by
          rw [show (2 * N) * (l2I M L α * l2I M L β) = (Real.sqrt (2 * N) * Real.sqrt (2 * N)) *
            (l2I M L α * l2I M L β) by rw [hs2]]
          ring
  have hsub : ‖T 1 - T (-1)‖ / 2 ≤
      E * (16 * Real.pi / G ^ 2) * largeSieveBound ℓ ((q : ℝ) / G ^ 2) * P *
        (l2I M L α' * l2I M L β') := by
    have := norm_sub_le (T 1) (T (-1))
    have e : E * (16 * Real.pi / G ^ 2) * largeSieveBound ℓ ((q : ℝ) / G ^ 2) * P *
        (l2I M L α' * l2I M L β') = E * (16 * Real.pi / G ^ 2) *
          largeSieveBound ℓ ((q : ℝ) / G ^ 2) * P * l2I M L α' * l2I M L β' := by ring
    rw [e]
    linarith
  refine hsub.trans ?_
  calc E * (16 * Real.pi / G ^ 2) * largeSieveBound ℓ ((q : ℝ) / G ^ 2) * P *
        (l2I M L α' * l2I M L β')
      ≤ E * (16 * Real.pi / G ^ 2) * largeSieveBound ℓ ((q : ℝ) / G ^ 2) * P *
        ((2 * N) * (l2I M L α * l2I M L β)) := mul_le_mul_of_nonneg_left hab hK
    _ = _ := by field_simp

end Goldbach1745928.V7.Spectral
