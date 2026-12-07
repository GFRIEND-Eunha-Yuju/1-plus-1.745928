import Goldbach1745928.V7.Spectral.LargeSieve
import Goldbach1745928.V7.Spectral.LargeSieveKernel

/-!
# Spectral large sieve: reduction to the Kloosterman side (owner: spec1)

Kuznetsov of the second kind (`KuznetsovSecondKind`) with the Gaussian kernel
`h_K(t) = exp(-t²/K²)`, summed against `conj(a_m) a_n` over `m, n ∼ N`.  Every spectral
term is `≥ 0` and `h_K(κ_j) ≥ e⁻¹` for `|κ_j| ≤ K`, so

`∑_{|κ_j| ≤ K} |∑ a_n ρ_j(n)|² / cosh(πκ_j)
   ≤ e (α c₀ K² ‖a‖² + |β| |∑_{m,n} conj(a_m) a_n ∑_γ γ⁻¹ S(m,n;γ) h_K⁺(4π√(mn)/γ)|)`.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

/-- `c₀ = ∫ |u| e^{-u²} du`. -/
def gaussC : ℝ := ∫ u : ℝ, |u| * Real.exp (-(1 / 1 ^ 2) * u ^ 2)

/-- The real weight `‖L_j‖² h_K(κ_j) / cosh(πκ_j)` of the `j`-th Maass term. -/
def maassWeight {q : ℕ} (D : SpectralData q) (σ : SL2R) (N K : ℝ) (a : ℕ → ℂ)
    (j : D.MaassIdx) : ℝ :=
  ‖maassLin D j σ N a‖ ^ 2 * Real.exp (-((D.κ j).re ^ 2 - (D.κ j).im ^ 2) / K ^ 2) /
    ‖Complex.cosh (Real.pi * D.κ j)‖

lemma maassWeight_nonneg {q : ℕ} (D : SpectralData q) (σ : SL2R) (N K : ℝ) (a : ℕ → ℂ)
    (j : D.MaassIdx) : 0 ≤ maassWeight D σ N K a j := by
  unfold maassWeight; positivity

lemma maass_bilin2 {q : ℕ} (D : SpectralData q) (σ : SL2R) (N K : ℝ) (a : ℕ → ℂ)
    (j : D.MaassIdx) :
    ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * maassTerm2 D σ m n (lsKernel K) j =
      (maassWeight D σ N K a j : ℂ) := by
  obtain ⟨c, hc, hcosh⟩ := cosh_pi_kappa_pos D j
  have hL : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * maassTerm2 D σ m n (lsKernel K) j
      = conj (maassLin D j σ N a) * maassLin D j σ N a *
        (lsKernel K (D.κ j) / Complex.cosh (Real.pi * D.κ j)) := by
    unfold maassLin
    rw [← sesq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold maassTerm2; ring
  rw [hL, Complex.conj_mul', lsKernel_spec_eq, hcosh]
  unfold maassWeight
  rw [hcosh, Complex.norm_real, Real.norm_of_nonneg hc.le]
  push_cast; ring

/-- Bilinear Eisenstein integrand: `|∑ a_n eis(n,r)|² h_K(r)`. -/
lemma eis_bilin2 {q : ℕ} (D : SpectralData q) (σ : SL2R) (N K : ℝ) (a : ℕ → ℂ)
    (c : D.CuspIdx) (r : ℝ) :
    ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * eisTerm2 D σ m n (lsKernel K) c r =
      ((‖eisLin D c σ N a r‖ ^ 2 * Real.exp (-(r ^ 2) / K ^ 2) : ℝ) : ℂ) := by
  have hL : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * eisTerm2 D σ m n (lsKernel K) c r
      = conj (eisLin D c σ N a r) * eisLin D c σ N a r * lsKernel K r := by
    unfold eisLin
    rw [← sesq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold eisTerm2; ring
  rw [hL, Complex.conj_mul', lsKernel_ofReal]
  push_cast; ring

/-- Real part of the bilinear Eisenstein contribution is `≥ 0`. -/
lemma eis_bilin2_re_nonneg {q : ℕ} (D : SpectralData q) (σ : SL2R) (N K : ℝ) (a : ℕ → ℂ)
    (hint : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N, ∀ c,
      MeasureTheory.Integrable (eisTerm2 D σ m n (lsKernel K) c)) :
    0 ≤ (∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      ((1 / Real.pi : ℂ) * ∑ c, ∫ r, eisTerm2 D σ m n (lsKernel K) c r)).re := by
  have e : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      ((1 / Real.pi : ℂ) * ∑ c, ∫ r, eisTerm2 D σ m n (lsKernel K) c r) =
      (1 / Real.pi : ℂ) * ∑ c, ∫ r, ((‖eisLin D c σ N a r‖ ^ 2 *
        Real.exp (-(r ^ 2) / K ^ 2) : ℝ) : ℂ) := by
    have step : ∀ c, ∫ r, ((‖eisLin D c σ N a r‖ ^ 2 * Real.exp (-(r ^ 2) / K ^ 2) : ℝ) : ℂ)
        = ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
            conj (a m) * a n * ∫ r, eisTerm2 D σ m n (lsKernel K) c r := by
      intro c
      simp_rw [← eis_bilin2]
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [MeasureTheory.integral_finsetSum]
        · exact Finset.sum_congr rfl fun n _ => MeasureTheory.integral_const_mul _ _
        · exact fun n hn => (hint m hm n hn c).const_mul _
      · intro m hm
        exact MeasureTheory.integrable_finsetSum _ fun n hn => (hint m hm n hn c).const_mul _
    simp_rw [step, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun (m : ℕ) _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun (n : ℕ) _ => ?_
    refine Finset.sum_congr rfl fun (c : D.CuspIdx) _ => ?_
    ring
  rw [e]
  simp_rw [integral_complex_ofReal]
  rw [← Complex.ofReal_sum]
  have : (1 / Real.pi : ℂ) = ((1 / Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun c _ =>
    MeasureTheory.integral_nonneg fun r => by positivity

/-- The diagonal term of the bilinear form. -/
lemma diag_bilin (N : ℝ) (a : ℕ → ℂ) (D0 : ℂ) :
    ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * (if m = n then D0 else 0) =
      D0 * (l2sq N a : ℂ) := by
  have : ∀ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * (if m = n then D0 else 0) =
      D0 * ((‖a m‖ ^ 2 : ℝ) : ℂ) := by
    intro m hm
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq _ _ (fun n => conj (a m) * a n * D0), if_pos hm,
      Complex.conj_mul']
    push_cast; ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, l2sq]
  push_cast; rfl

/-- **Reduction of the Maass large sieve to the Kloosterman side** (DI Theorem 2, first
half), from the Kuznetsov formula of the second kind with the Gaussian kernel. -/
theorem maass_le_diag_kloosterman {D : SpectralFamily} (hS : KuznetsovSecondKind D) :
    ∃ α β : ℝ, 0 < α ∧ ∀ q : ℕ, 1 ≤ q → ∀ σ : SL2R, IsScalingMatrix q σ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
        ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
            ‖maassLin (D q) j σ N a‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ ≤
          Real.exp 1 * (α * gaussC * K ^ 2 * l2sq N a +
            |β| * ‖kloostermanBilin q σ N a (plusTransform (lsKernel K))‖) := by
  obtain ⟨α, β, hα, -, H⟩ := hS
  refine ⟨α, β, hα, fun q hq σ hσ K hK N a F => ?_⟩
  have hK0 : 0 < K := by linarith
  have Hmn := fun m (hm : m ∈ dyadic N) n (hn : n ∈ dyadic N) =>
    H q hq σ hσ m n (mem_dyadic_pos hm) (mem_dyadic_pos hn) (lsKernel K) (lsKernel_test K hK)
  -- the summed identity
  have hsum : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      (∑' j, maassTerm2 (D q) σ m n (lsKernel K) j
        + (1 / Real.pi : ℂ) * ∑ c, ∫ r, eisTerm2 (D q) σ m n (lsKernel K) c r) =
      ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      ((if m = n then (α : ℂ) * ∫ t : ℝ, lsKernel K t * t * Real.tanh (Real.pi * t) else 0)
        + (β : ℂ) * kloostermanSide q σ σ m n (plusTransform (lsKernel K))) :=
    Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => by
      rw [(Hmn m hm n hn).2.2.2]
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum
  rw [diag_bilin] at hsum
  -- Maass part
  have hsumm : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N, Summable (maassTerm2 (D q) σ m n (lsKernel K)) :=
    fun m hm n hn => (Hmn m hm n hn).1
  rw [bilin_tsum _ _ (fun m n j => maassTerm2 (D q) σ m n (lsKernel K) j) hsumm] at hsum
  simp_rw [maass_bilin2] at hsum
  have hWs : Summable (maassWeight (D q) σ N K a) := by
    have := bilin_summable (dyadic N) (fun m n => conj (a m) * a n)
      (fun m n j => maassTerm2 (D q) σ m n (lsKernel K) j) hsumm
    simp_rw [maass_bilin2] at this
    exact Complex.summable_ofReal.mp this
  rw [← Complex.ofReal_tsum] at hsum
  have hre := congrArg Complex.re hsum
  rw [Complex.add_re, Complex.ofReal_re] at hre
  have hE := eis_bilin2_re_nonneg (D q) σ N K a
    (fun m hm n hn c => (Hmn m hm n hn).2.1 c)
  -- lower bound for the Maass tsum
  have hlow : ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
      ‖maassLin (D q) j σ N a‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ ≤
      Real.exp 1 * ∑' j, maassWeight (D q) σ N K a j := by
    calc _ ≤ ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
          Real.exp 1 * maassWeight (D q) σ N K a j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := (Finset.mem_filter.mp hj).2
          have hge := lsKernel_spec_ge (D q) K hK j hj'
          unfold maassWeight
          set E := Real.exp (-((D q).κ j).re ^ 2 - ((D q).κ j).im ^ 2) with hEdef
          have hEe : 1 ≤ Real.exp 1 * Real.exp (-(((D q).κ j).re ^ 2 - ((D q).κ j).im ^ 2) / K ^ 2) := by
            calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; simp
              _ ≤ _ := by gcongr
          have hA : 0 ≤ ‖maassLin (D q) j σ N a‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ := by
            positivity
          calc ‖maassLin (D q) j σ N a‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖
              ≤ (‖maassLin (D q) j σ N a‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖) *
                (Real.exp 1 * Real.exp (-(((D q).κ j).re ^ 2 - ((D q).κ j).im ^ 2) / K ^ 2)) :=
                le_mul_of_one_le_right hA hEe
            _ = _ := by ring
      _ = Real.exp 1 * ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
          maassWeight (D q) σ N K a j := by rw [Finset.mul_sum]
      _ ≤ Real.exp 1 * ∑' j, maassWeight (D q) σ N K a j := by
          gcongr
          exact hWs.sum_le_tsum _ fun j _ => maassWeight_nonneg _ _ _ _ _ j
  -- upper bound for the right side
  have hup : (((α : ℂ) * ∫ t : ℝ, lsKernel K t * t * Real.tanh (Real.pi * t)) *
        (l2sq N a : ℂ) + ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
          ((β : ℂ) * kloostermanSide q σ σ m n (plusTransform (lsKernel K)))).re ≤
      α * gaussC * K ^ 2 * l2sq N a +
        |β| * ‖kloostermanBilin q σ N a (plusTransform (lsKernel K))‖ := by
    have hB : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
          ((β : ℂ) * kloostermanSide q σ σ m n (plusTransform (lsKernel K))) =
        (β : ℂ) * kloostermanBilin q σ N a (plusTransform (lsKernel K)) := by
      unfold kloostermanBilin
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hB]
    refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hα.le, Real.norm_eq_abs]
    have hd := norm_diag_le K hK0
    have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
    rw [abs_of_nonneg hl]
    have : α * ‖∫ t : ℝ, lsKernel K t * t * Real.tanh (Real.pi * t)‖ * l2sq N a ≤
        α * (gaussC * K ^ 2) * l2sq N a := by
      gcongr
      exact hd
    rw [Real.norm_eq_abs]
    nlinarith [this]
  calc _ ≤ Real.exp 1 * ∑' j, maassWeight (D q) σ N K a j := hlow
    _ ≤ Real.exp 1 * (α * gaussC * K ^ 2 * l2sq N a +
          |β| * ‖kloostermanBilin q σ N a (plusTransform (lsKernel K))‖) := by
        gcongr
        linarith

end Goldbach1745928.V7.Spectral
