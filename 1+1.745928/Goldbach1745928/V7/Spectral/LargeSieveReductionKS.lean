import Goldbach1745928.V7.Spectral.LargeSieveKSKernel

/-!
# Reduction to the Kloosterman side with the Kim–Sarnak kernel (owner: spec1)

Same argument as `maass_le_diag_kloosterman` (LargeSieveReduction.lean) with `ksKernel K`
in place of `lsKernel K`; Kim–Sarnak (`Im κ_j ≤ 7/64`) gives `h_K(κ_j) ≥ ksC0` for `|κ_j| ≤ K`.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

/-- The real weight `‖L_j‖² h_K(κ_j) / cosh(πκ_j)` of the `j`-th Maass term (KS kernel). -/
def maassWeightKS {q : ℕ} (D : SpectralData q) (σ : SL2R) (N K : ℝ) (a : ℕ → ℂ)
    (j : D.MaassIdx) : ℝ :=
  ‖maassLin D j σ N a‖ ^ 2 * (ksKernel K (D.κ j)).re / ‖Complex.cosh (Real.pi * D.κ j)‖

lemma ksKernel_spec_eq_re {q : ℕ} (D : SpectralData q) (K : ℝ) (j : D.MaassIdx) :
    ksKernel K (D.κ j) = ((ksKernel K (D.κ j)).re : ℂ) := by
  obtain ⟨w, -, hw⟩ := ksKernel_spec_nonneg D K j
  rw [hw, Complex.ofReal_re]

lemma ksKernel_spec_re_nonneg {q : ℕ} (D : SpectralData q) (K : ℝ) (j : D.MaassIdx) :
    0 ≤ (ksKernel K (D.κ j)).re := by
  obtain ⟨w, hw0, hw⟩ := ksKernel_spec_nonneg D K j
  rw [hw, Complex.ofReal_re]; exact hw0

lemma maassWeightKS_nonneg {q : ℕ} (D : SpectralData q) (σ : SL2R) (N K : ℝ) (a : ℕ → ℂ)
    (j : D.MaassIdx) : 0 ≤ maassWeightKS D σ N K a j := by
  unfold maassWeightKS
  have := ksKernel_spec_re_nonneg D K j
  positivity

lemma maass_bilin2_ks {q : ℕ} (D : SpectralData q) (σ : SL2R) (N K : ℝ) (a : ℕ → ℂ)
    (j : D.MaassIdx) :
    ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * maassTerm2 D σ m n (ksKernel K) j =
      (maassWeightKS D σ N K a j : ℂ) := by
  obtain ⟨c, hc, hcosh⟩ := cosh_pi_kappa_pos D j
  have hL : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * maassTerm2 D σ m n (ksKernel K) j
      = conj (maassLin D j σ N a) * maassLin D j σ N a *
        (ksKernel K (D.κ j) / Complex.cosh (Real.pi * D.κ j)) := by
    unfold maassLin
    rw [← sesq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold maassTerm2; ring
  rw [hL, Complex.conj_mul', ksKernel_spec_eq_re, hcosh]
  unfold maassWeightKS
  rw [hcosh, Complex.norm_real, Real.norm_of_nonneg hc.le]
  push_cast; ring

/-- Bilinear Eisenstein integrand: `|∑ a_n eis(n,r)|² h_K(r)`. -/
lemma eis_bilin2_ks {q : ℕ} (D : SpectralData q) (σ : SL2R) (N K : ℝ) (a : ℕ → ℂ)
    (c : D.CuspIdx) (r : ℝ) :
    ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * eisTerm2 D σ m n (ksKernel K) c r =
      ((‖eisLin D c σ N a r‖ ^ 2 * ((r ^ 2 + 1 / 4) / (r ^ 2 + 4) * Real.exp (-(r ^ 2) / K ^ 2)) : ℝ) : ℂ) := by
  have hL : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * eisTerm2 D σ m n (ksKernel K) c r
      = conj (eisLin D c σ N a r) * eisLin D c σ N a r * ksKernel K r := by
    unfold eisLin
    rw [← sesq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold eisTerm2; ring
  rw [hL, Complex.conj_mul', ksKernel_ofReal]
  push_cast; ring

/-- Real part of the bilinear Eisenstein contribution is `≥ 0`. -/
lemma eis_bilin2_ks_re_nonneg {q : ℕ} (D : SpectralData q) (σ : SL2R) (N K : ℝ) (a : ℕ → ℂ)
    (hint : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N, ∀ c,
      MeasureTheory.Integrable (eisTerm2 D σ m n (ksKernel K) c)) :
    0 ≤ (∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      ((1 / Real.pi : ℂ) * ∑ c, ∫ r, eisTerm2 D σ m n (ksKernel K) c r)).re := by
  have e : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      ((1 / Real.pi : ℂ) * ∑ c, ∫ r, eisTerm2 D σ m n (ksKernel K) c r) =
      (1 / Real.pi : ℂ) * ∑ c, ∫ r, ((‖eisLin D c σ N a r‖ ^ 2 *
        ((r ^ 2 + 1 / 4) / (r ^ 2 + 4) * Real.exp (-(r ^ 2) / K ^ 2)) : ℝ) : ℂ) := by
    have step : ∀ c, ∫ r, ((‖eisLin D c σ N a r‖ ^ 2 * ((r ^ 2 + 1 / 4) / (r ^ 2 + 4) * Real.exp (-(r ^ 2) / K ^ 2)) : ℝ) : ℂ)
        = ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
            conj (a m) * a n * ∫ r, eisTerm2 D σ m n (ksKernel K) c r := by
      intro c
      simp_rw [← eis_bilin2_ks]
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

theorem maass_le_diag_kloosterman_ks {D : SpectralFamily} (hS : KuznetsovSecondKind D)
    (hKS : KimSarnakHyp D) :
    ∃ α β : ℝ, 0 < α ∧ ∀ q : ℕ, 1 ≤ q → ∀ σ : SL2R, IsScalingMatrix q σ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
        ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
            ‖maassLin (D q) j σ N a‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ ≤
          ksC0⁻¹ * (α * gaussC * K ^ 2 * l2sq N a +
            |β| * ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖) := by
  obtain ⟨α, β, hα, -, H⟩ := hS
  refine ⟨α, β, hα, fun q hq σ hσ K hK N a F => ?_⟩
  have hK0 : 0 < K := by linarith
  have hc0i : 0 ≤ ksC0⁻¹ := by unfold ksC0; positivity
  have Hmn := fun m (hm : m ∈ dyadic N) n (hn : n ∈ dyadic N) =>
    H q hq σ hσ m n (mem_dyadic_pos hm) (mem_dyadic_pos hn) (ksKernel K) (ksKernel_test K hK)
  -- the summed identity
  have hsum : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      (∑' j, maassTerm2 (D q) σ m n (ksKernel K) j
        + (1 / Real.pi : ℂ) * ∑ c, ∫ r, eisTerm2 (D q) σ m n (ksKernel K) c r) =
      ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      ((if m = n then (α : ℂ) * ∫ t : ℝ, ksKernel K t * t * Real.tanh (Real.pi * t) else 0)
        + (β : ℂ) * kloostermanSide q σ σ m n (plusTransform (ksKernel K))) :=
    Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => by
      rw [(Hmn m hm n hn).2.2.2]
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum
  rw [diag_bilin] at hsum
  -- Maass part
  have hsumm : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N, Summable (maassTerm2 (D q) σ m n (ksKernel K)) :=
    fun m hm n hn => (Hmn m hm n hn).1
  rw [bilin_tsum _ _ (fun m n j => maassTerm2 (D q) σ m n (ksKernel K) j) hsumm] at hsum
  simp_rw [maass_bilin2_ks] at hsum
  have hWs : Summable (maassWeightKS (D q) σ N K a) := by
    have := bilin_summable (dyadic N) (fun m n => conj (a m) * a n)
      (fun m n j => maassTerm2 (D q) σ m n (ksKernel K) j) hsumm
    simp_rw [maass_bilin2_ks] at this
    exact Complex.summable_ofReal.mp this
  rw [← Complex.ofReal_tsum] at hsum
  have hre := congrArg Complex.re hsum
  rw [Complex.add_re, Complex.ofReal_re] at hre
  have hE := eis_bilin2_ks_re_nonneg (D q) σ N K a
    (fun m hm n hn c => (Hmn m hm n hn).2.1 c)
  -- lower bound for the Maass tsum
  have hlow : ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
      ‖maassLin (D q) j σ N a‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ ≤
      ksC0⁻¹ * ∑' j, maassWeightKS (D q) σ N K a j := by
    calc _ ≤ ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
          ksC0⁻¹ * maassWeightKS (D q) σ N K a j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := (Finset.mem_filter.mp hj).2
          have hge := ksKernel_spec_ge (D q) K hK j hj' (hKS.exceptional_bound q hq j)
          unfold maassWeightKS
          have hc0 : 0 < ksC0 := by unfold ksC0; positivity
          have hEe : 1 ≤ ksC0⁻¹ * (ksKernel K ((D q).κ j)).re := by
            calc (1 : ℝ) = ksC0⁻¹ * ksC0 := (inv_mul_cancel₀ hc0.ne').symm
              _ ≤ _ := by gcongr
          have hA : 0 ≤ ‖maassLin (D q) j σ N a‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ := by
            positivity
          calc ‖maassLin (D q) j σ N a‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖
              ≤ (‖maassLin (D q) j σ N a‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖) *
                (ksC0⁻¹ * (ksKernel K ((D q).κ j)).re) :=
                le_mul_of_one_le_right hA hEe
            _ = _ := by ring
      _ = ksC0⁻¹ * ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
          maassWeightKS (D q) σ N K a j := by rw [Finset.mul_sum]
      _ ≤ ksC0⁻¹ * ∑' j, maassWeightKS (D q) σ N K a j := by
          exact mul_le_mul_of_nonneg_left
            (hWs.sum_le_tsum _ fun j _ => maassWeightKS_nonneg _ _ _ _ _ j) hc0i
  -- upper bound for the right side
  have hup : (((α : ℂ) * ∫ t : ℝ, ksKernel K t * t * Real.tanh (Real.pi * t)) *
        (l2sq N a : ℂ) + ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
          ((β : ℂ) * kloostermanSide q σ σ m n (plusTransform (ksKernel K)))).re ≤
      α * gaussC * K ^ 2 * l2sq N a +
        |β| * ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖ := by
    have hB : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
          ((β : ℂ) * kloostermanSide q σ σ m n (plusTransform (ksKernel K))) =
        (β : ℂ) * kloostermanBilin q σ N a (plusTransform (ksKernel K)) := by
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
    have hd := ksKernel_diag K hK
    have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
    rw [abs_of_nonneg hl]
    have : α * ‖∫ t : ℝ, ksKernel K t * t * Real.tanh (Real.pi * t)‖ * l2sq N a ≤
        α * (gaussC * K ^ 2) * l2sq N a := by
      gcongr
    rw [Real.norm_eq_abs]
    nlinarith [this]
  calc _ ≤ ksC0⁻¹ * ∑' j, maassWeightKS (D q) σ N K a j := hlow
    _ ≤ ksC0⁻¹ * (α * gaussC * K ^ 2 * l2sq N a +
          |β| * ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hc0i

end Goldbach1745928.V7.Spectral
