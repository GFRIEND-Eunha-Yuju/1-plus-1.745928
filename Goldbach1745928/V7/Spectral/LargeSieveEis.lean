import Goldbach1745928.V7.Spectral.LargeSieveMain

/-!
# Spectral large sieve, Eisenstein part (owner: spec1)

Same argument as `maass_le_diag_kloosterman_ks`, but the Maass term (`≥ 0`) is dropped and the
Eisenstein term is kept: for real `r` with `|r| ≤ K`, `h_K(r) ≥ ksC0` (no Kim–Sarnak needed).
Result `spectralLargeSieve_eis_proved`: weak form `C_ε K² (1 + μ N^{1+ε}) ‖a‖²`, with the
integrability of `r ↦ |∑ a_n eis(n,r)|²` on `[-K, K]`.
-/

noncomputable section

open Complex Finset ComplexConjugate MeasureTheory

namespace Goldbach1745928.V7.Spectral

/-- The real Kim–Sarnak weight on the real line. -/
def ksW (K r : ℝ) : ℝ := (r ^ 2 + 1 / 4) / (r ^ 2 + 4) * Real.exp (-(r ^ 2) / K ^ 2)

lemma ksW_pos (K r : ℝ) : 0 < ksW K r := by unfold ksW; positivity

lemma ksW_continuous (K : ℝ) : Continuous (ksW K) := by
  unfold ksW
  refine Continuous.mul ?_ (by fun_prop)
  exact Continuous.div (by fun_prop) (by fun_prop) fun r => by positivity

lemma ksW_ge (K : ℝ) (hK : 1 ≤ K) (r : ℝ) (hr : |r| ≤ K) : ksC0 ≤ ksW K r := by
  unfold ksW ksC0
  have hK0 : 0 < K ^ 2 := by positivity
  have hr2 : r ^ 2 ≤ K ^ 2 := by
    have := sq_abs r ▸ pow_le_pow_left₀ (abs_nonneg r) hr 2
    exact this
  have h1 : (1 : ℝ) / 16 ≤ (r ^ 2 + 1 / 4) / (r ^ 2 + 4) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [sq_nonneg r]
  have h2 : Real.exp (-1) ≤ Real.exp (-(r ^ 2) / K ^ 2) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_le_neg_iff, div_le_one hK0]; exact hr2
  calc Real.exp (-1) / 16 = 1 / 16 * Real.exp (-1) := by ring
    _ ≤ _ := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

/-- The Eisenstein bilinear integrand as a real function. -/
def eisG {q : ℕ} (D : SpectralData q) (σ : SL2R) (N K : ℝ) (a : ℕ → ℂ) (c : D.CuspIdx)
    (r : ℝ) : ℝ := ‖eisLin D c σ N a r‖ ^ 2 * ksW K r

lemma eisG_integrable {q : ℕ} (D : SpectralData q) (σ : SL2R) (N K : ℝ) (a : ℕ → ℂ)
    (hint : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N, ∀ c,
      Integrable (eisTerm2 D σ m n (ksKernel K) c)) (c : D.CuspIdx) :
    Integrable (eisG D σ N K a c) := by
  have hC : Integrable (fun r => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
      conj (a m) * a n * eisTerm2 D σ m n (ksKernel K) c r) :=
    integrable_finsetSum _ fun m hm =>
      integrable_finsetSum _ fun n hn => (hint m hm n hn c).const_mul _
  have := hC.re
  refine this.congr (Filter.Eventually.of_forall fun r => ?_)
  simp only
  rw [eis_bilin2_ks]
  exact Complex.ofReal_re _

/-- `Re E = (1/π) ∑_c ∫ eisG`. -/
lemma eis_bilin2_ks_re_eq {q : ℕ} (D : SpectralData q) (σ : SL2R) (N K : ℝ) (a : ℕ → ℂ)
    (hint : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N, ∀ c,
      Integrable (eisTerm2 D σ m n (ksKernel K) c)) :
    (∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      ((1 / Real.pi : ℂ) * ∑ c, ∫ r, eisTerm2 D σ m n (ksKernel K) c r)).re =
      1 / Real.pi * ∑ c, ∫ r, eisG D σ N K a c r := by
  have step : ∀ c, ∫ r, ((eisG D σ N K a c r : ℝ) : ℂ)
      = ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
          conj (a m) * a n * ∫ r, eisTerm2 D σ m n (ksKernel K) c r := by
    intro c
    have hg : ∀ r, ((eisG D σ N K a c r : ℝ) : ℂ) = ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
        conj (a m) * a n * eisTerm2 D σ m n (ksKernel K) c r := fun r => by
      rw [eis_bilin2_ks]; rfl
    simp_rw [hg]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun n _ => integral_const_mul _ _
      · exact fun n hn => (hint m hm n hn c).const_mul _
    · intro m hm
      exact integrable_finsetSum _ fun n hn => (hint m hm n hn c).const_mul _
  have e : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      ((1 / Real.pi : ℂ) * ∑ c, ∫ r, eisTerm2 D σ m n (ksKernel K) c r) =
      (1 / Real.pi : ℂ) * ∑ c, ∫ r, ((eisG D σ N K a c r : ℝ) : ℂ) := by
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

/-- Local bound on `[-K, K]`: integrability and `∫_{-K}^{K} |L|² ≤ ksC0⁻¹ ∫ eisG`. -/
lemma eis_local {q : ℕ} (D : SpectralData q) (σ : SL2R) (N K : ℝ) (hK : 1 ≤ K) (a : ℕ → ℂ)
    (c : D.CuspIdx) (hg : Integrable (eisG D σ N K a c)) :
    IntegrableOn (fun r => ‖eisLin D c σ N a r‖ ^ 2) (Set.Icc (-K) K) ∧
      ∫ r in (-K)..K, ‖eisLin D c σ N a r‖ ^ 2 ≤ ksC0⁻¹ * ∫ r, eisG D σ N K a c r := by
  have hc0 : 0 < ksC0 := by unfold ksC0; positivity
  have hfeq : (fun r => ‖eisLin D c σ N a r‖ ^ 2) =
      fun r => (ksW K r)⁻¹ * eisG D σ N K a c r := by
    funext r; unfold eisG
    field_simp [(ksW_pos K r).ne']
  have hcont : ContinuousOn (fun r => (ksW K r)⁻¹) (Set.Icc (-K) K) :=
    ((ksW_continuous K).inv₀ fun r => (ksW_pos K r).ne').continuousOn
  have hI : IntegrableOn (fun r => ‖eisLin D c σ N a r‖ ^ 2) (Set.Icc (-K) K) := by
    rw [hfeq]
    exact IntegrableOn.continuousOn_mul hcont hg.integrableOn isCompact_Icc
  refine ⟨hI, ?_⟩
  have hKK : -K ≤ K := by linarith
  rw [intervalIntegral.integral_of_le hKK]
  have hg0 : ∀ r, 0 ≤ eisG D σ N K a c r := fun r => by
    unfold eisG; exact mul_nonneg (by positivity) (ksW_pos K r).le
  calc ∫ r in Set.Ioc (-K) K, ‖eisLin D c σ N a r‖ ^ 2
      ≤ ∫ r in Set.Ioc (-K) K, ksC0⁻¹ * eisG D σ N K a c r := by
        refine setIntegral_mono_on (hI.mono_set Set.Ioc_subset_Icc_self)
          ((hg.const_mul _).integrableOn) measurableSet_Ioc fun r hr => ?_
        have hr' : |r| ≤ K := abs_le.mpr ⟨hr.1.le, hr.2⟩
        have hw := ksW_ge K hK r hr'
        unfold eisG
        have hL : 0 ≤ ‖eisLin D c σ N a r‖ ^ 2 := by positivity
        calc ‖eisLin D c σ N a r‖ ^ 2 = ksC0⁻¹ * (‖eisLin D c σ N a r‖ ^ 2 * ksC0) := by
              field_simp
          _ ≤ _ := by gcongr
    _ = ksC0⁻¹ * ∫ r in Set.Ioc (-K) K, eisG D σ N K a c r := integral_const_mul _ _
    _ ≤ ksC0⁻¹ * ∫ r, eisG D σ N K a c r := by
        exact mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hg (Filter.Eventually.of_forall hg0)) (inv_nonneg.mpr hc0.le)

/-- Reduction of the Eisenstein part to the Kloosterman side (Kuznetsov second kind). -/
theorem eis_le_diag_kloosterman_ks {D : SpectralFamily} (hS : KuznetsovSecondKind D) :
    ∃ α β : ℝ, 0 < α ∧ ∀ q : ℕ, 1 ≤ q → ∀ σ : SL2R, IsScalingMatrix q σ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, ∀ a : ℕ → ℂ,
        (∀ c, IntegrableOn (fun r => ‖eisLin (D q) c σ N a r‖ ^ 2) (Set.Icc (-K) K)) ∧
        ∑ c, ∫ r in (-K)..K, ‖eisLin (D q) c σ N a r‖ ^ 2 ≤
          Real.pi * ksC0⁻¹ * (α * gaussC * K ^ 2 * l2sq N a +
            |β| * ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖) := by
  obtain ⟨α, β, hα, -, H⟩ := hS
  refine ⟨α, β, hα, fun q hq σ hσ K hK N a => ?_⟩
  have hc0i : 0 ≤ ksC0⁻¹ := by unfold ksC0; positivity
  have Hmn := fun m (hm : m ∈ dyadic N) n (hn : n ∈ dyadic N) =>
    H q hq σ hσ m n (mem_dyadic_pos hm) (mem_dyadic_pos hn) (ksKernel K) (ksKernel_test K hK)
  have hint : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N, ∀ c,
      Integrable (eisTerm2 (D q) σ m n (ksKernel K) c) := fun m hm n hn c => (Hmn m hm n hn).2.1 c
  have hloc := fun c => eis_local (D q) σ N K hK a c (eisG_integrable (D q) σ N K a hint c)
  refine ⟨fun c => (hloc c).1, ?_⟩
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
  have hsumm : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N, Summable (maassTerm2 (D q) σ m n (ksKernel K)) :=
    fun m hm n hn => (Hmn m hm n hn).1
  rw [bilin_tsum _ _ (fun m n j => maassTerm2 (D q) σ m n (ksKernel K) j) hsumm] at hsum
  simp_rw [maass_bilin2_ks] at hsum
  rw [← Complex.ofReal_tsum] at hsum
  have hre := congrArg Complex.re hsum
  rw [Complex.add_re, Complex.ofReal_re, eis_bilin2_ks_re_eq (D q) σ N K a hint] at hre
  have hW : 0 ≤ ∑' j, maassWeightKS (D q) σ N K a j :=
    tsum_nonneg fun j => maassWeightKS_nonneg _ _ _ _ _ j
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
  have hE : ∑ c, ∫ r, eisG (D q) σ N K a c r ≤ Real.pi * (α * gaussC * K ^ 2 * l2sq N a +
      |β| * ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖) := by
    have hpi := Real.pi_pos
    have h1 : 1 / Real.pi * ∑ c, ∫ r, eisG (D q) σ N K a c r ≤
        α * gaussC * K ^ 2 * l2sq N a +
          |β| * ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖ := by linarith
    have := mul_le_mul_of_nonneg_left h1 hpi.le
    rwa [← mul_assoc, mul_one_div_cancel hpi.ne', one_mul] at this
  calc ∑ c, ∫ r in (-K)..K, ‖eisLin (D q) c σ N a r‖ ^ 2
      ≤ ∑ c, ksC0⁻¹ * ∫ r, eisG (D q) σ N K a c r :=
        Finset.sum_le_sum fun c _ => (hloc c).2
    _ = ksC0⁻¹ * ∑ c, ∫ r, eisG (D q) σ N K a c r := by rw [Finset.mul_sum]
    _ ≤ ksC0⁻¹ * (Real.pi * (α * gaussC * K ^ 2 * l2sq N a +
          |β| * ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖)) := by gcongr
    _ = _ := by ring

/-- Lichtman Theorem 8.2 (DI Theorem 2), Eisenstein part, weak form
`C_ε K² (1 + μ N^{1+ε}) ‖a‖²`, from `KuznetsovHyp` alone (no Kim–Sarnak needed). -/
theorem spectralLargeSieve_eis_proved {D : SpectralFamily} (hK : KuznetsovHyp D) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
        (∀ c, IntegrableOn (fun r => ‖eisLin (D q) c σ N a r‖ ^ 2) (Set.Icc (-K) K)) ∧
        ∑ c, ∫ r in (-K)..K, ‖eisLin (D q) c σ N a r‖ ^ 2 ≤
          Cε * K ^ 2 * (1 + μ * N ^ (1 + ε)) * l2sq N a := by
  intro ε hε
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  obtain ⟨α, β, hα, H⟩ := eis_le_diag_kloosterman_ks hK.secondKind
  obtain ⟨C, hC0, hC⟩ := kloostermanBilin_ks_le hK δ hδ0 hδ1
  have hg : 0 ≤ gaussC := MeasureTheory.integral_nonneg fun u => by positivity
  have hc0 : 0 < ksC0 := by unfold ksC0; positivity
  refine ⟨Real.pi * ksC0⁻¹ * (α * gaussC + |β| * C), fun q σ μ hc K hK1 N hN a => ?_⟩
  obtain ⟨hq, hσ, -, -⟩ := lichtmanCusp_props hc
  have hμ : μ = 1 / (q : ℝ) := lichtmanCusp_mu hc
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hμ1 : μ ≤ 1 := by
    rw [hμ]; exact div_le_one_of_le₀ (by exact_mod_cast hq) (by positivity)
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
  have hN0 : 0 < N := by linarith
  have hpow : μ * N ^ (1 + δ) ≤ 1 + μ * N ^ (1 + ε) := by
    rcases le_or_gt 1 N with h1 | h1
    · have : N ^ (1 + δ) ≤ N ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      have : 0 ≤ μ * N ^ (1 + ε) := by positivity
      nlinarith
    · have : N ^ (1 + δ) ≤ 1 := Real.rpow_le_one hN0.le h1.le (by linarith)
      have : 0 ≤ μ * N ^ (1 + ε) := by positivity
      nlinarith
  obtain ⟨hI, hB⟩ := H q hq σ hσ K hK1 N a
  refine ⟨hI, hB.trans ?_⟩
  have hb := hC q σ μ hc K hK1 N hN a
  have hK2 : 0 ≤ K ^ 2 := by positivity
  have h1 : α * gaussC * K ^ 2 * l2sq N a ≤
      α * gaussC * K ^ 2 * (1 + μ * N ^ (1 + ε)) * l2sq N a := by
    have : 0 ≤ μ * N ^ (1 + ε) := by positivity
    have : 0 ≤ α * gaussC * K ^ 2 * l2sq N a := by positivity
    nlinarith
  have h2 : |β| * ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖ ≤
      |β| * C * K ^ 2 * (1 + μ * N ^ (1 + ε)) * l2sq N a := by
    calc |β| * ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖
        ≤ |β| * (C * K ^ 2 * μ * N ^ (1 + δ) * l2sq N a) :=
          mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = |β| * C * K ^ 2 * (μ * N ^ (1 + δ)) * l2sq N a := by ring
      _ ≤ |β| * C * K ^ 2 * (1 + μ * N ^ (1 + ε)) * l2sq N a := by gcongr
  have hpc : 0 ≤ Real.pi * ksC0⁻¹ := by positivity
  calc Real.pi * ksC0⁻¹ * (α * gaussC * K ^ 2 * l2sq N a +
        |β| * ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖)
      ≤ Real.pi * ksC0⁻¹ * (α * gaussC * K ^ 2 * (1 + μ * N ^ (1 + ε)) * l2sq N a +
        |β| * C * K ^ 2 * (1 + μ * N ^ (1 + ε)) * l2sq N a) := by gcongr
    _ = Real.pi * ksC0⁻¹ * (α * gaussC + |β| * C) * K ^ 2 * (1 + μ * N ^ (1 + ε)) *
          l2sq N a := by ring

end Goldbach1745928.V7.Spectral

