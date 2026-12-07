import Goldbach1745928.V7.Spectral.ExceptionalBilin

/-!
# Exceptional spectrum: Kuznetsov summed against `conj(a_m) a_n` (owner: spec2)
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

/-- Holomorphic bilinear term. -/
def holoB {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σ : SL2R) (N : ℝ)
    (a : ℕ → ℂ) (φ : ℝ → ℂ) (p : Σ k : ℕ, Fin (D.holoDim k)) : ℂ :=
  ((‖linF N a (holoCoef D σ p)‖ ^ 2 : ℝ) : ℂ) * holoWeight D T φ p

/-- Maass bilinear term. -/
def maassB {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σ : SL2R) (N : ℝ)
    (a : ℕ → ℂ) (φ : ℝ → ℂ) (j : D.MaassIdx) : ℂ :=
  ((‖linF N a (fun n => D.ρ j σ n)‖ ^ 2 : ℝ) : ℂ) *
    (T.hat φ (D.κ j) / Complex.cosh (Real.pi * D.κ j))

/-- Eisenstein bilinear integrand. -/
def eisB {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σ : SL2R) (N : ℝ)
    (a : ℕ → ℂ) (φ : ℝ → ℂ) (c : D.CuspIdx) (r : ℝ) : ℂ :=
  ((‖linF N a (fun n => D.eis c σ n r)‖ ^ 2 : ℝ) : ℂ) * T.hat φ r

lemma holoB_eq {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σ : SL2R) (N : ℝ)
    (a : ℕ → ℂ) (φ : ℝ → ℂ) :
    holoB D T σ N a φ = fun p => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
      conj (a m) * a n * holoTerm D T σ σ m n φ p := by
  funext p; unfold holoB; rw [← bilin_eq]; simp_rw [holoTerm_eq]

lemma maassB_eq {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σ : SL2R) (N : ℝ)
    (a : ℕ → ℂ) (φ : ℝ → ℂ) :
    maassB D T σ N a φ = fun j => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
      conj (a m) * a n * maassTermPlus D T σ σ m n φ j := by
  funext j; unfold maassB; rw [← bilin_eq]; simp_rw [maassTermPlus_eq]

lemma eisB_eq {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σ : SL2R) (N : ℝ)
    (a : ℕ → ℂ) (φ : ℝ → ℂ) (c : D.CuspIdx) :
    eisB D T σ N a φ c = fun r => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
      conj (a m) * a n * eisTermPlus D T σ σ m n φ c r := by
  funext r; unfold eisB; rw [← bilin_eq]; simp_rw [eisTermPlus_eq]

lemma pos_of_mem_dyadic {N : ℝ} {n : ℕ} (h : n ∈ dyadic N) : 0 < n := by
  unfold dyadic at h; rw [Finset.mem_Ioc] at h; omega

/-- Kuznetsov with `σa = σb = σ`, summed against `conj(a_m) a_n`, when the Kloosterman side
vanishes for all `m, n ∼ N`. -/
theorem kuznetsov_bilinear_zero {D : SpectralFamily} {T : BesselTransforms}
    (hKI : KuznetsovIdentity D T) {q : ℕ} (hq : 1 ≤ q) {σ : SL2R} (hσ : IsScalingMatrix q σ)
    {φ : ℝ → ℂ} (hφ : KuzTest φ) (N : ℝ) (a : ℕ → ℂ)
    (h0 : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N, kloostermanSide q σ σ m n φ = 0) :
    Summable (holoB (D q) T σ N a φ) ∧ Summable (maassB (D q) T σ N a φ) ∧
    (∀ c, MeasureTheory.Integrable (eisB (D q) T σ N a φ c)) ∧
    (1 / (2 * Real.pi) : ℂ) * ∑' p, holoB (D q) T σ N a φ p
      + ∑' j, maassB (D q) T σ N a φ j
      + (1 / Real.pi : ℂ) * ∑ c, ∫ r, eisB (D q) T σ N a φ c r = 0 := by
  have hK := fun m (hm : m ∈ dyadic N) n (hn : n ∈ dyadic N) =>
    (hKI q hq σ σ hσ hσ m n (pos_of_mem_dyadic hm) (pos_of_mem_dyadic hn) φ hφ).1
  have sH : Summable (holoB (D q) T σ N a φ) := by
    rw [holoB_eq]
    exact summable_sum fun m hm => summable_sum fun n hn => (hK m hm n hn).1.mul_left _
  have sM : Summable (maassB (D q) T σ N a φ) := by
    rw [maassB_eq]
    exact summable_sum fun m hm => summable_sum fun n hn => (hK m hm n hn).2.1.mul_left _
  have iE : ∀ c, MeasureTheory.Integrable (eisB (D q) T σ N a φ c) := by
    intro c; rw [eisB_eq]
    exact MeasureTheory.integrable_finsetSum _ fun m hm =>
      MeasureTheory.integrable_finsetSum _ fun n hn => ((hK m hm n hn).2.2.1 c).const_mul _
  refine ⟨sH, sM, iE, ?_⟩
  have key : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N,
      conj (a m) * a n * ((1 / (2 * Real.pi) : ℂ) * ∑' p, holoTerm (D q) T σ σ m n φ p
        + ∑' j, maassTermPlus (D q) T σ σ m n φ j
        + (1 / Real.pi : ℂ) * ∑ c, ∫ r, eisTermPlus (D q) T σ σ m n φ c r) = 0 := by
    intro m hm n hn
    rw [← (hK m hm n hn).2.2.2, h0 m hm n hn, mul_zero]
  have hsum := Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => key m hm n hn
  rw [← hsum]
  have hH : ∑' p, holoB (D q) T σ N a φ p = ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
      conj (a m) * a n * ∑' p, holoTerm (D q) T σ σ m n φ p := by
    rw [holoB_eq, Summable.tsum_finsetSum fun m hm => summable_sum fun n hn =>
      (hK m hm n hn).1.mul_left _]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Summable.tsum_finsetSum fun n hn => (hK m hm n hn).1.mul_left _]
    exact Finset.sum_congr rfl fun n hn => tsum_mul_left
  have hM : ∑' j, maassB (D q) T σ N a φ j = ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
      conj (a m) * a n * ∑' j, maassTermPlus (D q) T σ σ m n φ j := by
    rw [maassB_eq, Summable.tsum_finsetSum fun m hm => summable_sum fun n hn =>
      (hK m hm n hn).2.1.mul_left _]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Summable.tsum_finsetSum fun n hn => (hK m hm n hn).2.1.mul_left _]
    exact Finset.sum_congr rfl fun n hn => tsum_mul_left
  have hE : ∀ c, ∫ r, eisB (D q) T σ N a φ c r = ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
      conj (a m) * a n * ∫ r, eisTermPlus (D q) T σ σ m n φ c r := by
    intro c
    rw [eisB_eq, MeasureTheory.integral_finsetSum _ fun m hm =>
      MeasureTheory.integrable_finsetSum _ fun n hn => ((hK m hm n hn).2.2.1 c).const_mul _]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MeasureTheory.integral_finsetSum _ fun n hn => ((hK m hm n hn).2.2.1 c).const_mul _]
    exact Finset.sum_congr rfl fun n hn => MeasureTheory.integral_const_mul _ _
  simp_rw [hE]
  rw [hH, hM]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ)]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun c _ => by ring

/-- Kuznetsov with `σa = σb = σ`, summed against `conj(a_m) a_n` (general Kloosterman side). -/
theorem kuznetsov_bilinear {D : SpectralFamily} {T : BesselTransforms}
    (hKI : KuznetsovIdentity D T) {q : ℕ} (hq : 1 ≤ q) {σ : SL2R} (hσ : IsScalingMatrix q σ)
    {φ : ℝ → ℂ} (hφ : KuzTest φ) (N : ℝ) (a : ℕ → ℂ) :
    Summable (holoB (D q) T σ N a φ) ∧ Summable (maassB (D q) T σ N a φ) ∧
    (∀ c, MeasureTheory.Integrable (eisB (D q) T σ N a φ c)) ∧
    (1 / (2 * Real.pi) : ℂ) * ∑' p, holoB (D q) T σ N a φ p
      + ∑' j, maassB (D q) T σ N a φ j
      + (1 / Real.pi : ℂ) * ∑ c, ∫ r, eisB (D q) T σ N a φ c r =
      ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * kloostermanSide q σ σ m n φ := by
  have hK := fun m (hm : m ∈ dyadic N) n (hn : n ∈ dyadic N) =>
    (hKI q hq σ σ hσ hσ m n (pos_of_mem_dyadic hm) (pos_of_mem_dyadic hn) φ hφ).1
  have sH : Summable (holoB (D q) T σ N a φ) := by
    rw [holoB_eq]
    exact summable_sum fun m hm => summable_sum fun n hn => (hK m hm n hn).1.mul_left _
  have sM : Summable (maassB (D q) T σ N a φ) := by
    rw [maassB_eq]
    exact summable_sum fun m hm => summable_sum fun n hn => (hK m hm n hn).2.1.mul_left _
  have iE : ∀ c, MeasureTheory.Integrable (eisB (D q) T σ N a φ c) := by
    intro c; rw [eisB_eq]
    exact MeasureTheory.integrable_finsetSum _ fun m hm =>
      MeasureTheory.integrable_finsetSum _ fun n hn => ((hK m hm n hn).2.2.1 c).const_mul _
  refine ⟨sH, sM, iE, ?_⟩
  have key : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N,
      conj (a m) * a n * ((1 / (2 * Real.pi) : ℂ) * ∑' p, holoTerm (D q) T σ σ m n φ p
        + ∑' j, maassTermPlus (D q) T σ σ m n φ j
        + (1 / Real.pi : ℂ) * ∑ c, ∫ r, eisTermPlus (D q) T σ σ m n φ c r) =
        conj (a m) * a n * kloostermanSide q σ σ m n φ := by
    intro m hm n hn
    rw [← (hK m hm n hn).2.2.2]
  rw [← Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => key m hm n hn]
  have hH : ∑' p, holoB (D q) T σ N a φ p = ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
      conj (a m) * a n * ∑' p, holoTerm (D q) T σ σ m n φ p := by
    rw [holoB_eq, Summable.tsum_finsetSum fun m hm => summable_sum fun n hn =>
      (hK m hm n hn).1.mul_left _]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Summable.tsum_finsetSum fun n hn => (hK m hm n hn).1.mul_left _]
    exact Finset.sum_congr rfl fun n hn => tsum_mul_left
  have hM : ∑' j, maassB (D q) T σ N a φ j = ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
      conj (a m) * a n * ∑' j, maassTermPlus (D q) T σ σ m n φ j := by
    rw [maassB_eq, Summable.tsum_finsetSum fun m hm => summable_sum fun n hn =>
      (hK m hm n hn).2.1.mul_left _]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Summable.tsum_finsetSum fun n hn => (hK m hm n hn).2.1.mul_left _]
    exact Finset.sum_congr rfl fun n hn => tsum_mul_left
  have hE : ∀ c, ∫ r, eisB (D q) T σ N a φ c r = ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
      conj (a m) * a n * ∫ r, eisTermPlus (D q) T σ σ m n φ c r := by
    intro c
    rw [eisB_eq, MeasureTheory.integral_finsetSum _ fun m hm =>
      MeasureTheory.integrable_finsetSum _ fun n hn => ((hK m hm n hn).2.2.1 c).const_mul _]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MeasureTheory.integral_finsetSum _ fun n hn => ((hK m hm n hn).2.2.1 c).const_mul _]
    exact Finset.sum_congr rfl fun n hn => MeasureTheory.integral_const_mul _ _
  simp_rw [hE]
  rw [hH, hM]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ)]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun c _ => by ring

end Goldbach1745928.V7.Spectral
