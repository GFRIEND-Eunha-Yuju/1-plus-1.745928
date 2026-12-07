import Goldbach1745928.V7.Spectral.Thm102

/-!
# Completion step, leaf: the `d`-slice of a Theorem 1.8 weight and decay of `dualWeight`
(owner: yuju)

For fixed positive `c, n, r, s` the slice `G(t) = g(c,t,n,r,s)` is smooth, compactly
supported in `(D, 2D]`, and `|G^{(k)}(t)| ≤ B(e₁ k) t^{-k(1-ε₀)}`.  Integrating by parts
`k` times in `dualWeight` gives
`|ǧ(c,m,n,r,s)| ≤ B(e₁ k) D^{1-k(1-ε₀)} (sc/(2πm))^k / (sc)`.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

namespace Compl

/-- The `d`-slice of `g`. -/
def slice (g : (Fin 5 → ℝ) → ℂ) (c n r s : ℕ) : ℝ → ℂ := fun t => g ![(c : ℝ), t, n, r, s]

lemma path_eq (c n r s : ℕ) (t : ℝ) :
    (![(c : ℝ), t, n, r, s] : Fin 5 → ℝ) = ![(c : ℝ), 0, n, r, s] + t • Pi.single 1 1 := by
  funext i; fin_cases i <;> simp

lemma path_hasDerivAt (c n r s : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (![(c : ℝ), t, n, r, s] : Fin 5 → ℝ)) (Pi.single 1 1) t := by
  have : (fun t : ℝ => (![(c : ℝ), t, n, r, s] : Fin 5 → ℝ)) =
      fun t => ![(c : ℝ), 0, n, r, s] + t • Pi.single 1 1 := funext (path_eq c n r s)
  rw [this]
  simpa using ((hasDerivAt_id t).smul_const (Pi.single 1 1 : Fin 5 → ℝ)).const_add
    (![(c : ℝ), 0, n, r, s] : Fin 5 → ℝ)

lemma path_contDiff (c n r s : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (![(c : ℝ), t, n, r, s] : Fin 5 → ℝ)) := by
  have : (fun t : ℝ => (![(c : ℝ), t, n, r, s] : Fin 5 → ℝ)) =
      fun t => ![(c : ℝ), 0, n, r, s] + t • Pi.single 1 1 := funext (path_eq c n r s)
  rw [this]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

lemma pd5_contDiff {F : (Fin 5 → ℝ) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (i : Fin 5) :
    ContDiff ℝ (⊤ : ℕ∞) (pd5 i F) := by
  unfold pd5
  exact (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

lemma iter_contDiff {F : (Fin 5 → ℝ) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (i : Fin 5) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) ((pd5 i)^[k] F) := by
  induction k with
  | zero => simpa using hF
  | succ k ih => rw [Function.iterate_succ_apply']; exact pd5_contDiff ih i

lemma iteratedDeriv_slice {g : (Fin 5 → ℝ) → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c n r s : ℕ)
    (k : ℕ) : iteratedDeriv k (slice g c n r s) =
      fun t => ((pd5 1)^[k] g) ![(c : ℝ), t, n, r, s] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [Function.iterate_succ_apply']
    have hd := (iter_contDiff hg 1 k).differentiable (by simp)
    exact (((hd _).hasFDerivAt).comp_hasDerivAt t (path_hasDerivAt c n r s t)).deriv

lemma mixedPartial_single1 (g : (Fin 5 → ℝ) → ℂ) (k : ℕ) :
    mixedPartial (Pi.single 1 k) g = (pd5 1)^[k] g := by
  simp [mixedPartial]

theorem slice_contDiff {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (c n r s : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (slice g c n r s) :=
  hg.1.comp (path_contDiff c n r s)

theorem slice_support {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (c n r s : ℕ) (t : ℝ) (ht : slice g c n r s t ≠ 0) :
    D < t ∧ t ≤ 2 * D := by
  have h := hg.2.2.1 (subset_tsupport _ ht)
  simp only [Set.mem_ofPred_eq] at h
  exact ⟨by simpa using h.2.2.1, by simpa using h.2.2.2.1⟩

theorem slice_hasCompactSupport {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (c n r s : ℕ) : HasCompactSupport (slice g c n r s) := by
  refine HasCompactSupport.intro (K := Set.Icc D (2 * D)) isCompact_Icc ?_
  intro t ht
  by_contra h
  have := slice_support hg c n r s t h
  exact ht ⟨this.1.le, this.2⟩

lemma tsupport_slice_subset {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (c n r s : ℕ) :
    tsupport (slice g c n r s) ⊆ Set.Icc D (2 * D) := by
  refine closure_minimal ?_ isClosed_Icc
  intro t ht
  have := slice_support hg c n r s t ht
  exact ⟨this.1.le, this.2⟩

lemma iteratedDeriv_slice_eq_zero {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (c n r s k : ℕ) (t : ℝ) (ht : t ∉ Set.Icc D (2 * D)) :
    iteratedDeriv k (slice g c n r s) t = 0 := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have : t ∉ Function.support (iteratedFDeriv ℝ k (slice g c n r s)) :=
    fun h => ht (tsupport_slice_subset hg c n r s (support_iteratedFDeriv_subset k h))
  rw [Function.notMem_support.mp this]
  rfl

/-- Pointwise bound on the `k`-th derivative of the slice. -/
lemma norm_iteratedDeriv_slice_le {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (hD : 1 ≤ D) (k : ℕ) (hk : 0 ≤ (k : ℝ) * (1 - ε0))
    (c n r s : ℕ) (hc : 0 < c) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) (t : ℝ) :
    ‖iteratedDeriv k (slice g c n r s) t‖ ≤
      Set.indicator (Set.Icc D (2 * D)) (fun _ => B (Pi.single 1 k) * D ^ (-((k : ℝ) * (1 - ε0)))) t := by
  by_cases ht : t ∈ Set.Icc D (2 * D)
  · rw [Set.indicator_of_mem ht]
    have htpos : 0 < t := by linarith [ht.1]
    have hpos : ∀ i, 0 < (![(c : ℝ), t, n, r, s] : Fin 5 → ℝ) i := by
      intro i; fin_cases i <;> simp [hc, hn, hr, hs, htpos]
    have hb := hg.2.2.2 (Pi.single 1 k) _ hpos
    rw [mixedPartial_single1] at hb
    rw [iteratedDeriv_slice hg.1]
    have hprod : (∏ i, (![(c : ℝ), t, n, r, s] : Fin 5 → ℝ) i ^ (-((Pi.single 1 k : Fin 5 → ℕ) i : ℝ)))
        = t ^ (-(k : ℝ)) := by
      simp [Fin.prod_univ_five, Pi.single_apply]
    rw [hprod, ← Real.rpow_mul htpos.le] at hb
    have hw : t ^ (-(k : ℝ) * (1 - ε0)) ≤ D ^ (-((k : ℝ) * (1 - ε0))) := by
      rw [neg_mul]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) ht.1 (by linarith)
    have hB : 0 ≤ B (Pi.single 1 k) := by
      have h1 : 0 < t ^ (-(k : ℝ) * (1 - ε0)) := Real.rpow_pos_of_pos htpos _
      by_contra hneg
      have hneg := not_le.mp hneg
      have : B (Pi.single 1 k) * t ^ (-(k : ℝ) * (1 - ε0)) < 0 := mul_neg_of_neg_of_pos hneg h1
      linarith [norm_nonneg (((pd5 1)^[k] g) ![(c : ℝ), t, n, r, s])]
    exact hb.trans (mul_le_mul_of_nonneg_left hw hB)
  · rw [Set.indicator_of_notMem ht, iteratedDeriv_slice_eq_zero hg c n r s k t ht, norm_zero]

lemma integrable_iteratedDeriv_slice {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ}
    {g : (Fin 5 → ℝ) → ℂ} (hg : Thm18Weight C D ε0 B g) (c n r s k : ℕ) :
    MeasureTheory.Integrable (iteratedDeriv k (slice g c n r s)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (slice_contDiff hg c n r s).continuous_iteratedDeriv k (by exact_mod_cast le_top)
  · exact HasCompactSupport.intro isCompact_Icc
      (fun t ht => iteratedDeriv_slice_eq_zero hg c n r s k t ht)

lemma norm_fourier_iteratedDeriv_slice_le {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ}
    {g : (Fin 5 → ℝ) → ℂ} (hg : Thm18Weight C D ε0 B g) (hD : 1 ≤ D) (k : ℕ)
    (hk : 0 ≤ (k : ℝ) * (1 - ε0))
    (c n r s : ℕ) (hc : 0 < c) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) (ξ : ℝ) :
    ‖FourierTransform.fourier (iteratedDeriv k (slice g c n r s)) ξ‖ ≤
      B (Pi.single 1 k) * D ^ (-((k : ℝ) * (1 - ε0))) * D := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ v : ℝ, ‖Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) •
      iteratedDeriv k (slice g c n r s) v‖ = ‖iteratedDeriv k (slice g c n r s) v‖ := by
    intro v; rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp_rw [hpt]
  refine (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall
    (fun _ => norm_nonneg _)) ?_ (Filter.Eventually.of_forall
    (norm_iteratedDeriv_slice_le hg hD k hk c n r s hc hn hr hs))).trans ?_
  · exact (MeasureTheory.integrableOn_const (s := Set.Icc D (2 * D))
      (C := B (Pi.single 1 k) * D ^ (-((k : ℝ) * (1 - ε0))))
      (by simp [Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  · rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const]
    simp only [Real.volume_real_Icc, smul_eq_mul]
    rw [max_eq_left (by linarith)]
    ring_nf; rfl

lemma dualWeight_integral_eq (g : (Fin 5 → ℝ) → ℂ) (sgn : ℤ) (c m n r s : ℕ) :
    (∫ t : ℝ, g ![(c : ℝ), t, n, r, s] * eAdd (-((sgn : ℝ) * m * t) / ((s : ℝ) * c))) =
      FourierTransform.fourier (slice g c n r s) ((sgn : ℝ) * m / ((s : ℝ) * c)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1; funext t
  rw [smul_eq_mul, mul_comm]
  unfold slice eAdd
  congr 2
  push_cast; ring

lemma norm_dualWeight_eq (g : (Fin 5 → ℝ) → ℂ) (sgn : ℤ) (c m n r s : ℕ) :
    ‖dualWeight g sgn c m n r s‖ =
      ‖FourierTransform.fourier (slice g c n r s) ((sgn : ℝ) * m / ((s : ℝ) * c))‖ /
        ((s : ℝ) * c) := by
  unfold dualWeight
  rw [dualWeight_integral_eq, norm_mul, norm_div, norm_one]
  have : ‖((s : ℂ) * c)‖ = (s : ℝ) * c := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  rw [this]; ring

/-- Size of the dual weight (`k = 0`, any frequency). -/
theorem dualWeight_bound0 {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (hD : 1 ≤ D) (sgn : ℤ) (c m n r s : ℕ)
    (hc : 0 < c) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) :
    ‖dualWeight g sgn c m n r s‖ ≤ B 0 * D / ((s : ℝ) * c) := by
  rw [norm_dualWeight_eq]
  have hsc : (0 : ℝ) < (s : ℝ) * c := by positivity
  apply div_le_div_of_nonneg_right _ hsc.le
  have h := norm_fourier_iteratedDeriv_slice_le hg hD 0 (by simp) c n r s hc hn hr hs
    ((sgn : ℝ) * m / ((s : ℝ) * c))
  simpa using h

/-- Decay of the dual weight: `k` integrations by parts.  Needs `ε₀ ≤ 1`: for `ε₀ > 1` the
derivative bound `t^{k(ε₀-1)}` is largest at `t = 2D`, and the `D`-power is false in general. -/
theorem dualWeight_bound {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (hD : 1 ≤ D) (hε0 : ε0 ≤ 1) (k : ℕ) (sgn : ℤ)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (c m n r s : ℕ) (hc : 0 < c) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) :
    ‖dualWeight g sgn c m n r s‖ ≤
      B (Pi.single 1 k) * D ^ (1 - (k : ℝ) * (1 - ε0)) *
        ((s : ℝ) * c / (2 * Real.pi * m)) ^ k / ((s : ℝ) * c) := by
  rw [norm_dualWeight_eq]
  have hsc : (0 : ℝ) < (s : ℝ) * c := by positivity
  apply div_le_div_of_nonneg_right _ hsc.le
  set ξ : ℝ := (sgn : ℝ) * m / ((s : ℝ) * c) with hξ
  have hk : 0 ≤ (k : ℝ) * (1 - ε0) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
  have h := norm_fourier_iteratedDeriv_slice_le hg hD k hk c n r s hc hn hr hs ξ
  have hF := congrFun (Real.fourier_iteratedDeriv (N := (⊤ : ℕ∞)) (n := k) (slice_contDiff hg c n r s)
    (fun j _ => integrable_iteratedDeriv_slice hg c n r s j) (by exact_mod_cast le_top)) ξ
  rw [hF, norm_smul, norm_pow] at h
  have hnξ : ‖(2 * Real.pi * Complex.I * ξ : ℂ)‖ = 2 * Real.pi * m / ((s : ℝ) * c) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, hξ, abs_div, abs_mul]
    have : |(sgn : ℝ)| = 1 := by rcases hsgn with h | h <;> simp [h]
    rw [this, abs_of_pos hsc]
    simp [abs_of_pos Real.pi_pos]
    ring
  rw [hnξ] at h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < (2 * Real.pi * m / ((s : ℝ) * c)) ^ k := by positivity
  have hD0 : 0 < D := by linarith
  have hrhs : B (Pi.single 1 k) * D ^ (1 - (k : ℝ) * (1 - ε0)) *
      ((s : ℝ) * c / (2 * Real.pi * m)) ^ k =
      B (Pi.single 1 k) * D ^ (-((k : ℝ) * (1 - ε0))) * D /
        (2 * Real.pi * m / ((s : ℝ) * c)) ^ k := by
    rw [sub_eq_add_neg, Real.rpow_add hD0, Real.rpow_one, ← inv_div, inv_pow, div_eq_mul_inv]
    ring
  rw [hrhs, le_div_iff₀ hpos, mul_comm]
  exact h

end Compl

end Goldbach1745928.V7.Spectral
