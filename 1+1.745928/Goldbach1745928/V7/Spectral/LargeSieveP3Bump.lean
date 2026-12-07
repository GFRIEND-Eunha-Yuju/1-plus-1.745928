import Goldbach1745928.V7.Spectral.LargeSieveSym

/-!
# P3 leaf: the smooth weight `η_N` (spec1)

`etaN N x = φ(x/N)` with `φ` a fixed `ContDiffBump` at `3/2` (`rIn = 1/2`, `rOut = 49/50`):
`η_N = 1` on `[N, 2N]`, `0 ≤ η_N ≤ 1`, `η_N = 0` off `(N/2, 5N/2)`, and
`η_N ∈ SymOn J U C_J (1/N)` on any open `U`.
-/

namespace Goldbach1745928.V7.Spectral.P3

open NSP
open scoped ContDiff

noncomputable def bumpφ : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 2, 49 / 50, by norm_num, by norm_num⟩

noncomputable def etaR (N : ℝ) (x : ℝ) : ℝ := bumpφ (x / N)

noncomputable def etaN (N : ℝ) (x : ℝ) : ℂ := (etaR N x : ℂ)

lemma etaR_nonneg (N x : ℝ) : 0 ≤ etaR N x := bumpφ.nonneg

lemma etaR_le_one (N x : ℝ) : etaR N x ≤ 1 := bumpφ.le_one

lemma etaR_one {N x : ℝ} (hN : 0 < N) (h1 : N ≤ x) (h2 : x ≤ 2 * N) : etaR N x = 1 := by
  refine bumpφ.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  have : 1 ≤ x / N := by rw [le_div_iff₀ hN]; linarith
  have : x / N ≤ 2 := by rw [div_le_iff₀ hN]; linarith
  show -(1 / 2 : ℝ) ≤ x / N - 3 / 2 ∧ x / N - 3 / 2 ≤ 1 / 2
  constructor <;> linarith

lemma etaR_zero {N x : ℝ} (hN : 0 < N) (hx : x ∉ Set.Ioo (N / 2) (5 * N / 2)) :
    etaR N x = 0 := by
  by_contra h
  have hs : x / N ∈ Function.support bumpφ := h
  rw [bumpφ.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  have hr : bumpφ.rOut = 49 / 50 := rfl
  rw [hr] at hs
  apply hx
  constructor
  · have : 1 / 2 < x / N := by linarith [hs.1]
    rw [lt_div_iff₀ hN] at this; linarith
  · have : x / N < 5 / 2 := by linarith [hs.2]
    rw [div_lt_iff₀ hN] at this; linarith

lemma iter_deriv_ofReal {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    deriv^[j] (fun x => (g x : ℂ)) = fun x => ((deriv^[j] g x : ℝ) : ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext x
    have hd : DifferentiableAt ℝ (deriv^[j] g) x := by
      have := (hg.iterate_deriv j).differentiable (by simp)
      exact this x
    exact hd.hasDerivAt.ofReal_comp.deriv

lemma bumpφ_deriv_bdd (j : ℕ) : ∃ C : ℝ, ∀ y, ‖iteratedDeriv j bumpφ y‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((bumpφ.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv
    (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (bumpφ.hasCompactSupport.iteratedFDeriv j)
  exact ⟨C, fun y => by rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC y⟩

lemma etaR_contDiff (N : ℝ) : ContDiff ℝ ∞ (etaR N) :=
  (bumpφ.contDiff).comp (contDiff_id.div_const N)

theorem etaN_sym (J : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 0 < N → ∀ U : Set ℝ, IsOpen U →
    SymOn J U C (1 / N) (etaN N) := by
  choose Cj hCj using bumpφ_deriv_bdd
  refine ⟨∑ j ∈ Finset.range (J + 1), max 0 (Cj j), Finset.sum_nonneg fun _ _ => le_max_left _ _,
    fun N hN U hU => ⟨?_, fun x hx j hj => ?_⟩⟩
  · exact (Complex.ofRealCLM.contDiff.comp (etaR_contDiff N)).contDiffOn.of_le
      (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_of_isOpen_eq_iterate hU hx]
  have h1 : deriv^[j] (etaN N) x = ((deriv^[j] (etaR N) x : ℝ) : ℂ) := by
    have := iter_deriv_ofReal (etaR_contDiff N) j
    exact congrFun this x
  rw [h1, Complex.norm_real]
  have h2 : etaR N = fun x => bumpφ (N⁻¹ * x) := by
    funext y; simp [etaR, div_eq_inv_mul]
  rw [h2, ← iteratedDeriv_eq_iterate, iteratedDeriv_comp_const_mul
    ((bumpφ.contDiff (n := j)))]
  rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hN, ← one_div, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (hCj j _).trans ((le_max_right 0 (Cj j)).trans ?_)
  exact Finset.single_le_sum (f := fun j => max 0 (Cj j)) (fun _ _ => le_max_left _ _)
    (Finset.mem_range.mpr (by omega))

end Goldbach1745928.V7.Spectral.P3
