import Goldbach1745928.V7.Spectral.ExceptionalGeom

/-!
# Exceptional spectrum: the test functions `φ_Y(x) = w(x/Y)` (owner: spec2)
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

lemma iteratedDeriv_bdd {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w)
    (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ x, ‖iteratedDeriv k w x‖ ≤ C := by
  have hc : Continuous (iteratedDeriv k w) :=
    hw.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  have hcs : HasCompactSupport (iteratedDeriv k w) := by
    refine (hs.iteratedFDeriv (𝕜 := ℝ) k).mono ?_
    intro x hx
    rw [Function.mem_support] at hx ⊢
    rw [iteratedDeriv_eq_iteratedFDeriv] at hx
    intro h; apply hx; rw [h]; simp
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

/-- `w` smooth with support in `[1,2]` gives `φ_Y = w(·/Y) ∈ BesselBumpClass B Y`. -/
lemma besselBump_scale {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) :
    ∃ B, ∀ Y : ℝ, 0 < Y → BesselBumpClass B Y (fun x => w (x / Y)) := by
  have hs : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  obtain ⟨C0, h0, hC0⟩ := iteratedDeriv_bdd hw hs 0
  obtain ⟨C1, h1, hC1⟩ := iteratedDeriv_bdd hw hs 1
  obtain ⟨C2, h2, hC2⟩ := iteratedDeriv_bdd hw hs 2
  refine ⟨C0 + C1 + C2, fun Y hY => ⟨?_, ?_, ?_⟩⟩
  · exact hw.comp (contDiff_id.div_const Y)
  · intro x hx
    have := hsupp hx
    obtain ⟨a, b⟩ := this
    constructor
    · rwa [le_div_iff₀ hY, one_mul] at a
    · rw [div_le_iff₀ hY] at b; linarith
  · intro k hk x
    have hfun : (fun x => w (x / Y)) = fun x => w (Y⁻¹ * x) := by
      funext x; rw [div_eq_inv_mul]
    rw [hfun, iteratedDeriv_comp_const_smul (hw.of_le (by exact_mod_cast le_top)) Y⁻¹]
    simp only
    rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hY, Real.rpow_neg hY.le,
      Real.rpow_natCast, inv_pow, mul_comm]
    have hYk : 0 ≤ (Y ^ k)⁻¹ := by positivity
    apply mul_le_mul_of_nonneg_right _ hYk
    interval_cases k
    · linarith [hC0 (Y⁻¹ * x)]
    · linarith [hC1 (Y⁻¹ * x)]
    · linarith [hC2 (Y⁻¹ * x)]

/-- `w(1) = 0`-type vanishing: `w(x/Y) = 0` for `x ≤ Y`. -/
lemma scale_eq_zero_of_le {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) {Y x : ℝ} (hY : 0 < Y) (hx : x ≤ Y) :
    w (x / Y) = 0 := by
  have hopen : IsOpen (Function.support w) := hw.continuous.isOpen_support
  by_contra h
  have hmem : x / Y ∈ Function.support w := h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen _ hmem
  have hle : x / Y ≤ 1 := by rwa [div_le_one hY]
  have : x / Y - ε / 2 ∈ Function.support w := hball (by
    rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_neg (by linarith)]; linarith)
  have := (hsupp this).1
  linarith

/-- `φ_Y` is an admissible Kuznetsov test function. -/
lemma kuzTest_scale {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) {Y : ℝ} (hY : 0 < Y) :
    KuzTest (fun x => w (x / Y)) := by
  have hsub : Function.support (fun x => w (x / Y)) ⊆ Set.Icc Y (2 * Y) := by
    intro x hx
    obtain ⟨a, b⟩ := hsupp hx
    exact ⟨by rwa [le_div_iff₀ hY, one_mul] at a, by rwa [div_le_iff₀ hY] at b⟩
  refine ⟨(hw.comp (contDiff_id.div_const Y)).of_le (WithTop.coe_le_coe.mpr le_top),
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub, ?_⟩
  intro x hx
  have := (closure_minimal hsub isClosed_Icc) hx
  exact lt_of_lt_of_le hY this.1

end Goldbach1745928.V7.Spectral
