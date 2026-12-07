import Goldbach1745928.V7.Upper.BoxLimit7

/-!
# V7 §4, limit of the four-mark density: the small-cutoff comparison terms
-/

open Finset MeasureTheory Set Filter Topology

namespace Goldbach1745928.V7.Upper

open Transfer Sieve

theorem markedDensity_congr {r : ℕ} {Φ Ψ : ℝ → ℝ} {D : Set (Fin r → ℝ)} (hD : MeasurableSet D)
    {z T : (Fin r → ℝ) → ℝ} (h : ∀ t ∈ D, Φ ((T t - ∑ i, t i) / z t) = Ψ ((T t - ∑ i, t i) / z t)) :
    markedDensity Φ D z T = markedDensity Ψ D z T := by
  unfold markedDensity
  congr 1
  exact setIntegral_congr_fun hD fun t ht => by simp only [h t ht]

/-- Comparison of two caps at the small cutoff `h`. -/
theorem abs_md_sub_le {r : ℕ} {Φ : ℝ → ℝ} (hΦc : Continuous Φ) (hΦb : ∀ s, |Φ s| ≤ 1) {h : ℝ}
    (hh : 0 < h) {D : Set (Fin r → ℝ)} (hD : MeasurableSet D) (hDb : D ⊆ hbox r h)
    {T T' : (Fin r → ℝ) → ℝ} (hT : Measurable T) (hT' : Measurable T') {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ t ∈ D, |Φ ((T t - ∑ i, t i) / h) - Φ ((T' t - ∑ i, t i) / h)| ≤ δ) :
    |markedDensity Φ D (fun _ => h) T - markedDensity Φ D (fun _ => h) T'| ≤
      4 * (δ / h ^ (r + 1)) := by
  simp only [markedDensity_eq]
  rw [← mul_sub, ← integral_sub (integrableOn_mdI hΦc hΦb measurable_const hT hh hD hDb
    fun _ _ => le_rfl) (integrableOn_mdI hΦc hΦb measurable_const hT' hh hD hDb fun _ _ => le_rfl),
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  gcongr
  have hfin : volume D < ⊤ := (measure_mono hDb).trans_lt (volume_hbox_lt_top r h)
  have key : ‖∫ t in D, (mdI Φ (fun _ => h) T t - mdI Φ (fun _ => h) T' t)‖ ≤
      δ / h ^ (r + 1) * volume.real D := by
    refine norm_setIntegral_le_of_norm_le_const hfin fun t ht => ?_
    have hp := prod_ge_pow hh (hDb ht)
    have hpos : 0 < h * ∏ i, t i := mul_pos hh (lt_of_lt_of_le (by positivity) hp)
    have hle : h ^ (r + 1) ≤ h * ∏ i, t i := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left hp hh.le
    rw [Real.norm_eq_abs]
    simp only [mdI]
    rw [← sub_div, abs_div, abs_of_pos hpos]
    exact div_le_div₀ hδ (hd t ht) (by positivity) hle
  rw [Real.norm_eq_abs] at key
  have := volume_real_le_one hh.le hDb
  have : 0 ≤ δ / h ^ (r + 1) := by positivity
  refine key.trans ?_
  nlinarith

theorem rho_add_two_le_vCap {t : ℝ} (_h0 : 0 ≤ t) (h1 : t ≤ ρU) : ρU + 2 * t ≤ vCap t := by
  unfold vCap ρU at *
  refine le_min (le_min ?_ ?_) ?_ <;> linarith

theorem bl_vCap_le_T3Cap (x y z : ℝ) : vCap x ≤ T3Cap x y z := by
  unfold T3Cap
  split_ifs
  · unfold VCap
    exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact le_rfl

/-- The exponential bound for the profile differences at cutoff `h`. -/
noncomputable def expErr (h : ℝ) : ℝ := 2 * (Real.exp 2 * Real.exp (-(ρU / h)))

theorem expErr_nonneg (h : ℝ) : 0 ≤ expErr h := by unfold expErr; positivity

theorem expErr_div_le {h : ℝ} (hh : 0 < h) : expErr h / h ^ 3 ≤ 48 * Real.exp 2 / ρU ^ 4 * h := by
  have hρ : (0:ℝ) < ρU := by norm_num [ρU]
  have he := exp_neg_le_pow (div_pos hρ hh)
  unfold expErr
  rw [div_le_iff₀ (by positivity)]
  have : 24 / (ρU / h) ^ 4 = 24 * h ^ 4 / ρU ^ 4 := by field_simp
  rw [this] at he
  have h2 := Real.exp_pos 2
  calc 2 * (Real.exp 2 * Real.exp (-(ρU / h))) ≤ 2 * (Real.exp 2 * (24 * h ^ 4 / ρU ^ 4)) := by
        gcongr
    _ = 48 * Real.exp 2 / ρU ^ 4 * h * h ^ 3 := by ring

/-- The three small-cutoff comparisons with the reference cap `Θ`. -/
theorem small_terms_le {h ρ' : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 1000) (hρ : ρ' < ρU) :
    |(markedDensity Ft (univ : Set (Fin 0 → ℝ)) (fun _ => h) (fun _ => 49 / 100) -
        markedDensity Ft (univ : Set (Fin 0 → ℝ)) (fun _ => h) (fun _ => ΘU)) -
      (markedDensity vf (oneD h ρ') (fun _ => h) (fun t => vCap (t 0)) -
        markedDensity vf (oneD h ρ') (fun _ => h) (fun _ => ΘU)) +
      (markedDensity Ft (twoD h ρ') (fun _ => h) (fun t => vCap (t 0)) -
        markedDensity Ft (twoD h ρ') (fun _ => h) (fun _ => ΘU))| ≤ 12 * (expErr h / h ^ 3) := by
  have hρv : ρU = 19 / 96 := rfl
  have hΘv : ΘU = 299 / 500 := rfl
  have hρ1 : ρ' ≤ 1 := by linarith
  have hs : 1 ≤ ρU / h := by rw [le_div_iff₀ hh]; linarith
  have hd : ∀ X, ρU ≤ X → ρU / h ≤ X / h := fun X hX => div_le_div_of_nonneg_right hX hh.le
  have hv0 : Measurable (fun t : Fin 1 → ℝ => vCap (t 0)) :=
    continuous_vCap.measurable.comp (measurable_pi_apply 0)
  have hv1 : Measurable (fun t : Fin 2 → ℝ => vCap (t 0)) :=
    continuous_vCap.measurable.comp (measurable_pi_apply 0)
  have E0 := abs_md_sub_le continuous_Ft abs_Ft_le hh MeasurableSet.univ (univ_sub_hbox h)
    (measurable_const (a := (49 / 100 : ℝ))) (measurable_const (a := ΘU)) (expErr_nonneg h)
    fun t _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      exact abs_Ft_sub_le hs (hd _ (by linarith)) (hd _ (by linarith))
  have E1 := abs_md_sub_le continuous_vf abs_vf_le hh bl_measurableSet_oneD (oneD_sub hρ1)
    hv0 (measurable_const (a := ΘU)) (expErr_nonneg h)
    fun t ht => by
      obtain ⟨a, b⟩ := ht
      have := rho_add_two_le_vCap (t := t 0) (by linarith) (by linarith)
      simp only [Fin.sum_univ_one]
      exact abs_vf_sub_le hs (hd _ (by linarith)) (hd _ (by linarith))
  have E2 := abs_md_sub_le continuous_Ft abs_Ft_le hh bl_measurableSet_twoD (twoD_sub hρ1)
    hv1 (measurable_const (a := ΘU)) (expErr_nonneg h)
    fun t ht => by
      obtain ⟨a, b, c⟩ := ht
      have := rho_add_two_le_vCap (t := t 0) (by linarith) (by linarith)
      simp only [Fin.sum_univ_two]
      exact abs_Ft_sub_le hs (hd _ (by linarith)) (hd _ (by linarith))
  have he := expErr_nonneg h
  have p1 : expErr h / h ^ (0 + 1) ≤ expErr h / h ^ 3 :=
    div_le_div_of_nonneg_left he (by positivity) (pow_le_pow_of_le_one hh.le (by linarith) (by norm_num))
  have p2 : expErr h / h ^ (1 + 1) ≤ expErr h / h ^ 3 :=
    div_le_div_of_nonneg_left he (by positivity) (pow_le_pow_of_le_one hh.le (by linarith) (by norm_num))
  have p3 : expErr h / h ^ (2 + 1) = expErr h / h ^ 3 := rfl
  have := abs_sub _ _ |>.trans (add_le_add E0 E1)
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add ((abs_sub _ _).trans (add_le_add E0 E1)) E2
    _ ≤ _ := by linarith

end Goldbach1745928.V7.Upper
