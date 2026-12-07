import Goldbach1745928.V7.Transfer.LowerFLGrid
import Goldbach1745928.V7.Transfer.LowerFLCert
import Goldbach1745928.V7.Sieve.Profiles

/-!
# Fundamental-lemma certificate: analytic inputs

* `exists_xi`: a small `ξ` with `e^{-a/ξ} ≤ min(c₁, c₂ ξ)`.
* `flPiece_exps_le`: the exponent list of an FL piece is dominated by `b + τ, ε` once
  `N^τ ≥ 2`.
* `integral_le_grid`: `∫_K 1/∏t ≤ ∑_{grid} ∏ log(b/a) + η`.
* `tendsto_grid_density`: the prime-cell densities of the grid boxes converge.
-/

open MeasureTheory Set Filter Finset
open scoped Topology ENNReal Classical

namespace Goldbach1745928.V7.Transfer

theorem exists_xi {a c₁ c₂ ξ₀ : ℝ} (ha : 0 < a) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hξ₀ : 0 < ξ₀) :
    ∃ ξ > 0, ξ ≤ ξ₀ ∧ Real.exp (-(a / ξ)) ≤ c₁ ∧ Real.exp (-(a / ξ)) ≤ c₂ * ξ := by
  have h1 : Tendsto (fun x : ℝ => x * Real.exp (-a * x)) atTop (𝓝 0) := by
    have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := this.comp (tendsto_id.const_mul_atTop ha)
    have h3 := h2.div_const a
    simp only [zero_div] at h3
    refine h3.congr fun x => ?_
    simp only [Function.comp, pow_one, id]
    field_simp
  obtain ⟨x, hx⟩ := ((h1.eventually (gt_mem_nhds (lt_min hc₁ hc₂))).and
    (eventually_ge_atTop (max 1 (1 / ξ₀)))).exists
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx.2
  have hx0 : 0 < x := by linarith
  have he : Real.exp (-(a / (1 / x))) = Real.exp (-a * x) := by congr 1; field_simp
  have hpos := Real.exp_pos (-a * x)
  refine ⟨1 / x, by positivity, ?_, ?_, ?_⟩
  · have := (le_max_right _ _).trans hx.2
    rw [div_le_iff₀ hx0]; rw [div_le_iff₀ hξ₀] at this; linarith
  · rw [he]
    have : x * Real.exp (-a * x) < c₁ := hx.1.trans_le (min_le_left _ _)
    nlinarith
  · rw [he, mul_one_div, le_div_iff₀ hx0]
    have : x * Real.exp (-a * x) < c₂ := hx.1.trans_le (min_le_right _ _)
    linarith [mul_comm x (Real.exp (-a * x))]

theorem forall₂_ofFn {r : ℕ} {f g : Fin r → ℝ} (h : ∀ i, f i ≤ g i) :
    List.Forall₂ (· ≤ ·) (List.ofFn f) (List.ofFn g) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  exact h _

/-- The exponent list of an FL piece is dominated by `(b + τ, ε)`. -/
theorem flPiece_exps_le {r N : ℕ} (hN : 1 < N) {ξ ε : ℝ} {D : ℕ} (B : EBox r) {τ : ℝ}
    (hτ : 2 ≤ (N : ℝ) ^ τ) (hb0 : ∀ i, 0 ≤ B.b i) :
    List.Forall₂ (· ≤ ·) ((flPiece N ξ D ε B).exps N) (List.ofFn (fun i => B.b i + τ) ++ [ε]) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hl : 0 < Real.log N := Real.log_pos hN1
  unfold Piece.exps
  refine List.rel_append ?_ (List.Forall₂.cons le_rfl List.Forall₂.nil)
  simp only [flPiece, EBox.cells, List.map_ofFn]
  refine forall₂_ofFn fun i => ?_
  simp only [Function.comp, expCell]
  rw [div_le_iff₀ hl]
  have hx1 : 1 ≤ (N : ℝ) ^ B.b i := Real.one_le_rpow hN1.le (hb0 i)
  have h1 : ((⌊(N : ℝ) ^ B.b i⌋₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (B.b i + τ) := by
    rw [Real.rpow_add (by linarith)]
    push_cast
    have := Nat.floor_le (show 0 ≤ (N : ℝ) ^ B.b i by linarith)
    nlinarith
  calc Real.log ((⌊(N : ℝ) ^ B.b i⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ (B.b i + τ)) :=
        Real.log_le_log (by positivity) h1
    _ = (B.b i + τ) * Real.log N := Real.log_rpow (by linarith) _

theorem continuousOn_inv_prod {r : ℕ} {K : Set (Fin r → ℝ)} {h : ℝ} (hh : 0 < h)
    (hKh : ∀ t ∈ K, ∀ i, h ≤ t i) : ContinuousOn (fun t : Fin r → ℝ => 1 / ∏ i, t i) K := by
  refine continuousOn_const.div (continuous_finsetProd _ fun i _ => continuous_apply i).continuousOn
    fun t ht => (Finset.prod_pos fun i _ => hh.trans_le (hKh t ht i)).ne'

theorem inv_prod_le {r : ℕ} {h : ℝ} (hh : 0 < h) {t : Fin r → ℝ} (ht : ∀ i, h ≤ t i) :
    0 < 1 / ∏ i, t i ∧ 1 / ∏ i, t i ≤ 1 / h ^ r := by
  have hp : h ^ r ≤ ∏ i, t i := by
    simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ => h) (fun _ _ => hh.le)
      fun i _ => ht i
  exact ⟨one_div_pos.mpr (Finset.prod_pos fun i _ => hh.trans_le (ht i)),
    one_div_le_one_div_of_le (by positivity) hp⟩

/-- `∫_K 1/∏t ≤ ∑_{grid} ∏ log(b/a) + η`. -/
theorem integral_le_grid {r : ℕ} {K : Set (Fin r → ℝ)} (hK : IsCompact K)
    (hKf : volume (frontier K) = 0) {h : ℝ} (hh : 0 < h)
    (hKh : ∀ t ∈ K, ∀ i, h ≤ t i ∧ t i ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, 0 < n ∧ ∫ t in K, (1 / ∏ i, t i) ≤
      (∑ j ∈ gridSel n K, ∏ i, Real.log ((gridBox n j).b i / (gridBox n j).a i)) + η := by
  set w : (Fin r → ℝ) → ℝ := fun t => 1 / ∏ i, t i
  obtain ⟨n, hn, hvol⟩ := exists_grid_boxes hK hKf
    (fun t ht i => ⟨hh.trans_le (hKh t ht i).1, (hKh t ht i).2⟩)
    (ENNReal.ofReal_pos.mpr (show 0 < η * h ^ r / 2 by positivity))
  refine ⟨n, hn, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set U := ⋃ j ∈ gridSel n K, (gridBox n j).set
  have hUK : U ⊆ K := Set.iUnion₂_subset fun j hj => gridBox_set_sub hn hj
  have hwK : IntegrableOn w K := (continuousOn_inv_prod hh fun t ht i => (hKh t ht i).1).integrableOn_compact hK
  have hUm : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun j _ => (gridBox n j).measurableSet
  have hsplit : ∫ t in K, w t = (∫ t in U, w t) + ∫ t in K \ U, w t := by
    have := setIntegral_union (μ := volume) (f := w) Set.disjoint_sdiff_right
      (hK.isClosed.measurableSet.diff hUm) (hwK.mono_set hUK) (hwK.mono_set Set.sdiff_subset)
    rw [Set.union_sdiff_cancel hUK] at this
    exact this
  have hU : ∫ t in U, w t = ∑ j ∈ gridSel n K, ∏ i, Real.log ((gridBox n j).b i / (gridBox n j).a i) := by
    rw [integral_biUnion_finset _ (fun j _ => (gridBox n j).measurableSet)
      (fun j _ j' _ hne => gridBox_disjoint hn hne) (fun j hj => hwK.mono_set (gridBox_set_sub hn hj))]
    refine Finset.sum_congr rfl fun j hj => integral_box_inv_prod _ (fun i => ?_) (fun i => ?_)
    · have : (fun i => (j i : ℝ) / n) ∈ K := gridSel_sub hj fun i =>
        ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hn'.le⟩
      exact hh.trans_le (hKh _ this i).1
    · exact div_le_div_of_nonneg_right (by linarith) hn'.le
  have hfin : volume (K \ U) < ⊤ := (measure_mono Set.sdiff_subset).trans_lt hK.measure_lt_top
  have hb := norm_setIntegral_le_of_norm_le_const_ae' (f := w) (C := 1 / h ^ r) hfin
    (Filter.Eventually.of_forall fun t ht => by
      obtain ⟨h1, h2⟩ := inv_prod_le hh fun i => (hKh t ht.1 i).1
      rw [Real.norm_of_nonneg h1.le]; exact h2)
  have hv : volume.real (K \ U) ≤ η * h ^ r / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hvol.le
  have e1 := (abs_le.mp (by simpa [Real.norm_eq_abs] using hb)).2
  have e2 : 1 / h ^ r * volume.real (K \ U) ≤ η / 2 := by
    calc 1 / h ^ r * volume.real (K \ U) ≤ 1 / h ^ r * (η * h ^ r / 2) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ = η / 2 := by field_simp
  have e1' : ∫ x in K \ U, w x ≤ 1 / h ^ r * volume.real (K \ U) := by rw [one_div]; exact e1
  show ∫ t in K, w t ≤ _
  linarith

theorem tendsto_grid_density {r : ℕ} {ι : Type*} (s : Finset ι) (g : ι → EBox r)
    (ha : ∀ j ∈ s, ∀ i, 0 < (g j).a i ∧ (g j).a i ≤ (g j).b i) :
    Tendsto (fun N : ℕ => ∑ j ∈ s, ∏ i, ∑ p ∈ PrimeReciprocalMass.exponentPrimes N ((g j).a i)
        ((g j).b i), PrimeReciprocalMass.localDensity N p) atTop
      (𝓝 (∑ j ∈ s, ∏ i, Real.log ((g j).b i / (g j).a i))) :=
  tendsto_finsetSum _ fun j hj => tendsto_finsetProd _ fun i _ =>
    PrimeReciprocalMass.exponent_local_density_tendsto (ha j hj i).1 (ha j hj i).2

theorem lowerProfile_le_limit {F f : ℝ → ℝ} (hFf : SieveProfiles F f) (s : ℝ) :
    f s ≤ 1 / Sieve.normConst := by
  have hp := Sieve.normConst_pos
  by_cases hs : s ≤ 2
  · rw [hFf.lower_init s hs]; positivity
  · push Not at hs
    rw [hFf.eq_vf]; exact Sieve.vf_le_limit (by linarith)

/-- `I⁻(K, ξ) ≤ (4/(2e^γ ξ)) ∫_K dt/∏t`. -/
theorem markedDensity_fl_le {F f : ℝ → ℝ} (hFf : SieveProfiles F f) {r : ℕ}
    {K : Set (Fin r → ℝ)} (hK : IsCompact K) {h : ℝ} (hh : 0 < h) (hKh : ∀ t ∈ K, ∀ i, h ≤ t i)
    {T : (Fin r → ℝ) → ℝ} (hT : ContinuousOn T K) {ξ : ℝ} (hξ : 0 < ξ) :
    markedDensity f K (fun _ => ξ) T ≤
      4 * (1 / Sieve.normConst / ξ) * ∫ t in K, (1 / ∏ i, t i) := by
  unfold markedDensity
  beta_reduce
  rw [mul_assoc (4 : ℝ), ← integral_const_mul (1 / Sieve.normConst / ξ)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 4)
  have hprod : ∀ t ∈ K, 0 < ∏ i, t i := fun t ht => Finset.prod_pos fun i _ => hh.trans_le (hKh t ht i)
  have hc1 : ContinuousOn (fun t : Fin r → ℝ => f ((T t - ∑ i, t i) / ξ) / (ξ * ∏ i, t i)) K := by
    refine ContinuousOn.div (hFf.lower_cont.comp_continuousOn ?_) ?_ fun t ht => ?_
    · exact ((hT.sub (continuous_finsetSum _ fun i _ => continuous_apply i).continuousOn).div_const ξ)
    · exact continuousOn_const.mul (continuous_finsetProd _ fun i _ => continuous_apply i).continuousOn
    · exact (mul_pos hξ (hprod t ht)).ne'
  have hc2 : ContinuousOn (fun t : Fin r → ℝ => 1 / Sieve.normConst / ξ * (1 / ∏ i, t i)) K :=
    continuousOn_const.mul (continuousOn_inv_prod hh hKh)
  refine setIntegral_mono_on (hc1.integrableOn_compact hK) (hc2.integrableOn_compact hK)
    hK.isClosed.measurableSet fun t ht => ?_
  have hp := hprod t ht
  have hb := lowerProfile_le_limit hFf ((T t - ∑ i, t i) / ξ)
  rw [div_mul_div_comm, mul_one]
  exact div_le_div_of_nonneg_right hb (by positivity)

end Goldbach1745928.V7.Transfer
