import Goldbach1745928.V7.Transfer.LowerCombine
import Goldbach1745928.V7.Transfer.LowerDefs
import Goldbach1745928.V7.Transfer.LowerFLProof
import Goldbach1745928.V7.Transfer.LowerDensity
import Goldbach1745928.V7.Transfer.LowerLegal
import Goldbach1745928.V7.Transfer.LocalLegal
import Goldbach1745928.V7.Transfer.LowerApprox
import Goldbach1745928.V7.Sieve.Profiles

/-!
# V7 §3, lower half: `exists_lowerCertified` via one Buchstab step

On a compact inner piece `K` of the lower domain (off the walls, residual parameter
`≥ 2 + c`), the Buchstab identity
`markCount(K, z) = markCount(K, ξ) - markCount(D', y)` and
`I⁻(K, z) = I⁻(K, ξ) - I⁺(D', y)` reduce the lower certificate to
* `exists_flCertified`: the fundamental-lemma lower certificate at the small constant
  cutoff `ξ` (mark cells × lower Rosser weight on primes `< N^ξ`), and
* `exists_upperCertified` for the derived rank-`r+1` term `D' = {(t,y) : ξ ≤ y < z(t)}`
  (`derived_regular`, `derived_upperHyp`).
-/

open Finset MeasureTheory
open scoped Classical

namespace Goldbach1745928.V7.Transfer

/-- The Buchstab-derived upper term of rank `r + 1`. -/
def derivedTerm {r : ℕ} (K : Set (Fin r → ℝ)) (z : (Fin r → ℝ) → ℝ) (ξ : ℝ)
    (T : (Fin r → ℝ) → ℝ) : MarkedTerm (r + 1) :=
  ⟨derivedD K z ξ, lastCoord, fun t' => T (Fin.init t'), ∅⟩

theorem exists_pos_le_finset {α : Type*} (s : Finset α) (g : α → ℝ) (hg : ∀ a ∈ s, 0 < g a) :
    ∃ δ > 0, ∀ a ∈ s, δ ≤ g a := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · exact ⟨s.inf' hne g, (Finset.lt_inf'_iff hne).mpr hg, fun a ha => Finset.inf'_le g ha⟩

/-- Uniform lower legality on a compact set off the walls, by compactness. -/
theorem uniformLowerLegal_of_compact {r k : ℕ} {m : MarkedTerm r} (hlow : m.LowerHyp k)
    {K : Set (Fin r → ℝ)} (hK : IsCompact K) (hsub : K ⊆ m.D \ m.W)
    (hact : ∀ t ∈ K, 2 * m.z t < m.T t - ∑ i, t i) (hT : ContinuousOn m.T K)
    (hz : ContinuousOn m.z K) :
    UniformLowerLegal k K m.z m.T := by
  intro lam hlam
  have H : ∀ t ∈ K, ∃ δ₀ > 0, ∃ ρ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t₁ ∈ K, dist t₁ t < ρ →
      ∀ t', dist t' t₁ < ρ →
        LegalLevel δ k false (m.T t₁ - lam) (List.ofFn t') (m.z t₁ + ρ) := by
    intro t ht
    obtain ⟨δ₀, hδ₀, O, hO, hleg⟩ := hlow.legal t (hsub ht) (hact t ht) (lam / 2) (by linarith)
    obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.mp hO
    have hevT : ∀ᶠ s in nhdsWithin t K, m.T s < m.T t + lam / 2 :=
      (hT t ht).eventually (gt_mem_nhds (by linarith))
    have hevz : ∀ᶠ s in nhdsWithin t K, m.z s < m.z t + δ₀ / 2 :=
      (hz t ht).eventually (gt_mem_nhds (by linarith))
    obtain ⟨ε₂, hε₂, hV⟩ := Metric.mem_nhdsWithin_iff.mp (hevT.and hevz)
    set ρ := min (min (ε₁ / 2) ε₂) (δ₀ / 2)
    have hρ : 0 < ρ := lt_min (lt_min (by linarith) hε₂) (by linarith)
    refine ⟨δ₀, hδ₀, ρ, hρ, fun δ hδ hδle t₁ ht₁ hd₁ t' hd' => ?_⟩
    have hρ1 : ρ ≤ ε₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hρ2 : ρ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hρ3 : ρ ≤ δ₀ / 2 := min_le_right _ _
    obtain ⟨hT1, hz1⟩ := hV ⟨Metric.mem_ball.mpr (hd₁.trans_le hρ2), ht₁⟩
    have ht'O : t' ∈ O := hball (Metric.mem_ball.mpr (by
      linarith [dist_triangle t' t₁ t]))
    exact LegalLevel.mono (by linarith) (LegalLevel.anti_cutoff (by linarith) (hleg δ hδ hδle t' ht'O))
  choose δf hδf ρf hρf hleg using H
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' (fun t _ => Metric.ball t (ρf t ‹_›))
    fun t ht => Metric.ball_mem_nhds t (hρf t ht)
  obtain ⟨δ₀, hδ₀, hle⟩ := exists_pos_le_finset s (fun x => δf x.1 x.2) fun x _ => hδf x.1 x.2
  obtain ⟨ρ, hρ, hρle⟩ := exists_pos_le_finset s (fun x => ρf x.1 x.2) fun x _ => hρf x.1 x.2
  refine ⟨δ₀, hδ₀, ρ, hρ, fun δ hδ hδle t ht t' ht' => ?_⟩
  obtain ⟨x, hx, htx⟩ := Set.mem_iUnion₂.mp (hs ht)
  exact LegalLevel.anti_cutoff (by linarith [hρle x hx])
    (hleg x.1 x.2 δ hδ (hδle.trans (hle x hx)) t ht (Metric.mem_ball.mp htx) t'
      (ht'.trans_le (hρle x hx)))

/-- The integrand of `markedDensity Φ m.D m.z m.T`. -/
noncomputable def termIntegrand {r : ℕ} (Φ : ℝ → ℝ) (m : MarkedTerm r) (t : Fin r → ℝ) : ℝ :=
  Φ ((m.T t - ∑ i, t i) / m.z t) / (m.z t * ∏ i, t i)

theorem lowerProfile_bounds {F f : ℝ → ℝ} (hFf : SieveProfiles F f) (s : ℝ) :
    0 ≤ f s ∧ f s ≤ 1 / Sieve.normConst := by
  rw [hFf.eq_vf]
  by_cases hs : s ≤ 2
  · have := hFf.lower_init s hs
    rw [hFf.eq_vf] at this
    rw [this]; exact ⟨le_rfl, by have := Sieve.normConst_pos; positivity⟩
  · push Not at hs
    exact ⟨Sieve.vf_nonneg (by linarith), Sieve.vf_le_limit (by linarith)⟩

theorem lowerProfile_mono {F f : ℝ → ℝ} (hFf : SieveProfiles F f) {s a : ℝ} (hsa : s ≤ a) :
    f s ≤ f a := by
  by_cases hs : s ≤ 2
  · rw [hFf.lower_init s hs]; exact (lowerProfile_bounds hFf a).1
  · push Not at hs
    rw [hFf.eq_vf]
    exact Sieve.monotoneOn_vf (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hsa

theorem term_denom_ge {r : ℕ} {m : MarkedTerm r} {h : ℝ} (hreg : m.Regular h) {t : Fin r → ℝ}
    (ht : t ∈ m.D) : h * h ^ r ≤ m.z t * ∏ i, t i := by
  have hh := hreg.h_pos
  have hz := (hreg.cutoff t ht).1
  have hp : h ^ r ≤ ∏ i, t i := by
    have := Finset.prod_le_prod (s := Finset.univ) (f := fun _ => h) (g := t)
      (fun _ _ => hh.le) (fun i _ => ((hreg.mem t ht).2 i).1)
    simpa using this
  exact mul_le_mul hz hp (by positivity) (hh.le.trans hz)

theorem termIntegrand_le {F f : ℝ → ℝ} (hFf : SieveProfiles F f) {r : ℕ} {m : MarkedTerm r}
    {h : ℝ} (hreg : m.Regular h) {t : Fin r → ℝ} (ht : t ∈ m.D) {a : ℝ}
    (hs : (m.T t - ∑ i, t i) / m.z t ≤ a) :
    0 ≤ termIntegrand f m t ∧ termIntegrand f m t ≤ f a / (h * h ^ r) := by
  have hd := term_denom_ge hreg ht
  have hh := hreg.h_pos
  have hpos : 0 < h * h ^ r := by positivity
  have hb := lowerProfile_bounds hFf ((m.T t - ∑ i, t i) / m.z t)
  refine ⟨div_nonneg hb.1 (hpos.le.trans hd), ?_⟩
  calc termIntegrand f m t ≤ f a / (m.z t * ∏ i, t i) :=
        div_le_div_of_nonneg_right (lowerProfile_mono hFf hs) (hpos.le.trans hd)
    _ ≤ f a / (h * h ^ r) :=
        div_le_div_of_nonneg_left (lowerProfile_bounds hFf a).1 hpos hd

theorem termIntegrand_le_const {F f : ℝ → ℝ} (hFf : SieveProfiles F f) {r : ℕ}
    {m : MarkedTerm r} {h : ℝ} (hreg : m.Regular h) {t : Fin r → ℝ} (ht : t ∈ m.D) :
    ‖termIntegrand f m t‖ ≤ 1 / Sieve.normConst / (h * h ^ r) := by
  have hd := term_denom_ge hreg ht
  have hh := hreg.h_pos
  have hpos : 0 < h * h ^ r := by positivity
  have hb := lowerProfile_bounds hFf ((m.T t - ∑ i, t i) / m.z t)
  unfold termIntegrand
  rw [Real.norm_of_nonneg (div_nonneg hb.1 (hpos.le.trans hd))]
  calc _ ≤ 1 / Sieve.normConst / (m.z t * ∏ i, t i) :=
        div_le_div_of_nonneg_right hb.2 (hpos.le.trans hd)
    _ ≤ _ := div_le_div_of_nonneg_left (by have := Sieve.normConst_pos; positivity) hpos hd

theorem volume_D_lt_top {r : ℕ} {m : MarkedTerm r} {h : ℝ} (hreg : m.Regular h) :
    volume m.D < ⊤ := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin r → ℝ)) (r := 1)).subset ?_ |>.measure_lt_top
  intro t ht
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have := (hreg.mem t ht).2 i
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hreg.h_pos]

theorem integrableOn_termIntegrand {F f : ℝ → ℝ} (hFf : SieveProfiles F f) {r : ℕ}
    {m : MarkedTerm r} {h : ℝ} (hreg : m.Regular h) :
    IntegrableOn (termIntegrand f m) m.D := by
  have hcont : ContinuousOn (termIntegrand f m) (m.D \ m.W) := by
    refine (hFf.lower_cont.comp_continuousOn ((hreg.T_cont.sub (continuous_finsetSum _
      fun i _ => continuous_apply i).continuousOn).div hreg.z_cont fun t ht =>
        (hreg.h_pos.trans_le (hreg.cutoff t ht.1).1).ne')).div
      (hreg.z_cont.mul (continuous_finsetProd _ fun i _ => continuous_apply i).continuousOn) ?_
    intro t ht
    exact (lt_of_lt_of_le (by have := hreg.h_pos; positivity) (term_denom_ge hreg ht.1)).ne'
  have hmeas : AEStronglyMeasurable (termIntegrand f m) (volume.restrict m.D) := by
    rw [← Measure.restrict_congr_set (sdiff_null_ae_eq_self hreg.walls_null)]
    exact hcont.aestronglyMeasurable (hreg.measurable.diff hreg.walls_closed.measurableSet)
  have : IsFiniteMeasure (volume.restrict m.D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_D_lt_top hreg⟩
  exact Integrable.of_bound hmeas (1 / Sieve.normConst / (h * h ^ r))
    ((ae_restrict_iff' hreg.measurable).mpr (Filter.Eventually.of_forall fun t ht =>
      termIntegrand_le_const hFf hreg ht))

/-- **Inner approximation** (V7 §3.10, strips and walls): a compact piece off the
walls where the residual parameter is at least `2 + c`, with uniform legality. -/
theorem exists_goodLowerPiece {F f : ℝ → ℝ} (hFf : SieveProfiles F f) {h : ℝ} {k r : ℕ}
    {m : MarkedTerm r} (hreg : m.Regular h) (hlow : m.LowerHyp k) {η : ℝ} (hη : 0 < η) :
    ∃ K c, GoodLowerPiece f m k η K c := by
  have hh := hreg.h_pos
  have hnc := Sieve.normConst_pos
  set B := 1 / Sieve.normConst / (h * h ^ r) with hBdef
  have hhr : 0 < h * h ^ r := by positivity
  have hB : 0 ≤ B := by positivity
  set V := volume.real m.D with hVdef
  have hV : 0 ≤ V := measureReal_nonneg
  set ε₁ := η * (h * h ^ r) / (8 * (V + 1)) with hε₁def
  have hε₁ : 0 < ε₁ := by positivity
  have hf2 : f 2 = 0 := hFf.lower_init 2 le_rfl
  obtain ⟨ρ, hρ, hρf⟩ := Metric.continuousAt_iff.mp (hFf.lower_cont.continuousAt (x := 2)) ε₁ hε₁
  set c := ρ / 4 with hcdef
  have hc : 0 < c := by positivity
  have hfc : f (2 + 2 * c) < ε₁ := by
    have := hρf (x := 2 + 2 * c) (by
      rw [Real.dist_eq, show 2 + 2 * c - 2 = 2 * c by ring, abs_of_pos (by positivity)]
      linarith)
    rw [Real.dist_eq, hf2, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  set U := (interior m.D \ m.W) ∩ {t | (2 + 2 * c) * m.z t < m.T t - ∑ i, t i} with hUdef
  have hO : IsOpen (interior m.D \ m.W) := isOpen_interior.sdiff hreg.walls_closed
  have hUo : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hDW : m.D \ m.W ∈ nhds t :=
      Filter.mem_of_superset (hO.mem_nhds ht.1) (Set.sdiff_subset_sdiff_left interior_subset)
    have hzc : ContinuousAt m.z t := hreg.z_cont.continuousAt hDW
    have hTc : ContinuousAt m.T t := hreg.T_cont.continuousAt hDW
    have hg : ContinuousAt (fun s => m.T s - ∑ i, s i - (2 + 2 * c) * m.z s) t :=
      (hTc.sub (continuous_finsetSum _ fun i _ => continuous_apply i).continuousAt).sub
        (continuousAt_const.mul hzc)
    have ht2 : (2 + 2 * c) * m.z t < m.T t - ∑ i, t i := ht.2
    have hev := hg.eventually (lt_mem_nhds (show (0 : ℝ) < _ by linarith))
    filter_upwards [hO.mem_nhds ht.1, hev] with s hs1 hs2
    exact ⟨hs1, by show (2 + 2 * c) * m.z s < m.T s - ∑ i, s i; linarith⟩
  have hUD : U ⊆ m.D := fun t ht => interior_subset ht.1.1
  have hUf : volume U ≠ ⊤ := ((measure_mono hUD).trans_lt (volume_D_lt_top hreg)).ne
  set ε₂ := η / (8 * (B + 1)) with hε₂def
  have hε₂ : 0 < ε₂ := by positivity
  obtain ⟨K, hKU, hKc, hKf, hKv⟩ := exists_inner_compact_null_frontier hUo hUf
    (ε := ENNReal.ofReal ε₂) (ENNReal.ofReal_pos.mpr hε₂).ne'
  have hKD : K ⊆ m.D \ m.W := fun t ht => ⟨hUD (hKU ht), (hKU ht).1.2⟩
  have hsepK : ∀ t ∈ K, (2 + 2 * c) * m.z t < m.T t - ∑ i, t i := fun t ht => (hKU ht).2
  have hzK : ∀ t ∈ K, h ≤ m.z t := fun t ht => (hreg.cutoff t (hKD ht).1).1
  refine ⟨K, c,
    { sub := fun t ht => (hKD ht).1
      compact := hKc
      frontier_null := hKf
      c_pos := hc
      sep := fun t ht => by nlinarith [hsepK t ht, hzK t ht]
      z_cont := hreg.z_cont.mono hKD
      T_cont := hreg.T_cont.mono hKD
      dens := ?_
      legal := uniformLowerLegal_of_compact hlow hKc hKD
        (fun t ht => by nlinarith [hsepK t ht, hzK t ht]) (hreg.T_cont.mono hKD)
        (hreg.z_cont.mono hKD) }⟩
  have hint := integrableOn_termIntegrand hFf hreg
  show 4 * (∫ t in m.D, termIntegrand f m t) - η ≤ 4 * ∫ t in K, termIntegrand f m t
  have hsplit := setIntegral_sdiff hKc.isClosed.measurableSet hint
    (fun t ht => (hKD ht).1)
  have hsplit2 := integral_inter_add_sdiff (f := termIntegrand f m) (s := m.D \ K) (μ := volume)
    hUo.measurableSet (hint.mono_set (Set.sdiff_subset (t := K)))
  have hfin : ∀ S ⊆ m.D, volume S < ⊤ := fun S hS =>
    (measure_mono hS).trans_lt (volume_D_lt_top hreg)
  have b1 := norm_setIntegral_le_of_norm_le_const_ae' (f := termIntegrand f m) (C := B)
    (hfin ((m.D \ K) ∩ U) (fun t ht => ht.1.1))
    (Filter.Eventually.of_forall fun t ht => termIntegrand_le_const hFf hreg ht.1.1)
  have hv1 : volume.real ((m.D \ K) ∩ U) ≤ ε₂ := by
    refine ENNReal.toReal_le_of_le_ofReal hε₂.le ?_
    exact (measure_mono (show (m.D \ K) ∩ U ⊆ U \ K from fun t ht => ⟨ht.2, ht.1.2⟩)).trans hKv.le
  have hN : volume (frontier m.D ∪ m.W) = 0 := measure_union_null hreg.frontier_null hreg.walls_null
  have b2 := norm_setIntegral_le_of_norm_le_const_ae' (f := termIntegrand f m)
    (C := ε₁ / (h * h ^ r)) (hfin ((m.D \ K) \ U) (fun t ht => ht.1.1)) (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with t hN' ht
      have htD : t ∈ m.D := ht.1.1
      have htI : t ∈ interior m.D := by
        by_contra hI
        exact hN' (Or.inl ⟨subset_closure htD, hI⟩)
      have htW : t ∉ m.W := fun hW => hN' (Or.inr hW)
      have hnot : ¬ ((2 + 2 * c) * m.z t < m.T t - ∑ i, t i) := fun hlt => ht.2 ⟨⟨htI, htW⟩, hlt⟩
      have hz0 : 0 < m.z t := hh.trans_le (hreg.cutoff t htD).1
      have hs : (m.T t - ∑ i, t i) / m.z t ≤ 2 + 2 * c := by
        rw [div_le_iff₀ hz0]; linarith
      obtain ⟨g0, g1⟩ := termIntegrand_le hFf hreg htD hs
      rw [Real.norm_of_nonneg g0]
      exact g1.trans (div_le_div_of_nonneg_right hfc.le hhr.le))
  have hv2 : volume.real ((m.D \ K) \ U) ≤ V :=
    measureReal_mono (fun t ht => ht.1.1) (volume_D_lt_top hreg).ne
  have e1 := (abs_le.mp (by simpa [Real.norm_eq_abs] using b1)).2
  have e2 := (abs_le.mp (by simpa [Real.norm_eq_abs] using b2)).2
  have c1 : B * volume.real ((m.D \ K) ∩ U) ≤ η / 8 := by
    calc B * volume.real ((m.D \ K) ∩ U) ≤ B * ε₂ := mul_le_mul_of_nonneg_left hv1 hB
      _ = η / 8 * (B / (B + 1)) := by rw [hε₂def]; field_simp
      _ ≤ η / 8 := mul_le_of_le_one_right (by positivity)
          (div_le_one_of_le₀ (by linarith) (by positivity))
  have c2 : ε₁ / (h * h ^ r) * volume.real ((m.D \ K) \ U) ≤ η / 8 := by
    calc ε₁ / (h * h ^ r) * volume.real ((m.D \ K) \ U) ≤ ε₁ / (h * h ^ r) * V :=
          mul_le_mul_of_nonneg_left hv2 (by positivity)
      _ = η / 8 * (V / (V + 1)) := by rw [hε₁def]; field_simp
      _ ≤ η / 8 := mul_le_of_le_one_right (by positivity)
          (div_le_one_of_le₀ (by linarith) (by positivity))
  linarith

/-- **Fundamental-lemma lower certificate** at a small constant cutoff `ξ`
(mark cells inside `K` times the lower Rosser weight for primes `< N^ξ` at level
`N^{ε}`, `ξ ≪ ε`; V7 `lem:restoration` small-prime part). -/
theorem exists_flCertified {F f : ℝ → ℝ} (hFf : SieveProfiles F f) {h : ℝ} {k r : ℕ}
    {m : MarkedTerm r} (hreg : m.Regular h) {η' : ℝ} {K : Set (Fin r → ℝ)} {c : ℝ}
    (P : GoodLowerPiece f m k η' K c) {η : ℝ} (hη : 0 < η) :
    ∃ ξ > 0, ξ ≤ h ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ ε₀ > 0, ∃ M : ℝ, ∃ N₀ : ℕ,
      ∀ N ≥ N₀, Even N →
        ∃ S : LowerSieveData N (flTerm K ξ m.T) f η, Certificate δ ε₀ M k N S.Q S.ρ :=
  exists_flCertified_proved hFf hreg P hη

theorem frontier_derivedD_null {r : ℕ} {K : Set (Fin r → ℝ)} {z : (Fin r → ℝ) → ℝ} {ξ : ℝ}
    (hK : IsCompact K) (hKf : volume (frontier K) = 0) (hz : ContinuousOn z K) :
    volume (frontier (derivedD K z ξ)) = 0 := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) (Fin.last r)
  have mp : MeasurePreserving e (volume : Measure (Fin (r + 1) → ℝ))
      (volume : Measure (ℝ × (Fin r → ℝ))) :=
    measurePreserving_piFinSuccAbove (fun _ => volume) (Fin.last r)
  have he : ∀ t' : Fin (r + 1) → ℝ, e t' = (t' (Fin.last r), Fin.init t') := by
    intro t'; simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]
  set A : Set (ℝ × (Fin r → ℝ)) := Set.univ ×ˢ frontier K
  set B : Set (ℝ × (Fin r → ℝ)) := {ξ} ×ˢ Set.univ
  set G : Set (ℝ × (Fin r → ℝ)) := (Set.univ ×ˢ K) ∩ (fun p => z p.2 - p.1) ⁻¹' {0}
  have hGc : IsClosed G := by
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ (isClosed_univ.prod hK.isClosed)
      isClosed_singleton
    exact (hz.comp continuous_snd.continuousOn fun p hp => hp.2).sub
      continuous_fst.continuousOn
  have hA : volume A = 0 := by
    rw [show (volume : Measure (ℝ × (Fin r → ℝ))) = volume.prod volume from rfl,
      Measure.prod_prod, hKf, mul_zero]
  have hB : volume B = 0 := by
    rw [show (volume : Measure (ℝ × (Fin r → ℝ))) = volume.prod volume from rfl,
      Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hG : volume G = 0 := by
    rw [show (volume : Measure (ℝ × (Fin r → ℝ))) = volume.prod volume from rfl,
      Measure.prod_apply_symm hGc.measurableSet]
    have hs : ∀ t : Fin r → ℝ, volume ((fun y : ℝ => (y, t)) ⁻¹' G) = 0 := by
      intro t
      refine measure_mono_null (fun y hy => ?_) (Real.volume_singleton (a := z t))
      simp only [G, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
        true_and, Set.mem_singleton_iff, sub_eq_zero] at hy
      exact hy.2.symm
    simp [hs]
  have hsub : frontier (derivedD K z ξ) ⊆ e ⁻¹' (A ∪ B ∪ G) := by
    intro t' ht'
    have hC : t' ∈ derivedC K z ξ :=
      closure_minimal (derivedD_subset_C K z ξ) (isCompact_derivedC hK hz).isClosed
        (frontier_subset_closure ht')
    obtain ⟨hK', hy1, hy2⟩ := hC
    by_contra hnot
    simp only [Set.mem_preimage, he, Set.mem_union, A, B, G, Set.mem_prod, Set.mem_univ,
      true_and, and_true, Set.mem_singleton_iff, Set.mem_inter_iff, sub_eq_zero,
      not_or] at hnot
    obtain ⟨⟨hfr, hξne⟩, hgr⟩ := hnot
    have hint : Fin.init t' ∈ interior K := by
      rw [hK.isClosed.frontier_eq] at hfr
      by_contra h; exact hfr ⟨hK', h⟩
    have hyξ : ξ < t' (Fin.last r) := lt_of_le_of_ne hy1 (Ne.symm hξne)
    have hyz : t' (Fin.last r) < z (Fin.init t') :=
      lt_of_le_of_ne hy2 (fun h => hgr ⟨hK', h.symm⟩)
    refine ht'.2 (mem_interior_iff_mem_nhds.mpr ?_)
    have h1 : ∀ᶠ s : Fin (r + 1) → ℝ in nhds t', Fin.init s ∈ interior K :=
      continuous_init.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
    have h2 : ∀ᶠ s : Fin (r + 1) → ℝ in nhds t', ξ < s (Fin.last r) :=
      (continuous_apply (Fin.last r)).continuousAt.eventually (lt_mem_nhds hyξ)
    have hzc : ContinuousAt z (Fin.init t') :=
      hz.continuousAt (mem_interior_iff_mem_nhds.mp hint)
    have hg : ContinuousAt (fun s : Fin (r + 1) → ℝ => z (Fin.init s) - s (Fin.last r)) t' :=
      (hzc.comp continuous_init.continuousAt).sub (continuous_apply _).continuousAt
    have h3 : ∀ᶠ s : Fin (r + 1) → ℝ in nhds t', 0 < z (Fin.init s) - s (Fin.last r) :=
      hg.eventually (lt_mem_nhds (by simpa using hyz))
    filter_upwards [h1, h2, h3] with s a b c'
    exact ⟨interior_subset a, b.le, by linarith⟩
  refine measure_mono_null hsub ?_
  rw [mp.measure_preimage]
  · exact measure_union_null (measure_union_null hA hB) hG
  · exact ((MeasurableSet.univ.prod isClosed_frontier.measurableSet).union
      ((measurableSet_singleton ξ).prod MeasurableSet.univ) |>.union
      hGc.measurableSet).nullMeasurableSet

theorem derived_regular {f : ℝ → ℝ} {h : ℝ} {k r : ℕ} {m : MarkedTerm r} (hreg : m.Regular h)
    {η : ℝ} {K : Set (Fin r → ℝ)} {c : ℝ} (P : GoodLowerPiece f m k η K c) {ξ : ℝ}
    (hξ : 0 < ξ) (hξh : ξ ≤ h) : (derivedTerm K m.z ξ m.T).Regular ξ := by
  have hsum0 : ∀ t ∈ K, 0 ≤ ∑ i, t i := fun t ht =>
    Finset.sum_nonneg fun i _ => hreg.h_pos.le.trans ((hreg.mem t (P.sub ht)).2 i).1
  have hz1 : ∀ t ∈ K, m.z t < 1 := by
    intro t ht
    have h1 := P.sep t ht
    have h2 := hreg.cap_lt t (P.sub ht)
    have h3 := hsum0 t ht
    have h4 := (hreg.cutoff t (P.sub ht)).1
    nlinarith [P.c_pos, hreg.h_pos]
  refine
    { h_pos := hξ
      measurable := measurableSet_derivedD P.compact P.z_cont
      frontier_null := frontier_derivedD_null P.compact P.frontier_null P.z_cont
      mem := fun t' ht' => ?_
      cutoff := fun t' ht' => ?_
      cap_lt := fun t' ht' => hreg.cap_lt _ (P.sub ht'.1)
      walls_closed := isClosed_empty
      walls_null := measure_empty
      z_cont := (continuous_apply _).continuousOn
      T_cont := P.T_cont.comp continuous_init.continuousOn fun _ h => h.1.1 }
  · obtain ⟨hK, hy1, hy2⟩ := ht'
    have hm := hreg.mem _ (P.sub hK)
    have hc := hreg.cutoff _ (P.sub hK)
    refine ⟨?_, fun i => ?_⟩
    · rw [← Fin.snoc_init_self t']
      exact (strictAnti_snoc_iff _ _).mpr ⟨hm.1, fun i => hy2.trans_le (hc.2 i)⟩
    · induction i using Fin.lastCases with
      | last => exact ⟨hy1, (hy2.trans (hz1 _ hK)).le⟩
      | cast i => exact ⟨hξh.trans (hm.2 i).1, (hm.2 i).2⟩
  · obtain ⟨hK, hy1, hy2⟩ := ht'
    have hc := hreg.cutoff _ (P.sub hK)
    refine ⟨hy1, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => exact le_rfl
    | cast i => exact hy2.le.trans (hc.2 i)

theorem derived_legal_at {f : ℝ → ℝ} {h : ℝ} {k r : ℕ} {m : MarkedTerm r}
    (hreg : m.Regular h) {η : ℝ} {K : Set (Fin r → ℝ)} {c : ℝ}
    (P : GoodLowerPiece f m k η K c) {ξ : ℝ} (hξ : 0 < ξ) {lam δ : ℝ}
    (hlam : lam ≤ c * h)
    (hleg : ∀ t ∈ K, LegalLevel δ k false (m.T t - lam) (List.ofFn t) (m.z t))
    {t' : Fin (r + 1) → ℝ} (ht' : t' ∈ derivedD K m.z ξ) :
    LegalLevel δ k true (m.T (Fin.init t') - lam) (List.ofFn t') (t' (Fin.last r)) := by
  obtain ⟨hK, hy1, hy2⟩ := ht'
  have hsep := P.sep _ hK
  have hzh := (hreg.cutoff _ (P.sub hK)).1
  have hc := P.c_pos
  rw [ofFn_succ_last]
  refine legalLevel_upper_of_lower (hleg _ hK) (hξ.trans_le hy1) hy2 ?_
  rw [List.sum_ofFn]
  nlinarith

theorem coord_close {n : ℕ} {u v : Fin n → ℝ} {ρ : ℝ} (h : dist u v < ρ) (i : Fin n) :
    |u i - v i| < ρ := by
  have := (dist_le_pi_dist u v i).trans_lt h
  rwa [Real.dist_eq] at this

/-- **Neighbourhood legality of the derived term** (marks `(t, y)`, lower legality of `t`
converted by one Buchstab step). -/
theorem derived_legal_near {f : ℝ → ℝ} {h : ℝ} {k r : ℕ} {m : MarkedTerm r}
    (hreg : m.Regular h) {η : ℝ} {K : Set (Fin r → ℝ)} {c : ℝ}
    (P : GoodLowerPiece f m k η K c) {ξ : ℝ} (hξ : 0 < ξ) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam ≤ c * h / 2) :
    ∃ δ₀ > 0, ∃ ρ > 0, ρ ≤ ξ / 2 ∧ ρ ≤ lam ∧
      ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t' ∈ derivedD K m.z ξ, ∀ t'' : Fin (r + 1) → ℝ, dist t'' t' < ρ →
        LegalLevel δ k true (m.T (Fin.init t') - lam) (List.ofFn t'') (t'' (Fin.last r)) := by
  have hc := P.c_pos
  have hh := hreg.h_pos
  obtain ⟨δ₀, hδ₀, ρ₀, hρ₀, hleg⟩ := P.legal lam hlam0
  set ρ := min (min ρ₀ (ξ / 2)) (min lam (c * h / (2 * ((r : ℝ) + 2))))
  have hρ : 0 < ρ := lt_min (lt_min hρ₀ (by linarith)) (lt_min hlam0 (by positivity))
  have hρ1 : ρ ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ ξ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ lam := (min_le_right _ _).trans (min_le_left _ _)
  have hρ4 : ρ ≤ c * h / (2 * ((r : ℝ) + 2)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ₀, hδ₀, ρ, hρ, hρ2, hρ3, fun δ hδ hδle t' ht' t'' hd => ?_⟩
  obtain ⟨hK, hy1, hy2⟩ := ht'
  set t := Fin.init t'
  set y := t' (Fin.last r)
  set u := Fin.init t''
  set y'' := t'' (Fin.last r)
  have hdu : dist u t ≤ dist t'' t' := by
    refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
    exact dist_le_pi_dist t'' t' (Fin.castSucc i)
  have hyy := coord_close hd (Fin.last r)
  have hsum : ∑ i, u i ≤ ∑ i, t i + r * ρ := by
    have : ∀ i, u i ≤ t i + ρ := fun i => by
      have := coord_close (hdu.trans_lt hd) i; rw [abs_lt] at this; linarith
    calc ∑ i, u i ≤ ∑ i, (t i + ρ) := Finset.sum_le_sum fun i _ => this i
      _ = ∑ i, t i + r * ρ := by rw [Finset.sum_add_distrib]; simp
  have hsep := P.sep t hK
  have hzh := (hreg.cutoff t (P.sub hK)).1
  have hlow := hleg δ hδ hδle t hK u (hdu.trans_lt (hd.trans_le hρ1))
  rw [ofFn_succ_last]
  rw [abs_lt] at hyy
  refine legalLevel_upper_of_lower hlow (by linarith) (by linarith) ?_
  rw [List.sum_ofFn]
  have e1 : ((r : ℝ) + 2) * ρ ≤ c * h / 2 := by
    rw [le_div_iff₀ (by positivity)] at hρ4; nlinarith
  have e2 : c * h ≤ c * m.z t := mul_le_mul_of_nonneg_left hzh hc.le
  nlinarith

theorem derived_upperHyp_proved {f : ℝ → ℝ} {h : ℝ} {k r : ℕ} {m : MarkedTerm r}
    (hreg : m.Regular h) {η : ℝ} {K : Set (Fin r → ℝ)} {c : ℝ}
    (P : GoodLowerPiece f m k η K c) {ξ : ℝ} (hξ : 0 < ξ) (hξh : ξ ≤ h) :
    (derivedTerm K m.z ξ m.T).UpperHyp k := by
  have hc := P.c_pos
  have hh := hreg.h_pos
  have hsum : ∀ t' : Fin (r + 1) → ℝ, ∑ i, t' i = ∑ i, Fin.init t' i + t' (Fin.last r) :=
    fun t' => by rw [Fin.sum_univ_castSucc]; rfl
  refine ⟨⟨c, hc, fun t' ht' => ?_⟩, ?_, ?_⟩
  · obtain ⟨hK, hy1, hy2⟩ := ht'
    have := P.sep _ hK
    simp only [derivedTerm, lastCoord, hsum t']
    nlinarith
  · intro t' ht' lam hlam
    set lam' := min lam (c * h / 2)
    have hlam' : 0 < lam' := lt_min hlam (by positivity)
    obtain ⟨δ₀, hδ₀, ρ, hρ, -, hρlam, hleg⟩ :=
      derived_legal_near hreg P hξ hlam' (min_le_right _ _)
    refine ⟨δ₀, hδ₀, Metric.ball t' ρ, Metric.ball_mem_nhds _ hρ, fun δ hδ hδle t'' ht'' => ?_⟩
    have hd : dist t'' t' < ρ := Metric.mem_ball.mp ht''
    have hL := hleg δ hδ hδle t' ht'.1 t'' hd
    have hyy := coord_close hd (Fin.last r)
    rw [abs_lt] at hyy
    have hl1 : lam' ≤ lam := min_le_left _ _
    simp only [derivedTerm, lastCoord]
    exact LegalLevel.mono (by linarith) (LegalLevel.anti_cutoff (by linarith) hL)
  · set lamf := c * ξ / 2
    have hlamf : 0 < lamf := by positivity
    have hlamf' : lamf ≤ c * h / 2 := by
      simp only [lamf]; nlinarith
    obtain ⟨δ₀, hδ₀, ρ, hρ, hρξ, -, hleg⟩ := derived_legal_near hreg P hξ hlamf hlamf'
    set c' := min (min ρ δ₀) (c / 2)
    have hc' : 0 < c' := lt_min (lt_min hρ hδ₀) (by linarith)
    have hc'1 : c' ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
    have hc'2 : c' ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
    have hc'3 : c' ≤ c / 2 := min_le_right _ _
    refine ⟨fun t' => m.T (Fin.init t') - lamf, c', hc', fun t' ht' => ⟨?_, ?_⟩⟩
    · obtain ⟨hK, hy1, hy2⟩ := ht'
      have := P.sep _ hK
      simp only [derivedTerm, lastCoord, hsum t']
      have hy0 : 0 < t' (Fin.last r) := hξ.trans_le hy1
      have hzy : t' (Fin.last r) ≤ m.z (Fin.init t') := hy2.le
      have h1 : (1 + c) * t' (Fin.last r) ≤ m.T (Fin.init t') - ∑ i, Fin.init t' i -
          t' (Fin.last r) := by nlinarith
      have h2 : lamf ≤ c * t' (Fin.last r) / 2 := by
        simp only [lamf]; nlinarith
      have h3 := mul_le_mul_of_nonneg_right hc'3 hy0.le
      linarith
    · intro t'' hd δ hδ hδle
      have hL := hleg δ hδ (hδle.trans hc'2) t' ht' t'' (hd.trans_le hc'1)
      have hyy := coord_close (hd.trans_le hc'1) (Fin.last r)
      rw [abs_lt] at hyy
      have hy1 := ht'.2.1
      simp only [derivedTerm, lastCoord]
      exact LegalLevel.anti_cutoff (by linarith) hL

theorem derived_upperHyp {f : ℝ → ℝ} {h : ℝ} {k r : ℕ} {m : MarkedTerm r}
    (hreg : m.Regular h) {η : ℝ} {K : Set (Fin r → ℝ)} {c : ℝ}
    (P : GoodLowerPiece f m k η K c) {ξ : ℝ} (hξ : 0 < ξ) (hξh : ξ ≤ h) :
    (derivedTerm K m.z ξ m.T).UpperHyp k :=
  derived_upperHyp_proved hreg P hξ hξh

theorem singularFactor_div_log_nonneg (N : ℕ) : 0 ≤ singularFactor N / Real.log N := by
  refine div_nonneg (mul_nonneg universalFactor_pos.le
    ((zero_le_one).trans (one_le_divisorFactor N))) ?_
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast h)

theorem markCount_mono {r : ℕ} (N : ℕ) {K D : Set (Fin r → ℝ)} (hKD : K ⊆ D)
    (z : (Fin r → ℝ) → ℝ) (n : ℕ) : markCount N K z n ≤ markCount N D z n := by
  unfold markCount
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by split_ifs <;> norm_num
  intro ℓ hℓ
  rw [mem_markTuples] at hℓ ⊢
  exact ⟨hℓ.1, hℓ.2.1, hKD hℓ.2.2⟩

/-- Enlarge the mark domain of lower data (the marked count only grows). -/
noncomputable def lowerData_enlarge {r : ℕ} {N : ℕ} {m mK : MarkedTerm r} {f : ℝ → ℝ}
    {η₁ η₂ η : ℝ} (S : LowerSieveData N mK f η₁) (hsub : mK.D ⊆ m.D) (hz : mK.z = m.z)
    (hden : markedDensity f m.D m.z m.T - η₂ ≤ markedDensity f mK.D mK.z mK.T)
    (hη : η₁ + η₂ ≤ η) : LowerSieveData N m f η where
  Q := S.Q
  ρ := S.ρ
  pointwise n h1 h2 := by
    have := markCount_mono N hsub mK.z n
    have h2' := S.pointwise n h1 h2
    rw [hz] at this h2'
    exact h2'.trans this
  density := by
    have d := S.density
    have ha := singularFactor_div_log_nonneg N
    set a := singularFactor N / Real.log N
    have e1 : ∀ x : ℝ, x * singularFactor N / Real.log N = x * a := fun x => by
      simp only [a]; ring
    rw [e1] at d ⊢
    nlinarith

end Goldbach1745928.V7.Transfer
