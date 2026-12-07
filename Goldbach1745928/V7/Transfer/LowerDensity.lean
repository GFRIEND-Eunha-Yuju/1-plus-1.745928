import Goldbach1745928.V7.Transfer.LowerBuchstab
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# V7 §3, lower half: the Buchstab identity for the sieve densities

`buchstab_density_1d`: for `0 < ξ ≤ z` and `2z < L`,
`𝔣(L/ξ)/ξ - ∫_ξ^z 𝓕((L-y)/y)/y² dy = 𝔣(L/z)/z`,
from `(s𝔣(s))' = 𝓕(s-1)` (`SieveProfiles.lower_deriv`).
-/

open MeasureTheory

namespace Goldbach1745928.V7.Transfer

theorem buchstab_density_1d {F f : ℝ → ℝ} (hFf : SieveProfiles F f) {L ξ z : ℝ}
    (hξ : 0 < ξ) (hξz : ξ ≤ z) (hL : 2 * z < L) :
    f (L / ξ) / ξ - ∫ y in ξ..z, F ((L - y) / y) / y ^ 2 = f (L / z) / z := by
  have hz : 0 < z := hξ.trans_le hξz
  have hL0 : 0 < L := by linarith
  set φ : ℝ → ℝ := fun y => (L / y * f (L / y)) / L with hφ
  have hφeq : ∀ y, φ y = f (L / y) / y := by
    intro y
    by_cases hy : y = 0
    · simp [hφ, hy]
    · simp only [hφ]; field_simp
  have hderiv : ∀ y ∈ Set.uIcc ξ z, HasDerivAt φ (-(F ((L - y) / y) / y ^ 2)) y := by
    intro y hy
    rw [Set.uIcc_of_le hξz] at hy
    have hy0 : 0 < y := hξ.trans_le hy.1
    have hs : 2 < L / y := by
      rw [lt_div_iff₀ hy0]; nlinarith [hy.2]
    have hg := hFf.lower_deriv (L / y) hs
    have hinv : HasDerivAt (fun y => L / y) (-(L / y ^ 2)) y := by
      have := (hasDerivAt_inv hy0.ne').const_mul L
      simpa [div_eq_mul_inv] using this
    have hc := (hg.comp y hinv).div_const L
    have : L / y - 1 = (L - y) / y := by field_simp
    rw [this] at hc
    rw [show -(F ((L - y) / y) / y ^ 2) = F ((L - y) / y) * -(L / y ^ 2) / L by
      field_simp]
    exact hc
  have hint : IntervalIntegrable (fun y => F ((L - y) / y) / y ^ 2) volume ξ z := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hξz]
    intro y hy
    have hy0 : 0 < y := hξ.trans_le hy.1
    have h1 : 1 ≤ (L - y) / y := by
      rw [le_div_iff₀ hy0]; nlinarith [hy.2]
    have hcont : ContinuousWithinAt (fun y => (L - y) / y) (Set.Icc ξ z) y :=
      ((continuousAt_const.sub continuousAt_id).div continuousAt_id hy0.ne').continuousWithinAt
    have hF : ContinuousWithinAt F (Set.Ici 1) ((L - y) / y) := hFf.upper_cont _ h1
    have hmaps : Set.MapsTo (fun y => (L - y) / y) (Set.Icc ξ z) (Set.Ici 1) := by
      intro x hx
      have hx0 : 0 < x := hξ.trans_le hx.1
      show 1 ≤ (L - x) / x
      rw [le_div_iff₀ hx0]; nlinarith [hx.2]
    exact (hF.comp (f := fun y => (L - y) / y) hcont hmaps).div
      ((continuousAt_id.pow 2).continuousWithinAt) (pow_pos hy0 2).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint.neg
  rw [intervalIntegral.integral_neg, hφeq, hφeq] at hftc
  linarith
theorem continuous_init {r : ℕ} : Continuous (fun t' : Fin (r + 1) → ℝ => Fin.init t') :=
  continuous_pi fun i => continuous_apply (Fin.castSucc i)

theorem continuous_snoc_pair {r : ℕ} :
    Continuous (fun p : ℝ × (Fin r → ℝ) => (Fin.snoc p.2 p.1 : Fin (r + 1) → ℝ)) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa using continuous_fst
  | cast j =>
    have : Continuous fun p : ℝ × (Fin r → ℝ) => p.2 j := (continuous_apply j).comp continuous_snd
    simpa using this

/-- The closure-type set `{(t, y) : t ∈ K, ξ ≤ y ≤ z(t)}`. -/
def derivedC {r : ℕ} (K : Set (Fin r → ℝ)) (z : (Fin r → ℝ) → ℝ) (ξ : ℝ) :
    Set (Fin (r + 1) → ℝ) :=
  {t' | Fin.init t' ∈ K ∧ ξ ≤ t' (Fin.last r) ∧ t' (Fin.last r) ≤ z (Fin.init t')}

theorem derivedD_subset_C {r : ℕ} (K : Set (Fin r → ℝ)) (z : (Fin r → ℝ) → ℝ) (ξ : ℝ) :
    derivedD K z ξ ⊆ derivedC K z ξ := fun _ h => ⟨h.1, h.2.1, h.2.2.le⟩

theorem isClosed_derived_base {r : ℕ} {K : Set (Fin r → ℝ)} (hK : IsClosed K) (ξ : ℝ) :
    IsClosed {t' : Fin (r + 1) → ℝ | Fin.init t' ∈ K ∧ ξ ≤ t' (Fin.last r)} :=
  (hK.preimage continuous_init).inter (isClosed_le continuous_const (continuous_apply _))

theorem continuousOn_derived_gap {r : ℕ} {K : Set (Fin r → ℝ)} {z : (Fin r → ℝ) → ℝ}
    (hz : ContinuousOn z K) (ξ : ℝ) :
    ContinuousOn (fun t' : Fin (r + 1) → ℝ => z (Fin.init t') - t' (Fin.last r))
      {t' | Fin.init t' ∈ K ∧ ξ ≤ t' (Fin.last r)} :=
  ((hz.comp continuous_init.continuousOn fun _ h => h.1)).sub
    (continuous_apply _).continuousOn

theorem isCompact_derivedC {r : ℕ} {K : Set (Fin r → ℝ)} {z : (Fin r → ℝ) → ℝ} {ξ : ℝ}
    (hK : IsCompact K) (hz : ContinuousOn z K) : IsCompact (derivedC K z ξ) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hz
  have hcl : IsClosed (derivedC K z ξ) := by
    have := (continuousOn_derived_gap hz ξ).preimage_isClosed_of_isClosed
      (isClosed_derived_base hK.isClosed ξ) (isClosed_Ici (a := (0 : ℝ)))
    convert this using 1
    ext t'
    simp only [derivedC, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici,
      sub_nonneg, and_assoc]
  refine ((isCompact_Icc (a := ξ) (b := M)).prod hK |>.image continuous_snoc_pair).of_isClosed_subset
    hcl ?_
  intro t' ht'
  refine ⟨(t' (Fin.last r), Fin.init t'), ⟨⟨ht'.2.1, ?_⟩, ht'.1⟩, ?_⟩
  · exact ht'.2.2.trans ((le_abs_self _).trans (by simpa using hM _ ht'.1))
  · exact Fin.snoc_init_self t'

theorem measurableSet_derivedD {r : ℕ} {K : Set (Fin r → ℝ)} {z : (Fin r → ℝ) → ℝ} {ξ : ℝ}
    (hK : IsCompact K) (hz : ContinuousOn z K) : MeasurableSet (derivedD K z ξ) := by
  have hg := (continuousOn_derived_gap hz ξ).preimage_isClosed_of_isClosed
      (isClosed_derived_base hK.isClosed ξ) (isClosed_singleton (x := (0 : ℝ)))
  have : derivedD K z ξ = derivedC K z ξ \
      ({t' | Fin.init t' ∈ K ∧ ξ ≤ t' (Fin.last r)} ∩
        (fun t' : Fin (r + 1) → ℝ => z (Fin.init t') - t' (Fin.last r)) ⁻¹' {0}) := by
    ext t'
    simp only [derivedD, derivedC, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, h3.le⟩, fun h => h3.ne' h.2⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h2, lt_of_le_of_ne h3 fun h => h4 ⟨⟨h1, h2⟩, h.symm⟩⟩
  rw [this]
  exact (isCompact_derivedC hK hz).isClosed.measurableSet.diff hg.measurableSet

theorem sum_snoc' {r : ℕ} (t : Fin r → ℝ) (y : ℝ) :
    ∑ i, (Fin.snoc t y : Fin (r + 1) → ℝ) i = ∑ i, t i + y := by
  rw [Fin.sum_univ_castSucc]; simp

theorem prod_snoc' {r : ℕ} (t : Fin r → ℝ) (y : ℝ) :
    ∏ i, (Fin.snoc t y : Fin (r + 1) → ℝ) i = (∏ i, t i) * y := by
  rw [Fin.prod_univ_castSucc]; simp

theorem prod_pos_of_ge {r : ℕ} {h : ℝ} (hh : 0 < h) {t : Fin r → ℝ} (ht : ∀ i, h ≤ t i) :
    0 < ∏ i, t i :=
  Finset.prod_pos fun i _ => hh.trans_le (ht i)

/-- Hypotheses on a compact lower piece used for the density identity. -/
structure LowerPieceData {r : ℕ} (K : Set (Fin r → ℝ)) (z T : (Fin r → ℝ) → ℝ)
    (h ξ : ℝ) : Prop where
  compact : IsCompact K
  h_pos : 0 < h
  xi_pos : 0 < ξ
  marks_ge : ∀ t ∈ K, ∀ i, h ≤ t i
  xi_le : ∀ t ∈ K, ξ ≤ z t
  sep : ∀ t ∈ K, 2 * z t < T t - ∑ i, t i
  z_cont : ContinuousOn z K
  T_cont : ContinuousOn T K

/-- The integrand of the derived upper density. -/
noncomputable def derivedIntegrand {r : ℕ} (F : ℝ → ℝ) (T : (Fin r → ℝ) → ℝ)
    (t' : Fin (r + 1) → ℝ) : ℝ :=
  F ((T (Fin.init t') - ∑ i, t' i) / lastCoord t') / (lastCoord t' * ∏ i, t' i)

theorem continuousOn_derivedIntegrand {F f : ℝ → ℝ} (hFf : SieveProfiles F f) {r : ℕ}
    {K : Set (Fin r → ℝ)} {z T : (Fin r → ℝ) → ℝ} {h ξ : ℝ} (P : LowerPieceData K z T h ξ) :
    ContinuousOn (derivedIntegrand F T) (derivedC K z ξ) := by
  have hmaps : Set.MapsTo (fun t' : Fin (r + 1) → ℝ => Fin.init t') (derivedC K z ξ) K :=
    fun _ h => h.1
  have hTi : ContinuousOn (fun t' : Fin (r + 1) → ℝ => T (Fin.init t')) (derivedC K z ξ) :=
    P.T_cont.comp continuous_init.continuousOn hmaps
  have hlast : Continuous (fun t' : Fin (r + 1) → ℝ => lastCoord t') := continuous_apply _
  have hlast_pos : ∀ t' ∈ derivedC K z ξ, 0 < lastCoord t' :=
    fun t' ht => P.xi_pos.trans_le ht.2.1
  have harg : ContinuousOn (fun t' : Fin (r + 1) → ℝ =>
      (T (Fin.init t') - ∑ i, t' i) / lastCoord t') (derivedC K z ξ) :=
    (hTi.sub (continuous_finsetSum _ fun i _ => continuous_apply i).continuousOn).div
      hlast.continuousOn fun t' ht => (hlast_pos t' ht).ne'
  have hmaps1 : Set.MapsTo (fun t' : Fin (r + 1) → ℝ =>
      (T (Fin.init t') - ∑ i, t' i) / lastCoord t') (derivedC K z ξ) (Set.Ici 1) := by
    intro t' ht
    have hy := hlast_pos t' ht
    have hs := P.sep _ ht.1
    have hsum : ∑ i, t' i = ∑ i, Fin.init t' i + lastCoord t' := by
      rw [Fin.sum_univ_castSucc]; rfl
    rw [Set.mem_Ici, le_div_iff₀ hy, hsum]
    have := ht.2.2
    simp only [lastCoord] at *
    linarith
  have hden : ContinuousOn (fun t' : Fin (r + 1) → ℝ => lastCoord t' * ∏ i, t' i)
      (derivedC K z ξ) := hlast.continuousOn.mul
      (continuous_finsetProd _ fun i _ => continuous_apply i).continuousOn
  have hne : ∀ t' ∈ derivedC K z ξ, lastCoord t' * ∏ i, t' i ≠ 0 := by
    intro t' ht
    have hy := hlast_pos t' ht
    have hprod : ∏ i, t' i = (∏ i, Fin.init t' i) * lastCoord t' := by
      rw [Fin.prod_univ_castSucc]; rfl
    rw [hprod]
    exact (mul_pos hy (mul_pos (prod_pos_of_ge P.h_pos (P.marks_ge _ ht.1)) hy)).ne'
  exact (hFf.upper_cont.comp harg hmaps1).div hden hne

theorem integrableOn_derivedIntegrand {F f : ℝ → ℝ} (hFf : SieveProfiles F f) {r : ℕ}
    {K : Set (Fin r → ℝ)} {z T : (Fin r → ℝ) → ℝ} {h ξ : ℝ} (P : LowerPieceData K z T h ξ) :
    IntegrableOn (derivedIntegrand F T) (derivedD K z ξ) :=
  ((continuousOn_derivedIntegrand hFf P).integrableOn_compact
    (isCompact_derivedC P.compact P.z_cont)).mono_set (derivedD_subset_C K z ξ)

/-- Fubini for the derived density: integrate the new mark `y` first. -/
theorem integral_derived_eq {F f : ℝ → ℝ} (hFf : SieveProfiles F f) {r : ℕ}
    {K : Set (Fin r → ℝ)} {z T : (Fin r → ℝ) → ℝ} {h ξ : ℝ} (P : LowerPieceData K z T h ξ) :
    ∫ t' in derivedD K z ξ, derivedIntegrand F T t' =
      ∫ t in K, (∫ y in ξ..z t, F ((T t - ∑ i, t i - y) / y) / y ^ 2) / ∏ i, t i := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) (Fin.last r)
  have mp : MeasurePreserving e (volume : Measure (Fin (r + 1) → ℝ))
      (volume : Measure (ℝ × (Fin r → ℝ))) :=
    measurePreserving_piFinSuccAbove (fun _ => volume) (Fin.last r)
  have he : ∀ y (t : Fin r → ℝ), e.symm (y, t) = Fin.snoc t y := by
    intro y t
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']
  set D' := derivedD K z ξ
  have hD' : MeasurableSet D' := measurableSet_derivedD P.compact P.z_cont
  set g := D'.indicator (derivedIntegrand F T)
  have hg : Integrable g := (integrable_indicator_iff hD').mpr (integrableOn_derivedIntegrand hFf P)
  have hg' : Integrable (g ∘ e.symm) (volume : Measure (ℝ × (Fin r → ℝ))) :=
    (mp.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.mpr hg
  set φ : (Fin r → ℝ) → ℝ → ℝ := fun t y => F ((T t - ∑ i, t i - y) / y) / y ^ 2 / ∏ i, t i
  have hpt : ∀ (t : Fin r → ℝ) (y : ℝ),
      g (e.symm (y, t)) = K.indicator (fun t => (Set.Ico ξ (z t)).indicator (φ t) y) t := by
    intro t y
    rw [he]
    simp only [g]
    by_cases ht : t ∈ K
    · rw [Set.indicator_of_mem ht]
      by_cases hy : y ∈ Set.Ico ξ (z t)
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show Fin.snoc t y ∈ D' from
          ⟨by simpa using ht, by simpa using hy.1, by simpa using hy.2⟩)]
        simp only [derivedIntegrand, lastCoord, Fin.init_snoc, Fin.snoc_last, sum_snoc',
          prod_snoc', φ]
        rw [sub_add_eq_sub_sub]
        ring
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem]
        rintro ⟨-, h2, h3⟩
        exact hy ⟨by simpa using h2, by simpa using h3⟩
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem]
      rintro ⟨h1, -, -⟩
      exact ht (by simpa using h1)
  calc ∫ t' in D', derivedIntegrand F T t' = ∫ t', g t' := (integral_indicator hD').symm
    _ = ∫ p, g (e.symm p) ∂(volume : Measure (ℝ × (Fin r → ℝ))) :=
        ((mp.symm e).integral_comp' g).symm
    _ = ∫ t, ∫ y, g (e.symm (y, t)) := MeasureTheory.integral_prod_symm _ hg'
    _ = ∫ t, K.indicator (fun t => ∫ y in ξ..z t, φ t y) t := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [hpt]
        by_cases ht : t ∈ K
        · simp only [Set.indicator_of_mem ht]
          rw [integral_indicator measurableSet_Ico, intervalIntegral.integral_of_le (P.xi_le t ht),
            integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        · simp [Set.indicator_of_notMem ht]
    _ = ∫ t in K, ∫ y in ξ..z t, φ t y := integral_indicator P.compact.isClosed.measurableSet
    _ = _ := by
        refine setIntegral_congr_fun P.compact.isClosed.measurableSet fun t _ => ?_
        simp only [φ]
        exact intervalIntegral.integral_div _ _

theorem continuousOn_markedIntegrand {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {r : ℕ}
    {K : Set (Fin r → ℝ)} {z T : (Fin r → ℝ) → ℝ} {h : ℝ} (hh : 0 < h)
    (hge : ∀ t ∈ K, ∀ i, h ≤ t i) (hz : ContinuousOn z K) (hzpos : ∀ t ∈ K, 0 < z t)
    (hT : ContinuousOn T K) :
    ContinuousOn (fun t => Φ ((T t - ∑ i, t i) / z t) / (z t * ∏ i, t i)) K := by
  refine (hΦ.comp_continuousOn ((hT.sub (continuous_finsetSum _ fun i _ =>
    continuous_apply i).continuousOn).div hz fun t ht => (hzpos t ht).ne')).div
    (hz.mul (continuous_finsetProd _ fun i _ => continuous_apply i).continuousOn) ?_
  intro t ht
  exact (mul_pos (hzpos t ht) (prod_pos_of_ge hh (hge t ht))).ne'

/-- **Buchstab identity for marked densities** on a compact lower piece:
`I⁻(K, z) = I⁻(K, ξ) - I⁺(D', y)`. -/
theorem markedDensity_buchstab {F f : ℝ → ℝ} (hFf : SieveProfiles F f) {r : ℕ}
    {K : Set (Fin r → ℝ)} {z T : (Fin r → ℝ) → ℝ} {h ξ : ℝ} (P : LowerPieceData K z T h ξ) :
    markedDensity f K z T = markedDensity f K (fun _ => ξ) T -
      markedDensity F (derivedD K z ξ) lastCoord (fun t' => T (Fin.init t')) := by
  have hder : markedDensity F (derivedD K z ξ) lastCoord (fun t' => T (Fin.init t')) =
      4 * ∫ t' in derivedD K z ξ, derivedIntegrand F T t' := rfl
  rw [hder, integral_derived_eq hFf P]
  unfold markedDensity
  have hK := P.compact.isClosed.measurableSet
  have ha := (continuousOn_markedIntegrand hFf.lower_cont P.h_pos P.marks_ge
    (continuousOn_const (c := ξ)) (fun _ _ => P.xi_pos) P.T_cont).integrableOn_compact (μ := volume) P.compact
  have hc := (continuousOn_markedIntegrand hFf.lower_cont P.h_pos P.marks_ge P.z_cont
    (fun t ht => P.xi_pos.trans_le (P.xi_le t ht)) P.T_cont).integrableOn_compact (μ := volume)
    P.compact
  have hb : ∫ t in K, (∫ y in ξ..z t, F ((T t - ∑ i, t i - y) / y) / y ^ 2) / ∏ i, t i =
      ∫ t in K, (f ((T t - ∑ i, t i) / ξ) / (ξ * ∏ i, t i) -
        f ((T t - ∑ i, t i) / z t) / (z t * ∏ i, t i)) := by
    refine setIntegral_congr_fun hK fun t ht => ?_
    have h1 := buchstab_density_1d hFf P.xi_pos (P.xi_le t ht) (P.sep t ht)
    rw [show (∫ y in ξ..z t, F ((T t - ∑ i, t i - y) / y) / y ^ 2) =
      f ((T t - ∑ i, t i) / ξ) / ξ - f ((T t - ∑ i, t i) / z t) / z t by linarith]
    have := (prod_pos_of_ge P.h_pos (P.marks_ge t ht)).ne'
    have := P.xi_pos.ne'
    have := (P.xi_pos.trans_le (P.xi_le t ht)).ne'
    field_simp
  rw [hb, integral_sub ha hc]
  ring


end Goldbach1745928.V7.Transfer
