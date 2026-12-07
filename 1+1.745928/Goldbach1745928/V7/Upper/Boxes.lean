import Goldbach1745928.V7.Upper.Statement

/-!
# From product boxes to closed regions (V7 §6, outer covers)

V7 §6 applies the §4 product-box bound to the occupation regions through
outer covers by small boxes. This file proves that reduction: an upper bound
`c` for all closed product boxes with positive lower corner implies the same
bound for every closed region with coordinates at least `κ > 0`.
-/

open Finset MeasureTheory Set Filter
open scoped ENNReal

namespace Goldbach1745928.V7.Upper

open CorrectionGeometry CorrectionGeometry.ExactGrid

/-- The §4 bound on a single closed product box with positive lower corner. -/
def ProductBoxUpper (c : ℝ) : Prop :=
  ∀ (d : ℕ), 1 ≤ d ∧ d + 1 ≤ 11 → ∀ (a b : Fin (d + 1) → ℝ), (∀ i, 0 < a i) →
    AsymptoticUpper (productNormalized (d + 1) (Set.Icc a b))
      (c * simplexMass d (Set.Icc a b))

/-! ### Counting -/

theorem productTuples_mono {k : ℕ} {S T : Set (Fin k → ℝ)} (h : S ⊆ T) (N : ℕ) :
    productTuples k S N ⊆ productTuples k T N := by
  classical
  intro x hx
  simp only [productTuples, Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, h hx.2.2.2.2⟩

theorem exponentVector_mem_unit {k N : ℕ} {S : Set (Fin k → ℝ)} {x : ℕ × (Fin k → ℕ)}
    (hN : 2 ≤ N) (hx : x ∈ productTuples k S N) :
    exponentVector N x.2 ∈ S ∩ Set.Icc (0 : Fin k → ℝ) 1 := by
  classical
  simp only [productTuples, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
  obtain ⟨⟨hp, _⟩, _, hℓ, hprod, hS⟩ := hx
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  refine ⟨hS, fun i => ?_, fun i => ?_⟩
  · show (0 : ℝ) ≤ Real.log (x.2 i : ℝ) / Real.log (N : ℝ)
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (hℓ i).one_lt.le)) hlogN.le
  · show Real.log (x.2 i : ℝ) / Real.log (N : ℝ) ≤ 1
    rw [div_le_one hlogN]
    apply Real.log_le_log (by exact_mod_cast (hℓ i).pos)
    have hdvd : x.2 i ∣ N - x.1 := hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hle := Nat.le_of_dvd (by omega) hdvd
    exact_mod_cast hle.trans (Nat.sub_le _ _)

theorem card_productTuples_le_sum {k : ℕ} {S : Set (Fin k → ℝ)} {ι : Type*}
    (s : Finset ι) (B : ι → Set (Fin k → ℝ)) (N : ℕ)
    (hcov : ∀ x ∈ productTuples k S N, ∃ i ∈ s, exponentVector N x.2 ∈ B i) :
    (productTuples k S N).card ≤ ∑ i ∈ s, (productTuples k (B i) N).card := by
  classical
  refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
  intro x hx
  obtain ⟨i, hi, hB⟩ := hcov x hx
  refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
  simp only [productTuples, Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hB⟩

theorem asymptoticUpper_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (a : ι → ℝ) (h : ∀ i ∈ s, AsymptoticUpper (f i) (a i)) :
    AsymptoticUpper (fun N => ∑ i ∈ s, f i N) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun ε hε => ⟨0, fun _ _ _ => by simpa using hε.le⟩
  | @insert i s hi ih =>
    intro ε hε
    have hhalf : 0 < ε / 2 := by linarith
    obtain ⟨n₁, hn₁⟩ := h i (Finset.mem_insert_self ..) (ε / 2) hhalf
    obtain ⟨n₂, hn₂⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) (ε / 2) hhalf
    refine ⟨max n₁ n₂, fun N hN he => ?_⟩
    simp only [Finset.sum_insert hi]
    linarith only [hn₁ N ((le_max_left ..).trans hN) he, hn₂ N ((le_max_right ..).trans hN) he]

/-! ### The limiting measure -/

@[simp] theorem simplexCoordinates_castSucc {d : ℕ} (t : Fin d → ℝ) (j : Fin d) :
    simplexCoordinates t j.castSucc = t j := by
  simp [simplexCoordinates]

@[simp] theorem simplexCoordinates_last {d : ℕ} (t : Fin d → ℝ) :
    simplexCoordinates t (Fin.last d) = 1 - ∑ i, t i := by
  simp [simplexCoordinates]

theorem continuous_simplexCoordinates (d : ℕ) :
    Continuous (simplexCoordinates : (Fin d → ℝ) → Fin (d + 1) → ℝ) := by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [simplexCoordinates_last]
    exact continuous_const.sub (continuous_finsetSum _ fun j _ => continuous_apply j)
  | cast j =>
    simp only [simplexCoordinates_castSucc]
    exact continuous_apply j

theorem measurable_reciprocalDensity (d : ℕ) :
    Measurable (reciprocalDensity : (Fin d → ℝ) → ℝ) := by
  unfold reciprocalDensity
  fun_prop

/-- Coordinates at least `κ`. -/
def posRegion (d : ℕ) (κ : ℝ) : Set (Fin (d + 1) → ℝ) := {x | ∀ i, κ ≤ x i}

theorem isClosed_posRegion (d : ℕ) (κ : ℝ) : IsClosed (posRegion d κ) := by
  have : posRegion d κ = ⋂ i, {x : Fin (d + 1) → ℝ | κ ≤ x i} := by
    ext x; simp [posRegion]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

/-- The density measure on the free coordinates. -/
noncomputable def densityMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  volume.withDensity fun t => ENNReal.ofReal (reciprocalDensity t)

/-- The limiting tuple measure of V7 §6, restricted to coordinates `≥ κ`. -/
noncomputable def massMeasure (d : ℕ) (κ : ℝ) : Measure (Fin (d + 1) → ℝ) :=
  ((densityMeasure d).map simplexCoordinates).restrict (posRegion d κ)

theorem preimage_posRegion_facts {d : ℕ} {κ : ℝ} {t : Fin d → ℝ}
    (ht : simplexCoordinates t ∈ posRegion d κ) :
    (∀ j, κ ≤ t j) ∧ κ ≤ 1 - ∑ i, t i := by
  refine ⟨fun j => ?_, ?_⟩
  · simpa using ht j.castSucc
  · simpa using ht (Fin.last d)

theorem reciprocalDensity_pos_le {d : ℕ} {κ : ℝ} (hκ : 0 < κ) {t : Fin d → ℝ}
    (ht : simplexCoordinates t ∈ posRegion d κ) :
    0 < reciprocalDensity t ∧ reciprocalDensity t ≤ (1 / κ) ^ d * (1 / κ) := by
  obtain ⟨hj, hl⟩ := preimage_posRegion_facts ht
  have hpos : ∀ j, 0 < t j := fun j => hκ.trans_le (hj j)
  have hlpos : 0 < 1 - ∑ i, t i := hκ.trans_le hl
  unfold reciprocalDensity
  refine ⟨mul_pos (Finset.prod_pos fun j _ => one_div_pos.mpr (hpos j))
    (one_div_pos.mpr hlpos), ?_⟩
  apply mul_le_mul _ (one_div_le_one_div_of_le hκ hl) (one_div_pos.mpr hlpos).le (by positivity)
  calc (∏ i, 1 / t i) ≤ ∏ _i : Fin d, 1 / κ :=
        Finset.prod_le_prod (fun j _ => (one_div_pos.mpr (hpos j)).le)
          (fun j _ => one_div_le_one_div_of_le hκ (hj j))
    _ = (1 / κ) ^ d := by simp

theorem preimage_posRegion_subset {d : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    simplexCoordinates ⁻¹' posRegion d κ ⊆ Set.Icc (0 : Fin d → ℝ) 1 := by
  intro t ht
  obtain ⟨hj, hl⟩ := preimage_posRegion_facts ht
  have hpos : ∀ j, 0 ≤ t j := fun j => hκ.le.trans (hj j)
  refine ⟨fun j => hpos j, fun j => ?_⟩
  have h1 : t j ≤ ∑ i, t i := Finset.single_le_sum (fun i _ => hpos i) (Finset.mem_univ j)
  show t j ≤ 1
  linarith

theorem massMeasure_apply {d : ℕ} {κ : ℝ} {A : Set (Fin (d + 1) → ℝ)}
    (hA : MeasurableSet A) (hsub : A ⊆ posRegion d κ) :
    massMeasure d κ A =
      ∫⁻ t in simplexCoordinates ⁻¹' A, ENNReal.ofReal (reciprocalDensity t) := by
  have hm := (continuous_simplexCoordinates d).measurable
  rw [massMeasure, Measure.restrict_apply hA, Set.inter_eq_left.mpr hsub,
    Measure.map_apply hm hA, densityMeasure, withDensity_apply _ (hm hA)]

instance massMeasure_finite {d : ℕ} {κ : ℝ} [Fact (0 < κ)] :
    IsFiniteMeasure (massMeasure d κ) := by
  have hκ : 0 < κ := Fact.out
  have hm := (continuous_simplexCoordinates d).measurable
  have hP := (isClosed_posRegion d κ).measurableSet
  constructor
  rw [massMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Measure.map_apply hm hP, densityMeasure, withDensity_apply _ (hm hP)]
  calc ∫⁻ t in simplexCoordinates ⁻¹' posRegion d κ, ENNReal.ofReal (reciprocalDensity t)
      ≤ ∫⁻ _t in simplexCoordinates ⁻¹' posRegion d κ, ENNReal.ofReal ((1 / κ) ^ d * (1 / κ)) :=
        setLIntegral_mono' (hm hP) fun t ht =>
          ENNReal.ofReal_le_ofReal (reciprocalDensity_pos_le hκ ht).2
    _ = ENNReal.ofReal ((1 / κ) ^ d * (1 / κ)) * volume (simplexCoordinates ⁻¹' posRegion d κ) :=
        setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((measure_mono (preimage_posRegion_subset hκ)).trans_lt isCompact_Icc.measure_lt_top)

theorem simplexMass_eq_massMeasure {d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {A : Set (Fin (d + 1) → ℝ)} (hA : MeasurableSet A) (hsub : A ⊆ posRegion d κ) :
    simplexMass d A = (massMeasure d κ A).toReal := by
  have hm := (continuous_simplexCoordinates d).measurable
  rw [massMeasure_apply hA hsub, simplexMass]
  apply integral_eq_lintegral_of_nonneg_ae
  · exact ae_restrict_of_forall_mem (hm hA) fun t ht =>
      (reciprocalDensity_pos_le hκ (hsub ht)).1.le
  · exact (measurable_reciprocalDensity d).aestronglyMeasurable

/-- Generic grid offsets: all grid hyperplanes are null for a finite measure. -/
theorem exists_good_offset {k : ℕ} (ν : Measure (Fin k → ℝ)) [IsFiniteMeasure ν] {δ : ℝ}
    (hδ : 0 < δ) : ∃ o ∈ Set.Ioo 0 δ, ∀ (i : Fin k) (n : ℤ), ν {x | x i = o + n * δ} = 0 := by
  have hcount : ∀ i : Fin k, Set.Countable {c : ℝ | 0 < ν {x | x i = c}} := fun i =>
    Measure.countable_meas_pos_of_disjoint_iUnion
      (fun c => measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      (fun a b hab => Set.disjoint_left.mpr fun x hxa hxb => hab (hxa.symm.trans hxb))
  set bad : Set ℝ := ⋃ i, ⋃ n : ℤ, (fun c => c - n * δ) '' {c : ℝ | 0 < ν {x | x i = c}}
  have hbad : bad.Countable :=
    Set.countable_iUnion fun i => Set.countable_iUnion fun n => (hcount i).image _
  have hnot : ¬ Set.Ioo 0 δ ⊆ bad := by
    intro hsub
    have h := measure_mono (μ := volume) hsub
    rw [hbad.measure_zero, Real.volume_Ioo] at h
    simp only [sub_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
    linarith
  obtain ⟨o, ho, hob⟩ := Set.not_subset.mp hnot
  refine ⟨o, ho, fun i n => ?_⟩
  by_contra hne
  apply hob
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨n, ⟨o + n * δ,
    pos_iff_ne_zero.mpr hne, by ring⟩⟩⟩

/-! ### Outer covers -/

theorem regionUpper_of_productBoxUpper {c : ℝ} (hc : 0 ≤ c) (h : ProductBoxUpper c)
    (d : ℕ) (hd : 1 ≤ d ∧ d + 1 ≤ 11) {κ : ℝ} (hκ : 0 < κ) {S : Set (Fin (d + 1) → ℝ)} (hS : IsClosed S)
    (hSκ : S ⊆ {t | ∀ i, κ ≤ t i}) :
    AsymptoticUpper (productNormalized (d + 1) S) (c * simplexMass d S) := by
  classical
  intro ε hε
  have hκ2 : 0 < κ / 2 := by linarith
  have : Fact (0 < κ / 2) := ⟨hκ2⟩
  set ν := massMeasure d (κ / 2) with hν
  have hSP : S ⊆ posRegion d (κ / 2) := fun x hx i => by have := hSκ hx i; linarith
  set S' := S ∩ Set.Icc (0 : Fin (d + 1) → ℝ) 1 with hS'
  have hS'c : IsCompact S' := isCompact_Icc.inter_left hS
  set ε' : ℝ := ε / (2 * (c + 1)) with hε'
  have hε'pos : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨U, hUS, hU, hUν⟩ := Set.exists_isOpen_lt_of_lt S' (ν S' + ENNReal.ofReal ε')
    (ENNReal.lt_add_right (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hε'pos).ne')
  obtain ⟨r, hr, hrU⟩ := hS'c.exists_thickening_subset_open hU hUS
  set δ : ℝ := min (r / 2) (κ / 2) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) hκ2
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδκ : δ ≤ κ / 2 := min_le_right _ _
  obtain ⟨o, ⟨ho0, hoδ⟩, hnull⟩ := exists_good_offset ν hδpos
  let cell : (Fin (d + 1) → ℤ) → Set (Fin (d + 1) → ℝ) := fun m =>
    Set.Icc (fun i => o + (m i : ℝ) * δ) (fun i => o + ((m i : ℝ) + 1) * δ)
  set M : ℤ := ⌈1 / δ⌉ + 2 with hM
  have hM0 : (0 : ℤ) ≤ ⌈1 / δ⌉ := Int.ceil_nonneg (by positivity)
  let idx : Finset (Fin (d + 1) → ℤ) :=
    (Fintype.piFinset fun _ => Finset.Icc (-M) M).filter fun m => (cell m ∩ S').Nonempty
  have hcover : ∀ x ∈ S', ∃ m ∈ idx, x ∈ cell m := by
    intro x hx
    let m : Fin (d + 1) → ℤ := fun i => ⌊(x i - o) / δ⌋
    have hlo : ∀ i, o + (m i : ℝ) * δ ≤ x i := fun i => by
      have h1 := (le_div_iff₀ hδpos).mp (Int.floor_le ((x i - o) / δ))
      show o + (⌊(x i - o) / δ⌋ : ℝ) * δ ≤ x i
      linarith
    have hhi : ∀ i, x i ≤ o + ((m i : ℝ) + 1) * δ := fun i => by
      have h1 := (div_lt_iff₀ hδpos).mp (Int.lt_floor_add_one ((x i - o) / δ))
      show x i ≤ o + ((⌊(x i - o) / δ⌋ : ℝ) + 1) * δ
      linarith
    have hxm : x ∈ cell m := ⟨hlo, hhi⟩
    refine ⟨m, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, x, hxm, hx⟩, hxm⟩
    have hx0 : 0 ≤ x i := hx.2.1 i
    have hx1 : x i ≤ 1 := hx.2.2 i
    rw [Finset.mem_Icc]
    have hlow : (-2 : ℝ) < (m i : ℝ) := by
      by_contra hcon
      have hcon := le_of_not_gt hcon
      have := hhi i
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -2 - (m i : ℝ)) hδpos.le]
    have hup : (m i : ℝ) ≤ (⌈1 / δ⌉ : ℝ) := by
      have h1 : (m i : ℝ) * δ ≤ 1 := by linarith [hlo i]
      exact ((le_div_iff₀ hδpos).mpr h1).trans (Int.le_ceil _)
    have hlow' : (-2 : ℤ) < m i := by exact_mod_cast hlow
    have hup' : m i ≤ ⌈1 / δ⌉ := by exact_mod_cast hup
    constructor <;> omega
  have hwitness : ∀ m ∈ idx, ∃ y ∈ S', y ∈ cell m := fun m hm => by
    obtain ⟨y, hy, hyS⟩ := (Finset.mem_filter.mp hm).2
    exact ⟨y, hyS, hy⟩
  have hcorner : ∀ m ∈ idx, ∀ i, κ / 2 ≤ o + (m i : ℝ) * δ := fun m hm i => by
    obtain ⟨y, hyS, hy⟩ := hwitness m hm
    have h1 : y i ≤ o + ((m i : ℝ) + 1) * δ := hy.2 i
    have h2 : κ ≤ y i := hSκ hyS.1 i
    nlinarith
  have hcellP : ∀ m ∈ idx, cell m ⊆ posRegion d (κ / 2) := fun m hm x hx i =>
    (hcorner m hm i).trans (hx.1 i)
  have hcellU : ∀ m ∈ idx, cell m ⊆ U := fun m hm x hx => by
    obtain ⟨y, hyS, hy⟩ := hwitness m hm
    apply hrU
    refine Metric.mem_thickening_iff.mpr ⟨y, hyS, ?_⟩
    refine lt_of_le_of_lt ((dist_pi_le_iff hδpos.le).mpr fun i => ?_) hδr
    have a1 : o + (m i : ℝ) * δ ≤ x i := hx.1 i
    have a2 : x i ≤ o + ((m i : ℝ) + 1) * δ := hx.2 i
    have b1 : o + (m i : ℝ) * δ ≤ y i := hy.1 i
    have b2 : y i ≤ o + ((m i : ℝ) + 1) * δ := hy.2 i
    rw [Real.dist_eq, abs_le]
    constructor <;> nlinarith
  have hdisj : (idx : Set (Fin (d + 1) → ℤ)).Pairwise (Function.onFun (AEDisjoint ν) cell) := by
    intro m _ m' _ hmm'
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hmm'
    show ν (cell m ∩ cell m') = 0
    rcases lt_or_gt_of_ne hi with hlt | hlt
    · apply measure_mono_null _ (hnull i (m' i))
      rintro x ⟨hx, hx'⟩
      have hcast : (m i : ℝ) + 1 ≤ m' i := by exact_mod_cast hlt
      have h1 : x i ≤ o + ((m i : ℝ) + 1) * δ := hx.2 i
      have h2 : o + (m' i : ℝ) * δ ≤ x i := hx'.1 i
      have h3 := mul_le_mul_of_nonneg_right hcast hδpos.le
      show x i = o + (m' i : ℝ) * δ
      linarith
    · apply measure_mono_null _ (hnull i (m i))
      rintro x ⟨hx, hx'⟩
      have hcast : (m' i : ℝ) + 1 ≤ m i := by exact_mod_cast hlt
      have h1 : x i ≤ o + ((m' i : ℝ) + 1) * δ := hx'.2 i
      have h2 : o + (m i : ℝ) * δ ≤ x i := hx.1 i
      have h3 := mul_le_mul_of_nonneg_right hcast hδpos.le
      show x i = o + (m i : ℝ) * δ
      linarith
  have hsumν : ∑ m ∈ idx, ν (cell m) = ν (⋃ m ∈ idx, cell m) :=
    (measure_biUnion_finset₀ hdisj fun m _ => measurableSet_Icc.nullMeasurableSet).symm
  have hunion : ν (⋃ m ∈ idx, cell m) ≤ ν U :=
    measure_mono (Set.iUnion₂_subset fun m hm => hcellU m hm)
  have hS'S : ν S' ≤ ν S := measure_mono Set.inter_subset_left
  have hmass_cells : ∑ m ∈ idx, simplexMass d (cell m) ≤ simplexMass d S + ε' := by
    have heq : ∀ m ∈ idx, simplexMass d (cell m) = (ν (cell m)).toReal := fun m hm =>
      simplexMass_eq_massMeasure hκ2 measurableSet_Icc (hcellP m hm)
    rw [Finset.sum_congr rfl heq, ← ENNReal.toReal_sum (fun m _ => measure_ne_top _ _), hsumν,
      simplexMass_eq_massMeasure hκ2 hS.measurableSet hSP]
    have h1 : ν (⋃ m ∈ idx, cell m) ≤ ν S + ENNReal.ofReal ε' :=
      hunion.trans (hUν.le.trans (by gcongr))
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) h1
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε'pos.le] at h2
  have hbox : ∀ m ∈ idx, AsymptoticUpper (productNormalized (d + 1) (cell m))
      (c * simplexMass d (cell m)) := fun m hm =>
    h d hd _ _ fun i => hκ2.trans_le (hcorner m hm i)
  obtain ⟨n, hn⟩ := asymptoticUpper_finset_sum idx _ _ hbox (ε / 2) (by linarith)
  refine ⟨max n 2, fun N hN he => ?_⟩
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hH : 0 < H N := H_pos hN2
  have hcard := card_productTuples_le_sum idx cell N fun x hx =>
    hcover _ (exponentVector_mem_unit hN2 hx)
  have hnorm : productNormalized (d + 1) S N ≤
      ∑ m ∈ idx, productNormalized (d + 1) (cell m) N := by
    unfold productNormalized
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hH.le
    exact_mod_cast hcard
  have hsum := hn N ((le_max_left _ _).trans hN) he
  rw [← Finset.mul_sum] at hsum
  have h1 : (c + 1) * ε' = ε / 2 := by
    rw [hε']; field_simp
  have h2 : c * ε' + ε' = ε / 2 := by rw [← h1]; ring
  have h3 := mul_le_mul_of_nonneg_left hmass_cells hc
  have h4 : c * (simplexMass d S + ε') = c * simplexMass d S + c * ε' := by ring
  linarith

/-- The outer-cover reduction of V7 §6 at `K = refinedK`. -/
theorem fourMarkUpper_of_productBoxUpper (h : ProductBoxUpper refinedK) : FourMarkUpper :=
  fun d hd _ hκ _ hS hSκ =>
    regionUpper_of_productBoxUpper (by norm_num [refinedK]) h d hd hκ hS hSκ

end Goldbach1745928.V7.Upper
