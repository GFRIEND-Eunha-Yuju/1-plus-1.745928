import PrimeNumberTheoremAnd.Consequences
import Goldbach1745928.PrimeReciprocalMass
import Goldbach1745928.V7.Upper.BoxDefs

/-!
# BoxCover, part 1: elementary helpers

* the number of labelled factorizations of `n ≤ N` into `k` primes is at most
  `(log N / log 2)^k`;
* the prime number theorem in the form `π(x) ≤ (1 + η) x / log x`;
* nonnegativity, integrability and continuity from above (under thickening of
  the box) of `simplexMass` on closed exponent boxes with positive corner.
-/

open Finset MeasureTheory Set Filter

namespace Goldbach1745928.V7.Upper.BoxCover

open CorrectionGeometry CorrectionGeometry.ExactGrid

/-- Labelled prime tuples with product below `N` and exponents in `[a, b]`. -/
noncomputable def tupleSet (k : ℕ) (a b : Fin k → ℝ) (N : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin k => range N).filter fun ℓ =>
    (∀ i, (ℓ i).Prime) ∧ (∏ i, ℓ i) < N ∧ exponentVector N ℓ ∈ Icc a b

theorem card_primeFactors_le_log (n : ℕ) :
    (n.primeFactors.card : ℝ) ≤ Real.log n / Real.log 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have h3 : (2 : ℝ) ^ n.primeFactors.card ≤ n := by exact_mod_cast h1.trans h2
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  have := Real.log_le_log (by positivity) h3
  rwa [Real.log_pow] at this

/-- Labelled prime factorizations with product in `S ⊆ [0, N]`. -/
theorem card_le_of_prod_mem {k : ℕ} (N : ℕ) (s : Finset (Fin k → ℕ)) (S : Finset ℕ)
    (hs : ∀ ℓ ∈ s, (∀ i, (ℓ i).Prime) ∧ (∏ i, ℓ i) ∈ S) (hS : ∀ n ∈ S, n ≤ N) :
    (s.card : ℝ) ≤ S.card * (Real.log N / Real.log 2) ^ k := by
  classical
  have hsub : s ⊆ S.biUnion fun m => Fintype.piFinset fun _ : Fin k => m.primeFactors := by
    intro ℓ hℓ
    obtain ⟨hp, hS'⟩ := hs ℓ hℓ
    refine Finset.mem_biUnion.mpr ⟨_, hS', Fintype.mem_piFinset.mpr fun i => ?_⟩
    rw [Nat.mem_primeFactors]
    exact ⟨hp i, Finset.dvd_prod_of_mem _ (Finset.mem_univ i),
      Finset.prod_ne_zero_iff.mpr fun j _ => (hp j).ne_zero⟩
  have hb : ∀ m ∈ S, (m.primeFactors.card : ℝ) ≤ Real.log N / Real.log 2 := by
    intro m hm
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp only [Nat.primeFactors_zero, Finset.card_empty, Nat.cast_zero]
      exact div_nonneg (Real.log_natCast_nonneg N) hl2.le
    refine (card_primeFactors_le_log m).trans (div_le_div_of_nonneg_right ?_ hl2.le)
    exact Real.log_le_log (by exact_mod_cast hm0) (by exact_mod_cast hS m hm)
  calc (s.card : ℝ) ≤ ((S.biUnion fun m => Fintype.piFinset fun _ : Fin k => m.primeFactors).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ m ∈ S, ((Fintype.piFinset fun _ : Fin k => m.primeFactors).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ S, (Real.log N / Real.log 2) ^ k := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Fintype.card_piFinset]
        push_cast
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hb m hm) k
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem pnt_upper {η : ℝ} (hη : 0 < η) :
    ∃ X₀ : ℝ, ∀ x ≥ X₀, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + η) * (x / Real.log x) := by
  have hb := pi_alt'.isLittleO.bound hη
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (hb.and (Filter.eventually_ge_atTop (1 : ℝ)))
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hX x hx
  have hv : 0 ≤ x / Real.log x := div_nonneg (by linarith) (Real.log_nonneg h2)
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hv] at h1
  have := (abs_le.mp h1).2
  linarith

theorem exists_pos_lower {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ i, 0 < a i) :
    ∃ α > 0, ∀ i, α ≤ a i :=
  ⟨Finset.univ.inf' Finset.univ_nonempty a,
    (Finset.lt_inf'_iff _).mpr fun i _ => ha i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩

theorem measurableSet_preimage_Icc {d : ℕ} (a b : Fin (d + 1) → ℝ) :
    MeasurableSet {t : Fin d → ℝ | simplexCoordinates t ∈ Icc a b} :=
  (isClosed_Icc.preimage (continuous_simplexCoordinates d)).measurableSet

theorem integrableOn_reciprocalDensity {d : ℕ} {a b : Fin (d + 1) → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn reciprocalDensity {t : Fin d → ℝ | simplexCoordinates t ∈ Icc a b} := by
  obtain ⟨α, hα, haα⟩ := exists_pos_lower ha
  have hsub : {t : Fin d → ℝ | simplexCoordinates t ∈ Icc a b} ⊆ Set.Icc (0 : Fin d → ℝ) 1 :=
    fun t ht => preimage_posRegion_subset hα (fun i => (haα i).trans (ht.1 i))
  refine Measure.integrableOn_of_bounded (M := (1 / α) ^ d * (1 / α))
    ((measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top).ne
    (measurable_reciprocalDensity d).aestronglyMeasurable
    (ae_restrict_of_forall_mem (measurableSet_preimage_Icc a b) fun t ht => ?_)
  have h := reciprocalDensity_pos_le hα (κ := α) fun i => (haα i).trans (ht.1 i)
  rw [Real.norm_eq_abs, abs_of_pos h.1]
  exact h.2

theorem reciprocalDensity_nonneg_of_mem {d : ℕ} {a b : Fin (d + 1) → ℝ} (ha : ∀ i, 0 < a i)
    {t : Fin d → ℝ} (ht : simplexCoordinates t ∈ Icc a b) : 0 ≤ reciprocalDensity t := by
  obtain ⟨α, hα, haα⟩ := exists_pos_lower ha
  exact (reciprocalDensity_pos_le hα (κ := α) fun i => (haα i).trans (ht.1 i)).1.le

theorem simplexMass_nonneg {d : ℕ} {a b : Fin (d + 1) → ℝ} (ha : ∀ i, 0 < a i) :
    0 ≤ simplexMass d (Icc a b) := by
  exact setIntegral_nonneg (measurableSet_preimage_Icc a b) fun t ht =>
    reciprocalDensity_nonneg_of_mem ha ht

/-- Continuity of `simplexMass` from above under thickening of a closed box. -/
theorem simplexMass_thicken {d : ℕ} {a b : Fin (d + 1) → ℝ} (ha : ∀ i, 0 < a i) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ε > 0, ∀ ε', 0 < ε' → ε' ≤ ε →
      simplexMass d (Icc (fun i => a i - ε') (fun i => b i + ε')) ≤ simplexMass d (Icc a b) + δ := by
  obtain ⟨α, hα, haα⟩ := exists_pos_lower ha
  set κ := α / 2 with hκ
  have hκpos : 0 < κ := by positivity
  have : Fact (0 < κ) := ⟨hκpos⟩
  set ν := massMeasure d κ
  let sr : ℝ → Set (Fin (d + 1) → ℝ) := fun r =>
    Icc (fun i => a i - r) (fun i => b i + r) ∩ posRegion d κ
  have hsubP : ∀ r, r ≤ κ → Icc (fun i => a i - r) (fun i => b i + r) ⊆ posRegion d κ :=
    fun r hr x hx i => by have := hx.1 i; have := haα i; simp only at *; linarith
  have hT := tendsto_measure_biInter_gt (μ := ν) (s := sr) (a := (0 : ℝ))
    (fun r _ => (measurableSet_Icc.inter (isClosed_posRegion d κ).measurableSet).nullMeasurableSet)
    (fun i j _ hij => Set.inter_subset_inter_left _ (Set.Icc_subset_Icc
      (fun k => by simp only; linarith) (fun k => by simp only; linarith)))
    ⟨1, one_pos, measure_ne_top _ _⟩
  have hI : (⋂ r, ⋂ (_ : r > (0 : ℝ)), sr r) = Icc a b := by
    ext x
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_Icc, sr]
    constructor
    · intro hx
      refine ⟨fun i => le_of_forall_pos_le_add fun r hr => ?_, fun i =>
        le_of_forall_pos_le_add fun r hr => ?_⟩
      · have := (hx r hr).1.1 i; simp only at this; linarith
      · exact (hx r hr).1.2 i
    · intro hx r hr
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, hsubP 0 hκpos.le ⟨fun i => ?_, fun i => ?_⟩⟩
      · have := hx.1 i; simp only; linarith
      · have := hx.2 i; simp only; linarith
      · have := hx.1 i; simp only; linarith
      · have := hx.2 i; simp only; linarith
  rw [hI] at hT
  have hT' := (ENNReal.tendsto_toReal (measure_ne_top ν (Icc a b))).comp hT
  have hmeq : simplexMass d (Icc a b) = (ν (Icc a b)).toReal :=
    simplexMass_eq_massMeasure hκpos measurableSet_Icc (by
      have := hsubP 0 hκpos.le; simpa using this)
  rw [← hmeq] at hT'
  have hev := hT'.eventually (gt_mem_nhds (lt_add_of_pos_right (simplexMass d (Icc a b)) hδ))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨min (u / 2) κ, lt_min (by have : (0:ℝ) < u := hu; linarith) hκpos, fun ε' hε' hε'le => ?_⟩
  have hmem : ε' ∈ Set.Ioo 0 u := ⟨hε', by linarith [min_le_left (u / 2) κ]⟩
  have h1 := hsub hmem
  simp only [Set.mem_ofPred_eq, Function.comp_apply] at h1
  have hsr : sr ε' = Icc (fun i => a i - ε') (fun i => b i + ε') :=
    Set.inter_eq_left.mpr (hsubP ε' (hε'le.trans (min_le_right _ _)))
  rw [hsr] at h1
  rw [simplexMass_eq_massMeasure hκpos measurableSet_Icc
    (hsubP ε' (hε'le.trans (min_le_right _ _)))]
  exact h1.le

theorem rpow_le_of_le_exponent {N x : ℕ} (hN : 2 ≤ N) (hx : 1 ≤ x) {a : ℝ}
    (h : a ≤ Real.log x / Real.log N) : (N : ℝ) ^ a ≤ x := by
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [le_div_iff₀ hlogN] at h
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < N))]
  calc Real.exp (Real.log N * a) ≤ Real.exp (Real.log x) :=
        Real.exp_le_exp.mpr (by linarith [mul_comm (Real.log N) a])
    _ = x := Real.exp_log hx0

end Goldbach1745928.V7.Upper.BoxCover
