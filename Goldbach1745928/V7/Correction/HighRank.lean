import Goldbach1745928.V7.Upper.Statement
import Goldbach1745928.ExactGridCertificate
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# V7 §6: the high-rank correction from `FourMarkUpper`

For an occupation case `c = (k, v)` with `d = k - 1`, `occupationSet k v` is
the closed exponent region in which coordinate `i` lies in the closed band of
class `occupationSlot k v i`.

* `occupation_lift`: every prime counted by `correctionPrimes N c` gives
  `∏ vᵢ!` labelled tuples in `productTuples (d+1) (occupationSet k v) N`;
* `simplexMass_occupationSet`: the closed region has the simplex mass of the
  half-open region of `occupationRegionMass` (null boundary);

then `refinedCorrectionUpper_of_occupations` gives `refinedK * refinedJ`.
-/

open Finset MeasureTheory

namespace Goldbach1745928.V7.Correction

open CorrectionGeometry CorrectionGeometry.ExactGrid Upper

/-- Closed band of class `g`. -/
def closedBand (g : ℕ) : Set ℝ := Set.Icc ((lo g : ℝ) / mesh) ((hi g : ℝ) / mesh)

/-- The closed labelled exponent region of occupation `v` and rank `k`. -/
def occupationSet (k : ℕ) (v : List ℕ) : Set (Fin ((k - 1) + 1) → ℝ) :=
  {t | ∀ i, t i ∈ closedBand (occupationSlot k v i)}

theorem occupationSlot_lt_five (k : ℕ) (v : List ℕ) (i : Fin ((k - 1) + 1)) :
    occupationSlot k v i < 5 := by
  unfold occupationSlot
  cases h : (classSlots v)[i.val]? with
  | none => simp
  | some g => simpa using classSlots_valid v g (List.mem_of_getElem? h)

theorem lo_div_mesh_ge {g : ℕ} (hg : g < 5) : (9 / 100 : ℝ) ≤ (lo g : ℝ) / mesh := by
  interval_cases g <;> norm_num [lo, endpoints, mesh]

theorem occupationSet_isClosed (k : ℕ) (v : List ℕ) : IsClosed (occupationSet k v) := by
  have : occupationSet k v = ⋂ i, (fun t : Fin ((k - 1) + 1) → ℝ => t i) ⁻¹'
      closedBand (occupationSlot k v i) := by
    ext t; simp [occupationSet]
  rw [this]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)

theorem occupationSet_subset (k : ℕ) (v : List ℕ) :
    occupationSet k v ⊆ {t | ∀ i, (9 / 100 : ℝ) ≤ t i} := by
  intro t ht i
  exact (lo_div_mesh_ge (occupationSlot_lt_five k v i)).trans (ht i).1

theorem band_of_factorClass {N q : ℕ} (hN : 2 ≤ N) (hq0 : 0 < q)
    (hlo : (N : ℝ) ^ (9 / 100 : ℝ) ≤ q) (hhi : q ≤ N) :
    Real.log q / Real.log N ∈ closedBand (factorClass N q).val := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos hN1
  have hq : (0 : ℝ) < q := by exact_mod_cast hq0
  have hlt : ∀ a : ℝ, (q : ℝ) < (N : ℝ) ^ a ↔ Real.log q / Real.log N < a := fun a => by
    rw [Real.lt_rpow_iff_log_lt hq hN0, div_lt_iff₀ hL]
  have h0 : (9 / 100 : ℝ) ≤ Real.log q / Real.log N := by
    have := (hlt (9 / 100)).not.mp (not_lt.mpr hlo)
    linarith [not_lt.mp this]
  have h1 : Real.log q / Real.log N ≤ 1 := by
    rw [div_le_one hL]
    exact Real.log_le_log hq (by exact_mod_cast hhi)
  unfold factorClass
  split_ifs with c1 c2 c3 c4 <;> simp only [hlt, not_lt] at * <;>
    simp only [closedBand, Set.mem_Icc, lo, hi, endpoints, mesh] <;> norm_num <;>
    constructor <;> linarith

theorem fiber_card_eq_count {α ι : Type*} [Fintype α] [DecidableEq ι] (f : α → ι) (g : ι) :
    Fintype.card {a // f a = g} = Multiset.count g (Multiset.map f Finset.univ.val) := by
  classical
  rw [Fintype.card_subtype, Multiset.count_map]
  simp [Finset.card, Finset.filter_val, eq_comm]

/-- The slot map of an occupation, valued in `Fin 5`. -/
def slotMap (k : ℕ) (v : List ℕ) (i : Fin ((k - 1) + 1)) : Fin 5 :=
  ⟨occupationSlot k v i, occupationSlot_lt_five k v i⟩

theorem classSlots_count {v : List ℕ} (hv : v.length = 5) (g : Fin 5) :
    (classSlots v).count g.val = v[g.val]?.getD 0 := by
  match v, hv with
  | [a, b, c, d, e], _ =>
    fin_cases g <;> simp [classSlots, List.count_replicate, List.count_append]

theorem slotMap_fiber_card {k : ℕ} {v : List ℕ} (hc : (k, v) ∈ correctionGridCases)
    (g : Fin 5) : Fintype.card {i // slotMap k v i = g} = v[g.val]?.getD 0 := by
  have hc' := hc
  rw [correctionGridCases] at hc'
  obtain ⟨j, -, hd⟩ := List.mem_flatMap.mp hc'
  obtain ⟨w, hw, he⟩ := List.mem_map.mp hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have hlen := (composition_has_length_and_sum hw).1
  rw [fiber_card_eq_count, Fin.univ_val_map, Multiset.coe_count,
    ← List.count_map_of_injective _ Fin.val Fin.val_injective, List.map_ofFn]
  have : (Fin.val ∘ slotMap (j + 3) w) = occupationSlot (j + 3) w := rfl
  rw [this, occupationSlots_as_list (by omega) hw, classSlots_count hlen]

theorem prime_fiber_card {N p k : ℕ} {v : List ℕ} (hp : p ∈ correctionPrimes N (k, v))
    (g : Fin 5) :
    Fintype.card {q : {q // q ∈ (N - p).primeFactors} // factorClass N q.1 = g} =
      v[g.val]?.getD 0 := by
  classical
  unfold correctionPrimes at hp
  obtain ⟨-, hw, hoc⟩ := mem_filter.mp hp
  obtain ⟨-, -, h2, hsq, -⟩ := hw
  have hv : remainderOccupation N (N - p) = v := (Prod.mk.inj hoc).2
  have hnd : (N - p).primeFactorsList.Nodup :=
    (Nat.squarefree_iff_nodup_primeFactorsList (by omega)).mp hsq
  have hval : (N - p).primeFactors.val = ↑(N - p).primeFactorsList := by
    rw [Nat.primeFactors, List.toFinset_val, hnd.dedup]
  rw [fiber_card_eq_count]
  have hmap : Multiset.map (fun q : {q // q ∈ (N - p).primeFactors} => factorClass N q.1)
      Finset.univ.val = ↑(factorClasses N (N - p)) := by
    rw [factorClasses, ← Multiset.map_coe, ← hval]
    rw [Finset.univ_eq_attach, Finset.attach_val, ]
    exact Multiset.attach_map_val' _ _
  rw [hmap, Multiset.coe_count, ← hv]
  fin_cases g <;> simp [remainderOccupation]

theorem case_length {k : ℕ} {v : List ℕ} (hc : (k, v) ∈ correctionGridCases) :
    v.length = 5 := by
  rw [correctionGridCases] at hc
  obtain ⟨j, -, hd⟩ := List.mem_flatMap.mp hc
  obtain ⟨w, hw, he⟩ := List.mem_map.mp hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact (composition_has_length_and_sum hw).1

/-- A class-preserving bijection from the slots onto the prime factors of `N - p`. -/
theorem fiber_lift {N k : ℕ} {v : List ℕ} (hc : (k, v) ∈ correctionGridCases)
    {p : ℕ} (hp : p ∈ correctionPrimes N (k, v)) :
    ∃ e : Fin ((k - 1) + 1) ≃ {q // q ∈ (N - p).primeFactors},
      ∀ i, factorClass N (e i).1 = slotMap k v i := by
  classical
  have h : ∀ g : Fin 5, {i // slotMap k v i = g} ≃
      {q : {q // q ∈ (N - p).primeFactors} // factorClass N q.1 = g} := fun g =>
    Fintype.equivOfCardEq (by rw [slotMap_fiber_card hc, prime_fiber_card hp])
  exact ⟨Equiv.ofFiberEquiv h, fun i => Equiv.ofFiberEquiv_map h i⟩

/-- Slot permutations preserving the class of every slot. -/
noncomputable def slotStab (k : ℕ) (v : List ℕ) : Finset (Equiv.Perm (Fin ((k - 1) + 1))) := by
  classical
  exact univ.filter fun σ => slotMap k v ∘ σ = slotMap k v

theorem slotStab_card {k : ℕ} {v : List ℕ} (hc : (k, v) ∈ correctionGridCases) :
    (slotStab k v).card = occupationFactorials v := by
  classical
  have h1 : (slotStab k v).card = Fintype.card {σ : Equiv.Perm (Fin ((k - 1) + 1)) //
      slotMap k v ∘ σ = slotMap k v} := by
    rw [Fintype.card_subtype]; unfold slotStab; congr 1
  rw [h1, DomMulAct.stabilizer_card]
  simp_rw [slotMap_fiber_card hc]
  have hlen := case_length hc
  match v, hlen with
  | [a, b, c, d, e], _ => simp [occupationFactorials, Fin.prod_univ_five, mul_assoc]

/-- Combinatorial lift (V7 §6: "There are `∏ vᵢ!` orderings within the fixed
allocation for each squarefree product"). -/
theorem occupation_lift {N : ℕ} (hN : 2 ≤ N) {c : ℕ × List ℕ}
    (hc : c ∈ correctionGridCases) :
    (occupationFactorials c.2 : ℝ) * (correctionPrimes N c).card ≤
      (productTuples ((c.1 - 1) + 1) (occupationSet c.1 c.2) N).card := by
  classical
  obtain ⟨k, v⟩ := c
  dsimp only
  have key : ∀ p ∈ correctionPrimes N (k, v), ∃ T : Finset (ℕ × (Fin ((k - 1) + 1) → ℕ)),
      T ⊆ productTuples ((k - 1) + 1) (occupationSet k v) N ∧
      (∀ x ∈ T, x.1 = p) ∧ T.card = occupationFactorials v := by
    intro p hp
    obtain ⟨e, he⟩ := fiber_lift hc hp
    have hp' := hp
    unfold correctionPrimes at hp'
    obtain ⟨hpN, hw, -⟩ := mem_filter.mp hp'
    obtain ⟨hpp, -, h2, hsq, hbig⟩ := hw
    have hpN' : p < N := mem_range.mp hpN
    let Φ : Equiv.Perm (Fin ((k - 1) + 1)) → ℕ × (Fin ((k - 1) + 1) → ℕ) :=
      fun σ => (p, fun i => ((e (σ i)) : ℕ))
    have hinj : Function.Injective Φ := by
      intro σ τ h
      ext i
      have h' := congrFun (Prod.mk.inj h).2 i
      have := e.injective (Subtype.ext h')
      rw [this]
    refine ⟨(slotStab k v).image Φ, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hx
      have hσ' : slotMap k v ∘ σ = slotMap k v := by
        unfold slotStab at hσ; exact (mem_filter.mp hσ).2
      have hfac : ∀ i, (((e (σ i)) : ℕ)).Prime ∧ ((e (σ i)) : ℕ) ∣ N - p := fun i =>
        ⟨Nat.prime_of_mem_primeFactors (e (σ i)).2, Nat.dvd_of_mem_primeFactors (e (σ i)).2⟩
      have hle : ∀ i, ((e (σ i)) : ℕ) ≤ N := fun i =>
        (Nat.le_of_dvd (by omega) (hfac i).2).trans (Nat.sub_le _ _)
      unfold productTuples
      simp only [mem_filter, mem_product, mem_range, Fintype.mem_piFinset, Φ]
      refine ⟨⟨hpN', fun i => Nat.lt_succ_of_le (hle i)⟩, hpp, fun i => (hfac i).1, ?_, ?_⟩
      · have := Equiv.prod_comp (σ.trans e) (fun b : {q // q ∈ (N - p).primeFactors} => (b : ℕ))
        simp only [Equiv.trans_apply] at this
        rw [this]
        exact (Finset.prod_coe_sort (N - p).primeFactors id).trans
          (Nat.prod_primeFactors_of_squarefree hsq)
      · intro i
        have hq0 : 0 < ((e (σ i)) : ℕ) := (hfac i).1.pos
        have hlo := hbig _ (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp (e (σ i)).2)
        have hb := band_of_factorClass hN hq0 hlo (hle i)
        rw [he, ← Function.comp_apply (f := slotMap k v), hσ'] at hb
        exact hb
    · intro x hx
      obtain ⟨σ, -, rfl⟩ := mem_image.mp hx
      rfl
    · rw [card_image_of_injective _ hinj, slotStab_card hc]
  choose! T hTsub hTfst hTcard using key
  have hdisj : ((correctionPrimes N (k, v) : Set ℕ)).PairwiseDisjoint T := by
    intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact hpq ((hTfst p hp x hx).symm.trans (hTfst q hq x hx'))
  have hle := Finset.card_le_card (Finset.biUnion_subset.mpr (fun p hp => hTsub p hp))
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hTcard, Finset.sum_const,
    smul_eq_mul] at hle
  rw [mul_comm]
  exact_mod_cast hle

/-- The sum of the coordinates as a linear functional. -/
def sumLinear (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun t := ∑ j, t j
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum]

theorem sumLinear_apply {d : ℕ} (t : Fin d → ℝ) : sumLinear d t = ∑ j, t j := rfl

/-- A level set of a nonzero linear functional is Lebesgue-null. -/
theorem volume_level_zero {d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) (x₀ : Fin d → ℝ)
    (hx₀ : L x₀ ≠ 0) (c : ℝ) : volume {t : Fin d → ℝ | L t = c} = 0 := by
  let s : AffineSubspace ℝ (Fin d → ℝ) :=
    (affineSpan ℝ ({c} : Set ℝ)).comap L.toAffineMap
  have hmem : ∀ t, t ∈ s ↔ L t = c := by
    intro t
    simp [s, AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton]
  have hs : (s : Set (Fin d → ℝ)) = {t | L t = c} := by
    ext t; exact hmem t
  have hne : s ≠ ⊤ := by
    intro h
    have h0 : (0 : Fin d → ℝ) ∈ s := by rw [h]; exact AffineSubspace.mem_top ℝ _ _
    have h1 : x₀ ∈ s := by rw [h]; exact AffineSubspace.mem_top ℝ _ _
    have e0 := (hmem 0).mp h0
    have e1 := (hmem x₀).mp h1
    rw [map_zero] at e0
    exact hx₀ (e1.trans e0.symm)
  rw [← hs]
  exact Measure.addHaar_affineSubspace volume s hne

/-- Closing the bands changes the simplex region only on a null set. -/
theorem closed_ae_eq_manuscript {d : ℕ} (hd : 0 < d) (g : Fin (d + 1) → ℕ) :
    {t : Fin d → ℝ | ∀ i, simplexCoordinates t i ∈ closedBand (g i)} =ᵐ[volume]
      manuscriptRegion g := by
  have htop : (hi 4 : ℝ) / mesh = 1 := by norm_num [hi, endpoints, mesh]
  have hsub : manuscriptRegion g ⊆
      {t : Fin d → ℝ | ∀ i, simplexCoordinates t i ∈ closedBand (g i)} := by
    intro t ht
    simp only [manuscriptRegion, Set.mem_ofPred_eq] at ht ⊢
    intro i
    have h := ht i
    unfold manuscriptBand at h
    unfold closedBand
    split_ifs at h with hg
    · rw [hg, htop]; rw [hg] at h; exact h
    · exact Set.Ico_subset_Icc_self h
  have hnull : ∀ i : Fin (d + 1), volume {t : Fin d → ℝ |
      simplexCoordinates t i = (hi (g i) : ℝ) / mesh} = 0 := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      have hx : sumLinear d (Pi.single ⟨0, hd⟩ 1) ≠ 0 := by simp [sumLinear_apply]
      have heq : {t : Fin d → ℝ | simplexCoordinates t (Fin.last d) =
          (hi (g (Fin.last d)) : ℝ) / mesh} =
          {t | sumLinear d t = 1 - (hi (g (Fin.last d)) : ℝ) / mesh} := by
        ext t
        simp only [Set.mem_ofPred_eq, simplexCoordinates, Fin.snoc_last, sumLinear_apply]
        constructor <;> intro h <;> linarith
      rw [heq]
      exact volume_level_zero _ _ hx _
    | cast j =>
      have hx : (LinearMap.proj j : (Fin d → ℝ) →ₗ[ℝ] ℝ) (Pi.single j 1) ≠ 0 := by simp
      have heq : {t : Fin d → ℝ | simplexCoordinates t (Fin.castSucc j) =
          (hi (g (Fin.castSucc j)) : ℝ) / mesh} =
          {t | (LinearMap.proj j : (Fin d → ℝ) →ₗ[ℝ] ℝ) t =
            (hi (g (Fin.castSucc j)) : ℝ) / mesh} := by
        ext t
        simp [simplexCoordinates, Fin.snoc_castSucc]
      rw [heq]
      exact volume_level_zero _ _ hx _
  rw [ae_eq_set]
  constructor
  · apply measure_mono_null _ (measure_iUnion_null hnull)
    rintro t ⟨htC, htM⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    by_contra hall
    push Not at hall
    apply htM
    simp only [manuscriptRegion, Set.mem_ofPred_eq]
    intro i
    have hc : simplexCoordinates t i ∈ closedBand (g i) := htC i
    unfold closedBand at hc
    unfold manuscriptBand
    split_ifs with hg
    · rw [hg] at hc ⊢; rw [htop] at hc; exact hc
    · exact ⟨hc.1, lt_of_le_of_ne hc.2 (hall i)⟩
  · rw [Set.sdiff_eq_empty.mpr hsub]; exact measure_empty

/-- The closed region has the simplex mass of the half-open region. -/
theorem simplexMass_occupationSet {c : ℕ × List ℕ} (hc : c ∈ correctionGridCases) :
    simplexMass (c.1 - 1) (occupationSet c.1 c.2) = occupationRegionMass c.1 c.2 := by
  rw [correctionGridCases] at hc
  obtain ⟨i, hi, hd⟩ := List.mem_flatMap.mp hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
  have hir := List.mem_range.mp hi
  dsimp only
  rw [occupationRegionMass_eq_manuscript (by omega) hv]
  unfold simplexMass
  apply setIntegral_congr_set
  exact closed_ae_eq_manuscript (by omega) _

theorem one_le_occupationFactorials (v : List ℕ) : (1 : ℝ) ≤ occupationFactorials v := by
  have h : 0 < occupationFactorials v := by
    unfold occupationFactorials
    apply List.prod_pos
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.factorial_pos a
  exact_mod_cast h

/-- Per-occupation asymptotic upper bounds, the hypotheses of
`refinedCorrectionUpper_of_occupations`. -/
theorem occupationUpper_of_upper (hU : FourMarkUpper) :
    ∀ c ∈ correctionGridCases, AsymptoticUpper (correctionOccupationNormalized c)
      (refinedK * occupationRegionMass c.1 c.2 / (occupationFactorials c.2 : ℝ)) := by
  intro c hc
  have hrank := (correctionGridCases_mem c.1 c.2).mp hc
  have hup := hU (c.1 - 1) (by omega) (9 / 100) (by norm_num) (occupationSet c.1 c.2)
    (occupationSet_isClosed _ _) (occupationSet_subset _ _)
  rw [simplexMass_occupationSet hc] at hup
  have hF := one_le_occupationFactorials c.2
  have hF0 : (0 : ℝ) < occupationFactorials c.2 := by linarith
  intro ε hε
  obtain ⟨n, hn⟩ := hup ε hε
  refine ⟨max 2 n, fun N hN he => ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have h1 := hn N ((le_max_right _ _).trans hN) he
  have hH := H_pos hN2
  have hlift := occupation_lift hN2 hc
  have hcnt : correctionOccupationNormalized c N ≤
      productNormalized ((c.1 - 1) + 1) (occupationSet c.1 c.2) N /
        occupationFactorials c.2 := by
    unfold correctionOccupationNormalized productNormalized
    rw [div_div, div_le_div_iff₀ hH (by positivity)]
    nlinarith
  have hε' : ε / occupationFactorials c.2 ≤ ε := div_le_self hε.le hF
  calc correctionOccupationNormalized c N
      ≤ _ := hcnt
    _ ≤ (refinedK * occupationRegionMass c.1 c.2 + ε) / occupationFactorials c.2 :=
        div_le_div_of_nonneg_right h1 hF0.le
    _ = refinedK * occupationRegionMass c.1 c.2 / occupationFactorials c.2 +
          ε / occupationFactorials c.2 := add_div _ _ _
    _ ≤ _ := by linarith

/-- **V7 §6, high-rank correction.** -/
theorem highRankCorrection_of_upper (hU : FourMarkUpper) :
    AsymptoticUpper correctionNormalized (refinedK * refinedJ) :=
  refinedCorrectionUpper_of_occupations (occupationUpper_of_upper hU)

end Goldbach1745928.V7.Correction
