import Goldbach1745928.V7.Upper.BoxCover2

/-!
# BoxCover, part 3: the tuple mass (PNT for the last prime, Mertens for the others)

`tupleSet k a b N`: labelled prime tuples with product `< N` and exponent vector in
`[a, b]`. For `a > 0`, eventually `#tupleSet ≤ (simplexMass + δ) N / log N`.
-/

open Finset MeasureTheory Set Filter

namespace Goldbach1745928.V7.Upper.BoxCover

open CorrectionGeometry CorrectionGeometry.ExactGrid

open AnalyticNumberTheory.Mertens

theorem log_div_le_iff {N p : ℕ} (hN : 2 ≤ N) (hp : 1 ≤ p) {v : ℝ} :
    Real.log p / Real.log N ≤ v ↔ (p : ℝ) ≤ (N : ℝ) ^ v := by
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [div_le_iff₀ hlogN, Real.le_rpow_iff_log_le (by exact_mod_cast (by omega : 0 < p))
    (by exact_mod_cast (by omega : 0 < N))]

theorem lt_log_div_iff {N p : ℕ} (hN : 2 ≤ N) (hp : 1 ≤ p) {u : ℝ} :
    u < Real.log p / Real.log N ↔ (N : ℝ) ^ u < p := by
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [lt_div_iff₀ hlogN, Real.rpow_lt_iff_lt_log (by exact_mod_cast (by omega : 0 < N))
    (by exact_mod_cast (by omega : 0 < p)), mul_comm]

theorem rpow_exponent_eq {N p : ℕ} (hN : 2 ≤ N) (hp : 1 ≤ p) :
    (N : ℝ) ^ (Real.log p / Real.log N) = p := by
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < N)), mul_div_cancel₀ _ hlogN.ne',
    Real.exp_log (by exact_mod_cast (by omega : 0 < p))]

theorem prod_eq_rpow {d N : ℕ} (hN : 2 ≤ N) (x : Fin d → ℕ) (hx : ∀ i, 1 ≤ x i) :
    (∏ i, (x i : ℝ)) = (N : ℝ) ^ (∑ i, exponentVector N x i) := by
  rw [Real.rpow_sum_of_pos (by exact_mod_cast (by omega : 0 < N))]
  exact Finset.prod_congr rfl fun i _ => (rpow_exponent_eq hN (hx i)).symm

/-- Mertens bound for reciprocal sums over a product of exponent intervals. -/
theorem sum_inv_prod_le {d N : ℕ} (hN : 2 ≤ N) (u v : Fin d → ℝ) (huv : ∀ i, u i ≤ v i)
    (s : Finset (Fin d → ℕ))
    (hs : ∀ x ∈ s, ∀ i, (x i).Prime ∧ u i < exponentVector N x i ∧ exponentVector N x i ≤ v i) :
    ∑ x ∈ s, ∏ i, (1 / (x i : ℝ)) ≤
      ∏ i, (primeReciprocalSum ⌊(N : ℝ) ^ v i⌋₊ - primeReciprocalSum ⌊(N : ℝ) ^ u i⌋₊) := by
  classical
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  let T : Fin d → Finset ℕ := fun i => primesUpTo ⌊(N : ℝ) ^ v i⌋₊ \ primesUpTo ⌊(N : ℝ) ^ u i⌋₊
  have hsub : s ⊆ Fintype.piFinset T := by
    intro x hx
    refine Fintype.mem_piFinset.mpr fun i => ?_
    obtain ⟨hp, hu, hv⟩ := hs x hx i
    have h1 := hp.one_lt.le
    rw [Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo]
    refine ⟨⟨hp, Nat.le_floor ((log_div_le_iff hN h1).mp hv)⟩, fun h => ?_⟩
    have := (lt_log_div_iff hN h1).mp hu
    have h2 := (Nat.cast_le (α := ℝ)).mpr h.2
    have h3 := Nat.floor_le (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ N) (u i))
    linarith
  calc ∑ x ∈ s, ∏ i, (1 / (x i : ℝ)) ≤ ∑ x ∈ Fintype.piFinset T, ∏ i, (1 / (x i : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
          Finset.prod_nonneg fun i _ => by positivity
    _ = ∏ i, ∑ p ∈ T i, (1 / (p : ℝ)) := (Finset.prod_univ_sum T fun _ p => 1 / (p : ℝ)).symm
    _ = _ := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.sum_sdiff_eq_sub (primesUpTo_mono (Nat.floor_le_floor
          (Real.rpow_le_rpow_of_exponent_le hN1 (huv i))))]
        rfl

/-- The first `d` primes. -/
noncomputable def initSet (d : ℕ) (a b : Fin (d + 1) → ℝ) (N : ℕ) : Finset (Fin d → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin d => range N).filter fun x =>
    ∀ i, (x i).Prime ∧ a i.castSucc ≤ exponentVector N x i ∧ exponentVector N x i ≤ b i.castSucc

/-- The admissible last primes over a fixed initial tuple. -/
noncomputable def fcount {d : ℕ} (N : ℕ) (ad bd : ℝ) (x : Fin d → ℕ) : ℕ := by
  classical
  exact ((range N).filter fun q => q.Prime ∧ q * ∏ i, x i < N ∧
    ad ≤ Real.log q / Real.log N ∧ Real.log q / Real.log N ≤ bd).card

theorem card_tupleSet_le_sum (d : ℕ) (a b : Fin (d + 1) → ℝ) (N : ℕ) :
    (tupleSet (d + 1) a b N).card ≤
      ∑ x ∈ initSet d a b N, fcount N (a (Fin.last d)) (b (Fin.last d)) x := by
  classical
  have hmem : ∀ ℓ ∈ tupleSet (d + 1) a b N, (∀ i, ℓ i < N) ∧ (∀ i, (ℓ i).Prime) ∧
      (∏ i, ℓ i) < N ∧ exponentVector N ℓ ∈ Icc a b := fun ℓ hℓ => by
    simp only [tupleSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hℓ
    exact ⟨hℓ.1, hℓ.2⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := Fin.init) (t := initSet d a b N)]
  · refine Finset.sum_le_sum fun x hx => ?_
    unfold fcount
    refine Finset.card_le_card_of_injOn (fun ℓ => ℓ (Fin.last d)) ?_ ?_
    · intro ℓ hℓ
      obtain ⟨hℓT, rfl⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨hlt, hp, hprod, hexp⟩ := hmem ℓ hℓT
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range]
      refine ⟨hlt _, hp _, ?_, hexp.1 _, hexp.2 _⟩
      rw [Fin.prod_univ_castSucc] at hprod
      simpa [Fin.init, mul_comm] using hprod
    · intro ℓ hℓ ℓ' hℓ' he
      obtain ⟨-, h1⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨-, h2⟩ := Finset.mem_filter.mp hℓ'
      rw [← Fin.snoc_init_self ℓ, ← Fin.snoc_init_self ℓ', h1, h2]
      simp only at he
      rw [he]
  · intro ℓ hℓ
    obtain ⟨hlt, hp, -, hexp⟩ := hmem ℓ hℓ
    simp only [initSet, Finset.coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset,
      Finset.mem_range]
    exact ⟨fun i => hlt _, fun i => ⟨hp _, hexp.1 _, hexp.2 _⟩⟩

theorem le_log_div_iff {N p : ℕ} (hN : 2 ≤ N) (hp : 1 ≤ p) {u : ℝ} :
    u ≤ Real.log p / Real.log N ↔ (N : ℝ) ^ u ≤ p := by
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [le_div_iff₀ hlogN, Real.rpow_le_iff_le_log (by exact_mod_cast (by omega : 0 < N))
    (by exact_mod_cast (by omega : 0 < p)), mul_comm]

theorem initSet_prime {d : ℕ} {a b : Fin (d + 1) → ℝ} {N : ℕ} {x : Fin d → ℕ}
    (hx : x ∈ initSet d a b N) : ∀ i, (x i).Prime ∧ a i.castSucc ≤ exponentVector N x i ∧
      exponentVector N x i ≤ b i.castSucc := by
  simp only [initSet, Finset.mem_filter] at hx
  exact hx.2

theorem inv_prod_eq {d N : ℕ} (hN : 2 ≤ N) (x : Fin d → ℕ) (hx : ∀ i, 1 ≤ x i) :
    (∏ i, (1 / (x i : ℝ))) = 1 / (N : ℝ) ^ (∑ i, exponentVector N x i) := by
  rw [← prod_eq_rpow hN x hx, Finset.prod_div_distrib, Finset.prod_const_one]

theorem fcount_zero {d N : ℕ} (hN : 2 ≤ N) {ad bd : ℝ} {x : Fin d → ℕ} (hx : ∀ i, 1 ≤ x i)
    (hs : 1 - ∑ i, exponentVector N x i ≤ ad) : fcount N ad bd x = 0 := by
  classical
  unfold fcount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro q - ⟨hq, hlt, hlo, -⟩
  have h1 := (le_log_div_iff hN hq.one_lt.le).mp hlo
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlt' : (q : ℝ) * ∏ i, (x i : ℝ) < N := by exact_mod_cast hlt
  rw [prod_eq_rpow hN x hx] at hlt'
  have h2 : (N : ℝ) ^ (ad + ∑ i, exponentVector N x i) < (N : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
    calc _ ≤ (q : ℝ) * (N : ℝ) ^ (∑ i, exponentVector N x i) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ < N := hlt'
  rw [Real.rpow_lt_rpow_left_iff hN1] at h2
  linarith

theorem fcount_far {d N : ℕ} (hN : 2 ≤ N) {ad bd η' : ℝ} (hbd : 0 ≤ bd) {x : Fin d → ℕ}
    (hx : ∀ i, 1 ≤ x i) (hs : bd + η' < 1 - ∑ i, exponentVector N x i) :
    (fcount N ad bd x : ℝ) ≤ 2 * (N : ℝ) ^ (1 - η') * ∏ i, (1 / (x i : ℝ)) := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hsub : ((range N).filter fun q => q.Prime ∧ q * ∏ i, x i < N ∧
      ad ≤ Real.log q / Real.log N ∧ Real.log q / Real.log N ≤ bd) ⊆
      range (⌊(N : ℝ) ^ bd⌋₊ + 1) := by
    intro q hq
    obtain ⟨-, hp, -, -, hhi⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
      ((log_div_le_iff hN hp.one_lt.le).mp hhi)))
  have hc : (fcount N ad bd x : ℝ) ≤ (N : ℝ) ^ bd + 1 := by
    unfold fcount
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    have h2 : ((⌊(N : ℝ) ^ bd⌋₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ bd + 1 := by
      push_cast; linarith [Nat.floor_le (Real.rpow_nonneg hN0.le bd)]
    exact (Nat.cast_le.mpr this).trans h2
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ bd := Real.one_le_rpow hN1 hbd
  have h3 : (N : ℝ) ^ bd ≤ (N : ℝ) ^ (1 - η') * ∏ i, (1 / (x i : ℝ)) := by
    rw [inv_prod_eq hN x hx, mul_one_div, ← Real.rpow_sub hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  linarith

theorem fcount_near {d N : ℕ} (hN : 2 ≤ N) {ad bd η X₀ : ℝ} {x : Fin d → ℕ}
    (hx : ∀ i, 1 ≤ x i) (hs : ad < 1 - ∑ i, exponentVector N x i)
    (hX : X₀ ≤ (N : ℝ) ^ ad)
    (hpnt : ∀ y ≥ X₀, (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ (1 + η) * (y / Real.log y)) :
    (fcount N ad bd x : ℝ) ≤ (1 + η) * (N / Real.log N) *
      ((∏ i, (1 / (x i : ℝ))) / (1 - ∑ i, exponentVector N x i)) := by
  classical
  set σ := ∑ i, exponentVector N x i with hσ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hQ := prod_eq_rpow hN x hx
  have hQpos : (0 : ℝ) < ∏ i, (x i : ℝ) := by rw [hQ]; positivity
  set y : ℝ := (N : ℝ) / ∏ i, (x i : ℝ) with hy
  have hyeq : y = (N : ℝ) ^ (1 - σ) := by
    rw [hy, hQ, Real.rpow_sub hN0, Real.rpow_one]
  have hsub : ((range N).filter fun q => q.Prime ∧ q * ∏ i, x i < N ∧
      ad ≤ Real.log q / Real.log N ∧ Real.log q / Real.log N ≤ bd) ⊆
      Nat.primesBelow (⌊y⌋₊ + 1) := by
    intro q hq
    obtain ⟨-, hp, hlt, -, -⟩ := Finset.mem_filter.mp hq
    refine Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), hp⟩
    have hlt' : (q : ℝ) * ∏ i, (x i : ℝ) < N := by exact_mod_cast hlt
    rw [hy, le_div_iff₀ hQpos]
    exact hlt'.le
  have hc : (fcount N ad bd x : ℝ) ≤ Nat.primeCounting ⌊y⌋₊ := by
    unfold fcount
    have := Finset.card_le_card hsub
    rw [Nat.primesBelow_card_eq_primeCounting'] at this
    exact_mod_cast this
  have hyX : X₀ ≤ y := hX.trans (by
    rw [hyeq]; exact Real.rpow_le_rpow_of_exponent_le hN1 hs.le)
  have hlogy : Real.log y = (1 - σ) * Real.log N := by
    rw [hyeq, Real.log_rpow hN0]
  refine hc.trans ((hpnt y hyX).trans (le_of_eq ?_))
  rw [hlogy, hy, inv_prod_eq hN x hx, ← hQ]
  field_simp

/-- The grid cells meeting the region. -/
noncomputable def Jset (d : ℕ) (h : ℝ) (a b : Fin (d + 1) → ℝ) (η' : ℝ) : Finset (Fin d → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin d => range (⌈1 / h⌉₊ + 1)).filter fun j =>
    (cell h j ∩ regionR a b η').Nonempty

theorem Jset_pos {d : ℕ} {h α η' : ℝ} {a b : Fin (d + 1) → ℝ} (haα : ∀ i, α ≤ a i)
    (hdh : d * h < α) {j : Fin d → ℕ} (hj : j ∈ Jset d h a b η') :
    0 < 1 - ∑ i, ((j i : ℝ) + 1) * h := by
  classical
  simp only [Jset, Finset.mem_filter] at hj
  obtain ⟨t, ht⟩ := hj.2
  have := (cell_lower haα ht).2
  linarith

theorem exists_cell {d : ℕ} {h η' : ℝ} (hh : 0 < h) {a b : Fin (d + 1) → ℝ} {t : Fin d → ℝ}
    (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1) (htR : t ∈ regionR a b η') :
    ∃ j ∈ Jset d h a b η', t ∈ cell h j := by
  classical
  let j : Fin d → ℕ := fun i => ⌈t i / h⌉₊ - 1
  have hc : ∀ i, 1 ≤ ⌈t i / h⌉₊ := fun i => Nat.one_le_iff_ne_zero.mpr
    (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (div_pos (ht0 i) hh)))
  have hjc : ∀ i, (j i : ℝ) = (⌈t i / h⌉₊ : ℝ) - 1 := fun i => by
    simp only [j]; rw [Nat.cast_sub (hc i)]; simp
  have hmem : t ∈ cell h j := by
    simp only [cell, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc]
    intro i
    rw [hjc i]
    have h1 := Nat.ceil_lt_add_one (div_pos (ht0 i) hh).le
    have h2 := Nat.le_ceil (t i / h)
    constructor
    · have : ((⌈t i / h⌉₊ : ℝ) - 1) < t i / h := by linarith
      rwa [lt_div_iff₀ hh] at this
    · have : t i / h ≤ ((⌈t i / h⌉₊ : ℝ) - 1 + 1) := by linarith
      rwa [div_le_iff₀ hh] at this
  refine ⟨j, ?_, hmem⟩
  simp only [Jset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun i => ?_, t, hmem, htR⟩
  have : ⌈t i / h⌉₊ ≤ ⌈1 / h⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right (ht1 i) hh.le)
  simp only [j]
  omega

/-- The majorant of `fcount`: near part split over the cells, far part. -/
noncomputable def gfun {d : ℕ} (N : ℕ) (η η' h : ℝ) (J : Finset (Fin d → ℕ)) (x : Fin d → ℕ) : ℝ := by
  classical
  exact (1 + η) * (N / Real.log N) * ∑ j ∈ J, (if exponentVector N x ∈ cell h j then
      (∏ i, (1 / (x i : ℝ))) / (1 - ∑ i, ((j i : ℝ) + 1) * h) else 0) +
    2 * (N : ℝ) ^ (1 - η') * ∏ i, (1 / (x i : ℝ))

theorem fcount_le_gfun {d N : ℕ} (hN : 2 ≤ N) {a b : Fin (d + 1) → ℝ} {α η η' h X₀ : ℝ}
    (haα : ∀ i, α ≤ a i) (hbd : 0 ≤ b (Fin.last d)) (hη : 0 ≤ η) (hh : 0 < h)
    (hdh : d * h < α) (hX : X₀ ≤ (N : ℝ) ^ a (Fin.last d))
    (hpnt : ∀ y ≥ X₀, (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ (1 + η) * (y / Real.log y))
    {x : Fin d → ℕ} (hx : x ∈ initSet d a b N) :
    (fcount N (a (Fin.last d)) (b (Fin.last d)) x : ℝ) ≤ gfun N η η' h (Jset d h a b η') x := by
  classical
  have hxp := initSet_prime hx
  have hx1 : ∀ i, 1 ≤ x i := fun i => (hxp i).1.one_lt.le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hP0 : 0 ≤ ∏ i, (1 / (x i : ℝ)) := Finset.prod_nonneg fun i _ => by positivity
  have hterm : ∀ j ∈ Jset d h a b η', 0 ≤ (if exponentVector N x ∈ cell h j then
      (∏ i, (1 / (x i : ℝ))) / (1 - ∑ i, ((j i : ℝ) + 1) * h) else 0) := fun j hj => by
    split_ifs
    · exact div_nonneg hP0 (Jset_pos haα hdh hj).le
    · exact le_refl _
  have hA0 : 0 ≤ (1 + η) * (N / Real.log N) * ∑ j ∈ Jset d h a b η', (if exponentVector N x ∈ cell h j then
      (∏ i, (1 / (x i : ℝ))) / (1 - ∑ i, ((j i : ℝ) + 1) * h) else 0) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg hterm)
  have hB0 : 0 ≤ 2 * (N : ℝ) ^ (1 - η') * ∏ i, (1 / (x i : ℝ)) := by positivity
  unfold gfun
  set σ := ∑ i, exponentVector N x i with hσ
  by_cases h1 : 1 - σ ≤ a (Fin.last d)
  · rw [fcount_zero hN hx1 h1]; simp only [Nat.cast_zero]; linarith
  by_cases h2 : b (Fin.last d) + η' < 1 - σ
  · have := fcount_far hN (ad := a (Fin.last d)) hbd hx1 h2; linarith
  rw [not_le] at h1
  rw [not_lt] at h2
  have ht0 : ∀ i, 0 < exponentVector N x i := fun i =>
    div_pos (Real.log_pos (by exact_mod_cast (hxp i).1.one_lt)) hlogN
  have hσi : ∀ i, exponentVector N x i ≤ σ := fun i =>
    Finset.single_le_sum (fun j _ => (ht0 j).le) (Finset.mem_univ i)
  have had : 0 < a (Fin.last d) := lt_of_lt_of_le (by
    have := haα 0; linarith [show (0:ℝ) ≤ d * h by positivity]) (haα (Fin.last d))
  have htR : exponentVector N x ∈ regionR a b η' :=
    ⟨fun i => ⟨(hxp i).2.1, (hxp i).2.2⟩, h1.le, h2⟩
  obtain ⟨j, hj, hjc⟩ := exists_cell hh ht0 (fun i => by linarith [hσi i]) htR
  have hnear := fcount_near (bd := b (Fin.last d)) hN hx1 h1 hX hpnt
  have hv := Jset_pos haα hdh hj
  have hσv : σ ≤ ∑ i, ((j i : ℝ) + 1) * h := Finset.sum_le_sum fun i _ => by
    have := (mem_cell.mp hjc i).2; exact this
  have hle : (∏ i, (1 / (x i : ℝ))) / (1 - σ) ≤
      (∏ i, (1 / (x i : ℝ))) / (1 - ∑ i, ((j i : ℝ) + 1) * h) :=
    div_le_div_of_nonneg_left hP0 hv (by linarith)
  have hsingle := Finset.single_le_sum hterm hj
  rw [if_pos hjc] at hsingle
  have hc : 0 ≤ (1 + η) * (N / Real.log N) := by positivity
  have := mul_le_mul_of_nonneg_left (hle.trans hsingle) hc
  linarith

/-- Mertens weight of a cell at height `N`. -/
noncomputable def mcell {d : ℕ} (N : ℕ) (h : ℝ) (j : Fin d → ℕ) : ℝ :=
  ∏ i, (primeReciprocalSum ⌊(N : ℝ) ^ (((j i : ℝ) + 1) * h)⌋₊ -
    primeReciprocalSum ⌊(N : ℝ) ^ ((j i : ℝ) * h)⌋₊)

/-- Mertens weight of the whole initial box at height `N`. -/
noncomputable def mbox {d : ℕ} (N : ℕ) (a b : Fin (d + 1) → ℝ) : ℝ :=
  ∏ i : Fin d, (primeReciprocalSum ⌊(N : ℝ) ^ b i.castSucc⌋₊ -
    primeReciprocalSum ⌊(N : ℝ) ^ (a i.castSucc / 2)⌋₊)

theorem sum_gfun_le {d N : ℕ} (hN : 2 ≤ N) {a b : Fin (d + 1) → ℝ} {α η η' h : ℝ}
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) (haα : ∀ i, α ≤ a i) (hη : 0 ≤ η) (hh : 0 < h)
    (hdh : d * h < α) :
    ∑ x ∈ initSet d a b N, gfun N η η' h (Jset d h a b η') x ≤
      (1 + η) * (N / Real.log N) * ∑ j ∈ Jset d h a b η',
          mcell N h j / (1 - ∑ i, ((j i : ℝ) + 1) * h) +
        2 * (N : ℝ) ^ (1 - η') * mbox N a b := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  unfold gfun
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_)
    (by positivity)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [← Finset.sum_filter, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (Jset_pos haα hdh hj).le
    refine sum_inv_prod_le hN _ _ (fun i => by nlinarith) _ fun x hx i => ?_
    obtain ⟨hxI, hxc⟩ := Finset.mem_filter.mp hx
    exact ⟨(initSet_prime hxI i).1, (mem_cell.mp hxc i).1, (mem_cell.mp hxc i).2⟩
  · refine sum_inv_prod_le hN _ _ (fun i => by linarith [ha i.castSucc, hab i.castSucc]) _
      fun x hx i => ?_
    obtain ⟨hp, hlo, hhi⟩ := initSet_prime hx i
    exact ⟨hp, by linarith [ha i.castSucc], hhi⟩

theorem tendsto_mcell_sum {d : ℕ} {a b : Fin (d + 1) → ℝ} {α η' h : ℝ}
    (haα : ∀ i, α ≤ a i) (hh : 0 < h) (hhα : h < α) :
    Tendsto (fun N : ℕ => ∑ j ∈ Jset d h a b η', mcell N h j / (1 - ∑ i, ((j i : ℝ) + 1) * h))
      atTop (nhds (∑ j ∈ Jset d h a b η', cellTerm h j)) := by
  classical
  refine tendsto_finsetSum _ fun j hj => ?_
  have hu : ∀ i, 0 < (j i : ℝ) * h := by
    simp only [Jset, Finset.mem_filter] at hj
    obtain ⟨t, ht⟩ := hj.2
    intro i
    have := (cell_lower haα ht).1 i
    linarith
  unfold cellTerm mcell
  refine Tendsto.div_const (tendsto_finsetProd _ fun i _ => ?_) _
  exact Goldbach1745928.PrimeReciprocalMass.exponent_interval_tendsto_nat (hu i) (by linarith [hu i])

theorem far_small {d : ℕ} {a b : Fin (d + 1) → ℝ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i)
    {η' δ : ℝ} (hη' : 0 < η') (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
      2 * (N : ℝ) ^ (1 - η') * mbox N a b ≤ δ * (N / Real.log N) := by
  have hT : Tendsto (fun N : ℕ => mbox N a b) atTop
      (nhds (∏ i : Fin d, Real.log (b i.castSucc / (a i.castSucc / 2)))) := by
    unfold mbox
    exact tendsto_finsetProd _ fun i _ => Goldbach1745928.PrimeReciprocalMass.exponent_interval_tendsto_nat
      (by linarith [ha i.castSucc]) (by linarith [ha i.castSucc, hab i.castSucc])
  set K := ∏ i : Fin d, Real.log (b i.castSucc / (a i.castSucc / 2))
  have hK : ∀ᶠ N : ℕ in atTop, mbox N a b ≤ |K| + 1 :=
    hT.eventually (ge_mem_nhds (by linarith [le_abs_self K]))
  have hK1 : 0 < |K| + 1 := by positivity
  have hlo := tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop hη').bound
    (show 0 < δ / (2 * (|K| + 1)) by positivity))
  have hev := hK.and (hlo.and (eventually_ge_atTop 2))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN₀ N hN
  simp only [Real.norm_eq_abs] at h2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [abs_of_pos hlogN, abs_of_pos (Real.rpow_pos_of_pos hN0 _)] at h2
  have hm0 : 0 ≤ mbox N a b := by
    unfold mbox
    exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr (primeReciprocalSum_mono
      (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith [ha i.castSucc, hab i.castSucc]))))
  have hsplit : (N : ℝ) ^ (1 - η') = N / (N : ℝ) ^ η' := by
    rw [Real.rpow_sub hN0, Real.rpow_one]
  rw [hsplit]
  have hpos := Real.rpow_pos_of_pos hN0 η'
  rw [show δ * (N / Real.log N) = N * δ / Real.log N by ring,
    le_div_iff₀ hlogN]
  calc 2 * (N / (N : ℝ) ^ η') * mbox N a b * Real.log N
      ≤ 2 * (N / (N : ℝ) ^ η') * (|K| + 1) * (δ / (2 * (|K| + 1)) * (N : ℝ) ^ η') := by
        gcongr
    _ = N * δ := by field_simp

theorem final_arith {m δ δ1 δ2 Lsum : ℝ} (hm0 : 0 ≤ m) (hδ : 0 < δ) (hδ1pos : 0 < δ1)
    (hδ11 : δ1 ≤ 1) (hδ18 : δ1 ≤ δ / 8) (hδ2pos : 0 < δ2) (hδ21 : δ2 ≤ 1)
    (hδ2m : δ2 * (m + 2) ≤ δ / 8) (hL : Lsum ≤ (1 + δ2) * (m + δ1)) :
    (1 + δ2) * (Lsum + δ / 16) + δ / 8 ≤ m + δ := by
  have e1 : (1 + δ2) * (Lsum + δ / 16) ≤ (1 + δ2) * ((1 + δ2) * (m + δ1) + δ / 16) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e2 : (1 + δ2) * ((1 + δ2) * (m + δ1) + δ / 16) ≤ m + δ1 + 3 * (δ2 * (m + 2)) + δ / 8 := by
    have q2 : 0 ≤ m + δ1 := by linarith
    have q1 : 2 * δ2 + δ2 * δ2 ≤ 3 * δ2 := by nlinarith
    have q3a := mul_le_mul_of_nonneg_right q1 q2
    have q3b := mul_le_mul_of_nonneg_left (by linarith : m + δ1 ≤ m + 2)
      (by linarith : 0 ≤ 3 * δ2)
    have q4 : δ2 * (δ / 16) ≤ δ / 16 := by
      have := mul_le_mul_of_nonneg_right hδ21 (by positivity : (0:ℝ) ≤ δ / 16); linarith
    have e : (1 + δ2) * ((1 + δ2) * (m + δ1) + δ / 16) =
        (m + δ1) + (2 * δ2 + δ2 * δ2) * (m + δ1) + δ / 16 + δ2 * (δ / 16) := by ring
    rw [e]
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
theorem tupleSet_upper {d : ℕ} {a b : Fin (d + 1) → ℝ} (ha : ∀ i, 0 < a i) {δ : ℝ}
    (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((tupleSet (d + 1) a b N).card : ℝ) ≤ (simplexMass d (Icc a b) + δ) * N / Real.log N := by
  classical
  by_cases hab : ∀ i, a i ≤ b i
  swap
  · rw [not_forall] at hab
    obtain ⟨i0, hi0⟩ := hab
    refine ⟨2, fun N hN => ?_⟩
    have he : tupleSet (d + 1) a b N = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      simp only [tupleSet, Finset.mem_filter] at hℓ
      have := hℓ.2.2.2
      exact hi0 ((this.1 i0).trans (this.2 i0))
    rw [he, Finset.card_empty, Nat.cast_zero]
    have := simplexMass_nonneg (b := b) ha
    have hlog := Real.log_natCast_nonneg N
    positivity
  obtain ⟨α, hα, haα⟩ := exists_pos_lower ha
  set m := simplexMass d (Icc a b) with hm
  have hm0 : 0 ≤ m := simplexMass_nonneg ha
  set δ1 : ℝ := min 1 (δ / 8) with hδ1
  have hδ1pos : 0 < δ1 := lt_min one_pos (by positivity)
  obtain ⟨ε0, hε0, hthick⟩ := simplexMass_thicken (b := b) ha hδ1pos
  set μ : ℝ := min ε0 α with hμ
  have hμpos : 0 < μ := lt_min hε0 hα
  set η' : ℝ := μ / 2 with hη'
  have hη'pos : 0 < η' := by positivity
  set δ2 : ℝ := min 1 (δ / (8 * (m + 2))) with hδ2
  have hδ2pos : 0 < δ2 := lt_min one_pos (by positivity)
  obtain ⟨ρ, hρ, hρR⟩ := Metric.eventually_nhds_iff.mp ((tendsto_Rfac hα d).eventually
    (gt_mem_nhds (show (1 : ℝ) < 1 + δ2 by linarith)))
  set h : ℝ := min (ρ / 2) (μ / (4 * (d + 1))) with hhdef
  have hhpos : 0 < h := lt_min (by linarith) (by positivity)
  have hh1 : h ≤ μ / (4 * (d + 1)) := min_le_right _ _
  have hdh : d * h ≤ μ / 4 := by
    have h4 : (d + 1 : ℝ) * h ≤ μ / 4 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (d + 1))] at hh1
      linarith
    nlinarith
  have hμα : μ ≤ α := min_le_right _ _
  have hμε : μ ≤ ε0 := min_le_left _ _
  have hhα : h < α := by
    have : (d : ℝ) * h ≥ 0 := by positivity
    have h4 : (d + 1 : ℝ) * h ≤ μ / 4 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (d + 1))] at hh1
      linarith
    nlinarith
  have hdhα : d * h < α := by linarith
  have hR : Rfac α h d < 1 + δ2 := hρR (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hhpos]; linarith [min_le_left (ρ / 2) (μ / (4 * (d + 1)))])
  have hεpos : 0 < d * h + η' := by positivity
  have hεle : d * h + η' ≤ ε0 := by linarith
  have hεα : d * h + η' < α := by linarith
  have hmε := hthick _ hεpos hεle
  have hmε0 : 0 ≤ simplexMass d (Icc (fun i => a i - (d * h + η')) fun i => b i + (d * h + η')) :=
    simplexMass_nonneg fun i => by linarith [haα i]
  have hriem := cells_riemann hα haα hhpos hη'pos.le hεα hhα (Jset d h a b η') fun j hj => by
    simp only [Jset, Finset.mem_filter] at hj; exact hj.2
  set Lsum := ∑ j ∈ Jset d h a b η', cellTerm h j with hLsum
  have hL : Lsum ≤ (1 + δ2) * (m + δ1) := by
    calc Lsum ≤ Rfac α h d * _ := hriem
      _ ≤ (1 + δ2) * simplexMass d (Icc (fun i => a i - (d * h + η')) fun i => b i + (d * h + η')) :=
          mul_le_mul_of_nonneg_right hR.le hmε0
      _ ≤ (1 + δ2) * (m + δ1) := mul_le_mul_of_nonneg_left hmε (by positivity)
  obtain ⟨X₀, hX₀⟩ := pnt_upper hδ2pos
  have had : 0 < a (Fin.last d) := ha _
  have hE2 : ∀ᶠ N : ℕ in atTop, X₀ ≤ (N : ℝ) ^ a (Fin.last d) :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop had).eventually_ge_atTop X₀)
  have hE3 : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Jset d h a b η',
      mcell N h j / (1 - ∑ i, ((j i : ℝ) + 1) * h) ≤ Lsum + δ / 16 :=
    (tendsto_mcell_sum (η' := η') haα hhpos hhα).eventually
      (ge_mem_nhds (by linarith [show 0 < δ / 16 by positivity]))
  obtain ⟨N4, hN4⟩ := far_small ha hab hη'pos (show 0 < δ / 8 by positivity)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hE2.and (hE3.and (eventually_ge_atTop (max 2 N4))))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h2, h3, h4⟩ := hN0 N hN
  have hN2 : 2 ≤ N := (le_max_left _ _).trans h4
  have hfar := hN4 N ((le_max_right _ _).trans h4)
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hY : 0 ≤ (N : ℝ) / Real.log N := by positivity
  have hsum := sum_gfun_le (η' := η') hN2 ha hab haα hδ2pos.le hhpos hdhα
  have hcard : ((tupleSet (d + 1) a b N).card : ℝ) ≤
      ∑ x ∈ initSet d a b N, gfun N δ2 η' h (Jset d h a b η') x := by
    refine (Nat.cast_le.mpr (card_tupleSet_le_sum d a b N)).trans ?_
    push_cast
    exact Finset.sum_le_sum fun x hx => fcount_le_gfun hN2 haα
      (by linarith [hab (Fin.last d)]) hδ2pos.le hhpos hdhα h2 hX₀ hx
  have hfin : (1 + δ2) * (Lsum + δ / 16) + δ / 8 ≤ m + δ := by
    have hδ21 : δ2 ≤ 1 := min_le_left _ _
    have hδ11 : δ1 ≤ 1 := min_le_left _ _
    have hδ18 : δ1 ≤ δ / 8 := min_le_right _ _
    have hδ2m : δ2 * (m + 2) ≤ δ / 8 := by
      have : δ2 ≤ δ / (8 * (m + 2)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this; linarith
    exact final_arith hm0 hδ hδ1pos hδ11 hδ18 hδ2pos hδ21 hδ2m hL
  calc ((tupleSet (d + 1) a b N).card : ℝ)
      ≤ (1 + δ2) * (N / Real.log N) * (Lsum + δ / 16) + δ / 8 * (N / Real.log N) := by
        refine hcard.trans (hsum.trans (add_le_add ?_ hfar))
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = ((1 + δ2) * (Lsum + δ / 16) + δ / 8) * (N / Real.log N) := by ring
    _ ≤ (m + δ) * (N / Real.log N) := mul_le_mul_of_nonneg_right hfin hY
    _ = (m + δ) * N / Real.log N := by ring

end Goldbach1745928.V7.Upper.BoxCover
