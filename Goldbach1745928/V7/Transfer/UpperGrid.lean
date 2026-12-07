import Goldbach1745928.V7.Transfer.UpperJoin
import Goldbach1745928.V7.Transfer.LowerFLAnalytic

/-!
# Upper certificate (A): the concrete residual grid

Mesh `1/n`, `ξ = m₀/n`.  `resL N ξ Z`: the allowed primes with `ξ < ex < Z`, decreasing.
`SpG` (outer, even ranks): weakly decreasing grid indices `≥ m₀`, lower corner `< Z` and
passing the strict exponent cube tests; `SmG` (inner, odd ranks): strictly decreasing indices
`≥ m₀`, upper corner `< Z`, upper corner passing the strict cube tests.
This file discharges the hypotheses of `markBox_pointwise` for these families.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

/-- Strict exponent cube tests at even (0-based) positions. -/
def cubeOKl (cap : ℝ) (l : List ℝ) : Prop :=
  ∀ k (hk : k < l.length), Even k → (l.take k).sum + 3 * l[k] < cap

/-- Cube tests for a vector. -/
def cubeOK {j : ℕ} (cap : ℝ) (v : Fin j → ℝ) : Prop := cubeOKl cap (List.ofFn v)

theorem cubeOK_mono {j : ℕ} {cap : ℝ} {v w : Fin j → ℝ} (h : ∀ i, v i ≤ w i)
    (hw : cubeOK cap w) : cubeOK cap v := by
  intro k hk hev
  have hk' : k < (List.ofFn w).length := by simpa using hk
  have h1 := hw k hk' hev
  have h2 : ((List.ofFn v).take k).sum ≤ ((List.ofFn w).take k).sum :=
    forall₂_sum_le (List.forall₂_take k (forall₂_ofFn h))
  have h3 : (List.ofFn v)[k] ≤ (List.ofFn w)[k] := by
    simp only [List.getElem_ofFn]; exact h _
  linarith

/-- The residual primes. -/
noncomputable def resL (N : ℕ) (ξ Z : ℝ) : List ℕ :=
  ((allowedPrimes N).filter fun p => ξ < ex N p ∧ ex N p < Z).sort (· ≥ ·)

theorem resL_pairwise (N : ℕ) (ξ Z : ℝ) : (resL N ξ Z).Pairwise (· > ·) :=
  (Finset.sortedGT_sort _).pairwise

theorem resL_nodup (N : ℕ) (ξ Z : ℝ) : (resL N ξ Z).Nodup := Finset.sort_nodup _ _

theorem mem_resL {N : ℕ} {ξ Z : ℝ} {p : ℕ} :
    p ∈ resL N ξ Z ↔ p ∈ allowedPrimes N ∧ ξ < ex N p ∧ ex N p < Z := by
  simp [resL]

/-- Grid index tuples. -/
noncomputable def idxSet (n j : ℕ) : Finset (Fin j → ℕ) := Fintype.piFinset fun _ => range n

/-- Outer residual boxes. -/
noncomputable def SpG (n m₀ : ℕ) (Z cap : ℝ) (j : ℕ) : Finset (EBox j) :=
  ((idxSet n j).filter fun idx : Fin j → ℕ => (∀ i, m₀ ≤ idx i) ∧ Antitone idx ∧
    (∀ i, (idx i : ℝ) / n < Z) ∧ cubeOK cap fun i => (idx i : ℝ) / n).image (gridBox n)

/-- Inner residual boxes. -/
noncomputable def SmG (n m₀ : ℕ) (Z cap : ℝ) (j : ℕ) : Finset (EBox j) :=
  ((idxSet n j).filter fun idx : Fin j → ℕ => (∀ i, m₀ ≤ idx i) ∧ StrictAnti idx ∧
    (∀ i, ((idx i : ℝ) + 1) / n < Z) ∧ cubeOK cap fun i => ((idx i : ℝ) + 1) / n).image
    (gridBox n)

theorem SmG_disj {n m₀ : ℕ} (hn : 0 < n) (Z cap : ℝ) (j : ℕ) :
    ((SmG n m₀ Z cap j : Set (EBox j))).PairwiseDisjoint EBox.set := by
  intro B hB B' hB' hne
  obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨idx', -, rfl⟩ := Finset.mem_image.mp hB'
  exact gridBox_disjoint hn fun h => hne (by rw [h])

theorem grid_xi_le {n m₀ : ℕ} {Z cap : ℝ} {j : ℕ} {B : EBox j}
    (hB : B ∈ SpG n m₀ Z cap j ∪ SmG n m₀ Z cap j) (i : Fin j) : (m₀ : ℝ) / n ≤ B.a i := by
  rcases Finset.mem_union.mp hB with hB | hB
  · obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hB
    have := (Finset.mem_filter.mp hidx).2.1 i
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) (Nat.cast_nonneg _)
  · obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hB
    have := (Finset.mem_filter.mp hidx).2.1 i
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) (Nat.cast_nonneg _)

theorem grid_b_lt {n m₀ : ℕ} {Z cap : ℝ} {j : ℕ} {B : EBox j}
    (hB : B ∈ SpG n m₀ Z cap j ∪ SmG n m₀ Z cap j) (i : Fin j) : B.b i < Z + 1 / n := by
  rcases Finset.mem_union.mp hB with hB | hB
  · obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hB
    have := (Finset.mem_filter.mp hidx).2.2.2.1 i
    simp only [gridBox]; rw [add_div]; linarith
  · obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hB
    have := (Finset.mem_filter.mp hidx).2.2.2.1 i
    have h0 : (0 : ℝ) ≤ 1 / n := by positivity
    simp only [gridBox]; linarith

theorem ex_lt_ex_iff {N : ℕ} (hN : 1 < N) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ex N p < ex N q ↔ p < q := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  unfold ex
  rw [div_lt_div_iff_of_pos_right hl, Real.log_lt_log_iff (by exact_mod_cast hp)
    (by exact_mod_cast hq), Nat.cast_lt]

/-- Residual primes of a grid box lie below the mark primes. -/
theorem grid_sep {r N n m₀ : ℕ} {Z cap : ℝ} {Bm : EBox r}
    (hZ : ∀ i, Z + 1 / n ≤ Bm.a i) {j : ℕ} {B : EBox j}
    (hB : B ∈ SpG n m₀ Z cap j ∪ SmG n m₀ Z cap j) {ℓ : Fin r → ℕ} (hℓ : ℓ ∈ Bm.tuples N)
    {y : Fin j → ℕ} (hy : y ∈ B.tuples N) : Nat.Coprime (∏ i, ℓ i) (∏ i, y i) := by
  obtain ⟨hℓa, hℓs⟩ := Finset.mem_filter.mp hℓ
  obtain ⟨hya, hys⟩ := Finset.mem_filter.mp hy
  refine Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_right fun i' _ => ?_
  have hpi := prime_of_allowed (Fintype.mem_piFinset.mp hℓa i)
  have hpi' := prime_of_allowed (Fintype.mem_piFinset.mp hya i')
  refine (Nat.coprime_primes hpi hpi').mpr fun heq => ?_
  have h1 := (hℓs i).1
  have h2 := (hys i').2
  have h3 := grid_b_lt hB i'
  have h4 := hZ i
  simp only [expVec] at h1 h2
  rw [heq] at h1
  linarith

theorem ofFn_expVec_tup {N j : ℕ} {s : List ℕ} (hs : s.length = j) :
    List.ofFn (expVec N (tup j s)) = s.map (ex N) := by
  conv_rhs => rw [← ofFn_tup hs]
  rw [List.map_ofFn]; rfl

theorem allPref_iff_cubeOKl {N : ℕ} (hN : 1 < N) {cap : ℝ} {s : List ℕ} (hpos : ∀ p ∈ s, 1 ≤ p) :
    AllPref (Projection.cubicAccept ((N : ℝ) ^ cap) 1) [] s ↔ cubeOKl cap (s.map (ex N)) := by
  rw [allPref_iff_exps hN hpos]
  unfold cubeOKl
  simp only [List.length_map, List.getElem_map, ← List.map_take]

theorem tup_get {j : ℕ} {s : List ℕ} (hs : s.length = j) (i : Fin j) :
    tup j s i = s[(i : ℕ)]'(by omega) := by
  simp [tup, List.getElem?_eq_getElem (show (i : ℕ) < s.length by omega)]

theorem ceil_sub_one_facts {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 < x) :
    ((⌈x * n⌉₊ - 1 : ℕ) : ℝ) / n < x ∧ x ≤ (((⌈x * n⌉₊ - 1 : ℕ) : ℝ) + 1) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc1 : 1 ≤ ⌈x * n⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have hcast : ((⌈x * n⌉₊ - 1 : ℕ) : ℝ) = (⌈x * n⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hc1, Nat.cast_one]
  rw [hcast, div_lt_iff₀ hn', le_div_iff₀ hn']
  constructor
  · have := Nat.ceil_lt_add_one (show 0 ≤ x * n by positivity); linarith
  · have := Nat.le_ceil (x * n); linarith

theorem ex_pos_le_one {N p : ℕ} (hN : 1 < N) (hp : p ∈ allowedPrimes N) : 0 < ex N p ∧ ex N p ≤ 1 := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  obtain ⟨hpr, hpp, -, -⟩ := Finset.mem_filter.mp hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hpN : (p : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hpr)
  refine ⟨div_pos (Real.log_pos hp1) hl, (div_le_one hl).mpr (Real.log_le_log (by linarith) hpN)⟩

/-- Every admitted residual sublist lies in an outer grid box. -/
theorem grid_plus {N n m₀ : ℕ} (hN : 1 < N) (hn : 0 < n) {Z cap : ℝ} (j : ℕ) {s : List ℕ}
    (hs : s ∈ (resL N ((m₀ : ℝ) / n) Z).sublists') (hlen : s.length = j)
    (hadm : AllPref (Projection.cubicAccept ((N : ℝ) ^ cap) 1) [] s) :
    ∃ B ∈ SpG n m₀ Z cap j, expVec N (tup j s) ∈ B.set := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub := List.mem_sublists'.mp hs
  have hmem : ∀ i : Fin j, tup j s i ∈ resL N ((m₀ : ℝ) / n) Z := fun i => by
    rw [tup_get hlen]; exact hsub.subset (List.getElem_mem _)
  set y := expVec N (tup j s)
  have hy : ∀ i, y i = ex N (tup j s i) := fun i => rfl
  have hyp : ∀ i, (m₀ : ℝ) / n < y i ∧ y i < Z ∧ 0 < y i ∧ y i ≤ 1 := fun i => by
    obtain ⟨ha, h1, h2⟩ := mem_resL.mp (hmem i)
    exact ⟨hy i ▸ h1, hy i ▸ h2, hy i ▸ (ex_pos_le_one hN ha).1, hy i ▸ (ex_pos_le_one hN ha).2⟩
  set idx : Fin j → ℕ := fun i => ⌈y i * n⌉₊ - 1
  have hf : ∀ i, (idx i : ℝ) / n < y i ∧ y i ≤ ((idx i : ℝ) + 1) / n :=
    fun i => ceil_sub_one_facts hn (hyp i).2.2.1
  refine ⟨gridBox n idx, Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩,
    fun i => hf i⟩
  · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
    have h1 := (hf i).1
    have h2 := (hyp i).2.2.2
    have : (idx i : ℝ) < n := by rw [div_lt_iff₀ hn'] at h1; nlinarith
    exact_mod_cast this
  · intro i
    have h1 := (hf i).2
    have h2 := (hyp i).1
    have : (m₀ : ℝ) < idx i + 1 := by
      rw [le_div_iff₀ hn'] at h1; rw [div_lt_iff₀ hn'] at h2; linarith
    have : m₀ < idx i + 1 := by exact_mod_cast this
    omega
  · intro i i' hii'
    rcases eq_or_lt_of_le hii' with h | h
    · rw [h]
    · have hpw := List.pairwise_iff_getElem.mp ((resL_pairwise N _ Z).sublist hsub) i i'
        (by omega) (by omega) h
      have hlt : y i' < y i := by
        rw [hy, hy, tup_get hlen, tup_get hlen]
        have hm1 := (mem_resL.mp (hsub.subset (List.getElem_mem (show (i' : ℕ) < s.length by omega)))).1
        have hm2 := (mem_resL.mp (hsub.subset (List.getElem_mem (show (i : ℕ) < s.length by omega)))).1
        exact (ex_lt_ex_iff hN (prime_of_allowed hm1).one_lt.le (prime_of_allowed hm2).one_lt.le).mpr hpw
      exact Nat.sub_le_sub_right (Nat.ceil_mono (by nlinarith)) 1
  · intro i; exact lt_trans (hf i).1 (hyp i).2.1
  · refine cubeOK_mono (w := y) (fun i => (hf i).1.le) ?_
    unfold cubeOK
    rw [ofFn_expVec_tup hlen]
    exact (allPref_iff_cubeOKl hN fun p hp =>
      (prime_of_allowed (mem_resL.mp (hsub.subset hp)).1).one_lt.le).mp hadm

/-- Every tuple of an inner grid box is an admitted residual sublist. -/
theorem grid_minus {N n m₀ : ℕ} (hN : 1 < N) (hn : 0 < n) {Z cap : ℝ} {j : ℕ} {B : EBox j}
    (hB : B ∈ SmG n m₀ Z cap j) {ℓ : Fin j → ℕ} (hℓ : ℓ ∈ B.tuples N) :
    List.ofFn ℓ ∈ (resL N ((m₀ : ℝ) / n) Z).sublists' ∧
      AllPref (Projection.cubicAccept ((N : ℝ) ^ cap) 1) [] (List.ofFn ℓ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨-, hm0, hanti, hZ, hcube⟩ := Finset.mem_filter.mp hidx
  obtain ⟨hℓa, hℓs⟩ := Finset.mem_filter.mp hℓ
  have hal : ∀ i, ℓ i ∈ allowedPrimes N := fun i => Fintype.mem_piFinset.mp hℓa i
  have hpos : ∀ i, 1 ≤ ℓ i := fun i => (prime_of_allowed (hal i)).one_lt.le
  have hlo : ∀ i, (idx i : ℝ) / n < ex N (ℓ i) := fun i => (hℓs i).1
  have hhi : ∀ i, ex N (ℓ i) ≤ ((idx i : ℝ) + 1) / n := fun i => (hℓs i).2
  have hmemL : ∀ i, ℓ i ∈ resL N ((m₀ : ℝ) / n) Z := fun i => by
    refine mem_resL.mpr ⟨hal i, lt_of_le_of_lt ?_ (hlo i), lt_of_le_of_lt (hhi i) (hZ i)⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm0 i) hn'.le
  have hpw : (List.ofFn ℓ).Pairwise (· > ·) := by
    rw [List.pairwise_ofFn]
    intro i i' hii'
    have h1 : idx i' + 1 ≤ idx i := hanti hii'
    have h2 : ((idx i' : ℝ) + 1) / n ≤ (idx i : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast h1) hn'.le
    exact (ex_lt_ex_iff hN (hpos i') (hpos i)).mp (by linarith [hhi i', hlo i])
  refine ⟨List.mem_sublists'.mpr ?_, ?_⟩
  · refine List.sublist_of_subperm_of_pairwise (List.subperm_of_subset (hpw.imp fun h => h.ne') ?_)
      hpw (resL_pairwise N _ Z)
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact hmemL i
  · rw [allPref_iff_cubeOKl hN fun p hp => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hpos i]
    have := cubeOK_mono (v := fun i => ex N (ℓ i)) hhi hcube
    unfold cubeOK at this
    rwa [List.map_ofFn]

/-- Admitted residual sublists are short. -/
theorem grid_J {N n m₀ : ℕ} (hn : 0 < n) (hm₀ : 1 ≤ m₀) {Z cap : ℝ} (hcap : cap ≤ 1) (hN : 1 < N)
    {s : List ℕ} (hs : s ∈ (resL N ((m₀ : ℝ) / n) Z).sublists')
    (hadm : AllPref (Projection.cubicAccept ((N : ℝ) ^ cap) 1) [] s) : s.length ≤ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub := List.mem_sublists'.mp hs
  have hξ : ∀ x ∈ s.map (ex N), 1 / (n : ℝ) < x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have := (mem_resL.mp (hsub.subset hp)).2.1
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast hm₀) hn'.le) this
  have hc := (allPref_iff_cubeOKl hN fun p hp =>
    (prime_of_allowed (mem_resL.mp (hsub.subset hp)).1).one_lt.le).mp hadm
  set l := s.map (ex N)
  have hl : l.length = s.length := List.length_map _
  by_contra hlen
  push Not at hlen
  -- the largest even index below the length
  obtain ⟨k, hk, hev, hk2⟩ : ∃ k, k < l.length ∧ Even k ∧ l.length ≤ k + 2 := by
    rcases Nat.even_or_odd l.length with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨l.length - 2, by omega, ⟨m - 1, by omega⟩, by omega⟩
    · exact ⟨l.length - 1, by omega, ⟨m, by omega⟩, by omega⟩
  have h1 := hc k hk hev
  have h2 : (l.take k).length • (1 / (n : ℝ)) ≤ (l.take k).sum :=
    List.card_nsmul_le_sum _ _ fun x hx => (hξ x (List.mem_of_mem_take hx)).le
  rw [List.length_take, min_eq_left hk.le, nsmul_eq_mul] at h2
  have h3 := hξ _ (List.getElem_mem hk)
  have h4 : ((k : ℝ) + 3) * (1 / n) < 1 := by nlinarith
  rw [mul_one_div, div_lt_one hn'] at h4
  have : k + 3 < n := by exact_mod_cast h4
  omega

/-- **Pointwise inequality for one mark box with the concrete residual grid.** -/
theorem markBox_pointwise_grid {r N n m₀ : ℕ} (hN : 1 < N) (hn : 0 < n) (hm₀ : 1 ≤ m₀)
    {Dfl : ℕ} (hD1 : 1 < Dfl) (hD : ∀ p ∈ (flP N ((m₀ : ℝ) / n)).primeFactors, p < Dfl)
    (eps : ℝ) (Bm : EBox r) {Z cap : ℝ} (hcap : cap ≤ 1) (hZ : ∀ i, Z + 1 / n ≤ Bm.a i)
    (hξa : ∀ i, (m₀ : ℝ) / n ≤ Bm.a i) {k : ℕ} (hk : k ≠ 0) :
    (if k.Coprime (flP N ((m₀ : ℝ) / n)) then 1 else 0) *
        (if ∃ p ∈ resL N ((m₀ : ℝ) / n) Z, p ∣ k then 0 else 1 : ℝ) *
        (((Bm.tuples N).filter fun ℓ => (∏ i, ℓ i) ∣ k).card : ℝ) ≤
      divSum (markBoxRho N ((m₀ : ℝ) / n) Dfl eps Bm n (SpG n m₀ Z cap) (SmG n m₀ Z cap)) k :=
  markBox_pointwise hN hD1 hD eps Bm ((N : ℝ) ^ cap) (resL_nodup N _ Z)
    (fun _p hp => (mem_resL.mp hp).1) n (fun _s hs hadm => grid_J hn hm₀ hcap hN hs hadm)
    (SpG n m₀ Z cap) (SmG n m₀ Z cap) (fun j _ _s hs hlen hadm => grid_plus hN hn j hs hlen hadm)
    (fun _j _ _B hB _ℓ hℓ => grid_minus hN hn hB hℓ) (fun j => SmG_disj hn Z cap j) hξa
    (fun _j _B hB i => grid_xi_le hB i) (fun _j _B hB _ℓ hℓ _y hy => grid_sep hZ hB hℓ hy) hk

end Goldbach1745928.V7.Transfer
