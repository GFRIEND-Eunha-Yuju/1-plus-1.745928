import Goldbach1745928.V7.Transfer.UpperResDens

/-!
# Upper certificate (A): counting boundary residual boxes

`card_bdry_le`: `#(SpG_j \ SmG_j) ≤ (2j^2 + 4j) n^{j-1}`: a boundary box
has two equal consecutive indices, or an index in `[Zn-1, Zn)`, or a cube test changing
between the lower and the upper corner; each is a condition on one coordinate with
`≤ j + 2` solutions once the others are fixed.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

/-- Fibre counting on one coordinate. -/
theorem card_filter_le_of_coord {j n : ℕ} (i₀ : Fin j) (P : (Fin j → ℕ) → Prop) [DecidablePred P]
    (c : ℕ)
    (h : ∀ y : Fin j → ℕ, ((range n).filter fun x => P (Function.update y i₀ x)).card ≤ c) :
    ((idxSet n j).filter P).card ≤ c * n ^ (j - 1) := by
  set f : (Fin j → ℕ) → (Fin j → ℕ) := fun idx => Function.update idx i₀ 0
  set s := (idxSet n j).filter P
  have h1 := Finset.card_le_mul_card_image (f := f) s c (fun y _ => by
    refine (Finset.card_le_card_of_injOn (fun idx => idx i₀) (t := (range n).filter fun x =>
      P (Function.update y i₀ x)) ?_ ?_).trans (h y)
    · intro idx hidx
      obtain ⟨hs, hy⟩ := Finset.mem_filter.mp hidx
      obtain ⟨hI, hP⟩ := Finset.mem_filter.mp hs
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hI i₀, ?_⟩
      rw [← hy]; simpa [f] using hP
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have e : f a = f b := ha'.trans hb'.symm
      funext i
      by_cases hi : i = i₀
      · subst hi; exact hab
      · have := congrFun e i
        simpa [f, Function.update_of_ne hi] using this)
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  have hsub : s.image f ⊆ Fintype.piFinset fun i => if i = i₀ then {0} else range n := by
    intro y hy
    obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hy
    have hI := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hidx).1
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i = i₀
    · subst hi; simp [f]
    · simp [f, hi, hI i]
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  simp_rw [apply_ite Finset.card]
  rw [Finset.prod_ite]
  simp only [Finset.card_singleton, Finset.prod_const_one, one_mul, Finset.card_range,
    Finset.prod_const]
  congr 1
  rw [Finset.filter_ne' Finset.univ i₀, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- Integers `x` with `α ≤ c x < α + L`. -/
theorem card_interval_le (n c : ℕ) (hc : 0 < c) (α L : ℝ) (_hL : 0 ≤ L) :
    ((range n).filter fun x : ℕ => α ≤ (c : ℝ) * (x : ℝ) ∧ (c : ℝ) * (x : ℝ) < α + L).card ≤ ⌊L / c⌋₊ + 1 := by
  set s := (range n).filter fun x : ℕ => α ≤ (c : ℝ) * (x : ℝ) ∧ (c : ℝ) * (x : ℝ) < α + L
  rcases s.eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  set x₀ := s.min' hne
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hx₀ := (Finset.mem_filter.mp (s.min'_mem hne)).2
  refine (Finset.card_le_card (t := (Icc x₀ (x₀ + ⌊L / c⌋₊) : Finset ℕ)) fun x hx => ?_).trans (by simp; omega)
  have hle : x₀ ≤ x := s.min'_le x hx
  have hxp := (Finset.mem_filter.mp hx).2
  refine Finset.mem_Icc.mpr ⟨hle, ?_⟩
  have : ((x - x₀ : ℕ) : ℝ) ≤ L / c := by
    rw [Nat.cast_sub hle, le_div_iff₀ hc']; nlinarith
  have := Nat.le_floor this
  omega

theorem exists_eq_succ_of_not_strictAnti {j : ℕ} {idx : Fin j → ℕ} (ha : Antitone idx)
    (hs : ¬ StrictAnti idx) : ∃ a b : Fin j, (b : ℕ) = a + 1 ∧ idx a = idx b := by
  cases j with
  | zero => exact absurd (fun a => a.elim0) hs
  | succ j =>
    rw [Fin.strictAnti_iff_succ_lt] at hs
    push Not at hs
    obtain ⟨i, hi⟩ := hs
    exact ⟨Fin.castSucc i, i.succ, by simp,
      le_antisymm hi (ha (Fin.castSucc_le_succ i))⟩

/-- The exponent cube sum at position `k` in index form. -/
noncomputable def cubeSum {j : ℕ} (k : Fin j) (idx : Fin j → ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin j => (i : ℕ) < k), (idx i : ℝ) + 3 * (idx k : ℝ)

theorem card_filter_lt_fin {j : ℕ} (k : Fin j) :
    (Finset.univ.filter (fun i : Fin j => (i : ℕ) < k)).card = k := by
  rw [Fin.card_filter_val_lt]; omega

theorem cubeOKl_ofFn_iff {j : ℕ} (cap : ℝ) (v : Fin j → ℝ) :
    cubeOK cap v ↔ ∀ k : Fin j, Even (k : ℕ) →
      ∑ i ∈ Finset.univ.filter (fun i : Fin j => (i : ℕ) < k), v i + 3 * v k < cap := by
  unfold cubeOK cubeOKl
  constructor
  · intro h k hk
    have := h k (by simp) hk
    rwa [List.sum_take_ofFn, List.getElem_ofFn] at this
  · intro h k hk hev
    have := h ⟨k, by simpa using hk⟩ hev
    rwa [List.sum_take_ofFn, List.getElem_ofFn]

theorem cubeSum_lower {j n : ℕ} (_hn : 0 < n) (k : Fin j) (idx : Fin j → ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin j => (i : ℕ) < k), (idx i : ℝ) / n + 3 * ((idx k : ℝ) / n)
      = cubeSum k idx / n := by
  unfold cubeSum; rw [add_div, Finset.sum_div]; ring

theorem cubeSum_upper {j n : ℕ} (hn : 0 < n) (k : Fin j) (idx : Fin j → ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin j => (i : ℕ) < k), ((idx i : ℝ) + 1) / n +
      3 * (((idx k : ℝ) + 1) / n) = (cubeSum k idx + k + 3) / n := by
  unfold cubeSum
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, card_filter_lt_fin]
  simp only [nsmul_eq_mul, mul_one]
  field_simp
  ring

/-- **Boundary residual boxes are few.** -/
theorem card_bdry_le {n m₀ : ℕ} (hn : 0 < n) (Z cap : ℝ) (j : ℕ) :
    (SpG n m₀ Z cap j \ SmG n m₀ Z cap j).card ≤ (2 * j ^ 2 + 4 * j) * n ^ (j - 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set A : Fin j → Fin j → Finset (Fin j → ℕ) := fun a b =>
    (idxSet n j).filter fun idx => (b : ℕ) = a + 1 ∧ idx a = idx b
  set Bs : Fin j → Finset (Fin j → ℕ) := fun i =>
    (idxSet n j).filter fun idx => Z * n - 1 ≤ (1 : ℕ) * (idx i : ℝ) ∧
      (1 : ℕ) * (idx i : ℝ) < Z * n - 1 + 1
  set Cs : Fin j → Finset (Fin j → ℕ) := fun k =>
    (idxSet n j).filter fun idx => cap * n - (k + 3) ≤ cubeSum k idx ∧
      cubeSum k idx < cap * n - (k + 3) + (k + 3)
  set U := ((Finset.univ ×ˢ Finset.univ).biUnion fun p : Fin j × Fin j => A p.1 p.2) ∪
    (Finset.univ.biUnion Bs) ∪ (Finset.univ.biUnion Cs)
  have hsub : SpG n m₀ Z cap j \ SmG n m₀ Z cap j ⊆ U.image (gridBox n) := by
    intro B hB
    obtain ⟨hBp, hBm⟩ := Finset.mem_sdiff.mp hB
    obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hBp
    obtain ⟨hI, hm0, hanti, hZ, hcube⟩ := Finset.mem_filter.mp hidx
    refine Finset.mem_image.mpr ⟨idx, ?_, rfl⟩
    have hnot : ¬ (StrictAnti idx ∧ (∀ i, ((idx i : ℝ) + 1) / n < Z) ∧
        cubeOK cap fun i => ((idx i : ℝ) + 1) / n) := fun h =>
      hBm (Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨hI, hm0, h.1, h.2.1, h.2.2⟩, rfl⟩)
    by_cases hs : StrictAnti idx
    · by_cases hz : ∀ i, ((idx i : ℝ) + 1) / n < Z
      · have hc : ¬ cubeOK cap fun i => ((idx i : ℝ) + 1) / n := fun h => hnot ⟨hs, hz, h⟩
        rw [cubeOKl_ofFn_iff] at hc hcube
        push Not at hc
        obtain ⟨k, hk, hge⟩ := hc
        have hlt := hcube k hk
        rw [cubeSum_upper hn, le_div_iff₀ hn'] at hge
        rw [cubeSum_lower hn, div_lt_iff₀ hn'] at hlt
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hI, by linarith, by linarith⟩⟩)
      · push Not at hz
        obtain ⟨i, hi⟩ := hz
        have h1 := hZ i
        rw [le_div_iff₀ hn'] at hi
        rw [div_lt_iff₀ hn'] at h1
        refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hI, by push_cast; linarith,
            by push_cast; linarith⟩⟩))
    · obtain ⟨a, b, hab, he⟩ := exists_eq_succ_of_not_strictAnti hanti hs
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨hI, hab, he⟩⟩))
  have hA : ∀ a b, (A a b).card ≤ 1 * n ^ (j - 1) := by
    intro a b
    simp only [A]
    refine card_filter_le_of_coord (n := n) b _ 1 fun y => ?_
    refine (Finset.card_le_card (t := {y a}) fun x hx => ?_).trans (by simp)
    obtain ⟨-, hab, he⟩ := Finset.mem_filter.mp hx
    have hne : a ≠ b := fun h => by rw [h] at hab; omega
    rw [Function.update_of_ne hne, Function.update_self] at he
    simp [he]
  have hB : ∀ i, (Bs i).card ≤ 2 * n ^ (j - 1) := by
    intro i
    simp only [Bs]
    refine card_filter_le_of_coord (n := n) i _ 2 fun y => ?_
    refine (Finset.card_le_card (t := (range n).filter fun x : ℕ => Z * n - 1 ≤ ((1 : ℕ) : ℝ) * (x : ℝ) ∧
      ((1 : ℕ) : ℝ) * (x : ℝ) < Z * n - 1 + 1) fun x hx => ?_).trans ?_
    · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      rw [Function.update_self] at hx2
      exact Finset.mem_filter.mpr ⟨hx1, hx2⟩
    · have := card_interval_le n 1 one_pos (Z * n - 1) 1 zero_le_one
      simpa using this
  have hC : ∀ k : Fin j, (Cs k).card ≤ (j + 2) * n ^ (j - 1) := by
    intro k
    simp only [Cs]
    refine card_filter_le_of_coord (n := n) k _ (j + 2) fun y => ?_
    set Sy := ∑ i ∈ Finset.univ.filter (fun i : Fin j => (i : ℕ) < k), (y i : ℝ)
    have hcs : ∀ x, cubeSum k (Function.update y k x) = Sy + 3 * (x : ℝ) := by
      intro x
      unfold cubeSum
      rw [Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i ≠ k := fun h => by rw [h] at hi; simp at hi
      rw [Function.update_of_ne this]
    refine (Finset.card_le_card (t := (range n).filter fun x : ℕ =>
      cap * n - (k + 3) - Sy ≤ ((3 : ℕ) : ℝ) * (x : ℝ) ∧
        ((3 : ℕ) : ℝ) * (x : ℝ) < cap * n - (k + 3) - Sy + (k + 3)) fun x hx => ?_).trans ?_
    · obtain ⟨hx1, hx2, hx3⟩ := Finset.mem_filter.mp hx
      rw [hcs] at hx2 hx3
      exact Finset.mem_filter.mpr ⟨hx1, by push_cast; linarith, by push_cast; linarith⟩
    · refine (card_interval_le n 3 (by norm_num) _ ((k : ℝ) + 3) (by positivity)).trans ?_
      have hk := k.isLt
      have : ⌊((k : ℝ) + 3) / ((3 : ℕ) : ℝ)⌋₊ ≤ k + 1 := by
        refine Nat.floor_le_of_le ?_
        push_cast
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        rw [div_le_iff₀ (by norm_num)]; linarith
      omega
  calc (SpG n m₀ Z cap j \ SmG n m₀ Z cap j).card ≤ (U.image (gridBox n)).card :=
        Finset.card_le_card hsub
    _ ≤ U.card := Finset.card_image_le
    _ ≤ ((Finset.univ ×ˢ Finset.univ).biUnion fun p : Fin j × Fin j => A p.1 p.2).card +
        (Finset.univ.biUnion Bs).card + (Finset.univ.biUnion Cs).card := by
        refine (Finset.card_union_le _ _).trans ?_
        exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin j × Fin j)), (A p.1 p.2).card +
        ∑ i, (Bs i).card + ∑ k, (Cs k).card :=
        Nat.add_le_add (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
          Finset.card_biUnion_le
    _ ≤ ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin j × Fin j)), 1 * n ^ (j - 1) +
        ∑ i : Fin j, 2 * n ^ (j - 1) + ∑ k : Fin j, (j + 2) * n ^ (j - 1) :=
        Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum fun p _ => hA p.1 p.2)
          (Finset.sum_le_sum fun i _ => hB i)) (Finset.sum_le_sum fun k _ => hC k)
    _ = (2 * j ^ 2 + 4 * j) * n ^ (j - 1) := by
        simp only [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        ring

end Goldbach1745928.V7.Transfer
