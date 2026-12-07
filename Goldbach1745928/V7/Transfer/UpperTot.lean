import Goldbach1745928.V7.Transfer.UpperResDens

/-!
# Upper certificate (A): total coarse mass of the inner residual boxes

`sum_SmG_le`: `∑_{j ≤ J} ∑_{B ∈ Sm_j} rc_B ≤ ∏_{p ∈ L} (1 + g p)` for inner families made of
sublists of `L` (finite `N`, no limit needed).  With `g = ν` and `L = resL`,
`∏ (1 + ν) ≤ 1/∏ (1 - ν) = V(w)/V(N^Z) ≪ Z/ξ` (V7 `lem:restoration`).
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.Projection

theorem sum_sublists'_prod (g : ℕ → ℝ) (L : List ℕ) :
    (L.sublists'.map fun s => (s.map g).prod).sum = (L.map fun p => 1 + g p).prod := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    rw [List.sublists'_cons, List.map_append, List.sum_append, List.map_map, List.map_cons,
      List.prod_cons, ← ih]
    have : ((ps.sublists'.map ((fun s => (s.map g).prod) ∘ List.cons p))) =
        ps.sublists'.map fun s => g p * (s.map g).prod := by
      refine List.map_congr_left fun s _ => ?_; simp
    rw [this, List.sum_map_mul_left]; ring

theorem sum_SmG_le {N : ℕ} {L : List ℕ} (hL : L.Nodup) {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p) (J : ℕ)
    (Sm : (j : ℕ) → Finset (EBox j))
    (hminus : ∀ j, ∀ B ∈ Sm j, ∀ ℓ ∈ B.tuples N, List.ofFn ℓ ∈ L.sublists')
    (hdisj : ∀ j, ((Sm j : Set (EBox j))).PairwiseDisjoint EBox.set) :
    ∑ j ∈ range (J + 1), ∑ B ∈ Sm j, resW N g B ≤ (L.map fun p => 1 + g p).prod := by
  have hpos : ∀ s : List ℕ, 0 ≤ (s.map g).prod := fun s => List.prod_nonneg fun x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx; exact hg p
  -- the image of all inner tuples in the sublists
  set T : (j : ℕ) → Finset (List ℕ) := fun j => ((Sm j).biUnion fun B => B.tuples N).image List.ofFn
  have hT : ∀ j, ∑ B ∈ Sm j, resW N g B = ∑ s ∈ T j, (s.map g).prod := by
    intro j
    have hdT : ((Sm j : Set (EBox j))).PairwiseDisjoint fun B => B.tuples N := by
      intro B hB B' hB' hne
      refine Finset.disjoint_left.mpr fun ℓ h h' => ?_
      exact Set.disjoint_left.mp (hdisj j hB hB' hne) (Finset.mem_filter.mp h).2
        (Finset.mem_filter.mp h').2
    simp only [resW]
    rw [← Finset.sum_biUnion hdT, Finset.sum_image fun x _ y _ h => List.ofFn_injective h]
    exact Finset.sum_congr rfl fun ℓ _ => (prod_ofFn_map g ℓ).symm
  have hdisjT : ((range (J + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint T := by
    intro j _ j' _ hne
    refine Finset.disjoint_left.mpr fun s h h' => hne ?_
    obtain ⟨ℓ, -, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ℓ', -, he⟩ := Finset.mem_image.mp h'
    have := congrArg List.length he
    simpa using this.symm
  rw [Finset.sum_congr rfl fun j _ => hT j, ← Finset.sum_biUnion hdisjT, ← sum_sublists'_prod,
    ← List.sum_toFinset _ (List.nodup_sublists'.mpr hL)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s _ _ => hpos s
  obtain ⟨j, -, hsj⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hsj
  obtain ⟨B, hB, hℓB⟩ := Finset.mem_biUnion.mp hℓ
  exact List.mem_toFinset.mpr (hminus j B hB ℓ hℓB)

/-- `∏ (1 + g) · ∏ (1 - g) ≤ 1` for `0 ≤ g ≤ 1`. -/
theorem prod_one_add_mul_fullMass_le {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (L : List ℕ) :
    (L.map fun p => 1 + g p).prod * fullMass g L ≤ 1 := by
  unfold fullMass
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    have h1 : 0 ≤ (ps.map fun p => 1 + g p).prod :=
      List.prod_nonneg fun x hx => by obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx; linarith [(hg q).1]
    have h2 : 0 ≤ (ps.map fun p => 1 - g p).prod :=
      List.prod_nonneg fun x hx => by obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx; linarith [(hg q).2]
    have h3 : (1 + g p) * (1 - g p) ≤ 1 := by nlinarith [(hg p).1]
    have h4 : 0 ≤ (1 + g p) * (1 - g p) := mul_nonneg (by linarith [(hg p).1]) (by linarith [(hg p).2])
    calc (1 + g p) * (ps.map fun p => 1 + g p).prod * ((1 - g p) * (ps.map fun p => 1 - g p).prod)
        = ((1 + g p) * (1 - g p)) * ((ps.map fun p => 1 + g p).prod *
            (ps.map fun p => 1 - g p).prod) := by ring
      _ ≤ 1 * 1 := mul_le_mul h3 ih (mul_nonneg h1 h2) zero_le_one
      _ = 1 := by ring

end Goldbach1745928.V7.Transfer
