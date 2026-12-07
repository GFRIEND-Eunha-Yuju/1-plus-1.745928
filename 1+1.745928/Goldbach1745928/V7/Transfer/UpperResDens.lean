import Goldbach1745928.V7.Transfer.UpperGrid

/-!
# Upper certificate (A): residual box realization, density form

With box weights `rc_B = ∑_{ℓ ∈ B} ∏ g(ℓ_i)` (`g ≥ 0`):
`∑_{j ≤ J} (±) ∑_{B} rc_B ≤ M⁺(g) + ∑_{j ≤ J} ∑_{B ∈ Sp_j \ Sm_j} rc_B`
for outer families `Sp_j ⊇ Sm_j` covering the admitted sublists and inner families `Sm_j`
of disjoint boxes made of admitted sublists (`residual_box_density`).
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.Projection

/-- Weight of a residual box. -/
noncomputable def resW {j : ℕ} (N : ℕ) (g : ℕ → ℝ) (B : EBox j) : ℝ :=
  ∑ ℓ ∈ B.tuples N, ∏ i, g (ℓ i)

/-- Admitted sublists of length `j`. -/
noncomputable def admJ (acc : List ℕ → Bool) (L : List ℕ) (j : ℕ) : Finset (List ℕ) :=
  L.sublists'.toFinset.filter fun s => s.length = j ∧ AllPref acc [] s

theorem admittedMass_eq_sum_admJ (acc : List ℕ → Bool) (g : ℕ → ℝ) {L : List ℕ} (hL : L.Nodup)
    (J : ℕ) (hJ : ∀ s ∈ L.sublists', AllPref acc [] s → s.length ≤ J) :
    admittedMass acc g [] L =
      ∑ j ∈ range (J + 1), (-1 : ℝ) ^ j * ∑ s ∈ admJ acc L j, (s.map g).prod := by
  rw [admittedMass_eq_sum_sublists, ← List.sum_toFinset _ (List.nodup_sublists'.mpr hL)]
  simp only [admJ, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  by_cases h : AllPref acc [] s
  · have hlen := hJ s (List.mem_toFinset.mp hs) h
    rw [Finset.sum_eq_single s.length]
    · simp [subTerm, h]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hb; exact absurd (Finset.mem_range.mpr (by omega)) hb
  · rw [subTerm, if_neg h]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [if_neg (fun h' => h h'.2), mul_zero]

theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

theorem prod_ofFn_map {j : ℕ} (g : ℕ → ℝ) (ℓ : Fin j → ℕ) :
    ((List.ofFn ℓ).map g).prod = ∏ i, g (ℓ i) := by
  rw [List.map_ofFn, List.prod_ofFn]; rfl

/-- `∑_{Sm} rc ≤ W_j ≤ ∑_{Sp} rc` for one rank. -/
theorem resW_sandwich {N : ℕ} {acc : List ℕ → Bool} {L : List ℕ} (hLp : ∀ p ∈ L, p ∈ allowedPrimes N)
    {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p) (j : ℕ) (Sp Sm : Finset (EBox j))
    (hplus : ∀ s ∈ L.sublists', s.length = j → AllPref acc [] s →
      ∃ B ∈ Sp, expVec N (tup j s) ∈ B.set)
    (hminus : ∀ B ∈ Sm, ∀ ℓ ∈ B.tuples N, List.ofFn ℓ ∈ L.sublists' ∧ AllPref acc [] (List.ofFn ℓ))
    (hdisj : ((Sm : Set (EBox j))).PairwiseDisjoint EBox.set) :
    ∑ B ∈ Sm, resW N g B ≤ ∑ s ∈ admJ acc L j, (s.map g).prod ∧
      ∑ s ∈ admJ acc L j, (s.map g).prod ≤ ∑ B ∈ Sp, resW N g B := by
  have hw : ∀ ℓ : Fin j → ℕ, 0 ≤ ∏ i, g (ℓ i) := fun ℓ => Finset.prod_nonneg fun i _ => hg _
  constructor
  · have hdT : ((Sm : Set (EBox j))).PairwiseDisjoint fun B => B.tuples N := by
      intro B hB B' hB' hne
      refine Finset.disjoint_left.mpr fun ℓ h h' => ?_
      exact Set.disjoint_left.mp (hdisj hB hB' hne) (Finset.mem_filter.mp h).2
        (Finset.mem_filter.mp h').2
    calc ∑ B ∈ Sm, resW N g B = ∑ ℓ ∈ Sm.biUnion fun B => B.tuples N, ∏ i, g (ℓ i) := by
          rw [Finset.sum_biUnion hdT]; rfl
      _ = ∑ s ∈ (Sm.biUnion fun B => B.tuples N).image List.ofFn, (s.map g).prod := by
          rw [Finset.sum_image fun x _ y _ h => List.ofFn_injective h]
          exact Finset.sum_congr rfl fun ℓ _ => (prod_ofFn_map g ℓ).symm
      _ ≤ ∑ s ∈ admJ acc L j, (s.map g).prod := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ => ?_
          · intro s hs
            obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hs
            obtain ⟨B, hB, hℓB⟩ := Finset.mem_biUnion.mp hℓ
            obtain ⟨h1, h2⟩ := hminus B hB ℓ hℓB
            exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h1, List.length_ofFn, h2⟩
          · exact List.prod_nonneg fun x hx => by
              obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx; exact hg p
  · calc ∑ s ∈ admJ acc L j, (s.map g).prod
        ≤ ∑ s ∈ (Sp.biUnion fun B => B.tuples N).image List.ofFn, (s.map g).prod := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ => ?_
          · intro s hs
            obtain ⟨hsL, hlen, hadm⟩ := by simpa [admJ] using hs
            have hsL' : s ∈ L.sublists' := List.mem_sublists'.mpr hsL
            obtain ⟨B, hB, hex⟩ := hplus s hsL' hlen hadm
            refine Finset.mem_image.mpr ⟨tup j s, Finset.mem_biUnion.mpr ⟨B, hB, ?_⟩, ofFn_tup hlen⟩
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hex⟩
            rw [tup_get hlen]; exact hLp _ (hsL.subset (List.getElem_mem _))
          · exact List.prod_nonneg fun x hx => by
              obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx; exact hg p
      _ = ∑ ℓ ∈ Sp.biUnion fun B => B.tuples N, ∏ i, g (ℓ i) := by
          rw [Finset.sum_image fun x _ y _ h => List.ofFn_injective h]
          exact Finset.sum_congr rfl fun ℓ _ => prod_ofFn_map g ℓ
      _ ≤ ∑ B ∈ Sp, resW N g B := sum_biUnion_le_of_nonneg _ _ _ fun ℓ => hw ℓ

/-- **Residual box realization, density form.** -/
theorem residual_box_density {N : ℕ} (acc : List ℕ → Bool) {L : List ℕ} (hL : L.Nodup)
    (hLp : ∀ p ∈ L, p ∈ allowedPrimes N) {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p) (J : ℕ)
    (hJ : ∀ s ∈ L.sublists', AllPref acc [] s → s.length ≤ J)
    (Sp Sm : (j : ℕ) → Finset (EBox j)) (hsub : ∀ j, Sm j ⊆ Sp j)
    (hplus : ∀ j, ∀ s ∈ L.sublists', s.length = j → AllPref acc [] s →
      ∃ B ∈ Sp j, expVec N (tup j s) ∈ B.set)
    (hminus : ∀ j, ∀ B ∈ Sm j, ∀ ℓ ∈ B.tuples N,
      List.ofFn ℓ ∈ L.sublists' ∧ AllPref acc [] (List.ofFn ℓ))
    (hdisj : ∀ j, ((Sm j : Set (EBox j))).PairwiseDisjoint EBox.set) :
    ∑ j ∈ range (J + 1), (if Even j then ∑ B ∈ Sp j, resW N g B else -∑ B ∈ Sm j, resW N g B) ≤
      admittedMass acc g [] L + ∑ j ∈ range (J + 1), ∑ B ∈ Sp j \ Sm j, resW N g B := by
  rw [admittedMass_eq_sum_admJ acc g hL J hJ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨h1, h2⟩ := resW_sandwich hLp hg j (Sp j) (Sm j) (hplus j) (hminus j) (hdisj j)
  have hsd := Finset.sum_sdiff (f := resW N g) (hsub j)
  split_ifs with hj
  · rw [hj.neg_one_pow, one_mul]; linarith
  · rw [(Nat.not_even_iff_odd.mp hj).neg_one_pow, neg_one_mul]; linarith

theorem SmG_sub_SpG (n m₀ : ℕ) (Z cap : ℝ) (j : ℕ) : SmG n m₀ Z cap j ⊆ SpG n m₀ Z cap j := by
  intro B hB
  obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨hI, hm0, hanti, hZ, hcube⟩ := Finset.mem_filter.mp hidx
  refine Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨hI, hm0, hanti.antitone, fun i => ?_,
    cubeOK_mono (fun i => ?_) hcube⟩, rfl⟩
  · have := hZ i
    have : (idx i : ℝ) / n ≤ ((idx i : ℝ) + 1) / n :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  · exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- The density form with the concrete grid. -/
theorem residual_box_density_grid {N n m₀ : ℕ} (hN : 1 < N) (hn : 0 < n) (hm₀ : 1 ≤ m₀)
    {Z cap : ℝ} (hcap : cap ≤ 1) {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p) :
    ∑ j ∈ range (n + 1), (if Even j then ∑ B ∈ SpG n m₀ Z cap j, resW N g B
        else -∑ B ∈ SmG n m₀ Z cap j, resW N g B) ≤
      admittedMass (cubicAccept ((N : ℝ) ^ cap) 1) g [] (resL N ((m₀ : ℝ) / n) Z) +
        ∑ j ∈ range (n + 1), ∑ B ∈ SpG n m₀ Z cap j \ SmG n m₀ Z cap j, resW N g B :=
  residual_box_density _ (resL_nodup N _ Z) (fun _p hp => (mem_resL.mp hp).1) hg n
    (fun _s hs hadm => grid_J hn hm₀ hcap hN hs hadm) _ _ (SmG_sub_SpG n m₀ Z cap)
    (fun j _s hs hlen hadm => grid_plus hN hn j hs hlen hadm)
    (fun _j _B hB _ℓ hℓ => grid_minus hN hn hB hℓ) (fun j => SmG_disj hn Z cap j)

end Goldbach1745928.V7.Transfer
