import Goldbach1745928.V7.Upper.BoxBuchstab

/-!
# V7 §4: the sieve body of `prop:upper` at fixed `h, ρ', ε`

On every admissible original box, `primeCount ≤ S(ρ') + small` (`primeCount_le_sift`);
the exact Buchstab expansion (`siftCount_expand`) and the six one-sided transfers
of `MarkedTransfer` (hypotheses in `BoxTerms.lean`) give the coefficient
`fourMarkDensity F f g h ρ' ε`.
-/

open Finset MeasureTheory Set

namespace Goldbach1745928.V7.Upper

open Transfer

theorem list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem list_sum_map_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem list_sum_map_mul {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem list_sum_map_nonneg {α : Type*} (l : List α) (f : α → ℝ) (h : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem density_sum_eq {k : ℕ} (bs : List (Box k)) (N : ℕ) (I : ℝ) :
    (bs.map fun b => I * singularFactor N * b.card / Real.log N).sum =
      I * (bs.map fun b => singularFactor N * b.card / Real.log N).sum := by
  rw [← list_sum_map_mul]; congr 1; exact List.map_congr_left fun b _ => by ring

theorem primeBoxUpper_fourMark (hT : MarkedTransfer) {F f : ℝ → ℝ} (hF : SieveProfiles F f)
    {g : FourthMark} (_hg : g.Valid) (hb : g.Boxed) {h ρ' ε : ℝ} (hp : Params h ρ' ε) :
    PrimeBoxUpper (fourMarkDensity F f g h ρ' ε) := by
  obtain ⟨bxs, hbs, -, hC, hT4⟩ := hb
  have hρ1 : ρ' < 1 := by have := hp.2.2.2.2.2; unfold ρU at this; linarith
  intro κ B k hk2 hk hκ hB C η hη
  obtain ⟨hU, hL⟩ := hT F f hF
  set η' := η / 7 with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨N0, h0⟩ := hU κ B h k 0 (rootTerm h) hκ hB (rootTerm_regular hp)
    (rootTerm_upper hp hk2) C η' hη'0
  obtain ⟨N1, h1⟩ := hL κ B h k 1 (oneTerm h ρ') hκ hB (oneTerm_regular hp)
    (oneTerm_lower hp hk2) C η' hη'0
  obtain ⟨N2, h2⟩ := hU κ B h k 2 (twoTerm h ρ') hκ hB (twoTerm_regular hp)
    (twoTerm_upper hp hk2) C η' hη'0
  obtain ⟨N3, h3⟩ := hL κ B h k 3 (threeATerm h ρ' ε) hκ hB (threeATerm_regular hp)
    (threeATerm_lower hp hk2) C η' hη'0
  obtain ⟨N4, h4⟩ := hL κ B h k 3 (threeBTerm h ρ' ε) hκ hB (threeBTerm_regular hp)
    (threeBTerm_lower hp hk2) C η' hη'0
  obtain ⟨N5, h5⟩ := hU κ B h k 4 (fourTerm g bxs h ρ' ε) hκ hB (fourTerm_regular hp hbs hC hT4)
    (fourTerm_upper hp hbs hC hT4 hk2) C η' hη'0
  obtain ⟨N6, h6⟩ := smallCount_sum_le (κ := κ) (B := B) hρ1 hk C η' hη'0
  refine ⟨max (max (max N0 N1) (max N2 N3)) (max (max N4 N5) (max N6 2)),
    fun N hN he bs hlen hadm => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN0, hN1⟩, hN2, hN3⟩, ⟨hN4, hN5⟩, hN6, hN2'⟩ := hN
  have e0 := h0 N hN0 he bs hlen hadm
  have e1 := h1 N hN1 he bs hlen hadm
  have e2 := h2 N hN2 he bs hlen hadm
  have e3 := h3 N hN3 he bs hlen hadm
  have e4 := h4 N hN4 he bs hlen hadm
  have e5 := h5 N hN5 he bs hlen hadm
  have e6 := h6 N hN6 bs hlen hadm
  have hsplit : (bs.map fun b => primeCount N b).sum ≤
      (bs.map fun b => siftCount N b ((N : ℝ) ^ ρ')).sum +
        (bs.map fun b => smallCount N b ((N : ℝ) ^ ρ')).sum := by
    rw [← list_sum_map_add]
    exact list_sum_map_le bs fun b _ => primeCount_le_sift N b _
  have hexp : (bs.map fun b => siftCount N b ((N : ℝ) ^ ρ')).sum =
      (bs.map fun b => markedSifted N b (rootTerm h).D (rootTerm h).z).sum -
      (bs.map fun b => markedSifted N b (oneTerm h ρ').D (oneTerm h ρ').z).sum +
      (bs.map fun b => markedSifted N b (twoTerm h ρ').D (twoTerm h ρ').z).sum -
      ((bs.map fun b => markedSifted N b (threeATerm h ρ' ε).D (threeATerm h ρ' ε).z).sum +
        (bs.map fun b => markedSifted N b (threeBTerm h ρ' ε).D (threeBTerm h ρ' ε).z).sum -
        (bs.map fun b => markedSifted N b (fourTerm g bxs h ρ' ε).D
          (fourTerm g bxs h ρ' ε).z).sum) := by
    simp only [siftCount_expand hp g bxs hN2', list_sum_map_add, list_sum_map_sub]
  set X := (bs.map fun b => singularFactor N * b.card / Real.log N).sum with hX
  have hX0 : 0 ≤ X := list_sum_map_nonneg bs _ fun b _ => by
    have hs : 0 ≤ singularFactor N :=
      (universalFactor_pos.le).trans (universalFactor_le_singularFactor N)
    exact div_nonneg (mul_nonneg hs (box_card_nonneg b)) (Real.log_natCast_nonneg N)
  simp only [density_sum_eq] at e0 e1 e2 e3 e4 e5 ⊢
  rw [fourMarkDensity_eq F f g bxs]
  rw [← hX] at e0 e1 e2 e3 e4 e5 ⊢
  have hH := (H_pos hN2').le
  nlinarith
