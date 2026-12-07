import Goldbach1745928.V7.Weight.BuchstabPGChain
import Goldbach1745928.V7.Weight.BuchstabPairCompCert

/-!
# Pair gain ≥ grid integral; S8 components combined (eunha2)
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set Finset

theorem pgK_zero_of_ge {dm : ZDom} {x y u : ℝ} (hx : (zdR dm).2.1 ≤ x) : pgK dm x y u = 0 := by
  unfold pgK pgKf
  rw [if_neg]
  rintro ⟨⟨hD, -⟩, -⟩
  have : x < (zdR dm).2.1 := hD.2.1
  linarith

/-- The grid box integral is at most a quarter of the pair gain. -/
theorem pg_gain_ge {dm : ZDom} (hc : α3 ≤ (zdR dm).2.2.1) (ha : 0 ≤ (zdR dm).1)
    (hab : (zdR dm).1 ≤ (zdR dm).2.1) (hcd : (zdR dm).2.2.1 ≤ (zdR dm).2.2.2)
    (hb : (zdR dm).2.1 ≤ 1) (hd : (zdR dm).2.2.2 ≤ 1) {X1 Y0 Y1 U0 U1 : ℝ}
    (hX1 : (zdR dm).2.1 ≤ X1) (hY0 : (zdR dm).2.2.1 ≤ Y0) (hYY : Y0 ≤ Y1)
    (hY1 : Y1 ≤ (zdR dm).2.2.2) (hU0 : hRoot ≤ U0) (hUU : U0 ≤ U1) (hU1 : U1 ≤ α3) :
    4 * ∫ x in (zdR dm).1..X1, ∫ y in Y0..Y1, ∫ u in U0..U1, pgK dm x y u ≤
      pairGain (zdR dm).1 (zdR dm).2.1 (zdR dm).2.2.1 (zdR dm).2.2.2 δPair := by
  have hc0 : 0 < (zdR dm).2.2.1 := lt_of_lt_of_le (by norm_num [α3]) hc
  have hhα : hRoot ≤ α3 := by norm_num [hRoot, α3]
  rw [pairGain_eq_iter hc ha hab hcd hb hd]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hG : ∀ x y, ∫ u in U0..U1, pgK dm x y u ≤ ∫ u in hRoot..α3, pgK dm x y u :=
    fun x y => intervalIntegral.integral_mono_interval hU0 hUU hU1
      (Filter.Eventually.of_forall fun u => pgK_nonneg hc0 x y u) (pgK_intU hc0 x y _ _)
  have hF : ∀ x, ∫ y in Y0..Y1, ∫ u in U0..U1, pgK dm x y u ≤
      ∫ y in (zdR dm).2.2.1..(zdR dm).2.2.2, ∫ u in hRoot..α3, pgK dm x y u := by
    intro x
    refine (intervalIntegral.integral_mono_on hYY (pgK_intY hc0 x hUU _ _)
      (pgK_intY hc0 x hhα _ _) fun y _ => hG x y).trans ?_
    exact intervalIntegral.integral_mono_interval hY0 hYY hY1
      (Filter.Eventually.of_forall fun y => intervalIntegral.integral_nonneg hhα
        fun u _ => pgK_nonneg hc0 x y u) (pgK_intY hc0 x hhα _ _)
  have hX : (zdR dm).1 ≤ X1 := hab.trans hX1
  refine (intervalIntegral.integral_mono_on hX (pgK_intX hc0 hUU hYY _ _)
    (pgK_intX hc0 hhα hcd _ _) fun x _ => hF x).trans (le_of_eq ?_)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (zdR dm).2.1)
    (pgK_intX hc0 hhα hcd _ _) (pgK_intX hc0 hhα hcd _ _)]
  have h0 : ∫ x in (zdR dm).2.1..X1, ∫ y in (zdR dm).2.2.1..(zdR dm).2.2.2,
      ∫ u in hRoot..α3, pgK dm x y u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_]
    · simp
    · rw [uIcc_of_le hX1] at hx
      simp only [pgK_zero_of_ge hx.1, intervalIntegral.integral_zero]
  rw [h0, add_zero]
  rfl

/-! ## The S8 component -/

theorem lowerDensity_union3 {A B C : Set (Fin 2 → ℝ)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    {a b c d : ℝ} (hc : α3 ≤ c) (hsub : A ∪ B ∪ C ⊆ pairDomain a b c d) :
    lowerDensity (A ∪ B ∪ C) (constCut α3) pairCap = lowerDensity A (constCut α3) pairCap +
      lowerDensity B (constCut α3) pairCap + lowerDensity C (constCut α3) pairCap := by
  have hα : (0 : ℝ) < α3 := by norm_num [α3]
  have iA := pair_lowerIntegrable hA (subset_union_left.trans (subset_union_left.trans hsub)) hc hα
  have iB := pair_lowerIntegrable hB (subset_union_right.trans (subset_union_left.trans hsub)) hc hα
  have iC := pair_lowerIntegrable hC (subset_union_right.trans hsub) hc hα
  unfold lowerDensity
  rw [setIntegral_union hABC hC (iA.union iB) iC, setIntegral_union hAB hB iA iB]
  ring

theorem s8_comp : ((pcS8ATarget + pcS8BTarget + pcS8CTarget : ℚ) : ℝ) ≤
    lowerDensity (pairDomain (9 / 100) (31 / 200) (9 / 100) (31 / 200)) (constCut α3) pairCap := by
  have e : pairDomain (9 / 100) (31 / 200) (9 / 100) (31 / 200) =
      pairDomain (9 / 100) (1 / 10) (9 / 100) (31 / 200) ∪
        pairDomain (1 / 10) (31 / 200) (9 / 100) (1 / 10) ∪
        pairDomain (1 / 10) (31 / 200) (1 / 10) (31 / 200) := by
    ext t
    simp only [pairDomain, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      by_cases hx : t 0 < 1 / 10
      · exact Or.inl (Or.inl ⟨h1, hx, h3, h4, h5⟩)
      · by_cases hy : t 1 < 1 / 10
        · exact Or.inl (Or.inr ⟨by linarith, h2, h3, hy, h5⟩)
        · exact Or.inr ⟨by linarith, h2, by linarith, h4, h5⟩
    · rintro ((⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩) | ⟨h1, h2, h3, h4, h5⟩) <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith, h5⟩
  have hm := fun a b c d => (pairDomain_regular a b c d).1
  rw [e, lowerDensity_union3 (a := 9 / 100) (b := 31 / 200) (c := 9 / 100) (d := 31 / 200)
    (hm _ _ _ _) (hm _ _ _ _) (hm _ _ _ _) ?_ ?_ (by norm_num [α3]) (by rw [← e])]
  · push_cast; linarith [pcS8A, pcS8B, pcS8C]
  · rw [Set.disjoint_left]
    rintro t ⟨-, h2, -⟩ ⟨h1, -⟩
    linarith
  · rw [Set.disjoint_left]
    rintro t (⟨-, h2, -⟩ | ⟨-, -, -, h4, -⟩) ⟨h1, -, h3, -⟩ <;> linarith

end Goldbach1745928.V7.Weight
