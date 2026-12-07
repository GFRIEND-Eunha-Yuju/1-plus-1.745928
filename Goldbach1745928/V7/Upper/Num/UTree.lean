import Goldbach1745928.V7.Upper.Num.UTail

/-! # `U` certificate trees

`UTree` is a guillotine tree over a rational box; leaves are `out` (the box misses `D`) or a
`ULeaf`. `UTree.chk R T = some q` gives `∫⁻_{R ∩ D} hU ≤ q / 10¹⁸`. -/

namespace Goldbach1745928.V7.Upper.Num

open Set MeasureTheory ENNReal

inductive UTree where
  | out : UTree
  | leaf : ULeaf → UTree
  | split : ℕ → ℚ → UTree → UTree → UTree

namespace B3

def loHalf (R : B3) (i : ℕ) (v : ℚ) : B3 :=
  if i = 0 then { R with h0 := v } else if i = 1 then { R with h1 := v } else { R with h2 := v }

def hiHalf (R : B3) (i : ℕ) (v : ℚ) : B3 :=
  if i = 0 then { R with l0 := v } else if i = 1 then { R with l1 := v } else { R with l2 := v }

/-- The box misses `D' = {1/500 < z < y < x < ρ}`. -/
def outB (R : B3) : Bool :=
  decide (R.h0 ≤ R.l1) || decide (R.h1 ≤ R.l2) || decide (19 / 96 ≤ R.l0) || decide (R.h2 ≤ 1 / 500)

end B3

def Sc : ℚ := 10 ^ 18

namespace UTree

def chk : B3 → UTree → Option ℤ
  | R, out => if R.outB then some 0 else none
  | R, leaf d => if ULeaf.ok R d && decide (0 ≤ ULeaf.val R d) then some ⌈ULeaf.val R d * Sc⌉
      else none
  | R, split i v a b =>
      match chk (R.loHalf i v) a, chk (R.hiHalf i v) b with
      | some p, some q => some (p + q)
      | _, _ => none

end UTree

/-- The domain without the tail. -/
def Dp : Set (Fin 3 → ℝ) := {t | zT < t 2} ∩ threeMarkDomain

theorem outB_sound {R : B3} (h : R.outB = true) : R.box ∩ Dp = ∅ := by
  ext t
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro ht ⟨hzT, hD⟩
  simp only [mem_ofPred_eq, zT] at hzT
  have hm := B3.mem_of_box ht
  obtain ⟨h2, h21, h10, h0ρ⟩ := hD
  unfold B3.outB at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · have : (R.h0 : ℝ) ≤ R.l1 := by exact_mod_cast h
    linarith [hm.2.1, hm.2.2.1]
  · have : (R.h1 : ℝ) ≤ R.l2 := by exact_mod_cast h
    linarith [hm.2.2.2.1, hm.2.2.2.2.1]
  · have : ((19 / 96 : ℚ) : ℝ) ≤ R.l0 := by exact_mod_cast h
    simp only [ρU] at h0ρ; push_cast at this; linarith [hm.1]
  · have : ((R.h2 : ℚ) : ℝ) ≤ ((1 / 500 : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith [hm.2.2.2.2.2]

theorem box_sub_halves (R : B3) (i : ℕ) (v : ℚ) :
    R.box ⊆ (R.loHalf i v).box ∪ (R.hiHalf i v).box := by
  intro t ht
  have hm := B3.mem_of_box ht
  obtain ⟨a0, b0, a1, b1, a2, b2⟩ := hm
  simp only [mem_union, ULeaf.box_iff]
  unfold B3.loHalf B3.hiHalf
  split_ifs
  · rcases le_total (t 0) v with h | h
    · left; exact ⟨a0, h, a1, b1, a2, b2⟩
    · right; exact ⟨h, b0, a1, b1, a2, b2⟩
  · rcases le_total (t 1) v with h | h
    · left; exact ⟨a0, b0, a1, h, a2, b2⟩
    · right; exact ⟨a0, b0, h, b1, a2, b2⟩
  · rcases le_total (t 2) v with h | h
    · left; exact ⟨a0, b0, a1, b1, a2, h⟩
    · right; exact ⟨a0, b0, a1, b1, h, b2⟩

theorem UTree.chk_sound : ∀ (T : UTree) (R : B3) (q : ℤ), T.chk R = some q →
    0 ≤ q ∧ ∫⁻ t in R.box ∩ Dp, ENNReal.ofReal (hU t) ≤
      ENNReal.ofReal ((q : ℝ) / 10 ^ 18)
  | out, R, q, h => by
    simp only [chk] at h
    split_ifs at h with ho
    cases h
    rw [outB_sound ho]; simp
  | leaf d, R, q, h => by
    simp only [chk] at h
    split_ifs at h with ho
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨hok, hv⟩ := ho
    refine ⟨Int.ceil_nonneg (mul_nonneg hv (by norm_num [Sc])), (lintegral_mono_set (inter_subset_inter_right _
      inter_subset_right)).trans ((ULeaf.leaf_le hok).trans ?_)⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hc := Int.le_ceil (ULeaf.val R d * Sc)
    have : (ULeaf.val R d : ℚ) ≤ ((⌈ULeaf.val R d * Sc⌉ : ℤ) : ℚ) / (10 ^ 18 : ℚ) := by
      rw [le_div_iff₀ (by norm_num)]
      simp only [Sc] at hc ⊢
      exact hc
    have h' : ((ULeaf.val R d : ℚ) : ℝ) ≤ (((⌈ULeaf.val R d * Sc⌉ : ℤ) : ℚ) / (10 ^ 18 : ℚ) : ℚ) :=
      Rat.cast_le.mpr this
    push_cast at h'
    exact h'
  | split i v a b, R, q, h => by
    simp only [chk] at h
    cases ha : a.chk (R.loHalf i v) with
    | none => rw [ha] at h; simp at h
    | some p =>
      cases hb : b.chk (R.hiHalf i v) with
      | none => rw [ha, hb] at h; simp at h
      | some r =>
        rw [ha, hb] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨p0, hp⟩ := UTree.chk_sound a _ p ha
        obtain ⟨r0, hr⟩ := UTree.chk_sound b _ r hb
        refine ⟨by omega, ?_⟩
        calc ∫⁻ t in R.box ∩ Dp, ENNReal.ofReal (hU t)
            ≤ ∫⁻ t in (R.loHalf i v).box ∩ Dp ∪
                (R.hiHalf i v).box ∩ Dp, ENNReal.ofReal (hU t) := by
              refine lintegral_mono_set ?_
              rw [← union_inter_distrib_right]
              exact inter_subset_inter_left _ (box_sub_halves R i v)
          _ ≤ _ := lintegral_union_le _ _ _
          _ ≤ ENNReal.ofReal ((p : ℝ) / 10 ^ 18) + ENNReal.ofReal ((r : ℝ) / 10 ^ 18) :=
              add_le_add hp hr
          _ = ENNReal.ofReal (((p + r : ℤ) : ℝ) / 10 ^ 18) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              push_cast; ring_nf

end Goldbach1745928.V7.Upper.Num
