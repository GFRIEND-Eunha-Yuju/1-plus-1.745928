import Goldbach1745928.V7.Weight.BuchstabRootG2Int

/-!
# `rootG2`: rational strip values and the strip sum (eunha2)

Strip `i`: `x ∈ [x₀,x₁]`, `x₀ = 7/100 + i/20000`, `x₁ = x₀ + 1/20000`, with data
`(a₁,b₁,a₂,b₂)`: piece `[a₁,b₁]` on branch 1 of `v(x+y)`, piece `[a₂,b₂]` on branch 2.
Invalid data gives the value `0`, so `g2strip_le` holds for any data.
Generator: `scripts_eunha2/rootg2_gen.py`.
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral
open scoped Classical

def g2Aw (t : ℚ) : ℚ := min (min ((66 - 34 * t) / 107) (153 / 256 - 3 * t / 8)) (1 - 2 * t)
def g2Ro (x0 : ℚ) : ℚ := max ((1 - x0) / 2) (g2Aw x0 - x0)

def g2ok (Rn cn Ro a b : ℚ) : Prop :=
  1 / 500 ≤ a ∧ a ≤ b ∧ 0 < Rn ∧ 0 < Ro ∧ 2 + 1 / 1000 ≤ Rn / b + cn ∧ Rn / a + cn ≤ 6 ∧
    2 ≤ Ro / b - 1 ∧ Ro / a - 1 ≤ 6

instance (Rn cn Ro a b : ℚ) : Decidable (g2ok Rn cn Ro a b) := by unfold g2ok; infer_instance

def g2pc (x1 Rn cn Ro a b : ℚ) : ℚ :=
  if g2ok Rn cn Ro a b then
    (g2dLo (Rn / a + cn) (Rn / b + cn) / Rn - g2dUp (Ro / a - 1) (Ro / b - 1) / Ro) / x1
  else 0

theorem g2_int_nonneg {x a b : ℝ} (hxh : hRoot ≤ x) (ha : hRoot ≤ a) (hab : a ≤ b) :
    0 ≤ ∫ y in a..b, rootK2 x y := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  exact intervalIntegral.integral_nonneg hab fun y hy =>
    g2_rootK2_nonneg (hh.trans_le hxh) (hh.trans_le (ha.trans hy.1))

theorem g2pc_le {x1 Rn cn Ro a b : ℚ} {x : ℝ} (hxh : hRoot ≤ x) (hx : x ≤ x1)
    (ha : (1 / 500 : ℚ) ≤ a) (hab : a ≤ b)
    (hn : ∀ y ∈ Icc (a : ℝ) b, (Rn : ℝ) + cn * y ≤ level2 x y - x - y)
    (ho : level1 x - x ≤ Ro) :
    (g2pc x1 Rn cn Ro a b : ℝ) ≤ ∫ y in (a : ℝ)..b, rootK2 x y := by
  have haR : hRoot ≤ (a : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 ha; push_cast at this; unfold hRoot; linarith
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  unfold g2pc
  split_ifs with h
  · obtain ⟨-, -, hRn, hRo, hpos, hna, hob, hoa⟩ := h
    have ha0 : (0 : ℚ) < a := by linarith
    have hnv : Rn / b + cn ≤ Rn / a + cn := by
      have := div_le_div_of_nonneg_left hRn.le ha0 hab; linarith
    have hov : Ro / b - 1 ≤ Ro / a - 1 := by
      have := div_le_div_of_nonneg_left hRo.le ha0 hab; linarith
    have hL := g2dLo_le (by linarith) hnv hna
    have hU := le_g2dUp hob hov hoa
    have hRnR : (0 : ℝ) < Rn := by exact_mod_cast hRn
    have hRoR : (0 : ℝ) < Ro := by exact_mod_cast hRo
    have hposR : (2 + 1 / 1000 : ℝ) ≤ (Rn : ℝ) / b + cn := by
      have := (Rat.cast_le (K := ℝ)).2 hpos; push_cast at this; exact this
    have hP := g2_piece hxh hx haR habR hRnR hRoR hn ho hposR
    have hx1 : (0 : ℝ) < x1 := by
      have : (0 : ℝ) < hRoot := by norm_num [hRoot]
      linarith
    push_cast at hL hU ⊢
    refine le_trans ?_ hP
    apply div_le_div_of_nonneg_right _ hx1.le
    have e1 := div_le_div_of_nonneg_right hL hRnR.le
    have e2 := div_le_div_of_nonneg_right hU hRoR.le
    linarith
  · push_cast
    exact g2_int_nonneg hxh haR habR

/-! ## Strips -/

def g2X0 : ℚ := 7 / 100
def g2DX : ℚ := 1 / 20000
def g2x (i : ℕ) : ℚ := g2X0 + i * g2DX
def g2rdn (q : ℚ) : ℚ := (⌊q * 10 ^ 12⌋ : ℚ) / 10 ^ 12

theorem g2rdn_le (q : ℚ) : g2rdn q ≤ q := by
  unfold g2rdn
  rw [div_le_iff₀ (by norm_num)]
  exact Int.floor_le _

abbrev G2D := ℚ × ℚ × ℚ × ℚ

def g2strip (i : ℕ) (d : G2D) : ℚ :=
  if 1 / 500 ≤ d.1 ∧ d.1 ≤ d.2.1 ∧ d.2.1 ≤ d.2.2.1 ∧ d.2.2.1 ≤ d.2.2.2 ∧ d.2.2.2 ≤ g2x i then
    g2rdn ((if d.2.1 ≤ 25 / 128 - g2x (i + 1) then
        g2pc (g2x (i + 1)) ((1 - g2x (i + 1)) / 2) (-1 / 2) (g2Ro (g2x i)) d.1 d.2.1 else 0) +
      (if 25 / 128 - g2x (i + 1) ≤ d.2.2.1 then
        g2pc (g2x (i + 1)) (57 / 64 - 5 * g2x (i + 1) / 2) (-5 / 2) (g2Ro (g2x i))
          d.2.2.1 d.2.2.2 else 0))
  else 0

theorem g2x_ge (i : ℕ) : (7 / 100 : ℝ) ≤ g2x i := by
  unfold g2x g2X0 g2DX; push_cast
  have := Nat.cast_nonneg (α := ℝ) i; linarith

theorem g2_setInt_Ico {p q : ℝ} (f : ℝ → ℝ) (hpq : p ≤ q) :
    ∫ x in Ico p q, f x = ∫ x in p..q, f x := by
  rw [intervalIntegral.integral_of_le hpq, integral_Ioc_eq_integral_Ioo,
    integral_Ico_eq_integral_Ioo]

theorem g2strip_le (i : ℕ) (d : G2D) {x : ℝ} (hx : x ∈ Icc (g2x i : ℝ) (g2x (i + 1))) :
    (g2strip i d : ℝ) ≤ ∫ y in Ico hRoot x, rootK2 x y := by
  have h7 := g2x_ge i
  have hxh : hRoot ≤ x := by unfold hRoot; linarith [hx.1]
  have hhx : hRoot ≤ x := hxh
  rw [g2_setInt_Ico _ hxh]
  unfold g2strip
  by_cases hd : 1 / 500 ≤ d.1 ∧ d.1 ≤ d.2.1 ∧ d.2.1 ≤ d.2.2.1 ∧ d.2.2.1 ≤ d.2.2.2 ∧
      d.2.2.2 ≤ g2x i
  · rw [if_pos hd]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hd
    set x0 := g2x i
    set x1 := g2x (i + 1)
    have cR : ∀ {p q : ℚ}, p ≤ q → (p : ℝ) ≤ q := fun h => by exact_mod_cast h
    have ha1 : hRoot ≤ (d.1 : ℝ) := by
      have := cR h1; push_cast at this; unfold hRoot; linarith
    have hb2x : (d.2.2.2 : ℝ) ≤ x := (cR h5).trans hx.1
    have ho : level1 x - x ≤ ((g2Ro x0 : ℚ) : ℝ) := by
      have := g2_level1 (x0 := (x0 : ℝ)) (by linarith) hx.1
      simpa [g2Ro, g2Aw] using this
    -- split the integral
    have I := fun p q (hp : hRoot ≤ p) (hpq : p ≤ q) => g2_K2_int (x := x) hxh hp hpq
    have s1 := intervalIntegral.integral_add_adjacent_intervals (I hRoot d.1 le_rfl ha1)
      (I d.1 x ha1 (by linarith [cR h2, cR h3, cR h4]))
    have s2 := intervalIntegral.integral_add_adjacent_intervals (I d.1 d.2.1 ha1 (cR h2))
      (I d.2.1 x (by linarith [cR h2]) (by linarith [cR h3, cR h4]))
    have s3 := intervalIntegral.integral_add_adjacent_intervals
      (I d.2.1 d.2.2.1 (by linarith [cR h2]) (cR h3))
      (I d.2.2.1 x (by linarith [cR h2, cR h3]) (by linarith [cR h4]))
    have s4 := intervalIntegral.integral_add_adjacent_intervals
      (I d.2.2.1 d.2.2.2 (by linarith [cR h2, cR h3]) (cR h4))
      (I d.2.2.2 x (by linarith [cR h2, cR h3, cR h4]) hb2x)
    have n1 := g2_int_nonneg (x := x) hxh le_rfl ha1
    have n2 := g2_int_nonneg (x := x) hxh (by linarith [cR h2]) (cR h3)
    have n3 := g2_int_nonneg (x := x) hxh (by linarith [cR h2, cR h3, cR h4]) hb2x
    have hp1 : ((if d.2.1 ≤ 25 / 128 - x1 then
        g2pc x1 ((1 - x1) / 2) (-1 / 2) (g2Ro x0) d.1 d.2.1 else 0 : ℚ) : ℝ) ≤
        ∫ y in (d.1 : ℝ)..d.2.1, rootK2 x y := by
      split_ifs with hb
      · refine g2pc_le hxh hx.2 h1 h2 (fun y hy => ?_) ho
        have := cR hb; push_cast at this ⊢
        exact g2_branch1 hx.2 (by linarith [hy.2])
      · push_cast; exact g2_int_nonneg hxh ha1 (cR h2)
    have hp2 : ((if 25 / 128 - x1 ≤ d.2.2.1 then
        g2pc x1 (57 / 64 - 5 * x1 / 2) (-5 / 2) (g2Ro x0) d.2.2.1 d.2.2.2 else 0 : ℚ) : ℝ) ≤
        ∫ y in (d.2.2.1 : ℝ)..d.2.2.2, rootK2 x y := by
      split_ifs with hb
      · refine g2pc_le hxh hx.2 (by linarith) h4 (fun y hy => ?_) ho
        have := cR hb; push_cast at this ⊢
        exact g2_branch2 hx.2 (by linarith [hy.1])
      · push_cast; exact g2_int_nonneg hxh (by linarith [cR h2, cR h3]) (cR h4)
    have hr := cR (g2rdn_le ((if d.2.1 ≤ 25 / 128 - x1 then
        g2pc x1 ((1 - x1) / 2) (-1 / 2) (g2Ro x0) d.1 d.2.1 else 0) +
      (if 25 / 128 - x1 ≤ d.2.2.1 then
        g2pc x1 (57 / 64 - 5 * x1 / 2) (-5 / 2) (g2Ro x0) d.2.2.1 d.2.2.2 else 0)))
    push_cast at hr
    linarith
  · rw [if_neg hd]; push_cast
    exact g2_int_nonneg hxh le_rfl hxh

end Goldbach1745928.V7.Weight
