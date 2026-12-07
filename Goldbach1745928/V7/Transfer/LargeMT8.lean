import Goldbach1745928.V7.Transfer.LargeMT7

/-!
# V7 §3.8 (`medium_term`), part 8: the bound at a fixed `N`
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- The constant of `mt_core`. -/
noncomputable def mtK (Cc : ℝ) : ℝ := (12 + 12) * 2 ^ mtE * Cc + 2 * ((12 + 2 ^ 11) * 2 ^ mtE * Cc + 1)

/-- **`medium_term` at a fixed `N`.** -/
theorem mt_core {N Q : ℕ} {c : ℕ → ℝ} {Cc : ℝ} (hℓ : 2 ≤ Real.log N) (hQ : Q ≤ N)
    (hc : ∀ d, |c d| ≤ Cc) (z : ℝ) (Y : ℕ) (f : SlotKind × ℕ) {l : List (SlotKind × ℕ)}
    (hl : l.length ≤ 5) {G : ArithmeticFunction ℝ} {lo t lo₂ t₂ : ℕ}
    (hG : ∀ m, |G m| ≤ Real.log N ^ 6 * (fouvryTau 6 m : ℝ))
    (hGs : ∀ m, G m ≠ 0 → lo₂ ≤ m ∧ m < t₂) (hNt : (t - 1) * (t₂ - 1) < N)
    (ht : 2 ≤ t) (hlo₂ : 1 ≤ lo₂) (a : ℕ) (hr : 1 ≤ f.2)
    (huX : Real.log N ^ (mtE + 2 * (a + 12)) ≤ ((2 ^ f.2 / 2 : ℕ) : ℝ))
    (hcell : ∀ (lo' hi' : ℕ) (β : ArithmeticFunction ℝ), (∀ m, |β m| ≤ 1) →
      (∀ a m, cutAF lo' hi' (facAF z Y f) a ≠ 0 → β m ≠ 0 → lo * lo₂ ≤ a * m ∧ a * m < N) →
      |wErr N Q c (cutAF lo' hi' (facAF z Y f) * β)| ≤ N / Real.log N ^
        (11 + (11 + (mtE + 2 * (mtE + 2 * (a + 12) + a + 12))) + (mtE + 2 * (a + 12)) + a)) :
    |wErr N Q c (cutAF lo t (facAF z Y f * prodFac z Y l) * G)| ≤
      mtK Cc * N / Real.log N ^ a := by
  have hℓ0 : 0 < Real.log N := by linarith
  set X := mtE + 2 * (a + 12) with hX
  set ℓ := Real.log N with hℓdef
  set Yx := 11 + (mtE + 2 * (X + a + 12))
  have hℓX : 1 ≤ ℓ ^ X := one_le_pow₀ (by linarith)
  set Mc := ⌈ℓ ^ X⌉₊ with hMcdef
  have hMc0 : 0 < Mc := Nat.ceil_pos.mpr (by linarith)
  have hMcX : ℓ ^ X ≤ Mc := Nat.le_ceil _
  have hMc2 : (Mc : ℝ) ≤ 2 * ℓ ^ X := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ ℓ ^ X); linarith
  set s := 2 ^ f.2 / Mc + 1 with hsdef
  have hs : 0 < s := Nat.succ_pos _
  have hαMc : ∀ a, facAF z Y f a ≠ 0 → a < Mc * s := fun a ha =>
    lt_of_le_of_lt (facAF_supp ha).2 (Nat.lt_mul_div_succ _ hMc0)
  have hK : 0 < ℓ ^ 11 * ℓ ^ Yx := by positivity
  have h2u : 2 * (2 ^ f.2 / 2) = 2 ^ f.2 :=
    Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
  have hu0 : 0 < 2 ^ f.2 / 2 := by
    have : 2 ≤ 2 ^ f.2 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ f.2 := Nat.pow_le_pow_right (by norm_num) hr
    omega
  have hCc : 0 ≤ Cc := (abs_nonneg _).trans (hc 0)
  rw [mt_wErr_split N Q c hs hαMc 11 (ℓ ^ Yx) (ℓ ^ 11 * ℓ ^ Yx) hK.ne']
  refine (abs_add_le _ _).trans ?_
  have hB := mt_bdry_le hℓ hQ hc z Y f hl hG hGs hNt ht hlo₂ a hu0 h2u hMc0 huX hMcX
    (lo := lo) (t := t)
  have hS : |∑ j ∈ range Mc, (wErr N Q c (cutAF (j * s) (j * s + s) (facAF z Y f) *
      (mtSel (mtGood lo t s (j * s)) (prodFac z Y l) * G -
        mtTrunc N 11 (ℓ ^ Yx) (mtSel (mtGood lo t s (j * s)) (prodFac z Y l) * G))) +
      ℓ ^ 11 * ℓ ^ Yx * wErr N Q c (cutAF (j * s) (j * s + s) (facAF z Y f) *
        mtScale (ℓ ^ 11 * ℓ ^ Yx) (mtTrunc N 11 (ℓ ^ Yx)
          (mtSel (mtGood lo t s (j * s)) (prodFac z Y l) * G))))| ≤
      Mc * (((12 + 2 ^ 11) * 2 ^ mtE * Cc + 1) * N / ℓ ^ (X + a)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => mt_cell_le hℓ hQ hc z Y f hl hG X a (j * s) (j * s + s)
      (mtGood lo t s (j * s)) (fun β h1 h2 => hcell _ _ β h1 h2)
      (fun L K a' m ha hm => mt_cell_supp hGs hNt a' m ha hm)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hS' : (Mc : ℝ) * (((12 + 2 ^ 11) * 2 ^ mtE * Cc + 1) * N / ℓ ^ (X + a)) ≤
      2 * ((12 + 2 ^ 11) * 2 ^ mtE * Cc + 1) * N / ℓ ^ a := by
    have hC : 0 ≤ ((12 + 2 ^ 11) * 2 ^ mtE * Cc + 1) * (N : ℝ) := by positivity
    calc (Mc : ℝ) * (((12 + 2 ^ 11) * 2 ^ mtE * Cc + 1) * N / ℓ ^ (X + a)) ≤
        2 * ℓ ^ X * (((12 + 2 ^ 11) * 2 ^ mtE * Cc + 1) * N / ℓ ^ (X + a)) :=
          mul_le_mul_of_nonneg_right hMc2 (by positivity)
      _ = _ := by
          have e : ℓ ^ (X + a) = ℓ ^ X * ℓ ^ a := pow_add _ _ _
          rw [e]; field_simp
  calc _ ≤ 2 * ((12 + 2 ^ 11) * 2 ^ mtE * Cc + 1) * N / ℓ ^ a +
        (12 + 12) * 2 ^ mtE * Cc * N / ℓ ^ a := add_le_add (hS.trans hS') hB
    _ = mtK Cc * N / ℓ ^ a := by unfold mtK; ring

end Goldbach1745928.V7.Transfer
