import Goldbach1745928.V7.Transfer.LargeMT5

/-!
# V7 §3.8 (`medium_term`), part 6: one cell, and the boundary

`mt_cell_le`: truncation error + rescaled `medium_cell` term on one cell.
(The boundary error is in `LargeMT7`.)
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- The exponent of `wErr_exceptional` for order `12`. -/
abbrev mtE : ℕ := ExceptionalValues.exceptionalExponent 12 1

theorem mt_log_facts {N : ℕ} (hℓ : 2 ≤ Real.log N) :
    3 ≤ N ∧ 0 ≤ 1 + Real.log (2 * N) ∧ 1 + Real.log (2 * N) ≤ 2 * Real.log N := by
  have hN0 : (0 : ℝ) < N := by
    by_contra h; push Not at h
    have : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this, Real.log_zero] at hℓ; linarith
  have h3 : 3 ≤ N := by
    have : Real.exp 2 ≤ N := by rwa [Real.le_log_iff_exp_le hN0] at hℓ
    have : (3 : ℝ) ≤ N := by
      have := Real.add_one_le_exp 2; linarith
    exact_mod_cast this
  have e : Real.log (2 * N) = Real.log 2 + Real.log N := Real.log_mul (by norm_num) hN0.ne'
  have h2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨h3, by rw [e]; linarith, by rw [e]; linarith⟩

/-- The divisor bound of the second coefficient on a cell. -/
theorem mt_beta_LTN {N : ℕ} (hN : 3 ≤ N) (z : ℝ) (Y : ℕ) {l : List (SlotKind × ℕ)}
    (hl : l.length ≤ 5) {G : ArithmeticFunction ℝ}
    (hG : ∀ m, |G m| ≤ Real.log N ^ 6 * (fouvryTau 6 m : ℝ)) (p : ℕ → Prop) :
    LTN N (Real.log N ^ 11) 11 (mtSel p (prodFac z Y l) * G) := by
  have hl1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  have hH : LTN N (Real.log N ^ 5) 5 (prodFac z Y l) :=
    (prodFac_LTN hN z Y l).mono (by positivity) (pow_le_pow_right₀ hl1 hl) hl
  have hS : LTN N (Real.log N ^ 5) 5 (mtSel p (prodFac z Y l)) :=
    hH.of_le fun n => by rw [mtSel_apply]; split_ifs <;> simp
  have := hS.mul (LTN.of_global (N := N) hG) (by positivity)
  rw [← pow_add] at this
  exact this

theorem mt_alpha_LTN {N : ℕ} (hN : 3 ≤ N) (z : ℝ) (Y : ℕ) (f : SlotKind × ℕ) (lo hi : ℕ) :
    LTN N (Real.log N) 1 (cutAF lo hi (facAF z Y f)) :=
  (facAF_LTN hN z Y f).of_le fun n => by rw [cutAF_apply]; split_ifs <;> simp

/-- **One cell.** -/
theorem mt_cell_le {N Q lo lo₂ : ℕ} {c : ℕ → ℝ} {Cc : ℝ} (hℓ : 2 ≤ Real.log N) (hQ : Q ≤ N)
    (hc : ∀ d, |c d| ≤ Cc) (z : ℝ) (Y : ℕ) (f : SlotKind × ℕ) {l : List (SlotKind × ℕ)}
    (hl : l.length ≤ 5) {G : ArithmeticFunction ℝ}
    (hG : ∀ m, |G m| ≤ Real.log N ^ 6 * (fouvryTau 6 m : ℝ))
    (X a : ℕ) (lo' hi' : ℕ) (p : ℕ → Prop)
    (hcell : ∀ β : ArithmeticFunction ℝ, (∀ m, |β m| ≤ 1) →
      (∀ a m, cutAF lo' hi' (facAF z Y f) a ≠ 0 → β m ≠ 0 → lo * lo₂ ≤ a * m ∧ a * m < N) →
      |wErr N Q c (cutAF lo' hi' (facAF z Y f) * β)| ≤
        N / Real.log N ^ (11 + (11 + (mtE + 2 * (X + a + 12))) + X + a))
    (hsupp : ∀ (L K : ℝ) a m, cutAF lo' hi' (facAF z Y f) a ≠ 0 →
      mtScale K (mtTrunc N 11 L (mtSel p (prodFac z Y l) * G)) m ≠ 0 →
        lo * lo₂ ≤ a * m ∧ a * m < N) :
    |wErr N Q c (cutAF lo' hi' (facAF z Y f) * (mtSel p (prodFac z Y l) * G -
        mtTrunc N 11 (Real.log N ^ (11 + (mtE + 2 * (X + a + 12))))
          (mtSel p (prodFac z Y l) * G))) +
      Real.log N ^ 11 * Real.log N ^ (11 + (mtE + 2 * (X + a + 12))) *
        wErr N Q c (cutAF lo' hi' (facAF z Y f) *
          mtScale (Real.log N ^ 11 * Real.log N ^ (11 + (mtE + 2 * (X + a + 12))))
            (mtTrunc N 11 (Real.log N ^ (11 + (mtE + 2 * (X + a + 12))))
              (mtSel p (prodFac z Y l) * G)))| ≤
      ((12 + 2 ^ 11) * 2 ^ mtE * Cc + 1) * N / Real.log N ^ (X + a) := by
  obtain ⟨hN3, hE0, hE⟩ := mt_log_facts hℓ
  set ℓ := Real.log N with hℓdef
  set Yx := 11 + (mtE + 2 * (X + a + 12))
  have hℓ0 : 0 < ℓ := by linarith
  have hN1 : 1 ≤ N := by omega
  have hCc : 0 ≤ Cc := (abs_nonneg _).trans (hc 0)
  have hβ := mt_beta_LTN hN3 z Y hl hG p
  have hα := mt_alpha_LTN hN3 z Y f lo' hi'
  have hT : LTN N (ℓ ^ 12) 12 (absAF (cutAF lo' hi' (facAF z Y f)) *
      absAF (mtSel p (prodFac z Y l) * G)) := by
    have := hα.abs.mul hβ.abs hℓ0.le
    rw [← pow_succ'] at this
    exact this
  have hL : 0 < ℓ ^ Yx := by positivity
  have h1 := mt_trunc_le 12 11 hN1 hQ hc (by positivity) hL hT
  have hx : (N : ℝ) * (1 + ℓ) ^ 11 / ℓ ^ Yx ≤ 2 ^ 11 * N / ℓ ^ (mtE + 2 * (X + a + 12)) := by
    have : (1 + ℓ) ^ 11 ≤ 2 ^ 11 * ℓ ^ 11 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) 11
    rw [show Yx = 11 + (mtE + 2 * (X + a + 12)) from rfl, pow_add, div_le_div_iff₀
      (by positivity) (by positivity)]
    calc (N : ℝ) * (1 + ℓ) ^ 11 * ℓ ^ (mtE + 2 * (X + a + 12)) ≤
        N * (2 ^ 11 * ℓ ^ 11) * ℓ ^ (mtE + 2 * (X + a + 12)) := by gcongr
      _ = _ := by ring
  have h1' := h1.trans (mt_sqrt_bnd (b := X + a) hCc (by positivity) (by linarith)
    (Nat.cast_nonneg _) hx hE0 hE)
  have hK : 0 < ℓ ^ 11 * ℓ ^ Yx := by positivity
  have h2 := hcell (mtScale (ℓ ^ 11 * ℓ ^ Yx) (mtTrunc N 11 (ℓ ^ Yx)
      (mtSel p (prodFac z Y l) * G))) (fun m => by
        change |mtTrunc N 11 (ℓ ^ Yx) _ m / (ℓ ^ 11 * ℓ ^ Yx)| ≤ 1
        rw [abs_div, abs_of_pos hK, div_le_one hK]
        exact mtTrunc_abs hβ (by positivity) hL.le m)
      (hsupp _ _)
  have e2 : ℓ ^ 11 * ℓ ^ Yx * ((N : ℝ) / ℓ ^ (11 + Yx + X + a)) = N / ℓ ^ (X + a) := by
    have : ℓ ^ (11 + Yx + X + a) = (ℓ ^ 11 * ℓ ^ Yx) * ℓ ^ (X + a) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    rw [this]; field_simp
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hK]
  have h2' : ℓ ^ 11 * ℓ ^ Yx * |wErr N Q c (cutAF lo' hi' (facAF z Y f) *
      mtScale (ℓ ^ 11 * ℓ ^ Yx) (mtTrunc N 11 (ℓ ^ Yx) (mtSel p (prodFac z Y l) * G)))| ≤
      N / ℓ ^ (X + a) := by
    rw [← e2]; exact mul_le_mul_of_nonneg_left h2 hK.le
  have e3 : ((12 + 2 ^ 11) * 2 ^ mtE * Cc + 1) * (N : ℝ) / ℓ ^ (X + a) =
      (12 + 2 ^ 11) * 2 ^ mtE * Cc * N / ℓ ^ (X + a) + N / ℓ ^ (X + a) := by ring
  rw [e3]
  exact add_le_add h1' h2'

end Goldbach1745928.V7.Transfer
