import Goldbach1745928.V7.Transfer.LargeMT3

/-!
# V7 §3.8 (`medium_term`), part 4: divisor bounds and the `wErr` splitting

* `facAF_LTN`, `prodFac_LTN`: Heath-Brown factors are bounded by `(log N)^len τ_len` below `N`.
* `mt_wErr_split`: `wErr` of the weight = cell terms (truncated + rest) + boundary term.
* `mt_cell_supp`: products on a cell lie in `[lo lo₂, (t-1)(t₂-1)]`.
-/

open Finset
open scoped Classical ArithmeticFunction.Moebius

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem facAF_LTN {N : ℕ} (hN : 3 ≤ N) (z : ℝ) (Y : ℕ) (f : SlotKind × ℕ) :
    LTN N (Real.log N) 1 (facAF z Y f) := by
  intro n hn
  have hl1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  rw [fouvryTau_order_one hn0.ne', Nat.cast_one, mul_one, facAF_apply]
  split_ifs
  · rcases f with ⟨_ | _ | _, r⟩
    · simp [SlotKind.raw]; exact hl1
    · simp only [SlotKind.raw]
      exact (by
        rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> rw [h] <;> simp <;>
          linarith : |((μ n : ℤ) : ℝ)| ≤ Real.log N)
    · simp only [SlotKind.raw]
      rw [abs_of_nonneg (Real.log_natCast_nonneg n)]
      exact Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hn.le)
  · rw [abs_zero]; linarith

theorem prodFac_LTN {N : ℕ} (hN : 3 ≤ N) (z : ℝ) (Y : ℕ) (l : List (SlotKind × ℕ)) :
    LTN N (Real.log N ^ l.length) l.length (prodFac z Y l) := by
  induction l with
  | nil =>
    intro n _
    simp only [prodFac, List.map_nil, List.prod_nil, List.length_nil, pow_zero, one_mul]
    simp only [fouvryTau, pow_zero, ArithmeticFunction.one_apply]
    split_ifs <;> simp
  | cons f l ih =>
    have e : prodFac z Y (f :: l) = facAF z Y f * prodFac z Y l := by
      simp [prodFac]
    rw [e, List.length_cons, pow_succ', add_comm l.length 1]
    exact (facAF_LTN hN z Y f).mul ih (Real.log_natCast_nonneg N)

theorem LTN.of_le {N : ℕ} {C : ℝ} {k : ℕ} {f g : ArithmeticFunction ℝ} (h : LTN N C k g)
    (hfg : ∀ n, |f n| ≤ |g n|) : LTN N C k f := fun n hn => (hfg n).trans (h n hn)

theorem LTN.of_global {N : ℕ} {C : ℝ} {k : ℕ} {f : ArithmeticFunction ℝ}
    (h : ∀ n, |f n| ≤ C * (fouvryTau k n : ℝ)) : LTN N C k f := fun n _ => h n

/-- **Splitting the weight.** -/
theorem mt_wErr_split (N Q : ℕ) (c : ℕ → ℝ) {α H G : ArithmeticFunction ℝ} {lo t s Mc : ℕ}
    (hs : 0 < s) (hα : ∀ a, α a ≠ 0 → a < Mc * s) (k : ℕ) (L K : ℝ) (hK : K ≠ 0) :
    wErr N Q c (cutAF lo t (α * H) * G) =
      ∑ j ∈ range Mc, (wErr N Q c (cutAF (j * s) (j * s + s) α *
          (mtSel (mtGood lo t s (j * s)) H * G - mtTrunc N k L (mtSel (mtGood lo t s (j * s)) H * G))) +
        K * wErr N Q c (cutAF (j * s) (j * s + s) α *
          mtScale K (mtTrunc N k L (mtSel (mtGood lo t s (j * s)) H * G)))) +
      wErr N Q c (mtErr lo t s α H * G) := by
  rw [mt_decomp hs hα, add_mul, wErr_add, Finset.sum_mul, wErr_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← wErr_mul_mtScale N Q c hK, ← wErr_add, mul_assoc, ← mul_add, sub_add_cancel]

/-- Products on a cell. -/
theorem mt_cell_supp {N : ℕ} {α H G : ArithmeticFunction ℝ} {lo t s j lo₂ t₂ k : ℕ} {L K : ℝ}
    (hG : ∀ m, G m ≠ 0 → lo₂ ≤ m ∧ m < t₂) (hN : (t - 1) * (t₂ - 1) < N) (a m : ℕ)
    (ha : cutAF (j * s) (j * s + s) α a ≠ 0)
    (hm : mtScale K (mtTrunc N k L (mtSel (mtGood lo t s (j * s)) H * G)) m ≠ 0) :
    lo * lo₂ ≤ a * m ∧ a * m < N := by
  have ha' : j * s ≤ a ∧ a < j * s + s := by
    by_contra h; exact ha (by rw [cutAF_apply, if_neg h])
  have hm1 : (mtSel (mtGood lo t s (j * s)) H * G) m ≠ 0 := by
    intro h0; apply hm
    change mtTrunc N k L _ m / K = 0
    rw [mtTrunc_apply]; split_ifs <;> simp [h0]
  rw [ArithmeticFunction.mul_apply] at hm1
  obtain ⟨p, hp, hpe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm1
  obtain ⟨hx, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have hg := hG _ (right_ne_zero_of_mul hpe)
  have hgood : mtGood lo t s (j * s) p.1 := by
    by_contra h; apply left_ne_zero_of_mul hpe; rw [mtSel_apply, if_neg h]
  obtain ⟨g1, g2⟩ := hgood
  have e1 : j * s * p.1 ≤ a * p.1 := Nat.mul_le_mul_right _ ha'.1
  have e2 : a * p.1 ≤ (j * s + s - 1) * p.1 := Nat.mul_le_mul_right _ (by omega)
  have e3 : a * m = a * p.1 * p.2 := by rw [← hx]; ring
  rw [e3]
  constructor
  · exact Nat.mul_le_mul (g1.trans e1) hg.1
  · calc a * p.1 * p.2 ≤ (t - 1) * (t₂ - 1) := Nat.mul_le_mul (by omega) (by omega)
      _ < N := hN

end Goldbach1745928.V7.Transfer
