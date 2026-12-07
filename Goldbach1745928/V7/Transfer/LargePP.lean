import Goldbach1745928.V7.Transfer.LargeExc
import Goldbach1745928.V7.Transfer.LargeBox

/-!
# V7 §3.8: divisor-type bounds and removal of prime powers

* `abs_mul_le_tau`: `|f| ≤ A τ_a`, `|g| ≤ B τ_b` give `|f * g| ≤ AB τ_{a+b}`.
* `wErr_theta_lam`: replacing `log p · 1_p` by rough `Λ` in one slot costs a power saving
  (proper prime powers are sparse), V7 `lem:rectangularization` (first step).
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem abs_le_tau_one {f : ArithmeticFunction ℝ} {K : ℝ} (h : ∀ n, |f n| ≤ K) (n : ℕ) :
    |f n| ≤ K * (fouvryTau 1 n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [fouvryTau_order_one hn.ne', Nat.cast_one, mul_one]; exact h n

theorem abs_mul_le_tau {f g : ArithmeticFunction ℝ} {A B : ℝ} {a b : ℕ}
    (hf : ∀ n, |f n| ≤ A * (fouvryTau a n : ℝ)) (hg : ∀ n, |g n| ≤ B * (fouvryTau b n : ℝ))
    (n : ℕ) : |(f * g) n| ≤ A * B * (fouvryTau (a + b) n : ℝ) := by
  have e : (fouvryTau (a + b) n : ℝ) =
      ∑ x ∈ n.divisorsAntidiagonal, (fouvryTau a x.1 : ℝ) * fouvryTau b x.2 := by
    unfold fouvryTau
    rw [pow_add, ArithmeticFunction.mul_apply]; push_cast; rfl
  rw [e, ArithmeticFunction.mul_apply, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  calc |f x.1| * |g x.2| ≤ (A * fouvryTau a x.1) * (B * fouvryTau b x.2) :=
        mul_le_mul (hf _) (hg _) (abs_nonneg _) ((abs_nonneg _).trans (hf _))
    _ = _ := by ring

/-- Proper prime powers below `t`, as an image. -/
noncomputable def ppSet (t : ℕ) : Finset ℕ :=
  ((Icc 1 (Nat.sqrt t)) ×ˢ (Icc 2 (Nat.log 2 t))).image fun q => q.1 ^ q.2

theorem ppSet_card (t : ℕ) : ((ppSet t).card : ℝ) ≤ Nat.sqrt t * Nat.log 2 t := by
  unfold ppSet
  have := Finset.card_image_le (s := (Icc 1 (Nat.sqrt t)) ×ˢ (Icc 2 (Nat.log 2 t)))
    (f := fun q : ℕ × ℕ => q.1 ^ q.2)
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc] at this
  have h2 : Nat.log 2 t + 1 - 2 ≤ Nat.log 2 t := by omega
  calc ((ppSet t).card : ℝ) ≤ ((Nat.sqrt t + 1 - 1) * (Nat.log 2 t + 1 - 2) : ℕ) := by
        exact_mod_cast this
    _ ≤ _ := by
        rw [Nat.add_sub_cancel]; push_cast
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (Nat.cast_nonneg _)

theorem theta_sub_lam_apply {z : ℝ} {lo t : ℕ} (hz : z < lo) (n : ℕ) :
    (thetaAF lo t - lamAF z lo t) n =
      if lo ≤ n ∧ n < t ∧ ¬ n.Prime ∧ HeathBrown.Rough z n then
        -(ArithmeticFunction.vonMangoldt n : ℝ) else 0 := by
  simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
  rw [thetaAF_apply, lamAF_apply]
  by_cases h1 : lo ≤ n ∧ n < t
  · by_cases hp : n.Prime
    · have hr : HeathBrown.Rough z n := fun p pp hpn => by
        have := (Nat.prime_dvd_prime_iff_eq pp hp).mp hpn
        subst this; have : (lo : ℝ) ≤ p := by exact_mod_cast h1.1
        linarith
      rw [if_pos ⟨h1.1, h1.2, hp⟩, if_pos h1, if_pos hr, if_neg (by tauto),
        ArithmeticFunction.vonMangoldt_apply_prime hp, add_neg_cancel]
    · rw [if_neg (by tauto), if_pos h1, zero_add]
      by_cases hr : HeathBrown.Rough z n
      · rw [if_pos hr, if_pos ⟨h1.1, h1.2, hp, hr⟩]
      · rw [if_neg hr, if_neg (by tauto), neg_zero]
  · rw [if_neg (by tauto), if_neg h1, if_neg (by tauto), neg_zero, add_zero]

theorem theta_sub_lam_supp {z : ℝ} {lo t : ℕ} (hz : z < lo) {n : ℕ}
    (h : (thetaAF lo t - lamAF z lo t) n ≠ 0) : n ∈ ppSet t := by
  rw [theta_sub_lam_apply hz] at h
  split_ifs at h with hc
  · have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := fun h0 => h (by rw [h0, neg_zero])
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨p, k, hp, hk, rfl⟩ := hΛ
    have hk2 : 2 ≤ k := by
      by_contra hk2
      have : k = 1 := by omega
      subst this; exact hc.2.2.1 (by simpa using hp)
    have hpk : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
    refine Finset.mem_image.mpr ⟨(p, k), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨hp.one_lt.le, Nat.le_sqrt'.mpr (by nlinarith [hc.2.1])⟩, hk2, ?_⟩
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    exact (Nat.pow_le_pow_left hp.two_le k).trans hc.2.1.le
  · exact absurd rfl h

theorem theta_sub_lam_abs {z : ℝ} {lo t : ℕ} (hz : z < lo) (n : ℕ) :
    |(thetaAF lo t - lamAF z lo t) n| ≤ Real.log t := by
  rw [theta_sub_lam_apply hz]
  split_ifs with hc
  · rw [abs_neg, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp [Real.log_natCast_nonneg]
    · exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hc.2.1.le))
  · rw [abs_zero]
    exact Real.log_natCast_nonneg t

/-- **Prime powers are negligible**: one slot `log p 1_p ↦ Λ 1_rough`. -/
theorem wErr_theta_lam {N Q : ℕ} {c : ℕ → ℝ} {Cc L : ℝ} (hN : 1 ≤ N) (hQ : Q ≤ N)
    (hc : ∀ d, |c d| ≤ Cc) {z : ℝ} {lo t : ℕ} (hz : z < lo) (g : ArithmeticFunction ℝ)
    (T : Finset ℕ) (hgT : ∀ m, g m ≠ 0 → m ∈ T) (hgL : ∀ m, |g m| ≤ L) :
    |wErr N Q c (thetaAF lo t * g) - wErr N Q c (lamAF z lo t * g)| ≤
      Cc * (Real.log t * L) * Real.sqrt (((Nat.sqrt t * Nat.log 2 t : ℝ) * T.card) *
        (12 * N * (1 + Real.log (2 * N)) ^ ExceptionalValues.exceptionalExponent 2 1)) := by
  rw [← wErr_sub, ← sub_mul]
  set S := ((ppSet t) ×ˢ T).image fun q => q.1 * q.2
  have hS : ∀ n ∈ range N, ((thetaAF lo t - lamAF z lo t) * g) n ≠ 0 → n ∈ S := by
    intro n _ hn
    rw [ArithmeticFunction.mul_apply] at hn
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have h1 : (thetaAF lo t - lamAF z lo t) x.1 ≠ 0 := left_ne_zero_of_mul hne
    have h2 : g x.2 ≠ 0 := right_ne_zero_of_mul hne
    refine Finset.mem_image.mpr ⟨(x.1, x.2), Finset.mem_product.mpr
      ⟨theta_sub_lam_supp hz h1, hgT _ h2⟩, (Nat.mem_divisorsAntidiagonal.mp hx).1⟩
  have hf := abs_mul_le_tau (a := 1) (b := 1)
    (abs_le_tau_one (theta_sub_lam_abs (lo := lo) (t := t) hz)) (abs_le_tau_one hgL)
  refine (wErr_exceptional 2 hN hQ hc _ S hS hf).trans ?_
  have hlogt : 0 ≤ Real.log t := Real.log_natCast_nonneg t
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_
    (by have : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          linarith)
        positivity))) (mul_nonneg ((abs_nonneg _).trans (hc 0))
      (mul_nonneg hlogt ((abs_nonneg _).trans (hgL 0))))
  calc (S.card : ℝ) ≤ ((ppSet t ×ˢ T).card : ℝ) := by exact_mod_cast Finset.card_image_le
    _ = (ppSet t).card * T.card := by rw [Finset.card_product]; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (ppSet_card t) (Nat.cast_nonneg _)

end Goldbach1745928.V7.Transfer
