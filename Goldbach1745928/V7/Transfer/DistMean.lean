import Goldbach1745928.V7.Transfer.DistPieceDefs
import MathlibNt.SieveTheory.LiLiuPrereqWFPrimeSquareMass

/-!
# V7 proof of `lem:marked-transfer`, first display: mean replacement

`|∑_d c(d) (X_d - X)/φ(d)| ≤ X · k · K · H(Q)² / (N^κ - 1)` for `|c| ≤ K`, since a
tuple is counted in `X - X_d` only if one of its primes `p_i ≥ N^κ` divides `d`, and
`∑_{d ≤ Q, p ∣ d} 1/φ(d) ≤ H(Q)²/φ(p)`. Also `X ≤ 2^k N`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass

theorem Box.mem_tuples {k : ℕ} {b : Box k} {p : Fin k → ℕ} (hp : p ∈ b.tuples) (i : Fin k) :
    b.lo i ≤ p i ∧ p i < b.hi i ∧ (p i).Prime := by
  simp only [Box.tuples, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_Ico] at hp
  exact ⟨(hp i).1.1, (hp i).1.2, (hp i).2⟩

/-- `X - X_d ≤ ∑_{p ∈ 𝓑} #{i : p_i ∣ d}`. -/
theorem card_sub_boxCop_le {k : ℕ} (b : Box k) (d : ℕ) :
    b.card - boxCop b d ≤ ∑ p ∈ b.tuples, ∑ i, (if p i ∣ d then (1 : ℝ) else 0) := by
  have hc : b.card = ∑ p ∈ b.tuples, (1 : ℝ) := by simp [Box.card]
  have hx : boxCop b d = ∑ p ∈ b.tuples, if (∏ j, p j).Coprime d then (1 : ℝ) else 0 := by
    rw [boxCop, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  rw [hc, hx, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  have hnn : ∀ i ∈ (univ : Finset (Fin k)), (0 : ℝ) ≤ if p i ∣ d then 1 else 0 :=
    fun i _ => by split_ifs <;> norm_num
  by_cases hcop : (∏ j, p j).Coprime d
  · rw [if_pos hcop, sub_self]; exact Finset.sum_nonneg hnn
  · rw [if_neg hcop, sub_zero]
    have : ∃ i, p i ∣ d := by
      by_contra hno
      push Not at hno
      exact hcop (Nat.Coprime.prod_left fun i _ =>
        ((b.mem_tuples hp i).2.2.coprime_iff_not_dvd).mpr (hno i))
    obtain ⟨i, hi⟩ := this
    have := Finset.single_le_sum hnn (Finset.mem_univ i)
    rw [if_pos hi] at this
    exact this

theorem boxCop_le_card {k : ℕ} (b : Box k) (d : ℕ) : boxCop b d ≤ b.card := by
  unfold boxCop Box.card
  exact_mod_cast Finset.card_filter_le _ _

/-- **Mean replacement.** -/
theorem meanErr_le {k : ℕ} {Q : ℕ} (b : Box k) {c : ℕ → ℝ} {K y : ℝ} (hK : ∀ d, |c d| ≤ K)
    (hy : 0 < y) (hlo : ∀ p ∈ b.tuples, ∀ i, y + 1 ≤ (p i : ℝ)) :
    |meanErr Q b c| ≤ b.card * k * K * harmonicSum Q ^ 2 / y := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hH := harmonicSum_nonneg Q
  unfold meanErr
  calc |∑ d ∈ Icc 1 Q, c d * ((boxCop b d - b.card) / (d.totient : ℝ))|
      ≤ ∑ d ∈ Icc 1 Q, K * ((b.card - boxCop b d) * (d.totient : ℝ)⁻¹) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        have h0 := sub_nonneg.mpr (boxCop_le_card b d)
        have e : |(boxCop b d - b.card) / (d.totient : ℝ)| =
            (b.card - boxCop b d) * (d.totient : ℝ)⁻¹ := by
          rw [abs_div, abs_sub_comm, abs_of_nonneg h0, Nat.abs_cast, div_eq_mul_inv]
        rw [abs_mul, e]
        exact mul_le_mul_of_nonneg_right (hK d) (by positivity)
    _ ≤ ∑ d ∈ Icc 1 Q, K * ((∑ p ∈ b.tuples, ∑ i, (if p i ∣ d then (1 : ℝ) else 0)) *
          (d.totient : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ hK0
        exact mul_le_mul_of_nonneg_right (card_sub_boxCop_le b d) (by positivity)
    _ = K * ∑ p ∈ b.tuples, ∑ i, ∑ d ∈ (Icc 1 Q).filter (p i ∣ ·), (d.totient : ℝ)⁻¹ := by
        rw [← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_mul, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
        split_ifs <;> simp
    _ ≤ K * ∑ p ∈ b.tuples, ∑ _i : Fin k, y⁻¹ * harmonicSum Q ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp =>
          Finset.sum_le_sum fun i _ => ?_) hK0
        have hpr := (b.mem_tuples hp i).2.2
        refine (sum_inv_totient_multiples_le Q (p i) hpr.pos).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Nat.totient_prime hpr]
        have h1 := hlo p hp i
        have h2 : (((p i - 1 : ℕ)) : ℝ) = (p i : ℝ) - 1 := by
          rw [Nat.cast_sub hpr.one_lt.le]; simp
        rw [h2]
        exact inv_anti₀ hy (by linarith)
    _ = b.card * k * K * harmonicSum Q ^ 2 / y := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Box.card]
        field_simp

/-- `X ≤ 2^k N` for an admissible box. -/
theorem Box.card_le {k : ℕ} {κ B : ℝ} {N : ℕ} {b : Box k} (hb : b.Admissible κ B N)
    (hκ : 0 ≤ κ) (hN : 1 ≤ N) : b.card ≤ 2 ^ k * N := by
  obtain ⟨_, _, P, hP, _, hlt⟩ := hb
  by_cases hne : b.tuples.Nonempty
  · obtain ⟨p, hp⟩ := hne
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hP1 : ∀ i, 1 ≤ P i := fun i => (Real.one_le_rpow hN1 hκ).trans (hP i).1
    have hcard : b.card = ∏ i, ((((Ico (b.lo i) (b.hi i)).filter Nat.Prime).card : ℕ) : ℝ) := by
      rw [Box.card, Box.tuples, Fintype.card_piFinset]; push_cast; rfl
    have hle : ∀ i, ((((Ico (b.lo i) (b.hi i)).filter Nat.Prime).card : ℕ) : ℝ) ≤
        2 * (b.lo i : ℝ) := by
      intro i
      have h1 : (((Ico (b.lo i) (b.hi i)).filter Nat.Prime).card : ℝ) ≤ (b.hi i : ℝ) - b.lo i := by
        have := Finset.card_filter_le (Ico (b.lo i) (b.hi i)) Nat.Prime
        rw [Nat.card_Ico] at this
        have h' : ((b.hi i - b.lo i : ℕ) : ℝ) ≤ (b.hi i : ℝ) - b.lo i := by
          have := (b.mem_tuples hp i)
          rw [Nat.cast_sub (by omega)]
        exact (Nat.cast_le.mpr this).trans h'
      have := hP i; have := hP1 i
      linarith
    have hprod : ∏ i, (b.lo i : ℝ) < N := by
      have := hlt p hp
      calc ∏ i, (b.lo i : ℝ) ≤ ∏ i, (p i : ℝ) :=
            Finset.prod_le_prod (fun i _ => by positivity) fun i _ => by
              exact_mod_cast (b.mem_tuples hp i).1
        _ = ((∏ i, p i : ℕ) : ℝ) := by push_cast; rfl
        _ < N := by exact_mod_cast this
    rw [hcard]
    calc ∏ i, ((((Ico (b.lo i) (b.hi i)).filter Nat.Prime).card : ℕ) : ℝ)
        ≤ ∏ i, (2 * (b.lo i : ℝ)) := Finset.prod_le_prod (fun i _ => by positivity)
          fun i _ => hle i
      _ = 2 ^ k * ∏ i, (b.lo i : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ 2 ^ k * N := by gcongr
  · have : b.card = 0 := by
      simp [Box.card, Finset.not_nonempty_iff_eq_empty.mp hne]
    rw [this]
    positivity

end Goldbach1745928.V7.Transfer
