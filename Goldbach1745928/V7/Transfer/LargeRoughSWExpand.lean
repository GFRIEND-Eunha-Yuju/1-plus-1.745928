import Goldbach1745928.V7.Transfer.LargeRoughSWCount

/-!
# `lem:rough-sw` helpers: expanding a divisor-sum sequence into plain discrepancies

If `G(n) = ∑_{b ∣ n} h(b) g(n/b)` then `pdisc G q c L R = ∑_b h(b) pdisc g q (c b̄) (L/b) (R/b)`
(terms with `(b,q) > 1` vanish), giving `|pdisc G| ≤ ∑_b |h(b)| M(b)`.
-/

open Finset

namespace Goldbach1745928.V7.Transfer.RoughSW

theorem sum_divisors_reindex (P : ℕ → Prop) [DecidablePred P] (h g : ℕ → ℝ) (L R : ℕ) :
    ∑ n ∈ Ioc L R with P n, ∑ b ∈ n.divisors, h b * g (n / b) =
      ∑ b ∈ Icc 1 R, h b * ∑ m ∈ Ioc (L / b) (R / b) with P (b * m), g m := by
  rw [sum_filter]
  have e1 : ∀ n ∈ Ioc L R, (if P n then ∑ b ∈ n.divisors, h b * g (n / b) else 0) =
      ∑ b ∈ n.divisors, (if P n then h b * g (n / b) else 0) := by
    intro n _; split_ifs <;> simp
  rw [sum_congr rfl e1]
  rw [sum_comm' (t' := Icc 1 R) (s' := fun b => {n ∈ Ioc L R | b ∣ n})]
  · refine sum_congr rfl (fun b hb => ?_)
    have hb1 : 0 < b := by rw [mem_Icc] at hb; omega
    rw [mul_sum, sum_filter (s := Ioc (L / b) (R / b))]
    refine sum_nbij' (fun n => n / b) (fun m => b * m) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [mem_filter, mem_Ioc] at hn ⊢
      exact ⟨Nat.div_lt_div_of_lt_of_dvd hn.2 hn.1.1, Nat.div_le_div_right hn.1.2⟩
    · intro m hm
      simp only [mem_filter, mem_Ioc] at hm ⊢
      refine ⟨⟨?_, ?_⟩, dvd_mul_right b m⟩
      · have := (Nat.div_lt_iff_lt_mul hb1).mp hm.1; linarith [mul_comm m b]
      · have := (Nat.le_div_iff_mul_le hb1).mp hm.2; linarith [mul_comm m b]
    · intro n hn
      simp only [mem_filter] at hn
      exact Nat.mul_div_cancel' hn.2
    · intro m _
      exact Nat.mul_div_cancel_left m hb1
    · intro n hn
      simp only [mem_filter] at hn
      rw [Nat.mul_div_cancel' hn.2]
  · intro n b
    simp only [mem_Ioc, Nat.mem_divisors, mem_Icc, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have := Nat.le_of_dvd (by omega) h3
      have := Nat.pos_of_dvd_of_pos h3 (by omega)
      exact ⟨⟨⟨h1, h2⟩, h3⟩, by omega, by omega⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, _, _⟩
      exact ⟨⟨h1, h2⟩, h3, by omega⟩


theorem exists_residue {q b c : ℕ} (hq : 0 < q) (hb : b.Coprime q) (hc : c.Coprime q) :
    ∃ r : ℕ, r.Coprime q ∧ ∀ m : ℕ, (b * m ≡ c [MOD q] ↔ m ≡ r [MOD q]) := by
  have : NeZero q := NeZero.of_pos hq
  set u := ZMod.unitOfCoprime b hb
  refine ⟨((u⁻¹ : (ZMod q)ˣ) * (c : ZMod q)).val, ?_, fun m => ?_⟩
  · rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact (Units.isUnit _).mul ((ZMod.isUnit_iff_coprime c q).mpr hc)
  · rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
      Units.eq_inv_mul_iff_mul_eq, ZMod.coe_unitOfCoprime, Nat.cast_mul]

theorem pdisc_expand {G g h : ℕ → ℝ} (hG : ∀ n, n ≠ 0 → G n = ∑ b ∈ n.divisors, h b * g (n / b))
    {q c : ℕ} (hq : 0 < q) (hc : c.Coprime q) (L R : ℕ) (M : ℕ → ℝ)
    (hM : ∀ b ∈ Icc 1 R, ∀ r, r.Coprime q → |pdisc g q r (L / b) (R / b)| ≤ M b) :
    |pdisc G q c L R| ≤ ∑ b ∈ Icc 1 R, |h b| * M b := by
  have hG' : ∀ (P : ℕ → Prop) [DecidablePred P], ∑ n ∈ Ioc L R with P n, G n =
      ∑ n ∈ Ioc L R with P n, ∑ b ∈ n.divisors, h b * g (n / b) := by
    intro P _
    refine sum_congr rfl (fun n hn => hG n ?_)
    rw [mem_filter, mem_Ioc] at hn; omega
  unfold pdisc
  rw [hG', hG', sum_divisors_reindex, sum_divisors_reindex, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun b hb => ?_))
  have hM0 : 0 ≤ M b := (abs_nonneg _).trans (hM b hb 1 (Nat.coprime_one_left q))
  rw [mul_left_comm, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  by_cases hbq : b.Coprime q
  · obtain ⟨r, hr, hiff⟩ := exists_residue hq hbq hc
    have e1 : ∑ m ∈ Ioc (L / b) (R / b) with b * m ≡ c [MOD q], g m =
        ∑ m ∈ Ioc (L / b) (R / b) with m ≡ r [MOD q], g m := by
      rw [sum_filter, sum_filter]
      exact sum_congr rfl (fun m _ => by simp only [hiff m])
    have e2 : ∑ m ∈ Ioc (L / b) (R / b) with (b * m).Coprime q, g m =
        ∑ m ∈ Ioc (L / b) (R / b) with m.Coprime q, g m := by
      rw [sum_filter, sum_filter]
      exact sum_congr rfl (fun m _ => by
        simp only [Nat.coprime_mul_iff_left]
        by_cases hm : m.Coprime q
        · rw [if_pos ⟨hbq, hm⟩, if_pos hm]
        · rw [if_neg (fun h => hm h.2), if_neg hm])
    rw [e1, e2]
    exact hM b hb r hr
  · have e1 : ∑ m ∈ Ioc (L / b) (R / b) with b * m ≡ c [MOD q], g m = 0 := by
      refine sum_eq_zero (fun m hm => absurd ?_ hbq)
      rw [mem_filter] at hm
      have := hm.2.gcd_eq
      have hc' : (b * m).Coprime q := by unfold Nat.Coprime; rw [this]; exact hc
      exact (Nat.coprime_mul_iff_left.mp hc').1
    have e2 : ∑ m ∈ Ioc (L / b) (R / b) with (b * m).Coprime q, g m = 0 := by
      refine sum_eq_zero (fun m hm => absurd ?_ hbq)
      rw [mem_filter] at hm
      exact (Nat.coprime_mul_iff_left.mp hm.2).1
    rw [e1, e2]
    simpa using hM0

end Goldbach1745928.V7.Transfer.RoughSW
