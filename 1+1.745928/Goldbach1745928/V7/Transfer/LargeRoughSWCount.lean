import Mathlib

/-!
# `lem:rough-sw` helpers: plain discrepancies on intervals and elementary counting

`pdisc g q r L R = ∑_{L<m≤R, m≡r (q)} g(m) - φ(q)⁻¹ ∑_{L<m≤R, (m,q)=1} g(m)`.
-/

open Finset

namespace Goldbach1745928.V7.Transfer.RoughSW

/-- The plain discrepancy of `g` on `(L, R]` in the class `r mod q`. -/
noncomputable def pdisc (g : ℕ → ℝ) (q r L R : ℕ) : ℝ :=
  (∑ m ∈ Ioc L R with m ≡ r [MOD q], g m) -
    (1 / (q.totient : ℝ)) * ∑ m ∈ Ioc L R with m.Coprime q, g m

theorem card_modEq_Ioc {q L R : ℕ} (hq : 0 < q) (hLR : L ≤ R) (v : ℕ) :
    |((#{m ∈ Ioc L R | m ≡ v [MOD q]} : ℕ) : ℝ) - ((R : ℝ) - L) / q| ≤ 1 := by
  have h := Nat.Ioc_filter_modEq_card L R hq v
  set X : ℚ := ((R : ℚ) - v) / q
  set Y : ℚ := ((L : ℚ) - v) / q
  have hXY : Y ≤ X := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (L : ℚ) ≤ R := by exact_mod_cast hLR
    linarith
  have hfl : ⌊Y⌋ ≤ ⌊X⌋ := Int.floor_mono hXY
  rw [max_eq_left (by omega)] at h
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hdiff : X - Y = ((R : ℚ) - L) / q := by
    simp only [X, Y]; field_simp; ring
  have h1 := Int.floor_le X
  have h2 := Int.lt_floor_add_one X
  have h3 := Int.floor_le Y
  have h4 := Int.lt_floor_add_one Y
  have hQ : |((#{m ∈ Ioc L R | m ≡ v [MOD q]} : ℕ) : ℚ) - ((R : ℚ) - L) / q| ≤ 1 := by
    have hc : ((#{m ∈ Ioc L R | m ≡ v [MOD q]} : ℕ) : ℚ) = ((⌊X⌋ - ⌊Y⌋ : ℤ) : ℚ) := by
      exact_mod_cast h
    rw [hc, ← hdiff, abs_le]
    push_cast
    constructor <;> linarith
  have := (Rat.cast_le (K := ℝ)).mpr hQ
  push_cast at this
  exact this

theorem coprime_mod_iff {m q : ℕ} : (m % q).Coprime q ↔ m.Coprime q := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]

theorem card_coprime_Ioc_eq_sum {q : ℕ} (hq : 0 < q) (L R : ℕ) :
    #{m ∈ Ioc L R | m.Coprime q} =
      ∑ v ∈ range q with q.Coprime v, #{m ∈ Ioc L R | m ≡ v [MOD q]} := by
  rw [card_eq_sum_card_fiberwise (f := fun m => m % q) (t := {v ∈ range q | q.Coprime v})]
  · refine sum_congr rfl (fun v hv => ?_)
    rw [mem_filter, mem_range] at hv
    congr 1
    ext m
    simp only [mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hv.1]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      rw [← coprime_mod_iff, h3]
      exact Nat.coprime_comm.mp hv.2
  · intro m hm
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hm ⊢
    exact ⟨Nat.mod_lt _ hq, Nat.coprime_comm.mp (coprime_mod_iff.mpr hm.2)⟩


theorem abs_sum_filter_le {g : ℕ → ℝ} (hg : ∀ m, |g m| ≤ 1) (s : Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P] : |∑ m ∈ s with P m, g m| ≤ #{m ∈ s | P m} := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have := sum_le_sum (s := {m ∈ s | P m}) (fun m _ => hg m)
  simpa using this

theorem totient_pos_real {q : ℕ} (hq : 0 < q) : (0 : ℝ) < q.totient := by
  exact_mod_cast Nat.totient_pos.mpr hq

/-- Both counts in the plain discrepancy, normalized: each is `(R-L)/q + O(1)`. -/
theorem card_coprime_div_totient {q L R : ℕ} (hq : 0 < q) (hLR : L ≤ R) :
    |(1 / (q.totient : ℝ)) * (#{m ∈ Ioc L R | m.Coprime q} : ℕ) - ((R : ℝ) - L) / q| ≤ 1 := by
  have hφ := totient_pos_real hq
  rw [card_coprime_Ioc_eq_sum hq]
  push_cast
  have hcard : ((#{v ∈ range q | q.Coprime v} : ℕ) : ℝ) = q.totient := by
    rw [Nat.totient_eq_card_coprime]
  have key : |(∑ v ∈ range q with q.Coprime v, ((#{m ∈ Ioc L R | m ≡ v [MOD q]} : ℕ) : ℝ)) -
      q.totient * (((R : ℝ) - L) / q)| ≤ q.totient := by
    rw [← hcard, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have := sum_le_sum (s := {v ∈ range q | q.Coprime v}) (fun v _ => card_modEq_Ioc hq hLR v)
    simpa using this
  have e : (1 / (q.totient : ℝ)) * (∑ v ∈ range q with q.Coprime v,
      ((#{m ∈ Ioc L R | m ≡ v [MOD q]} : ℕ) : ℝ)) - ((R : ℝ) - L) / q =
      (1 / (q.totient : ℝ)) * ((∑ v ∈ range q with q.Coprime v,
      ((#{m ∈ Ioc L R | m ≡ v [MOD q]} : ℕ) : ℝ)) - q.totient * (((R : ℝ) - L) / q)) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc 1 / (q.totient : ℝ) * _ ≤ 1 / (q.totient : ℝ) * q.totient :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 1 := by field_simp

theorem pdisc_one_le {q : ℕ} (hq : 0 < q) (r L R : ℕ) :
    |pdisc (fun _ => 1) q r L R| ≤ 2 := by
  unfold pdisc
  simp only [sum_const, nsmul_eq_mul, mul_one]
  by_cases hLR : L ≤ R
  · have h1 := card_modEq_Ioc hq hLR r
    have h2 := card_coprime_div_totient hq hLR (L := L)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  · have : Ioc L R = ∅ := Ioc_eq_empty (by omega)
    simp [this]

theorem pdisc_trivial {g : ℕ → ℝ} (hg : ∀ m, |g m| ≤ 1) {q : ℕ} (hq : 0 < q) (r L R : ℕ) :
    |pdisc g q r L R| ≤ 2 * R := by
  unfold pdisc
  have hφ := totient_pos_real hq
  have hφ1 : 1 / (q.totient : ℝ) ≤ 1 := by
    rw [div_le_one hφ]; exact_mod_cast Nat.totient_pos.mpr hq
  have h1 := abs_sum_filter_le hg (Ioc L R) (· ≡ r [MOD q])
  have h2 := abs_sum_filter_le hg (Ioc L R) (·.Coprime q)
  have c1 : ((#{m ∈ Ioc L R | m ≡ r [MOD q]} : ℕ) : ℝ) ≤ R := by
    have := (card_filter_le (Ioc L R) (· ≡ r [MOD q])).trans (by simp : #(Ioc L R) ≤ R)
    exact_mod_cast this
  have c2 : ((#{m ∈ Ioc L R | m.Coprime q} : ℕ) : ℝ) ≤ R := by
    have := (card_filter_le (Ioc L R) (·.Coprime q)).trans (by simp : #(Ioc L R) ≤ R)
    exact_mod_cast this
  have hR : (0 : ℝ) ≤ R := by positivity
  calc _ ≤ |∑ m ∈ Ioc L R with m ≡ r [MOD q], g m| +
        |1 / (q.totient : ℝ) * ∑ m ∈ Ioc L R with m.Coprime q, g m| := abs_sub _ _
    _ ≤ R + 1 * R := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (q.totient : ℝ))]
        have := mul_le_mul hφ1 (h2.trans c2) (abs_nonneg _) zero_le_one
        linarith
    _ = 2 * R := by ring

theorem pdisc_bigq {g : ℕ → ℝ} (hg : ∀ m, |g m| ≤ 1) {q : ℕ} (hq : 0 < q) (r L R : ℕ) :
    |pdisc g q r L R| ≤ 2 * ((R : ℝ) / q + 1) := by
  by_cases hLR : L ≤ R
  · unfold pdisc
    have hφ := totient_pos_real hq
    have h1 := abs_sum_filter_le hg (Ioc L R) (· ≡ r [MOD q])
    have h2 := abs_sum_filter_le hg (Ioc L R) (·.Coprime q)
    have c1 := card_modEq_Ioc hq hLR r
    have c2 := card_coprime_div_totient hq hLR (L := L)
    rw [abs_le] at c1 c2
    have hL : ((R : ℝ) - L) / q ≤ R / q :=
      div_le_div_of_nonneg_right (by have : (0 : ℝ) ≤ L := by positivity
                                     linarith) (by positivity)
    calc _ ≤ |∑ m ∈ Ioc L R with m ≡ r [MOD q], g m| +
          |1 / (q.totient : ℝ) * ∑ m ∈ Ioc L R with m.Coprime q, g m| := abs_sub _ _
      _ ≤ (#{m ∈ Ioc L R | m ≡ r [MOD q]} : ℕ) +
          1 / (q.totient : ℝ) * (#{m ∈ Ioc L R | m.Coprime q} : ℕ) := by
          rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (q.totient : ℝ))]
          have := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 1 / (q.totient : ℝ))
          linarith
      _ ≤ 2 * ((R : ℝ) / q + 1) := by linarith
  · have : Ioc L R = ∅ := Ioc_eq_empty (by omega)
    simp only [pdisc, this, filter_empty, sum_empty, mul_zero, sub_zero, abs_zero]
    positivity

end Goldbach1745928.V7.Transfer.RoughSW
