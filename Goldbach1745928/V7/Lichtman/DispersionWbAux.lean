import Goldbach1745928.V7.Lichtman.DispersionWDefs
import Goldbach1745928.V7.Lichtman.DispersionDivMoment

/-!
# Aux lemmas for `LeafWbad`: elementary counting

* `wb_coprime_of_dvd` : `d ∣ mn - a`, `(d, a) = 1` ⇒ `(m, d) = (n, d) = 1`;
* `wb_dvd_sub_of_dvd` : `d ∣ mn - a`, `d ∣ mn' - a` ⇒ `d ∣ n - n'`;
* `wb_card_le_of_pairwise` : a set in an interval of length `w`, pairwise congruent mod `d`,
  has `≤ w/d + 1` elements;
* `wb_card_primeFactors_le` : `ω(Y) ≤ 2 log Y`;
* `wb_sum_pair_le`, `wb_sum_triple_le` : divisor counting.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem wb_coprime_of_dvd {a : ℤ} {d m n : ℕ} (hd : d.Coprime a.natAbs)
    (h : (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - a) : m.Coprime d ∧ n.Coprime d := by
  have key : ∀ k : ℕ, k.Prime → k ∣ m * n → ¬ k ∣ d := by
    intro k hk hkmn hkd
    have h1 : (k : ℤ) ∣ ((m * n : ℕ) : ℤ) - a := (Int.natCast_dvd_natCast.mpr hkd).trans h
    have h2 : (k : ℤ) ∣ ((m * n : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hkmn
    have h3 : (k : ℤ) ∣ a := by
      have := dvd_sub h2 h1
      simpa using this
    have h4 : k ∣ a.natAbs := Int.natCast_dvd.mp h3
    have h5 : k ∣ Nat.gcd d a.natAbs := Nat.dvd_gcd hkd h4
    rw [hd] at h5
    exact hk.one_lt.ne' (Nat.dvd_one.mp h5)
  exact ⟨Nat.coprime_of_dvd fun k hk hkm => key k hk (dvd_mul_of_dvd_left hkm n),
    Nat.coprime_of_dvd fun k hk hkn => key k hk (dvd_mul_of_dvd_right hkn m)⟩

theorem wb_dvd_sub_of_dvd {a : ℤ} {d m n n' : ℕ} (hd : d.Coprime a.natAbs)
    (h : (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - a) (h' : (d : ℤ) ∣ ((m * n' : ℕ) : ℤ) - a) :
    (d : ℤ) ∣ (n : ℤ) - n' := by
  have hm : IsCoprime (d : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (wb_coprime_of_dvd hd h).1.symm
  have : (d : ℤ) ∣ (m : ℤ) * ((n : ℤ) - n') := by
    have := dvd_sub h h'
    push_cast at this
    have e : (m : ℤ) * n - a - (m * n' - a) = (m : ℤ) * ((n : ℤ) - n') := by ring
    rwa [e] at this
  exact hm.dvd_of_dvd_mul_left this

theorem wb_card_le_of_pairwise (S : Finset ℕ) {d : ℕ} (hd : 1 ≤ d) (u w : ℝ) (hw : 0 ≤ w)
    (hS : ∀ n ∈ S, u ≤ (n : ℝ) ∧ (n : ℝ) ≤ u + w)
    (hP : ∀ n ∈ S, ∀ n' ∈ S, (d : ℤ) ∣ (n : ℤ) - n') :
    (S.card : ℝ) ≤ w / d + 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rcases S.eq_empty_or_nonempty with h | hne
  · subst h; simp; positivity
  set n₀ := S.min' hne with hn₀
  have hn₀S : n₀ ∈ S := S.min'_mem hne
  have hdvd : ∀ n ∈ S, d ∣ n - n₀ := by
    intro n hn
    have hle : n₀ ≤ n := S.min'_le n hn
    have := hP n hn n₀ hn₀S
    rw [← Nat.cast_sub hle] at this
    exact Int.natCast_dvd_natCast.mp this
  have hcard : S.card ≤ (range (⌊w / d⌋₊ + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun n => (n - n₀) / d)
    · intro n hn
      simp only [coe_range, Set.mem_Iio]
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      have hle : n₀ ≤ n := S.min'_le n hn
      have h1 : (((n - n₀) / d : ℕ) : ℝ) ≤ ((n - n₀ : ℕ) : ℝ) / d := Nat.cast_div_le
      have h2 : ((n - n₀ : ℕ) : ℝ) ≤ w := by
        rw [Nat.cast_sub hle]
        have := (hS n hn).2; have := (hS n₀ hn₀S).1; linarith
      calc _ ≤ ((n - n₀ : ℕ) : ℝ) / d := h1
        _ ≤ w / d := by gcongr
    · intro n hn n' hn' hnn
      simp only at hnn
      have e1 := Nat.div_mul_cancel (hdvd n hn)
      have e2 := Nat.div_mul_cancel (hdvd n' hn')
      have hle : n₀ ≤ n := S.min'_le n hn
      have hle' : n₀ ≤ n' := S.min'_le n' hn'
      have : n - n₀ = n' - n₀ := by rw [← e1, ← e2, hnn]
      omega
  rw [card_range] at hcard
  have : (S.card : ℝ) ≤ (⌊w / d⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  have := Nat.floor_le (show 0 ≤ w / d by positivity)
  linarith

theorem wb_card_primeFactors_le {Y : ℕ} (hY : 1 ≤ Y) :
    (Y.primeFactors.card : ℝ) ≤ 2 * Real.log Y := by
  have h1 : 2 ^ Y.primeFactors.card ≤ ∏ p ∈ Y.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : ∏ p ∈ Y.primeFactors, p ≤ Y := Nat.le_of_dvd hY (Nat.prod_primeFactors_dvd Y)
  have h3 : ((2 : ℝ)) ^ Y.primeFactors.card ≤ (Y : ℝ) := by exact_mod_cast h1.trans h2
  have h4 : (Y.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log Y := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h3
  have h5 := Real.log_two_gt_d9
  have h6 : (0 : ℝ) ≤ Y.primeFactors.card := Nat.cast_nonneg _
  nlinarith

theorem wb_mem_divisors {k : ℕ} {X : ℤ} (h : (k : ℤ) ∣ X) (hX : X ≠ 0) :
    k ∈ X.natAbs.divisors :=
  Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hX⟩

theorem wb_sum_indicator_le (S : Finset ℕ) (D : Finset ℕ) :
    ∑ s ∈ S, (if s ∈ D then (1 : ℝ) else 0) ≤ (D.card : ℝ) := by
  rw [Finset.sum_boole]
  have : (S.filter (· ∈ D)) ⊆ D := fun s hs => (mem_filter.mp hs).2
  exact_mod_cast card_le_card this

theorem wb_sum_pair_le (S R : Finset ℕ) (ℓ : ℕ) (X : ℤ) :
    ∑ s ∈ S, ∑ r ∈ R, (if ((ℓ * (s * r) : ℕ) : ℤ) ∣ X ∧ X ≠ 0 then (1 : ℝ) else 0) ≤
      (X.natAbs.divisors.card : ℝ) ^ 2 := by
  set D := X.natAbs.divisors
  have hpt : ∀ s r, (if ((ℓ * (s * r) : ℕ) : ℤ) ∣ X ∧ X ≠ 0 then (1 : ℝ) else 0) ≤
      (if s ∈ D then (1 : ℝ) else 0) * (if r ∈ D then (1 : ℝ) else 0) := by
    intro s r
    by_cases h : ((ℓ * (s * r) : ℕ) : ℤ) ∣ X ∧ X ≠ 0
    · have hs : s ∈ D := wb_mem_divisors ((Int.natCast_dvd_natCast.mpr
        (Dvd.intro_left (ℓ * r) (by ring))).trans h.1) h.2
      have hr : r ∈ D := wb_mem_divisors ((Int.natCast_dvd_natCast.mpr
        (Dvd.intro_left (ℓ * s) (by ring))).trans h.1) h.2
      rw [if_pos h]; simp [hs, hr]
    · rw [if_neg h]
      apply mul_nonneg <;> split_ifs <;> norm_num
  calc _ ≤ ∑ s ∈ S, ∑ r ∈ R, (if s ∈ D then (1 : ℝ) else 0) * (if r ∈ D then (1 : ℝ) else 0) :=
        sum_le_sum fun s _ => sum_le_sum fun r _ => hpt s r
    _ = (∑ s ∈ S, (if s ∈ D then (1 : ℝ) else 0)) * ∑ r ∈ R, (if r ∈ D then (1 : ℝ) else 0) := by
        rw [sum_mul_sum]
    _ ≤ (D.card : ℝ) * (D.card : ℝ) := by
        apply mul_le_mul (wb_sum_indicator_le _ _) (wb_sum_indicator_le _ _)
          (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = _ := by ring

theorem wb_sum_triple_le (A B C : Finset ℕ) (X : ℤ) {U : ℝ} (hU : 0 ≤ U)
    (w : ℕ → ℕ → ℕ → ℝ)
    (hw : ∀ q ∈ A, ∀ e ∈ B, ∀ f ∈ C,
      w q e f ≤ if ((q * (e * f) : ℕ) : ℤ) ∣ X ∧ X ≠ 0 then U else 0) :
    ∑ q ∈ A, ∑ e ∈ B, ∑ f ∈ C, w q e f ≤ (X.natAbs.divisors.card : ℝ) ^ 3 * U := by
  set D := X.natAbs.divisors
  set I : ℕ → ℝ := fun s => if s ∈ D then (1 : ℝ) else 0 with hI
  have hI0 : ∀ s, 0 ≤ I s := fun s => by simp only [hI]; split_ifs <;> norm_num
  have hpt : ∀ q ∈ A, ∀ e ∈ B, ∀ f ∈ C, w q e f ≤ U * (I q * (I e * I f)) := by
    intro q hq e he f hf
    refine (hw q hq e he f hf).trans ?_
    split_ifs with h
    · have hq' : q ∈ D := wb_mem_divisors ((Int.natCast_dvd_natCast.mpr
        (Dvd.intro (e * f) rfl)).trans h.1) h.2
      have he' : e ∈ D := wb_mem_divisors ((Int.natCast_dvd_natCast.mpr
        (Dvd.intro (q * f) (by ring))).trans h.1) h.2
      have hf' : f ∈ D := wb_mem_divisors ((Int.natCast_dvd_natCast.mpr
        (Dvd.intro (q * e) (by ring))).trans h.1) h.2
      simp [hI, hq', he', hf']
    · have := hI0 q; have := hI0 e; have := hI0 f; positivity
  have hS : ∀ S : Finset ℕ, ∑ s ∈ S, I s ≤ (D.card : ℝ) := fun S => wb_sum_indicator_le S D
  calc _ ≤ ∑ q ∈ A, ∑ e ∈ B, ∑ f ∈ C, U * (I q * (I e * I f)) :=
        sum_le_sum fun q hq => sum_le_sum fun e he => sum_le_sum fun f hf => hpt q hq e he f hf
    _ = ∑ q ∈ A, ∑ e ∈ B, (U * I q * I e) * ∑ f ∈ C, I f := by
        apply sum_congr rfl; intro q _; apply sum_congr rfl; intro e _
        rw [mul_sum]; apply sum_congr rfl; intro f _; ring
    _ = ∑ q ∈ A, (U * I q) * (∑ e ∈ B, I e) * ∑ f ∈ C, I f := by
        apply sum_congr rfl; intro q _; rw [← sum_mul, ← mul_sum]
    _ = U * ((∑ q ∈ A, I q) * ((∑ e ∈ B, I e) * ∑ f ∈ C, I f)) := by
        rw [← sum_mul, ← sum_mul, ← mul_sum]; ring
    _ ≤ U * ((D.card : ℝ) * ((D.card : ℝ) * D.card)) := by
        have h1 := sum_nonneg fun s (_ : s ∈ A) => hI0 s
        have h2 := sum_nonneg fun s (_ : s ∈ B) => hI0 s
        have h3 := sum_nonneg fun s (_ : s ∈ C) => hI0 s
        gcongr
        · exact hS A
        · exact hS B
        · exact hS C
    _ = _ := by ring

/-- Every power of `log x` is eventually below `z₀ = x^{1/(log log x)^3}`. -/
theorem wb_log_pow_le_z0 (C k : ℝ) (hC : 0 < C) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → C * Real.log x ^ k ≤ z0 x := by
  obtain ⟨Y, hY⟩ := eventually_mul_log_rpow_le_rpow (|Real.log C| + k) 4 1 one_pos
  refine ⟨Real.exp (max Y (Real.exp 1)), fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set L := Real.log x with hL
  have hLb : max Y (Real.exp 1) ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hx0]; exact hx
  have hLe : Real.exp 1 ≤ L := le_of_max_le_right hLb
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hLe
  have hlL : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; exact hLe
  have h4 := hY L (le_of_max_le_left hLb)
  rw [Real.rpow_one] at h4
  have e4 : Real.log L ^ (4 : ℝ) = Real.log L ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e4] at h4
  have hl3 : 0 < Real.log L ^ 3 := by positivity
  have key : Real.log C + k * Real.log L ≤ L / Real.log L ^ 3 := by
    rw [le_div_iff₀ hl3]
    have : Real.log C + k * Real.log L ≤ (|Real.log C| + k) * Real.log L := by
      have := le_abs_self (Real.log C)
      have : 0 ≤ |Real.log C| := abs_nonneg _
      nlinarith
    calc (Real.log C + k * Real.log L) * Real.log L ^ 3 ≤
          (|Real.log C| + k) * Real.log L * Real.log L ^ 3 := by gcongr
      _ = (|Real.log C| + k) * Real.log L ^ 4 := by ring
      _ ≤ L := h4
  have hz : z0 x = Real.exp (L / Real.log L ^ 3) := by
    unfold z0; rw [Real.rpow_def_of_pos hx0]; congr 1; rw [← hL]; ring
  have hCL : C * L ^ k = Real.exp (Real.log C + k * Real.log L) := by
    rw [Real.exp_add, Real.exp_log hC, mul_comm k, Real.exp_mul, Real.exp_log hL0]
  rw [hz, hCL]
  exact Real.exp_le_exp.mpr key

end

end Goldbach1745928.V7.Lichtman
