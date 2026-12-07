import Goldbach1745928.V7.Lichtman.DispersionWbAux5

/-! # Aux for `LeafWbad`: summing `wbGT` (parts I and II) -/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- `wbGT ≤ T⁴[A₁A₂ bad] + [A₁A₂]D₁⁶/T² + [A₁A₂]D₂⁶/T²`. -/
theorem wbG_le (z N Cl x : ℝ) (a : ℤ) (T₀ : ℝ) (ℓ m n₁ n₂ : ℕ) :
    wbGT z N Cl x a T₀ ℓ m n₁ n₂ =
      T₀ ^ 4 * (if wbA a ℓ m n₁ ∧ wbA a ℓ m n₂ ∧ wbBad z N Cl x a ℓ m n₁ n₂ then 1 else 0) +
      (if wbA a ℓ m n₁ ∧ wbA a ℓ m n₂ then wbD a m n₁ ^ 6 else 0) / T₀ ^ 2 +
      (if wbA a ℓ m n₁ ∧ wbA a ℓ m n₂ then wbD a m n₂ ^ 6 else 0) / T₀ ^ 2 := by
  unfold wbGT
  by_cases hA : wbA a ℓ m n₁ ∧ wbA a ℓ m n₂
  · rw [if_pos hA, if_pos hA, if_pos hA]
    by_cases hb : wbBad z N Cl x a ℓ m n₁ n₂
    · rw [if_pos hb, if_pos ⟨hA.1, hA.2, hb⟩]; ring
    · rw [if_neg hb, if_neg (fun h => hb h.2.2)]; ring
  · rw [if_neg hA, if_neg hA, if_neg hA, if_neg (fun h => hA ⟨h.1, h.2.1⟩)]; ring

/-- Lower bound for the moduli `ℓ = q(ef)`. -/
theorem wb_ell_gt {Q E F : ℝ} (hQ : 1 / 2 ≤ Q) (hE : 1 / 2 ≤ E) (hF : 1 / 2 ≤ F) {q e f : ℕ}
    (hq : q ∈ dyadic Q) (he : e ∈ dyadic E) (hf : f ∈ dyadic F) :
    Q * E * F < ((q * (e * f) : ℕ) : ℝ) := by
  have h1 := ((mem_dyadic (by linarith)).mp hq).1
  have h2 := ((mem_dyadic (by linarith)).mp he).1
  have h3 := ((mem_dyadic (by linarith)).mp hf).1
  push_cast
  calc Q * E * F = Q * (E * F) := by ring
    _ < q * (e * f) := by
      apply mul_lt_mul'' h1 (mul_lt_mul'' h2 h3 (by linarith) (by linarith)) (by linarith)
        (by positivity)

/-- Part II, one `(q, e, f, m, n₁)`. -/
theorem wb_partII_pt {N P : ℝ} (hN : 0 ≤ N) (hP : 0 < P) (a : ℤ) {ℓ : ℕ} (hℓP : P < ℓ)
    (m n₁ : ℕ) :
    ∑ n₂ ∈ dyadic N, (if wbA a ℓ m n₁ ∧ wbA a ℓ m n₂ then wbD a m n₁ ^ 6 else 0) ≤
      if (ℓ : ℤ) ∣ wbX a m n₁ ∧ wbX a m n₁ ≠ 0 then wbD a m n₁ ^ 6 * (N / P + 1) else 0 := by
  have hℓ1 : 1 ≤ ℓ := by
    have : (0 : ℝ) < ℓ := hP.trans hℓP
    exact_mod_cast this
  have hD := wbD_nonneg a m n₁
  by_cases hA : wbA a ℓ m n₁
  · rw [if_pos ⟨hA.1, hA.2.1⟩]
    have : ∑ n₂ ∈ dyadic N, (if wbA a ℓ m n₁ ∧ wbA a ℓ m n₂ then wbD a m n₁ ^ 6 else 0) =
        wbD a m n₁ ^ 6 * ∑ n₂ ∈ dyadic N, (if wbA a ℓ m n₂ then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun n₂ _ => ?_
      by_cases h2 : wbA a ℓ m n₂
      · rw [if_pos ⟨hA, h2⟩, if_pos h2, mul_one]
      · rw [if_neg (fun h => h2 h.2), if_neg h2, mul_zero]
    rw [this]
    have hc := wb_A_le hN a hℓ1 m
    have : N / ℓ ≤ N / P := div_le_div_of_nonneg_left hN hP hℓP.le
    have h6 : 0 ≤ wbD a m n₁ ^ 6 := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) h6
  · rw [sum_eq_zero fun n₂ _ => if_neg fun h => hA h.1]
    split_ifs <;> positivity

theorem wb_swap3 (A B C Mr Nr : Finset ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ q ∈ A, ∑ e ∈ B, ∑ f ∈ C, ∑ m ∈ Mr, ∑ n ∈ Nr, G q e f m n =
      ∑ m ∈ Mr, ∑ n ∈ Nr, ∑ q ∈ A, ∑ e ∈ B, ∑ f ∈ C, G q e f m n := by
  have h1 : ∀ (X : Finset ℕ) (H : ℕ → ℕ → ℕ → ℝ),
      ∑ y ∈ X, ∑ m ∈ Mr, ∑ n ∈ Nr, H y m n = ∑ m ∈ Mr, ∑ n ∈ Nr, ∑ y ∈ X, H y m n := by
    intro X H
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  rw [show (∑ q ∈ A, ∑ e ∈ B, ∑ f ∈ C, ∑ m ∈ Mr, ∑ n ∈ Nr, G q e f m n) =
      ∑ q ∈ A, ∑ e ∈ B, ∑ m ∈ Mr, ∑ n ∈ Nr, ∑ f ∈ C, G q e f m n from
    sum_congr rfl fun q _ => sum_congr rfl fun e _ => h1 _ _]
  rw [show (∑ q ∈ A, ∑ e ∈ B, ∑ m ∈ Mr, ∑ n ∈ Nr, ∑ f ∈ C, G q e f m n) =
      ∑ q ∈ A, ∑ m ∈ Mr, ∑ n ∈ Nr, ∑ e ∈ B, ∑ f ∈ C, G q e f m n from
    sum_congr rfl fun q _ => h1 _ _]
  exact h1 _ _

/-- **Part II**. -/
theorem wb_partII {N M Q E F : ℝ} (hN : 1 ≤ N) (hQ : 1 / 2 ≤ Q) (hE : 1 / 2 ≤ E)
    (hF : 1 / 2 ≤ F) (a : ℤ) :
    ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ mRange M,
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
        (if wbA a (q * (e * f)) m n₁ ∧ wbA a (q * (e * f)) m n₂ then wbD a m n₁ ^ 6 else 0) ≤
      (N / (Q * E * F) + 1) * ∑ m ∈ mRange M, ∑ n ∈ dyadic N,
        (if ((m * n : ℕ) : ℤ) = a then (0 : ℝ)
          else ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 9) := by
  have hP : 0 < Q * E * F := by positivity
  set U : ℕ → ℕ → ℝ := fun m n₁ => wbD a m n₁ ^ 6 * (N / (Q * E * F) + 1) with hU
  calc _ ≤ ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ mRange M,
        ∑ n₁ ∈ dyadic N, (if ((q * (e * f) : ℕ) : ℤ) ∣ wbX a m n₁ ∧ wbX a m n₁ ≠ 0
          then U m n₁ else 0) :=
        sum_le_sum fun q hq => sum_le_sum fun e he => sum_le_sum fun f hf =>
          sum_le_sum fun m _ => sum_le_sum fun n₁ _ =>
            wb_partII_pt (by linarith) hP a
              (wb_ell_gt hQ hE hF (Finset.mem_filter.mp hq).1 he hf) m n₁
    _ = ∑ m ∈ mRange M, ∑ n₁ ∈ dyadic N, ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
        (if ((q * (e * f) : ℕ) : ℤ) ∣ wbX a m n₁ ∧ wbX a m n₁ ≠ 0 then U m n₁ else 0) :=
        wb_swap3 _ _ _ _ _ _
    _ ≤ ∑ m ∈ mRange M, ∑ n₁ ∈ dyadic N, (N / (Q * E * F) + 1) *
        (if ((m * n₁ : ℕ) : ℤ) = a then (0 : ℝ)
          else ((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 9) := by
        refine sum_le_sum fun m _ => sum_le_sum fun n₁ _ => ?_
        have hU0 : 0 ≤ U m n₁ := by rw [hU]; have := wbD_nonneg a m n₁; positivity
        by_cases hX : ((m * n₁ : ℕ) : ℤ) = a
        · rw [if_pos hX, mul_zero]
          refine le_of_eq (sum_eq_zero fun q _ => sum_eq_zero fun e _ =>
            sum_eq_zero fun f _ => if_neg ?_)
          rintro ⟨_, h2⟩; exact h2 (by unfold wbX; rw [hX, sub_self])
        · rw [if_neg hX]
          have := wb_sum_triple_le (qSetA a Q) (dyadic E) (dyadic F) (wbX a m n₁) hU0
            (fun q e f => if ((q * (e * f) : ℕ) : ℤ) ∣ wbX a m n₁ ∧ wbX a m n₁ ≠ 0
              then U m n₁ else 0) (fun _ _ _ _ _ _ => le_rfl)
          refine this.trans (le_of_eq ?_)
          rw [hU]; unfold wbD wbX; ring
    _ = _ := by simp only [Finset.mul_sum]

/-- **Part II** for `D₂`. -/
theorem wb_partII' {N M Q E F : ℝ} (hN : 1 ≤ N) (hQ : 1 / 2 ≤ Q) (hE : 1 / 2 ≤ E)
    (hF : 1 / 2 ≤ F) (a : ℤ) :
    ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ mRange M,
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
        (if wbA a (q * (e * f)) m n₁ ∧ wbA a (q * (e * f)) m n₂ then wbD a m n₂ ^ 6 else 0) ≤
      (N / (Q * E * F) + 1) * ∑ m ∈ mRange M, ∑ n ∈ dyadic N,
        (if ((m * n : ℕ) : ℤ) = a then (0 : ℝ)
          else ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 9) := by
  refine le_of_eq_of_le ?_ (wb_partII (M := M) hN hQ hE hF a)
  refine sum_congr rfl fun q _ => sum_congr rfl fun e _ => sum_congr rfl fun f _ =>
    sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => ?_
  by_cases h : wbA a (q * (e * f)) m n₁ ∧ wbA a (q * (e * f)) m n₂
  · rw [if_pos ⟨h.2, h.1⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.2, h'.1⟩), if_neg h]

theorem card_mRange_le {M : ℝ} (hM : 0 ≤ M) : ((mRange M).card : ℝ) ≤ 3 * M := by
  unfold mRange
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le (by linarith)

/-- **Part I**. -/
theorem wb_partI {N M Q E F : ℝ} (hN : 1 ≤ N) (hM : 0 ≤ M) (hQ : 1 / 2 ≤ Q)
    (hE : 1 / 2 ≤ E) (hF : 1 / 2 ≤ F) (a : ℤ) {z : ℝ} (hz : 0 < z) (Cl x : ℝ)
    (hh : 0 ≤ N / Real.log x ^ Cl) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ ℓ m n₁ : ℕ, m ∈ mRange M → n₁ ∈ dyadic N → wbA a ℓ m n₁ →
      (n₁.primeFactors.card : ℝ) ≤ W ∧ ((wbX a m n₁).natAbs.primeFactors.card : ℝ) ≤ W) :
    ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ mRange M,
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
        (if wbA a (q * (e * f)) m n₁ ∧ wbA a (q * (e * f)) m n₂ ∧
          wbBad z N Cl x a (q * (e * f)) m n₁ n₂ then (1 : ℝ) else 0) ≤
      (2 * Q) * ((2 * E) * ((2 * F) * ((3 * M) *
        ((N / (Q * E * F) + 1) * ((1 + 2 * (N / Real.log x ^ Cl) / (Q * E * F)) +
          2 * W * (N / (Q * E * F * z) + 1)))))) := by
  set P := Q * E * F with hPdef
  have hP : 0 < P := by positivity
  set B := (N / P + 1) * ((1 + 2 * (N / Real.log x ^ Cl) / P) + 2 * W * (N / (P * z) + 1))
  have hB : 0 ≤ B := by positivity
  have hpt : ∀ q ∈ qSetA a Q, ∀ e ∈ dyadic E, ∀ f ∈ dyadic F, ∀ m ∈ mRange M,
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
        (if wbA a (q * (e * f)) m n₁ ∧ wbA a (q * (e * f)) m n₂ ∧
          wbBad z N Cl x a (q * (e * f)) m n₁ n₂ then (1 : ℝ) else 0) ≤ B := by
    intro q hq e he f hf m hm
    have hgt := wb_ell_gt hQ hE hF (Finset.mem_filter.mp hq).1 he hf
    have hℓ1 : 1 ≤ q * (e * f) := by
      have : (0 : ℝ) < ((q * (e * f) : ℕ) : ℝ) := hP.trans hgt
      exact_mod_cast this
    refine (wb_bad_lm_le (by linarith) a hℓ1 m hz Cl x hh hW0
      (fun n₁ hn₁ hA => hW _ m n₁ hm hn₁ hA)).trans ?_
    have hN0 : 0 ≤ N := by linarith
    have k1 : N / ((q * (e * f) : ℕ) : ℝ) ≤ N / P := div_le_div_of_nonneg_left hN0 hP hgt.le
    have k2 : 2 * (N / Real.log x ^ Cl) / ((q * (e * f) : ℕ) : ℝ) ≤
        2 * (N / Real.log x ^ Cl) / P := div_le_div_of_nonneg_left (by positivity) hP hgt.le
    have k3 : N / (((q * (e * f) : ℕ) : ℝ) * z) ≤ N / (P * z) :=
      div_le_div_of_nonneg_left hN0 (by positivity) (mul_le_mul_of_nonneg_right hgt.le hz.le)
    show _ ≤ (N / P + 1) * ((1 + 2 * (N / Real.log x ^ Cl) / P) + 2 * W * (N / (P * z) + 1))
    have a1 : 0 ≤ N / ((q * (e * f) : ℕ) : ℝ) + 1 := by positivity
    have a2 : 0 ≤ (1 + 2 * (N / Real.log x ^ Cl) / ((q * (e * f) : ℕ) : ℝ)) +
        2 * W * (N / (((q * (e * f) : ℕ) : ℝ) * z) + 1) := by positivity
    apply mul_le_mul (by linarith) _ a2 (by positivity)
    have : 2 * W * (N / (((q * (e * f) : ℕ) : ℝ) * z) + 1) ≤ 2 * W * (N / (P * z) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have cq : ((qSetA a Q).card : ℝ) ≤ 2 * Q :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (card_dyadic_le_two hQ)
  have ce := card_dyadic_le_two hE
  have cf := card_dyadic_le_two hF
  have cm := card_mRange_le hM
  have s4 : ∀ q ∈ qSetA a Q, ∀ e ∈ dyadic E, ∀ f ∈ dyadic F, ∑ m ∈ mRange M,
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
        (if wbA a (q * (e * f)) m n₁ ∧ wbA a (q * (e * f)) m n₂ ∧
          wbBad z N Cl x a (q * (e * f)) m n₁ n₂ then (1 : ℝ) else 0) ≤ (3 * M) * B := by
    intro q hq e he f hf
    refine (Finset.sum_le_card_nsmul _ _ _ (hpt q hq e he f hf)).trans ?_
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right cm hB
  have s3 : ∀ q ∈ qSetA a Q, ∀ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ mRange M,
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
        (if wbA a (q * (e * f)) m n₁ ∧ wbA a (q * (e * f)) m n₂ ∧
          wbBad z N Cl x a (q * (e * f)) m n₁ n₂ then (1 : ℝ) else 0) ≤
        (2 * F) * ((3 * M) * B) := by
    intro q hq e he
    refine (Finset.sum_le_card_nsmul _ _ _ (s4 q hq e he)).trans ?_
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right cf (by positivity)
  have s2 : ∀ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ mRange M,
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
        (if wbA a (q * (e * f)) m n₁ ∧ wbA a (q * (e * f)) m n₂ ∧
          wbBad z N Cl x a (q * (e * f)) m n₁ n₂ then (1 : ℝ) else 0) ≤
        (2 * E) * ((2 * F) * ((3 * M) * B)) := by
    intro q hq
    refine (Finset.sum_le_card_nsmul _ _ _ (s3 q hq)).trans ?_
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right ce (by positivity)
  refine (Finset.sum_le_card_nsmul _ _ _ s2).trans ?_
  rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right cq (by positivity)

-- PLACEHOLDER_WB6

end

end Goldbach1745928.V7.Lichtman
