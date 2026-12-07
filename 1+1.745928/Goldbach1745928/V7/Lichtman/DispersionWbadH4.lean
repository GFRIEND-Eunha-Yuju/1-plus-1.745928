import Goldbach1745928.V7.Lichtman.DispersionWbadH3

/-!
# `LeafWbad`, step 4: sum over `q, e, f, m`

`|kSum ΦWB| ≤ 24 QEFM T⁴ (N/P+1)(Ω(N/(Pz)+1) + 2w/P + 1) + (N/P+1)/T ∑_{m,n} τ(mn-a)⁹`,
`P = QEF`, `w = N/(log x)^Cl`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem wbH_dyadic_gt {Q : ℝ} (hQ : 0 ≤ Q) {n : ℕ} (hn : n ∈ dyadic Q) : Q < n ∧ 1 ≤ n := by
  have := ((mem_dyadic hQ).mp hn).1
  refine ⟨this, ?_⟩
  have : (0 : ℝ) < n := lt_of_le_of_lt hQ this
  exact_mod_cast this

theorem wbH_I_le (a : ℤ) (ℓ m n : ℕ) :
    wbAI a ℓ m n ≤ if (ℓ : ℤ) ∣ wbX a m n ∧ wbX a m n ≠ 0 then 1 else 0 := by
  unfold wbAI wbA
  by_cases h1 : (ℓ : ℤ) ∣ wbX a m n ∧ wbX a m n ≠ 0 ∧ ℓ.Coprime a.natAbs
  · rw [if_pos h1, if_pos ⟨h1.1, h1.2.1⟩]
  · rw [if_neg h1]; split_ifs <;> norm_num

theorem wbH_total {x : ℝ} {a : ℤ} {α β γ : ℕ → ℝ} {c c' : ℕ → ℕ → ℝ}
    (hco : CoreCoeffs x a α β γ c c') {N M Q E F S R Cl T Ω : ℝ}
    (hN : 0 ≤ N) (hM : 0 ≤ M) (hQ : 1 / 2 ≤ Q) (hE : 1 / 2 ≤ E) (hF : 1 / 2 ≤ F)
    (hz : 0 < z0 x) (hw : 0 ≤ N / Real.log x ^ Cl) (hT : 1 ≤ T) (hΩ0 : 0 ≤ Ω)
    (hΩ : ∀ m ∈ mRange M, ∀ n ∈ dyadic N, wbX a m n ≠ 0 →
      ((wbX a m n).natAbs.primeFactors.card : ℝ) + (n.primeFactors.card : ℝ) ≤ Ω) :
    |kSum α c c' a N M Q E F S R (ΦWB a N Cl x)| ≤
      24 * (Q * E * F * M) * (T ^ 4 * ((N / (Q * E * F) + 1) *
        (Ω * (N / (Q * E * F * z0 x) + 1) + (2 * (N / Real.log x ^ Cl) / (Q * E * F) + 1)))) +
      (N / (Q * E * F) + 1) / T *
        ∑ m ∈ mRange M, ∑ n ∈ dyadic N, wbD a m n ^ 9 := by
  set P := Q * E * F with hP
  have hP0 : 0 < P := by rw [hP]; have : (0:ℝ) < Q := by linarith
                         have : (0:ℝ) < E := by linarith
                         have : (0:ℝ) < F := by linarith
                         positivity
  have hT0 : 0 < T := by linarith
  set W₁ := T ^ 4 * ((N / P + 1) *
        (Ω * (N / (P * z0 x) + 1) + (2 * (N / Real.log x ^ Cl) / P + 1))) with hW₁
  set G : ℕ → ℕ → ℝ := fun ℓ m => ∑ n ∈ dyadic N, wbAI a ℓ m n * wbD a m n ^ 6 with hG
  have hD0 := wbD_nonneg a
  have hAI0 : ∀ ℓ m n, 0 ≤ wbAI a ℓ m n := fun ℓ m n => by unfold wbAI; split_ifs <;> norm_num
  have hG0 : ∀ ℓ m, 0 ≤ G ℓ m := fun ℓ m =>
    sum_nonneg fun n _ => mul_nonneg (hAI0 _ _ _) (pow_nonneg (hD0 _ _) _)
  have hstep : ∀ q ∈ qSetA a Q, ∀ e ∈ dyadic E, ∀ f ∈ dyadic F, ∀ m ∈ mRange M,
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, wbG (z0 x) N Cl x a (q * (e * f)) m n₁ n₂ ≤
        W₁ + (N / P + 1) / T * G (q * (e * f)) m := by
    intro q hq e he f hf m hm
    obtain ⟨hq1, hq2⟩ := wbH_dyadic_gt (by linarith) (mem_filter.mp hq).1
    obtain ⟨he1, he2⟩ := wbH_dyadic_gt (by linarith) he
    obtain ⟨hf1, hf2⟩ := wbH_dyadic_gt (by linarith) hf
    have hℓ : 1 ≤ q * (e * f) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hPℓ : P ≤ ((q * (e * f) : ℕ) : ℝ) := by
      push_cast; rw [hP, mul_assoc]
      have : (0:ℝ) ≤ E * F := by nlinarith
      apply mul_le_mul hq1.le _ this (by linarith)
      exact mul_le_mul he1.le hf1.le (by linarith) (by linarith)
    have h := wbH_lm_le (Ω := Ω) hN hz hw hT hℓ hΩ0 (fun n hn hA => hΩ m hm n hn hA.2.1)
    refine h.trans ?_
    have hNl : N / ((q * (e * f) : ℕ) : ℝ) ≤ N / P := div_le_div_of_nonneg_left hN hP0 hPℓ
    have hNlz : N / (((q * (e * f) : ℕ) : ℝ) * z0 x) ≤ N / (P * z0 x) :=
      div_le_div_of_nonneg_left hN (by positivity) (mul_le_mul_of_nonneg_right hPℓ hz.le)
    have hwl : 2 * (N / Real.log x ^ Cl) / ((q * (e * f) : ℕ) : ℝ) ≤
        2 * (N / Real.log x ^ Cl) / P := div_le_div_of_nonneg_left (by positivity) hP0 hPℓ
    have hl0 : (0 : ℝ) ≤ N / ((q * (e * f) : ℕ) : ℝ) := by positivity
    apply add_le_add
    · rw [hW₁]; gcongr
    · apply mul_le_mul_of_nonneg_right _ (hG0 _ _)
      gcongr
  have hcQ : ((qSetA a Q).card : ℝ) ≤ 2 * Q :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (card_dyadic_le_two hQ)
  have hcE := card_dyadic_le_two hE
  have hcF := card_dyadic_le_two hF
  have hcM : ((mRange M).card : ℝ) ≤ 3 * M := by
    unfold mRange; rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by linarith)
  have hW0 : 0 ≤ W₁ := by rw [hW₁]; positivity
  have hsecond : ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ mRange M,
      G (q * (e * f)) m ≤ ∑ m ∈ mRange M, ∑ n ∈ dyadic N, wbD a m n ^ 9 := by
    simp only [hG]
    simp only [Finset.sum_comm (s := dyadic F) (t := mRange M),
      Finset.sum_comm (s := dyadic E) (t := mRange M),
      Finset.sum_comm (s := qSetA a Q) (t := mRange M),
      Finset.sum_comm (s := dyadic F) (t := dyadic N),
      Finset.sum_comm (s := dyadic E) (t := dyadic N),
      Finset.sum_comm (s := qSetA a Q) (t := dyadic N)]
    refine sum_le_sum fun m _ => sum_le_sum fun n _ => ?_
    have := wb_sum_triple_le (qSetA a Q) (dyadic E) (dyadic F) (wbX a m n)
      (pow_nonneg (hD0 m n) 6) (fun q e f => wbAI a (q * (e * f)) m n * wbD a m n ^ 6)
      (fun q _ e _ f _ => by
        have h := wbH_I_le a (q * (e * f)) m n
        split_ifs at h ⊢ with hh
        · have := pow_nonneg (hD0 m n) 6; nlinarith
        · have := hAI0 (q * (e * f)) m n
          have : wbAI a (q * (e * f)) m n = 0 := by linarith
          rw [this, zero_mul])
    refine this.trans (le_of_eq ?_)
    unfold wbD; ring
  calc _ ≤ ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ mRange M,
        ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, wbG (z0 x) N Cl x a (q * (e * f)) m n₁ n₂ :=
        wbH_kSum_le hco N M Q E F S R Cl
    _ ≤ ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ mRange M,
        (W₁ + (N / P + 1) / T * G (q * (e * f)) m) :=
        sum_le_sum fun q hq => sum_le_sum fun e he => sum_le_sum fun f hf =>
          sum_le_sum fun m hm => hstep q hq e he f hf m hm
    _ = ((qSetA a Q).card * ((dyadic E).card * ((dyadic F).card * ((mRange M).card * W₁)))) +
        (N / P + 1) / T * ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ mRange M,
          G (q * (e * f)) m := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
    _ ≤ (2 * Q) * ((2 * E) * ((2 * F) * ((3 * M) * W₁))) +
        (N / P + 1) / T * ∑ m ∈ mRange M, ∑ n ∈ dyadic N, wbD a m n ^ 9 := by
        gcongr
    _ = _ := by rw [hW₁]; ring

-- PLACEHOLDER_H4
end

end Goldbach1745928.V7.Lichtman
