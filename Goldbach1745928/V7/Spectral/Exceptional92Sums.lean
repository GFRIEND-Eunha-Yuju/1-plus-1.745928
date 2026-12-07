import Goldbach1745928.V7.Spectral.Exceptional92Abs

/-!
# Lemma 9.2: the remainder sums (owner: spec2)

`∑_q g(log(q/Q)) K(1 + X/q) l ≤ e⁴Q K(1 + eX/Q) l` and
`∑_{c∈S} K(1 + X/c) ≤ K(8πe YN/Q + 8e⁵X)`.
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral

lemma card_le_of_lt {s : Finset ℕ} {T : ℝ} (hT : 0 ≤ T) (h : ∀ q ∈ s, 1 ≤ q ∧ (q : ℝ) ≤ T) :
    (s.card : ℝ) ≤ T := by
  have hsub : s ⊆ Icc 1 ⌊T⌋₊ := fun q hq => by
    obtain ⟨h1, h2⟩ := h q hq
    exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at this
  exact (Nat.cast_le.mpr this).trans (Nat.floor_le hT)

lemma sum_ite_const_le (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] {T B : ℝ} (hT : 0 ≤ T)
    (hB : 0 ≤ B) (hc : ∀ q ∈ s, p q → 1 ≤ q ∧ (q : ℝ) ≤ B) :
    ∑ q ∈ s, (if p q then T else 0) ≤ B * T := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hT
  exact card_le_of_lt hB fun q hq => hc q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2

lemma weight_sum_le {g : ℝ → ℝ} (hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (hg0 : ∀ u, g u ≠ 0 → -1 < u ∧ u < 4) {Q : ℝ} (hQ : 0 < Q) (L : ℕ) {K X l : ℝ}
    (hK : 0 ≤ K) (hX : 0 ≤ X) (hl : 0 ≤ l) :
    ∑ q ∈ Icc 1 L, g (Real.log ((q : ℝ) / Q)) * (K * (1 + 1 / (q : ℝ) * X) * l) ≤
      Real.exp 4 * Q * (K * (1 + Real.exp 1 * X / Q) * l) := by
  set T := K * (1 + Real.exp 1 * X / Q) * l
  have hT : 0 ≤ T := by positivity
  have hterm : ∀ q ∈ Icc 1 L, g (Real.log ((q : ℝ) / Q)) * (K * (1 + 1 / (q : ℝ) * X) * l) ≤
      if (q : ℝ) < Real.exp 4 * Q then T else 0 := by
    intro q hq
    have hq1 := (Finset.mem_Icc.mp hq).1
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    by_cases hg : g (Real.log ((q : ℝ) / Q)) = 0
    · rw [hg, zero_mul]; split_ifs <;> simp [hT]
    obtain ⟨l1, l2⟩ := hg0 _ hg
    have hr : (0 : ℝ) < q / Q := by positivity
    rw [Real.log_lt_iff_lt_exp hr, div_lt_iff₀ hQ] at l2
    rw [Real.lt_log_iff_exp_lt hr, lt_div_iff₀ hQ] at l1
    rw [if_pos l2]
    have hinv : 1 / (q : ℝ) * X ≤ Real.exp 1 * X / Q := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ hq0 hQ]
      have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
      have := mul_lt_mul_of_pos_left l1 (Real.exp_pos 1)
      rw [← mul_assoc, he, one_mul] at this
      nlinarith
    have h1 : K * (1 + 1 / (q : ℝ) * X) * l ≤ T := by
      simp only [T]; gcongr
    calc _ ≤ 1 * (K * (1 + 1 / (q : ℝ) * X) * l) :=
          mul_le_mul_of_nonneg_right (hg01 _).2 (by positivity)
      _ ≤ T := by rw [one_mul]; exact h1
  refine (Finset.sum_le_sum hterm).trans ?_
  exact sum_ite_const_le _ _ hT (by positivity) fun q hq hp =>
    ⟨(Finset.mem_Icc.mp hq).1, hp.le⟩

lemma floor_ge_half {N : ℝ} (hN : 1 ≤ N) : N / 2 ≤ (⌊N⌋₊ : ℝ) := by
  have h1 : N < ⌊N⌋₊ + 1 := Nat.lt_floor_add_one N
  have h2 : (1 : ℝ) ≤ ⌊N⌋₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
    have := Nat.floor_pos.mpr hN; omega)
  linarith

lemma S_sum_le {Q Y N : ℝ} (hQ : 0 < Q) (hY : 0 < Y) (hN : 1 ≤ N) {N1 : ℕ}
    (h2 : N1 ≤ ⌊2 * N⌋₊) {K X : ℝ} (hK : 0 ≤ K) (hX : 0 ≤ X) :
    ∑ c ∈ exc92S Q Y N N1, K * (1 + 1 / (c : ℝ) * X) ≤
      K * (8 * Real.pi * Real.exp 1 * Y * N / Q + 8 * Real.exp 5 * X) := by
  have hfl := floor_ge_half hN
  have hN1 : (N1 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))
  have hK0 : (exc92K Y N1 : ℝ) ≤ 4 * Real.pi * Y * N1 := Nat.floor_le (by positivity)
  set T := K * (1 + Real.exp 4 * Q * X / (Real.pi * Y * N))
  have hT : 0 ≤ T := by positivity
  set B := 8 * Real.pi * Real.exp 1 * Y * N / Q
  have hterm : ∀ c ∈ exc92S Q Y N N1, K * (1 + 1 / (c : ℝ) * X) ≤ T := by
    intro c hc
    obtain ⟨hc0, hlo, -⟩ := Finset.mem_filter.mp hc
    have hc1 := (Finset.mem_Icc.mp hc0).1
    have hcpos : (0 : ℝ) < c := by exact_mod_cast hc1
    simp only [T]
    gcongr
    rw [one_div_mul_eq_div, div_le_div_iff₀ hcpos (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hlo
    have : Real.pi * Y * N ≤ 2 * Real.pi * Y * ⌊N⌋₊ := by
      have := mul_le_mul_of_nonneg_left hfl (by positivity : 0 ≤ 2 * Real.pi * Y)
      linarith
    have h3 : Real.pi * Y * N ≤ c * (Real.exp 4 * Q) := by linarith
    linarith [mul_le_mul_of_nonneg_left h3 hX]
  have hcard : ((exc92S Q Y N N1).card : ℝ) ≤ B := by
    refine card_le_of_lt (by positivity) fun c hc => ?_
    obtain ⟨hc0, -, hhi⟩ := Finset.mem_filter.mp hc
    refine ⟨(Finset.mem_Icc.mp hc0).1, hhi.trans ?_⟩
    simp only [B]
    rw [div_le_div_iff_of_pos_right hQ]
    have := mul_le_mul_of_nonneg_left hK0 (Real.exp_pos 1).le
    have h4 := mul_le_mul_of_nonneg_left hN1
      (by positivity : 0 ≤ Real.exp 1 * (4 * Real.pi * Y))
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard hT).trans (le_of_eq ?_)
  have he : Real.exp 5 = Real.exp 1 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
  simp only [B, T, he]
  field_simp

end Goldbach1745928.V7.Spectral
