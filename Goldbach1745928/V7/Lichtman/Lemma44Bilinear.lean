import Goldbach1745928.V7.Lichtman.SmoothModuliRecip

/-!
# Lemma 4.4, specialized to the bilinear discrepancy of Proposition 5.2

In the proof of Proposition 5.2 (Lichtman §5) Lemma 4.4 is only applied to
`∑_{q₁,q₂,q₃} w · Δ(q₁q₂q₃)` restricted to triples where `sm(q₂;z₀) > y₀` or `sm(q₃;z₀) > y₀`.
For this case the general Lemma 4.4 (which needs a Shiu-type bound for `τ^B` in progressions)
is not needed: the trivial bound `|Δ(q)| ≤ 8NM/φ(q) + 2N` per modulus, Rankin's trick
(`smoothModuliRecip`) and `N Q₁ Q₂ Q₃ ≤ x^{1-ε}` suffice.  Main result:
`lichtmanLemma44_bilinear`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- Numbers in `(A, B]` in one residue class mod `q`, rational form. -/
theorem card_Ioc_filter_modEq_le_rat (A B q v : ℕ) (hq : 0 < q) (hAB : A ≤ B) :
    (((Finset.Ioc A B).filter (fun m => m ≡ v [MOD q])).card : ℚ) ≤
      ((B : ℚ) - A) / q + 1 := by
  have h := Nat.Ioc_filter_modEq_card A B hq v
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hBA : (0 : ℚ) ≤ (B : ℚ) - A := by
    have : (A : ℚ) ≤ B := by exact_mod_cast hAB
    linarith
  have hd : (0 : ℚ) ≤ ((B : ℚ) - A) / q := div_nonneg hBA hq'.le
  have hcast : (((Finset.Ioc A B).filter (fun m => m ≡ v [MOD q])).card : ℚ) =
      ((max (⌊((B : ℚ) - v) / q⌋ - ⌊((A : ℚ) - v) / q⌋) 0 : ℤ) : ℚ) := by
    rw [← h]; norm_cast
  rw [hcast]
  rcases le_total (⌊((B : ℚ) - v) / q⌋ - ⌊((A : ℚ) - v) / q⌋) 0 with h0 | h0
  · rw [max_eq_right h0]; push_cast; linarith
  · rw [max_eq_left h0]
    push_cast
    have h1 := Int.floor_le (((B : ℚ) - v) / q)
    have h2 := Int.lt_floor_add_one (((A : ℚ) - v) / q)
    have e : ((B : ℚ) - v) / q - ((A : ℚ) - v) / q = ((B : ℚ) - A) / q := by
      field_simp; ring
    linarith

/-- Numbers in `(A, B]` in one residue class mod `q`: at most `(B - A)/q + 1`. -/
theorem card_Ioc_filter_modEq_le (A B q v : ℕ) (hq : 0 < q) (hAB : A ≤ B) :
    (((Finset.Ioc A B).filter (fun m => m ≡ v [MOD q])).card : ℝ) ≤
      ((B : ℝ) - A) / q + 1 := by
  have := card_Ioc_filter_modEq_le_rat A B q v hq hAB
  have h2 : ((((Finset.Ioc A B).filter (fun m => m ≡ v [MOD q])).card : ℚ) : ℝ) ≤
      ((((B : ℚ) - A) / q + 1 : ℚ) : ℝ) := by exact_mod_cast this
  push_cast at h2
  exact h2

/-- `#(dyadic N) ≤ N + 1`. -/
theorem card_dyadic_le {N : ℝ} (hN : 0 ≤ N) : ((dyadic N).card : ℝ) ≤ N + 1 := by
  unfold dyadic
  rw [Nat.card_Ioc]
  have h1 : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
  have h2 : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
  rcases le_total ⌊N⌋₊ ⌊2 * N⌋₊ with h | h
  · rw [Nat.cast_sub h]; linarith
  · rw [Nat.sub_eq_zero_of_le h]; push_cast; linarith

theorem isUnit_intCast_of_coprime {q : ℕ} {a : ℤ} (h : q.Coprime a.natAbs) :
    IsUnit (a : ZMod q) := by
  have hu : IsUnit ((a.natAbs : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr h.symm
  rcases Int.natAbs_eq a with e | e
  · rw [e, Int.cast_natCast]; exact hu
  · rw [e, Int.cast_neg, Int.cast_natCast]; exact hu.neg

/-- For `(q, a) = 1`, `#{m ∼ M : nm ≡ a (q)} ≤ M/q + 2`. -/
theorem card_dyadic_mul_modEq_le {M : ℝ} (hM : 0 ≤ M) {q : ℕ} (hq : 0 < q) {a : ℤ}
    (ha : q.Coprime a.natAbs) (n : ℕ) :
    (((dyadic M).filter (fun m => ((n * m : ℕ) : ℤ) ≡ a [ZMOD (q : ℤ)])).card : ℝ) ≤
      M / q + 2 := by
  have : NeZero q := ⟨hq.ne'⟩
  set v : ℕ := ((a : ZMod q) * (n : ZMod q)⁻¹).val
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  by_cases hn : IsUnit (n : ZMod q)
  · have hsub : (dyadic M).filter (fun m => ((n * m : ℕ) : ℤ) ≡ a [ZMOD (q : ℤ)]) ⊆
        (dyadic M).filter (fun m => m ≡ v [MOD q]) := by
      intro m hm
      rw [Finset.mem_filter] at hm ⊢
      refine ⟨hm.1, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff]
      have h1 := (ZMod.intCast_eq_intCast_iff _ _ q).mpr hm.2
      push_cast at h1
      simp only [v, ZMod.natCast_val, ZMod.cast_id', id]
      rw [← h1, mul_comm (n : ZMod q), mul_assoc, ZMod.mul_inv_of_unit _ hn, mul_one]
    refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
    unfold dyadic
    rcases le_total ⌊M⌋₊ ⌊2 * M⌋₊ with h | h
    · refine (card_Ioc_filter_modEq_le _ _ q v hq h).trans ?_
      have h1 : (⌊2 * M⌋₊ : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
      have h2 : M < (⌊M⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one M
      have h3 : ((⌊2 * M⌋₊ : ℝ) - ⌊M⌋₊) / q ≤ (M + 1) / q :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h4 : (M + 1) / q ≤ M / q + 1 := by
        rw [add_div]; gcongr; rw [div_le_one (by positivity)]; exact hq1
      linarith
    · rw [Finset.Ioc_eq_empty (by omega)]
      simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      positivity
  · have hempty : (dyadic M).filter (fun m => ((n * m : ℕ) : ℤ) ≡ a [ZMOD (q : ℤ)]) = ∅ := by
      by_contra hne
      obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      rw [Finset.mem_filter] at hm
      have h1 := (ZMod.intCast_eq_intCast_iff _ _ q).mpr hm.2
      push_cast at h1
      have hu := isUnit_intCast_of_coprime ha
      rw [← h1] at hu
      exact hn (isUnit_of_mul_isUnit_left hu)
    rw [hempty]; simp only [Finset.card_empty, Nat.cast_zero]; positivity

/-- Trivial bound `|Δ(q)| ≤ 6NM/φ(q) + 4N` for `(q,a) = 1` and 1-bounded `α, β`. -/
theorem norm_lichtmanDelta_le {N M : ℝ} (hN : 1 ≤ N) (hM : 1 ≤ M) {q : ℕ} (hq : 0 < q)
    {a : ℤ} (ha : q.Coprime a.natAbs) (α β : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1)
    (hβ : ∀ m, ‖β m‖ ≤ 1) :
    ‖lichtmanDelta α β N M a q‖ ≤ 6 * N * M / q.totient + 4 * N := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  unfold lichtmanDelta
  have key : ∀ n ∈ dyadic N, ‖∑ m ∈ dyadic M, α n * β m *
      ((if ((n * m : ℕ) : ℤ) ≡ a [ZMOD (q : ℤ)] then 1 else 0) -
        (if (n * m).Coprime q then 1 else 0) / (q.totient : ℂ))‖ ≤
      (M / q + 2) + 2 * M / q.totient := by
    intro n _
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ m ∈ dyadic M, ‖α n * β m *
        ((if ((n * m : ℕ) : ℤ) ≡ a [ZMOD (q : ℤ)] then 1 else 0) -
          (if (n * m).Coprime q then 1 else 0) / (q.totient : ℂ))‖ ≤
        (if ((n * m : ℕ) : ℤ) ≡ a [ZMOD (q : ℤ)] then 1 else 0 : ℝ) + 1 / q.totient := by
      intro m _
      rw [norm_mul, norm_mul]
      have hw := norm_indicator_sub_le (((n * m : ℕ) : ℤ) ≡ a [ZMOD (q : ℤ)])
        ((n * m).Coprime q) hφ
      have e : ((q.totient : ℝ) : ℂ) = (q.totient : ℂ) := by norm_cast
      rw [e] at hw
      have h1 : ‖α n‖ * ‖β m‖ ≤ 1 := by
        nlinarith [hα n, hβ m, norm_nonneg (α n), norm_nonneg (β m)]
      have h0 : 0 ≤ (if ((n * m : ℕ) : ℤ) ≡ a [ZMOD (q : ℤ)] then 1 else 0 : ℝ) +
          1 / q.totient := by positivity
      calc ‖α n‖ * ‖β m‖ * _ ≤ 1 * _ := mul_le_mul h1 hw (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc := card_dyadic_mul_modEq_le (by linarith : (0 : ℝ) ≤ M) hq ha n
    have hd := card_dyadic_le (by linarith : (0 : ℝ) ≤ M)
    have : ((dyadic M).card : ℝ) * (1 / q.totient) ≤ 2 * M / q.totient := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hφ.le
    linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum key).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hd := card_dyadic_le (by linarith : (0 : ℝ) ≤ N)
  have hqM : M / q ≤ M / q.totient := div_le_div_of_nonneg_left (by linarith) hφ hφq
  have hpos : 0 ≤ M / q + 2 + 2 * M / q.totient := by positivity
  calc ((dyadic N).card : ℝ) * (M / q + 2 + 2 * M / q.totient)
      ≤ (2 * N) * (M / q + 2 + 2 * M / q.totient) :=
        mul_le_mul_of_nonneg_right (by linarith) hpos
    _ ≤ (2 * N) * (3 * M / q.totient + 2) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        have : 3 * M / q.totient = M / q.totient + 2 * M / q.totient := by ring
        linarith
    _ = 6 * N * M / q.totient + 4 * N := by ring

theorem sum_dyadic_inv_totient_le {Q x : ℝ} (hQ : 1 ≤ Q) (hQx : Q ≤ x)
    (hL : 2 ≤ Real.log x) :
    ∑ q ∈ dyadic Q, (1 : ℝ) / q.totient ≤ (2 * Real.log x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hsub : dyadic Q ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := by
    intro q hq
    rw [mem_dyadic (by linarith)] at hq
    rw [Finset.mem_Icc]
    refine ⟨?_, Nat.le_floor hq.2⟩
    have : (0 : ℝ) < q := by linarith [hq.1]
    exact_mod_cast this
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  have h1 := AnalyticNumberTheory.LargeSieve.sum_inv_totient_le_harmonic_sq ⌊2 * Q⌋₊
  simp only [← one_div] at h1
  refine h1.trans ?_
  have h2Q : (2 : ℝ) ≤ ⌊2 * Q⌋₊ := by
    have : (2 : ℕ) ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast this
  have hH : AnalyticNumberTheory.LargeSieve.conductorHarmonicFactor ⌊2 * Q⌋₊ ≤
      2 * Real.log x := by
    refine (AnalyticNumberTheory.LargeSieve.conductorHarmonicFactor_le _).trans ?_
    have h1 : Real.log ⌊2 * Q⌋₊ ≤ Real.log (2 * x) :=
      Real.log_le_log (by linarith) ((Nat.floor_le (by linarith)).trans (by linarith))
    rw [Real.log_mul (by norm_num) hx0.ne'] at h1
    have := Real.log_two_lt_d9
    linarith
  exact pow_le_pow_left₀ (AnalyticNumberTheory.LargeSieve.conductorHarmonicFactor_nonneg _) hH 2

theorem triple_sum_mul (I J K : Finset ℕ) (f g h : ℕ → ℝ) :
    ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, f i * g j * h k =
      (∑ i ∈ I, f i) * (∑ j ∈ J, g j) * (∑ k ∈ K, h k) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]

theorem triple_sum_affine (I J K : Finset ℕ) (c d : ℝ) (f₁ f₂ f₃ g₁ g₂ g₃ : ℕ → ℝ) :
    ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, (c * (f₁ i * f₂ j * f₃ k + g₁ i * g₂ j * g₃ k) + d) =
      c * ((∑ i ∈ I, f₁ i) * (∑ j ∈ J, f₂ j) * (∑ k ∈ K, f₃ k) +
        (∑ i ∈ I, g₁ i) * (∑ j ∈ J, g₂ j) * (∑ k ∈ K, g₃ k)) +
      d * ((I.card : ℝ) * J.card * K.card) := by
  rw [← triple_sum_mul, ← triple_sum_mul]
  have hd : d * ((I.card : ℝ) * J.card * K.card) = ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, d := by
    simp only [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hd, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem inv_totient_mul3_le (q₁ q₂ q₃ : ℕ) (h1 : 0 < q₁) (h2 : 0 < q₂) (h3 : 0 < q₃) :
    (1 : ℝ) / (q₁ * q₂ * q₃).totient ≤
      (1 / q₁.totient) * (1 / q₂.totient) * (1 / q₃.totient) := by
  have p1 : (0 : ℝ) < q₁.totient := by exact_mod_cast Nat.totient_pos.mpr h1
  have p2 : (0 : ℝ) < q₂.totient := by exact_mod_cast Nat.totient_pos.mpr h2
  have p3 : (0 : ℝ) < q₃.totient := by exact_mod_cast Nat.totient_pos.mpr h3
  have hle : q₁.totient * q₂.totient * q₃.totient ≤ (q₁ * q₂ * q₃).totient :=
    (Nat.mul_le_mul_right _ (Nat.totient_super_multiplicative q₁ q₂)).trans
      (Nat.totient_super_multiplicative _ _)
  have hle' : (q₁.totient : ℝ) * q₂.totient * q₃.totient ≤ (q₁ * q₂ * q₃).totient := by
    exact_mod_cast hle
  rw [div_mul_div_comm, div_mul_div_comm, one_mul, one_mul]
  exact one_div_le_one_div_of_le (by positivity) hle'

/-- `q` has `z₀`-smooth part `> y₀ = x^{1/log log x}`. -/
def LargeSmoothPart (x : ℝ) (q : ℕ) : Prop :=
  x ^ (1 / Real.log (Real.log x)) < (smoothPart q (z0 x) : ℝ)

/-- Pointwise bound for one triple. -/
theorem triple_term_le {N M : ℝ} (hN : 1 ≤ N) (hM : 1 ≤ M) {a : ℤ} (α β : ℕ → ℂ)
    (hα : ∀ n, ‖α n‖ ≤ 1) (hβ : ∀ m, ‖β m‖ ≤ 1) (w : ℂ) (hw : ‖w‖ ≤ 1)
    {q₁ q₂ q₃ : ℕ} (h1 : 0 < q₁) (h2 : 0 < q₂) (h3 : 0 < q₃)
    (hcop : w ≠ 0 → (q₁ * q₂ * q₃).Coprime a.natAbs) (P R : Prop) [Decidable P]
    [Decidable R] :
    (if P ∨ R then ‖w * lichtmanDelta α β N M a (q₁ * q₂ * q₃)‖ else 0) ≤
      6 * N * M * ((1 / q₁.totient) * ((if P then 1 else 0) * (1 / q₂.totient)) *
          (1 / q₃.totient) +
        (1 / q₁.totient) * (1 / q₂.totient) * ((if R then 1 else 0) * (1 / q₃.totient))) +
      8 * N := by
  have hg : ∀ q : ℕ, (0 : ℝ) ≤ 1 / q.totient := fun q => by positivity
  have hrhs : 0 ≤ 6 * N * M * ((1 / q₁.totient) * ((if P then 1 else 0) * (1 / q₂.totient)) *
          (1 / q₃.totient) +
        (1 / q₁.totient) * (1 / q₂.totient) * ((if R then 1 else 0) * (1 / q₃.totient))) +
      8 * N := by
    have : (0 : ℝ) ≤ (if P then 1 else 0) := by split_ifs <;> norm_num
    have : (0 : ℝ) ≤ (if R then 1 else 0) := by split_ifs <;> norm_num
    have := hg q₁; have := hg q₂; have := hg q₃
    positivity
  by_cases hPR : P ∨ R
  swap
  · rw [if_neg hPR]; exact hrhs
  rw [if_pos hPR]
  by_cases hw0 : w = 0
  · rw [hw0, zero_mul, norm_zero]; exact hrhs
  have hq : 0 < q₁ * q₂ * q₃ := by positivity
  have hD := norm_lichtmanDelta_le hN hM hq (hcop hw0) α β hα hβ
  have hφ := inv_totient_mul3_le q₁ q₂ q₃ h1 h2 h3
  rw [norm_mul]
  have hD0 : 0 ≤ 6 * N * M / (q₁ * q₂ * q₃).totient + 4 * N := by positivity
  have step : ‖w‖ * ‖lichtmanDelta α β N M a (q₁ * q₂ * q₃)‖ ≤
      6 * N * M * ((1 / q₁.totient) * (1 / q₂.totient) * (1 / q₃.totient)) + 4 * N := by
    calc _ ≤ 1 * (6 * N * M / (q₁ * q₂ * q₃).totient + 4 * N) :=
          mul_le_mul hw hD (norm_nonneg _) zero_le_one
      _ ≤ _ := by
        rw [one_mul]
        have : 0 ≤ 6 * N * M := by positivity
        have e : 6 * N * M / ((q₁ * q₂ * q₃).totient : ℝ) =
            6 * N * M * (1 / ((q₁ * q₂ * q₃).totient : ℝ)) := by ring
        rw [e]
        linarith [mul_le_mul_of_nonneg_left hφ this]
  have g1 := hg q₁; have g2 := hg q₂; have g3 := hg q₃
  have hNM : 0 ≤ 6 * N * M := by positivity
  rcases hPR with hP | hR
  · rw [if_pos hP]
    have : 0 ≤ (1 / (q₁.totient : ℝ)) * (1 / q₂.totient) *
        ((if R then 1 else 0) * (1 / q₃.totient)) := by
      have : (0 : ℝ) ≤ (if R then 1 else 0) := by split_ifs <;> norm_num
      positivity
    nlinarith [mul_nonneg hNM this]
  · rw [if_pos hR]
    have : 0 ≤ (1 / (q₁.totient : ℝ)) * ((if P then 1 else 0) * (1 / q₂.totient)) *
        (1 / q₃.totient) := by
      have : (0 : ℝ) ≤ (if P then 1 else 0) := by split_ifs <;> norm_num
      positivity
    nlinarith [mul_nonneg hNM this]

theorem eventually_logpow_le_rpow {A ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ A ≤ x ^ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop A hε).bound (c := 1) one_pos
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx
  exact hx

/-- **Lemma 4.4 in the form used in the proof of Proposition 5.2.**  Triples `(q₁,q₂,q₃)`
with `sm(q₂;z₀) > y₀` or `sm(q₃;z₀) > y₀` contribute `≪_A x (log x)^{-A}` to
`∑ w_{q₁q₂q₃} Δ(q₁q₂q₃)`, provided `NM ≤ c₀x` and `N Q₁ Q₂ Q₃ ≤ x^{1-ε}` (in Prop 5.2,
`N Q₁ Q₂ Q₃ < x^{1-9ε}` follows from `Q₁ < N x^{-ε}` and `N² Q₂ Q₃² < x^{1-8ε}`).
`w` is 1-bounded and supported on `(q₁q₂q₃, a) = 1`. -/
theorem lichtmanLemma44_bilinear :
    ∀ ε : ℝ, 0 < ε → ∀ c₀ : ℝ, 1 ≤ c₀ → ∀ A : ℝ, 0 < A →
    ∃ K X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
    ∀ N M Q₁ Q₂ Q₃ : ℝ, 1 ≤ N → 1 ≤ M → 1 ≤ Q₁ → 1 ≤ Q₂ → 1 ≤ Q₃ →
      N * M ≤ c₀ * x → N * (Q₁ * Q₂ * Q₃) ≤ x ^ (1 - ε) →
    ∀ a : ℤ, ∀ α β : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) → (∀ m, ‖β m‖ ≤ 1) →
    ∀ w : ℕ → ℕ → ℕ → ℂ, (∀ q₁ q₂ q₃, ‖w q₁ q₂ q₃‖ ≤ 1) →
      (∀ q₁ q₂ q₃, w q₁ q₂ q₃ ≠ 0 → (q₁ * q₂ * q₃).Coprime a.natAbs) →
      ∑ q₁ ∈ dyadic Q₁, ∑ q₂ ∈ dyadic Q₂, ∑ q₃ ∈ dyadic Q₃,
        (if LargeSmoothPart x q₂ ∨ LargeSmoothPart x q₃ then
          ‖w q₁ q₂ q₃ * lichtmanDelta α β N M a (q₁ * q₂ * q₃)‖ else 0) ≤
        K * x / Real.log x ^ A := by
  intro ε hε c₀ hc₀ A hA
  obtain ⟨K₁, X₁, hR⟩ := smoothModuliRecip (A + 4) (by linarith)
  have hev : ∀ᶠ x : ℝ in Filter.atTop, X₁ ≤ x ∧ 2 ≤ Real.log x ∧
      Real.log x ^ A ≤ x ^ ε ∧ 1 ≤ x :=
    (Filter.eventually_ge_atTop X₁).and
      ((Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 2)).and
        ((eventually_logpow_le_rpow hε).and (Filter.eventually_ge_atTop 1)))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨192 * c₀ * K₁ + 64, X₀, ?_⟩
  intro x hx N M Q₁ Q₂ Q₃ hN hM hQ₁ hQ₂ hQ₃ hNM hNQ a α β hα hβ w hw hwc
  obtain ⟨hxX, hL2, hLε, hx1⟩ := hX₀ x hx
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  have hxe : x ^ (1 - ε) ≤ x := by
    calc x ^ (1 - ε) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have hQQ : Q₁ * Q₂ * Q₃ ≤ x := by
    have : Q₁ * Q₂ * Q₃ ≤ N * (Q₁ * Q₂ * Q₃) := le_mul_of_one_le_left (by positivity) hN
    linarith
  have hQ₁x : Q₁ ≤ x := by nlinarith [mul_le_mul_of_nonneg_left hQ₂ (by linarith : 0 ≤ Q₁),
    mul_le_mul_of_nonneg_left hQ₃ (by positivity : 0 ≤ Q₁ * Q₂)]
  have hQ₂x : Q₂ ≤ x := by nlinarith [mul_le_mul_of_nonneg_left hQ₁ (by linarith : 0 ≤ Q₂),
    mul_le_mul_of_nonneg_left hQ₃ (by positivity : 0 ≤ Q₁ * Q₂)]
  have hQ₃x : Q₃ ≤ x := by nlinarith [mul_le_mul_of_nonneg_left hQ₁ (by linarith : 0 ≤ Q₂),
    mul_le_mul_of_nonneg_left hQ₃ (by positivity : 0 ≤ Q₁ * Q₂),
    mul_le_mul_of_nonneg_left (mul_le_mul hQ₁ hQ₂ zero_le_one (by linarith)) (by linarith : 0 ≤ Q₃)]
  have hpos : ∀ {Q : ℝ}, 1 ≤ Q → ∀ q ∈ dyadic Q, 0 < q := by
    intro Q hQ q hq
    rw [mem_dyadic (by linarith)] at hq
    have : (0 : ℝ) < q := by linarith [hq.1]
    exact_mod_cast this
  set g : ℕ → ℝ := fun q => 1 / (q.totient : ℝ)
  set b : ℕ → ℝ := fun q => (if LargeSmoothPart x q then 1 else 0) * g q
  have hg0 : ∀ q, 0 ≤ g q := fun q => by positivity
  have hb0 : ∀ q, 0 ≤ b q := fun q => by
    have : (0 : ℝ) ≤ (if LargeSmoothPart x q then 1 else 0) := by split_ifs <;> norm_num
    exact mul_nonneg this (hg0 q)
  -- termwise
  have hterm : ∀ q₁ ∈ dyadic Q₁, ∀ q₂ ∈ dyadic Q₂, ∀ q₃ ∈ dyadic Q₃,
      (if LargeSmoothPart x q₂ ∨ LargeSmoothPart x q₃ then
          ‖w q₁ q₂ q₃ * lichtmanDelta α β N M a (q₁ * q₂ * q₃)‖ else 0) ≤
        6 * N * M * (g q₁ * b q₂ * g q₃ + g q₁ * g q₂ * b q₃) + 8 * N := by
    intro q₁ h1 q₂ h2 q₃ h3
    exact triple_term_le hN hM α β hα hβ (w q₁ q₂ q₃) (hw q₁ q₂ q₃) (hpos hQ₁ q₁ h1)
      (hpos hQ₂ q₂ h2) (hpos hQ₃ q₃ h3) (hwc q₁ q₂ q₃) _ _
  have hsum : ∑ q₁ ∈ dyadic Q₁, ∑ q₂ ∈ dyadic Q₂, ∑ q₃ ∈ dyadic Q₃,
      (6 * N * M * (g q₁ * b q₂ * g q₃ + g q₁ * g q₂ * b q₃) + 8 * N) =
      6 * N * M * ((∑ q ∈ dyadic Q₁, g q) * (∑ q ∈ dyadic Q₂, b q) * (∑ q ∈ dyadic Q₃, g q) +
        (∑ q ∈ dyadic Q₁, g q) * (∑ q ∈ dyadic Q₂, g q) * (∑ q ∈ dyadic Q₃, b q)) +
      8 * N * (((dyadic Q₁).card : ℝ) * (dyadic Q₂).card * (dyadic Q₃).card) := by
    exact triple_sum_affine _ _ _ _ _ _ _ _ _ _ _
  have hle1 : ∑ q₁ ∈ dyadic Q₁, ∑ q₂ ∈ dyadic Q₂, ∑ q₃ ∈ dyadic Q₃,
      (if LargeSmoothPart x q₂ ∨ LargeSmoothPart x q₃ then
          ‖w q₁ q₂ q₃ * lichtmanDelta α β N M a (q₁ * q₂ * q₃)‖ else 0) ≤ _ :=
    Finset.sum_le_sum (fun q₁ h1 => Finset.sum_le_sum (fun q₂ h2 =>
      Finset.sum_le_sum (fun q₃ h3 => hterm q₁ h1 q₂ h2 q₃ h3)))
  rw [hsum] at hle1
  refine hle1.trans ?_
  -- the factors
  have hb_eq : ∀ Q : ℝ, ∑ q ∈ dyadic Q, b q =
      ∑ q ∈ (dyadic Q).filter (fun q => x ^ (1 / Real.log (Real.log x)) <
        (smoothPart q (z0 x) : ℝ)), (1 : ℝ) / q.totient := by
    intro Q
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [b, g]
    by_cases h : LargeSmoothPart x q
    · have h' : x ^ (1 / Real.log (Real.log x)) < (smoothPart q (z0 x) : ℝ) := h
      rw [if_pos h, if_pos h', one_mul]
    · have h' : ¬ x ^ (1 / Real.log (Real.log x)) < (smoothPart q (z0 x) : ℝ) := h
      rw [if_neg h, if_neg h', zero_mul]
  have hB : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x → ∑ q ∈ dyadic Q, b q ≤ K₁ / L ^ (A + 4) := by
    intro Q hQ hQx
    rw [hb_eq]
    exact hR x hxX Q hQ hQx
  have hG : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x → ∑ q ∈ dyadic Q, g q ≤ (2 * L) ^ 2 :=
    fun Q hQ hQx => sum_dyadic_inv_totient_le hQ hQx hL2
  set R := K₁ / L ^ (A + 4) with hRdef
  have hB2 := hB Q₂ hQ₂ hQ₂x
  have hB3 := hB Q₃ hQ₃ hQ₃x
  have hG1 := hG Q₁ hQ₁ hQ₁x
  have hG2 := hG Q₂ hQ₂ hQ₂x
  have hG3 := hG Q₃ hQ₃ hQ₃x
  have sb2 : 0 ≤ ∑ q ∈ dyadic Q₂, b q := Finset.sum_nonneg (fun q _ => hb0 q)
  have sb3 : 0 ≤ ∑ q ∈ dyadic Q₃, b q := Finset.sum_nonneg (fun q _ => hb0 q)
  have sg1 : 0 ≤ ∑ q ∈ dyadic Q₁, g q := Finset.sum_nonneg (fun q _ => hg0 q)
  have sg2 : 0 ≤ ∑ q ∈ dyadic Q₂, g q := Finset.sum_nonneg (fun q _ => hg0 q)
  have sg3 : 0 ≤ ∑ q ∈ dyadic Q₃, g q := Finset.sum_nonneg (fun q _ => hg0 q)
  have hR0 : 0 ≤ R := sb2.trans hB2
  have hL4 : 0 ≤ (2 * L) ^ 2 := by positivity
  have t1 : (∑ q ∈ dyadic Q₁, g q) * (∑ q ∈ dyadic Q₂, b q) * (∑ q ∈ dyadic Q₃, g q) ≤
      (2 * L) ^ 2 * R * (2 * L) ^ 2 :=
    mul_le_mul (mul_le_mul hG1 hB2 sb2 hL4) hG3 sg3 (mul_nonneg hL4 hR0)
  have t2 : (∑ q ∈ dyadic Q₁, g q) * (∑ q ∈ dyadic Q₂, g q) * (∑ q ∈ dyadic Q₃, b q) ≤
      (2 * L) ^ 2 * (2 * L) ^ 2 * R :=
    mul_le_mul (mul_le_mul hG1 hG2 sg2 hL4) hB3 sb3 (mul_nonneg hL4 hL4)
  have hc1 := card_dyadic_le (by linarith : (0 : ℝ) ≤ Q₁)
  have hc2 := card_dyadic_le (by linarith : (0 : ℝ) ≤ Q₂)
  have hc3 := card_dyadic_le (by linarith : (0 : ℝ) ≤ Q₃)
  have hcard : ((dyadic Q₁).card : ℝ) * (dyadic Q₂).card * (dyadic Q₃).card ≤
      8 * (Q₁ * Q₂ * Q₃) := by
    have e : 8 * (Q₁ * Q₂ * Q₃) = (2 * Q₁) * (2 * Q₂) * (2 * Q₃) := by ring
    rw [e]
    exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith))
      (by linarith) (by positivity) (by positivity)
  have hNM0 : 0 ≤ 6 * N * M := by positivity
  have part1 : 6 * N * M *
      ((∑ q ∈ dyadic Q₁, g q) * (∑ q ∈ dyadic Q₂, b q) * (∑ q ∈ dyadic Q₃, g q) +
        (∑ q ∈ dyadic Q₁, g q) * (∑ q ∈ dyadic Q₂, g q) * (∑ q ∈ dyadic Q₃, b q)) ≤
      192 * c₀ * K₁ * x / L ^ A := by
    have hLA : L ^ (A + 4) = L ^ A * L ^ 4 := by
      rw [Real.rpow_add hL0]
      congr 1
      exact_mod_cast Real.rpow_natCast L 4
    have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
    have e : 192 * c₀ * K₁ * x / L ^ A = (6 * (c₀ * x)) * (32 * L ^ 4 * R) := by
      rw [hRdef, hLA]; field_simp; ring
    rw [e]
    have hsum2 : (∑ q ∈ dyadic Q₁, g q) * (∑ q ∈ dyadic Q₂, b q) * (∑ q ∈ dyadic Q₃, g q) +
        (∑ q ∈ dyadic Q₁, g q) * (∑ q ∈ dyadic Q₂, g q) * (∑ q ∈ dyadic Q₃, b q) ≤
        32 * L ^ 4 * R := by nlinarith
    have hpos2 : 0 ≤ 32 * L ^ 4 * R := by positivity
    calc 6 * N * M * _ ≤ 6 * N * M * (32 * L ^ 4 * R) :=
          mul_le_mul_of_nonneg_left hsum2 hNM0
      _ ≤ (6 * (c₀ * x)) * (32 * L ^ 4 * R) := by
          apply mul_le_mul_of_nonneg_right _ hpos2; linarith
  have part2 : 8 * N * (((dyadic Q₁).card : ℝ) * (dyadic Q₂).card * (dyadic Q₃).card) ≤
      64 * x / L ^ A := by
    have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
    have h1 : 8 * N * (((dyadic Q₁).card : ℝ) * (dyadic Q₂).card * (dyadic Q₃).card) ≤
        64 * x ^ (1 - ε) := by
      calc 8 * N * (((dyadic Q₁).card : ℝ) * (dyadic Q₂).card * (dyadic Q₃).card)
          ≤ 8 * N * (8 * (Q₁ * Q₂ * Q₃)) :=
            mul_le_mul_of_nonneg_left hcard (by linarith)
        _ = 64 * (N * (Q₁ * Q₂ * Q₃)) := by ring
        _ ≤ 64 * x ^ (1 - ε) := by linarith
    have h2 : x ^ (1 - ε) ≤ x / L ^ A := by
      rw [Real.rpow_sub hx0, Real.rpow_one, div_le_div_iff₀ (Real.rpow_pos_of_pos hx0 ε) hLApos]
      exact mul_le_mul_of_nonneg_left hLε hx0.le
    calc _ ≤ 64 * x ^ (1 - ε) := h1
      _ ≤ 64 * (x / L ^ A) := by linarith
      _ = 64 * x / L ^ A := by ring
  have e : (192 * c₀ * K₁ + 64) * x / L ^ A = 192 * c₀ * K₁ * x / L ^ A + 64 * x / L ^ A := by
    ring
  rw [e]
  linarith

end

end Goldbach1745928.V7.Lichtman
