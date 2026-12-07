import Goldbach1745928.V7.Spectral.CompFinal

/-!
# Completion step: Theorem 1.8 for general `b` from the dyadic case (owner: yuju)

`thm18Q1_of_dyadic : LichtmanThm18Q1Dy → LichtmanThm18Q1`.  Split `b` into the blocks
`n ∈ (N/2^{i+1}, N/2^i]`, `i < L`, `L = log₂⌊N⌋ + 1` (`bBlk`), apply the dyadic case to each
block with `N_i = N/2^i ≥ 1`, and use that `𝒥²` is monotone (`J_mono`).  The number of blocks
`L ≪_δ (2^L)^δ ≤ (4X)^δ` is absorbed into `X^ε`.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

namespace Compl

/-- The block `n ∈ (N/2^{i+1}, N/2^i]` of `b`. -/
def bBlk (N : ℝ) (b : ℕ → ℕ → ℕ → ℂ) (i : ℕ) (n r s : ℕ) : ℂ :=
  if (n : ℝ) ≤ N / 2 ^ i then (if N / 2 ^ (i + 1) < n then b n r s else 0) else 0

/-- The tail `n ≤ N/2^i` of `b`. -/
def bLe (N : ℝ) (b : ℕ → ℕ → ℕ → ℂ) (i : ℕ) (n r s : ℕ) : ℂ :=
  if (n : ℝ) ≤ N / 2 ^ i then b n r s else 0

lemma bBlk_eq (N : ℝ) (hN : 0 ≤ N) (b : ℕ → ℕ → ℕ → ℂ) (i n r s : ℕ) :
    bBlk N b i n r s = bLe N b i n r s - bLe N b (i + 1) n r s := by
  have hle : N / 2 ^ (i + 1) ≤ N / 2 ^ i :=
    div_le_div_of_nonneg_left hN (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  unfold bBlk bLe
  by_cases h1 : (n : ℝ) ≤ N / 2 ^ i
  · by_cases h2 : N / 2 ^ (i + 1) < n
    · have : ¬ (n : ℝ) ≤ N / 2 ^ (i + 1) := not_le.mpr h2
      simp [h1, h2, this]
    · have : (n : ℝ) ≤ N / 2 ^ (i + 1) := not_lt.mp h2
      simp [h1, h2, this]
  · have : ¬ (n : ℝ) ≤ N / 2 ^ (i + 1) := fun h => h1 (h.trans hle)
    simp [h1, this]

lemma sum_bBlk (N : ℝ) (hN : 0 ≤ N) (b : ℕ → ℕ → ℕ → ℂ) (hb : ∀ n r s, b n r s ≠ 0 →
    0 < n ∧ (n : ℝ) ≤ N) (L : ℕ) (hL : N < 2 ^ L) (n r s : ℕ) :
    ∑ i ∈ range L, bBlk N b i n r s = b n r s := by
  simp_rw [bBlk_eq N hN]
  rw [Finset.sum_range_sub' (fun i => bLe N b i n r s)]
  by_cases h0 : b n r s = 0
  · simp [bLe, h0]
  obtain ⟨hn0, hnN⟩ := hb n r s h0
  have hL' : ¬ (n : ℝ) ≤ N / 2 ^ L := by
    rw [not_le, div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith
  simp [bLe, hL', hnN]

lemma quintSum_add (a : ℤ) (q0 c0 d0 : ℕ) (C D N R S : ℝ) (b b' : ℕ → ℕ → ℕ → ℂ)
    (g : (Fin 5 → ℝ) → ℂ) :
    quintSum a q0 c0 d0 C D N R S (fun n r s => b n r s + b' n r s) g =
      quintSum a q0 c0 d0 C D N R S b g + quintSum a q0 c0 d0 C D N R S b' g := by
  simp only [quintSum, add_mul, Finset.sum_add_distrib]

lemma quintSum_finsum (a : ℤ) (q0 c0 d0 : ℕ) (C D N R S : ℝ) (T : Finset ℕ)
    (bs : ℕ → ℕ → ℕ → ℕ → ℂ) (g : (Fin 5 → ℝ) → ℂ) :
    quintSum a q0 c0 d0 C D N R S (fun n r s => ∑ i ∈ T, bs i n r s) g =
      ∑ i ∈ T, quintSum a q0 c0 d0 C D N R S (bs i) g := by
  induction T using Finset.induction_on with
  | empty => simp [quintSum]
  | insert x T hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [quintSum_add, ih]

lemma quintSum_N_mono (a : ℤ) (q0 c0 d0 : ℕ) (C D N N' R S : ℝ) (b : ℕ → ℕ → ℕ → ℂ)
    (g : (Fin 5 → ℝ) → ℂ) (hNN : N' ≤ N) (hb : ∀ n r s, b n r s ≠ 0 → (n : ℝ) ≤ N') :
    quintSum a q0 c0 d0 C D N R S b g = quintSum a q0 c0 d0 C D N' R S b g := by
  unfold quintSum
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  symm
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans (Nat.floor_mono hNN)⟩
  · intro n hn hn'
    by_cases h : b n r s = 0
    · simp [h]
    · exfalso; apply hn'
      simp only [Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1, Nat.le_floor (hb n r s h)⟩

lemma bT_mono (b b' : ℕ → ℕ → ℕ → ℂ) (N N' R S : ℝ) (hNN : N' ≤ N)
    (hbb : ∀ n r s, ‖b' n r s‖ ≤ ‖b n r s‖) (n'' : ℕ) :
    bTildeNormSq b' N' R S n'' ≤ bTildeNormSq b N R S n'' := by
  unfold bTildeNormSq
  calc ∑ n ∈ Icc 1 ⌊N'⌋₊, ∑ r ∈ Icc 1 ⌊2 * R⌋₊, ∑ s ∈ Icc 1 ⌊2 * S⌋₊, ‖b' (n * n'') r s‖ ^ 2
      ≤ ∑ n ∈ Icc 1 ⌊N'⌋₊, ∑ r ∈ Icc 1 ⌊2 * R⌋₊, ∑ s ∈ Icc 1 ⌊2 * S⌋₊,
          ‖b (n * n'') r s‖ ^ 2 := by
        gcongr with n _ r _ s _; exact hbb _ _ _
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hNN)
        · intros; positivity

lemma smoothDivisors_mono (a : ℤ) {N N' : ℝ} (h : N' ≤ N) :
    smoothDivisors a N' ⊆ smoothDivisors a N := by
  unfold smoothDivisors
  exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono h))

lemma J_mono (θ : ℝ) (hθ : θ ≤ 1 / 2) (a : ℤ) (C D N N' R S : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hN' : 0 ≤ N') (hNN : N' ≤ N) (b b' : ℕ → ℕ → ℕ → ℂ)
    (hbb : ∀ n r s, ‖b' n r s‖ ≤ ‖b n r s‖) :
    lichtmanJsq θ a 1 C D N' R S b' ≤ lichtmanJsq θ a 1 C D N R S b := by
  have hbT := bT_mono b b' N N' R S hNN hbb
  have hbT0 : ∀ n'', 0 ≤ bTildeNormSq b' N' R S n'' := fun n'' => by
    unfold bTildeNormSq; positivity
  have hRS : 0 ≤ R * S := mul_nonneg hR hS
  have hCS : 0 ≤ C * S := mul_nonneg hC hS
  have hCDR : 0 ≤ C + D * R := add_nonneg hC (mul_nonneg hD hR)
  have hN0 : 0 ≤ N := hN'.trans hNN
  have hco : ∀ M : ℝ, 0 ≤ M → ∀ n'' : ℕ,
      0 ≤ C * S * (M / n'' + R * S) * (C + D * R) + |(a : ℝ)| * M * R * S := by
    intro M hM n''
    have : 0 ≤ M / n'' := div_nonneg hM (Nat.cast_nonneg _)
    have : 0 ≤ |(a : ℝ)| * M * R * S := by
      have := mul_nonneg (abs_nonneg (a : ℝ)) hM
      have := mul_nonneg this hR
      exact mul_nonneg this hS
    have : 0 ≤ C * S * (M / n'' + R * S) * (C + D * R) := by positivity
    linarith
  have hcl : ∀ n'' : ℕ, C * S * (N' / n'' + R * S) * (C + D * R) + |(a : ℝ)| * N' * R * S ≤
      C * S * (N / n'' + R * S) * (C + D * R) + |(a : ℝ)| * N * R * S := by
    intro n''
    have h1 : N' / n'' ≤ N / n'' := div_le_div_of_nonneg_right hNN (Nat.cast_nonneg _)
    have e1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right h1 (R * S)) hCS) hCDR
    have e2 : |(a : ℝ)| * N' * R * S ≤ |(a : ℝ)| * N * R * S := by
      have h5 := mul_le_mul_of_nonneg_left hNN (abs_nonneg (a : ℝ))
      have h6 := mul_le_mul_of_nonneg_right h5 hRS
      simpa [mul_assoc] using h6
    linarith
  unfold lichtmanJsq
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ n'' ∈ smoothDivisors a (2 * N'), (|(a : ℝ)| * n'') ^ θ *
          (C * S * (N' / n'' + R * S) * (C + D * R) + |(a : ℝ)| * N' * R * S) *
          bTildeNormSq b' N' R S n''
        ≤ ∑ n'' ∈ smoothDivisors a (2 * N'), (|(a : ℝ)| * n'') ^ θ *
          (C * S * (N / n'' + R * S) * (C + D * R) + |(a : ℝ)| * N * R * S) *
          bTildeNormSq b N R S n'' := by
          apply Finset.sum_le_sum
          intro n'' _
          have hp : 0 ≤ (|(a : ℝ)| * n'') ^ θ := Real.rpow_nonneg (by positivity) _
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hcl n'') hp) (hbT n'') (hbT0 n'')
            (mul_nonneg hp (hco N hN0 n''))
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (smoothDivisors_mono a (by linarith))
          intro n'' _ _
          have : 0 ≤ bTildeNormSq b N R S n'' := (hbT0 n'').trans (hbT n'')
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (hco N hN0 n'')) this
  · have hp1 : 0 ≤ C * S * (C * D * Real.sqrt R) ^ (2 * θ) := by
      have : 0 ≤ C * D * Real.sqrt R := by
        have := mul_nonneg hC hD; exact mul_nonneg this (Real.sqrt_nonneg _)
      exact mul_nonneg hCS (Real.rpow_nonneg this _)
    have hp2 : 0 ≤ (C + D * R) ^ (1 - 2 * θ) := Real.rpow_nonneg hCDR _
    have hr : (N' + R * S) ^ (1 - θ) ≤ (N + R * S) ^ (1 - θ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hr0 : 0 ≤ (N' + R * S) ^ (1 - θ) := Real.rpow_nonneg (by linarith) _
    have hD2 : D ^ 2 * N' * R ≤ D ^ 2 * N * R := by
      have := mul_le_mul_of_nonneg_left hNN (sq_nonneg D)
      exact mul_le_mul_of_nonneg_right this hR
    have hc : C * S * (C * D * Real.sqrt R) ^ (2 * θ) * (N' + R * S) ^ (1 - θ) *
          (C + D * R) ^ (1 - 2 * θ) + D ^ 2 * N' * R ≤
        C * S * (C * D * Real.sqrt R) ^ (2 * θ) * (N + R * S) ^ (1 - θ) *
          (C + D * R) ^ (1 - 2 * θ) + D ^ 2 * N * R := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hp1) hp2
      linarith
    have hc0 : 0 ≤ C * S * (C * D * Real.sqrt R) ^ (2 * θ) * (N + R * S) ^ (1 - θ) *
          (C + D * R) ^ (1 - 2 * θ) + D ^ 2 * N * R := by
      have : 0 ≤ D ^ 2 * N * R := mul_nonneg (mul_nonneg (sq_nonneg D) hN0) hR
      have : 0 ≤ (N + R * S) ^ (1 - θ) := Real.rpow_nonneg (by linarith) _
      have := mul_nonneg (mul_nonneg hp1 this) hp2
      linarith
    exact mul_le_mul hc (hbT 1) (hbT0 1) hc0

lemma norm_bBlk_le (N : ℝ) (b : ℕ → ℕ → ℕ → ℂ) (i n r s : ℕ) :
    ‖bBlk N b i n r s‖ ≤ ‖b n r s‖ := by
  unfold bBlk; split_ifs <;> simp

/-- **Theorem 1.8 for general `b` from the dyadic case.** -/
theorem thm18Q1_of_dyadic (h : LichtmanThm18Q1Dy) : LichtmanThm18Q1 := by
  obtain ⟨K0, hK0, h⟩ := h
  refine ⟨K0, hK0, fun ε hε ε0 hε0 B => ?_⟩
  obtain ⟨Cst, hCst⟩ := h (ε / 2) (by positivity) ε0 hε0 B
  obtain ⟨KL, hKL0, hKL⟩ := nat_le_two_pow_rpow (δ := ε / 2) (by positivity)
  refine ⟨KL * 4 ^ (ε / 2) * |Cst|, ?_⟩
  intro C D N R S hC hD hN hR hS b hb g hg hgp a ha hab
  simp only [Nat.cast_one, mul_one, Real.one_rpow] at hCst ⊢
  have ha1 : (1:ℝ) ≤ |(a:ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha
  have hN0 : 0 ≤ N := by linarith
  have hfl : ⌊N⌋₊ ≠ 0 := by
    have := Nat.floor_pos.mpr hN; omega
  set L := Nat.log 2 ⌊N⌋₊ + 1 with hLdef
  have hL : N < 2 ^ L := by
    have h1 : ⌊N⌋₊ < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : N < ⌊N⌋₊ + 1 := Nat.lt_floor_add_one N
    have h3 : ((⌊N⌋₊ : ℕ) : ℝ) + 1 ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h3; linarith
  have hlog : ((2 : ℝ) ^ (Nat.log 2 ⌊N⌋₊)) ≤ N := by
    have h1 : 2 ^ (Nat.log 2 ⌊N⌋₊) ≤ ⌊N⌋₊ := Nat.pow_log_le_self 2 hfl
    have h2 : ((2 ^ (Nat.log 2 ⌊N⌋₊) : ℕ) : ℝ) ≤ ((⌊N⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2; exact h2.trans (Nat.floor_le hN0)
  have hL2 : (2 : ℝ) ^ L ≤ 2 * N := by rw [hLdef, pow_succ]; linarith
  have hblk : ∀ i ∈ range L, 1 ≤ N / 2 ^ i := by
    intro i hi
    have hi' : i ≤ Nat.log 2 ⌊N⌋₊ := by simp [hLdef] at hi; omega
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_right₀ (by norm_num) hi').trans hlog
  set X := |(a : ℝ)| * C * D * N * R * S with hXdef
  have hS0 : 0 < S := by linarith
  have hX0 : 0 < X := by positivity
  have hNX : N ≤ 2 * X := by
    have h1 : 1 ≤ |(a:ℝ)| * C * D * R := by
      have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha1 hC) hD
      exact one_le_mul_of_one_le_of_one_le this hR
    have : N * (|(a:ℝ)| * C * D * R) * (2 * S) ≥ N * 1 * 1 := by
      gcongr; linarith
    rw [hXdef]; nlinarith
  have hsupp : ∀ n r s, b n r s ≠ 0 → 0 < n ∧ (n : ℝ) ≤ N := fun n r s h0 =>
    ⟨(hb n r s h0).1, (hb n r s h0).2.1⟩
  have hsplit : quintSum a 1 0 0 C D N R S b g =
      ∑ i ∈ range L, quintSum a 1 0 0 C D (N / 2 ^ i) R S (bBlk N b i) g := by
    calc quintSum a 1 0 0 C D N R S b g
        = quintSum a 1 0 0 C D N R S (fun n r s => ∑ i ∈ range L, bBlk N b i n r s) g := by
          rw [show (fun n r s => ∑ i ∈ range L, bBlk N b i n r s) = b from
            funext fun n => funext fun r => funext fun s => sum_bBlk N hN0 b hsupp L hL n r s]
      _ = ∑ i ∈ range L, quintSum a 1 0 0 C D N R S (bBlk N b i) g := quintSum_finsum _ _ _ _ _ _ _ _ _ _ _ _
      _ = _ := by
          refine Finset.sum_congr rfl fun i hi => ?_
          apply quintSum_N_mono
          · exact div_le_self hN0 (one_le_pow₀ (by norm_num))
          · intro n r s h0; unfold bBlk at h0
            split_ifs at h0 with h1
            · exact h1
            all_goals exact absurd rfl h0
  set e' := ε / 2 + K0 * ε0 with he'
  set J := Real.sqrt (lichtmanJsq (7 / 32) a 1 C D N R S b) with hJ
  have hterm : ∀ i ∈ range L,
      ‖quintSum a 1 0 0 C D (N / 2 ^ i) R S (bBlk N b i) g‖ ≤ |Cst| * X ^ e' * J := by
    intro i hi
    have hNi := hblk i hi
    have hsup : QuintSupport (N / 2 ^ i) R S (bBlk N b i) := by
      intro n r s h0
      unfold bBlk at h0
      split_ifs at h0 with h1 h2
      · obtain ⟨p1, -, p3⟩ := hb n r s h0
        exact ⟨p1, h1, p3⟩
      all_goals exact absurd rfl h0
    have hdy : DyadicN (N / 2 ^ i) (bBlk N b i) := by
      intro n r s h0
      unfold bBlk at h0
      split_ifs at h0 with h1 h2
      · rw [div_div, ← pow_succ]; exact h2
      all_goals exact absurd rfl h0
    have hq := hCst C D (N / 2 ^ i) R S hC hD hNi hR hS (bBlk N b i) hsup hdy g hg hgp a ha
      (fun n r s h0 => hab n r s (fun hb0 => h0 (by unfold bBlk; simp [hb0])))
    refine hq.trans ?_
    have hXi : |(a : ℝ)| * C * D * (N / 2 ^ i) * R * S ≤ X := by
      rw [hXdef]; gcongr; exact div_le_self hN0 (one_le_pow₀ (by norm_num))
    have hpow : (|(a : ℝ)| * C * D * (N / 2 ^ i) * R * S) ^ e' ≤ X ^ e' :=
      Real.rpow_le_rpow (by positivity) hXi (by positivity)
    have hJi : Real.sqrt (lichtmanJsq (7 / 32) a 1 C D (N / 2 ^ i) R S (bBlk N b i)) ≤ J :=
      Real.sqrt_le_sqrt (J_mono _ (by norm_num) a C D N (N / 2 ^ i) R S (by linarith)
        (by linarith) (by linarith) hS0.le (by linarith)
        (div_le_self hN0 (one_le_pow₀ (by norm_num))) b _ (norm_bBlk_le N b i))
    calc Cst * (|(a : ℝ)| * C * D * (N / 2 ^ i) * R * S) ^ e' *
          Real.sqrt (lichtmanJsq (7 / 32) a 1 C D (N / 2 ^ i) R S (bBlk N b i))
        ≤ |Cst| * (|(a : ℝ)| * C * D * (N / 2 ^ i) * R * S) ^ e' *
          Real.sqrt (lichtmanJsq (7 / 32) a 1 C D (N / 2 ^ i) R S (bBlk N b i)) := by
          gcongr; exact le_abs_self _
      _ ≤ |Cst| * X ^ e' * J := by gcongr
  rw [hsplit]
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  refine hsum.trans ?_
  have hLb : (L : ℝ) ≤ KL * 4 ^ (ε / 2) * X ^ (ε / 2) := by
    refine (hKL L).trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) hX0.le]
    gcongr
    linarith
  have hJ0 : 0 ≤ J := Real.sqrt_nonneg _
  have hXe : X ^ (ε / 2) * X ^ e' = X ^ (ε + K0 * ε0) := by
    rw [← Real.rpow_add hX0, he']; ring_nf
  calc (L : ℝ) * (|Cst| * X ^ e' * J)
      ≤ KL * 4 ^ (ε / 2) * X ^ (ε / 2) * (|Cst| * X ^ e' * J) := by gcongr
    _ = KL * 4 ^ (ε / 2) * |Cst| * (X ^ (ε / 2) * X ^ e') * J := by ring
    _ = _ := by rw [hXe]

end Compl

end Goldbach1745928.V7.Spectral
