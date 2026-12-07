import Goldbach1745928.V7.Lichtman.DispersionWDefs

/-!
# `LeafWmain` helpers I: elementary counting in dyadic blocks
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- One side of the off-diagonal count: `n > n₀`, `n ≡ n₀ (m)`, `n - n₀ ≤ H`. -/
theorem wm_card_offdiag_side_le (T : Finset ℕ) {n₀ m : ℕ} (hm : 0 < m) {H : ℝ} (hH : 0 ≤ H)
    (hT : ∀ n ∈ T, n ≡ n₀ [MOD m] ∧ n₀ < n ∧ ((n - n₀ : ℕ) : ℝ) ≤ H) :
    (T.card : ℝ) ≤ H / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : T.card ≤ (Icc 1 ⌊H / m⌋₊).card := by
    apply Finset.card_le_card_of_injOn (fun n => (n - n₀) / m)
    · intro n hn
      obtain ⟨h1, h2, h3⟩ := hT n hn
      have hd : m ∣ n - n₀ := (Nat.modEq_iff_dvd' h2.le).mp h1.symm
      obtain ⟨j, hj⟩ := hd
      have hj0 : 0 < j := by
        rcases Nat.eq_zero_or_pos j with h | h
        · rw [h, mul_zero] at hj; omega
        · exact h
      simp only [coe_Icc, Set.mem_Icc]
      rw [hj, Nat.mul_div_cancel_left _ hm]
      refine ⟨hj0, Nat.le_floor ?_⟩
      rw [le_div_iff₀ hm']
      rw [hj] at h3; push_cast at h3; linarith
    · intro n hn n' hn' he
      obtain ⟨h1, h2, _⟩ := hT n hn
      obtain ⟨h1', h2', _⟩ := hT n' hn'
      have hd : m ∣ n - n₀ := (Nat.modEq_iff_dvd' h2.le).mp h1.symm
      have hd' : m ∣ n' - n₀ := (Nat.modEq_iff_dvd' h2'.le).mp h1'.symm
      have := congrArg (· * m) he
      simp only at this
      rw [Nat.div_mul_cancel hd, Nat.div_mul_cancel hd'] at this
      omega
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  calc (T.card : ℝ) ≤ ⌊H / m⌋₊ := by exact_mod_cast hc
    _ ≤ H / m := Nat.floor_le (by positivity)

/-- Off-diagonal count: `#{n ∈ T} ≤ 2H/m` if all `n ∈ T` satisfy `n ≡ n₀ (m)`, `n ≠ n₀`,
`|n - n₀| ≤ H`. -/
theorem wm_card_offdiag_le (T : Finset ℕ) {n₀ m : ℕ} (hm : 0 < m) {H : ℝ} (hH : 0 ≤ H)
    (hT : ∀ n ∈ T, n ≡ n₀ [MOD m] ∧ n ≠ n₀ ∧ |(n : ℝ) - n₀| ≤ H) :
    (T.card : ℝ) ≤ 2 * H / m := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun n => n₀ < n)
  have h1 := wm_card_offdiag_side_le (T.filter (fun n => n₀ < n)) hm hH (by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨h1, _, h3⟩ := hT n hn.1
    refine ⟨h1, hn.2, ?_⟩
    rw [Nat.cast_sub hn.2.le]
    exact (le_abs_self _).trans h3)
  have h2 : (((T.filter (fun n => ¬ n₀ < n))).card : ℝ) ≤ H / m := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hc : (T.filter (fun n => ¬ n₀ < n)).card ≤ (Icc 1 ⌊H / m⌋₊).card := by
      apply Finset.card_le_card_of_injOn (fun n => (n₀ - n) / m)
      · intro n hn
        simp only [coe_filter, Set.mem_ofPred_eq] at hn
        obtain ⟨h1, h2, h3⟩ := hT n hn.1
        have hlt : n < n₀ := by omega
        have hd : m ∣ n₀ - n := (Nat.modEq_iff_dvd' hlt.le).mp h1
        obtain ⟨j, hj⟩ := hd
        have hj0 : 0 < j := by
          rcases Nat.eq_zero_or_pos j with h | h
          · rw [h, mul_zero] at hj; omega
          · exact h
        simp only [coe_Icc, Set.mem_Icc]
        rw [hj, Nat.mul_div_cancel_left _ hm]
        refine ⟨hj0, Nat.le_floor ?_⟩
        rw [le_div_iff₀ hm']
        have e : ((n₀ - n : ℕ) : ℝ) = (n₀ : ℝ) - n := Nat.cast_sub hlt.le
        rw [hj] at e; push_cast at e
        have : |(n : ℝ) - n₀| = (n₀ : ℝ) - n := by
          rw [abs_sub_comm, abs_of_nonneg (by rw [← e]; positivity)]
        linarith
      · intro n hn n' hn' he
        simp only [coe_filter, Set.mem_ofPred_eq] at hn hn'
        obtain ⟨h1, h2, _⟩ := hT n hn.1
        obtain ⟨h1', h2', _⟩ := hT n' hn'.1
        have hd : m ∣ n₀ - n := (Nat.modEq_iff_dvd' (by omega)).mp h1
        have hd' : m ∣ n₀ - n' := (Nat.modEq_iff_dvd' (by omega)).mp h1'
        have := congrArg (· * m) he
        simp only at this
        rw [Nat.div_mul_cancel hd, Nat.div_mul_cancel hd'] at this
        omega
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    calc _ ≤ (⌊H / m⌋₊ : ℝ) := by exact_mod_cast hc
      _ ≤ H / m := Nat.floor_le (by positivity)
  have : (T.card : ℝ) = (T.filter (fun n => n₀ < n)).card + (T.filter (fun n => ¬ n₀ < n)).card := by
    rw [← hsplit]; push_cast; ring
  rw [this]
  have : 2 * H / m = H / m + H / m := by ring
  linarith

/-- Off-diagonal congruent elements of a dyadic block: `#{n ∼ X : n ≡ n₀ (m), n ≠ n₀} ≤ 2X/m`. -/
theorem wm_card_dyadic_offdiag_le {X : ℝ} (hX : 0 ≤ X) {n₀ m : ℕ} (hm : 0 < m)
    (hn₀ : n₀ ∈ dyadic X) :
    (((dyadic X).filter (fun n => n ≡ n₀ [MOD m] ∧ n ≠ n₀)).card : ℝ) ≤ 2 * X / m := by
  apply wm_card_offdiag_le _ hm hX
  intro n hn
  rw [Finset.mem_filter] at hn
  have h1 := (mem_dyadic hX).mp hn.1
  have h2 := (mem_dyadic hX).mp hn₀
  refine ⟨hn.2.1, hn.2.2, ?_⟩
  rw [abs_le]; constructor <;> linarith

/-- Close off-diagonal congruent elements: `#{n : n ≡ n₀ (m), n ≠ n₀, |n - n₀| < h} ≤ 2h/m`. -/
theorem wm_card_close_offdiag_le (T : Finset ℕ) {h : ℝ} (hh : 0 ≤ h) {n₀ m : ℕ} (hm : 0 < m) :
    ((T.filter (fun n => n ≡ n₀ [MOD m] ∧ n ≠ n₀ ∧ |(n : ℝ) - n₀| < h)).card : ℝ) ≤
      2 * h / m := by
  apply wm_card_offdiag_le _ hm hh
  intro n hn
  rw [Finset.mem_filter] at hn
  exact ⟨hn.2.1, hn.2.2.1, hn.2.2.2.le⟩

/-- `#{n ∼ X : n ≡ n₀ (m)} ≤ 1 + 2X/m`. -/
theorem wm_card_dyadic_modEq_le {X : ℝ} (hX : 0 ≤ X) (n₀ : ℕ) {m : ℕ} (hm : 0 < m) :
    (((dyadic X).filter (fun n => n ≡ n₀ [MOD m])).card : ℝ) ≤ 1 + 2 * X / m := by
  set T := (dyadic X).filter (fun n => n ≡ n₀ [MOD m])
  rcases T.eq_empty_or_nonempty with h | ⟨n₁, hn₁⟩
  · rw [h]; simp only [card_empty, Nat.cast_zero]; positivity
  have hn₁' := Finset.mem_filter.mp hn₁
  have hsub : T.erase n₁ ⊆ (dyadic X).filter (fun n => n ≡ n₁ [MOD m] ∧ n ≠ n₁) := by
    intro n hn
    rw [Finset.mem_erase] at hn
    have := Finset.mem_filter.mp hn.2
    rw [Finset.mem_filter]
    exact ⟨this.1, this.2.trans hn₁'.2.symm, hn.1⟩
  have h1 := Finset.card_le_card hsub
  have h2 := wm_card_dyadic_offdiag_le hX hm hn₁'.1
  have h3 := Finset.card_erase_add_one hn₁
  have : (T.card : ℝ) = (T.erase n₁).card + 1 := by rw [← h3]; push_cast; ring
  rw [this]
  have : ((T.erase n₁).card : ℝ) ≤
      (((dyadic X).filter (fun n => n ≡ n₁ [MOD m] ∧ n ≠ n₁)).card : ℝ) := by exact_mod_cast h1
  linarith

/-- `#{n ∼ X : p ∣ n} ≤ 4X/p`. -/
theorem wm_card_dyadic_dvd_le {X : ℝ} (hX : 0 ≤ X) {p : ℕ} (hp : 0 < p) :
    (((dyadic X).filter (fun n => p ∣ n)).card : ℝ) ≤ 4 * X / p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set T := (dyadic X).filter (fun n => p ∣ n)
  rcases T.eq_empty_or_nonempty with h | ⟨n₁, hn₁⟩
  · rw [h]; simp only [card_empty, Nat.cast_zero]; positivity
  have hn₁' := Finset.mem_filter.mp hn₁
  have hm := (mem_dyadic hX).mp hn₁'.1
  have hn0 : 0 < n₁ := by
    have : (0 : ℝ) < n₁ := lt_of_le_of_lt hX hm.1
    exact_mod_cast this
  have hpn : (p : ℝ) ≤ n₁ := by exact_mod_cast Nat.le_of_dvd hn0 hn₁'.2
  have hT : T = (dyadic X).filter (fun n => n ≡ 0 [MOD p]) := by
    apply Finset.filter_congr; intro n _; rw [Nat.modEq_zero_iff_dvd]
  have h1 := wm_card_dyadic_modEq_le hX 0 hp
  rw [← hT] at h1
  have : 1 ≤ 2 * X / p := by rw [le_div_iff₀ hp']; linarith
  have e : 4 * X / p = 2 * X / p + 2 * X / p := by ring
  linarith

/-- `𝟙(p ∣ st) ≤ 𝟙(p ∣ s) + 𝟙(p ∣ t)` summed: for prime `p`. -/
theorem wm_sum_sum_dvd_mul_le (A B : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ s ∈ A, ∑ t ∈ B, (if p ∣ s * t then (1 : ℝ) else 0) ≤
      ((A.filter (fun s => p ∣ s)).card : ℝ) * B.card +
        A.card * ((B.filter (fun t => p ∣ t)).card : ℝ) := by
  calc ∑ s ∈ A, ∑ t ∈ B, (if p ∣ s * t then (1 : ℝ) else 0)
      ≤ ∑ s ∈ A, ∑ t ∈ B, ((if p ∣ s then (1 : ℝ) else 0) + (if p ∣ t then (1 : ℝ) else 0)) := by
        apply sum_le_sum; intro s _; apply sum_le_sum; intro t _
        by_cases h : p ∣ s * t
        · rw [if_pos h]
          rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
          · rw [if_pos h']; split_ifs <;> norm_num
          · rw [if_pos h']; split_ifs <;> norm_num
        · rw [if_neg h]; split_ifs <;> norm_num
    _ = _ := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
        rw [← mul_sum, sum_boole, sum_boole]
        ring

/-- `∑_{s∼S} ∑_{r∼R} 𝟙(p ∣ sr) ≤ 16 SR/p`. -/
theorem wm_sum_dyadic_dvd_mul_le {S R : ℝ} (hS : 1 / 2 ≤ S) (hR : 1 / 2 ≤ R) {p : ℕ}
    (hp : p.Prime) :
    ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, (if p ∣ s * r then (1 : ℝ) else 0) ≤ 16 * (S * R) / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine (wm_sum_sum_dvd_mul_le _ _ hp).trans ?_
  have a1 := wm_card_dyadic_dvd_le (by linarith : (0 : ℝ) ≤ S) hp.pos
  have a2 := wm_card_dyadic_dvd_le (by linarith : (0 : ℝ) ≤ R) hp.pos
  have b1 := card_dyadic_le_two hS
  have b2 := card_dyadic_le_two hR
  calc _ ≤ 4 * S / p * (2 * R) + 2 * S * (4 * R / p) := by
        gcongr
    _ = 16 * (S * R) / p := by ring

-- PLACEHOLDER_A2
end

end Goldbach1745928.V7.Lichtman
