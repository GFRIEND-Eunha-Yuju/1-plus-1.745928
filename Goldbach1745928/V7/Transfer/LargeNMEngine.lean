import Goldbach1745928.V7.Transfer.LargeNMEngMain

/-!
# V7 `lem:no-medium-slot`: rectangle combinations with rough long variables

`engF … (roughInd z₀)` = `engF … (rtil z₀ y₀)` + an error supported on `excSet N`
(`rtil_eq_roughInd`), bounded by `wErr_exceptional`; the main part by `eng_main`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem abs_roughInd_le (z : ℝ) (n : ℕ) : |roughInd z n| ≤ 1 := by
  unfold roughInd; split_ifs <;> simp

theorem one_le_card_divisors {x : ℕ} (hx : 1 ≤ x) : (1 : ℝ) ≤ (x.divisors.card : ℝ) := by
  have : 0 < x.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  exact_mod_cast this

theorem nm_term_bd {k₁ k₂ : SlotKind} (hk₁ : k₁ ≠ .mob) (hk₂ : k₂ ≠ .mob) {x y M : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxM : x ≤ M) (hyM : y ≤ M) (z E : ℝ) :
    |k₁.raw x * k₂.raw y * (roughInd z x * roughInd z y - rtil z E x * rtil z E y)| ≤
      2 * (1 + Real.log M) ^ 2 * ((x.divisors.card : ℝ) * y.divisors.card) := by
  have h1 := raw_le_log hk₁ hx hxM
  have h2 := raw_le_log hk₂ hy hyM
  have h1' := raw_nonneg hk₁ x
  have h2' := raw_nonneg hk₂ y
  have tx := one_le_card_divisors hx
  have ty := one_le_card_divisors hy
  have hr : |roughInd z x * roughInd z y - rtil z E x * rtil z E y| ≤
      2 * ((x.divisors.card : ℝ) * y.divisors.card) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := abs_roughInd_le z x
    have a2 := abs_roughInd_le z y
    have b1 := abs_rtil_le z E x
    have b2 := abs_rtil_le z E y
    have : |roughInd z x| * |roughInd z y| ≤ 1 :=
      mul_le_one₀ a1 (abs_nonneg _) a2
    have : |rtil z E x| * |rtil z E y| ≤ (x.divisors.card : ℝ) * y.divisors.card :=
      mul_le_mul b1 b2 (abs_nonneg _) (by linarith)
    nlinarith
  rw [abs_mul, abs_mul, abs_of_nonneg h1', abs_of_nonneg h2']
  have hw : k₁.raw x * k₂.raw y ≤ (1 + Real.log M) ^ 2 := by
    rw [sq]; exact mul_le_mul h1 h2 h2' (by linarith)
  calc k₁.raw x * k₂.raw y * |roughInd z x * roughInd z y - rtil z E x * rtil z E y|
      ≤ (1 + Real.log M) ^ 2 * (2 * ((x.divisors.card : ℝ) * y.divisors.card)) :=
        mul_le_mul hw hr (abs_nonneg _) (sq_nonneg _)
    _ = _ := by ring

theorem engF_sub_apply {ι : Type*} (I : Finset ι) (v : ι → ℕ) (α : ι → ℝ)
    (A₁ B₁ A₂ B₂ : ι → ℕ) (w₁ w₂ ρ ρ' : ℕ → ℝ) (n : ℕ) :
    (engF I v α A₁ B₁ A₂ B₂ w₁ w₂ ρ - engF I v α A₁ B₁ A₂ B₂ w₁ w₂ ρ') n =
      if n = 0 then 0 else ∑ σ ∈ I, α σ * ∑ x ∈ Ico (A₁ σ) (B₁ σ), ∑ y ∈ Ico (A₂ σ) (B₂ σ),
        if v σ * x * y = n then w₁ x * w₂ y * (ρ x * ρ y - ρ' x * ρ' y) else 0 := by
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    engF_apply, engF_apply]
  split_ifs with h0
  · simp
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

theorem eng_full {ε : ℝ} (hε : 0 < ε) : ∃ C > 0, ∀ (N Q : ℕ) (c : ℕ → ℝ) (Cc : ℝ), 1 ≤ Q →
    Q ≤ N → (∀ d, |c d| ≤ Cc) → (∀ d, c d ≠ 0 → d.Coprime N) →
    ∀ (ι : Type) (I : Finset ι) (v : ι → ℕ) (α : ι → ℝ) (A₁ B₁ A₂ B₂ : ι → ℕ)
      (k₁ k₂ : SlotKind), k₁ ≠ .mob → k₂ ≠ .mob →
      (∀ σ ∈ I, 1 ≤ v σ ∧ 1 ≤ A₁ σ ∧ 1 ≤ A₂ σ) →
      (∀ σ ∈ I, ∀ x ∈ Ico (A₁ σ) (B₁ σ), ∀ y ∈ Ico (A₂ σ) (B₂ σ), v σ * x * y < N) →
      ∀ (D : ℝ) (r : ℕ), (∀ n, ∑ σ ∈ I, |α σ| * ∑ x ∈ Ico (A₁ σ) (B₁ σ),
          ∑ y ∈ Ico (A₂ σ) (B₂ σ),
            (if v σ * x * y = n then (x.divisors.card : ℝ) * y.divisors.card else 0) ≤
          D * (fouvryTau r n : ℝ)) →
      |wErr N Q c (engF I v α A₁ B₁ A₂ B₂ k₁.raw k₂.raw (roughInd (Lichtman.z0 N)))| ≤
        (∑ σ ∈ I, |α σ|) *
            (yNM N ^ 2 * (C * Cc * (Q : ℝ) ^ (3 / 2 + ε) * (1 + Real.log (2 * N)) ^ 2)) +
          Cc * (2 * (1 + Real.log (2 * N)) ^ 2 * D) * Real.sqrt (((excSet N).card : ℝ) *
            (12 * N * (1 + Real.log (2 * N)) ^ ExceptionalValues.exceptionalExponent r 1)) := by
  obtain ⟨C, hC, hmain⟩ := eng_main hε
  refine ⟨C, hC, ?_⟩
  intro N Q c Cc hQ hQN hc hcop ι I v α A₁ B₁ A₂ B₂ k₁ k₂ hk₁ hk₂ hge hlt D r hD
  have hN : 1 ≤ N := le_trans hQ hQN
  set z₀ := Lichtman.z0 (N : ℝ) with hz₀
  have hz : 0 ≤ z₀ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hE : 0 ≤ yNM N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set f₁ := engF I v α A₁ B₁ A₂ B₂ k₁.raw k₂.raw (roughInd z₀)
  set f₀ := engF I v α A₁ B₁ A₂ B₂ k₁.raw k₂.raw (rtil z₀ (yNM N))
  set L := 2 * (1 + Real.log (2 * N)) ^ 2
  have hsplit : wErr N Q c f₁ = wErr N Q c f₀ + wErr N Q c (f₁ - f₀) := by
    rw [← wErr_add, add_sub_cancel]
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add
    (hmain N Q c Cc hQ hc hcop ι I v α A₁ B₁ A₂ B₂ k₁ k₂ hk₁ hk₂ hge hlt z₀ (yNM N) hE) ?_)
  have hL : 0 ≤ L := by positivity
  refine wErr_exceptional r hN hQN hc (f₁ - f₀) (excSet N) ?_ ?_
  · intro n hn hne
    by_contra hnS
    apply hne
    have hsn : (Lichtman.smoothPart n z₀ : ℝ) ≤ yNM N := by
      by_contra h
      exact hnS (Finset.mem_filter.mpr ⟨hn, lt_of_not_ge h⟩)
    rw [engF_sub_apply]
    split_ifs with h0
    · rfl
    refine Finset.sum_eq_zero fun σ hσ => ?_
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_)
    split_ifs with hn'
    · obtain ⟨_, h1, h2⟩ := hge σ hσ
      have hx1 := (mem_Ico.1 hx).1
      have hy1 := (mem_Ico.1 hy).1
      have key : ∀ m, m ∣ n → rtil z₀ (yNM N) m = roughInd z₀ m := fun m hm => by
        have hm0 : m ≠ 0 := by rintro rfl; exact h0 (zero_dvd_iff.mp hm)
        refine rtil_eq_roughInd hz hm0 (le_trans ?_ hsn)
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Lichtman.smoothPart_ne_zero n z₀))
          (smoothPart_dvd_of_dvd hm h0 z₀)
      rw [key x ⟨v σ * y, by rw [← hn']; ring⟩, key y ⟨v σ * x, by rw [← hn']; ring⟩, sub_self,
        mul_zero]
    · rfl
  · intro n
    have hS0 : 0 ≤ ∑ σ ∈ I, |α σ| * ∑ x ∈ Ico (A₁ σ) (B₁ σ), ∑ y ∈ Ico (A₂ σ) (B₂ σ),
        (if v σ * x * y = n then (x.divisors.card : ℝ) * y.divisors.card else 0) := by
      refine Finset.sum_nonneg fun σ _ => mul_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
      split_ifs <;> positivity
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hD n) hL)
    rw [engF_sub_apply]
    split_ifs with h0
    · simpa using mul_nonneg hL hS0
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ hσ => ?_
    rw [abs_mul, ← mul_assoc, mul_comm L, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    split_ifs with hn'
    · obtain ⟨_, h1, h2⟩ := hge σ hσ
      have hx1 := (mem_Ico.1 hx).1
      have hy1 := (mem_Ico.1 hy).1
      have hb := hlt σ hσ x hx y hy
      have hv : 1 ≤ v σ := (hge σ hσ).1
      have hx' : 1 * x * 1 ≤ v σ * x * y := Nat.mul_le_mul (Nat.mul_le_mul hv le_rfl) (by omega)
      have hy' : 1 * 1 * y ≤ v σ * x * y := Nat.mul_le_mul (Nat.mul_le_mul hv (by omega)) le_rfl
      have hxN : x ≤ 2 * N := by omega
      have hyN : y ≤ 2 * N := by omega
      have := nm_term_bd hk₁ hk₂ (by omega) (by omega) hxN hyN z₀ (yNM N)
      push_cast at this
      exact this
    · simp

end Goldbach1745928.V7.Transfer
