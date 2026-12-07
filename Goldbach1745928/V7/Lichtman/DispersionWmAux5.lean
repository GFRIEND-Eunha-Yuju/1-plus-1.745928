import Goldbach1745928.V7.Lichtman.DispersionWmAux4

/-!
# `LeafWmain` helpers V: dropping the pair conditions of `goodK`

For a tuple with `(ρ₁, aρ₂) = (ρ₂, aℓρ₁) = 1`, `goodK ↔ base ∧ rest` where
`base = (n₁ ≡ n₂ (ℓ), (n₁n₂, ℓ) = 1)`. `wm_YZ_le` bounds
`|Σ αα 1_{goodK} - Σ αα 1_{base}|` by counting the pairs with `¬ rest`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

def wmBase (ℓ n₁ n₂ : ℕ) : Prop := n₁ ≡ n₂ [MOD ℓ] ∧ n₁.Coprime ℓ ∧ n₂.Coprime ℓ

def wmRest (h : ℝ) (ρ₁ ρ₂ n₁ n₂ : ℕ) : Prop :=
  n₁.Coprime n₂ ∧ n₁.Coprime ρ₁ ∧ n₂.Coprime ρ₂ ∧ h ≤ |(n₁ : ℝ) - n₂|

theorem wm_goodK_iff {a : ℤ} {N Cl x : ℝ} {ℓ ρ₁ ρ₂ n₁ n₂ : ℕ}
    (htc : ρ₁.Coprime (a.natAbs * ρ₂) ∧ ρ₂.Coprime (a.natAbs * ℓ * ρ₁)) :
    goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ ↔
      wmBase ℓ n₁ n₂ ∧ wmRest (N / Real.log x ^ Cl) ρ₁ ρ₂ n₁ n₂ := by
  unfold goodK wmBase wmRest
  simp only [Nat.coprime_mul_iff_right, Nat.coprime_comm (n := n₁) (m := n₂)] at htc ⊢
  constructor
  · rintro ⟨_, _, h1, ⟨⟨h2, h3⟩, h4⟩, ⟨⟨_, h5⟩, h6⟩, h7⟩
    exact ⟨⟨h1, h3, h5⟩, h2, h4, h6, h7⟩
  · rintro ⟨⟨h1, h3, h5⟩, h2, h4, h6, h7⟩
    exact ⟨htc.1, htc.2, h1, ⟨⟨h2, h3⟩, h4⟩, ⟨⟨h2, h5⟩, h6⟩, h7⟩

/-- Per-`n₁` count of the removed pairs. -/
theorem wm_n2_le {N : ℝ} (hN : 0 ≤ N) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ρ₁ ρ₂ : ℕ} (hρ₂ : ρ₂ ≠ 0)
    {z : ℝ} (hz : 0 < z) (hr₂ : AllPrimeFactorsGt z ρ₂) (hρℓ : ρ₂.Coprime ℓ)
    {n₁ : ℕ} (hn₁ : n₁ ≠ 0) (hn₁r : AllPrimeFactorsGt z n₁) (hn₁ℓ : n₁.Coprime ℓ)
    {h : ℝ} (hh : 0 ≤ h) {W : ℝ} (hW₁ : (n₁.primeFactors.card : ℝ) ≤ W)
    (hW₂ : (ρ₂.primeFactors.card : ℝ) ≤ W) :
    ∑ n₂ ∈ dyadic N, (if wmBase ℓ n₁ n₂ ∧ ¬ wmRest h ρ₁ ρ₂ n₁ n₂ then (1 : ℝ) else 0) ≤
      (1 + 2 * h / ℓ) + 2 * W * (N / (ℓ * z) + 1) +
        (if n₁.Coprime ρ₁ then 0 else 1) * (1 + 2 * N / ℓ) := by
  have ind := fun (P : Prop) => (show (0 : ℝ) ≤ if P then 1 else 0 by split_ifs <;> norm_num)
  have hpt : ∀ n₂, (if wmBase ℓ n₁ n₂ ∧ ¬ wmRest h ρ₁ ρ₂ n₁ n₂ then (1 : ℝ) else 0) ≤
      (if n₂ ≡ n₁ [MOD ℓ] ∧ |(n₁ : ℝ) - n₂| < h then 1 else 0) +
      (if ∃ p : ℕ, p.Prime ∧ p ∣ n₁ ∧ n₂ ≡ n₁ [MOD ℓ] ∧ p ∣ n₂ then 1 else 0) +
      (if ∃ p : ℕ, p.Prime ∧ p ∣ ρ₂ ∧ n₂ ≡ n₁ [MOD ℓ] ∧ p ∣ n₂ then 1 else 0) +
      (if n₁.Coprime ρ₁ then 0 else 1) * (if n₂ ≡ n₁ [MOD ℓ] then 1 else 0) := by
    intro n₂
    by_cases hc : wmBase ℓ n₁ n₂ ∧ ¬ wmRest h ρ₁ ρ₂ n₁ n₂
    · rw [if_pos hc]
      have hm : n₂ ≡ n₁ [MOD ℓ] := hc.1.1.symm
      have h1 := ind (n₂ ≡ n₁ [MOD ℓ] ∧ |(n₁ : ℝ) - n₂| < h)
      have h2 := ind (∃ p : ℕ, p.Prime ∧ p ∣ n₁ ∧ n₂ ≡ n₁ [MOD ℓ] ∧ p ∣ n₂)
      have h3 := ind (∃ p : ℕ, p.Prime ∧ p ∣ ρ₂ ∧ n₂ ≡ n₁ [MOD ℓ] ∧ p ∣ n₂)
      have h4 : (0 : ℝ) ≤ (if n₁.Coprime ρ₁ then 0 else 1) *
          (if n₂ ≡ n₁ [MOD ℓ] then 1 else 0) := mul_nonneg (by split_ifs <;> norm_num) (by split_ifs ; norm_num)
      unfold wmRest at hc
      by_cases c1 : n₁.Coprime n₂
      · by_cases c2 : n₁.Coprime ρ₁
        · by_cases c3 : n₂.Coprime ρ₂
          · have c4 : |(n₁ : ℝ) - n₂| < h := by
              by_contra hcon; exact hc.2 ⟨c1, c2, c3, not_lt.mp hcon⟩
            rw [if_pos (show n₂ ≡ n₁ [MOD ℓ] ∧ |(n₁ : ℝ) - n₂| < h from ⟨hm, c4⟩)]; split_ifs <;> norm_num
          · obtain ⟨p, hp, d1, d2⟩ := Nat.Prime.not_coprime_iff_dvd.mp c3
            rw [if_pos (show ∃ p : ℕ, p.Prime ∧ p ∣ ρ₂ ∧ n₂ ≡ n₁ [MOD ℓ] ∧ p ∣ n₂ from ⟨p, hp, d2, hm, d1⟩)]; split_ifs <;> norm_num
        · rw [if_neg c2, if_pos hm]; split_ifs <;> norm_num
      · obtain ⟨p, hp, d1, d2⟩ := Nat.Prime.not_coprime_iff_dvd.mp c1
        rw [if_pos (show ∃ p : ℕ, p.Prime ∧ p ∣ n₁ ∧ n₂ ≡ n₁ [MOD ℓ] ∧ p ∣ n₂ from ⟨p, hp, d1, hm, d2⟩)]; split_ifs <;> norm_num
    · rw [if_neg hc]
      have := ind (n₂ ≡ n₁ [MOD ℓ] ∧ |(n₁ : ℝ) - n₂| < h)
      have := ind (∃ p : ℕ, p.Prime ∧ p ∣ n₁ ∧ n₂ ≡ n₁ [MOD ℓ] ∧ p ∣ n₂)
      have := ind (∃ p : ℕ, p.Prime ∧ p ∣ ρ₂ ∧ n₂ ≡ n₁ [MOD ℓ] ∧ p ∣ n₂)
      have : (0 : ℝ) ≤ (if n₁.Coprime ρ₁ then 0 else 1) *
          (if n₂ ≡ n₁ [MOD ℓ] then 1 else 0) := mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      split_ifs <;> norm_num
  refine (sum_le_sum fun n₂ _ => hpt n₂).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum]
  have e1 := wm_close_le hN hℓ n₁ hh
  have e2 := wm_prime_class_le hN hℓ n₁ n₁ hn₁ hz fun p hp hpd =>
    ⟨hn₁r p hp hpd, fun hpl => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpd, hpl⟩) hn₁ℓ⟩
  have e3 := wm_prime_class_le hN hℓ n₁ ρ₂ hρ₂ hz fun p hp hpd =>
    ⟨hr₂ p hp hpd, fun hpl => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpd, hpl⟩) hρℓ⟩
  have e4 : ∑ n₂ ∈ dyadic N, (if n₂ ≡ n₁ [MOD ℓ] then (1 : ℝ) else 0) ≤ 1 + 2 * N / ℓ := by
    rw [sum_boole]; exact wm_card_dyadic_modEq_le hN n₁ (by omega)
  have hc0 : (0 : ℝ) ≤ if n₁.Coprime ρ₁ then 0 else 1 := by split_ifs <;> norm_num
  have hq : 0 ≤ N / (ℓ * z) + 1 := by positivity
  have f2 : (n₁.primeFactors.card : ℝ) * (N / (ℓ * z) + 1) ≤ W * (N / (ℓ * z) + 1) :=
    mul_le_mul_of_nonneg_right hW₁ hq
  have f3 : (ρ₂.primeFactors.card : ℝ) * (N / (ℓ * z) + 1) ≤ W * (N / (ℓ * z) + 1) :=
    mul_le_mul_of_nonneg_right hW₂ hq
  have f4 := mul_le_mul_of_nonneg_left e4 hc0
  nlinarith

/-- `|Σ αα 1_{goodK} - Σ αα 1_{base}|` for a tuple with `(ρ₁,aρ₂) = (ρ₂,aℓρ₁) = 1`. -/
theorem wm_YZ_le (α : ℕ → ℝ) (hα : ∀ n, |α n| ≤ 1) {z : ℝ} (hz : 0 < z)
    (hαr : ∀ n, α n ≠ 0 → AllPrimeFactorsGt z n) {N : ℝ} (hN : 0 ≤ N) (a : ℤ) (Cl x : ℝ)
    {ℓ ρ₁ ρ₂ : ℕ} (hℓ : 1 ≤ ℓ) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hr₁ : AllPrimeFactorsGt z ρ₁) (hr₂ : AllPrimeFactorsGt z ρ₂)
    (htc : ρ₁.Coprime (a.natAbs * ρ₂) ∧ ρ₂.Coprime (a.natAbs * ℓ * ρ₁))
    (hh : 0 ≤ N / Real.log x ^ Cl) {W : ℝ}
    (hWn : ∀ n ∈ dyadic N, (n.primeFactors.card : ℝ) ≤ W)
    (hW₁ : (ρ₁.primeFactors.card : ℝ) ≤ W) (hW₂ : (ρ₂.primeFactors.card : ℝ) ≤ W) :
    |(∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ *
        (if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then (1 : ℝ) else 0)) - wmZ α N ℓ| ≤
      (N + 1) * ((1 + 2 * (N / Real.log x ^ Cl) / ℓ) + 2 * W * (N / (ℓ * z) + 1)) +
        (1 + 2 * N / ℓ) * (W * (4 * N / z)) := by
  set h := N / Real.log x ^ Cl
  have hρℓ : ρ₂.Coprime ℓ :=
    Nat.Coprime.coprime_mul_left_right (Nat.Coprime.coprime_mul_right_right htc.2)
  set c₁ := (1 + 2 * h / ℓ) + 2 * W * (N / (ℓ * z) + 1)
  set c₂ := 1 + 2 * N / ℓ
  have hc₂ : 0 ≤ c₂ := by positivity
  have hW0 : 0 ≤ W := (Nat.cast_nonneg _).trans hW₁
  have hc₁ : 0 ≤ c₁ := by positivity
  unfold wmZ
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ n₁ ∈ dyadic N, |∑ n₂ ∈ dyadic N, α n₁ * α n₂ *
        (if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then (1 : ℝ) else 0) -
      ∑ n₂ ∈ dyadic N, α n₁ * α n₂ *
        (if n₁ ≡ n₂ [MOD ℓ] ∧ n₁.Coprime ℓ ∧ n₂.Coprime ℓ then (1 : ℝ) else 0)| ≤
      c₁ + (if n₁.Coprime ρ₁ then 0 else 1) * c₂ := by
    intro n₁ hn₁
    have hc3 : (0 : ℝ) ≤ (if n₁.Coprime ρ₁ then 0 else 1) * c₂ :=
      mul_nonneg (by split_ifs <;> norm_num) hc₂
    by_cases ha : α n₁ = 0
    · simp only [ha, zero_mul, sub_self, sum_const_zero, abs_zero]; linarith
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hq : ∀ n₂ ∈ dyadic N, |α n₁ * α n₂ *
          (if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then (1 : ℝ) else 0) - α n₁ * α n₂ *
          (if n₁ ≡ n₂ [MOD ℓ] ∧ n₁.Coprime ℓ ∧ n₂.Coprime ℓ then (1 : ℝ) else 0)| ≤
        if wmBase ℓ n₁ n₂ ∧ ¬ wmRest h ρ₁ ρ₂ n₁ n₂ then (1 : ℝ) else 0 := by
      intro n₂ _
      have h12 : |α n₁ * α n₂| ≤ 1 := by
        rw [abs_mul]; nlinarith [hα n₁, hα n₂, abs_nonneg (α n₁), abs_nonneg (α n₂)]
      rw [← mul_sub, abs_mul]
      have hg := (wm_goodK_iff (N := N) (Cl := Cl) (x := x) (n₁ := n₁) (n₂ := n₂) htc)
      by_cases hb : wmBase ℓ n₁ n₂
      · have hb' : n₁ ≡ n₂ [MOD ℓ] ∧ n₁.Coprime ℓ ∧ n₂.Coprime ℓ := hb
        by_cases hr : wmRest h ρ₁ ρ₂ n₁ n₂
        · rw [if_pos (hg.mpr ⟨hb, hr⟩), if_pos hb', sub_self, abs_zero, mul_zero]
          split_ifs <;> norm_num
        · rw [if_neg (fun hk => hr (hg.mp hk).2), if_pos hb', if_pos ⟨hb, hr⟩]
          norm_num; rw [← abs_mul]; exact h12
      · have hb' : ¬ (n₁ ≡ n₂ [MOD ℓ] ∧ n₁.Coprime ℓ ∧ n₂.Coprime ℓ) := hb
        rw [if_neg (fun hk => hb (hg.mp hk).1), if_neg hb', if_neg (fun hk => hb hk.1)]
        norm_num
    refine (sum_le_sum hq).trans ?_
    by_cases hcl : n₁.Coprime ℓ
    · exact wm_n2_le hN hℓ hρ₂ hz hr₂ hρℓ (wb_pos_of_mem_dyadic hn₁).ne' (hαr n₁ ha) hcl hh
        (hWn n₁ hn₁) hW₂
    · refine le_trans (le_of_eq (sum_eq_zero fun n₂ _ => ?_)) (by linarith)
      rw [if_neg (fun hk => hcl hk.1.2.1)]
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
  have e1 := card_dyadic_le hN
  have e2 := wm_dvd_any_le hN hρ₁ hz hr₁
  have e2' : ∑ n ∈ dyadic N, (if n.Coprime ρ₁ then (0 : ℝ) else 1) ≤ W * (4 * N / z) := by
    refine le_trans (le_of_eq (sum_congr rfl fun n _ => ?_)) (e2.trans
      (mul_le_mul_of_nonneg_right hW₁ (by positivity)))
    split_ifs <;> simp_all
  have := mul_le_mul_of_nonneg_right e1 hc₁
  have := mul_le_mul_of_nonneg_left e2' hc₂
  nlinarith

end

end Goldbach1745928.V7.Lichtman
