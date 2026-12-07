import Goldbach1745928.V7.Lichtman.Lemma51Proof
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompletion

/-!
# Lemma 5.1, step 2: removing the constraint `r₁s₁ ≤ B₁` (finite Fourier expansion)

Lichtman (p. 15) removes `r₁s₁ ≤ B₁` with a Fourier integral.  We use the finite version:
for `1 ≤ s < P` and `t ≤ P`,
`1_{s ≤ t} = P⁻¹ ∑_{m mod P} I_t(-m) ψ(ms)` with `I_t(m) = ∑_{j<t} ψ(m(1+j))`,
and `‖I_t(m)‖ ≤ κ_m` uniformly in `t`, `∑_m κ_m ≤ P(3 + 2 log P)` (goldbach-lean,
`LiLiuPrereqFouvryCompletion`).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

open scoped Classical

/-- Finite Fourier expansion of the indicator `1_{s ≤ t}` for `1 ≤ s < P`, `t ≤ P`. -/
theorem indicator_le_fourier (P : ℕ) [NeZero P] {s t : ℕ} (hs1 : 1 ≤ s) (hsP : s < P)
    (htP : t ≤ P) :
    (if s ≤ t then (1 : ℂ) else 0) =
      (P : ℂ)⁻¹ * ∑ m : ZMod P, intervalFourier P 1 t (-m) * ZMod.stdAddChar (m * (s : ZMod P)) := by
  have hP : (P : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  unfold intervalFourier
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ j ∈ range t, ∑ m : ZMod P,
      ZMod.stdAddChar (-m * (((1 : ℤ) : ZMod P) + (j : ZMod P))) * ZMod.stdAddChar (m * (s : ZMod P)) =
      if j + 1 = s then (P : ℂ) else 0 := by
    intro j hj
    have hj' : j < P := lt_of_lt_of_le (Finset.mem_range.mp hj) htP
    have e : ∀ m : ZMod P,
        ZMod.stdAddChar (-m * (((1 : ℤ) : ZMod P) + (j : ZMod P))) * ZMod.stdAddChar (m * (s : ZMod P)) =
        ZMod.stdAddChar (m * ((s : ZMod P) - ((j + 1 : ℕ) : ZMod P))) := by
      intro m
      rw [← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring
    simp_rw [e]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar P), ZMod.card]
    have hiff : ((s : ZMod P) - ((j + 1 : ℕ) : ZMod P) = 0) ↔ j + 1 = s := by
      rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff']
      rw [Nat.mod_eq_of_lt hsP]
      rcases Nat.lt_or_ge (j + 1) P with h | h
      · rw [Nat.mod_eq_of_lt h]; exact eq_comm
      · have : j + 1 = P := by omega
        rw [this, Nat.mod_self]
        constructor <;> intro h' <;> omega
    by_cases h : j + 1 = s
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, Nat.cast_zero]
  rw [Finset.sum_congr rfl key]
  have hfilt : ∑ x ∈ range t, (if x + 1 = s then (P : ℂ) else 0) =
      if s ≤ t then (P : ℂ) else 0 := by
    have : ∀ x ∈ range t, (if x + 1 = s then (P : ℂ) else 0) =
        if x = s - 1 then (P : ℂ) else 0 := by
      intro x _
      by_cases h : x + 1 = s
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    simp only [Finset.mem_range]
    by_cases h : s ≤ t
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  rw [hfilt]
  split_ifs <;> simp

/-- Uniform (in the interval length) majorant of `‖I_t(m)‖`. -/
def fourierKappa (P : ℕ) (m : ZMod P) : ℝ :=
  if m.val = 0 then (P : ℝ) else (P : ℝ) * (((m.val : ℕ) : ℝ)⁻¹ + ((P - m.val : ℕ) : ℝ)⁻¹)

theorem fourierKappa_pos (P : ℕ) [NeZero P] (m : ZMod P) : 0 < fourierKappa P m := by
  have hP : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  unfold fourierKappa
  split_ifs with h
  · exact hP
  · have h1 : 0 < m.val := Nat.pos_of_ne_zero h
    have h2 : m.val < P := ZMod.val_lt m
    have : (0 : ℝ) < ((m.val : ℕ) : ℝ)⁻¹ := by positivity
    have : (0 : ℝ) < ((P - m.val : ℕ) : ℝ)⁻¹ := by
      have : (0 : ℝ) < ((P - m.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P - m.val)
      positivity
    positivity

theorem intervalFourier_norm_le_kappa (P : ℕ) [NeZero P] {t : ℕ} (ht : t ≤ P) (m : ZMod P) :
    ‖intervalFourier P 1 t m‖ ≤ fourierKappa P m := by
  unfold fourierKappa
  split_ifs with h
  · exact (intervalFourier_norm_le_length 1 t m).trans (by exact_mod_cast ht)
  · have h1 : 0 < m.val := Nat.pos_of_ne_zero h
    have h2 : m.val < P := ZMod.val_lt m
    have := intervalFourier_norm_le_reciprocals (q := P) 1 t m.val h1 h2
    rwa [ZMod.natCast_zmod_val] at this

theorem sum_zmod_eq_range' {q : ℕ} [NeZero q] (f : ZMod q → ℝ) :
    ∑ u : ZMod q, f u = ∑ k ∈ range q, f (k : ZMod q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm)

theorem sum_fourierKappa_le (P : ℕ) [NeZero P] :
    ∑ m : ZMod P, fourierKappa P m ≤ (P : ℝ) * (3 + 2 * Real.log P) := by
  have hq : 0 < P := NeZero.pos P
  have e : ∀ k ∈ range P, fourierKappa P (k : ZMod P) =
      if k = 0 then (P : ℝ) else (P : ℝ) * ((k : ℝ)⁻¹ + ((P - k : ℕ) : ℝ)⁻¹) := by
    intro k hk
    have hk' : k < P := Finset.mem_range.mp hk
    unfold fourierKappa
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk']
  rw [sum_zmod_eq_range', Finset.sum_congr rfl e, sum_range_eq_add_Ico _ hq]
  simp only [if_true]
  have hs : ∑ k ∈ Ico 1 P, (if k = 0 then (P : ℝ) else
      (P : ℝ) * ((k : ℝ)⁻¹ + ((P - k : ℕ) : ℝ)⁻¹)) ≤ (P : ℝ) * (2 * (harmonic P : ℝ)) := by
    calc
      _ = ∑ k ∈ Ico 1 P, (P : ℝ) * ((k : ℝ)⁻¹ + ((P - k : ℕ) : ℝ)⁻¹) :=
        Finset.sum_congr rfl (fun k hk => by rw [if_neg (by have := (mem_Ico.mp hk).1; omega)])
      _ = (P : ℝ) * (2 * ∑ k ∈ Ico 1 P, (k : ℝ)⁻¹) := by
        rw [← mul_sum, sum_add_distrib,
          sum_Ico_reflect (fun n : ℕ ↦ (n : ℝ)⁻¹) 1 (m := P) (n := P) (by omega)]
        simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right]
        ring
      _ ≤ _ := by
        gcongr
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp only [Rat.cast_inv, Rat.cast_natCast]
        exact sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ mem_Icc.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.le⟩)
          (fun _ _ _ ↦ by positivity)
  have hh := harmonic_le_one_add_log P
  have hp := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ P by positivity)
  nlinarith

/-- `W` of Lemma 5.1 with independent coefficient sequences in the `(r₁,s₁)` and `(r₂,s₂)`
slots (`lemma51W = lemma51W2 α γ λ γ̄ λ̄`). -/
def lemma51W2 (α γ₁ l₁ γ₂ l₂ : ℕ → ℂ) (a : ℤ) (d : ℕ) (N Q Q' R S H' B₁ B₂ Cl x : ℝ)
    (𝒩 : Set (ℕ × ℕ)) : ℂ :=
  ∑ q ∈ (Finset.Icc ⌈Q⌉₊ ⌊Q'⌋₊).filter (fun q => q.Coprime a.natAbs),
  ∑ r₁ ∈ dyadic R, ∑ r₂ ∈ dyadic R, ∑ s₁ ∈ dyadic S, ∑ s₂ ∈ dyadic S,
    if (r₁ * s₁).Coprime (a.natAbs * r₂ * s₂) ∧
        (r₂ * s₂).Coprime (a.natAbs * q * d * r₁ * s₁) ∧
        ((r₁ * s₁ : ℕ) : ℝ) ≤ B₁ ∧ ((r₂ * s₂ : ℕ) : ℝ) ≤ B₂ then
      γ₁ r₁ * l₁ s₁ * γ₂ r₂ * l₂ s₂ / ((r₁ * r₂ * s₁ * s₂ * q : ℕ) : ℂ) *
        lemma51Inner α a d q r₁ r₂ s₁ s₂ N H' Cl x 𝒩
    else 0

theorem lemma51W_eq_W2 (α γ lam : ℕ → ℂ) (a : ℤ) (d : ℕ) (N Q Q' R S H' B₁ B₂ Cl x : ℝ)
    (𝒩 : Set (ℕ × ℕ)) :
    lemma51W α γ lam a d N Q Q' R S H' B₁ B₂ Cl x 𝒩 =
      lemma51W2 α γ lam (fun r => (starRingEnd ℂ) (γ r)) (fun s => (starRingEnd ℂ) (lam s))
        a d N Q Q' R S H' B₁ B₂ Cl x 𝒩 := rfl

/-- The cut-off `t(r₁) = min(⌊B₁/r₁⌋, P)`. -/
def cutT (B₁ : ℝ) (P r : ℕ) : ℕ := min ⌊B₁ / r⌋₊ P

theorem le_B1_iff_cutT {B₁ : ℝ} {P r s : ℕ} (hr : 0 < r) (hsP : s < P) (hs : 1 ≤ s) :
    ((r * s : ℕ) : ℝ) ≤ B₁ ↔ s ≤ cutT B₁ P r := by
  unfold cutT
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [le_min_iff, and_iff_left hsP.le]
  rcases lt_or_ge B₁ 0 with hB | hB
  · have : ⌊B₁ / r⌋₊ = 0 := Nat.floor_eq_zero.mpr (by
      have : B₁ / r < 0 := div_neg_of_neg_of_pos hB hr'
      linarith)
    rw [this]
    constructor
    · intro h
      have : (0 : ℝ) ≤ ((r * s : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · intro h; omega
  · rw [Nat.le_floor_iff (div_nonneg hB hr'.le), le_div_iff₀ hr', Nat.cast_mul, mul_comm]

/-- Term-level identity for the removal of `r₁s₁ ≤ B₁`. -/
theorem removeB1_term (P : ℕ) [NeZero P] {r₁ s₁ : ℕ} (hr : 0 < r₁) (hs1 : 1 ≤ s₁)
    (hsP : s₁ < P) (B₁ : ℝ) (C L' : Prop) [Decidable C] [Decidable L'] (hL' : L')
    (g₁ l₁ Y : ℂ) :
    ∑ m : ZMod P, ((P : ℂ)⁻¹ * (fourierKappa P (-m) : ℂ)) *
        (if C ∧ L' then
          (g₁ * intervalFourier P 1 (cutT B₁ P r₁) (-m) / (fourierKappa P (-m) : ℂ)) *
            (l₁ * ZMod.stdAddChar (m * (s₁ : ZMod P))) * Y else 0) =
      if C ∧ ((r₁ * s₁ : ℕ) : ℝ) ≤ B₁ then g₁ * l₁ * Y else 0 := by
  by_cases hC : C
  swap
  · simp only [hC, false_and, if_false, mul_zero, Finset.sum_const_zero]
  simp only [hC, hL', and_self, if_true, true_and]
  have hk : ∀ m : ZMod P, (fourierKappa P (-m) : ℂ) ≠ 0 := fun m => by
    exact_mod_cast (fourierKappa_pos P (-m)).ne'
  have e : ∀ m : ZMod P, ((P : ℂ)⁻¹ * (fourierKappa P (-m) : ℂ)) *
      ((g₁ * intervalFourier P 1 (cutT B₁ P r₁) (-m) / (fourierKappa P (-m) : ℂ)) *
        (l₁ * ZMod.stdAddChar (m * (s₁ : ZMod P))) * Y) =
      ((P : ℂ)⁻¹ * (intervalFourier P 1 (cutT B₁ P r₁) (-m) *
        ZMod.stdAddChar (m * (s₁ : ZMod P)))) * (g₁ * l₁ * Y) := by
    intro m
    field_simp [hk m]
  have htP : cutT B₁ P r₁ ≤ P := by unfold cutT; exact min_le_right _ _
  have hind := indicator_le_fourier P (t := cutT B₁ P r₁) hs1 hsP htP
  rw [Finset.sum_congr rfl (fun m _ => e m), ← Finset.sum_mul, ← Finset.mul_sum, ← hind]
  have hiff := le_B1_iff_cutT (B₁ := B₁) hr hsP hs1
  by_cases h : s₁ ≤ cutT B₁ P r₁
  · rw [if_pos h, if_pos (hiff.mpr h), one_mul]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h')), zero_mul]

theorem removeB1_term4 (P : ℕ) [NeZero P] {r₁ s₁ : ℕ} (hr : 0 < r₁) (hs1 : 1 ≤ s₁)
    (hsP : s₁ < P) (B₁ : ℝ) (A B L' D : Prop) (hL' : L') (g₁ l₁ Y : ℂ) :
    ∑ m : ZMod P, ((P : ℂ)⁻¹ * (fourierKappa P (-m) : ℂ)) *
        (if A ∧ B ∧ L' ∧ D then
          (g₁ * intervalFourier P 1 (cutT B₁ P r₁) (-m) / (fourierKappa P (-m) : ℂ)) *
            (l₁ * ZMod.stdAddChar (m * (s₁ : ZMod P))) * Y else 0) =
      if A ∧ B ∧ ((r₁ * s₁ : ℕ) : ℝ) ≤ B₁ ∧ D then g₁ * l₁ * Y else 0 := by
  have e1 : (A ∧ B ∧ L' ∧ D) ↔ ((A ∧ B ∧ D) ∧ L') := by tauto
  have e2 : (A ∧ B ∧ ((r₁ * s₁ : ℕ) : ℝ) ≤ B₁ ∧ D) ↔
      ((A ∧ B ∧ D) ∧ ((r₁ * s₁ : ℕ) : ℝ) ≤ B₁) := by tauto
  simp only [e1, e2]
  exact removeB1_term P hr hs1 hsP B₁ (A ∧ B ∧ D) L' hL' g₁ l₁ Y

/-- **Step 2 of Lemma 5.1: removal of `r₁s₁ ≤ B₁`.**  If `W₂` with the vacuous constraint
`r₁s₁ ≤ 4RS` is bounded by `T` for all 1-bounded `(r₁,s₁)`-coefficients, then `W₂` with
`r₁s₁ ≤ B₁` is bounded by `(3 + 2 log P) T`, `P = ⌊2S⌋ + 1`. -/
theorem lemma51W2_remove_B1 (α γ₁ l₁ γ₂ l₂ : ℕ → ℂ) (a : ℤ) (d : ℕ)
    (N Q Q' R S H' B₁ B₂ Cl x : ℝ) (𝒩 : Set (ℕ × ℕ)) (hR : 0 ≤ R) (hS : 0 ≤ S) (T : ℝ)
    (hγ : ∀ n, ‖γ₁ n‖ ≤ 1) (hl : ∀ n, ‖l₁ n‖ ≤ 1)
    (hT : ∀ γ' l' : ℕ → ℂ, (∀ n, ‖γ' n‖ ≤ 1) → (∀ n, ‖l' n‖ ≤ 1) →
      ‖lemma51W2 α γ' l' γ₂ l₂ a d N Q Q' R S H' (4 * R * S) B₂ Cl x 𝒩‖ ≤ T) :
    ‖lemma51W2 α γ₁ l₁ γ₂ l₂ a d N Q Q' R S H' B₁ B₂ Cl x 𝒩‖ ≤
      (3 + 2 * Real.log ((⌊2 * S⌋₊ + 1 : ℕ) : ℝ)) * T := by
  set P : ℕ := ⌊2 * S⌋₊ + 1 with hPdef
  have : NeZero P := ⟨by omega⟩
  set γm : ZMod P → ℕ → ℂ := fun m r =>
    γ₁ r * intervalFourier P 1 (cutT B₁ P r) (-m) / (fourierKappa P (-m) : ℂ)
  set lm : ZMod P → ℕ → ℂ := fun m s => l₁ s * ZMod.stdAddChar (m * (s : ZMod P))
  have hγm : ∀ m n, ‖γm m n‖ ≤ 1 := by
    intro m n
    have hk := fourierKappa_pos P (-m)
    have hI := intervalFourier_norm_le_kappa P (t := cutT B₁ P n)
      (by unfold cutT; exact min_le_right _ _) (-m)
    simp only [γm, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
    rw [div_le_one hk]
    calc ‖γ₁ n‖ * ‖intervalFourier P 1 (cutT B₁ P n) (-m)‖ ≤ 1 * fourierKappa P (-m) :=
          mul_le_mul (hγ n) hI (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hlm : ∀ m n, ‖lm m n‖ ≤ 1 := by
    intro m n
    simp only [lm, norm_mul, stdAddChar_norm, mul_one]
    exact hl n
  have key : ∑ m : ZMod P, ((P : ℂ)⁻¹ * (fourierKappa P (-m) : ℂ)) *
      lemma51W2 α (γm m) (lm m) γ₂ l₂ a d N Q Q' R S H' (4 * R * S) B₂ Cl x 𝒩 =
      lemma51W2 α γ₁ l₁ γ₂ l₂ a d N Q Q' R S H' B₁ B₂ Cl x 𝒩 := by
    unfold lemma51W2
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun r₁ hr₁ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun r₂ _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun s₁ hs₁ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun s₂ _ => ?_)
    rw [mem_dyadic hR] at hr₁
    rw [mem_dyadic hS] at hs₁
    have hr0 : 0 < r₁ := by
      have : (0 : ℝ) < r₁ := by linarith [hr₁.1]
      exact_mod_cast this
    have hs0 : 1 ≤ s₁ := by
      have : (0 : ℝ) < s₁ := by linarith [hs₁.1]
      exact_mod_cast this
    have hsP : s₁ < P := by
      have : s₁ ≤ ⌊2 * S⌋₊ := Nat.le_floor hs₁.2
      omega
    have hL' : ((r₁ * s₁ : ℕ) : ℝ) ≤ 4 * R * S := by
      push_cast
      have := mul_le_mul hr₁.2 hs₁.2 (Nat.cast_nonneg _) (by linarith)
      linarith
    have := removeB1_term4 P hr0 hs0 hsP B₁ ((r₁ * s₁).Coprime (a.natAbs * r₂ * s₂))
      ((r₂ * s₂).Coprime (a.natAbs * q * d * r₁ * s₁)) _ (((r₂ * s₂ : ℕ) : ℝ) ≤ B₂) hL'
      (γ₁ r₁) (l₁ s₁)
      (γ₂ r₂ * l₂ s₂ / ((r₁ * r₂ * s₁ * s₂ * q : ℕ) : ℂ) *
        lemma51Inner α a d q r₁ r₂ s₁ s₂ N H' Cl x 𝒩)
    refine Eq.trans ?_ (this.trans ?_)
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      congr 1
      split_ifs
      · simp only [γm, lm]; ring
      · rfl
    · split_ifs
      · ring
      · rfl
  rw [← key]
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT (fun _ => 0) (fun _ => 0) (by simp) (by simp))
  have hP0 : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  have hc : ∀ m : ZMod P, ‖((P : ℂ)⁻¹ * (fourierKappa P (-m) : ℂ))‖ =
      (P : ℝ)⁻¹ * fourierKappa P (-m) := by
    intro m
    rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (fourierKappa_pos P (-m)).le]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m : ZMod P, ‖((P : ℂ)⁻¹ * (fourierKappa P (-m) : ℂ)) *
        lemma51W2 α (γm m) (lm m) γ₂ l₂ a d N Q Q' R S H' (4 * R * S) B₂ Cl x 𝒩‖
      ≤ ∑ m : ZMod P, ((P : ℝ)⁻¹ * fourierKappa P (-m)) * T := by
        refine Finset.sum_le_sum (fun m _ => ?_)
        rw [norm_mul, hc]
        exact mul_le_mul_of_nonneg_left (hT _ _ (hγm m) (hlm m))
          (mul_nonneg (by positivity) (fourierKappa_pos P (-m)).le)
    _ = (P : ℝ)⁻¹ * T * ∑ m : ZMod P, fourierKappa P m := by
        rw [← Finset.sum_mul, ← Finset.mul_sum,
          show ∑ m : ZMod P, fourierKappa P (-m) = ∑ m : ZMod P, fourierKappa P m from
            Equiv.sum_comp (Equiv.neg (ZMod P)) (fourierKappa P)]
        ring
    _ ≤ (P : ℝ)⁻¹ * T * ((P : ℝ) * (3 + 2 * Real.log P)) :=
        mul_le_mul_of_nonneg_left (sum_fourierKappa_le P) (by positivity)
    _ = (3 + 2 * Real.log ((⌊2 * S⌋₊ + 1 : ℕ) : ℝ)) * T := by
        field_simp
        rfl

end

end Goldbach1745928.V7.Lichtman
