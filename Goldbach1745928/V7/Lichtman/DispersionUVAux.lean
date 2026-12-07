import Goldbach1745928.V7.Lichtman.DispersionWDefs
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothMainTerm

/-!
# Helpers for the leaves `LeafU`, `LeafV`: rearrangement of `kSum` and the per-tuple
completion in `m`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

open scoped Classical

/-- The inner `(m, n₁, n₂)`-sum of one tuple. -/
def kInner (α : ℕ → ℝ) (N M : ℝ) (Φ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (ℓ ρ₁ ρ₂ : ℕ) : ℝ :=
  ∑ m ∈ mRange M, psi0 ((m : ℝ) / M) *
    ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ * Φ ℓ ρ₁ ρ₂ m n₁ n₂

/-- `kSum` with the `m`-sum moved inside the tuple sums. -/
theorem kSum_eq_tuples (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R : ℝ)
    (Φ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    kSum α c c' a N M Q E F S R Φ =
      ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
        ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
          (c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)) *
            kInner α N M Φ (q * (e * f)) (s₁ * r₁) (s₂ * r₂) := by
  unfold kSum kInner
  apply sum_congr rfl; intro q _; apply sum_congr rfl; intro e _
  apply sum_congr rfl; intro f _
  simp only [mul_sum]
  refine Finset.sum_comm.trans ?_
  apply sum_congr rfl; intro s₁ _
  refine Finset.sum_comm.trans ?_
  apply sum_congr rfl; intro r₁ _
  refine Finset.sum_comm.trans ?_
  apply sum_congr rfl; intro s₂ _
  refine Finset.sum_comm.trans ?_
  apply sum_congr rfl; intro r₂ _
  apply sum_congr rfl; intro m _
  apply sum_congr rfl; intro n₁ _
  apply sum_congr rfl; intro n₂ _
  ring

theorem abs_sum_le_card_mul {ι : Type*} {s : Finset ι} {g : ι → ℝ} {B : ℝ}
    (h : ∀ i ∈ s, |g i| ≤ B) : |∑ i ∈ s, g i| ≤ s.card * B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have := Finset.sum_le_card_nsmul s (fun i => |g i|) B h
  simpa [nsmul_eq_mul] using this

/-- Generic tuple bound. -/
theorem abs_kSum_sub_le (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R : ℝ)
    (Φ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hc : ∀ e s, |c e s| ≤ 1) (hc' : ∀ f r, |c' f r| ≤ 1)
    (h : ∀ q ∈ qSetA a Q, ∀ e ∈ dyadic E, ∀ f ∈ dyadic F, ∀ s₁ ∈ dyadic S, ∀ r₁ ∈ dyadic R,
      ∀ s₂ ∈ dyadic S, ∀ r₂ ∈ dyadic R, c e s₁ * c' f r₁ * (c e s₂ * c' f r₂) ≠ 0 →
        |kInner α N M Φ (q * (e * f)) (s₁ * r₁) (s₂ * r₂) - X q e f s₁ r₁ s₂ r₂| ≤ B) :
    |kSum α c c' a N M Q E F S R Φ -
        ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
          ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
            (c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)) * X q e f s₁ r₁ s₂ r₂| ≤
      ((qSetA a Q).card * (dyadic E).card * (dyadic F).card * (dyadic S).card *
        (dyadic R).card * (dyadic S).card * (dyadic R).card : ℝ) * B := by
  rw [kSum_eq_tuples]
  simp only [← sum_sub_distrib, ← mul_sub]
  have key : ∀ q ∈ qSetA a Q, ∀ e ∈ dyadic E, ∀ f ∈ dyadic F, ∀ s₁ ∈ dyadic S,
      ∀ r₁ ∈ dyadic R, ∀ s₂ ∈ dyadic S, ∀ r₂ ∈ dyadic R,
      |(c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)) *
        (kInner α N M Φ (q * (e * f)) (s₁ * r₁) (s₂ * r₂) - X q e f s₁ r₁ s₂ r₂)| ≤ B := by
    intro q hq e he f hf s₁ hs₁ r₁ hr₁ s₂ hs₂ r₂ hr₂
    by_cases h0 : c e s₁ * c' f r₁ * (c e s₂ * c' f r₂) = 0
    · rw [h0, zero_mul, abs_zero]; exact hB
    · rw [abs_mul]
      have hl : |c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_mul]
        have := hc e s₁; have := hc' f r₁; have := hc e s₂; have := hc' f r₂
        have h1 := mul_le_one₀ (hc e s₁) (abs_nonneg _) (hc' f r₁)
        have h2 := mul_le_one₀ (hc e s₂) (abs_nonneg _) (hc' f r₂)
        exact mul_le_one₀ h1 (by positivity) h2
      have := h q hq e he f hf s₁ hs₁ r₁ hr₁ s₂ hs₂ r₂ hr₂ h0
      calc _ ≤ 1 * B := mul_le_mul hl this (abs_nonneg _) zero_le_one
        _ = B := one_mul B
  have e : ((qSetA a Q).card * (dyadic E).card * (dyadic F).card * (dyadic S).card *
        (dyadic R).card * (dyadic S).card * (dyadic R).card : ℝ) * B =
      (qSetA a Q).card * ((dyadic E).card * ((dyadic F).card * ((dyadic S).card *
        ((dyadic R).card * ((dyadic S).card * ((dyadic R).card * B)))))) := by ring
  rw [e]
  exact abs_sum_le_card_mul fun q hq => abs_sum_le_card_mul fun e he =>
    abs_sum_le_card_mul fun f hf => abs_sum_le_card_mul fun s₁ hs₁ =>
    abs_sum_le_card_mul fun r₁ hr₁ => abs_sum_le_card_mul fun s₂ hs₂ =>
    abs_sum_le_card_mul fun r₂ hr₂ => key q hq e he f hf s₁ hs₁ r₁ hr₁ s₂ hs₂ r₂ hr₂

theorem ite_mul_ite_sub_le (A B : Prop) [Decidable A] [Decidable B] (u v p p' : ℝ)
    (hu : |u| ≤ p) (hv : |v| ≤ p') :
    |(if A then 0 else u) * (if B then 0 else v) - u * v| ≤
      ((if A then (1 : ℝ) else 0) + (if B then 1 else 0)) * (p * p') := by
  have hp : 0 ≤ p := (abs_nonneg _).trans hu
  have hp' : 0 ≤ p' := (abs_nonneg _).trans hv
  have huv : |u * v| ≤ p * p' := by rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) hp
  have hpp : 0 ≤ p * p' := mul_nonneg hp hp'
  split_ifs <;> simp only [zero_mul, mul_zero, zero_sub, abs_neg, sub_self, abs_zero] <;>
    nlinarith

theorem mem_mRange_of_ne {M : ℝ} (hM : 0 < M) :
    ∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ mRange M := by
  intro m hm
  obtain ⟨h1, h2⟩ := scaledDyadicCutoff_tsupport_subset hM (subset_tsupport _ hm)
  unfold mRange
  rw [Finset.mem_Icc]
  constructor
  · have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  · exact Nat.le_floor h2

theorem psi0_eq_scaled (M : ℝ) (m : ℕ) : psi0 ((m : ℝ) / M) = scaledDyadicCutoff M m := rfl

/-- The `m`-diagonal count. -/
def diagD (M : ℝ) (a : ℤ) (n : ℕ) : ℝ :=
  ∑ m ∈ mRange M, (if ((m * n : ℕ) : ℤ) = a then (1 : ℝ) else 0)

theorem sum_diagD_le {M N : ℝ} (hN : 0 ≤ N) (a : ℤ) :
    ∑ n ∈ dyadic N, diagD M a n ≤ (a.natAbs.divisors.card : ℝ) := by
  unfold diagD
  rw [Finset.sum_comm]
  apply card_mn_eq_le
  · intro m hm; unfold mRange at hm; exact (Finset.mem_Icc.mp hm).1
  · intro n hn
    have := (mem_dyadic hN).mp hn
    have : (0 : ℝ) < n := by linarith [this.1]
    exact_mod_cast this

/-- From pair bounds to the tuple bound. -/
theorem kInner_sub_le (α : ℕ → ℝ) (hα : ∀ n, |α n| ≤ 1) {N : ℝ} (hN : 0 ≤ N) (M : ℝ)
    (Φ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (ℓ ρ₁ ρ₂ : ℕ) (W : ℕ → ℕ → ℝ) {b b' : ℝ}
    (hb : 0 ≤ b) (a : ℤ)
    (h : ∀ n₁ ∈ dyadic N, ∀ n₂ ∈ dyadic N,
      |∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * Φ ℓ ρ₁ ρ₂ m n₁ n₂ - W n₁ n₂| ≤
        b * (diagD M a n₁ + diagD M a n₂) + b') :
    |kInner α N M Φ ℓ ρ₁ ρ₂ - ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ * W n₁ n₂| ≤
      b * (2 * (dyadic N).card * (a.natAbs.divisors.card : ℝ)) +
        ((dyadic N).card * (dyadic N).card : ℝ) * b' := by
  have e : kInner α N M Φ ℓ ρ₁ ρ₂ = ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ *
      ∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * Φ ℓ ρ₁ ρ₂ m n₁ n₂ := by
    unfold kInner
    simp only [mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro n₁ _
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro n₂ _
    apply sum_congr rfl; intro m _
    ring
  rw [e]
  simp only [← sum_sub_distrib, ← mul_sub]
  have hD := sum_diagD_le (M := M) hN a
  calc _ ≤ ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, (b * (diagD M a n₁ + diagD M a n₂) + b') := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n₁ hn₁ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n₂ hn₂ => ?_)
        rw [abs_mul, abs_mul]
        have h1 := mul_le_one₀ (hα n₁) (abs_nonneg _) (hα n₂)
        calc _ ≤ 1 * (b * (diagD M a n₁ + diagD M a n₂) + b') :=
              mul_le_mul h1 (h n₁ hn₁ n₂ hn₂) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
    _ = b * (2 * (dyadic N).card * ∑ n ∈ dyadic N, diagD M a n) +
          ((dyadic N).card * (dyadic N).card : ℝ) * b' := by
        simp only [mul_add, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        ring
    _ ≤ _ := by
        gcongr

/-- The common main term of one tuple. -/
def mainT (M : ℝ) (k₁ k₂ : ℕ) : ℝ :=
  (M * dyadicCutoffMass) * ((k₁ * k₂).totient : ℝ) /
    (((k₁ * k₂ : ℕ) : ℝ) * (k₁.totient : ℝ) * (k₂.totient : ℝ))

/-- `W n₁ n₂ = 1_{(n₁,k₁)=1} 1_{(n₂,k₂)=1} · main`. -/
def mainW (M : ℝ) (k₁ k₂ n₁ n₂ : ℕ) : ℝ :=
  (if n₁.Coprime k₁ then (1 : ℝ) else 0) * (if n₂.Coprime k₂ then (1 : ℝ) else 0) *
    mainT M k₁ k₂

theorem mainT_mul_aCop (α : ℕ → ℝ) (N M : ℝ) (k₁ k₂ : ℕ) :
    mainT M k₁ k₂ * (aCop α N k₁ * aCop α N k₂) =
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ * mainW M k₁ k₂ n₁ n₂ := by
  unfold aCop mainW
  rw [sum_mul_sum, mul_sum]
  apply sum_congr rfl; intro n₁ _
  rw [mul_sum]
  apply sum_congr rfl; intro n₂ _
  split_ifs <;> ring

/-- The uniform coprime error hypothesis (goldbach-lean). -/
def CopErr (Cu : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ, (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
    ∀ q : ℕ, q ≠ 0 →
      |(∑ m ∈ S, if m.Coprime q then scaledDyadicCutoff M m else 0) -
        (M * dyadicCutoffMass) * (q.totient : ℝ) / q| ≤ Cu * q.divisors.card

/-- Pair bound for `U`. -/
theorem pairU {Cu : ℝ} (hCu : CopErr Cu) {M : ℝ} (hM : 0 < M) (a : ℤ) (ℓ ρ₁ ρ₂ n₁ n₂ : ℕ)
    (h1 : ℓ * ρ₁ ≠ 0) (h2 : ℓ * ρ₂ ≠ 0) :
    |∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * ΦU a ℓ ρ₁ ρ₂ m n₁ n₂ -
        mainW M (ℓ * ρ₁) (ℓ * ρ₂) n₁ n₂| ≤
      1 / (((ℓ * ρ₁).totient : ℝ) * ((ℓ * ρ₂).totient : ℝ)) * (diagD M a n₁ + diagD M a n₂) +
        Cu * ((ℓ * ρ₁ * (ℓ * ρ₂)).divisors.card : ℝ) /
          (((ℓ * ρ₁).totient : ℝ) * ((ℓ * ρ₂).totient : ℝ)) := by
  set k₁ := ℓ * ρ₁ with hk₁
  set k₂ := ℓ * ρ₂ with hk₂
  have hφ₁ : (0 : ℝ) < k₁.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero h1)
  have hφ₂ : (0 : ℝ) < k₂.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero h2)
  set x0 : ℕ → ℕ → ℕ → ℝ := fun k n m =>
    if (m * n).Coprime k then 1 / (k.totient : ℝ) else 0 with hx0
  have hx0b : ∀ k n m, |x0 k n m| ≤ 1 / (k.totient : ℝ) := by
    intro k n m; simp only [hx0]; split_ifs
    · rw [abs_of_nonneg (by positivity)]
    · simp only [abs_zero]; positivity
  -- step 1: remove `mn ≠ a`
  have s1 : |∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * ΦU a ℓ ρ₁ ρ₂ m n₁ n₂ -
      ∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * (x0 k₁ n₁ m * x0 k₂ n₂ m)| ≤
      1 / ((k₁.totient : ℝ) * (k₂.totient : ℝ)) * (diagD M a n₁ + diagD M a n₂) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold diagD
    rw [← sum_add_distrib, mul_sum]
    apply sum_le_sum; intro m _
    rw [← mul_sub, abs_mul, abs_of_nonneg (psi0_nonneg _)]
    have := ite_mul_ite_sub_le (((m * n₁ : ℕ) : ℤ) = a) (((m * n₂ : ℕ) : ℤ) = a)
      (x0 k₁ n₁ m) (x0 k₂ n₂ m) _ _ (hx0b k₁ n₁ m) (hx0b k₂ n₂ m)
    have hp1 : psi0 ((m : ℝ) / M) ≤ 1 := dyadicCutoff_le_one _
    have e : ΦU a ℓ ρ₁ ρ₂ m n₁ n₂ = (if ((m * n₁ : ℕ) : ℤ) = a then 0 else x0 k₁ n₁ m) *
        (if ((m * n₂ : ℕ) : ℤ) = a then 0 else x0 k₂ n₂ m) := rfl
    rw [e]
    have hnn : 0 ≤ |(if ((m * n₁ : ℕ) : ℤ) = a then 0 else x0 k₁ n₁ m) *
        (if ((m * n₂ : ℕ) : ℤ) = a then 0 else x0 k₂ n₂ m) - x0 k₁ n₁ m * x0 k₂ n₂ m| :=
      abs_nonneg _
    calc _ ≤ 1 * |(if ((m * n₁ : ℕ) : ℤ) = a then 0 else x0 k₁ n₁ m) *
        (if ((m * n₂ : ℕ) : ℤ) = a then 0 else x0 k₂ n₂ m) - x0 k₁ n₁ m * x0 k₂ n₂ m| :=
          mul_le_mul_of_nonneg_right hp1 hnn
      _ ≤ _ := by
        rw [one_mul]; refine this.trans (le_of_eq ?_)
        rw [one_div_mul_one_div]; ring
  -- step 2: factor the coprimality
  have s2 : ∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * (x0 k₁ n₁ m * x0 k₂ n₂ m) =
      (if n₁.Coprime k₁ then (1 : ℝ) else 0) * (if n₂.Coprime k₂ then (1 : ℝ) else 0) *
        (1 / ((k₁.totient : ℝ) * (k₂.totient : ℝ))) *
        ∑ m ∈ mRange M, (if m.Coprime (k₁ * k₂) then scaledDyadicCutoff M m else 0) := by
    rw [mul_sum]
    apply sum_congr rfl; intro m _
    rw [psi0_eq_scaled]
    simp only [hx0, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
    by_cases a1 : m.Coprime k₁ <;> by_cases a2 : m.Coprime k₂ <;>
      by_cases b1 : n₁.Coprime k₁ <;> by_cases b2 : n₂.Coprime k₂ <;>
      split_ifs <;> first | ring1 | (exfalso; tauto)
  have hmain : mainW M k₁ k₂ n₁ n₂ =
      (if n₁.Coprime k₁ then (1 : ℝ) else 0) * (if n₂.Coprime k₂ then (1 : ℝ) else 0) *
        (1 / ((k₁.totient : ℝ) * (k₂.totient : ℝ))) *
        ((M * dyadicCutoffMass) * ((k₁ * k₂).totient : ℝ) / ((k₁ * k₂ : ℕ) : ℝ)) := by
    unfold mainW mainT
    field_simp
  have s3 := hCu M hM (mRange M) (mem_mRange_of_ne hM) (k₁ * k₂) (Nat.mul_ne_zero h1 h2)
  have hI : |(if n₁.Coprime k₁ then (1 : ℝ) else 0) * (if n₂.Coprime k₂ then (1 : ℝ) else 0) *
      (1 / ((k₁.totient : ℝ) * (k₂.totient : ℝ)))| ≤ 1 / ((k₁.totient : ℝ) * (k₂.totient : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k₁.totient : ℝ) * (k₂.totient : ℝ)))]
    apply mul_le_of_le_one_left (by positivity)
    rw [abs_mul]; split_ifs <;> simp
  have s4 : |∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * (x0 k₁ n₁ m * x0 k₂ n₂ m) -
      mainW M k₁ k₂ n₁ n₂| ≤
      Cu * ((k₁ * k₂).divisors.card : ℝ) / ((k₁.totient : ℝ) * (k₂.totient : ℝ)) := by
    rw [s2, hmain, ← mul_sub, abs_mul]
    calc _ ≤ 1 / ((k₁.totient : ℝ) * (k₂.totient : ℝ)) * (Cu * ((k₁ * k₂).divisors.card : ℝ)) :=
          mul_le_mul hI s3 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  calc _ ≤ |∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * ΦU a ℓ ρ₁ ρ₂ m n₁ n₂ -
        ∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * (x0 k₁ n₁ m * x0 k₂ n₂ m)| +
        |∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * (x0 k₁ n₁ m * x0 k₂ n₂ m) -
          mainW M k₁ k₂ n₁ n₂| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add s1 s4

/-- The uniform progression error hypothesis (goldbach-lean). -/
def ProgErr (Cv : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ, (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
    ∀ q r n : ℕ, 0 < q → r ≠ 0 → n.Coprime q → ∀ a : ℤ, Int.gcd a q = 1 →
      |(∑ m ∈ S, if m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
          then scaledDyadicCutoff M m else 0) -
        (M * dyadicCutoffMass / q) *
          ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
            (ArithmeticFunction.moebius d : ℝ) / d| ≤ Cv * r.divisors.card

theorem ProgErr.nonneg {Cv : ℝ} (hCv : ProgErr Cv) : 0 ≤ Cv := by
  have h := hCv 1 one_pos (mRange 1) (mem_mRange_of_ne one_pos) 1 1 0 one_pos one_ne_zero
    (Nat.coprime_one_right _) 0 (by simp)
  simp only [Nat.divisors_one, card_singleton, Nat.cast_one, mul_one] at h
  exact (abs_nonneg _).trans h

theorem not_modEq_of_not_coprime {k n m : ℕ} {a : ℤ} (hka : k.Coprime a.natAbs)
    (hn : ¬ n.Coprime k) : ¬ Int.ModEq (k : ℤ) ((m : ℤ) * n) a := by
  intro hc
  obtain ⟨p, hp, hpn, hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have h1 : (p : ℤ) ∣ a - (m : ℤ) * n := (Int.natCast_dvd_natCast.mpr hpk).trans hc.dvd
  have h2 : (p : ℤ) ∣ (m : ℤ) * n := Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpn) _
  have h3 : (p : ℤ) ∣ a := by have := dvd_add h1 h2; rwa [sub_add_cancel] at this
  have hpa : p ∣ a.natAbs := Int.natCast_dvd.mp h3
  have := Nat.le_of_dvd one_pos (hka ▸ Nat.dvd_gcd hpk hpa)
  exact absurd hp.one_lt (by omega)

/-- Pair bound for `V`. -/
theorem pairV {Cv : ℝ} (hCv : ProgErr Cv) {M : ℝ} (hM : 0 < M) (a : ℤ) (ℓ ρ₁ ρ₂ n₁ n₂ : ℕ)
    (h1 : ℓ * ρ₁ ≠ 0) (h2 : ℓ * ρ₂ ≠ 0) (hka : (ℓ * ρ₁).Coprime a.natAbs) :
    |∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * ΦV a ℓ ρ₁ ρ₂ m n₁ n₂ -
        mainW M (ℓ * ρ₁) (ℓ * ρ₂) n₁ n₂| ≤
      1 / ((ℓ * ρ₂).totient : ℝ) * (diagD M a n₁ + diagD M a n₂) +
        Cv * ((ℓ * ρ₂).divisors.card : ℝ) / ((ℓ * ρ₂).totient : ℝ) := by
  set k₁ := ℓ * ρ₁ with hk₁
  set k₂ := ℓ * ρ₂ with hk₂
  have hφ₁ : (0 : ℝ) < k₁.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero h1)
  have hφ₂ : (0 : ℝ) < k₂.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero h2)
  set x0 : ℕ → ℕ → ℕ → ℝ := fun k n m =>
    if (m * n).Coprime k then 1 / (k.totient : ℝ) else 0 with hx0
  set y0 : ℕ → ℝ := fun m =>
    if ((m * n₁ : ℕ) : ℤ) ≡ a [ZMOD ((k₁ : ℕ) : ℤ)] then 1 else 0 with hy0
  have hx0b : ∀ k n m, |x0 k n m| ≤ 1 / (k.totient : ℝ) := by
    intro k n m; simp only [hx0]; split_ifs
    · rw [abs_of_nonneg (by positivity)]
    · simp only [abs_zero]; positivity
  have hy0b : ∀ m, |y0 m| ≤ 1 := by
    intro m; simp only [hy0]; split_ifs <;> simp
  have s1 : |∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * ΦV a ℓ ρ₁ ρ₂ m n₁ n₂ -
      ∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * (y0 m * x0 k₂ n₂ m)| ≤
      1 / (k₂.totient : ℝ) * (diagD M a n₁ + diagD M a n₂) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold diagD
    rw [← sum_add_distrib, mul_sum]
    apply sum_le_sum; intro m _
    rw [← mul_sub, abs_mul, abs_of_nonneg (psi0_nonneg _)]
    have := ite_mul_ite_sub_le (((m * n₁ : ℕ) : ℤ) = a) (((m * n₂ : ℕ) : ℤ) = a)
      (y0 m) (x0 k₂ n₂ m) _ _ (hy0b m) (hx0b k₂ n₂ m)
    have hp1 : psi0 ((m : ℝ) / M) ≤ 1 := dyadicCutoff_le_one _
    have e : ΦV a ℓ ρ₁ ρ₂ m n₁ n₂ = (if ((m * n₁ : ℕ) : ℤ) = a then 0 else y0 m) *
        (if ((m * n₂ : ℕ) : ℤ) = a then 0 else x0 k₂ n₂ m) := rfl
    rw [e]
    calc _ ≤ 1 * |(if ((m * n₁ : ℕ) : ℤ) = a then 0 else y0 m) *
        (if ((m * n₂ : ℕ) : ℤ) = a then 0 else x0 k₂ n₂ m) - y0 m * x0 k₂ n₂ m| :=
          mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
      _ ≤ _ := by
        rw [one_mul]; refine this.trans (le_of_eq ?_)
        ring
  have s2 : ∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * (y0 m * x0 k₂ n₂ m) =
      (if n₂.Coprime k₂ then (1 : ℝ) else 0) * (1 / (k₂.totient : ℝ)) *
        ∑ m ∈ mRange M, (if m.Coprime k₂ ∧ Int.ModEq (k₁ : ℤ) ((m : ℤ) * n₁) a
          then scaledDyadicCutoff M m else 0) := by
    rw [mul_sum]
    apply sum_congr rfl; intro m _
    rw [psi0_eq_scaled]
    simp only [hx0, hy0, Nat.coprime_mul_iff_left, Nat.cast_mul]
    split_ifs <;> first | ring1 | (exfalso; tauto)
  have s4 : |∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * (y0 m * x0 k₂ n₂ m) -
      mainW M k₁ k₂ n₁ n₂| ≤ Cv * (k₂.divisors.card : ℝ) / (k₂.totient : ℝ) := by
    rw [s2]
    by_cases hn₁ : n₁.Coprime k₁
    · have hg : Int.gcd a (k₁ : ℤ) = 1 := by
        rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]; exact hka.symm
      have s3 := hCv M hM (mRange M) (mem_mRange_of_ne hM) k₁ k₂ n₁ (Nat.pos_of_ne_zero h1) h2
        hn₁ a hg
      have hd := MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.restricted_moebius_density
        h1 h2
      have hmain : mainW M k₁ k₂ n₁ n₂ = (if n₂.Coprime k₂ then (1 : ℝ) else 0) *
          (1 / (k₂.totient : ℝ)) * ((M * dyadicCutoffMass / k₁) *
            ∑ d ∈ k₂.divisors.filter (fun d ↦ d.Coprime k₁),
              (ArithmeticFunction.moebius d : ℝ) / d) := by
        rw [div_mul_eq_mul_div, mul_div_assoc, hd]
        unfold mainW mainT
        rw [if_pos hn₁]
        field_simp
      rw [hmain, ← mul_sub, abs_mul]
      have hI : |(if n₂.Coprime k₂ then (1 : ℝ) else 0) * (1 / (k₂.totient : ℝ))| ≤
          1 / (k₂.totient : ℝ) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (k₂.totient : ℝ))]
        apply mul_le_of_le_one_left (by positivity)
        split_ifs <;> simp
      calc _ ≤ 1 / (k₂.totient : ℝ) * (Cv * (k₂.divisors.card : ℝ)) :=
            mul_le_mul hI s3 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    · have hz : ∑ m ∈ mRange M, (if m.Coprime k₂ ∧ Int.ModEq (k₁ : ℤ) ((m : ℤ) * n₁) a
          then scaledDyadicCutoff M m else 0) = 0 := by
        apply sum_eq_zero; intro m _
        rw [if_neg]
        exact fun h => not_modEq_of_not_coprime hka hn₁ h.2
      have hw : mainW M k₁ k₂ n₁ n₂ = 0 := by unfold mainW; rw [if_neg hn₁]; ring
      rw [hz, hw]
      simp only [mul_zero, sub_zero, abs_zero]
      have := hCv.nonneg
      positivity
  calc _ ≤ |∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * ΦV a ℓ ρ₁ ρ₂ m n₁ n₂ -
        ∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * (y0 m * x0 k₂ n₂ m)| +
        |∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * (y0 m * x0 k₂ n₂ m) -
          mainW M k₁ k₂ n₁ n₂| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add s1 s4

-- PLACEHOLDER_1

end

end Goldbach1745928.V7.Lichtman
