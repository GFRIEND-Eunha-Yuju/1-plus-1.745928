import Goldbach1745928.V7.Lichtman.DispersionTotient
import Goldbach1745928.V7.Lichtman.Prop52Proof

/-!
# Lemma 4.7 (Weil route): reciprocity for the `E₁` phase

`e(ah \overline{n}/(qk)) = e(D \overline{q}/n) · e(ah/(nqk))` with `D = -ah\overline{k}` (mod `n`).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

theorem eC_intCast (j : ℤ) : eC (j : ℝ) = 1 := by
  unfold eC
  rw [show 2 * (π : ℂ) * Complex.I * ((j : ℝ) : ℂ) = (j : ℂ) * (2 * π * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I j

theorem eC_int_div (n : ℕ) [NeZero n] (j : ℤ) :
    eC ((j : ℝ) / n) = ZMod.stdAddChar (j : ZMod n) := by
  rw [ZMod.stdAddChar_coe]; unfold eC; push_cast; ring_nf

theorem zmod_inv_mul_inv {n x y : ℕ} (hx : x.Coprime n) (hy : y.Coprime n) :
    ((y : ZMod n))⁻¹ * ((x : ZMod n))⁻¹ = (((x * y : ℕ) : ZMod n))⁻¹ := by
  have h1 := ZMod.coe_mul_inv_eq_one x hx
  have h2 := ZMod.coe_mul_inv_eq_one y hy
  have h3 := ZMod.coe_mul_inv_eq_one (x * y) (Nat.Coprime.mul_left hx hy)
  push_cast at h3 ⊢
  calc ((y : ZMod n))⁻¹ * ((x : ZMod n))⁻¹
      = ((y : ZMod n))⁻¹ * ((x : ZMod n))⁻¹ * ((x : ZMod n) * y * ((x : ZMod n) * y)⁻¹) := by
        rw [h3, mul_one]
    _ = ((x : ZMod n) * (x : ZMod n)⁻¹) * ((y : ZMod n) * (y : ZMod n)⁻¹) *
          ((x : ZMod n) * y)⁻¹ := by ring
    _ = _ := by rw [h1, h2, one_mul, one_mul]

/-- **Reciprocity for the `E₁` phase.** -/
theorem e1_phase_eq {n q k : ℕ} [NeZero n] (hq : 0 < q) (hk : 0 < k)
    (hqn : q.Coprime n) (hkn : k.Coprime n) (c : ℤ) :
    eC ((c : ℝ) * (invMod n (q * k) : ℝ) / ((q * k : ℕ) : ℝ)) =
      reciprocalPhase n (-c * (invMod k n : ℤ)) q *
        eC ((c : ℝ) / ((n : ℝ) * ((q * k : ℕ) : ℝ))) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨j, hj⟩ := bezout_reciprocity hn (Nat.mul_pos hq hk)
    (Nat.Coprime.mul_left hqn hkn).symm
  have hqk : (0 : ℝ) < ((q * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hq hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (c : ℝ) * (invMod n (q * k) : ℝ) / ((q * k : ℕ) : ℝ) =
      ((-c * (invMod (q * k) n : ℤ) : ℤ) : ℝ) / n +
        (c : ℝ) / ((n : ℝ) * ((q * k : ℕ) : ℝ)) + ((c * j : ℤ) : ℝ) := by
    have : (c : ℝ) * (invMod n (q * k) : ℝ) / ((q * k : ℕ) : ℝ) =
        (c : ℝ) * ((invMod n (q * k) : ℝ) / ((q * k : ℕ) : ℝ)) := by ring
    rw [this, show (invMod n (q * k) : ℝ) / ((q * k : ℕ) : ℝ) =
      1 / ((n : ℝ) * ((q * k : ℕ) : ℝ)) + j - (invMod (q * k) n : ℝ) / n by linarith]
    push_cast; ring
  rw [e, eC_add, eC_intCast, mul_one, eC_add, eC_int_div]
  congr 1
  unfold reciprocalPhase
  rw [if_pos ((ZMod.isUnit_iff_coprime q n).mpr hqn)]
  congr 1
  unfold invMod
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_assoc,
    zmod_inv_mul_inv hqn hkn]
  push_cast; ring

open scoped Classical in
/-- The `q`-sum of `E₁` for fixed `k₁ = dρ₁`, `k₂ = dρ₂`, `n₁`, `n₂`, `h`. -/
def qSum (a h : ℤ) (M Q : ℝ) (k₁ k₂ n₁ n₂ : ℕ) : ℂ :=
  ∑ q ∈ (dyadic Q).filter (fun q => q.Coprime a.natAbs),
    if n₁.Coprime (q * k₁) ∧ n₂.Coprime (q * k₂) then
      (1 : ℂ) / ((((q * k₂).totient * (q * k₁) : ℕ)) : ℂ) *
        (psiHat ((h : ℝ) * M / ((q * k₁ : ℕ) : ℝ)) *
          eC ((a : ℝ) * h * (invMod n₁ (q * k₁) : ℝ) / ((q * k₁ : ℕ) : ℝ)))
    else 0

/-- `qSum` as a sum of `fArith × qWeight`. -/
theorem qSum_eq (a h : ℤ) (M Q : ℝ) (k₁ k₂ n₁ n₂ : ℕ) [NeZero n₁] (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (hc₁ : n₁.Coprime k₁) (hc₂ : n₂.Coprime k₂) :
    qSum a h M Q k₁ k₂ n₁ n₂ = (1 / ((k₁ * k₂ : ℕ) : ℂ)) *
      ∑ q ∈ Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊,
        fArith n₁ (-(a * h) * (invMod k₁ n₁ : ℤ)) (a.natAbs * n₁ * n₂) k₂ q *
          qWeight (fun u => psiHat ((h : ℝ) * M / k₁ * u) *
            eC ((a : ℝ) * h / ((n₁ : ℝ) * k₁) * u)) q := by
  unfold qSum dyadic
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hq0 : 0 < q := by have := (Finset.mem_Ioc.mp hq).1; omega
  have hcopA : (q.Coprime a.natAbs ∧ (n₁.Coprime (q * k₁) ∧ n₂.Coprime (q * k₂))) ↔
      q.Coprime (a.natAbs * n₁ * n₂) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right]
    constructor
    · rintro ⟨h1, ⟨h2, _⟩, ⟨h4, _⟩⟩; exact ⟨⟨h1, h2.symm⟩, h4.symm⟩
    · rintro ⟨⟨h1, h2⟩, h4⟩; exact ⟨h1, ⟨h2.symm, hc₁⟩, ⟨h4.symm, hc₂⟩⟩
  unfold fArith
  by_cases hA : q.Coprime (a.natAbs * n₁ * n₂)
  · obtain ⟨h1, h2, h3⟩ := hcopA.mpr hA
    rw [if_pos h1, if_pos ⟨h2, h3⟩, if_pos hA]
    have hqn : q.Coprime n₁ := (Nat.coprime_mul_iff_right.mp h2).1.symm
    rw [show (a : ℝ) * h * (invMod n₁ (q * k₁) : ℝ) / ((q * k₁ : ℕ) : ℝ) =
      ((a * h : ℤ) : ℝ) * (invMod n₁ (q * k₁) : ℝ) / ((q * k₁ : ℕ) : ℝ) by push_cast; ring,
      e1_phase_eq hq0 hk₁ hqn hc₁.symm]
    unfold qWeight
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
    have hk₁' : (0 : ℝ) < k₁ := by exact_mod_cast hk₁
    have hk₂' : (0 : ℝ) < k₂ := by exact_mod_cast hk₂
    have hn₁' : (0 : ℝ) < n₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n₁)
    have hφ : (0 : ℝ) < ((q * k₂).totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq0 hk₂)
    have e1 : (h : ℝ) * M / ((q * k₁ : ℕ) : ℝ) = (h : ℝ) * M / k₁ * (1 / q) := by
      push_cast; field_simp
    have e2 : ((a * h : ℤ) : ℝ) / ((n₁ : ℝ) * ((q * k₁ : ℕ) : ℝ)) =
        (a : ℝ) * h / ((n₁ : ℝ) * k₁) * (1 / q) := by
      push_cast; field_simp
    rw [e1, e2]
    have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    have hk₁c : (k₁ : ℂ) ≠ 0 := by exact_mod_cast hk₁.ne'
    have hk₂c : (k₂ : ℂ) ≠ 0 := by exact_mod_cast hk₂.ne'
    have hφc : ((q * k₂).totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
    push_cast
    field_simp
  · rw [if_neg hA, zero_mul, mul_zero]
    split_ifs with h1 h2
    · exact absurd (hcopA.mp ⟨h1, h2⟩) hA
    · rfl
    · rfl

/-- **Pointwise bound for the `q`-sum** (partial summation + Weil). -/
theorem qSum_bound {δ C B ℓ : ℝ}
    (hB : ∀ ξ, ‖psiHat ξ‖ ≤ B) (hℓ : ∀ ξ η, ‖psiHat ξ - psiHat η‖ ≤ ℓ * |ξ - η|)
    (hC : ∀ (n : ℕ) (_ : NeZero n) (D : ℤ) (A k m u : ℕ), A ≠ 0 → 0 < k →
      ‖∑ q ∈ Ioc m u, fArith n D A k q‖ ≤
        (∑ t ∈ Icc 1 (u * k), 1 / (t.totient : ℝ)) * (A.divisors.card : ℝ) *
          (C * (1 + ((u : ℝ) + 1) / n) * Real.sqrt (n.gcd D.natAbs) *
            (n : ℝ) ^ (1 / 2 + δ : ℝ)))
    (hC0 : 0 ≤ C) (a h : ℤ) (ha : a ≠ 0) (M Q : ℝ) (k₁ k₂ n₁ n₂ : ℕ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hc₁ : n₁.Coprime k₁) (hc₂ : n₂.Coprime k₂) :
    ‖qSum a h M Q k₁ k₂ n₁ n₂‖ ≤ 1 / ((k₁ : ℝ) * k₂) *
      ((∑ t ∈ Icc 1 (⌊2 * Q⌋₊ * k₂), 1 / (t.totient : ℝ)) *
        ((a.natAbs * n₁ * n₂).divisors.card : ℝ) *
        (C * (1 + ((⌊2 * Q⌋₊ : ℝ) + 1) / n₁) *
          Real.sqrt (n₁.gcd (-(a * h) * (invMod k₁ n₁ : ℤ)).natAbs) *
          (n₁ : ℝ) ^ (1 / 2 + δ : ℝ)) *
        (2 * B + (ℓ * |(h : ℝ) * M / k₁| + 2 * π * B * |(a : ℝ) * h / ((n₁ : ℝ) * k₁)|) /
          ((⌊Q⌋₊ + 1 : ℕ) : ℝ)) / ((⌊Q⌋₊ + 1 : ℕ) : ℝ) ^ 2) := by
  have : NeZero n₁ := ⟨hn₁.ne'⟩
  have hA : a.natAbs * n₁ * n₂ ≠ 0 := by
    have := Int.natAbs_ne_zero.mpr ha; positivity
  rw [qSum_eq a h M Q k₁ k₂ n₁ n₂ hk₁ hk₂ hc₁ hc₂, norm_mul]
  have h1 : ‖(1 : ℂ) / ((k₁ * k₂ : ℕ) : ℂ)‖ = 1 / ((k₁ : ℝ) * k₂) := by
    rw [norm_div, norm_one, Complex.norm_natCast]; push_cast; rfl
  rw [h1]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨hΦB, hΦℓ⟩ := phi_bounds hB hℓ ((h : ℝ) * M / k₁) ((a : ℝ) * h / ((n₁ : ℝ) * k₁))
  have hP0 : 0 ≤ (∑ t ∈ Icc 1 (⌊2 * Q⌋₊ * k₂), 1 / (t.totient : ℝ)) *
      ((a.natAbs * n₁ * n₂).divisors.card : ℝ) *
      (C * (1 + ((⌊2 * Q⌋₊ : ℝ) + 1) / n₁) *
        Real.sqrt (n₁.gcd (-(a * h) * (invMod k₁ n₁ : ℤ)).natAbs) *
        (n₁ : ℝ) ^ (1 / 2 + δ : ℝ)) := by
    have : 0 ≤ ∑ t ∈ Icc 1 (⌊2 * Q⌋₊ * k₂), 1 / (t.totient : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    positivity
  refine abel_qWeight _ hΦB hΦℓ _ _ _ hP0 fun u _ hu => (hC n₁ this _ _ k₂ _ u hA hk₂).trans ?_
  have hu' : (u : ℝ) ≤ ⌊2 * Q⌋₊ := by exact_mod_cast hu
  have hs : (∑ t ∈ Icc 1 (u * k₂), 1 / (t.totient : ℝ)) ≤
      ∑ t ∈ Icc 1 (⌊2 * Q⌋₊ * k₂), 1 / (t.totient : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc le_rfl (Nat.mul_le_mul_right _ hu)) fun _ _ _ => by positivity
  have hn₁' : (0 : ℝ) < n₁ := by exact_mod_cast hn₁
  have hs0 : 0 ≤ ∑ t ∈ Icc 1 (u * k₂), 1 / (t.totient : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hf : C * (1 + ((u : ℝ) + 1) / n₁) ≤ C * (1 + ((⌊2 * Q⌋₊ : ℝ) + 1) / n₁) := by
    gcongr
  gcongr

-- PLACEHOLDER_J
end

end Goldbach1745928.V7.Lichtman
