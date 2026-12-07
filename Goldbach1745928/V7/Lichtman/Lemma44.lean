import Goldbach1745928.V7.Lichtman.Lemma51

/-!
# Lichtman, Lemma 4.4 (= Maynard [29, Lemma 10.11]): split into two analytic inputs

`LichtmanLemma44` follows from
* `DivisorAPBound`: a Brun–Titchmarsh bound for `τ(b)^B` in progressions to moduli
  `q ≤ 2x^{1-ε}` (a weak form of Shiu's theorem, `x (log x)^k / q`);
* `SmoothModuliRecip`: moduli `q ∼ Q` with `z₀`-smooth part `> y₀` have
  `∑ 1/φ(q) ≪_A (log x)^{-A}` (Rankin's trick plus Mertens).
The reduction `lichtmanLemma44_of_parts` is proved here (trivial bound per modulus).
Neither input is in goldbach-lean or Mathlib (grepped: no Brun–Titchmarsh/Shiu).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- `τ(b)^B`. -/
def tauPow (B : ℝ) (b : ℕ) : ℝ := ((b.divisors.card : ℕ) : ℝ) ^ B

theorem tauPow_nonneg (B : ℝ) (b : ℕ) : 0 ≤ tauPow B b :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- `∑_{b ≤ x, b ≡ c (q)} τ(b)^B`. -/
def apSum (B x : ℝ) (q : ℕ) (c : ℤ) : ℝ :=
  ∑ b ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun b : ℕ => (b : ℤ) ≡ c [ZMOD (q : ℤ)]), tauPow B b

/-- Brun–Titchmarsh for `τ^B` (consequence of Shiu's theorem, weakened from `x/φ(q)` to
`x (log x)^k / q`). -/
def DivisorAPBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 < B → ∃ K X₀ : ℝ, ∃ k : ℕ, 0 ≤ K ∧ ∀ x : ℝ, X₀ ≤ x →
  ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ 2 * x ^ (1 - ε) → ∀ c : ℤ, IsCoprime c (q : ℤ) →
    apSum B x q c ≤ K * x * Real.log x ^ k / q

/-- Rankin bound for moduli with a large smooth part. -/
def SmoothModuliRecip : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
    ∑ q ∈ (dyadic Q).filter
        (fun q => x ^ (1 / Real.log (Real.log x)) < (smoothPart q (z0 x) : ℝ)),
      (1 : ℝ) / q.totient ≤ K / Real.log x ^ A

/-- Pointwise bound for the weight in Lemma 4.4. -/
theorem norm_indicator_sub_le (P R : Prop) [Decidable P] [Decidable R] {φ : ℝ} (hφ : 0 < φ) :
    ‖((if P then 1 else 0 : ℂ) - (if R then 1 else 0 : ℂ) / (φ : ℂ))‖ ≤
      (if P then 1 else 0 : ℝ) + 1 / φ := by
  have h1 : ‖(if P then 1 else 0 : ℂ)‖ = (if P then 1 else 0 : ℝ) := by
    split_ifs <;> simp
  have h2 : ‖(if R then 1 else 0 : ℂ) / (φ : ℂ)‖ ≤ 1 / φ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hφ.le]
    gcongr
    split_ifs <;> simp
  exact (norm_sub_le _ _).trans (by rw [h1]; linarith)

/-- Trivial bound for one modulus: `≤ ∑_{b≡c} τ^B + φ(q)⁻¹ ∑_b τ^B`. -/
theorem modulus_trivial_bound (B x : ℝ) (q : ℕ) (hq : 0 < q) (c : ℤ) (γ : ℕ → ℂ)
    (hγ : ∀ b, ‖γ b‖ ≤ ((b.divisors.card : ℝ)) ^ B) :
    ‖∑ b ∈ Finset.Icc 1 ⌊x⌋₊, γ b *
        ((if (b : ℤ) ≡ c [ZMOD (q : ℤ)] then 1 else 0) -
          (if b.Coprime q then 1 else 0) / (q.totient : ℂ))‖ ≤
      apSum B x q c + (1 / (q.totient : ℝ)) * apSum B x 1 1 := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  refine (norm_sum_le _ _).trans ?_
  have key : ∀ b ∈ Finset.Icc 1 ⌊x⌋₊, ‖γ b *
        ((if (b : ℤ) ≡ c [ZMOD (q : ℤ)] then 1 else 0) -
          (if b.Coprime q then 1 else 0) / (q.totient : ℂ))‖ ≤
      (if (b : ℤ) ≡ c [ZMOD (q : ℤ)] then tauPow B b else 0) +
        (1 / (q.totient : ℝ)) * tauPow B b := by
    intro b _
    rw [norm_mul]
    have hγb : ‖γ b‖ ≤ tauPow B b := hγ b
    have hw := norm_indicator_sub_le ((b : ℤ) ≡ c [ZMOD (q : ℤ)]) (b.Coprime q) hφ
    have e : ((q.totient : ℝ) : ℂ) = (q.totient : ℂ) := by norm_cast
    rw [e] at hw
    have ht := tauPow_nonneg B b
    calc ‖γ b‖ * _ ≤ tauPow B b * ((if (b : ℤ) ≡ c [ZMOD (q : ℤ)] then 1 else 0 : ℝ) +
          1 / (q.totient : ℝ)) := mul_le_mul hγb hw (norm_nonneg _) ht
      _ = _ := by split_ifs <;> ring
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  unfold apSum
  rw [show (Finset.Icc 1 ⌊x⌋₊).filter (fun b : ℕ => (b : ℤ) ≡ 1 [ZMOD ((1 : ℕ) : ℤ)]) =
      Finset.Icc 1 ⌊x⌋₊ from
    Finset.filter_true_of_mem (fun b _ => by rw [Nat.cast_one]; exact Int.modEq_one)]

/-- **Lemma 4.4 from the two analytic inputs.** -/
theorem lichtmanLemma44_of_parts (h1 : DivisorAPBound) (h2 : SmoothModuliRecip) :
    LichtmanLemma44 := by
  intro ε hε A B hA hB
  obtain ⟨K1, X1, k, hK1, hap⟩ := h1 ε hε B hB
  obtain ⟨K2, X2, hsm⟩ := h2 (A + k) (by positivity)
  refine ⟨2 * K1 * K2, max (max X1 X2) 3, fun x hx Q hQ hQx γ hγ => ?_⟩
  have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hxpos : 0 < x := by linarith
  have hxe : 1 < x ^ (1 - ε) := lt_of_le_of_lt hQ hQx
  have hQle : Q ≤ x := by
    have : x ^ (1 - ε) ≤ x := by
      calc x ^ (1 - ε) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = x := Real.rpow_one x
    linarith
  have hsum := hsm x hx2 Q hQ hQle
  have hM : 0 ≤ K1 * x * Real.log x ^ k :=
    mul_nonneg (mul_nonneg hK1 hxpos.le) (pow_nonneg hLpos.le k)
  have hall : apSum B x 1 1 ≤ K1 * x * Real.log x ^ k := by
    have := hap x hx1 1 le_rfl (by push_cast; linarith) 1 isCoprime_one_left
    simpa using this
  have hper : ∀ q ∈ (dyadic Q).filter
      (fun q => x ^ (1 / Real.log (Real.log x)) < (smoothPart q (z0 x) : ℝ)),
      (⨆ c : {c : ℤ // IsCoprime c (q : ℤ)}, ‖∑ b ∈ Finset.Icc 1 ⌊x⌋₊, γ b *
          ((if (b : ℤ) ≡ c.1 [ZMOD (q : ℤ)] then 1 else 0) -
            (if b.Coprime q then 1 else 0) / (q.totient : ℂ))‖) ≤
        (2 * (K1 * x * Real.log x ^ k)) * (1 / (q.totient : ℝ)) := by
    intro q hq
    rw [Finset.mem_filter, mem_dyadic (by linarith)] at hq
    obtain ⟨⟨hq1, hq2⟩, _⟩ := hq
    have hqR : (0 : ℝ) < q := by linarith
    have hqpos : 0 < q := by exact_mod_cast hqR
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hqpos
    have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hq2' : (q : ℝ) ≤ 2 * x ^ (1 - ε) := by linarith
    refine Real.iSup_le (fun c => ?_) (by positivity)
    refine (modulus_trivial_bound B x q hqpos c.1 γ hγ).trans ?_
    have hc := hap x hx1 q (Nat.succ_le_of_lt hqpos) hq2' c.1 c.2
    have h3 : K1 * x * Real.log x ^ k / q ≤ K1 * x * Real.log x ^ k * (1 / q.totient) := by
      rw [← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_left hM hφ hφq
    have h4 : (1 / (q.totient : ℝ)) * apSum B x 1 1 ≤
        K1 * x * Real.log x ^ k * (1 / q.totient) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hall (by positivity)
    linarith
  refine (Finset.sum_le_sum hper).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
  have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hLpos A
  have hLk : 0 < Real.log x ^ k := pow_pos hLpos k
  rw [Real.rpow_add hLpos, Real.rpow_natCast]
  field_simp

end

end Goldbach1745928.V7.Lichtman
