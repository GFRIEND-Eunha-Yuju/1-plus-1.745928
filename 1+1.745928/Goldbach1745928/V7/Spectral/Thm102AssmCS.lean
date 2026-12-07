import Goldbach1745928.V7.Spectral.Thm102AssmDefs

/-!
# Thm 10.2 assembly: Cauchy–Schwarz and counting helpers (owner: yuju)
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral
namespace Thm102S

lemma rsSum_nonneg' (R S : ℝ) {f : ℕ → ℕ → ℝ} (hf : ∀ r s, 0 ≤ f r s) : 0 ≤ rsSum R S f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _ _

lemma rsSum_mul (R S k : ℝ) (f : ℕ → ℕ → ℝ) :
    rsSum R S (fun r s => k * f r s) = k * rsSum R S f := by
  simp [rsSum, Finset.mul_sum]

lemma rsSum_add (R S : ℝ) (f g : ℕ → ℕ → ℝ) :
    rsSum R S (fun r s => f r s + g r s) = rsSum R S f + rsSum R S g := by
  simp [rsSum, Finset.sum_add_distrib]

lemma rsSum_le (R S : ℝ) {f g : ℕ → ℕ → ℝ}
    (h : ∀ r ∈ dyadic R, ∀ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s), f r s ≤ g r s) :
    rsSum R S f ≤ rsSum R S g :=
  Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => h r hr s hs

lemma rsSum_swap (R S : ℝ) (T : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    rsSum R S (fun r s => ∑ n ∈ T, f r s n) = ∑ n ∈ T, rsSum R S (fun r s => f r s n) := by
  unfold rsSum
  rw [Finset.sum_congr rfl (fun r _ => Finset.sum_comm), Finset.sum_comm]

lemma Z0_nonneg (a : ℤ) {C : ℝ} (hC : 0 ≤ C) (M N : ℝ) (r s : ℕ) : 0 ≤ Z0 a C M N r s := by
  unfold Z0 Pk
  apply div_nonneg _ (by linarith)
  positivity

lemma regBd_nonneg {Cb Z Cε μ e M ℓ : ℝ} (hCb : 0 ≤ Cb) (hZ : 0 ≤ Z) (hCε : 0 ≤ Cε)
    (hμ : 0 ≤ μ) (hM : 0 ≤ M) (hℓ : 0 ≤ ℓ) : 0 ≤ regBd Cb Z Cε μ e M ℓ := by
  unfold regBd
  have : 0 < 1 + Z := by linarith
  have : 0 ≤ M ^ (1 + e) := Real.rpow_nonneg hM _
  positivity

lemma w91_nonneg' {Cε e X0 N' ℓ : ℝ} (r s : ℕ) (hCε : 0 ≤ Cε) (hX0 : 0 ≤ X0) (hN' : 0 ≤ N')
    (hℓ : 0 ≤ ℓ) : 0 ≤ w91 Cε e r s X0 N' ℓ := by
  unfold w91
  have h1 : 0 ≤ Real.log ((r * s : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have h2 : 0 ≤ (1 / ((r * s : ℕ) : ℝ) * N' * X0) ^ (7 / 32 : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  have h3 : 0 ≤ (1 / ((r * s : ℕ) : ℝ) * N' ^ (1 + e)) ^ (1 - 7 / 32 : ℝ) :=
    Real.rpow_nonneg (by have := Real.rpow_nonneg hN' (1 + e); positivity) _
  positivity

/-- Cauchy–Schwarz over the `(r,s)` box. -/
lemma rsSum_cs (R S : ℝ) (x y : ℕ → ℕ → ℝ) (hx : ∀ r s, 0 ≤ x r s) (hy : ∀ r s, 0 ≤ y r s) :
    rsSum R S (fun r s => Real.sqrt (x r s) * Real.sqrt (y r s)) ≤
      Real.sqrt (rsSum R S x) * Real.sqrt (rsSum R S y) := by
  unfold rsSum
  have h1 : ∀ r, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
      Real.sqrt (x r s) * Real.sqrt (y r s) ≤
      Real.sqrt (∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s), x r s) *
        Real.sqrt (∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s), y r s) := by
    intro r
    have := Real.sum_mul_le_sqrt_mul_sqrt ((dyadic S).filter (fun s => Nat.Coprime r s))
      (fun s => Real.sqrt (x r s)) (fun s => Real.sqrt (y r s))
    simpa [Real.sq_sqrt (hx r _), Real.sq_sqrt (hy r _)] using this
  refine (Finset.sum_le_sum fun r _ => h1 r).trans ?_
  have := Real.sum_mul_le_sqrt_mul_sqrt (dyadic R)
    (fun r => Real.sqrt (∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s), x r s))
    (fun r => Real.sqrt (∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s), y r s))
  simpa [Real.sq_sqrt (Finset.sum_nonneg fun s _ => hx _ s),
    Real.sq_sqrt (Finset.sum_nonneg fun s _ => hy _ s)] using this

/-- `c √A √x √y = √(c² A x y)` for nonnegative data. -/
lemma mul_sqrt4 {c A x y : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    c * Real.sqrt A * (Real.sqrt x * Real.sqrt y) = Real.sqrt (A * x * y * c ^ 2) := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hA,
    Real.sqrt_sq hc]
  ring

/-- `(1+|τ'|)²(1+|τ|) ≤ (1+|j|)³(1+|k|)³` for `τ' = ω(k-j)`, `τ = ω(j+k)`. -/
lemma tau_weights (j k : ℤ) :
    (1 + |om * (k - j)|) ^ 2 * (1 + |om * (j + k)|) ≤
      (1 + |(j : ℝ)|) ^ 3 * (1 + |(k : ℝ)|) ^ 3 := by
  have hom0 : 0 ≤ om := by unfold om; positivity
  have hom1 : om ≤ 1 := by unfold om; nlinarith [Real.pi_lt_four]
  have hj := abs_nonneg (j : ℝ)
  have hk := abs_nonneg (k : ℝ)
  have h1 : |om * ((k : ℝ) - j)| ≤ |(j : ℝ)| + |(k : ℝ)| := by
    rw [abs_mul, abs_of_nonneg hom0]
    calc om * |(k : ℝ) - j| ≤ 1 * |(k : ℝ) - j| :=
          mul_le_mul_of_nonneg_right hom1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; linarith [abs_sub ((k : ℝ)) j]
  have h2 : |om * ((j : ℝ) + k)| ≤ |(j : ℝ)| + |(k : ℝ)| := by
    rw [abs_mul, abs_of_nonneg hom0]
    calc om * |(j : ℝ) + k| ≤ 1 * |(j : ℝ) + k| :=
          mul_le_mul_of_nonneg_right hom1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact abs_add_le _ _
  have h3 : 1 + |(j : ℝ)| + |(k : ℝ)| ≤ (1 + |(j : ℝ)|) * (1 + |(k : ℝ)|) := by nlinarith
  have hA : 0 ≤ 1 + |om * ((k : ℝ) - j)| := by positivity
  calc (1 + |om * ((k : ℝ) - j)|) ^ 2 * (1 + |om * ((j : ℝ) + k)|)
      ≤ ((1 + |(j : ℝ)|) * (1 + |(k : ℝ)|)) ^ 2 * ((1 + |(j : ℝ)|) * (1 + |(k : ℝ)|)) := by
        gcongr <;> linarith
    _ = _ := by ring

end Thm102S
end Goldbach1745928.V7.Spectral
