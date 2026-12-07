import Goldbach1745928.V7.Spectral.Kloosterman

/-!
# P3 leaf: Cauchy–Schwarz and expansion (spec1)

For `L n = ∑_{m∈M} u m S(m,n;c) e(θ' √m √n)` and real weights `η` on a range `R`:
`∑_{n∈R} η n |L n|² = ∑_{m₁,m₂} u m₁ ū m₂ ∑_{x₁,x₂} e((m₁x₁ - m₂x₂)/c) · C(x̄₁ - x̄₂, θ'(√m₁ - √m₂))`
with `C(k, β) = ∑_{n∈R} η n e(nk/c + β√n)`.
-/

open Finset Complex

namespace Goldbach1745928.V7.Spectral.P3

/-- Coprime residues. -/
def unitsBelow (c : ℕ) : Finset ℕ := (range c).filter (fun x => Nat.Coprime x c)

noncomputable def Lsum (c : ℕ) (θ' : ℝ) (M : Finset ℤ) (u : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ m ∈ M, u m * kloosterman m n c * eAdd (θ' * Real.sqrt m * Real.sqrt n)

noncomputable def Csum (c : ℕ) (R : Finset ℤ) (η : ℤ → ℝ) (k : ℤ) (β : ℝ) : ℂ :=
  ∑ n ∈ R, (η n : ℂ) * eAdd ((n : ℝ) * k / c + β * Real.sqrt n)

lemma conj_eAdd (t : ℝ) : (starRingEnd ℂ) (eAdd t) = eAdd (-t) := by
  rw [eAdd, eAdd, ← Complex.exp_conj]; congr 1; simp [map_mul, Complex.conj_ofReal, map_ofNat]

lemma Lsum_eq (c : ℕ) (θ' : ℝ) (M : Finset ℤ) (u : ℤ → ℂ) (n : ℤ) :
    Lsum c θ' M u n = ∑ m ∈ M, ∑ x ∈ unitsBelow c, u m *
      eAdd (((m : ℝ) * x + (n : ℝ) * (invMod x c : ℝ)) / c + θ' * Real.sqrt m * Real.sqrt n) := by
  unfold Lsum kloosterman unitsBelow
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Kl.eAdd_add]; ring

lemma conj_Lsum_eq (c : ℕ) (θ' : ℝ) (M : Finset ℤ) (u : ℤ → ℂ) (n : ℤ) :
    (starRingEnd ℂ) (Lsum c θ' M u n) = ∑ m ∈ M, ∑ x ∈ unitsBelow c, (starRingEnd ℂ) (u m) *
      eAdd (-((((m : ℝ) * x + (n : ℝ) * (invMod x c : ℝ)) / c +
        θ' * Real.sqrt m * Real.sqrt n))) := by
  rw [Lsum_eq, map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_mul, conj_eAdd]

lemma pointwise_expand (c : ℕ) (θ' : ℝ) (M : Finset ℤ) (u : ℤ → ℂ) (n : ℤ) (w : ℂ) :
    w * (Lsum c θ' M u n * (starRingEnd ℂ) (Lsum c θ' M u n)) =
      ∑ m1 ∈ M, ∑ m2 ∈ M, ∑ x1 ∈ unitsBelow c, ∑ x2 ∈ unitsBelow c,
        u m1 * (starRingEnd ℂ) (u m2) * eAdd (((m1 : ℝ) * x1 - (m2 : ℝ) * x2) / c) *
          (w * eAdd ((n : ℝ) * (((invMod x1 c : ℤ) - (invMod x2 c : ℤ) : ℤ) : ℝ) / c +
            θ' * (Real.sqrt m1 - Real.sqrt m2) * Real.sqrt n)) := by
  rw [conj_Lsum_eq, Lsum_eq, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun m1 _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun m2 _ => sum_congr rfl fun x1 _ => sum_congr rfl fun x2 _ => ?_
  have e : eAdd (((m1 : ℝ) * x1 + (n : ℝ) * (invMod x1 c : ℝ)) / c +
        θ' * Real.sqrt m1 * Real.sqrt n) *
      eAdd (-((((m2 : ℝ) * x2 + (n : ℝ) * (invMod x2 c : ℝ)) / c +
        θ' * Real.sqrt m2 * Real.sqrt n))) =
      eAdd (((m1 : ℝ) * x1 - (m2 : ℝ) * x2) / c) *
        eAdd ((n : ℝ) * (((invMod x1 c : ℤ) - (invMod x2 c : ℤ) : ℤ) : ℝ) / c +
          θ' * (Real.sqrt m1 - Real.sqrt m2) * Real.sqrt n) := by
    rw [← Kl.eAdd_add, ← Kl.eAdd_add]; congr 1; push_cast; ring
  calc w * (u m1 * eAdd (((m1 : ℝ) * x1 + (n : ℝ) * (invMod x1 c : ℝ)) / c +
        θ' * Real.sqrt m1 * Real.sqrt n) * ((starRingEnd ℂ) (u m2) *
      eAdd (-((((m2 : ℝ) * x2 + (n : ℝ) * (invMod x2 c : ℝ)) / c +
        θ' * Real.sqrt m2 * Real.sqrt n)))))
      = u m1 * (starRingEnd ℂ) (u m2) * w * (eAdd (((m1 : ℝ) * x1 + (n : ℝ) *
        (invMod x1 c : ℝ)) / c + θ' * Real.sqrt m1 * Real.sqrt n) *
      eAdd (-((((m2 : ℝ) * x2 + (n : ℝ) * (invMod x2 c : ℝ)) / c +
        θ' * Real.sqrt m2 * Real.sqrt n)))) := by ring
    _ = _ := by rw [e]; ring

theorem expand_eq (c : ℕ) (θ' : ℝ) (M R : Finset ℤ) (u : ℤ → ℂ) (η : ℤ → ℝ) :
    ∑ n ∈ R, (η n : ℂ) * (Lsum c θ' M u n * (starRingEnd ℂ) (Lsum c θ' M u n)) =
      ∑ m1 ∈ M, ∑ m2 ∈ M, u m1 * (starRingEnd ℂ) (u m2) *
        ∑ x1 ∈ unitsBelow c, ∑ x2 ∈ unitsBelow c,
          eAdd (((m1 : ℝ) * x1 - (m2 : ℝ) * x2) / c) *
            Csum c R η ((invMod x1 c : ℤ) - (invMod x2 c : ℤ))
              (θ' * (Real.sqrt m1 - Real.sqrt m2)) := by
  simp_rw [pointwise_expand]
  rw [sum_comm]; refine sum_congr rfl fun m1 _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun m2 _ => ?_
  rw [mul_sum, sum_comm]; refine sum_congr rfl fun x1 _ => ?_
  rw [mul_sum, sum_comm]; refine sum_congr rfl fun x2 _ => ?_
  unfold Csum
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  ring

end Goldbach1745928.V7.Spectral.P3
