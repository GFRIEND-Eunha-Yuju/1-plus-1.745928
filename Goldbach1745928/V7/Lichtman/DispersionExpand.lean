import Goldbach1745928.V7.Lichtman.DispersionWDefs

/-!
# `dispSumX = W - V - V' + U`, `V' = V`, `W = W_good + W_bad`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem kSum_add (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R : ℝ)
    (Φ Ψ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    kSum α c c' a N M Q E F S R (fun ℓ ρ₁ ρ₂ m n₁ n₂ => Φ ℓ ρ₁ ρ₂ m n₁ n₂ + Ψ ℓ ρ₁ ρ₂ m n₁ n₂) =
      kSum α c c' a N M Q E F S R Φ + kSum α c c' a N M Q E F S R Ψ := by
  unfold kSum
  simp only [mul_add, sum_add_distrib]

theorem kSum_neg (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R : ℝ)
    (Φ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    kSum α c c' a N M Q E F S R (fun ℓ ρ₁ ρ₂ m n₁ n₂ => -Φ ℓ ρ₁ ρ₂ m n₁ n₂) =
      -kSum α c c' a N M Q E F S R Φ := by
  unfold kSum
  simp only [mul_neg, sum_neg_distrib]

theorem kSum_congr (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R : ℝ)
    {Φ Ψ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (h : Φ = Ψ) :
    kSum α c c' a N M Q E F S R Φ = kSum α c c' a N M Q E F S R Ψ := by rw [h]

/-- The real inner sum. -/
def innerR (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N S R : ℝ) (q e f m : ℕ) : ℝ :=
  ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, (c e s * c' f r) *
    ∑ n ∈ dyadic N, α n * (indK a (q * (e * f)) (s * r) m n - copK a (q * (e * f)) (s * r) m n)

theorem dispInnerX_eq (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N S R : ℝ) (q e f m : ℕ) :
    dispInnerX α c c' a N S R q e f m = ((innerR α c c' a N S R q e f m : ℝ) : ℂ) := by
  unfold dispInnerX innerR
  push_cast
  apply sum_congr rfl; intro s _; apply sum_congr rfl; intro r _
  congr 1; apply sum_congr rfl; intro n _
  congr 1
  unfold dispWX dispW indK copK
  split_ifs <;> push_cast <;> simp_all [mul_assoc]

theorem sq_sum2 (A B : Finset ℕ) (G : ℕ → ℕ → ℝ) :
    (∑ s ∈ A, ∑ r ∈ B, G s r) ^ 2 =
      ∑ s₁ ∈ A, ∑ r₁ ∈ B, ∑ s₂ ∈ A, ∑ r₂ ∈ B, G s₁ r₁ * G s₂ r₂ := by
  rw [sq, sum_mul_sum]
  apply sum_congr rfl; intro s₁ _
  simp_rw [sum_mul_sum]
  exact sum_comm

theorem swap4 (A B : Finset ℕ) (H : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ s₁ ∈ A, ∑ r₁ ∈ B, ∑ s₂ ∈ A, ∑ r₂ ∈ B, H s₁ r₁ s₂ r₂ =
      ∑ s₁ ∈ A, ∑ r₁ ∈ B, ∑ s₂ ∈ A, ∑ r₂ ∈ B, H s₂ r₂ s₁ r₁ := by
  calc _ = ∑ s₁ ∈ A, ∑ s₂ ∈ A, ∑ r₁ ∈ B, ∑ r₂ ∈ B, H s₁ r₁ s₂ r₂ :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ s₂ ∈ A, ∑ s₁ ∈ A, ∑ r₁ ∈ B, ∑ r₂ ∈ B, H s₁ r₁ s₂ r₂ := sum_comm
    _ = ∑ s₂ ∈ A, ∑ s₁ ∈ A, ∑ r₂ ∈ B, ∑ r₁ ∈ B, H s₁ r₁ s₂ r₂ :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ s₂ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ r₁ ∈ B, H s₁ r₁ s₂ r₂ :=
        sum_congr rfl fun _ _ => sum_comm

theorem innerR_sq (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N S R : ℝ) (q e f m : ℕ) :
    innerR α c c' a N S R q e f m ^ 2 =
      ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
        (c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)) *
          ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ *
            ((indK a (q * (e * f)) (s₁ * r₁) m n₁ - copK a (q * (e * f)) (s₁ * r₁) m n₁) *
              (indK a (q * (e * f)) (s₂ * r₂) m n₂ - copK a (q * (e * f)) (s₂ * r₂) m n₂)) := by
  unfold innerR
  rw [sq_sum2]
  apply sum_congr rfl; intro s₁ _; apply sum_congr rfl; intro r₁ _
  apply sum_congr rfl; intro s₂ _; apply sum_congr rfl; intro r₂ _
  rw [mul_mul_mul_comm, sum_mul_sum]
  congr 1
  apply sum_congr rfl; intro n₁ _
  apply sum_congr rfl; intro n₂ _
  ring

/-- **Expansion**: `dispSumX = W - V - V' + U`. -/
theorem dispSumX_eq (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R : ℝ) :
    dispSumX α c c' a N M Q E F S R =
      kSum α c c' a N M Q E F S R (ΦW a) - kSum α c c' a N M Q E F S R (ΦV a) -
        kSum α c c' a N M Q E F S R (ΦV' a) + kSum α c c' a N M Q E F S R (ΦU a) := by
  have h1 : dispSumX α c c' a N M Q E F S R = kSum α c c' a N M Q E F S R
      (fun ℓ ρ₁ ρ₂ m n₁ n₂ => (indK a ℓ ρ₁ m n₁ - copK a ℓ ρ₁ m n₁) *
        (indK a ℓ ρ₂ m n₂ - copK a ℓ ρ₂ m n₂)) := by
    unfold dispSumX kSum qSetA
    apply sum_congr rfl; intro q _; apply sum_congr rfl; intro e _
    apply sum_congr rfl; intro f _; apply sum_congr rfl; intro m _
    rw [dispInnerX_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, innerR_sq]
  rw [h1]
  have h2 : (fun ℓ ρ₁ ρ₂ m n₁ n₂ => (indK a ℓ ρ₁ m n₁ - copK a ℓ ρ₁ m n₁) *
        (indK a ℓ ρ₂ m n₂ - copK a ℓ ρ₂ m n₂)) =
      (fun ℓ ρ₁ ρ₂ m n₁ n₂ => (ΦW a ℓ ρ₁ ρ₂ m n₁ n₂ + -ΦV a ℓ ρ₁ ρ₂ m n₁ n₂) +
        (-ΦV' a ℓ ρ₁ ρ₂ m n₁ n₂ + ΦU a ℓ ρ₁ ρ₂ m n₁ n₂)) := by
    funext ℓ ρ₁ ρ₂ m n₁ n₂
    unfold ΦW ΦV ΦV' ΦU; ring
  rw [kSum_congr _ _ _ _ _ _ _ _ _ _ _ h2, kSum_add, kSum_add, kSum_add, kSum_neg, kSum_neg]
  ring

/-- `V' = V` (swap `(s₁, r₁, n₁) ↔ (s₂, r₂, n₂)`). -/
theorem kSum_V'_eq (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R : ℝ) :
    kSum α c c' a N M Q E F S R (ΦV' a) = kSum α c c' a N M Q E F S R (ΦV a) := by
  unfold kSum
  apply sum_congr rfl; intro q _; apply sum_congr rfl; intro e _
  apply sum_congr rfl; intro f _; apply sum_congr rfl; intro m _
  congr 1
  rw [swap4]
  apply sum_congr rfl; intro s₁ _; apply sum_congr rfl; intro r₁ _
  apply sum_congr rfl; intro s₂ _; apply sum_congr rfl; intro r₂ _
  rw [show c e s₂ * c' f r₂ * (c e s₁ * c' f r₁) = c e s₁ * c' f r₁ * (c e s₂ * c' f r₂) by ring]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl; intro n₁ _
  apply sum_congr rfl; intro n₂ _
  unfold ΦV ΦV'; ring

/-- `W = W_good + W_bad`. -/
theorem kSum_W_split (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R Cl x : ℝ) :
    kSum α c c' a N M Q E F S R (ΦW a) =
      kSum α c c' a N M Q E F S R (ΦWG a N Cl x) + kSum α c c' a N M Q E F S R (ΦWB a N Cl x) := by
  rw [← kSum_add]
  congr 1
  funext ℓ ρ₁ ρ₂ m n₁ n₂
  unfold ΦWG ΦWB
  split_ifs <;> ring

end

end Goldbach1745928.V7.Lichtman
