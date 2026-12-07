import Goldbach1745928.V7.Lichtman.Lemma51Expand

/-!
# Lemma 5.1, step 6: `W₄ = W_{k=0} + ∑_{y,z} b_{y,z} V(y,z)`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

abbrev Tup := ℕ × ℕ × ℤ × ℤ × ℤ

/-- Tuples `(s₁,s₂,h₁,h₂,f)`. -/
def tupSet (S H' F : ℝ) : Finset Tup :=
  dyadic S ×ˢ dyadic S ×ˢ hRange H' ×ˢ hRange H' ×ˢ hRange F

def tCoef (l : ℕ → ℂ) (η : ℤ → ℂ) (a : ℤ) (t : Tup) : ℂ :=
  if (t.1 * t.2.1).Coprime a.natAbs then
    l t.1 * (starRingEnd ℂ) (l t.2.1) * (η t.2.2.1 * (starRingEnd ℂ) (η t.2.2.2.1)) else 0

def tK (t : Tup) : ℤ := kOf t.1 t.2.1 t.2.2.1 t.2.2.2.1

def tYZ (t : Tup) : ℤ × ℕ := (t.2.2.2.2 * tK t, t.1 * t.2.1)

/-- Lichtman's `b_{y,z}` (with the coefficients `λ'λ̄'` and `(z,a) = 1` included). -/
def bYZ (l : ℕ → ℂ) (η : ℤ → ℂ) (a : ℤ) (S H' F : ℝ) (p : ℤ × ℕ) : ℂ :=
  ∑ t ∈ (tupSet S H' F).filter (fun t => tK t ≠ 0 ∧ tYZ t = p), tCoef l η a t

theorem W4_eq_tup (l : ℕ → ℂ) (η : ℤ → ℂ) (a : ℤ) (S H' F Tb Tc : ℝ) :
    (W4 l η a S H' F Tb Tc : ℂ) =
      ∑ t ∈ tupSet S H' F, tCoef l η a t * Vyz a Tb Tc (tYZ t).1 (tYZ t).2 := by
  rw [W4_expand]
  unfold tupSet
  simp only [Finset.sum_product]
  refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ =>
    Finset.sum_congr rfl (fun h₁ _ => Finset.sum_congr rfl (fun h₂ _ => ?_))))
  unfold tCoef tYZ tK
  simp only
  split_ifs
  · rw [Finset.mul_sum]
  · simp

/-- **Split by `k = 0`.** -/
theorem W4_split (l : ℕ → ℂ) (η : ℤ → ℂ) (a : ℤ) (S H' F Tb Tc : ℝ) :
    (W4 l η a S H' F Tb Tc : ℂ) =
      ∑ t ∈ (tupSet S H' F).filter (fun t => tK t = 0), tCoef l η a t * Vyz a Tb Tc 0 (t.1 * t.2.1) +
      ∑ p ∈ ((tupSet S H' F).filter (fun t => tK t ≠ 0)).image tYZ,
        bYZ l η a S H' F p * Vyz a Tb Tc p.1 p.2 := by
  rw [W4_eq_tup, ← Finset.sum_filter_add_sum_filter_not _ (fun t => tK t = 0)]
  congr 1
  · refine Finset.sum_congr rfl (fun t ht => ?_)
    have : tK t = 0 := (Finset.mem_filter.mp ht).2
    simp [tYZ, this]
  · rw [← Finset.sum_fiberwise_of_maps_to (g := tYZ)
      (t := ((tupSet S H' F).filter (fun t => tK t ≠ 0)).image tYZ)
      (fun t ht => Finset.mem_image_of_mem _ ht)]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    unfold bYZ
    rw [Finset.sum_mul, Finset.filter_filter]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [(Finset.mem_filter.mp ht).2.2]

end

end Goldbach1745928.V7.Lichtman
