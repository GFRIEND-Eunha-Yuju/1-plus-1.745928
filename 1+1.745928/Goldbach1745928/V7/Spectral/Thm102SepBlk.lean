import Goldbach1745928.V7.Spectral.Thm102SepSum

/-!
# Spectral layer, Theorem 10.2: the `(j,k)` term as Kuznetsov-ready forms (owner: yuju)

For fixed `(j,k)`, `α_j β_k ∑_ℓ ∑_{r,s} √r · blk(…)` is the finite sum over `(ℓ,r,s,m,n,c)` of
the terms of `term_hasSum` times the arithmetic prefactor (plan step 7: `kloostermanSide_cusp`
backwards, with `Cmax = ⌊8C⌋`).
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- The `(j,k)` term attached to `(ℓ,r,s,m,n,c)`. -/
def Gt (α β : ℤ → ℂ) (b : ℕ → ℕ → ℕ → ℂ) (w : ℝ → ℝ → ℝ → ℂ) (sgn a : ℤ) (C M N : ℝ)
    (ℓ r s m n c : ℕ) (p : ℤ × ℤ) : ℂ :=
  (b n r s * w n r s * (1 / ((s : ℂ) * c)) *
      kloosterman ((m * invMod r (s * c) : ℕ) : ℤ) (sgn * a * n) (s * c)) *
    (α p.1 * β p.2 *
      (phaseM p.1 p.2 m *
        (eT (om * p.1) (Pk a r s) * eT (-(om * p.2)) (s * Pk a r s) *
          eT (om * (p.1 - p.2)) (Real.sqrt n) *
          eT (om * (p.2 - p.1)) (Z0 a C M N r s * 2 ^ ℓ)) *
        psiT (om * (p.2 - p.1)) (Z0 a C M N r s * 2 ^ ℓ) (xx a m n r s c)))

lemma eAdd_neg_mul (y : ℝ) : eAdd (-y) * eAdd y = 1 := by
  unfold eAdd; rw [← Complex.exp_add]; push_cast; ring_nf; simp

lemma abs_mn (sgn a : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) (m n : ℕ) :
    |(((m : ℤ) : ℝ)) * (((sgn * a * n : ℤ)) : ℝ)| = |(a : ℝ)| * m * n := by
  push_cast
  rcases hsgn with h | h <;> subst h <;> simp [abs_mul] <;> ring

lemma xx_eq (sgn a : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) (m n r s c : ℕ) :
    4 * Real.pi * Real.sqrt (|(((m : ℤ) : ℝ)) * (((sgn * a * n : ℤ)) : ℝ)|) /
      (c * s * Real.sqrt r) = xx a m n r s c := by
  rw [abs_mn sgn a hsgn, xx]

lemma psiT_zero_of_gt (a : ℤ) (ha : a ≠ 0) {C M N : ℝ} (hC : 0 < C) (hM : 0 < M)
    (hN : 0 < N) {m n r s ℓ : ℕ} (hr : 0 < r) (hs : 0 < s) (hℓ : ℓ < 3)
    (hm : m ∈ dyadic M) (hn : n ∈ dyadic (N / 2)) (τ : ℝ) (c : ℕ) (hc : ⌊8 * C⌋₊ < c) :
    psiT τ (Z0 a C M N r s * 2 ^ ℓ) (xx a m n r s c) = 0 := by
  have hc0 : 0 < c := by omega
  by_contra hne
  have hχ : chiP (Pk a r s * Real.sqrt ((m : ℝ) * n) / c / (Z0 a C M N r s * 2 ^ ℓ)) ≠ 0 := by
    intro h0; apply hne
    simp only [psiT, fT, xx, x_eq, ← div_eq_inv_mul, h0]; simp
  have := (c_range a ha hC hM hN hr hs hc0 hℓ hm hn hχ).2
  have := Nat.le_floor this
  omega

/-- Plan step 7 for one `(j,k)`. -/
theorem blk_expand (α β : ℤ → ℂ) (b : ℕ → ℕ → ℕ → ℂ) (w : ℝ → ℝ → ℝ → ℂ) (sgn a : ℤ)
    (ha : a ≠ 0) (hsgn : sgn = 1 ∨ sgn = -1) {C M N R S : ℝ} (hC : 0 < C) (hM : 0 < M)
    (hN : 0 < N) (p : ℤ × ℤ) :
    α p.1 * β p.2 *
        ∑ ℓ ∈ range 3, ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
          (Real.sqrt r : ℂ) *
            blk r s (sgn * a) M N (phaseM p.1 p.2)
              (fun n => phaseN b w (sgn * a) a C M N p.1 p.2 ℓ r s n)
              (psiT (om * (p.2 - p.1)) (Z0 a C M N r s * 2 ^ ℓ)) =
      ∑ ℓ ∈ range 3, ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
        ∑ m ∈ dyadic M, ∑ n ∈ dyadic (N / 2),
          ∑ c ∈ (Finset.Icc 1 ⌊8 * C⌋₊).filter (fun c => Nat.Coprime c r),
            Gt α β b w sgn a C M N ℓ r s m n c p := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨hs', hrs⟩ := Finset.mem_filter.mp hs
  have hr0 := pos_of_mem_dyadic hr
  have hs0 := pos_of_mem_dyadic hs'
  have hℓ3 : ℓ < 3 := Finset.mem_range.mp hℓ
  unfold blk
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [KlCusp.kloostermanSide_cusp hr0 hs0 hrs _ _ _ ⌊8 * C⌋₊ (fun c hc => by
    rw [xx_eq sgn a hsgn]; exact psiT_zero_of_gt a ha hC hM hN hr0 hs0 hℓ3 hm hn _ c hc)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [xx_eq sgn a hsgn]
  have hc0 : 0 < c := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
  have hsr : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.mpr (by exact_mod_cast hr0)
  have hcoef : (Real.sqrt r : ℂ) * (((1 : ℝ) / (c * s * Real.sqrt r) : ℝ) : ℂ) =
      1 / ((s : ℂ) * c) := by
    push_cast
    have : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast hsr.ne'
    have : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    field_simp
  have he := eAdd_neg_mul ((((sgn * a * n * (invMod s r : ℕ) : ℤ)) : ℝ) / r)
  unfold Gt phaseN
  push_cast at hcoef he ⊢
  set Q := α p.1 * β p.2 * phaseM p.1 p.2 m * (b n r s * w n r s *
      eT (om * p.1) (Pk a r s) * eT (-(om * p.2)) (s * Pk a r s) *
      eT (om * (p.1 - p.2)) (Real.sqrt n) * eT (om * (p.2 - p.1)) (Z0 a C M N r s * 2 ^ ℓ)) *
      kloosterman (m * (invMod r (s * c) : ℕ)) (sgn * a * n) (s * c) *
      psiT (om * (p.2 - p.1)) (Z0 a C M N r s * 2 ^ ℓ) (xx a m n r s c) with hQ
  linear_combination (Q * ((Real.sqrt r : ℂ) * (1 / ((c : ℂ) * s * (Real.sqrt r : ℂ))))) * he +
    Q * hcoef

end Thm102S

end Goldbach1745928.V7.Spectral
