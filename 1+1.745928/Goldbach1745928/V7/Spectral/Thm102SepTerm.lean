import Goldbach1745928.V7.Spectral.Thm102Sep
import Goldbach1745928.V7.Spectral.Thm102SepU
import Goldbach1745928.V7.Spectral.Thm102SepV
import Goldbach1745928.V7.Spectral.Thm102SepPhase
import Goldbach1745928.V7.Spectral.Thm102SepRange

/-!
# Spectral layer, Theorem 10.2: one term of the separation identity (owner: yuju)

For fixed `(c,m,n,r,s,ℓ)`, the product of the two expansions `u(c) = ∑ α_j c^{iωj}` and
`F(ξ) = ∑ β_k ξ^{iωk}` (`ξ = m/(sc)`), cut off by `χ(x/Z_ℓ)`, is an absolutely convergent
double series whose `(j,k)` term is `α_j β_k · phaseM · (n,r,s-phase) · psiT (ω(k-j)) Z_ℓ x`
(plan step (5'), notes/yuju.md wave 10).
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

lemma summable_norm_of_weighted {α : ℤ → ℂ}
    (hα : Summable (fun j : ℤ => ‖α j‖ * (1 + |(j : ℝ)|) ^ 2)) (y : ℝ) :
    Summable (fun j : ℤ => ‖α j * eT (om * j) y‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hα
  rw [norm_mul, norm_eT, mul_one]
  have h1 : (1 : ℝ) ≤ (1 + |(j : ℝ)|) ^ 2 := by
    have : (1 : ℝ) ≤ 1 + |(j : ℝ)| := by linarith [abs_nonneg (j : ℝ)]
    nlinarith
  nlinarith [norm_nonneg (α j)]

lemma Z0_pos (a : ℤ) (ha : a ≠ 0) {C M N : ℝ} (hC : 0 < C) (hM : 0 < M) (hN : 0 < N)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) : 0 < Z0 a C M N r s := by
  have ha' : (0 : ℝ) < |(a : ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
  unfold Z0 Pk
  have : (0 : ℝ) < Real.sqrt |(a : ℝ)| := Real.sqrt_pos.mpr ha'
  have : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.mpr (by exact_mod_cast hr)
  have : (0 : ℝ) < Real.sqrt (M * N / 2) := Real.sqrt_pos.mpr (by positivity)
  have : (0 : ℝ) < s := by exact_mod_cast hs
  positivity

/-- One term of the separation identity. -/
theorem term_hasSum (a : ℤ) (ha : a ≠ 0) {C M N S : ℝ} (hC : 0 < C) (hM : 0 < M)
    (hN : 0 < N) (hS : 0 < S) {u F : ℝ → ℂ} {α β : ℤ → ℂ}
    (hu : ∀ c, C / 4 ≤ c → c ≤ 8 * C → HasSum (fun j : ℤ => α j * eT (om * j) c) (u c))
    (hF : ∀ ξ, M / (S * C) / 16 ≤ ξ → ξ ≤ 8 * (M / (S * C)) →
      HasSum (fun k : ℤ => β k * eT (om * k) ξ) (F ξ))
    (hα : Summable (fun j : ℤ => ‖α j‖ * (1 + |(j : ℝ)|) ^ 2))
    (hβ : Summable (fun k : ℤ => ‖β k‖ * (1 + |(k : ℝ)|) ^ 2))
    {c m n r s ℓ : ℕ} (hr : 0 < r) (hs : s ∈ dyadic S) (hc : 0 < c) (hℓ : ℓ < 3)
    (hm : m ∈ dyadic M) (hn : n ∈ dyadic (N / 2)) :
    HasSum (fun p : ℤ × ℤ => α p.1 * β p.2 *
        (phaseM p.1 p.2 m *
          (eT (om * p.1) (Pk a r s) * eT (-(om * p.2)) (s * Pk a r s) *
            eT (om * (p.1 - p.2)) (Real.sqrt n) *
            eT (om * (p.2 - p.1)) (Z0 a C M N r s * 2 ^ ℓ)) *
          psiT (om * (p.2 - p.1)) (Z0 a C M N r s * 2 ^ ℓ)
            (4 * Real.pi * Real.sqrt (|(a : ℝ)| * m * n) / (c * s * Real.sqrt r))))
      ((chiP (4 * Real.pi * Real.sqrt (|(a : ℝ)| * m * n) / (c * s * Real.sqrt r) /
          (Z0 a C M N r s * 2 ^ ℓ)) : ℂ) * (u c * F (m / ((s : ℝ) * c)))) := by
  set x := 4 * Real.pi * Real.sqrt (|(a : ℝ)| * m * n) / (c * s * Real.sqrt r) with hx
  set Z := Z0 a C M N r s * 2 ^ ℓ with hZ
  have hs0 : 0 < s := by
    have := (mem_dyadic_real hS.le hs).1
    have : (0 : ℝ) < s := by linarith
    exact_mod_cast this
  have hm0 : 0 < m := by
    have := (mem_dyadic_real hM.le hm).1
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hn0 : 0 < n := by
    have := (mem_dyadic_real (by positivity : (0 : ℝ) ≤ N / 2) hn).1
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hZpos : 0 < Z := mul_pos (Z0_pos a ha hC hM hN hr hs0) (by positivity)
  have hpsi : ∀ τ : ℝ, psiT τ Z x = eT τ (x / Z) * (chiP (x / Z) : ℂ) := by
    intro τ; simp only [psiT, fT, div_eq_inv_mul]
  by_cases hχ : chiP (x / Z) = 0
  · have : (fun p : ℤ × ℤ => α p.1 * β p.2 *
        (phaseM p.1 p.2 m *
          (eT (om * p.1) (Pk a r s) * eT (-(om * p.2)) (s * Pk a r s) *
            eT (om * (p.1 - p.2)) (Real.sqrt n) * eT (om * (p.2 - p.1)) Z) *
          psiT (om * (p.2 - p.1)) Z x)) = fun _ => 0 := by
      funext p; rw [hpsi, hχ]; simp
    rw [this, hχ]; simp
  · have hx' : x = Pk a r s * Real.sqrt ((m : ℝ) * n) / c := by rw [hx, x_eq]
    have hχ' : chiP (Pk a r s * Real.sqrt ((m : ℝ) * n) / c / (Z0 a C M N r s * 2 ^ ℓ)) ≠ 0 := by
      rw [← hx', ← hZ]; exact hχ
    obtain ⟨hc1, hc2⟩ := c_range a ha hC hM hN hr hs0 hc hℓ hm hn hχ'
    obtain ⟨hξ1, hξ2⟩ := xi_range hC hM.le hS hc1 hc2 hm hs
    have h1 := hu c hc1 hc2
    have h2 := hF _ hξ1 hξ2
    have hsum := summable_mul_of_summable_norm (summable_norm_of_weighted hα (c : ℝ))
      (summable_norm_of_weighted hβ ((m : ℝ) / ((s : ℝ) * c)))
    have hprod := (h1.mul h2 hsum).mul_left (chiP (x / Z) : ℂ)
    convert hprod using 1
    · rfl
    funext p
    have hph := phase_split a ha hc hm0 hn0 hr hs0 p.1 p.2 hZpos
    simp only at hph
    rw [← hx] at hph
    rw [hpsi]
    calc α p.1 * β p.2 * (phaseM p.1 p.2 m *
          (eT (om * p.1) (Pk a r s) * eT (-(om * p.2)) (s * Pk a r s) *
            eT (om * (p.1 - p.2)) (Real.sqrt n) * eT (om * (p.2 - p.1)) Z) *
          (eT (om * (p.2 - p.1)) (x / Z) * (chiP (x / Z) : ℂ)))
        = (chiP (x / Z) : ℂ) * (α p.1 * β p.2) *
          (phaseM p.1 p.2 m *
            (eT (om * p.1) (Pk a r s) * eT (-(om * p.2)) (s * Pk a r s) *
              eT (om * (p.1 - p.2)) (Real.sqrt n) * eT (om * (p.2 - p.1)) Z) *
            eT (om * (p.2 - p.1)) (x / Z)) := by ring
      _ = (chiP (x / Z) : ℂ) * (α p.1 * β p.2) *
          (eT (om * p.1) c * eT (om * p.2) (m / ((s : ℝ) * c))) := by rw [hph]
      _ = _ := by ring

end Thm102S

end Goldbach1745928.V7.Spectral
