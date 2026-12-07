import Goldbach1745928.V7.Spectral.LargeSieveReduction

/-!
# Spectral large sieve, holomorphic part: reduction via Petersson (owner: spec1)

For even `k ≥ 2`, `KuznetsovHyp.petersson` gives
`(k-1)!/(4π)^{k-1} ∑_j |holoLin_k j|² = (k-1)(α ‖a‖² + 2πβ(-1)^{k/2} B_k)`,
`B_k = kloostermanBilin q σ N a (J_{k-1})`.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

lemma rpow_neg_half_eq (m : ℕ) (k : ℕ) (hk : 1 ≤ k) :
    ((m : ℝ) ^ (-((k : ℝ) - 1) / 2)) = ((Real.sqrt m) ^ (k - 1))⁻¹ := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hm, ← Real.rpow_neg hm]
  congr 1
  rw [Nat.cast_sub hk]; push_cast; ring

/-- The weight identity behind the Petersson reduction. -/
lemma holo_weight (m n k : ℕ) (hk : 2 ≤ k) :
    ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
        ((m : ℝ) ^ (-((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-((k : ℝ) - 1) / 2)) =
      ((k - 1 : ℕ) : ℝ) * (((k - 2).factorial : ℝ) /
        (4 * Real.pi * Real.sqrt ((m : ℝ) * n)) ^ (k - 1)) := by
  rw [rpow_neg_half_eq m k (by omega), rpow_neg_half_eq n k (by omega),
    Real.sqrt_mul (Nat.cast_nonneg _), mul_pow, mul_pow]
  have hf : ((k - 1).factorial : ℝ) = ((k - 1 : ℕ) : ℝ) * ((k - 2).factorial : ℝ) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simp [show j + 2 - 1 = j + 1 by omega, Nat.factorial_succ]
  rw [hf]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [show k - 1 ≠ 0 by omega]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [show k - 1 ≠ 0 by omega]
  have h1 : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have h2 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have h3 : 0 < (4 * Real.pi) ^ (k - 1) := by positivity
  field_simp
  rw [mul_pow, mul_pow]; ring

/-- The holomorphic weight `n^{-(k-1)/2}`. -/
def hw (k n : ℕ) : ℝ := (n : ℝ) ^ (-((k : ℝ) - 1) / 2)

lemma holoLin_sq {q : ℕ} (D : SpectralData q) (k : ℕ) (j : Fin (D.holoDim k)) (σ : SL2R)
    (N : ℝ) (a : ℕ → ℂ) :
    ((‖holoLin D k j σ N a‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
      conj (a m) * a n * (((hw k m * hw k n : ℝ) : ℂ) *
        (conj (D.ψ k j σ m) * D.ψ k j σ n)) := by
  have hL : holoLin D k j σ N a = ∑ n ∈ dyadic N, a n * ((hw k n : ℂ) * D.ψ k j σ n) := by
    unfold holoLin hw; refine Finset.sum_congr rfl fun n _ => by ring
  rw [Complex.ofReal_pow, ← Complex.conj_mul', hL, ← sesq_eq]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, Complex.conj_ofReal]; push_cast; ring

/-- Petersson reduction for one even weight `k ≥ 2`. -/
theorem holo_reduction {D : SpectralFamily} (hK : KuznetsovHyp D) :
    ∃ α β : ℝ, 0 < α ∧ ∀ q : ℕ, 1 ≤ q → ∀ σ : SL2R, IsScalingMatrix q σ →
      ∀ k : ℕ, Even k → 2 ≤ k → ∀ N : ℝ, ∀ a : ℕ → ℂ,
        ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
            ∑ j : Fin ((D q).holoDim k), ‖holoLin (D q) k j σ N a‖ ^ 2 ≤
          ((k - 1 : ℕ) : ℝ) * (α * l2sq N a + 2 * Real.pi * |β| *
            ‖kloostermanBilin q σ N a (besselJ ((k : ℂ) - 1))‖) := by
  obtain ⟨α, β, hα, -, H⟩ := hK.petersson
  refine ⟨α, β, hα, fun q hq σ hσ k hke hk N a => ?_⟩
  set c : ℝ := ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) with hc
  set P : ℕ → ℕ → ℂ := fun m n => (((k - 2).factorial : ℝ) : ℂ) /
      ((4 * Real.pi * Real.sqrt ((m : ℝ) * n) : ℝ) : ℂ) ^ (k - 1) with hP
  have hPw : ∀ m n : ℕ, ((c * (hw k m * hw k n) : ℝ) : ℂ) = ((k - 1 : ℕ) : ℂ) * P m n := by
    intro m n
    rw [hc, hw, hw, holo_weight m n k hk, hP]; push_cast; ring
  have E : ((c * ∑ j : Fin ((D q).holoDim k), ‖holoLin (D q) k j σ N a‖ ^ 2 : ℝ) : ℂ) =
      ((k - 1 : ℕ) : ℂ) * ((α : ℂ) * (l2sq N a : ℂ) + (β : ℂ) * (2 * Real.pi * (-1 : ℂ) ^ (k / 2))
        * kloostermanBilin q σ N a (besselJ ((k : ℂ) - 1))) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    simp_rw [holoLin_sq]
    rw [Finset.sum_comm]
    have : ∀ m ∈ dyadic N, ∑ j : Fin ((D q).holoDim k), ∑ n ∈ dyadic N, conj (a m) * a n *
        (((hw k m * hw k n : ℝ) : ℂ) * (conj ((D q).ψ k j σ m) * (D q).ψ k j σ n)) =
        ∑ n ∈ dyadic N, conj (a m) * a n * (((hw k m * hw k n : ℝ) : ℂ) *
          ∑ j : Fin ((D q).holoDim k), conj ((D q).ψ k j σ m) * (D q).ψ k j σ n) := by
      intro m _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl this, Finset.mul_sum]
    have h2 : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N, (c : ℂ) * (conj (a m) * a n *
        (((hw k m * hw k n : ℝ) : ℂ) *
          ∑ j : Fin ((D q).holoDim k), conj ((D q).ψ k j σ m) * (D q).ψ k j σ n)) =
        ((k - 1 : ℕ) : ℂ) * (conj (a m) * a n * ((if m = n then (α : ℂ) else 0) +
          (β : ℂ) * (2 * Real.pi * (-1 : ℂ) ^ (k / 2)) *
            kloostermanSide q σ σ m n (besselJ ((k : ℂ) - 1)))) := by
      intro m hm n hn
      rw [← (H q hq σ hσ k hke hk m n (mem_dyadic_pos hm) (mem_dyadic_pos hn)).2]
      have := hPw m n
      rw [Complex.ofReal_mul] at this
      calc (c : ℂ) * (conj (a m) * a n * (((hw k m * hw k n : ℝ) : ℂ) *
            ∑ j : Fin ((D q).holoDim k), conj ((D q).ψ k j σ m) * (D q).ψ k j σ n))
          = ((c : ℂ) * ((hw k m * hw k n : ℝ) : ℂ)) * (conj (a m) * a n *
            ∑ j : Fin ((D q).holoDim k), conj ((D q).ψ k j σ m) * (D q).ψ k j σ n) := by ring
        _ = _ := by rw [this, hP]; ring
    rw [Finset.sum_congr rfl fun m hm => (Finset.mul_sum _ _ _).trans
      (Finset.sum_congr rfl fun n hn => h2 m hm n hn)]
    simp_rw [← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [diag_bilin]
    unfold kloostermanBilin
    simp_rw [Finset.mul_sum]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hn := congrArg norm E
  rw [Complex.norm_real] at hn
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
  have hpi := Real.pi_pos
  calc c * ∑ j : Fin ((D q).holoDim k), ‖holoLin (D q) k j σ N a‖ ^ 2
      ≤ ‖c * ∑ j : Fin ((D q).holoDim k), ‖holoLin (D q) k j σ N a‖ ^ 2‖ := Real.le_norm_self _
    _ = _ := hn
    _ ≤ ((k - 1 : ℕ) : ℝ) * (α * l2sq N a + 2 * Real.pi * |β| *
          ‖kloostermanBilin q σ N a (besselJ ((k : ℂ) - 1))‖) := by
        rw [norm_mul, Complex.norm_natCast]
        gcongr
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Complex.norm_real, Complex.norm_real, norm_pow, norm_neg, norm_one, one_pow,
          Real.norm_of_nonneg hα.le, Real.norm_of_nonneg hl, Real.norm_eq_abs,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hpi.le]
        ring

end Goldbach1745928.V7.Spectral
