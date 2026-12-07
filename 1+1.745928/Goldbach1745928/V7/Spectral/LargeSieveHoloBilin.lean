import Goldbach1745928.V7.Spectral.LargeSieveHoloRed
import Goldbach1745928.V7.Spectral.LargeSieveBesselInt
import Goldbach1745928.V7.Spectral.LargeSieveHoloExp
import Goldbach1745928.V7.Spectral.LargeSieveHoloTail

/-!
# Holomorphic part: the per-weight Kloosterman–Bessel bound (owner: spec1) — OPEN

`holoBilin_le`: for even `k ≥ 2`, uniformly in `k`,
`‖∑_{m,n∼N} ā_m a_n ∑_γ γ⁻¹ S_{σσ}(m,n;γ) J_{k-1}(4π√(mn)/γ)‖ ≤ C (1 + μ N^{1+δ}) ‖a‖²`.

Plan (notes/spec1.md, session 7):
1. Bessel integral `J_ℓ(x) = (1/π)∫_0^π cos(ℓu − x sin u) du` (integer `ℓ ≥ 0`) from the
   power series `besselJ`.
2. `ℓ = k − 1 ≥ 3`: orthogonality (`∫_0^π cos ℓu = 0`, `∫_0^π sin ℓu sin u = 0`) gives
   `J_ℓ(x) = (1/π)∫_0^π [cos ℓu (cos(x sin u) − 1) + sin ℓu (sin(x sin u) − x sin u)] du`;
   `ls_sigma_bound` generalized to `0 < θ ≤ 1` and its `sin y − y` analogue, Fubini as in
   `LargeSieveFubini`.
3. `ℓ = 1` (`k = 2`): the linear term `x sin u` survives; needs Weil for `S_{σσ}` at both
   Lichtman cusps (`∞`: `norm_kloostermanSum_one_le`; `1/s`: identification of
   `S_{1/s,1/s}` with a classical sum, analogue of yuju's `KlCusp.kloostermanSum_cusp`).
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

lemma holo_exp_split (ℓ : ℕ) (m n : ℕ) (γ u : ℝ) :
    Complex.exp (I * (((4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ) * Real.sin u -
        ℓ * u : ℝ) : ℂ)) =
      Complex.exp (-(I * ((ℓ * u : ℝ) : ℂ))) * expW (Real.sin u) 1 (m : ℤ) (n : ℤ) γ := by
  unfold expW
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Small moduli: Bessel's integral and `expBlock_le`, uniformly in `u`. -/
lemma small_part {q : ℕ} {σ : SL2R} (N : ℝ) (a : ℕ → ℂ) (ℓ : ℕ) (F : Finset (modulusSet q σ σ))
    (B : ℝ)
    (hB : ∀ s : ℝ, |s| ≤ 1 → ‖∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * expW s 1 m n γ)‖ ≤ B) :
    ‖∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
        besselJ (ℓ : ℂ) (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ))‖ ≤ B := by
  have hpi := Real.pi_pos
  set f : ℝ → ℂ := fun u => Complex.exp (-(I * ((ℓ * u : ℝ) : ℂ))) *
    ∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
        expW (Real.sin u) 1 m n γ) with hf
  have hcont : ∀ (γ : ℝ) (m n : ℕ), Continuous fun u : ℝ =>
      Complex.exp (I * (((4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ) * Real.sin u -
        ℓ * u : ℝ) : ℂ)) := fun γ m n => by fun_prop
  have hE : ∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
        besselJ (ℓ : ℂ) (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ)) =
      (1 / (2 * Real.pi) : ℂ) * ∫ u in (-Real.pi)..Real.pi, f u := by
    simp_rw [besselJ_nat_integral, hf, holo_exp_split, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum fun γ _ => ?_]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [intervalIntegral.integral_finsetSum fun m _ => ?_]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_finsetSum fun n _ => ?_]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u _ => ?_
          ring
        · refine Continuous.intervalIntegrable ?_ _ _
          have := (hcont γ m n).const_mul (conj (a m) * a n *
            ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ))
          refine this.congr fun u => ?_
          simp only [holo_exp_split]; ring
      · refine Continuous.intervalIntegrable ?_ _ _
        refine continuous_finsetSum _ fun n _ => ?_
        have := (hcont γ m n).const_mul (conj (a m) * a n *
          ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ))
        refine this.congr fun u => ?_
        simp only [holo_exp_split]; ring
    · refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun n _ => ?_
      have := (hcont γ m n).const_mul (conj (a m) * a n *
        ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ))
      refine this.congr fun u => ?_
      simp only [holo_exp_split]; ring
  rw [hE, norm_mul]
  have hb : ∀ u ∈ Set.uIoc (-Real.pi) Real.pi, ‖f u‖ ≤ B := by
    intro u _
    have h1 : ‖Complex.exp (-(I * ((ℓ * u : ℝ) : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    simp only [hf]
    rw [norm_mul, h1, one_mul]
    have := hB (Real.sin u) (abs_le.mpr ⟨Real.neg_one_le_sin u, Real.sin_le_one u⟩)
    convert this using 6
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have h2 : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h2]
  have h3 : |Real.pi - -Real.pi| = 2 * Real.pi := by rw [abs_of_pos (by linarith)]; ring
  rw [h3] at hI
  calc 1 / (2 * Real.pi) * ‖∫ u in (-Real.pi)..Real.pi, f u‖
      ≤ 1 / (2 * Real.pi) * (B * (2 * Real.pi)) := by gcongr
    _ = B := by field_simp


lemma besselJ_split (ℓ : ℕ) (x : ℝ) :
    besselJ (ℓ : ℂ) x = besselRem ℓ x + if ℓ = 1 then ((x / 2 : ℝ) : ℂ) else 0 := by
  unfold besselRem; ring

theorem holoBilin_le (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ k : ℕ, Even k → 2 ≤ k → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
        (∀ m n : ℕ, 0 < m → 0 < n → Summable (fun γ : modulusSet q σ σ =>
          (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
            besselJ ((k : ℂ) - 1) (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ))) →
        ‖kloostermanBilin q σ N a (besselJ ((k : ℂ) - 1))‖ ≤
          C * (1 + μ * N ^ (1 + δ)) * l2sq N a := by
  obtain ⟨C1, hC1, H1⟩ := expBlock_le δ hδ hδ1
  obtain ⟨C2, hC2, H2⟩ := remBlock_le δ hδ hδ1
  obtain ⟨C3, hC3, H3⟩ := linBlock_le δ hδ hδ1
  refine ⟨C1 + C2 + C3, by positivity, fun q σ μ hc k hke hk N hN a hsum => ?_⟩
  have hμ0 : 0 ≤ μ := by rw [lichtmanCusp_mu hc]; positivity
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
  have hN0 : 0 < N := by linarith
  have hP0 : 0 ≤ μ * N ^ (1 + δ) := by positivity
  set ℓ : ℕ := k - 1 with hℓ
  have hℓc : ((k : ℂ) - 1) = (ℓ : ℂ) := by rw [hℓ, Nat.cast_sub (by omega)]; simp
  have hℓ1 : 1 ≤ ℓ := by omega
  rw [hℓc] at hsum ⊢
  set g : modulusSet q σ σ → ℂ := fun γ => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
    ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
      besselJ (ℓ : ℂ) (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ)) with hg
  have hsm : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N, Summable (fun γ : modulusSet q σ σ =>
      (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
        besselJ (ℓ : ℂ) (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ)) :=
    fun m hm n hn => hsum m n (mem_dyadic_pos hm) (mem_dyadic_pos hn)
  have hswap : kloostermanBilin q σ N a (besselJ (ℓ : ℂ)) = ∑' γ, g γ := by
    unfold kloostermanBilin kloostermanSide
    simp only [hg, Int.cast_natCast]
    symm
    rw [Summable.tsum_finsetSum fun m hm => summable_sum fun n hn => (hsm m hm n hn).mul_left _]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Summable.tsum_finsetSum fun n hn => (hsm m hm n hn).mul_left _]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [tsum_mul_left]
  have hgs : Summable g :=
    summable_sum fun m hm => summable_sum fun n hn => (hsm m hm n hn).mul_left _
  rw [hswap]
  set B := (C1 + C2 + C3) * (1 + μ * N ^ (1 + δ)) * l2sq N a with hB
  have hfin : ∀ F : Finset (modulusSet q σ σ), ‖∑ γ ∈ F, g γ‖ ≤ B := by
    intro F
    classical
    rw [← Finset.sum_filter_add_sum_filter_not F (fun γ : modulusSet q σ σ => (γ : ℝ) ≤ 64 * Real.pi * N)]
    refine (norm_add_le _ _).trans ?_
    have hA : ‖∑ γ ∈ F.filter (fun γ : modulusSet q σ σ => (γ : ℝ) ≤ 64 * Real.pi * N), g γ‖ ≤
        C1 * μ * N ^ (1 + δ) * l2sq N a := by
      refine small_part N a ℓ _ _ fun s hs => ?_
      exact H1 q σ μ hc N hN 1 zero_le_one le_rfl s hs a _
        fun γ hγ => (Finset.mem_filter.mp hγ).2
    have hF2 : ∀ γ ∈ F.filter (fun γ : modulusSet q σ σ => ¬ (γ : ℝ) ≤ 64 * Real.pi * N),
        64 * Real.pi * N < (γ : ℝ) := fun γ hγ => lt_of_not_ge (Finset.mem_filter.mp hγ).2
    have hR := H2 q σ μ hc N hN ℓ hℓ1 a _ hF2
    have hL := H3 q σ μ hc N hN a _ hF2
    have hBr : ‖∑ γ ∈ F.filter (fun γ : modulusSet q σ σ => ¬ (γ : ℝ) ≤ 64 * Real.pi * N), g γ‖ ≤
        (C2 + C3) * (1 + μ * N ^ (1 + δ)) * l2sq N a := by
      simp only [hg, besselJ_split]
      simp_rw [mul_add, Finset.sum_add_distrib]
      refine (norm_add_le _ _).trans ?_
      by_cases h1 : ℓ = 1
      · simp only [h1, if_true] at hR ⊢
        have : 0 ≤ C3 * (1 + μ * N ^ (1 + δ)) * l2sq N a := by positivity
        calc _ ≤ C2 * (1 + μ * N ^ (1 + δ)) * l2sq N a +
              C3 * (1 + μ * N ^ (1 + δ)) * l2sq N a := add_le_add hR hL
          _ = _ := by ring
      · simp only [h1, if_false, mul_zero, Finset.sum_const_zero, norm_zero, add_zero]
        have : 0 ≤ C3 * (1 + μ * N ^ (1 + δ)) * l2sq N a := by positivity
        calc _ ≤ C2 * (1 + μ * N ^ (1 + δ)) * l2sq N a := hR
          _ ≤ _ := by nlinarith
    have : C1 * μ * N ^ (1 + δ) * l2sq N a ≤ C1 * (1 + μ * N ^ (1 + δ)) * l2sq N a := by
      have : C1 * μ * N ^ (1 + δ) * l2sq N a = C1 * (μ * N ^ (1 + δ)) * l2sq N a := by ring
      rw [this]; gcongr; linarith
    calc _ ≤ C1 * μ * N ^ (1 + δ) * l2sq N a +
          (C2 + C3) * (1 + μ * N ^ (1 + δ)) * l2sq N a := add_le_add hA hBr
      _ ≤ C1 * (1 + μ * N ^ (1 + δ)) * l2sq N a +
          (C2 + C3) * (1 + μ * N ^ (1 + δ)) * l2sq N a := by linarith
      _ = B := by rw [hB]; ring
  exact le_of_tendsto' hgs.hasSum.norm hfin

end Goldbach1745928.V7.Spectral
