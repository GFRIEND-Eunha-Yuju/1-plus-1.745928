import Goldbach1745928.V7.Spectral.ExceptionalFc
import Goldbach1745928.V7.Spectral.ExceptionalPolar
import Goldbach1745928.V7.Spectral.Exceptional919

/-!
# Lemma 9.2: bound for `Fc` at one level `c` (owner: spec2)

`‖Fc ξ‖ ≤ (1+2π|ξ|)² (2A(E_c(b_{-πξ}) + E_c(b_{πξ})) + 8RN)` from an abstract level-`c` upper
bound (`level_upper`), via polarization.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

/-- Twisted indicator coefficients `1_{(⌊N⌋, N₁]}(n) n^{iτ}`. -/
def twc (N : ℝ) (N1 : ℕ) (τ : ℝ) : ℕ → ℂ := fun n => indC ⌊N⌋₊ N1 n * phase τ n

lemma conj_phase (β y : ℝ) : conj (phase (-β) y) = phase β y := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, conj_I, Complex.conj_ofReal]
  push_cast; ring

lemma ks_mul (q : ℕ) (m n : ℤ) (φ : ℝ → ℂ) (M : ℂ) :
    kloostermanSide q 1 1 m n (fun x => M * φ x) = M * kloostermanSide q 1 1 m n φ := by
  unfold kloostermanSide
  rw [← tsum_mul_left]
  congr 1; ext γ; ring

lemma psi_eq_mul (w : ℝ → ℂ) (Y ξ : ℝ) :
    psi w Y ξ = fun x => (((1 + |-(2 * Real.pi * ξ)|) ^ 2 : ℝ) : ℂ) *
      kfun ((1 : ℂ) / (((1 + |-(2 * Real.pi * ξ)|) ^ 2 : ℝ) : ℂ)) (-(2 * Real.pi * ξ)) w
        (x / (1 / Y)) := by
  funext x
  have h : (((1 + |-(2 * Real.pi * ξ)|) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (1 + |-(2 * Real.pi * ξ)|) ^ 2 := by positivity
    exact_mod_cast this.ne'
  unfold psi kfun
  field_simp

lemma bil_indC {N : ℝ} {N1 : ℕ} (h2 : N1 ≤ ⌊2 * N⌋₊) (ξ : ℝ) (K : ℕ → ℕ → ℂ) :
    ∑ m ∈ Ioc ⌊N⌋₊ N1, ∑ n ∈ Ioc ⌊N⌋₊ N1, phase (Real.pi * ξ) m * phase (Real.pi * ξ) n *
        K m n = bil (dyadic N) K (twc N N1 (-(Real.pi * ξ))) (twc N N1 (Real.pi * ξ)) := by
  rw [← bilin_indC h2]
  unfold bil twc
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, conj_phase]; ring

/-- One diagonal form of the polarization, for `z = x + u•y`, `‖u‖ = 1`. -/
lemma diag_le {D : SpectralFamily} {c : ℕ} {Y N A R M : ℝ} (hY : 0 ≤ Y) (hA : 0 ≤ A)
    (hR : 0 ≤ R) (hM : 0 ≤ M) {ψ : ℝ → ℂ}
    (hψ : ∀ z : ℕ → ℂ, ‖bil (dyadic N) (fun m n => kloostermanSide c 1 1 m n ψ) z z‖ ≤
      M * (A * ∑' j, excTerm (D c) Y N z j + R * ∑ n ∈ dyadic N, ‖z n‖ ^ 2))
    (hsum : ∀ z : ℕ → ℂ, Summable (excTerm (D c) Y N z)) (x y : ℕ → ℂ) {u : ℂ}
    (hu : ‖u‖ = 1) :
    ‖bil (dyadic N) (fun m n => kloostermanSide c 1 1 m n ψ) (x + u • y) (x + u • y)‖ ≤
      M * (A * (2 * ∑' j, excTerm (D c) Y N x j + 2 * ∑' j, excTerm (D c) Y N y j) +
        R * (2 * ∑ n ∈ dyadic N, ‖x n‖ ^ 2 + 2 * ∑ n ∈ dyadic N, ‖y n‖ ^ 2)) := by
  refine (hψ _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hM)
  · apply mul_le_mul_of_nonneg_left _ hA
    rw [← tsum_mul_left, ← tsum_mul_left, ← ((hsum x).mul_left 2).tsum_add ((hsum y).mul_left 2)]
    exact (hsum _).tsum_le_tsum (fun j => excTerm_combo_le (D c) hY N x y hu j)
      (((hsum x).mul_left 2).add ((hsum y).mul_left 2))
  · exact mul_le_mul_of_nonneg_left (l2_combo_le N x y hu) hR

lemma l2_twc {N : ℝ} (hN : 1 ≤ N) {N1 : ℕ} (h2 : N1 ≤ ⌊2 * N⌋₊) (τ : ℝ) :
    ∑ n ∈ dyadic N, ‖twc N N1 τ n‖ ^ 2 ≤ 2 * N := by
  refine le_trans (le_of_eq ?_) (l2_indC hN h2)
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold twc; rw [norm_mul, norm_phase, mul_one]

/-- **Bound for `Fc`** at one level `c`, from an abstract level-`c` upper bound. -/
theorem Fc_norm_le {D : SpectralFamily} {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) {Cw : ℝ}
    (hC : ∀ j : ℕ, j ≤ 2 → ∀ y, ‖iteratedDeriv j w y‖ ≤ Cw) {Y Q N : ℝ} (hY : 0 < Y)
    (hQ : 0 < Q) (hN : 1 ≤ N) {N1 K0 : ℕ} (h2 : N1 ≤ ⌊2 * N⌋₊)
    (hK0 : 4 * Real.pi * Y * N1 < K0 + 1) {c : ℕ} (hc : 1 ≤ c) {A R : ℝ} (hA : 0 ≤ A)
    (hR : 0 ≤ R)
    (hLU : ∀ φ, KuzTest φ → BesselBumpClass (2 * Cw) (1 / Y) φ → ∀ x : ℕ → ℂ,
      ‖∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (x m) * x n * kloostermanSide c 1 1 m n φ‖ ≤
        A * ∑' j, excTerm (D c) Y N x j + R * ∑ n ∈ dyadic N, ‖x n‖ ^ 2)
    (hsum : ∀ x : ℕ → ℂ, Summable (excTerm (D c) Y N x)) (ξ : ℝ) :
    ‖Fc w Y Q ⌊N⌋₊ N1 K0 c ξ‖ ≤ (1 + 2 * Real.pi * |ξ|) ^ 2 *
      (2 * A * (∑' j, excTerm (D c) Y N (twc N N1 (-(Real.pi * ξ))) j +
        ∑' j, excTerm (D c) Y N (twc N N1 (Real.pi * ξ)) j) + 8 * R * N) := by
  set β := -(2 * Real.pi * ξ)
  set M : ℝ := (1 + |β|) ^ 2
  have hM : 0 ≤ M := by positivity
  have hMe : M = (1 + 2 * Real.pi * |ξ|) ^ 2 := by
    simp only [M, β, abs_neg, abs_mul, abs_of_pos Real.pi_pos]; ring_nf
  set k := kfun ((1 : ℂ) / (M : ℂ)) β w
  have hk : ContDiff ℝ (⊤ : ℕ∞) k := contDiff_kfun hw hsupp _ _
  have hks := support_kfun hsupp ((1 : ℂ) / (M : ℂ)) β
  have hkd : ∀ j : ℕ, j ≤ 2 → ∀ y, ‖iteratedDeriv j k y‖ ≤ 2 * Cw := by
    intro j hj y
    refine (kfun_deriv_le hw hsupp hC _ β j hj y).trans (le_of_eq ?_)
    have hM0 : (0 : ℝ) < M := by positivity
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM0]
    field_simp
    rfl
  have hY' : 0 < 1 / Y := by positivity
  have hφK := kuzTest_scale hk hks hY'
  have hφB := bump_scale_explicit hk hks hkd hY'
  have hψ : ∀ z : ℕ → ℂ,
      ‖bil (dyadic N) (fun m n => kloostermanSide c 1 1 m n (psi w Y ξ)) z z‖ ≤
        M * (A * ∑' j, excTerm (D c) Y N z j + R * ∑ n ∈ dyadic N, ‖z n‖ ^ 2) := by
    intro z
    rw [psi_eq_mul]
    unfold bil
    simp_rw [ks_mul]
    have e : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (z m) * z n *
        ((M : ℂ) * kloostermanSide c 1 1 m n (fun x => k (x / (1 / Y)))) =
        (M : ℂ) * ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (z m) * z n *
          kloostermanSide c 1 1 m n (fun x => k (x / (1 / Y))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left (hLU _ hφK hφB z) hM
  rw [Fc_eq hsupp hY hQ ⌊N⌋₊ N1 K0 hK0 hc ξ, norm_mul, norm_phase, one_mul, bil_indC h2]
  set x := twc N N1 (-(Real.pi * ξ))
  set y := twc N N1 (Real.pi * ξ)
  set Kf := fun m n : ℕ => kloostermanSide c 1 1 (m : ℤ) (n : ℤ) (psi w Y ξ)
  have hd := fun (u : ℂ) (hu : ‖u‖ = 1) => diag_le (D := D) hY.le hA hR hM hψ hsum x y hu
  have e1 : x + y = x + (1 : ℂ) • y := by rw [one_smul]
  have e2 : x - y = x + (-1 : ℂ) • y := by rw [neg_one_smul, sub_eq_add_neg]
  have e3 : x - I • y = x + (-I) • y := by rw [neg_smul, sub_eq_add_neg]
  have h1 := hd 1 (by simp)
  have hI := hd I (by simp)
  have hm1 := hd (-1) (by simp)
  have hmI := hd (-I) (by simp)
  rw [← e1] at h1
  rw [← e2] at hm1
  rw [← e3] at hmI
  have hb := norm_bil_le (dyadic N) Kf x y
  have hlx := l2_twc hN h2 (-(Real.pi * ξ))
  have hly := l2_twc hN h2 (Real.pi * ξ)
  set Ex := ∑' j, excTerm (D c) Y N x j
  set Ey := ∑' j, excTerm (D c) Y N y j
  have hRl : M * (R * (2 * ∑ n ∈ dyadic N, ‖x n‖ ^ 2 + 2 * ∑ n ∈ dyadic N, ‖y n‖ ^ 2)) ≤
      M * (R * (8 * N)) := by gcongr; linarith
  rw [← hMe]
  nlinarith

end Goldbach1745928.V7.Spectral
