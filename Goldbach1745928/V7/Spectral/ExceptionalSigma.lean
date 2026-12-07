import Goldbach1745928.V7.Spectral.ExceptionalFcBound
import Goldbach1745928.V7.Spectral.ExceptionalSwitch

/-!
# Lemma 9.2: level switch + Fourier separation of the level weight (owner: spec2)

`∑_q W(q) G_q = ∑_{c∈S} ∫ V(ξ) Fc_c(ξ) dξ` (`sigma_eq`), and
`‖∑_{c∈S} ∫ V Fc_c‖ ≤ K₂ (4A·Bnd + 8N ∑_{c∈S} R_c)` (`sigma_bound`).
-/

noncomputable section

open Complex Finset MeasureTheory ComplexConjugate

namespace Goldbach1745928.V7.Spectral

lemma continuous_Fc (w : ℝ → ℂ) (Y Q : ℝ) (a N1 K0 c : ℕ) :
    Continuous (Fc w Y Q a N1 K0 c) := by
  unfold Fc
  refine continuous_finsetSum _ fun k _ => ?_
  split_ifs
  · fun_prop
  · exact continuous_const

lemma integrable_V_mul {V g : ℝ → ℂ} (hV : Integrable V) (hg : Continuous g) {C : ℝ}
    (hC : ∀ ξ, ‖g ξ‖ ≤ C) : Integrable (fun ξ => V ξ * g ξ) :=
  hV.mul_bdd hg.aestronglyMeasurable (Filter.Eventually.of_forall hC)

lemma norm_Fc_le_const (w : ℝ → ℂ) (Y Q : ℝ) (a N1 K0 c : ℕ) (ξ : ℝ) :
    ‖Fc w Y Q a N1 K0 c ξ‖ ≤
      ∑ k ∈ Icc 1 K0, ‖(((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * Ak w Y a N1 k‖ := by
  unfold Fc
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  split_ifs
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · rw [norm_zero]; positivity

/-- Level switch and Fourier separation. -/
theorem sigma_eq {v V : ℝ → ℂ} (hV : Integrable V)
    (hv : ∀ u : ℝ, v u = ∫ ξ, V ξ * Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * I))
    (w : ℝ → ℂ) (Y Q : ℝ) (a N1 K0 L0 : ℕ) (hKL : K0 ≤ L0) (S : Finset ℕ)
    (hS : S ⊆ Icc 1 K0)
    (hz : ∀ c ∈ Icc 1 K0, c ∉ S → ∀ k ∈ Icc 1 K0, c ∣ k →
      v (Real.log ((k : ℝ) / c / Q)) * ((((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * Ak w Y a N1 k) = 0) :
    ∑ q ∈ Icc 1 L0, v (Real.log ((q : ℝ) / Q)) *
        ∑ k ∈ Icc 1 K0, (if q ∣ k then (((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * Ak w Y a N1 k else 0) =
      ∑ c ∈ S, ∫ ξ, V ξ * Fc w Y Q a N1 K0 c ξ := by
  set X : ℕ → ℂ := fun k => (((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * Ak w Y a N1 k
  rw [switch_div K0 L0 hKL (fun q => v (Real.log ((q : ℝ) / Q))) X]
  have hcast : ∀ c k : ℕ, c ∣ k → 1 ≤ c → (((k / c : ℕ) : ℝ)) = (k : ℝ) / c := by
    intro c k hck hc
    exact Nat.cast_div hck (by exact_mod_cast (show c ≠ 0 by omega))
  rw [← Finset.sum_subset hS fun c hc hcS => Finset.sum_eq_zero fun k hk => by
    split_ifs with hck
    · have := hz c hc hcS k hk hck
      rw [hcast c k hck (Finset.mem_Icc.mp hc).1]; exact this
    · rfl]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc1 := (Finset.mem_Icc.mp (hS hc)).1
  unfold Fc
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hck
    · rw [hcast c k hck hc1, hv, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [X]; ring
    · simp
  · intro k _
    split_ifs
    · exact integrable_V_mul hV (by fun_prop) (C := ‖X k‖) fun ξ => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    · simp

/-- `∫ ‖V(ξ)‖ (1+2π|ξ|)² (1+(πξ)²) dξ`. -/
def sepConst2 (V : ℝ → ℂ) : ℝ := ∫ ξ, ‖V ξ‖ * (1 + 2 * Real.pi * |ξ|) ^ 2 * (1 + (Real.pi * ξ) ^ 2)

lemma integrable_sepWeight2 {V : ℝ → ℂ} (hVi : ∀ k : ℕ, Integrable (fun ξ => |ξ| ^ k * ‖V ξ‖)) :
    Integrable (fun ξ => ‖V ξ‖ * (1 + 2 * Real.pi * |ξ|) ^ 2 * (1 + (Real.pi * ξ) ^ 2)) := by
  have h := ((((hVi 0).add ((hVi 1).const_mul (4 * Real.pi))).add
    ((hVi 2).const_mul (5 * Real.pi ^ 2))).add ((hVi 3).const_mul (4 * Real.pi ^ 3))).add
    ((hVi 4).const_mul (4 * Real.pi ^ 4))
  refine h.congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Pi.add_apply]
  have : ξ ^ 2 = |ξ| ^ 2 := (sq_abs ξ).symm
  rw [mul_pow, this]; ring

/-- **Bound for the switched, separated sum** (core of Lemma 9.2). -/
theorem sigma_bound {D : SpectralFamily} {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) {Cw : ℝ}
    (hC : ∀ j : ℕ, j ≤ 2 → ∀ y, ‖iteratedDeriv j w y‖ ≤ Cw) {V : ℝ → ℂ} (hVc : Continuous V)
    (hVi : ∀ k : ℕ, Integrable (fun ξ => |ξ| ^ k * ‖V ξ‖)) {Y Q N : ℝ} (hY : 0 < Y)
    (hQ : 0 < Q) (hN : 1 ≤ N) {N1 K0 : ℕ} (h2 : N1 ≤ ⌊2 * N⌋₊)
    (hK0 : 4 * Real.pi * Y * N1 < K0 + 1) (S : Finset ℕ) (hS1 : ∀ c ∈ S, 1 ≤ c) {A : ℝ}
    (hA : 0 ≤ A) (R : ℕ → ℝ) (hR : ∀ c ∈ S, 0 ≤ R c)
    (hLU : ∀ c ∈ S, ∀ φ, KuzTest φ → BesselBumpClass (2 * Cw) (1 / Y) φ → ∀ x : ℕ → ℂ,
      ‖∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
          conj (x m) * x n * kloostermanSide c 1 1 m n φ‖ ≤
        A * ∑' j, excTerm (D c) Y N x j + R c * ∑ n ∈ dyadic N, ‖x n‖ ^ 2)
    (hsum : ∀ c ∈ S, ∀ x : ℕ → ℂ, Summable (excTerm (D c) Y N x)) {Bnd : ℝ}
    (hB : ∀ τ : ℝ, ∑ c ∈ S, ∑' j, excTerm (D c) Y N (twc N N1 τ) j ≤ (1 + τ ^ 2) * Bnd) :
    ‖∑ c ∈ S, ∫ ξ, V ξ * Fc w Y Q ⌊N⌋₊ N1 K0 c ξ‖ ≤
      sepConst2 V * (4 * A * Bnd + 8 * N * ∑ c ∈ S, R c) := by
  have hV : Integrable V := integrable_of_pow0 hVc (hVi 0)
  have hint : ∀ c ∈ S, Integrable (fun ξ => V ξ * Fc w Y Q ⌊N⌋₊ N1 K0 c ξ) := fun c _ =>
    integrable_V_mul hV (continuous_Fc _ _ _ _ _ _ _) (norm_Fc_le_const _ _ _ _ _ _ _)
  rw [← integral_finsetSum S hint]
  set K := 4 * A * Bnd + 8 * N * ∑ c ∈ S, R c
  have hmaj := (integrable_sepWeight2 hVi).mul_const K
  unfold sepConst2
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le hmaj (Filter.Eventually.of_forall fun ξ => ?_)
  have hRs : 0 ≤ ∑ c ∈ S, R c := Finset.sum_nonneg hR
  have hper : ∀ c ∈ S, ‖Fc w Y Q ⌊N⌋₊ N1 K0 c ξ‖ ≤ (1 + 2 * Real.pi * |ξ|) ^ 2 *
      (2 * A * (∑' j, excTerm (D c) Y N (twc N N1 (-(Real.pi * ξ))) j +
        ∑' j, excTerm (D c) Y N (twc N N1 (Real.pi * ξ)) j) + 8 * R c * N) := fun c hc =>
    Fc_norm_le hw hsupp hC hY hQ hN h2 hK0 (hS1 c hc) hA (hR c hc) (hLU c hc) (hsum c hc) ξ
  have hsumF : ∑ c ∈ S, ‖Fc w Y Q ⌊N⌋₊ N1 K0 c ξ‖ ≤ (1 + 2 * Real.pi * |ξ|) ^ 2 *
      (2 * A * (∑ c ∈ S, ∑' j, excTerm (D c) Y N (twc N N1 (-(Real.pi * ξ))) j +
        ∑ c ∈ S, ∑' j, excTerm (D c) Y N (twc N N1 (Real.pi * ξ)) j) +
        8 * N * ∑ c ∈ S, R c) := by
    refine (Finset.sum_le_sum hper).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum (s := S)]
    congr 1
    refine Finset.sum_congr rfl fun c _ => by ring
  have hB1 := hB (-(Real.pi * ξ))
  have hB2 := hB (Real.pi * ξ)
  rw [neg_sq] at hB1
  have hM0 : 0 ≤ (1 + 2 * Real.pi * |ξ|) ^ 2 := by positivity
  have hp : 0 ≤ (Real.pi * ξ) ^ 2 := sq_nonneg _
  have hinner : 2 * A * (∑ c ∈ S, ∑' j, excTerm (D c) Y N (twc N N1 (-(Real.pi * ξ))) j +
        ∑ c ∈ S, ∑' j, excTerm (D c) Y N (twc N N1 (Real.pi * ξ)) j) +
        8 * N * ∑ c ∈ S, R c ≤ (1 + (Real.pi * ξ) ^ 2) * K := by
    have h8 : 0 ≤ 8 * N * ∑ c ∈ S, R c := mul_nonneg (by linarith) hRs
    have := mul_le_mul_of_nonneg_left (add_le_add hB1 hB2) (by positivity : 0 ≤ 2 * A)
    simp only [K]; nlinarith [mul_nonneg hp h8]
  calc ‖∑ c ∈ S, V ξ * Fc w Y Q ⌊N⌋₊ N1 K0 c ξ‖
      ≤ ∑ c ∈ S, ‖V ξ‖ * ‖Fc w Y Q ⌊N⌋₊ N1 K0 c ξ‖ :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun c _ => norm_mul _ _))
    _ = ‖V ξ‖ * ∑ c ∈ S, ‖Fc w Y Q ⌊N⌋₊ N1 K0 c ξ‖ := by rw [Finset.mul_sum]
    _ ≤ ‖V ξ‖ * ((1 + 2 * Real.pi * |ξ|) ^ 2 * ((1 + (Real.pi * ξ) ^ 2) * K)) :=
        mul_le_mul_of_nonneg_left (hsumF.trans (mul_le_mul_of_nonneg_left hinner hM0))
          (norm_nonneg _)
    _ = _ := by ring

end Goldbach1745928.V7.Spectral
