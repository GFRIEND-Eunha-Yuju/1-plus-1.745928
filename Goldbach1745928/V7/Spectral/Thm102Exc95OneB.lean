import Goldbach1745928.V7.Spectral.Thm102Exc95OneA

/-!
# Lichtman Theorem 9.5 for `N ≥ 1/2`: level bounds (adapted from spec2)

Copies of spec2's `Fc_norm_le`, `sigma_bound` (Lemma 9.2), `level_upper`, `level_919` with the
hypothesis `1 ≤ N` weakened to `1/2 ≤ N` (only `1/2 ≤ N` and `∑ ‖b_n‖² ≤ 2N` are used).
-/

noncomputable section

open Complex Finset ComplexConjugate MeasureTheory
open scoped ENNReal Classical

namespace Goldbach1745928.V7.Spectral

/-- **Bound for `Fc`** at one level `c`, from an abstract level-`c` upper bound. -/
theorem e1_Fc_norm_le {D : SpectralFamily} {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) {Cw : ℝ}
    (hC : ∀ j : ℕ, j ≤ 2 → ∀ y, ‖iteratedDeriv j w y‖ ≤ Cw) {Y Q N : ℝ} (hY : 0 < Y)
    (hQ : 0 < Q) (hN : 1 / 2 ≤ N) {N1 K0 : ℕ} (h2 : N1 ≤ ⌊2 * N⌋₊)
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
  have hlx := e1_l2_twc hN h2 (-(Real.pi * ξ))
  have hly := e1_l2_twc hN h2 (Real.pi * ξ)
  set Ex := ∑' j, excTerm (D c) Y N x j
  set Ey := ∑' j, excTerm (D c) Y N y j
  have hRl : M * (R * (2 * ∑ n ∈ dyadic N, ‖x n‖ ^ 2 + 2 * ∑ n ∈ dyadic N, ‖y n‖ ^ 2)) ≤
      M * (R * (8 * N)) := by gcongr; linarith
  rw [← hMe]
  nlinarith


/-- **Bound for the switched, separated sum** (core of Lemma 9.2). -/
theorem e1_sigma_bound {D : SpectralFamily} {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) {Cw : ℝ}
    (hC : ∀ j : ℕ, j ≤ 2 → ∀ y, ‖iteratedDeriv j w y‖ ≤ Cw) {V : ℝ → ℂ} (hVc : Continuous V)
    (hVi : ∀ k : ℕ, Integrable (fun ξ => |ξ| ^ k * ‖V ξ‖)) {Y Q N : ℝ} (hY : 0 < Y)
    (hQ : 0 < Q) (hN : 1 / 2 ≤ N) {N1 K0 : ℕ} (h2 : N1 ≤ ⌊2 * N⌋₊)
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
    e1_Fc_norm_le hw hsupp hC hY hQ hN h2 hK0 (hS1 c hc) hA (hR c hc) (hLU c hc) (hsum c hc) ξ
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

set_option maxHeartbeats 1000000 in
theorem e1_level_upper {D : SpectralFamily} (hKS : KimSarnakHyp D) {T : BesselTransforms}
    (hKI : KuznetsovIdentity D T) 
    {B Cb Cr Cv Y : ℝ}
    (hCb : ∀ f, BesselBumpClass B (1 / Y) f → ∀ t : ℝ, 0 < t → t < 1 / 2 →
      ‖T.hat f (t * I)‖ ≤ Cb * (1 + (1 / Y) ^ (-2 * t)) / (1 + 1 / Y))
    (hCr : ∀ X : ℝ, 0 < X → ∀ f, BesselBumpClass B X f →
      (∀ r : ℝ, ‖T.hat f r‖ ≤ Cr * (1 + |Real.log X|) / (1 + X) ∧
        ‖T.check f r‖ ≤ Cr * (1 + |Real.log X|) / (1 + X)) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ‖T.tilde f ℓ‖ ≤ Cr * (1 + |Real.log X|) / (1 + X)))
    (hCv : ∀ X : ℝ, 0 < X → ∀ f, BesselBumpClass B X f →
      (∀ r : ℝ, max (2 * X) 1 ≤ |r| →
        ‖T.hat f r‖ ≤ Cv * (|r| ^ (-(5 / 2 : ℝ)) + X / |r| ^ 3) ∧
        ‖T.check f r‖ ≤ Cv * (|r| ^ (-(5 / 2 : ℝ)) + X / |r| ^ 3)) ∧
      (∀ ℓ : ℕ, max (2 * X) 1 ≤ (ℓ : ℝ) →
        ‖T.tilde f ℓ‖ ≤ Cv * ((ℓ : ℝ) ^ (-(5 / 2 : ℝ)) + X / (ℓ : ℝ) ^ 3)))
    (hCb0 : 0 ≤ Cb) (hCr0 : 0 ≤ Cr) (hCv0 : 0 ≤ Cv) {CM CH CE ε : ℝ} (hCM0 : 0 ≤ CM) (hCH0 : 0 ≤ CH)
    (hCE0 : 0 ≤ CE)
    (hCM : ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
        ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
            ‖∑ n ∈ dyadic N, a n * (D q).ρ j σ n‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ ≤
          CM * K ^ 2 * (1 + μ * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2)
    (hCH : ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      ∀ G : Finset (Σ k : ℕ, Fin ((D q).holoDim k)),
        ∑ p ∈ G.filter (fun p => Even p.1 ∧ 2 ≤ p.1 ∧ (p.1 : ℝ) ≤ K),
            ((p.1 - 1).factorial : ℝ) / (4 * Real.pi) ^ (p.1 - 1) *
              ‖∑ n ∈ dyadic N, a n * holoCoef (D q) σ p n‖ ^ 2 ≤
          CH * K ^ 2 * (1 + μ * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2)
    (hCE : ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
        ∑ c, ∫⁻ r in Set.Icc (-K) K,
            ENNReal.ofReal (‖∑ n ∈ dyadic N, a n * (D q).eis c σ n r‖ ^ 2) ≤
          ENNReal.ofReal (CE * K ^ 2 * (1 + μ * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2))
    {q : ℕ} (hq : 1 ≤ q) (hY2 : 2 ≤ Y) {N : ℝ} (hN : 1 / 2 ≤ N)
    (φ : ℝ → ℂ) (hφK : KuzTest φ) (hφB : BesselBumpClass B (1 / Y) φ)
    (b : ℕ → ℂ) (hsum : Summable (excTerm (D q) Y N b)) :
    ‖∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (b m) * b n * kloostermanSide q 1 1 m n φ‖ ≤
      4 * Cb * ∑' j, excTerm (D q) Y N b j +
        (Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE) *
          (1 + 1 / q * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖b n‖ ^ 2 := by
  set Y' := 1 / Y with hY'def
  have hY0 : 0 < Y := by linarith
  have hY' : 0 < Y' := by positivity
  have hY'h : Y' ≤ 1 / 2 := by
    rw [hY'def]; exact one_div_le_one_div_of_le (by norm_num) hY2
  have hcusp := LichtmanCusp.infty q hq
  have hσ : IsScalingMatrix q 1 := (lichtmanCusp_facts hcusp).2.2
  obtain ⟨sH, sM, iE, hid⟩ := kuznetsov_bilinear hKI hq hσ hφK N b
  set l2 := ∑ n ∈ dyadic N, ‖b n‖ ^ 2
  have hl2 : 0 ≤ l2 := by positivity
  set V := 1 / (q : ℝ) * N ^ (1 + ε)
  have hV : 0 ≤ V := by positivity
  have hlogY : |Real.log Y'| = Real.log Y := by
    rw [hY'def, one_div, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
  have h1 : ∀ r : ℝ, ‖T.hat φ r‖ ≤ Cr * (1 + Real.log Y) := by
    intro r
    have := ((hCr Y' hY' _ hφB).1 r).1
    rw [hlogY] at this
    have hx : (1 + Real.log Y) / (1 + Y') ≤ 1 + Real.log Y := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Y)]
    calc _ ≤ Cr * (1 + Real.log Y) / (1 + Y') := this
      _ = Cr * ((1 + Real.log Y) / (1 + Y')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx hCr0
  have hmax2 : ∀ x : ℝ, 1 ≤ x → max (2 * Y') 1 ≤ x := fun x hx => max_le (by linarith) hx
  have h2 : ∀ r : ℝ, 1 ≤ |r| → ‖T.hat φ r‖ ≤ 2 * Cv / (|r| ^ 2 * Real.sqrt |r|) := fun r hr =>
    ((hCv Y' hY' _ hφB).1 r (hmax2 _ hr)).1.trans (bessel_tail hCv0 hY'.le (by linarith) hr)
  have h3 : ∀ ℓ : ℕ, 1 ≤ ℓ → ‖T.tilde φ ℓ‖ ≤ 2 * Cv / ((ℓ : ℝ) ^ 2 * Real.sqrt ℓ) := by
    intro ℓ hℓ
    have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    exact ((hCv Y' hY' _ hφB).2 ℓ (hmax2 _ hℓ')).trans
      (bessel_tail hCv0 hY'.le (by linarith) hℓ')
  have hA0 : 0 ≤ Cr * (1 + Real.log Y) :=
    mul_nonneg hCr0 (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Y)])
  obtain ⟨hreg, hrest⟩ := spec_rest (D q) T 1 b φ hA0
    (by positivity : 0 ≤ 2 * Cv) hCM0 hCH0 hCE0 hV h1 h2 h3
    (fun K hK F => by
      have := hCM q 1 (1 / q) hcusp K hK N (by linarith) b F
      calc _ ≤ CM * K ^ 2 * (1 + 1 / q * N ^ (1 + ε)) * l2 := this
        _ = _ := by ring)
    (fun K hK G => by
      have := hCH q 1 (1 / q) hcusp K hK N (by linarith) b G
      calc _ ≤ CH * K ^ 2 * (1 + 1 / q * N ^ (1 + ε)) * l2 := this
        _ = _ := by ring)
    (fun K hK => by
      have := hCE q 1 (1 / q) hcusp K hK N (by linarith) b
      calc _ ≤ ENNReal.ofReal (CE * K ^ 2 * (1 + 1 / q * N ^ (1 + ε)) * l2) := this
        _ = _ := by congr 1; ring)
    sH iE
  have hid' : ((1 / (2 * Real.pi) : ℂ) * ∑' p, holoB (D q) T 1 N b φ p
      + (1 / Real.pi : ℂ) * ∑ c, ∫ r, eisB (D q) T 1 N b φ c r)
      + ∑' j, maassB (D q) T 1 N b φ j =
        ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (b m) * b n * kloostermanSide q 1 1 m n φ := by
    rw [← hid]; ring
  have hexc : ∀ j, (D q).IsExceptional j → ‖maassB (D q) T 1 N b φ j‖ ≤
      4 * Cb * excTerm (D q) Y N b j := by
    intro j hj
    obtain ⟨e, ht0, ht, _, hcosh, hc0, hc1⟩ := exc_facts (D q) (hKS.exceptional_bound q hq) j hj
    set t := ((D q).κ j).im
    have hcos : 1 / 2 ≤ Real.cos (Real.pi * t) := by
      rw [← Real.cos_pi_div_three]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      nlinarith [Real.pi_pos]
    have hhat := hCb φ hφB t ht0 (by linarith)
    have hX : Y' ^ (-2 * t) = Y ^ (2 * t) := by
      rw [hY'def, one_div, Real.inv_rpow hY0.le, show -2 * t = -(2 * t) by ring,
        Real.rpow_neg hY0.le, inv_inv]
    rw [hX] at hhat
    have hYt : 1 ≤ Y ^ (2 * t) := Real.one_le_rpow (by linarith) (by linarith)
    have hhat' : ‖T.hat φ (t * I)‖ ≤ 2 * Cb * Y ^ (2 * t) := by
      refine hhat.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg hCb0 hY'.le, mul_nonneg hCb0 (by linarith : (0 : ℝ) ≤ Y ^ (2 * t)),
        mul_nonneg (mul_nonneg hCb0 hY'.le) (by linarith : (0 : ℝ) ≤ Y ^ (2 * t))]
    have hex : excTerm (D q) Y N b j = Y ^ (2 * t) * ‖linF N b (fun n => (D q).ρ j 1 n)‖ ^ 2 := by
      unfold excTerm; rw [if_pos hj]; rfl
    simp only [maassB]
    rw [norm_mul, norm_div, hcosh, e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hc0, hex]
    set L := ‖linF N b (fun n => (D q).ρ j 1 n)‖ ^ 2
    have hL : 0 ≤ L := by positivity
    rw [mul_div_assoc', div_le_iff₀ hc0]
    calc L * ‖T.hat φ (t * I)‖ ≤ L * (2 * Cb * Y ^ (2 * t)) := mul_le_mul_of_nonneg_left hhat' hL
      _ = 4 * Cb * (Y ^ (2 * t) * L) * (1 / 2) := by ring
      _ ≤ 4 * Cb * (Y ^ (2 * t) * L) * Real.cos (Real.pi * t) :=
          mul_le_mul_of_nonneg_left hcos (by positivity)
  have hE : ∀ F : Finset (D q).MaassIdx, ∑ j ∈ F.filter (fun j => (D q).IsExceptional j),
      ‖maassB (D q) T 1 N b φ j‖ ≤ 4 * Cb * ∑' j, excTerm (D q) Y N b j := by
    intro F
    refine (Finset.sum_le_sum fun j hj => hexc j (Finset.mem_filter.mp hj).2).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun j _ =>
      excTerm_nonneg _ hY0.le N b j) (by positivity)
  have hU := spec_upper sM (fun j => (D q).IsExceptional j) hE hreg hrest hid'
  refine hU.trans ?_
  have hS : 0 ≤ CM + 4 * CH + CE := by positivity
  have hRR : (2 * Cv + 16 * (2 * Cv)) * (4 * (CH * l2)) * (1 + V) +
      (Cr * (1 + Real.log Y) + 16 * (2 * Cv)) * (CE * l2) * (1 + V) +
      (Cr * (1 + Real.log Y) + 16 * (2 * Cv)) * (CM * l2) * (1 + V) ≤
      (Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE) * (1 + V) * l2 := by
    have h1V : 0 ≤ (1 + V) * l2 := by positivity
    have e : (2 * Cv + 16 * (2 * Cv)) * (4 * (CH * l2)) * (1 + V) +
        (Cr * (1 + Real.log Y) + 16 * (2 * Cv)) * (CE * l2) * (1 + V) +
        (Cr * (1 + Real.log Y) + 16 * (2 * Cv)) * (CM * l2) * (1 + V) =
        ((34 * Cv) * (4 * CH) + (Cr * (1 + Real.log Y) + 32 * Cv) * CE +
          (Cr * (1 + Real.log Y) + 32 * Cv) * CM) * ((1 + V) * l2) := by ring
    rw [e, show (Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE) * (1 + V) * l2 =
      ((Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE)) * ((1 + V) * l2) by ring]
    apply mul_le_mul_of_nonneg_right _ h1V
    nlinarith [mul_nonneg hA0 hCH0, mul_nonneg hCv0 hCE0, mul_nonneg hCv0 hCM0]
  linarith

set_option maxHeartbeats 1000000 in
theorem e1_level_919 {D : SpectralFamily} (hKS : KimSarnakHyp D) {T : BesselTransforms}
    (hKI : KuznetsovIdentity D T) {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) {c sgn Y0 : ℝ} (hc : 0 < c)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hlow : ∀ Y : ℝ, 0 < Y → Y ≤ Y0 → ∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
        (T.hat (fun x => w (x / Y)) (t * I)).im = 0 ∧
        c * Y ^ (-2 * t) ≤ sgn * (T.hat (fun x => w (x / Y)) (t * I)).re)
    {B Cr Cv : ℝ} (hB : ∀ Y : ℝ, 0 < Y → BesselBumpClass B Y (fun x => w (x / Y)))
    (hCr : ∀ X : ℝ, 0 < X → ∀ f, BesselBumpClass B X f →
      (∀ r : ℝ, ‖T.hat f r‖ ≤ Cr * (1 + |Real.log X|) / (1 + X) ∧
        ‖T.check f r‖ ≤ Cr * (1 + |Real.log X|) / (1 + X)) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ‖T.tilde f ℓ‖ ≤ Cr * (1 + |Real.log X|) / (1 + X)))
    (hCv : ∀ X : ℝ, 0 < X → ∀ f, BesselBumpClass B X f →
      (∀ r : ℝ, max (2 * X) 1 ≤ |r| →
        ‖T.hat f r‖ ≤ Cv * (|r| ^ (-(5 / 2 : ℝ)) + X / |r| ^ 3) ∧
        ‖T.check f r‖ ≤ Cv * (|r| ^ (-(5 / 2 : ℝ)) + X / |r| ^ 3)) ∧
      (∀ ℓ : ℕ, max (2 * X) 1 ≤ (ℓ : ℝ) →
        ‖T.tilde f ℓ‖ ≤ Cv * ((ℓ : ℝ) ^ (-(5 / 2 : ℝ)) + X / (ℓ : ℝ) ^ 3)))
    (hCr0 : 0 ≤ Cr) (hCv0 : 0 ≤ Cv) {CM CH CE ε : ℝ} (hCM0 : 0 ≤ CM) (hCH0 : 0 ≤ CH)
    (hCE0 : 0 ≤ CE)
    (hCM : ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
        ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
            ‖∑ n ∈ dyadic N, a n * (D q).ρ j σ n‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ ≤
          CM * K ^ 2 * (1 + μ * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2)
    (hCH : ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      ∀ G : Finset (Σ k : ℕ, Fin ((D q).holoDim k)),
        ∑ p ∈ G.filter (fun p => Even p.1 ∧ 2 ≤ p.1 ∧ (p.1 : ℝ) ≤ K),
            ((p.1 - 1).factorial : ℝ) / (4 * Real.pi) ^ (p.1 - 1) *
              ‖∑ n ∈ dyadic N, a n * holoCoef (D q) σ p n‖ ^ 2 ≤
          CH * K ^ 2 * (1 + μ * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2)
    (hCE : ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
        ∑ c, ∫⁻ r in Set.Icc (-K) K,
            ENNReal.ofReal (‖∑ n ∈ dyadic N, a n * (D q).eis c σ n r‖ ^ 2) ≤
          ENNReal.ofReal (CE * K ^ 2 * (1 + μ * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2))
    {q : ℕ} (hq : 1 ≤ q) {Y : ℝ} (hY2 : 2 ≤ Y) (hYY0 : 1 / Y ≤ Y0) {N : ℝ} (hN : 1 / 2 ≤ N)
    (b : ℕ → ℂ) (hsum : Summable (excTerm (D q) Y N b)) :
    ∑' j, excTerm (D q) Y N b j ≤
      (sgn * (∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
          conj (b m) * b n * kloostermanSide q 1 1 m n (fun x => w (x * Y))).re +
        (Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE) *
          (1 + 1 / q * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖b n‖ ^ 2) / c := by
  set Y' := 1 / Y with hY'def
  have hY0 : 0 < Y := by linarith
  have hY' : 0 < Y' := by positivity
  have hY'h : Y' ≤ 1 / 2 := by
    rw [hY'def]; exact one_div_le_one_div_of_le (by norm_num) hY2
  have hφ : (fun x => w (x / Y')) = fun x => w (x * Y) := by
    funext x; rw [hY'def]; congr 1; field_simp
  have hcusp := LichtmanCusp.infty q hq
  have hσ : IsScalingMatrix q 1 := (lichtmanCusp_facts hcusp).2.2
  have hkuz := kuznetsov_bilinear hKI hq hσ (kuzTest_scale hw hsupp hY') N b
  rw [hφ] at hkuz
  obtain ⟨sH, sM, iE, hid⟩ := hkuz
  set l2 := ∑ n ∈ dyadic N, ‖b n‖ ^ 2
  have hl2 : 0 ≤ l2 := by positivity
  set V := 1 / (q : ℝ) * N ^ (1 + ε)
  have hV : 0 ≤ V := by positivity
  have hbump := hB Y' hY'
  rw [hφ] at hbump
  have hlogY : |Real.log Y'| = Real.log Y := by
    rw [hY'def, one_div, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
  have h1 : ∀ r : ℝ, ‖T.hat (fun x => w (x * Y)) r‖ ≤ Cr * (1 + Real.log Y) := by
    intro r
    have := ((hCr Y' hY' _ hbump).1 r).1
    rw [hlogY] at this
    have hx : (1 + Real.log Y) / (1 + Y') ≤ 1 + Real.log Y := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Y)]
    calc _ ≤ Cr * (1 + Real.log Y) / (1 + Y') := this
      _ = Cr * ((1 + Real.log Y) / (1 + Y')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx hCr0
  have hmax2 : ∀ x : ℝ, 1 ≤ x → max (2 * Y') 1 ≤ x := fun x hx => max_le (by linarith) hx
  have h2 : ∀ r : ℝ, 1 ≤ |r| → ‖T.hat (fun x => w (x * Y)) r‖ ≤
      2 * Cv / (|r| ^ 2 * Real.sqrt |r|) := fun r hr =>
    ((hCv Y' hY' _ hbump).1 r (hmax2 _ hr)).1.trans
      (bessel_tail hCv0 hY'.le (by linarith) hr)
  have h3 : ∀ ℓ : ℕ, 1 ≤ ℓ → ‖T.tilde (fun x => w (x * Y)) ℓ‖ ≤
      2 * Cv / ((ℓ : ℝ) ^ 2 * Real.sqrt ℓ) := by
    intro ℓ hℓ
    have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    exact ((hCv Y' hY' _ hbump).2 ℓ (hmax2 _ hℓ')).trans
      (bessel_tail hCv0 hY'.le (by linarith) hℓ')
  have hA0 : 0 ≤ Cr * (1 + Real.log Y) :=
    mul_nonneg hCr0 (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Y)])
  obtain ⟨hreg, hrest⟩ := spec_rest (D q) T 1 b (fun x => w (x * Y)) hA0
    (by positivity : 0 ≤ 2 * Cv) hCM0 hCH0 hCE0 hV h1 h2 h3
    (fun K hK F => by
      have := hCM q 1 (1 / q) hcusp K hK N (by linarith) b F
      calc _ ≤ CM * K ^ 2 * (1 + 1 / q * N ^ (1 + ε)) * l2 := this
        _ = _ := by ring)
    (fun K hK G => by
      have := hCH q 1 (1 / q) hcusp K hK N (by linarith) b G
      calc _ ≤ CH * K ^ 2 * (1 + 1 / q * N ^ (1 + ε)) * l2 := this
        _ = _ := by ring)
    (fun K hK => by
      have := hCE q 1 (1 / q) hcusp K hK N (by linarith) b
      calc _ ≤ ENNReal.ofReal (CE * K ^ 2 * (1 + 1 / q * N ^ (1 + ε)) * l2) := this
        _ = _ := by congr 1; ring)
    sH iE
  have hlow' : ∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
      (T.hat (fun x => w (x * Y)) (t * I)).im = 0 ∧
      c * Y ^ (2 * t) ≤ sgn * (T.hat (fun x => w (x * Y)) (t * I)).re := by
    intro t ht0 ht
    have := hlow Y' hY' hYY0 t ht0 ht
    rw [hφ] at this
    refine ⟨this.1, le_of_eq_of_le ?_ this.2⟩
    rw [hY'def, one_div, Real.inv_rpow hY0.le, show -2 * t = -(2 * t) by ring,
      Real.rpow_neg hY0.le, inv_inv]
  have hid' : ((1 / (2 * Real.pi) : ℂ) * ∑' p, holoB (D q) T 1 N b (fun x => w (x * Y)) p
      + (1 / Real.pi : ℂ) * ∑ c, ∫ r, eisB (D q) T 1 N b (fun x => w (x * Y)) c r)
      + ∑' j, maassB (D q) T 1 N b (fun x => w (x * Y)) j =
        ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
          conj (b m) * b n * kloostermanSide q 1 1 m n (fun x => w (x * Y)) := by
    rw [← hid]; ring
  have hL := level_lower (D q) (hKS.exceptional_bound q hq) T b _ hY0 hc hsgn hlow' sM hsum
    hreg hrest hid'
  refine hL.trans ?_
  apply div_le_div_of_nonneg_right _ hc.le
  have hS : 0 ≤ CM + 4 * CH + CE := by positivity
  have hRR : (2 * Cv + 16 * (2 * Cv)) * (4 * (CH * l2)) * (1 + V) +
      (Cr * (1 + Real.log Y) + 16 * (2 * Cv)) * (CE * l2) * (1 + V) +
      (Cr * (1 + Real.log Y) + 16 * (2 * Cv)) * (CM * l2) * (1 + V) ≤
      (Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE) * (1 + V) * l2 := by
    have h1V : 0 ≤ (1 + V) * l2 := by positivity
    have e : (2 * Cv + 16 * (2 * Cv)) * (4 * (CH * l2)) * (1 + V) +
        (Cr * (1 + Real.log Y) + 16 * (2 * Cv)) * (CE * l2) * (1 + V) +
        (Cr * (1 + Real.log Y) + 16 * (2 * Cv)) * (CM * l2) * (1 + V) =
        ((34 * Cv) * (4 * CH) + (Cr * (1 + Real.log Y) + 32 * Cv) * CE +
          (Cr * (1 + Real.log Y) + 32 * Cv) * CM) * ((1 + V) * l2) := by ring
    rw [e, show (Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE) * (1 + V) * l2 =
      ((Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE)) * ((1 + V) * l2) by ring]
    apply mul_le_mul_of_nonneg_right _ h1V
    nlinarith [mul_nonneg hA0 hCH0, mul_nonneg hCv0 hCE0, mul_nonneg hCv0 hCM0]
  linarith

end Goldbach1745928.V7.Spectral
