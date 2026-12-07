import Goldbach1745928.V7.Spectral.Exceptional919

/-!
# Level-`c` upper bound for the Kloosterman side (Lemma 9.2, owner: spec2)

`‖∑_{m,n} conj(b_m) b_n KS_c(m,n;φ)‖ ≤ 4C_b ∑_j Y^{2t_j}|∑ b_n ρ_{j∞}(n)|² + R` for any
admissible `φ ∈ BesselBumpClass B (1/Y)`.
-/

noncomputable section

open Complex Finset ComplexConjugate MeasureTheory
open scoped ENNReal Classical

namespace Goldbach1745928.V7.Spectral

set_option maxHeartbeats 1000000 in
theorem level_upper {D : SpectralFamily} (hKS : KimSarnakHyp D) {T : BesselTransforms}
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
    {q : ℕ} (hq : 1 ≤ q) (hY2 : 2 ≤ Y) {N : ℝ} (hN : 1 ≤ N)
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

end Goldbach1745928.V7.Spectral
