import Goldbach1745928.V7.Spectral.Thm102AssmTerm
import Goldbach1745928.V7.Spectral.Thm102AssmCS
import Goldbach1745928.V7.Spectral.Thm102AssmReg
import Goldbach1745928.V7.Spectral.Thm102AssmExc4
import Goldbach1745928.V7.Lichtman.Lemma51SmoothDiv

/-!
# Thm 10.2 assembly: the `(j,k)` term of `quintDual_sep` (owner: yuju)

`‖∑_ℓ ∑_{r,s} √r blk‖ ≤ K (1+|j|)³(1+|k|)³ (2X)^ε √G2`.
-/

noncomputable section

open Complex Finset ComplexConjugate
open scoped Classical

namespace Goldbach1745928.V7.Spectral
namespace Thm102S

/-- Per `n''`: the regular and exceptional pieces, after Cauchy–Schwarz over `(r,s)`. -/
lemma per_n_bound {c A x1 y1 x2 y2 Kr Ke t P F1 F2 G : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hx1 : 0 ≤ x1) (hy1 : 0 ≤ y1) (hx2 : 0 ≤ x2) (hy2 : 0 ≤ y2) (hKr : 0 ≤ Kr) (hKe : 0 ≤ Ke)
    (ht : 1 ≤ t) (hP : 0 ≤ P) (hF1 : 0 ≤ F1) (hF2 : 0 ≤ F2) (hG : F1 + F2 ≤ G)
    (h1 : A * x1 * y1 * c ^ 2 ≤ Kr * P * F1)
    (h2 : A * x2 * y2 * c ^ 2 ≤ Ke * t ^ 2 * P * (F1 + F2)) :
    c * Real.sqrt A * (3 * (Real.sqrt x1 * Real.sqrt y1) + Real.sqrt x2 * Real.sqrt y2) ≤
      4 * Real.sqrt (Kr + Ke) * t * Real.sqrt (P * G) := by
  have hG0 : 0 ≤ G := by linarith
  have e1 : c * Real.sqrt A * (3 * (Real.sqrt x1 * Real.sqrt y1) + Real.sqrt x2 * Real.sqrt y2)
      = 3 * (c * Real.sqrt A * (Real.sqrt x1 * Real.sqrt y1)) +
        c * Real.sqrt A * (Real.sqrt x2 * Real.sqrt y2) := by ring
  rw [e1, mul_sqrt4 hc hA hx1 hy1, mul_sqrt4 hc hA hx2 hy2]
  have hb : Real.sqrt ((Kr + Ke) * t ^ 2 * (P * G)) =
      Real.sqrt (Kr + Ke) * t * Real.sqrt (P * G) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have k1 : Real.sqrt (A * x1 * y1 * c ^ 2) ≤ Real.sqrt ((Kr + Ke) * t ^ 2 * (P * G)) := by
    apply Real.sqrt_le_sqrt
    calc A * x1 * y1 * c ^ 2 ≤ Kr * P * F1 := h1
      _ ≤ (Kr + Ke) * t ^ 2 * (P * G) := by
        have : Kr ≤ (Kr + Ke) * t ^ 2 := by nlinarith
        have : F1 ≤ G := by linarith
        have : 0 ≤ P * F1 := by positivity
        calc Kr * P * F1 = Kr * (P * F1) := by ring
          _ ≤ ((Kr + Ke) * t ^ 2) * (P * G) := by
            apply mul_le_mul (by assumption) (mul_le_mul_of_nonneg_left (by assumption) hP)
              (by positivity) (by positivity)
          _ = _ := by ring
  have k2 : Real.sqrt (A * x2 * y2 * c ^ 2) ≤ Real.sqrt ((Kr + Ke) * t ^ 2 * (P * G)) := by
    apply Real.sqrt_le_sqrt
    calc A * x2 * y2 * c ^ 2 ≤ Ke * t ^ 2 * P * (F1 + F2) := h2
      _ ≤ (Kr + Ke) * t ^ 2 * (P * G) := by
        have : Ke * t ^ 2 ≤ (Kr + Ke) * t ^ 2 := by nlinarith
        calc Ke * t ^ 2 * P * (F1 + F2) = (Ke * t ^ 2) * (P * (F1 + F2)) := by ring
          _ ≤ ((Kr + Ke) * t ^ 2) * (P * G) := by
            apply mul_le_mul (by assumption) (mul_le_mul_of_nonneg_left hG hP)
              (by positivity) (by positivity)
  rw [hb] at k1 k2
  linarith

/-- Fixed `ℓ`: from per-term bounds and the two `(r,s)` leaves to a bound for the `(r,s)`-sum. -/
lemma ell_abstract (T : Finset ℕ) (R S : ℝ) (hR : 0 ≤ R) (term : ℕ → ℕ → ℂ) (c : ℕ → ℝ)
    (x1 : ℕ → ℕ → ℝ) (y1 x2 y2 : ℕ → ℕ → ℕ → ℝ) {Q Kr Ke t P F2 G : ℝ} (F1 : ℕ → ℝ)
    (hQ : 0 ≤ Q) (hc : ∀ n, 0 ≤ c n) (hx1 : ∀ r s, 0 ≤ x1 r s) (hy1 : ∀ r s n, 0 ≤ y1 r s n)
    (hx2 : ∀ r s n, 0 ≤ x2 r s n) (hy2 : ∀ r s n, 0 ≤ y2 r s n) (hKr : 0 ≤ Kr) (hKe : 0 ≤ Ke)
    (ht : 1 ≤ t) (hP : 0 ≤ P) (hF1 : ∀ n ∈ T, 0 ≤ F1 n) (hF2 : 0 ≤ F2)
    (hG : ∀ n ∈ T, F1 n + F2 ≤ G)
    (hterm : ∀ r ∈ dyadic R, ∀ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
      ‖term r s‖ ≤ Real.sqrt (2 * R) * Q * ∑ n ∈ T, c n *
        (3 * (Real.sqrt (x1 r s) * Real.sqrt (y1 r s n)) +
          Real.sqrt (x2 r s n) * Real.sqrt (y2 r s n)))
    (h1 : ∀ n ∈ T, 2 * R * rsSum R S x1 * rsSum R S (fun r s => y1 r s n) * c n ^ 2 ≤
      Kr * P * F1 n)
    (h2 : ∀ n ∈ T, 2 * R * rsSum R S (fun r s => x2 r s n) * rsSum R S (fun r s => y2 r s n) *
      c n ^ 2 ≤ Ke * t ^ 2 * P * (F1 n + F2)) :
    ‖∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s), term r s‖ ≤
      Q * T.card * (4 * Real.sqrt (Kr + Ke) * t * Real.sqrt (P * G)) := by
  have hsR := Real.sqrt_nonneg (2 * R)
  have step1 : ‖∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s), term r s‖ ≤
      rsSum R S (fun r s => ‖term r s‖) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => norm_sum_le _ _)
  refine step1.trans ((rsSum_le R S hterm).trans ?_)
  rw [rsSum_mul, rsSum_swap]
  have key : ∀ n ∈ T, rsSum R S (fun r s => c n * (3 * (Real.sqrt (x1 r s) *
      Real.sqrt (y1 r s n)) + Real.sqrt (x2 r s n) * Real.sqrt (y2 r s n))) * Real.sqrt (2 * R) ≤
      4 * Real.sqrt (Kr + Ke) * t * Real.sqrt (P * G) := by
    intro n hn
    rw [rsSum_mul, rsSum_add, rsSum_mul]
    have cs1 := rsSum_cs R S x1 (fun r s => y1 r s n) hx1 (fun r s => hy1 r s n)
    have cs2 := rsSum_cs R S (fun r s => x2 r s n) (fun r s => y2 r s n) (fun r s => hx2 r s n)
      (fun r s => hy2 r s n)
    have hb := per_n_bound (hc n) (by linarith : (0 : ℝ) ≤ 2 * R) (rsSum_nonneg' R S hx1)
      (rsSum_nonneg' R S (fun r s => hy1 r s n)) (rsSum_nonneg' R S (fun r s => hx2 r s n))
      (rsSum_nonneg' R S (fun r s => hy2 r s n)) hKr hKe ht hP (hF1 n hn) hF2 (hG n hn)
      (by have := h1 n hn; linarith) (by have := h2 n hn; linarith)
    have hc0 := hc n
    calc c n * (3 * rsSum R S (fun r s => Real.sqrt (x1 r s) * Real.sqrt (y1 r s n)) +
          rsSum R S (fun r s => Real.sqrt (x2 r s n) * Real.sqrt (y2 r s n))) *
          Real.sqrt (2 * R)
        ≤ c n * Real.sqrt (2 * R) * (3 * (Real.sqrt (rsSum R S x1) *
            Real.sqrt (rsSum R S (fun r s => y1 r s n))) +
          Real.sqrt (rsSum R S (fun r s => x2 r s n)) *
            Real.sqrt (rsSum R S (fun r s => y2 r s n))) := by
          have := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left cs1
            (by norm_num : (0 : ℝ) ≤ 3)) cs2) (mul_nonneg hc0 hsR)
          linarith
      _ ≤ _ := hb
  calc Real.sqrt (2 * R) * Q * ∑ n ∈ T, rsSum R S (fun r s => c n * (3 * (Real.sqrt (x1 r s) *
          Real.sqrt (y1 r s n)) + Real.sqrt (x2 r s n) * Real.sqrt (y2 r s n)))
      = Q * ∑ n ∈ T, rsSum R S (fun r s => c n * (3 * (Real.sqrt (x1 r s) *
          Real.sqrt (y1 r s n)) + Real.sqrt (x2 r s n) * Real.sqrt (y2 r s n))) *
          Real.sqrt (2 * R) := by rw [← Finset.sum_mul]; ring
      _ ≤ Q * ∑ n ∈ T, 4 * Real.sqrt (Kr + Ke) * t * Real.sqrt (P * G) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum key) hQ
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The `(j,k)` term. -/
theorem jk_bound {Dsp : SpectralFamily} (hK : KuznetsovHyp Dsp) (hKS : KimSarnakHyp Dsp)
    (hABL : ABLFactorizationHyp Dsp) (hLS : SpectralLargeSieve Dsp) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : ℤ) (C D N R S ε0 M : ℝ), AsCtx a C D N R S ε0 M →
    ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b → QuintCoprime a b →
    ∀ w : ℝ → ℝ → ℝ → ℂ, (∀ x y z, ‖w x y z‖ ≤ 1) →
    ∀ sgn : ℤ, (sgn = 1 ∨ sgn = -1) → ∀ j k : ℤ,
    ‖∑ ℓ ∈ range 3, ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
        (Real.sqrt r : ℂ) * blk r s (sgn * a) M N (phaseM j k)
          (fun n => phaseN b w (sgn * a) a C M N j k ℓ r s n)
          (psiT (om * (k - j)) (Z0 a C M N r s * 2 ^ ℓ))‖ ≤
      K * ((1 + |(j : ℝ)|) ^ 3 * (1 + |(k : ℝ)|) ^ 3) *
        ((2 * asX a C D N R S) ^ ε * Real.sqrt (asG2 a C M N R S b)) := by
  set e : ℝ := min (ε / 10) 1 with he_def
  have he : 0 < e := lt_min (by positivity) one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have he7 : 10 * e ≤ ε := by have := min_le_left (ε / 10) 1; linarith
  obtain ⟨Cb, Cε, CA0, hCb, hCε, hCA0, hterm⟩ := term_bound hK hKS hABL hLS he
  obtain ⟨Kr, hKr, hreg⟩ := reg_rs_proved Cb Cε e hCb hCε he he1
  obtain ⟨C95, hC95, h95⟩ := excM_sum_levels hK hKS hLS e he
  obtain ⟨Ke, hKe, hexc⟩ := exc_rs_proved Cb Cε C95 e hCb hCε hC95 he he1
  obtain ⟨Cs, hCs, hcard⟩ := Goldbach1745928.V7.Lichtman.card_smoothDivisors_le he
  have hexc' := hexc Dsp (fun Q X M τ hQ hX hM => (h95 Q X M τ hQ hX hM).2)
  refine ⟨3 * (CA0 * (2 * Cs) * (4 * Real.sqrt (Kr + Ke))), by positivity, ?_⟩
  intro a C D N R S ε0 M hctx b hb hab w hw sgn hsgn j k
  obtain ⟨ha1, hC0, hS0, hR0, hN0, hM0, hX⟩ := asCtx_basic hctx
  have hctx' := hctx
  obtain ⟨ha, hC, hD, hN, hR, hS, -, -, hM, -⟩ := hctx'
  set X2 : ℝ := 2 * asX a C D N R S with hX2def
  have hRS : 1 / 2 ≤ R * S := by nlinarith
  have hX21 : 1 ≤ X2 := by
    have : 1 ≤ 2 * (|(a : ℝ)| * N * R * S) := by
      have h1 : 1 ≤ |(a : ℝ)| * N := one_le_mul_of_one_le_of_one_le ha1 hN
      have : |(a : ℝ)| * N * R * S = (|(a : ℝ)| * N) * (R * S) := by ring
      rw [this]; nlinarith
    linarith
  set T := smoothDivisors a (2 * N) with hT
  have hcardT : (T.card : ℝ) ≤ 2 * Cs * X2 ^ e := by
    have h1 := hcard a ha (2 * N) (by linarith)
    have h2 : |(a : ℝ)| * (2 * N) ≤ 2 * X2 := by
      have : |(a : ℝ)| * (2 * N) ≤ 4 * (|(a : ℝ)| * N * R * S) := by
        have h0 : 0 ≤ |(a : ℝ)| * N := by positivity
        nlinarith
      linarith
    have h3 : (|(a : ℝ)| * (2 * N)) ^ e ≤ (2 * X2) ^ e :=
      Real.rpow_le_rpow (by positivity) h2 he.le
    have h4 : (2 * X2) ^ e ≤ 2 * X2 ^ e := by
      rw [Real.mul_rpow (by norm_num) (by linarith)]
      have : (2 : ℝ) ^ e ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
      rw [Real.rpow_one] at this
      exact mul_le_mul_of_nonneg_right this (by positivity)
    calc (T.card : ℝ) ≤ Cs * (|(a : ℝ)| * (2 * N)) ^ e := h1
      _ ≤ Cs * (2 * X2 ^ e) := mul_le_mul_of_nonneg_left (h3.trans h4) hCs.le
      _ = _ := by ring
  set τ' : ℝ := om * (k - j)
  set t : ℝ := 1 + |om * (j + k)| with ht
  have ht1 : 1 ≤ t := by have := abs_nonneg (om * (j + k)); linarith
  set Mf : ℝ := M / (S * (1 + asW a C M N R S)) with hMf
  have hW0 : 0 ≤ asW a C M N R S := by unfold asW; positivity
  have hMf0 : 0 ≤ Mf := by positivity
  set F1 : ℕ → ℝ := fun n => asF1 a C M N R S b n
  set F2 : ℝ := asF2 C M N R S b
  have hbt : ∀ n, 0 ≤ bTildeNormSq b N R S n := fun n => by
    unfold bTildeNormSq; positivity
  have hF1 : ∀ n, 0 ≤ F1 n := fun n => by
    simp only [F1]; unfold asF1 asAm; have := hbt n; positivity
  have hF2 : 0 ≤ F2 := by simp only [F2]; unfold asF2; have := hbt 1; positivity
  set G : ℝ := ∑ n ∈ T, F1 n + F2 with hG
  have hGle : ∀ n ∈ T, F1 n + F2 ≤ G := fun n hn => by
    have := Finset.single_le_sum (fun i _ => hF1 i) hn
    simp only [hG]; linarith
  have hPG : Real.sqrt (X2 ^ (10 * e) * Mf * G) =
      X2 ^ (5 * e) * Real.sqrt (asG2 a C M N R S b) := by
    have e1 : X2 ^ (10 * e) * Mf * G = (X2 ^ (5 * e)) ^ 2 * asG2 a C M N R S b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      simp only [asG2, hG, hMf, F1, F2, hT]; push_cast; ring_nf
    rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hN2 : ∀ n : ℕ, 0 ≤ N / 2 / n := fun n => by positivity
  have hell : ∀ ℓ ∈ range 3,
      ‖∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
        (Real.sqrt r : ℂ) * blk r s (sgn * a) M N (phaseM j k)
          (fun n => phaseN b w (sgn * a) a C M N j k ℓ r s n)
          (psiT (om * (k - j)) (Z0 a C M N r s * 2 ^ ℓ))‖ ≤
      (1 + |τ'|) ^ 2 * CA0 * X2 ^ (4 * e) * T.card *
        (4 * Real.sqrt (Kr + Ke) * t * Real.sqrt (X2 ^ (10 * e) * Mf * G)) := by
    intro ℓ hℓ
    have hℓ2 : ℓ ≤ 2 := by simp at hℓ; omega
    have hZ : ∀ r s : ℕ, 0 ≤ Z0 a C M N r s * 2 ^ ℓ := fun r s =>
      mul_nonneg (Z0_nonneg a hC0.le M N r s) (by positivity)
    have hy : ∀ n ∈ T, rsSum R S (fun r s => l2sq (N / 2 / n)
        (pieceCoef (sgn * a) (fun m => phaseN b w (sgn * a) a C M N j k ℓ r s m) n)) ≤
        bTildeNormSq b N R S n := fun n hn => by
      have hn1 : 1 ≤ n := by
        simp only [hT, smoothDivisors, Finset.mem_filter, Finset.mem_Icc] at hn; exact hn.1.1
      exact sum_rs_l2_piece b w hw (sgn * a) a C M hN0.le hR0.le hS0.le j k ℓ hn1
    have hc2 : ∀ n : ℕ, ((|(a : ℝ)| * n) ^ ((7 / 32 : ℝ) / 2)) ^ 2 =
        (|(a : ℝ)| * n) ^ (7 / 32 : ℝ) := fun n => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    refine ell_abstract T R S hR0.le _ (fun n => (|(a : ℝ)| * n) ^ ((7 / 32 : ℝ) / 2))
      (fun r s => tReg Cb Cε e a C M N ℓ r s M
        (l2sq M (fun m => conj (eT (om * (j + k)) (Real.sqrt m)))))
      (fun r s n => tReg Cb Cε e a C M N ℓ r s (N / 2 / n)
        (l2sq (N / 2 / n) (pieceCoef (sgn * a)
          (fun m => phaseN b w (sgn * a) a C M N j k ℓ r s m) n)))
      (fun r s n => 4 * Cb / (1 + Z0 a C M N r s * 2 ^ ℓ) *
        excMq Dsp (r * s) (1 + 3 / Zh a C M N R S ℓ / Real.sqrt (asX0 N R S n)) M (om * (j + k)))
      (fun r s n => 4 * Cb / (1 + Z0 a C M N r s * 2 ^ ℓ) *
        w91 Cε e r s (asX0 N R S n) (N / 2 / n) (l2sq (N / 2 / n) (pieceCoef (sgn * a)
          (fun m => phaseN b w (sgn * a) a C M N j k ℓ r s m) n)))
      F1 (by positivity) (fun n => by positivity)
      (fun r s => regBd_nonneg hCb (hZ r s) hCε (by positivity) hM0.le
        (by unfold l2sq; positivity))
      (fun r s n => regBd_nonneg hCb (hZ r s) hCε (by positivity) (hN2 n)
        (by unfold l2sq; positivity))
      (fun r s n => mul_nonneg (div_nonneg (by positivity) (by linarith [hZ r s]))
        (excMq_nonneg _ _ (by
          have : 0 ≤ 3 / Zh a C M N R S ℓ / Real.sqrt (asX0 N R S n) := by
            have := Zh_nonneg a hC0 hM0.le hN0.le hR0 hS0 ℓ; positivity
          linarith) _ _))
      (fun r s n => mul_nonneg (div_nonneg (by positivity) (by linarith [hZ r s]))
        (w91_nonneg' r s hCε (by unfold asX0; positivity) (hN2 n) (by unfold l2sq; positivity)))
      hKr hKe ht1 (by positivity) (fun n _ => hF1 n) hF2 hGle ?_ ?_ ?_
    · intro r hr s hs
      refine (hterm a C D N R S ε0 M hctx sgn hsgn j k ℓ hℓ2
        (fun r s n => phaseN b w (sgn * a) a C M N j k ℓ r s n)
        (fun r s n hn => hab n r s fun h0 => hn (by simp [phaseN, h0])) r hr s hs).trans
        (le_of_eq ?_)
      ring
    · intro n hn
      have := hreg a C D N R S ε0 M hctx ℓ hℓ2 (om * (j + k))
        (fun r s => pieceCoef (sgn * a) (fun m => phaseN b w (sgn * a) a C M N j k ℓ r s m) n) n
        (by simp only [hT, smoothDivisors, Finset.mem_filter, Finset.mem_Icc] at hn; exact hn.1.1)
        _ (hy n hn)
      rw [hc2]
      have hc0 : 0 ≤ (|(a : ℝ)| * n) ^ (7 / 32 : ℝ) := by positivity
      calc _ ≤ Kr * X2 ^ (10 * e) * Mf * ((N / n + R * S + asAm a C M N S) *
            (M + R * S + asAm a C M N S) * bTildeNormSq b N R S n) *
            (|(a : ℝ)| * n) ^ (7 / 32 : ℝ) := mul_le_mul_of_nonneg_right this hc0
        _ = _ := by simp only [F1, asF1]; ring
    · intro n hn
      have := hexc' a C D N R S ε0 M hctx b hb ℓ hℓ2 (om * (j + k))
        (fun r s => pieceCoef (sgn * a) (fun m => phaseN b w (sgn * a) a C M N j k ℓ r s m) n)
        n hn (hy n hn)
      rw [hc2]
      refine this.trans (le_of_eq ?_)
      simp only [F1, F2, ht]; ring
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hell)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hPG] at hsum
  refine hsum.trans ?_
  have hw := tau_weights j k
  have hXe : X2 ^ (4 * e) * X2 ^ e * X2 ^ (5 * e) ≤ X2 ^ ε := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hX21 (by linarith)
  have hG0 := Real.sqrt_nonneg (asG2 a C M N R S b)
  have hτ0 : 0 ≤ (1 + |τ'|) ^ 2 := by positivity
  have hsK := Real.sqrt_nonneg (Kr + Ke)
  calc ((3 : ℕ) : ℝ) * ((1 + |τ'|) ^ 2 * CA0 * X2 ^ (4 * e) * T.card *
        (4 * Real.sqrt (Kr + Ke) * t * (X2 ^ (5 * e) * Real.sqrt (asG2 a C M N R S b))))
      ≤ 3 * ((1 + |τ'|) ^ 2 * CA0 * X2 ^ (4 * e) * (2 * Cs * X2 ^ e) *
        (4 * Real.sqrt (Kr + Ke) * t * (X2 ^ (5 * e) * Real.sqrt (asG2 a C M N R S b)))) := by
        push_cast
        gcongr
    _ = 3 * (CA0 * (2 * Cs) * (4 * Real.sqrt (Kr + Ke))) * ((1 + |τ'|) ^ 2 * t) *
          ((X2 ^ (4 * e) * X2 ^ e * X2 ^ (5 * e)) * Real.sqrt (asG2 a C M N R S b)) := by ring
    _ ≤ _ := by
        gcongr

end Thm102S
end Goldbach1745928.V7.Spectral
