import Goldbach1745928.V7.Spectral.Thm102

/-!
# Completion step, leaf: comparing Lichtman's `L₁` with `𝒥` (owner: yuju)

For `M ≤ (CS/D) Y`, `Y ≥ 1`: `(D/(CS))² L₁(M)² M ≤ 16 Y² 𝒥²` (`q₀ = 1`, `θ = 7/32`).
With `P = (D/(CS))² M C⁴S³R/(|a|MN + C²S²R)`, `A = |a|MN/(C²S)`:
`P ≤ D²M/S ≤ CDY`, `P(M+RS) ≤ Y² CS(C+DR)`, `PA ≤ D²RM`, `PA² ≤ |a|NRS Y²`.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

namespace Compl

/-- Basic bounds on `P = D²C²SRM/E`, `E = a'MN + C²S²R`. -/
private lemma P_facts (a' C D N R S M Y : ℝ) (ha : 1 ≤ a') (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 / 2 ≤ S) (hM : 0 < M) (hY : 1 ≤ Y)
    (hMY : M ≤ C * S / D * Y) :
    let P := D ^ 2 * C ^ 2 * S * R * M / (a' * M * N + C ^ 2 * S ^ 2 * R)
    let A := a' * M * N / (C ^ 2 * S)
    0 ≤ P ∧ 0 ≤ A ∧ P * S ≤ D ^ 2 * M ∧ P * A ≤ D ^ 2 * R * M ∧ D * M ≤ C * S * Y := by
  intro P A
  have hS0 : 0 < S := by linarith
  have hE : 0 < a' * M * N + C ^ 2 * S ^ 2 * R := by positivity
  have hDM : D * M ≤ C * S * Y := by
    have := mul_le_mul_of_nonneg_left hMY (by linarith : (0:ℝ) ≤ D)
    rwa [show D * (C * S / D * Y) = C * S * Y by field_simp] at this
  refine ⟨by positivity, by positivity, ?_, ?_, hDM⟩
  · show D ^ 2 * C ^ 2 * S * R * M / (a' * M * N + C ^ 2 * S ^ 2 * R) * S ≤ D ^ 2 * M
    rw [div_mul_eq_mul_div, div_le_iff₀ hE]
    have : 0 ≤ D ^ 2 * M * (a' * M * N) := by positivity
    nlinarith
  · show D ^ 2 * C ^ 2 * S * R * M / (a' * M * N + C ^ 2 * S ^ 2 * R) *
      (a' * M * N / (C ^ 2 * S)) ≤ D ^ 2 * R * M
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    have : 0 ≤ D ^ 2 * R * M * (C ^ 2 * S) * (C ^ 2 * S ^ 2 * R) := by positivity
    nlinarith

private lemma PMRS (a' C D N R S M Y : ℝ) (ha : 1 ≤ a') (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 / 2 ≤ S) (hM : 0 < M) (hY : 1 ≤ Y)
    (hMY : M ≤ C * S / D * Y) :
    D ^ 2 * C ^ 2 * S * R * M / (a' * M * N + C ^ 2 * S ^ 2 * R) * (M + R * S) ≤
      Y ^ 2 * (C * S * (C + D * R)) := by
  obtain ⟨hP0, hA0, hPS, hPA, hDM⟩ := P_facts a' C D N R S M Y ha hC hD hN hR hS hM hY hMY
  set P := D ^ 2 * C ^ 2 * S * R * M / (a' * M * N + C ^ 2 * S ^ 2 * R)
  have hS0 : 0 < S := by linarith
  have hY2 : Y ≤ Y ^ 2 := by nlinarith
  have hPM : P * M ≤ C ^ 2 * S * Y ^ 2 := by
    have h1 : P * M * S ≤ D ^ 2 * M * M := by nlinarith
    have h2 : (D * M) ^ 2 ≤ (C * S * Y) ^ 2 := pow_le_pow_left₀ (by positivity) hDM 2
    have hSD : 0 < S * D ^ 2 := by positivity
    have : P * M * (S * D ^ 2) ≤ C ^ 2 * S * Y ^ 2 * (S * D ^ 2) := by nlinarith
    exact le_of_mul_le_mul_right this hSD
  have hDRM : D ^ 2 * R * M ≤ C * S * D * R * Y := by
    have := mul_le_mul_of_nonneg_left hDM (by positivity : (0:ℝ) ≤ D * R)
    nlinarith
  have hPRS : P * (R * S) ≤ C * S * D * R * Y := by
    have : P * (R * S) = R * (P * S) := by ring
    nlinarith
  have : 0 ≤ C * S * D * R := by positivity
  nlinarith

/-- Termwise bound for the `n''`-sum. -/
private lemma term1 (a' C D N R S M Y u : ℝ) (ha : 1 ≤ a') (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 / 2 ≤ S) (hM : 0 < M) (hY : 1 ≤ Y)
    (hMY : M ≤ C * S / D * Y) (hu : 0 ≤ u) :
    D ^ 2 * C ^ 2 * S * R * M / (a' * M * N + C ^ 2 * S ^ 2 * R) *
        ((u + R * S + a' * M * N / (C ^ 2 * S)) * (M + R * S + a' * M * N / (C ^ 2 * S))) ≤
      4 * Y ^ 2 * (C * S * (u + R * S) * (C + D * R) + a' * N * R * S) := by
  obtain ⟨hP0, hA0, hPS, hPA, hDM⟩ := P_facts a' C D N R S M Y ha hC hD hN hR hS hM hY hMY
  set P := D ^ 2 * C ^ 2 * S * R * M / (a' * M * N + C ^ 2 * S ^ 2 * R)
  set A := a' * M * N / (C ^ 2 * S) with hAdef
  have hS0 : 0 < S := by linarith
  have hY2 : Y ≤ Y ^ 2 := by nlinarith
  have hPMRS : P * (M + R * S) ≤ Y ^ 2 * (C * S * (C + D * R)) :=
    PMRS a' C D N R S M Y ha hC hD hN hR hS hM hY hMY
  have hDRM : D ^ 2 * R * M ≤ C * S * D * R * Y := by
    have := mul_le_mul_of_nonneg_left hDM (by positivity : (0:ℝ) ≤ D * R)
    nlinarith
  have hPAM : P * A * M ≤ Y ^ 2 * (C * S * (R * S) * C) := by
    have h1 : P * A * M ≤ D ^ 2 * R * M * M := mul_le_mul_of_nonneg_right hPA hM.le
    have h2 : (D * M) ^ 2 ≤ (C * S * Y) ^ 2 := pow_le_pow_left₀ (by positivity) hDM 2
    nlinarith
  have hPAA : P * A * A ≤ Y ^ 2 * (a' * N * R * S) := by
    have h1 : P * A * A ≤ D ^ 2 * R * M * A := mul_le_mul_of_nonneg_right hPA hA0
    have h2 : (D * M) ^ 2 ≤ (C * S * Y) ^ 2 := pow_le_pow_left₀ (by positivity) hDM 2
    have h3 : D ^ 2 * R * M * A = (D * M) ^ 2 * (a' * N * R / (C ^ 2 * S)) := by
      rw [hAdef]; field_simp
    have h4 : (C * S * Y) ^ 2 * (a' * N * R / (C ^ 2 * S)) = Y ^ 2 * (a' * N * R * S) := by
      field_simp
    have h5 : 0 ≤ a' * N * R / (C ^ 2 * S) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 h5]
  have hPA' : P * A ≤ Y ^ 2 * (C * S * D * R) := by
    have : C * S * D * R * Y ≤ C * S * D * R * Y ^ 2 :=
      mul_le_mul_of_nonneg_left hY2 (by positivity)
    nlinarith
  have hv : 0 ≤ u + R * S := by positivity
  have hRS : R * S ≤ u + R * S := by linarith
  have e : P * ((u + R * S + A) * (M + R * S + A)) =
      (u + R * S) * (P * (M + R * S)) + (P * A) * (u + R * S) + P * A * M +
        (P * A) * (R * S) + P * A * A := by ring
  rw [e]
  have k1 := mul_le_mul_of_nonneg_left hPMRS hv
  have k2 := mul_le_mul_of_nonneg_right hPA' hv
  have k3 := mul_le_mul_of_nonneg_right hPA' (by positivity : (0:ℝ) ≤ R * S)
  have k4 : Y ^ 2 * (C * S * (R * S) * C) ≤ Y ^ 2 * (C * S * (u + R * S) * C) := by
    gcongr
  have k5 : Y ^ 2 * (C * S * D * R) * (R * S) ≤ Y ^ 2 * (C * S * D * R) * (u + R * S) := by
    gcongr
  have h6 : 0 ≤ Y ^ 2 * (C * S * (u + R * S) * C) := by positivity
  have h7 : 0 ≤ Y ^ 2 * (C * S * D * R) * (u + R * S) := by positivity
  have h8 : 0 ≤ Y ^ 2 * (a' * N * R * S) := by positivity
  nlinarith

private lemma interp (P x y m q w t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hP : 0 < P)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hy : 0 ≤ y) (hq : 0 ≤ q) (hw : 0 < w)
    (h1 : P * x ≤ y * w) (h2 : P * m ≤ w * q) :
    P * (x ^ t * m ^ (1 - t)) ≤ w * (y ^ t * q ^ (1 - t)) := by
  have hsplit : ∀ z : ℝ, 0 < z → z = z ^ t * z ^ (1 - t) := fun z hz => by
    rw [← Real.rpow_add hz]; simp
  have e1 : P * (x ^ t * m ^ (1 - t)) = (P * x) ^ t * (P * m) ^ (1 - t) := by
    rw [Real.mul_rpow hP.le hx, Real.mul_rpow hP.le hm]
    conv_lhs => rw [hsplit P hP]
    ring
  have e2 : w * (y ^ t * q ^ (1 - t)) = (y * w) ^ t * (w * q) ^ (1 - t) := by
    rw [Real.mul_rpow hy hw.le, Real.mul_rpow hw.le hq]
    conv_lhs => rw [hsplit w hw]
    ring
  rw [e1, e2]
  apply mul_le_mul
  · exact Real.rpow_le_rpow (by positivity) h1 ht0
  · exact Real.rpow_le_rpow (by positivity) h2 (by linarith)
  · positivity
  · positivity

private lemma bTilde_nonneg (b : ℕ → ℕ → ℕ → ℂ) (N R S : ℝ) (n'' : ℕ) :
    0 ≤ bTildeNormSq b N R S n'' := by
  unfold bTildeNormSq; positivity

theorem numerics (a : ℤ) (ha : a ≠ 0) (C D N R S : ℝ) (hC : 1 ≤ C) (hD : 1 ≤ D) (hN : 1 ≤ N)
    (hR : 1 ≤ R) (hS : 1 / 2 ≤ S) (b : ℕ → ℕ → ℕ → ℂ) (M Y : ℝ) (hM : 0 < M) (hY : 1 ≤ Y)
    (hMY : M ≤ C * S / D * Y) :
    (D / (C * S)) ^ 2 * (lichtmanL1sq a C M N R S b * M) ≤
      16 * Y ^ 2 * lichtmanJsq (7 / 32) a 1 C D N R S b := by
  simp only [lichtmanL1sq, lichtmanJsq]
  have ha' : (1 : ℝ) ≤ |(a : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha
  set a' := |(a : ℝ)| with ha'def
  have hS0 : 0 < S := by linarith
  have hE : 0 < a' * M * N + C ^ 2 * S ^ 2 * R := by positivity
  obtain ⟨hP0, hA0, hPS, hPA, hDM⟩ := P_facts a' C D N R S M Y ha' hC hD hN hR hS hM hY hMY
  set P := D ^ 2 * C ^ 2 * S * R * M / (a' * M * N + C ^ 2 * S ^ 2 * R) with hPdef
  set A := a' * M * N / (C ^ 2 * S) with hAdef
  have hPpos : 0 < P := by positivity
  have hPMRS : P * (M + R * S) ≤ Y ^ 2 * (C * S * (C + D * R)) :=
    PMRS a' C D N R S M Y ha' hC hD hN hR hS hM hY hMY
  set Sig := ∑ n'' ∈ smoothDivisors a (2 * N), (a' * n'') ^ ((7:ℝ) / 32) *
        (C * S * (N / n'' + R * S) * (C + D * R) + a' * N * R * S) *
        bTildeNormSq b N R S n'' with hSig
  set b1 := bTildeNormSq b N R S 1
  have hb1 : 0 ≤ b1 := bTilde_nonneg b N R S 1
  have hSig0 : 0 ≤ Sig := Finset.sum_nonneg fun n _ => by
    have := bTilde_nonneg b N R S n; positivity
  have hK : ∀ X : ℝ, (D / (C * S)) ^ 2 *
      (C ^ 4 * S ^ 3 * R / (a' * M * N + C ^ 2 * S ^ 2 * R) * X * M) = P * X := by
    intro X; rw [hPdef]; field_simp
  rw [hK, mul_add, Finset.mul_sum]
  -- first sum
  have hsum : ∑ n'' ∈ smoothDivisors a (2 * N), P * ((a' * n'') ^ ((7:ℝ) / 32) *
      (N / n'' + R * S + A) * (M + R * S + A) * bTildeNormSq b N R S n'') ≤ 4 * Y ^ 2 * Sig := by
    rw [hSig, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    have hb := bTilde_nonneg b N R S n
    have hu : 0 ≤ N / (n : ℝ) := by positivity
    have := term1 a' C D N R S M Y (N / n) ha' hC hD hN hR hS hM hY hMY hu
    have hc : 0 ≤ (a' * n) ^ ((7:ℝ) / 32) * bTildeNormSq b N R S n := by positivity
    have := mul_le_mul_of_nonneg_left this hc
    calc _ = (a' * n) ^ ((7:ℝ) / 32) * bTildeNormSq b N R S n *
          (P * ((N / n + R * S + A) * (M + R * S + A))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  -- second term
  have hx : P * (C * S * Real.sqrt R) ≤ (C * D * Real.sqrt R) * (C * S * Y ^ 2) := by
    have hY2 : Y ≤ Y ^ 2 := by nlinarith
    have hsq : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
    have h1 : P * (C * S * Real.sqrt R) = C * Real.sqrt R * (P * S) := by ring
    have h2 : C * Real.sqrt R * (P * S) ≤ C * Real.sqrt R * (D ^ 2 * M) :=
      mul_le_mul_of_nonneg_left hPS (by positivity)
    have h3 : C * Real.sqrt R * D * (D * M) ≤ C * Real.sqrt R * D * (C * S * Y) :=
      mul_le_mul_of_nonneg_left hDM (by positivity)
    have h4 : C * Real.sqrt R * D * (C * S * Y) ≤ C * Real.sqrt R * D * (C * S * Y ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY2 (by positivity)) (by positivity)
    nlinarith
  have h2 := interp P (C * S * Real.sqrt R) (C * D * Real.sqrt R) (M + R * S) (C + D * R)
    (C * S * Y ^ 2) (2 * (7 / 32)) (by norm_num) (by norm_num) hPpos (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) hx (by linarith)
  have hNRS : 0 ≤ (N + R * S) ^ (1 - (7:ℝ) / 32) := by positivity
  have h2' : P * ((C * S * Real.sqrt R) ^ (2 * ((7:ℝ) / 32)) * (N + R * S) ^ (1 - (7:ℝ) / 32) *
      (M + R * S) ^ (1 - 2 * ((7:ℝ) / 32)) * b1) ≤
      Y ^ 2 * (C * S * (C * D * Real.sqrt R) ^ (2 * ((7:ℝ) / 32)) *
        (N + R * S) ^ (1 - (7:ℝ) / 32) * (C + D * R) ^ (1 - 2 * ((7:ℝ) / 32))) * b1 := by
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hNRS hb1)
    calc _ = (N + R * S) ^ (1 - (7:ℝ) / 32) * b1 * (P * ((C * S * Real.sqrt R) ^
          (2 * ((7:ℝ) / 32)) * (M + R * S) ^ (1 - 2 * ((7:ℝ) / 32)))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hT : 0 ≤ C * S * (C * D * Real.sqrt R) ^ (2 * ((7:ℝ) / 32)) *
        (N + R * S) ^ (1 - (7:ℝ) / 32) * (C + D * R) ^ (1 - 2 * ((7:ℝ) / 32)) := by positivity
  have hDNR : 0 ≤ D ^ 2 * N * R * b1 := by positivity
  push_cast
  nlinarith [mul_nonneg (sq_nonneg Y) hSig0, mul_nonneg (mul_nonneg (sq_nonneg Y) hT) hb1,
    mul_nonneg (sq_nonneg Y) hDNR]

end Compl

end Goldbach1745928.V7.Spectral
