import Goldbach1745928.V7.Spectral.Thm102AssmExc2

/-!
# Thm 10.2 assembly: the two `(r,s)`-sums of the exceptional leaf (owner: yuju)

`exc_sums_le`: the `m`-side via `sum_rs_le_levels` + Thm 9.5 levels bound, the `n`-side
termwise via `exc_w91_le`; both with the weight `12Cb/(1+Zh)`.
-/

noncomputable section

open Complex Finset ComplexConjugate
open scoped Classical

namespace Goldbach1745928.V7.Spectral
namespace Thm102S

/-- The `m`-side sum and the `n`-side sum, each with the weight `w0 = 12Cb/(1+Zh)`. -/
lemma exc_sums_le {Cb Cε C95 e Cd : ℝ} (hCb : 0 ≤ Cb) (hCε : 0 ≤ Cε) (he : 0 < e)
    (hdiv : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ Cd * (n : ℝ) ^ e) (Dsp : SpectralFamily)
    (h95 : ∀ Q X M τ : ℝ, 1 ≤ Q → 1 ≤ X → 1 / 2 ≤ M →
      ∑ q ∈ Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊, excMq Dsp q X M τ ≤
        C95 * (1 + |τ|) ^ 2 * ((Q * M) ^ e * (1 + (M * X ^ 2 / (Q + M) ^ 2) ^ (7 / 32 : ℝ)) *
          (Q + M) * M))
    {a : ℤ} {C D N R S ε0 M : ℝ} (hctx : AsCtx a C D N R S ε0 M) (ℓ : ℕ) (τ : ℝ)
    (y : ℕ → ℕ → ℕ → ℂ) {n'' : ℕ} (hn1 : 1 ≤ n'') {T : ℝ}
    (hT : rsSum R S (fun r s => l2sq (N / 2 / n'') (y r s)) ≤ T) :
    0 ≤ rsSum R S (fun r s => 4 * Cb / (1 + Z0 a C M N r s * 2 ^ ℓ) *
        excMq Dsp (r * s) (1 + 3 / Zh a C M N R S ℓ / Real.sqrt (asX0 N R S n'')) M τ) ∧
    rsSum R S (fun r s => 4 * Cb / (1 + Z0 a C M N r s * 2 ^ ℓ) *
        excMq Dsp (r * s) (1 + 3 / Zh a C M N R S ℓ / Real.sqrt (asX0 N R S n'')) M τ) ≤
      12 * Cb / (1 + Zh a C M N R S ℓ) * (Cd * (4 * R * S) ^ e * (C95 * (1 + |τ|) ^ 2 *
        ((max (R * S) 1 * M) ^ e * (1 + (M * (1 + 3 / Zh a C M N R S ℓ /
          Real.sqrt (asX0 N R S n'')) ^ 2 / (max (R * S) 1 + M) ^ 2) ^ (7 / 32 : ℝ)) *
          (max (R * S) 1 + M) * M))) ∧
    0 ≤ rsSum R S (fun r s => 4 * Cb / (1 + Z0 a C M N r s * 2 ^ ℓ) *
        w91 Cε e r s (asX0 N R S n'') (N / 2 / n'') (l2sq (N / 2 / n'') (y r s))) ∧
    rsSum R S (fun r s => 4 * Cb / (1 + Z0 a C M N r s * 2 ^ ℓ) *
        w91 Cε e r s (asX0 N R S n'') (N / 2 / n'') (l2sq (N / 2 / n'') (y r s))) ≤
      12 * Cb / (1 + Zh a C M N R S ℓ) * (Cε * (1 + Real.log (4 * R * S)) *
        (4 * N ^ e * (1 + N / (n'' * (R * S))))) * T := by
  obtain ⟨ha, hC, hD, hN, hR, hS, hε0, hε0', hM, hMX⟩ := hctx
  have hn1r : (1 : ℝ) ≤ n'' := by exact_mod_cast hn1
  have hZh := Zh_nonneg a (C := C) (M := M) (N := N) (R := R) (S := S) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) ℓ
  have hw0 : 0 ≤ 12 * Cb / (1 + Zh a C M N R S ℓ) := by positivity
  have hX0 : 0 < asX0 N R S n'' := by unfold asX0; positivity
  have hXm : 1 ≤ 1 + 3 / Zh a C M N R S ℓ / Real.sqrt (asX0 N R S n'') := by
    have : 0 ≤ 3 / Zh a C M N R S ℓ / Real.sqrt (asX0 N R S n'') := by positivity
    linarith
  have hwt : ∀ r ∈ dyadic R, ∀ s ∈ dyadic S, 0 < r * s ∧ R * S < ((r * s : ℕ) : ℝ) ∧
      ((r * s : ℕ) : ℝ) ≤ 4 * R * S ∧ 0 ≤ 4 * Cb / (1 + Z0 a C M N r s * 2 ^ ℓ) ∧
      4 * Cb / (1 + Z0 a C M N r s * 2 ^ ℓ) ≤ 12 * Cb / (1 + Zh a C M N R S ℓ) := by
    intro r hr s hs
    obtain ⟨r1, r2⟩ := mem_dyadic_bounds (by linarith) hr
    obtain ⟨s1, s2⟩ := mem_dyadic_bounds (by linarith) hs
    obtain ⟨z1, -⟩ := Z_bounds (by linarith) (by linarith) hZh r1 r2 s1 s2
    have hz : 0 ≤ Z0 a C M N r s * 2 ^ ℓ := le_trans (by positivity) z1
    have hrs : R * S < ((r * s : ℕ) : ℝ) := by
      push_cast; exact mul_lt_mul'' r1 s1 (by linarith) (by linarith)
    refine ⟨?_, hrs, ?_, by positivity, exc_wt_le hCb hZh z1⟩
    · have : (0 : ℝ) < ((r * s : ℕ) : ℝ) := by nlinarith
      exact_mod_cast this
    · push_cast; nlinarith
  have hdiv' : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ Cd * (n : ℝ) ^ e := fun n _ => hdiv n
  refine ⟨exc_rsSum_nonneg' fun r hr s hs => mul_nonneg (hwt r hr s hs).2.2.2.1
      (excMq_nonneg _ _ (by linarith) _ _), ?_,
    exc_rsSum_nonneg' fun r hr s hs => mul_nonneg (hwt r hr s hs).2.2.2.1
      (exc_w91_nonneg hCε (by unfold l2sq; positivity) hX0.le (by positivity) (hwt r hr s hs).1), ?_⟩
  · refine (exc_rsSum_le_mul (fun r s => excMq Dsp (r * s)
      (1 + 3 / Zh a C M N R S ℓ / Real.sqrt (asX0 N R S n'')) M τ) fun r hr s hs =>
        mul_le_mul_of_nonneg_right (hwt r hr s hs).2.2.2.2 (excMq_nonneg _ _ (by linarith) _ _)).trans
      (mul_le_mul_of_nonneg_left ?_ hw0)
    refine (sum_rs_le_levels (fun q => excMq Dsp q
      (1 + 3 / Zh a C M N R S ℓ / Real.sqrt (asX0 N R S n'')) M τ)
      (fun q => excMq_nonneg _ _ (by linarith) _ _) hR hS he.le hdiv').trans ?_
    have hc : 0 ≤ Cd * (4 * R * S) ^ e := by
      have := hdiv 1; simp at this
      exact mul_nonneg (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_left (h95 _ _ M τ (le_max_right _ _) hXm hM) hc
  · have hRS : 0 < R * S := by positivity
    have hy : 0 ≤ N / (n'' * (R * S)) := by positivity
    have hN' : 0 < N / 2 / n'' := by positivity
    have e1 : N / 2 / n'' * asX0 N R S n'' = (N / n'' + R * S) / 2 := by
      unfold asX0; field_simp
    have e2 : (1 + N / (n'' * (R * S))) * (R * S) = R * S + N / n'' := by field_simp
    have e3 : N / (n'' * (R * S)) * (R * S) = N / n'' := by field_simp
    have hNn : 0 ≤ N / n'' := by positivity
    have hNN : N / 2 / n'' ≤ N := by
      have := div_le_self (by positivity : 0 ≤ N / 2) hn1r; linarith
    have hl : ∀ r s, 0 ≤ l2sq (N / 2 / n'') (y r s) := fun r s => by unfold l2sq; positivity
    have hβ : 0 ≤ 12 * Cb / (1 + Zh a C M N R S ℓ) * (Cε * (1 + Real.log (4 * R * S)) *
        (4 * N ^ e * (1 + N / (n'' * (R * S))))) := by
      have : 0 ≤ Real.log (4 * R * S) := Real.log_nonneg (by nlinarith)
      positivity
    refine (exc_rsSum_le_mul (fun r s => l2sq (N / 2 / n'') (y r s)) fun r hr s hs => ?_).trans
      (mul_le_mul_of_nonneg_left hT hβ)
    obtain ⟨h0, h1, h2, h3, h4⟩ := hwt r hr s hs
    rw [mul_assoc]
    exact mul_le_mul h4 (exc_w91_le hCε he (hl r s) hRS h1 h2 hN' hX0.le (by rw [e1, e2]; linarith)
      (by rw [e3, div_right_comm]; linarith) hNN hN hy)
      (exc_w91_nonneg hCε (hl r s) hX0.le hN'.le h0) hw0

end Thm102S
end Goldbach1745928.V7.Spectral
