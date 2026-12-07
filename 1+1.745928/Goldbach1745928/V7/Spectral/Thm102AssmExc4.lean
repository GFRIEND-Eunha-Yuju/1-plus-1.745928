import Goldbach1745928.V7.Spectral.Thm102AssmExc3

/-!
# Thm 10.2 assembly: the exceptional leaf `exc_rs` (owner: yuju)

`exc_rs_proved` has literally the statement of `exc_rs` (`Thm102AssmDefs.lean`).
-/

noncomputable section

open Complex Finset ComplexConjugate
open scoped Classical

namespace Goldbach1745928.V7.Spectral
namespace Thm102S

lemma exc_G6_le {R S Q M N n : ℝ} (hR : 0 < R) (hS : 0 < S) (hn : 0 < n) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hQ : Q ≤ 2 * (R * S)) :
    2 * R * (Q + M) * (1 + N / (n * (R * S))) ≤ 4 / S * ((M + R * S) * (N / n + R * S)) := by
  have e : 2 * R * (Q + M) * (1 + N / (n * (R * S))) = 2 / S * (Q + M) * (N / n + R * S) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ N / n + R * S := by positivity
  calc 2 / S * (Q + M) * (N / n + R * S) ≤ 2 / S * (2 * (M + R * S)) * (N / n + R * S) := by
        gcongr; linarith
    _ = _ := by ring

lemma exc_G7_le {Φ Yθ P T b1 Pq Pq1 F2b : ℝ} (hΦ : Φ ≤ 2 + Yθ) (_hΦ0 : 0 ≤ Φ) (hP : 0 ≤ P)
    (hT : 0 ≤ T) (hTb : T ≤ b1) (hPq : 0 ≤ Pq) (hPq1 : Pq ≤ Pq1) (hY : P * Yθ * Pq ≤ 4 * F2b)
    (hF2b : 0 ≤ F2b) : (1 + Φ) * P * T * Pq ≤ 5 * (P * Pq1 * T + F2b * b1) := by
  have hPTPq : 0 ≤ P * T * Pq := by positivity
  have h1 : (1 + Φ) * (P * T * Pq) ≤ (3 + Yθ) * (P * T * Pq) :=
    mul_le_mul_of_nonneg_right (by linarith) hPTPq
  have h2 : P * Pq * T ≤ P * Pq1 * T := by gcongr
  have h3 : P * Yθ * Pq * T ≤ 4 * F2b * b1 := mul_le_mul hY hTb hT (by positivity)
  have h4 : 0 ≤ P * Pq1 * T := le_trans (by positivity) h2
  have h5 : 0 ≤ F2b * b1 := mul_nonneg hF2b (hT.trans hTb)
  nlinarith

lemma exc_final_core {R S M Q y As Bs P w0 Cb Cd C95 Cε e τ e1 e2 e3 e4 E W Φ T Pq F : ℝ}
    (hR : 0 ≤ R) (hS : 0 < S) (hM : 0 ≤ M) (hQM : 0 ≤ Q + M) (hy : 0 ≤ y) (hP : 0 ≤ P)
    (hT : 0 ≤ T) (hW : 0 ≤ W) (hΦ : 0 ≤ Φ) (hCd : 0 ≤ Cd) (hC95 : 0 ≤ C95) (hCε : 0 ≤ Cε) (he : 0 < e)
    (hAs0 : 0 ≤ As)
    (hAs : As ≤ w0 * (Cd * e1 * (C95 * (1 + |τ|) ^ 2 * (e2 * (1 + Φ) * (Q + M) * M))))
    (hBs0 : 0 ≤ Bs) (hBs : Bs ≤ w0 * (Cε * e3 * (4 * e4 * (1 + y))) * T)
    (hw : w0 ^ 2 ≤ 144 * Cb ^ 2 / (1 + W))
    (h1 : e1 ≤ 2 * E) (h2 : e2 ≤ E ^ 3) (h3 : e3 ≤ (1 + 2 / e) * E) (h4 : e4 ≤ E)
    (h10 : 0 ≤ e1) (h20 : 0 ≤ e2) (h30 : 0 ≤ e3) (h40 : 0 ≤ e4) (hE : 1 ≤ E)
    (hG6 : 2 * R * (Q + M) * (1 + y) ≤ 4 / S * Pq)
    (hG7 : (1 + Φ) * P * T * Pq ≤ 5 * F) :
    2 * R * As * Bs * P ≤
      23040 * Cb ^ 2 * Cd * C95 * Cε * (1 + 2 / e) * (1 + |τ|) ^ 2 * E ^ 10 *
        (M / (S * (1 + W))) * F := by
  have hw0 : 0 ≤ w0 ^ 2 := sq_nonneg _
  have hK1 : 0 ≤ Cd * C95 * Cε * 4 * (1 + |τ|) ^ 2 := by positivity
  have hG70 : 0 ≤ (1 + Φ) * P * T := by positivity
  have hG60 : 0 ≤ 2 * R * (Q + M) * (1 + y) := by positivity
  have hE6 : E ^ 6 ≤ E ^ 10 := pow_le_pow_right₀ hE (by norm_num)
  have hee : e1 * e2 * e3 * e4 ≤ 2 * (1 + 2 / e) * E ^ 10 := by
    calc e1 * e2 * e3 * e4 ≤ (2 * E) * E ^ 3 * ((1 + 2 / e) * E) * E :=
          exc_mul4_le h1 h2 h3 h4 h10 h20 h30 h40
      _ = 2 * (1 + 2 / e) * E ^ 6 := by ring
      _ ≤ _ := by gcongr
  have hGG : M * (2 * R * (Q + M) * (1 + y) * ((1 + Φ) * P * T)) ≤ M * (4 / S * (5 * F)) := by
    apply mul_le_mul_of_nonneg_left _ hM
    calc 2 * R * (Q + M) * (1 + y) * ((1 + Φ) * P * T) ≤ 4 / S * Pq * ((1 + Φ) * P * T) :=
          mul_le_mul_of_nonneg_right hG6 hG70
      _ = 4 / S * ((1 + Φ) * P * T * Pq) := by ring
      _ ≤ 4 / S * (5 * F) := by gcongr
  have hα : 0 ≤ w0 * (Cd * e1 * (C95 * (1 + |τ|) ^ 2 * (e2 * (1 + Φ) * (Q + M) * M))) :=
    hAs0.trans hAs
  calc 2 * R * As * Bs * P
      ≤ 2 * R * (w0 * (Cd * e1 * (C95 * (1 + |τ|) ^ 2 * (e2 * (1 + Φ) * (Q + M) * M)))) *
          (w0 * (Cε * e3 * (4 * e4 * (1 + y))) * T) * P := by
        apply mul_le_mul_of_nonneg_right _ hP
        exact mul_le_mul (mul_le_mul_of_nonneg_left hAs (by positivity)) hBs hBs0
          (mul_nonneg (by positivity) hα)
    _ = w0 ^ 2 * (Cd * C95 * Cε * 4 * (1 + |τ|) ^ 2) * (e1 * e2 * e3 * e4) *
          (M * (2 * R * (Q + M) * (1 + y) * ((1 + Φ) * P * T))) := by ring
    _ ≤ 144 * Cb ^ 2 / (1 + W) * (Cd * C95 * Cε * 4 * (1 + |τ|) ^ 2) *
          (2 * (1 + 2 / e) * E ^ 10) * (M * (4 / S * (5 * F))) :=
        exc_mul4_le hw le_rfl hee hGG hw0 hK1 (by positivity) (by positivity)
    _ = _ := by field_simp; ring

set_option maxHeartbeats 1000000 in
theorem exc_rs_proved (Cb Cε C95 e : ℝ) (hCb : 0 ≤ Cb) (hCε : 0 ≤ Cε) (hC95 : 0 ≤ C95)
    (he : 0 < e) (he1 : e ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Dsp : SpectralFamily),
    (∀ Q X M τ : ℝ, 1 ≤ Q → 1 ≤ X → 1 / 2 ≤ M →
      ∑ q ∈ Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊, excMq Dsp q X M τ ≤
        C95 * (1 + |τ|) ^ 2 * ((Q * M) ^ e * (1 + (M * X ^ 2 / (Q + M) ^ 2) ^ (7 / 32 : ℝ)) *
          (Q + M) * M)) →
    ∀ (a : ℤ) (C D N R S ε0 M : ℝ), AsCtx a C D N R S ε0 M →
    ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b →
    ∀ ℓ : ℕ, ℓ ≤ 2 → ∀ τ : ℝ, ∀ y : ℕ → ℕ → ℕ → ℂ, ∀ n'' ∈ smoothDivisors a (2 * N),
    rsSum R S (fun r s => l2sq (N / 2 / n'') (y r s)) ≤ bTildeNormSq b N R S n'' →
    2 * R * rsSum R S (fun r s => 4 * Cb / (1 + Z0 a C M N r s * 2 ^ ℓ) *
        excMq Dsp (r * s) (1 + 3 / Zh a C M N R S ℓ / Real.sqrt (asX0 N R S n'')) M τ) *
      rsSum R S (fun r s => 4 * Cb / (1 + Z0 a C M N r s * 2 ^ ℓ) *
        w91 Cε e r s (asX0 N R S n'') (N / 2 / n'') (l2sq (N / 2 / n'') (y r s))) *
      (|(a : ℝ)| * n'') ^ (7 / 32 : ℝ) ≤
    K * (1 + |τ|) ^ 2 * (2 * asX a C D N R S) ^ (10 * e) *
      (M / (S * (1 + asW a C M N R S))) * (asF1 a C M N R S b n'' + asF2 C M N R S b) := by
  obtain ⟨Cd, hCd, hdiv⟩ := Kl.tau_bound he
  refine ⟨23040 * Cb ^ 2 * Cd * C95 * Cε * (1 + 2 / e), by positivity, ?_⟩
  intro Dsp h95 a C D N R S ε0 M hctx b hb ℓ hℓ τ y n'' hn'' hT
  have hn1 : 1 ≤ n'' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn'').1).1
  have hn1r : (1 : ℝ) ≤ n'' := by exact_mod_cast hn1
  obtain ⟨hA0, hA, hB0, hB⟩ := exc_sums_le hCb hCε he hdiv Dsp h95 hctx ℓ τ y hn1 hT
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := exc_ctx_bounds hctx he he1
  obtain ⟨ha, hC, hD, hN, hR, hS, hε0, hε0', hM, hMX⟩ := hctx
  have hA1 : (0 : ℝ) < |(a : ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
  have hRS : 0 < R * S := by positivity
  have hZh := Zh_nonneg a (C := C) (M := M) (N := N) (R := R) (S := S) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) ℓ
  have hZsq := Zh_sq a (C := C) (M := M) (N := N) (R := R) (S := S) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) ℓ
  have hC0 : 0 < C := by linarith
  have hS0 : 0 < S := by linarith
  have hR0 : 0 < R := by linarith
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hW0 : 0 < |(a : ℝ)| * M * N / (C ^ 2 * S ^ 2 * R) :=
    div_pos (mul_pos (mul_pos hA1 hM0) hN0) (mul_pos (mul_pos (pow_pos hC0 2) (pow_pos hS0 2)) hR0)
  have hZW : 9 / 2 * (|(a : ℝ)| * M * N / (C ^ 2 * S ^ 2 * R)) ≤ Zh a C M N R S ℓ ^ 2 := by
    rw [hZsq]
    have h4 : (1 : ℝ) ≤ 4 ^ ℓ := one_le_pow₀ (by norm_num)
    have hpi : 9 / 2 ≤ Real.pi ^ 2 / 2 := by nlinarith [Real.pi_gt_three]
    have := mul_le_mul hpi h4 zero_le_one (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) hW0.le
  have hZpos : 0 < Zh a C M N R S ℓ := by
    rcases hZh.lt_or_eq with h | h
    · exact h
    · rw [← h] at hZW
      have : (0 : ℝ) ^ 2 = 0 := by norm_num
      linarith
  have hX0 : 0 < asX0 N R S n'' := by unfold asX0; positivity
  have hQ1 : (1 : ℝ) ≤ max (R * S) 1 := le_max_right _ _
  have hQRS : R * S ≤ max (R * S) 1 := le_max_left _ _
  have hQ2 : max (R * S) 1 ≤ 2 * (R * S) := max_le (by linarith) (by nlinarith)
  have hT0 : 0 ≤ bTildeNormSq b N R S n'' := by unfold bTildeNormSq; positivity
  have hTb := bTilde_le_one hb hn1
  have hΦ := exc_Phi_le (by linarith : 0 < M) hQ1 hZpos hX0
  have hY := exc_Ypart_le hA1 hn1r (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hQRS hZW (rfl : asX0 N R S n'' = _)
  have hw : (12 * Cb / (1 + Zh a C M N R S ℓ)) ^ 2 ≤ 144 * Cb ^ 2 / (1 + asW a C M N R S) := by
    have := inv_one_add_Zh_sq a (C := C) (M := M) (N := N) (R := R) (S := S) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) ℓ
    calc (12 * Cb / (1 + Zh a C M N R S ℓ)) ^ 2 = 144 * Cb ^ 2 * (1 / (1 + Zh a C M N R S ℓ) ^ 2) := by
          rw [div_pow]; ring
      _ ≤ 144 * Cb ^ 2 * (1 / (1 + asW a C M N R S)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hF : asF1 a C M N R S b n'' + asF2 C M N R S b =
      (|(a : ℝ)| * n'') ^ (7 / 32 : ℝ) * ((M + R * S + asAm a C M N S) *
          (N / n'' + R * S + asAm a C M N S)) * bTildeNormSq b N R S n'' +
        (C * S * Real.sqrt R) ^ (2 * (7 / 32 : ℝ)) * (N + R * S) ^ (1 - 7 / 32 : ℝ) *
          (M + R * S) ^ (1 - 2 * (7 / 32 : ℝ)) * bTildeNormSq b N R S 1 := by
    unfold asF1 asF2; ring
  have hAm : 0 ≤ asAm a C M N S := by unfold asAm; positivity
  have hPq : (M + R * S) * (N / n'' + R * S) ≤
      (M + R * S + asAm a C M N S) * (N / n'' + R * S + asAm a C M N S) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hG7 := exc_G7_le (P := (|(a : ℝ)| * n'') ^ (7 / 32 : ℝ)) hΦ (by positivity) (by positivity)
    hT0 hTb (by positivity) hPq hY (by positivity)
  rw [g6, hF]
  have hlog0 : 0 ≤ 1 + Real.log (4 * R * S) := by
    have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ 4 * R * S); linarith
  have hW0' : 0 ≤ asW a C M N R S := by unfold asW; exact hW0.le
  have hQM : 0 ≤ max (R * S) 1 + M := by linarith
  have hy0 : 0 ≤ N / (n'' * (R * S)) := by positivity
  have hP0 : 0 ≤ (|(a : ℝ)| * n'') ^ (7 / 32 : ℝ) := by positivity
  have hΦ0 : 0 ≤ (M * (1 + 3 / Zh a C M N R S ℓ / Real.sqrt (asX0 N R S n'')) ^ 2 /
      (max (R * S) 1 + M) ^ 2) ^ (7 / 32 : ℝ) := by positivity
  have hG6 := exc_G6_le hR0 hS0 (by linarith : (0 : ℝ) < n'') hM0.le hN0.le hQ2
  have he1' : 0 ≤ (4 * R * S) ^ e := by positivity
  have he2' : 0 ≤ (max (R * S) 1 * M) ^ e := by positivity
  have he4' : 0 ≤ N ^ e := by positivity
  have hfin := exc_final_core hR0.le hS0 hM0.le hQM hy0 hP0 hT0 hW0' hΦ0 hCd.le hC95 hCε he hA0 hA
    hB0 hB hw g1 g2 g3 g4 he1' he2' hlog0 he4' g5 hG6 hG7
  exact hfin

end Thm102S
end Goldbach1745928.V7.Spectral
