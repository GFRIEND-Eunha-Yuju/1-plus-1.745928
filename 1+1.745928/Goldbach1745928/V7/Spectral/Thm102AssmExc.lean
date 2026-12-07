import Goldbach1745928.V7.Spectral.Thm102AssmDefs
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Thm 10.2 assembly: numeric lemmas for the exceptional leaf (owner: yuju)

Auxiliary inequalities used by `exc_rs_proved` (`Thm102AssmExc4.lean`).
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral
namespace Thm102S

lemma exc_rsSum_le_mul {R S c : ℝ} {f : ℕ → ℕ → ℝ} (g : ℕ → ℕ → ℝ)
    (h : ∀ r ∈ dyadic R, ∀ s ∈ dyadic S, f r s ≤ c * g r s) :
    rsSum R S f ≤ c * rsSum R S g := by
  unfold rsSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun s hs => h r hr s (Finset.mem_filter.mp hs).1

lemma exc_rsSum_nonneg' {R S : ℝ} {f : ℕ → ℕ → ℝ}
    (h : ∀ r ∈ dyadic R, ∀ s ∈ dyadic S, 0 ≤ f r s) : 0 ≤ rsSum R S f :=
  Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun s hs => h r hr s (Finset.mem_filter.mp hs).1

lemma exc_wt_le {Cb Z Zh : ℝ} (hCb : 0 ≤ Cb) (hZh : 0 ≤ Zh) (h : Zh / 3 ≤ Z) :
    4 * Cb / (1 + Z) ≤ 12 * Cb / (1 + Zh) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hCb hZh]

/-- `(M Xm²/(Q+M)²)^θ ≤ 2 + Y^θ`, `Xm = 1 + 3/(Zh√X0)`, `Y = 18M/(Zh²X0(Q+M)²)`. -/
lemma exc_Phi_le {M Q Zh X0 : ℝ} (hM : 0 < M) (hQ : 1 ≤ Q) (hZh : 0 < Zh) (hX0 : 0 < X0) :
    (M * (1 + 3 / Zh / Real.sqrt X0) ^ 2 / (Q + M) ^ 2) ^ (7 / 32 : ℝ) ≤
      2 + (18 * M / (Zh ^ 2 * X0 * (Q + M) ^ 2)) ^ (7 / 32 : ℝ) := by
  have hs : Real.sqrt X0 ^ 2 = X0 := Real.sq_sqrt hX0.le
  have hsp : 0 < Real.sqrt X0 := Real.sqrt_pos.mpr hX0
  have hu2 : (3 / Zh / Real.sqrt X0) ^ 2 = 9 / (Zh ^ 2 * X0) := by
    rw [div_pow, div_pow, hs]; ring
  set u := 3 / Zh / Real.sqrt X0
  have hQM : 1 ≤ Q + M := by linarith
  have hpos : 0 < (Q + M) ^ 2 := by positivity
  have h1 : M * (1 + u) ^ 2 / (Q + M) ^ 2 ≤ 2 + 18 * M / (Zh ^ 2 * X0 * (Q + M) ^ 2) := by
    have hsq : (1 + u) ^ 2 ≤ 2 + 2 * u ^ 2 := by nlinarith [sq_nonneg (1 - u)]
    have hMq : M / (Q + M) ^ 2 ≤ 1 := by
      rw [div_le_one hpos]; nlinarith
    calc M * (1 + u) ^ 2 / (Q + M) ^ 2 ≤ M * (2 + 2 * u ^ 2) / (Q + M) ^ 2 := by gcongr
      _ = 2 * (M / (Q + M) ^ 2) + 18 * M / (Zh ^ 2 * X0 * (Q + M) ^ 2) := by
          rw [hu2]; field_simp; ring
      _ ≤ 2 * 1 + 18 * M / (Zh ^ 2 * X0 * (Q + M) ^ 2) := by linarith
      _ = _ := by ring
  have h2 : (2 : ℝ) ^ (7 / 32 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (7 / 32 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  calc _ ≤ (2 + 18 * M / (Zh ^ 2 * X0 * (Q + M) ^ 2)) ^ (7 / 32 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ ≤ (2 : ℝ) ^ (7 / 32 : ℝ) + (18 * M / (Zh ^ 2 * X0 * (Q + M) ^ 2)) ^ (7 / 32 : ℝ) :=
        Real.rpow_add_le_add_rpow (by norm_num) (by positivity) (by norm_num) (by norm_num)
    _ ≤ _ := by linarith

lemma exc_rpow_div_rpow_self {p z : ℝ} (hp : 0 < p) : p / p ^ z = p ^ (1 - z) := by
  rw [Real.rpow_sub hp, Real.rpow_one]

lemma exc_sq_rpow_eq {q z : ℝ} (hq : 0 ≤ q) : (q ^ 2) ^ z = q ^ (2 * z) := by
  rw [← Real.rpow_natCast_mul hq]; norm_num

/-- The `Y^θ` part: `(|a|n'')^θ Y^θ (M+RS)(N/n''+RS) ≤ 4 (CS√R)^{2θ}(N+RS)^{1-θ}(M+RS)^{1-2θ}`. -/
lemma exc_Ypart_le {A n C S R M N Q Zh X0 : ℝ} (hA : 0 < A) (hn : 1 ≤ n) (hC : 0 < C) (hS : 0 < S)
    (hR : 0 < R) (hM : 0 < M) (hN : 0 < N) (hQ : R * S ≤ Q)
    (hZ : 9 / 2 * (A * M * N / (C ^ 2 * S ^ 2 * R)) ≤ Zh ^ 2) (hX0 : X0 = 1 + R * S * n / N) :
    (A * n) ^ (7 / 32 : ℝ) * (18 * M / (Zh ^ 2 * X0 * (Q + M) ^ 2)) ^ (7 / 32 : ℝ) *
        ((M + R * S) * (N / n + R * S)) ≤
      4 * ((C * S * Real.sqrt R) ^ (2 * (7 / 32 : ℝ)) * (N + R * S) ^ (1 - 7 / 32 : ℝ) *
        (M + R * S) ^ (1 - 2 * (7 / 32 : ℝ))) := by
  have hn0 : 0 < n := by linarith
  have hRS : 0 < R * S := by positivity
  set p := N / n + R * S with hp_def
  set q := Q + M with hq_def
  set m := M + R * S with hm_def
  have hp : 0 < p := by positivity
  have hm : 0 < m := by positivity
  have hmq : m ≤ q := by simp only [hm_def, hq_def]; linarith
  have hX0p : 0 < X0 := by rw [hX0]; positivity
  have hW : 0 < 9 / 2 * (A * M * N / (C ^ 2 * S ^ 2 * R)) := by positivity
  have hY : A * n * (18 * M / (Zh ^ 2 * X0 * q ^ 2)) ≤ 4 * (C ^ 2 * S ^ 2 * R) / (p * q ^ 2) := by
    calc A * n * (18 * M / (Zh ^ 2 * X0 * q ^ 2)) = 18 * M * A * n / (Zh ^ 2 * X0 * q ^ 2) := by
          ring
      _ ≤ 18 * M * A * n / (9 / 2 * (A * M * N / (C ^ 2 * S ^ 2 * R)) * X0 * q ^ 2) := by
          have hq : 0 < q := by simp only [hq_def]; linarith
          apply div_le_div_of_nonneg_left (by positivity)
            (mul_pos (mul_pos hW hX0p) (pow_pos hq 2))
          gcongr
      _ = 4 * (C ^ 2 * S ^ 2 * R) / (p * q ^ 2) := by
          rw [hX0, hp_def]; field_simp; ring
  have hCSR : (C * S * Real.sqrt R) ^ (2 * (7 / 32 : ℝ)) = (C ^ 2 * S ^ 2 * R) ^ (7 / 32 : ℝ) := by
    rw [← exc_sq_rpow_eq (by positivity), mul_pow, mul_pow, Real.sq_sqrt hR.le]
  have h4 : (4 : ℝ) ^ (7 / 32 : ℝ) ≤ 4 := by
    calc (4 : ℝ) ^ (7 / 32 : ℝ) ≤ 4 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := Real.rpow_one 4
  have hpN : p ^ (1 - 7 / 32 : ℝ) ≤ (N + R * S) ^ (1 - 7 / 32 : ℝ) := by
    apply Real.rpow_le_rpow hp.le _ (by norm_num)
    simp only [hp_def]; linarith [div_le_self hN.le hn]
  have hmq' : m / (q ^ 2) ^ (7 / 32 : ℝ) ≤ m ^ (1 - 2 * (7 / 32 : ℝ)) := by
    rw [← exc_rpow_div_rpow_self hm, ← exc_sq_rpow_eq hm.le]
    apply div_le_div_of_nonneg_left hm.le (by positivity)
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
  have hC0 : 0 ≤ (C ^ 2 * S ^ 2 * R) ^ (7 / 32 : ℝ) := by positivity
  calc (A * n) ^ (7 / 32 : ℝ) * (18 * M / (Zh ^ 2 * X0 * q ^ 2)) ^ (7 / 32 : ℝ) * (m * p)
      = (A * n * (18 * M / (Zh ^ 2 * X0 * q ^ 2))) ^ (7 / 32 : ℝ) * (m * p) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ (4 * (C ^ 2 * S ^ 2 * R) / (p * q ^ 2)) ^ (7 / 32 : ℝ) * (m * p) := by
        gcongr
    _ = (4 : ℝ) ^ (7 / 32 : ℝ) * (C ^ 2 * S ^ 2 * R) ^ (7 / 32 : ℝ) * (p / p ^ (7 / 32 : ℝ)) *
          (m / (q ^ 2) ^ (7 / 32 : ℝ)) := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (x := 4) (by norm_num)
          (by positivity), Real.mul_rpow (x := p) hp.le (by positivity)]
        field_simp
    _ ≤ 4 * (C ^ 2 * S ^ 2 * R) ^ (7 / 32 : ℝ) * (N + R * S) ^ (1 - 7 / 32 : ℝ) *
          m ^ (1 - 2 * (7 / 32 : ℝ)) := by
        rw [exc_rpow_div_rpow_self hp]
        gcongr
    _ = _ := by rw [hCSR]; ring

/-- One `w91` term: `w91 ≤ Cε (1+log 4RS) · 4N^e(1+y) · ℓ`. -/
lemma exc_w91_le {Cε e N' X0 N R S y l : ℝ} {r s : ℕ} (hCε : 0 ≤ Cε) (he : 0 < e) (hl : 0 ≤ l)
    (hRS : 0 < R * S) (hrs1 : R * S < ((r * s : ℕ) : ℝ)) (hrs2 : ((r * s : ℕ) : ℝ) ≤ 4 * R * S)
    (hN' : 0 < N') (hX0 : 0 ≤ X0) (hu : N' * X0 ≤ (1 + y) * (R * S)) (hv : N' ≤ y * (R * S))
    (hNN : N' ≤ N) (hN : 1 ≤ N) (hy : 0 ≤ y) :
    w91 Cε e r s X0 N' l ≤ Cε * (1 + Real.log (4 * R * S)) * (4 * N ^ e * (1 + y)) * l := by
  unfold w91
  have ht1 : (1 : ℝ) ≤ ((r * s : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) < ((r * s : ℕ) : ℝ) := by linarith
    have : 0 < r * s := by exact_mod_cast h0
    exact_mod_cast this
  set t : ℝ := ((r * s : ℕ) : ℝ)
  have ht : 0 < t := by linarith
  have hN1 : 1 ≤ N ^ e := Real.one_le_rpow hN he.le
  have hy1 : 1 ≤ 1 + y := by linarith
  have ha : 1 / t * N' * X0 ≤ 1 + y := by
    rw [show 1 / t * N' * X0 = N' * X0 / t by ring, div_le_iff₀ ht]
    nlinarith
  have hNe : N' ^ e ≤ N ^ e := Real.rpow_le_rpow hN'.le hNN he.le
  have hb : 1 / t * N' ^ (1 + e) ≤ N ^ e * (1 + y) := by
    rw [Real.rpow_add hN', Real.rpow_one]
    have h1 : N' / t ≤ y := by rw [div_le_iff₀ ht]; nlinarith
    have h2 : 0 ≤ N' ^ e := by positivity
    calc 1 / t * (N' * N' ^ e) = N' / t * N' ^ e := by ring
      _ ≤ y * N ^ e := mul_le_mul h1 hNe h2 hy
      _ ≤ N ^ e * (1 + y) := by nlinarith
  have hA : 1 + (1 / t * N' * X0) ^ (7 / 32 : ℝ) ≤ 2 * (1 + y) ^ (7 / 32 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) ha (by norm_num : (0 : ℝ) ≤ 7 / 32)
    have := Real.one_le_rpow hy1 (by norm_num : (0 : ℝ) ≤ 7 / 32)
    linarith
  have hB : 1 + (1 / t * N' ^ (1 + e)) ^ (1 - 7 / 32 : ℝ) ≤
      2 * N ^ e * (1 + y) ^ (1 - 7 / 32 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hb (by norm_num : (0 : ℝ) ≤ 1 - 7 / 32)
    rw [Real.mul_rpow (x := N ^ e) (by positivity) (by positivity)] at h1
    have h2 : (N ^ e) ^ (1 - 7 / 32 : ℝ) ≤ N ^ e := by
      calc (N ^ e) ^ (1 - 7 / 32 : ℝ) ≤ (N ^ e) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = N ^ e := Real.rpow_one _
    have h3 := Real.one_le_rpow hy1 (by norm_num : (0 : ℝ) ≤ 1 - 7 / 32)
    have h4 : (N ^ e) ^ (1 - 7 / 32 : ℝ) * (1 + y) ^ (1 - 7 / 32 : ℝ) ≤
        N ^ e * (1 + y) ^ (1 - 7 / 32 : ℝ) := by gcongr
    have h5 : 1 ≤ N ^ e * (1 + y) ^ (1 - 7 / 32 : ℝ) := one_le_mul_of_one_le_of_one_le hN1 h3
    linarith
  have hlog : 1 + Real.log t ≤ 1 + Real.log (4 * R * S) := by
    have := Real.log_le_log ht hrs2; linarith
  have hlog0 : 0 ≤ 1 + Real.log t := by have := Real.log_nonneg ht1; linarith
  have hprod : (1 + y) ^ (7 / 32 : ℝ) * (1 + y) ^ (1 - 7 / 32 : ℝ) = 1 + y := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  calc Cε * (1 + Real.log t) * (1 + (1 / t * N' * X0) ^ (7 / 32 : ℝ)) *
        (1 + (1 / t * N' ^ (1 + e)) ^ (1 - 7 / 32 : ℝ)) * l
      ≤ Cε * (1 + Real.log (4 * R * S)) * (2 * (1 + y) ^ (7 / 32 : ℝ)) *
        (2 * N ^ e * (1 + y) ^ (1 - 7 / 32 : ℝ)) * l := by
        have hc0 : 0 ≤ Cε * (1 + Real.log (4 * R * S)) := mul_nonneg hCε (hlog0.trans hlog)
        gcongr
    _ = Cε * (1 + Real.log (4 * R * S)) * (4 * N ^ e * ((1 + y) ^ (7 / 32 : ℝ) *
        (1 + y) ^ (1 - 7 / 32 : ℝ))) * l := by ring
    _ = _ := by rw [hprod]

end Thm102S
end Goldbach1745928.V7.Spectral
