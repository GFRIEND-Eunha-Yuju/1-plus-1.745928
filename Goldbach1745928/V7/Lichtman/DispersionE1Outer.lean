import Goldbach1745928.V7.Lichtman.DispersionLemma47
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryTauPointwise

/-!
# Lemma 4.7, outer factor (elementary)

`∑_{q,e,f} |Out(q,e,f)|² ≪ N² x^{ε/2}/(QEF)`, from `1/φ(k) ≪_δ k^δ/k`
(`k ≤ φ(k) τ(k)` and `τ(k) ≪_δ k^δ`, both in goldbach-lean) and `k = qefsr ≤ 64x`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- `1/φ(k) ≤ C k^δ / k`. -/
theorem inv_totient_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → (1 : ℝ) / k.totient ≤ C * (k : ℝ) ^ δ / k := by
  obtain ⟨C, hC, hτ⟩ :=
    MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.fouvryTau_le_const_rpow
      (k := 2) (by norm_num) hδ
  refine ⟨C, hC, fun k hk => ?_⟩
  have h1 := MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.le_totient_mul_fouvryTau_two k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hφ : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
  have h2 : (k : ℝ) ≤ k.totient * (C * (k : ℝ) ^ δ) := by
    have : (k : ℝ) ≤ (k.totient : ℝ) *
        (MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.fouvryTau 2 k : ℝ) := by
      exact_mod_cast h1
    exact this.trans (mul_le_mul_of_nonneg_left (hτ k hk) hφ.le)
  rw [div_le_div_iff₀ hφ hk0]
  linarith

/-- The moduli of the dispersion are `≤ 64 x`. -/
theorem modulus_le {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hx : 1 ≤ x) (hε : 0 < ε)
    (hs : CoreScales ε c₀ x N M Q E F S R a) {q e f s r : ℕ} (hq : q ∈ dyadic Q)
    (he : e ∈ dyadic E) (hf : f ∈ dyadic F) (hs' : s ∈ dyadic S) (hr : r ∈ dyadic R) :
    ((q * (e * f) * (s * r) : ℕ) : ℝ) ≤ 64 * x := by
  have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF; have hS := hs.hS; have hR := hs.hR
  have hN := hs.hN
  have hq' := ((mem_dyadic (by linarith)).mp hq).2
  have he' := ((mem_dyadic (by linarith)).mp he).2
  have hf' := ((mem_dyadic (by linarith)).mp hf).2
  have hs'' := ((mem_dyadic (by linarith)).mp hs').2
  have hr' := ((mem_dyadic (by linarith)).mp hr).2
  have hx0 : 0 < x := by linarith
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 _
  have hQE : Q * (E * F) ≤ N := by
    have h1 : Q * x ^ ε < N := by have := hs.hQN; rwa [lt_div_iff₀ hxe] at this
    have h2 : E * F ≤ x ^ ε :=
      hs.hEF.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
    have : Q * (E * F) ≤ Q * x ^ ε := mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hNSR : N * (S * R) ≤ 2 * x := by
    have h1 : N ^ 2 * R ^ 2 * S < x := by
      have := hs.h51a
      have : x ^ (1 - 15 * ε / 2) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      rw [Real.rpow_one] at this; linarith
    have h2 : N * (S * R) ≤ 2 * (N ^ 2 * R ^ 2 * S) := by
      have hNR : 1 / 2 ≤ N * R := by nlinarith
      have : N ^ 2 * R ^ 2 * S = (N * R) * (N * (S * R)) := by ring
      rw [this]
      have : 0 ≤ N * (S * R) := by positivity
      nlinarith
    linarith
  push_cast
  calc (q : ℝ) * (e * f) * (s * r) ≤ (2 * Q) * ((2 * E) * (2 * F)) * ((2 * S) * (2 * R)) := by
        gcongr
    _ = 32 * (Q * (E * F)) * (S * R) := by ring
    _ ≤ 32 * N * (S * R) := by
        have : 0 ≤ S * R := by positivity
        nlinarith
    _ ≤ 64 * x := by nlinarith

/-- Pointwise bound for `Out(q,e,f)`. -/
theorem norm_e1Out_le {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hx : 1 ≤ x) (hε : 0 < ε)
    (hs : CoreScales ε c₀ x N M Q E F S R a) {α β γ : ℕ → ℝ} {c c' : ℕ → ℕ → ℝ}
    (hcf : CoreCoeffs x a α β γ c c') {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hinv : ∀ k : ℕ, 0 < k → (1 : ℝ) / k.totient ≤ C * (k : ℝ) ^ δ / k)
    {q e f : ℕ} (hq : q ∈ dyadic Q) (he : e ∈ dyadic E) (hf : f ∈ dyadic F) :
    ‖e1Out α c c' N S R q e f‖ ≤ 18 * C * (64 * x) ^ δ * N / ((q : ℝ) * e * f) := by
  have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF; have hS := hs.hS; have hR := hs.hR
  have hN := hs.hN
  have hpos : ∀ {T : ℝ}, 1 / 2 ≤ T → ∀ n ∈ dyadic T, (0 : ℝ) < n := fun {T} hT n hn => by
    have := ((mem_dyadic (by linarith)).mp hn).1; linarith
  have hq0 := hpos hQ q hq; have he0 := hpos hE e he; have hf0 := hpos hF f hf
  set Y := (64 * x) ^ δ with hY
  have hY0 : 0 ≤ Y := by positivity
  have hterm : ∀ s ∈ dyadic S, ∀ r ∈ dyadic R, ∀ n ∈ dyadic N,
      ‖(if n.Coprime (q * (e * f) * (s * r)) then
        ((c e s * c' f r * α n : ℝ) : ℂ) / ((q * (e * f) * (s * r)).totient : ℂ) else 0)‖ ≤
        C * Y / ((q : ℝ) * e * f) * ((1 / (s : ℝ)) * (1 / (r : ℝ))) := by
    intro s hs' r hr n _
    have hs0 := hpos hS s hs'; have hr0 := hpos hR r hr
    set k := q * (e * f) * (s * r) with hk
    have hk0 : 0 < k := by
      have : (0 : ℝ) < k := by rw [hk]; push_cast; positivity
      exact_mod_cast this
    have hkY : (k : ℝ) ≤ 64 * x := modulus_le hx hε hs hq he hf hs' hr
    have h1 : ‖(if n.Coprime k then
        ((c e s * c' f r * α n : ℝ) : ℂ) / (k.totient : ℂ) else 0)‖ ≤ 1 / (k.totient : ℝ) := by
      split_ifs
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, abs_mul, abs_mul]
        gcongr
        exact mul_le_one₀ (mul_le_one₀ (hcf.hc e s) (abs_nonneg _) (hcf.hc' f r))
          (abs_nonneg _) (hcf.hα n)
      · simp
    refine h1.trans ((hinv k hk0).trans ?_)
    have hkδ : (k : ℝ) ^ δ ≤ Y :=
      Real.rpow_le_rpow (by positivity) hkY hδ.le
    have e1 : C * Y / ((q : ℝ) * e * f) * ((1 / (s : ℝ)) * (1 / (r : ℝ))) = C * Y / k := by
      rw [hk]; push_cast; field_simp
    rw [e1]
    gcongr
  unfold e1Out
  have hS1 := sum_dyadic_inv_le hS
  have hR1 := sum_dyadic_inv_le hR
  have hNc : ((dyadic N).card : ℝ) ≤ 2 * N := by
    have := card_dyadic_le (show (0 : ℝ) ≤ N by linarith); linarith
  calc _ ≤ ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, ∑ n ∈ dyadic N,
        C * Y / ((q : ℝ) * e * f) * ((1 / (s : ℝ)) * (1 / (r : ℝ))) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun s hs' => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => hterm s hs' r hr n hn)
    _ = ((dyadic N).card : ℝ) * (C * Y / ((q : ℝ) * e * f)) *
        ((∑ s ∈ dyadic S, (1 : ℝ) / s) * (∑ r ∈ dyadic R, (1 : ℝ) / r)) := by
        simp only [sum_const, nsmul_eq_mul]
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun r _ => by ring
    _ ≤ (2 * N) * (C * Y / ((q : ℝ) * e * f)) * (3 * 3) := by
        have h0 : 0 ≤ ∑ s ∈ dyadic S, (1 : ℝ) / s := sum_nonneg fun _ _ => by positivity
        gcongr
    _ = _ := by ring

/-- **Lemma 4.7, outer factor.** -/
theorem e1OuterBound_proved : E1OuterBound := by
  refine ⟨1, one_pos, ?_⟩
  intro ε hε _ c₀ _
  obtain ⟨C, hC, hinv⟩ := inv_totient_le_rpow (δ := ε / 8) (by linarith)
  refine ⟨2592 * C ^ 2, 64, ?_⟩
  intro x hx N M Q E F S R a hs α β γ c c' hcf
  have hx1 : 1 ≤ x := by linarith
  have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF; have hN := hs.hN
  have hP : 0 < Q * E * F := by positivity
  set Y := (64 * x) ^ (ε / 8) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hY2 : Y ^ 2 ≤ x ^ (ε / 2) := by
    rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have : x ^ (ε / 2) = (x ^ 2) ^ ((ε / 8 : ℝ) * ((2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    rw [this]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
  set Qf := (dyadic Q).filter (fun q => q.Coprime a.natAbs) with hQf
  have hpt : ∀ q ∈ Qf, ∀ e ∈ dyadic E, ∀ f ∈ dyadic F,
      ‖e1Out α c c' N S R q e f‖ ^ 2 ≤ (18 * C * Y * N) ^ 2 / (Q * E * F) ^ 2 := by
    intro q hq e he f hf
    have hq' := (mem_filter.mp hq).1
    have h1 := norm_e1Out_le hx1 hε hs hcf (by linarith) hC hinv hq' he hf
    have lq := ((mem_dyadic (by linarith)).mp hq').1
    have le := ((mem_dyadic (by linarith)).mp he).1
    have lf := ((mem_dyadic (by linarith)).mp hf).1
    have hqef : Q * E * F ≤ (q : ℝ) * e * f := by
      gcongr
    calc _ ≤ (18 * C * Y * N / ((q : ℝ) * e * f)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (18 * C * Y * N / (Q * E * F)) ^ 2 := by
          gcongr
      _ = _ := by rw [div_pow]
  have hcard : ((Qf.card : ℝ) * (dyadic E).card * (dyadic F).card) ≤ 8 * (Q * E * F) := by
    have h1 : (Qf.card : ℝ) ≤ 2 * Q :=
      (by exact_mod_cast card_filter_le _ _ : (Qf.card : ℝ) ≤ (dyadic Q).card).trans
        (card_dyadic_le_two hQ)
    have h2 := card_dyadic_le_two hE
    have h3 := card_dyadic_le_two hF
    calc _ ≤ (2 * Q) * (2 * E) * (2 * F) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ q ∈ Qf, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
        (18 * C * Y * N) ^ 2 / (Q * E * F) ^ 2 :=
        sum_le_sum fun q hq => sum_le_sum fun e he => sum_le_sum fun f hf => hpt q hq e he f hf
    _ = ((Qf.card : ℝ) * (dyadic E).card * (dyadic F).card) *
        ((18 * C * Y * N) ^ 2 / (Q * E * F) ^ 2) := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ 8 * (Q * E * F) * ((18 * C * Y * N) ^ 2 / (Q * E * F) ^ 2) := by
        gcongr
    _ = 2592 * C ^ 2 * N ^ 2 * Y ^ 2 / (Q * E * F) := by
        field_simp; ring
    _ ≤ 2592 * C ^ 2 * N ^ 2 * x ^ (ε / 2) / (Q * E * F) := by
        gcongr

end

end Goldbach1745928.V7.Lichtman
