import Goldbach1745928.V7.Lichtman.DispersionWmAux11

/-!
# `LeafWmain` helpers XII: the `(q, e, f)`-sum of `wm_total_le`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem wm_qef_bounds {Q E F : ℝ} (hQ : 1 / 2 ≤ Q) (hE : 1 / 2 ≤ E) (hF : 1 / 2 ≤ F)
    {q e f : ℕ} (hq : q ∈ dyadic Q) (he : e ∈ dyadic E) (hf : f ∈ dyadic F) :
    Q * E * F < ((q * (e * f) : ℕ) : ℝ) ∧ ((q * (e * f) : ℕ) : ℝ) ≤ 8 * (Q * E * F) := by
  have hq' := (mem_dyadic (by linarith)).mp hq
  have he' := (mem_dyadic (by linarith)).mp he
  have hf' := (mem_dyadic (by linarith)).mp hf
  push_cast
  constructor
  · have h1 : E * F < (e : ℝ) * f := mul_lt_mul'' he'.1 hf'.1 (by linarith) (by linarith)
    have h3 : Q * (E * F) < (q : ℝ) * (e * f) := mul_lt_mul'' hq'.1 h1 (by linarith)
      (by positivity)
    linarith [mul_assoc Q E F]
  · have h1 : (e : ℝ) * f ≤ (2 * E) * (2 * F) :=
      mul_le_mul he'.2 hf'.2 (by positivity) (by linarith)
    have h3 : (q : ℝ) * (e * f) ≤ (2 * Q) * ((2 * E) * (2 * F)) :=
      mul_le_mul hq'.2 h1 (by positivity) (by linarith)
    nlinarith

/-- The real form of `Eₐ` at `P = QEF`. -/
def wmEaR (N h z W P : ℝ) : ℝ :=
  (N + 1) * ((1 + 2 * h / P) + 2 * W * (N / (P * z) + 1)) + (1 + 2 * N / P) * (W * (4 * N / z))

theorem wm_Ea_le {N h z W P : ℝ} (hN : 0 ≤ N) (hh : 0 ≤ h) (hz : 0 < z) (hW : 0 ≤ W)
    (hP : 0 < P) {ℓ : ℕ} (hℓ : P ≤ ℓ) : wmEa N h z W ℓ ≤ wmEaR N h z W P := by
  unfold wmEa wmEaR
  have : 0 < (ℓ : ℝ) := hP.trans_le hℓ
  gcongr

theorem wm_layerC (α : ℕ → ℝ) (N : ℝ) (hN : 0 ≤ N) (A₀ : Finset ℕ) {Q E F : ℝ}
    (hA₀ : A₀ ⊆ dyadic Q) (hQ : 1 / 2 ≤ Q) (hE : 1 / 2 ≤ E) (hF : 1 / 2 ≤ F)
    {κ h z W Λ c : ℝ} (hκ : 0 ≤ κ) (hh : 0 ≤ h) (hz : 0 < z) (hW : 0 ≤ W) (hc : 0 ≤ c)
    (hΛQ : ∑ n ∈ dyadic Q, (n.divisors.card : ℝ) / n ≤ Λ)
    (hΛE : ∑ n ∈ dyadic E, (n.divisors.card : ℝ) / n ≤ Λ)
    (hΛF : ∑ n ∈ dyadic F, (n.divisors.card : ℝ) / n ≤ Λ) :
    ∑ q ∈ A₀, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
        (81 * (κ * wmV α N (q * (e * f)) / (q * (e * f) : ℕ)) +
          81 * (κ * wmEa N h z W (q * (e * f)) / (q * (e * f) : ℕ)) +
          κ * ((q * (e * f)).divisors.card : ℝ) /
            (((q * (e * f) : ℕ) : ℝ) * (q * (e * f) : ℕ)) * c * Λ ^ 2) ≤
      81 * κ / (Q * E * F) * ∑ q ∈ A₀, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, wmV α N (q * (e * f)) +
        81 * 27 * κ * wmEaR N h z W (Q * E * F) + κ * c * Λ ^ 5 / (Q * E * F) := by
  set P := Q * E * F
  have hP : 0 < P := by positivity
  have hΛ0 : 0 ≤ Λ := (sum_nonneg fun n (_ : n ∈ dyadic Q) => by positivity).trans hΛQ
  have hEaR : 0 ≤ wmEaR N h z W P := by unfold wmEaR; positivity
  have hpt : ∀ q ∈ A₀, ∀ e ∈ dyadic E, ∀ f ∈ dyadic F,
      81 * (κ * wmV α N (q * (e * f)) / (q * (e * f) : ℕ)) +
          81 * (κ * wmEa N h z W (q * (e * f)) / (q * (e * f) : ℕ)) +
          κ * ((q * (e * f)).divisors.card : ℝ) /
            (((q * (e * f) : ℕ) : ℝ) * (q * (e * f) : ℕ)) * c * Λ ^ 2 ≤
        81 * κ / P * wmV α N (q * (e * f)) + 81 * κ * wmEaR N h z W P * ((1 : ℝ) / q * (1 / e * (1 / f))) +
          κ * c * Λ ^ 2 / P * (((q.divisors.card : ℝ) / q) * (((e.divisors.card : ℝ) / e) *
            ((f.divisors.card : ℝ) / f))) := by
    intro q hq e he f hf
    obtain ⟨b1, -⟩ := wm_qef_bounds hQ hE hF (hA₀ hq) he hf
    set ℓR : ℝ := ((q * (e * f) : ℕ) : ℝ)
    have hℓ : 0 < ℓR := hP.trans b1
    have hV := wm_V_nonneg α N (q * (e * f))
    have hq0 : (0 : ℝ) < q := by exact_mod_cast wb_pos_of_mem_dyadic (hA₀ hq)
    have he0 : (0 : ℝ) < e := by exact_mod_cast wb_pos_of_mem_dyadic he
    have hf0 : (0 : ℝ) < f := by exact_mod_cast wb_pos_of_mem_dyadic hf
    have hℓe : ℓR = q * (e * f) := by simp only [ℓR]; push_cast; ring
    have t1 : κ * wmV α N (q * (e * f)) / ℓR ≤ κ / P * wmV α N (q * (e * f)) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) hP b1.le
    have t2 : κ * wmEa N h z W (q * (e * f)) / ℓR ≤
        κ * wmEaR N h z W P * ((1 : ℝ) / q * (1 / e * (1 / f))) := by
      have := wm_Ea_le hN hh hz hW hP b1.le (ℓ := q * (e * f))
      rw [show (1 : ℝ) / q * (1 / e * (1 / f)) = 1 / ℓR by rw [hℓe]; field_simp]
      rw [mul_one_div]
      gcongr
    have hτ : ((q * (e * f)).divisors.card : ℝ) ≤
        (q.divisors.card : ℝ) * ((e.divisors.card : ℝ) * (f.divisors.card : ℝ)) := by
      have a1 := DivMoment.card_divisors_mul_le q (e * f)
      have a2 := DivMoment.card_divisors_mul_le e f
      have : ((q * (e * f)).divisors.card : ℝ) ≤
          (q.divisors.card : ℝ) * ((e * f).divisors.card : ℝ) := by exact_mod_cast a1
      refine this.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast a2) (Nat.cast_nonneg _))
    have t3 : κ * ((q * (e * f)).divisors.card : ℝ) / (ℓR * ℓR) * c * Λ ^ 2 ≤
        κ * c * Λ ^ 2 / P * (((q.divisors.card : ℝ) / q) * (((e.divisors.card : ℝ) / e) *
          ((f.divisors.card : ℝ) / f))) := by
      have e1 : κ * c * Λ ^ 2 / P * (((q.divisors.card : ℝ) / q) * (((e.divisors.card : ℝ) / e) *
          ((f.divisors.card : ℝ) / f))) = κ * c * Λ ^ 2 * ((q.divisors.card : ℝ) *
            ((e.divisors.card : ℝ) * (f.divisors.card : ℝ))) / (P * ℓR) := by
        rw [hℓe]; field_simp
      have e2 : κ * ((q * (e * f)).divisors.card : ℝ) / (ℓR * ℓR) * c * Λ ^ 2 =
          κ * c * Λ ^ 2 * ((q * (e * f)).divisors.card : ℝ) / (ℓR * ℓR) := by ring
      rw [e1, e2]
      have : 0 ≤ κ * c * Λ ^ 2 := by positivity
      calc κ * c * Λ ^ 2 * ((q * (e * f)).divisors.card : ℝ) / (ℓR * ℓR)
          ≤ κ * c * Λ ^ 2 * ((q.divisors.card : ℝ) * ((e.divisors.card : ℝ) *
            (f.divisors.card : ℝ))) / (ℓR * ℓR) := by gcongr
        _ ≤ _ := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right b1.le hℓ.le
    have := mul_le_mul_of_nonneg_left t1 (show (0 : ℝ) ≤ 81 by norm_num)
    have := mul_le_mul_of_nonneg_left t2 (show (0 : ℝ) ≤ 81 by norm_num)
    have e3 : 81 * (κ / P * wmV α N (q * (e * f))) = 81 * κ / P * wmV α N (q * (e * f)) := by ring
    have e4 : 81 * (κ * wmEaR N h z W P * ((1 : ℝ) / q * (1 / e * (1 / f)))) =
        81 * κ * wmEaR N h z W P * ((1 : ℝ) / q * (1 / e * (1 / f))) := by ring
    linarith
  refine (sum_le_sum fun q hq => sum_le_sum fun e he => sum_le_sum fun f hf =>
    hpt q hq e he f hf).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
  have i1 : ∑ q ∈ A₀, (1 : ℝ) / q ≤ 3 :=
    (sum_le_sum_of_subset_of_nonneg hA₀ fun _ _ _ => by positivity).trans (sum_dyadic_inv_le hQ)
  have i2 := sum_dyadic_inv_le hE
  have i3 := sum_dyadic_inv_le hF
  have j1 : ∑ q ∈ A₀, (q.divisors.card : ℝ) / q ≤ Λ :=
    (sum_le_sum_of_subset_of_nonneg hA₀ fun _ _ _ => by positivity).trans hΛQ
  have p1 : 0 ≤ ∑ q ∈ A₀, (1 : ℝ) / q := sum_nonneg fun _ _ => by positivity
  have p2 : 0 ≤ ∑ q ∈ dyadic E, (1 : ℝ) / q := sum_nonneg fun _ _ => by positivity
  have p3 : 0 ≤ ∑ q ∈ dyadic F, (1 : ℝ) / q := sum_nonneg fun _ _ => by positivity
  have r1 : 0 ≤ ∑ q ∈ A₀, (q.divisors.card : ℝ) / q := sum_nonneg fun _ _ => by positivity
  have r2 : 0 ≤ ∑ q ∈ dyadic E, (q.divisors.card : ℝ) / q := sum_nonneg fun _ _ => by positivity
  have r3 : 0 ≤ ∑ q ∈ dyadic F, (q.divisors.card : ℝ) / q := sum_nonneg fun _ _ => by positivity
  have k1 : (∑ q ∈ A₀, (1 : ℝ) / q) * ((∑ e ∈ dyadic E, (1 : ℝ) / e) *
      ∑ f ∈ dyadic F, (1 : ℝ) / f) ≤ 27 := by
    have : (∑ e ∈ dyadic E, (1 : ℝ) / e) * ∑ f ∈ dyadic F, (1 : ℝ) / f ≤ 9 := by nlinarith
    nlinarith
  have k2 : (∑ q ∈ A₀, (q.divisors.card : ℝ) / q) * ((∑ e ∈ dyadic E, (e.divisors.card : ℝ) / e) *
      ∑ f ∈ dyadic F, (f.divisors.card : ℝ) / f) ≤ Λ ^ 3 := by
    have : (∑ e ∈ dyadic E, (e.divisors.card : ℝ) / e) * ∑ f ∈ dyadic F,
        (f.divisors.card : ℝ) / f ≤ Λ ^ 2 := by nlinarith
    nlinarith
  have hA : 0 ≤ 81 * κ * wmEaR N h z W P := by positivity
  have hB : 0 ≤ κ * c * Λ ^ 2 / P := by positivity
  have := mul_le_mul_of_nonneg_left k1 hA
  have := mul_le_mul_of_nonneg_left k2 hB
  have e : κ * c * Λ ^ 2 / P * Λ ^ 3 = κ * c * Λ ^ 5 / P := by ring
  linarith

end

end Goldbach1745928.V7.Lichtman
