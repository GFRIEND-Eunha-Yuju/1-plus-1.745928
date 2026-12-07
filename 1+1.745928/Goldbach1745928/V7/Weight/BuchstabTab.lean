import Goldbach1745928.V7.Weight.CertPair

/-!
# Rigorous profile tables, part A: `log(s-1)` and `G(s) = ∫₂ˢ 𝒻` on `[2,4]` (eunha2)

Entries `(s, llo, lup, Glo, Gup)` with `llo ≤ log(s-1) ≤ lup` and `Glo ≤ G(s) ≤ Gup`.
Cells: lower bound by `cert_flow` (chord of `log`, tangent of `1/s`), upper bound by the
tangent of `log` at the left node times the chord of `1/s`. Generator: `scripts_eunha2/tab.py`.
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral

/-- `log y ≤ l` certificate. -/
def tabLogUpOk (y l : ℚ) : Bool := decide (0 ≤ l ∧ y ≤ certExpP l 16)

theorem tabLogUpOk_sound {y l : ℚ} (hy : (0 : ℝ) < y) (h : tabLogUpOk y l = true) :
    Real.log y ≤ l := by
  simp only [tabLogUpOk, decide_eq_true_eq] at h
  apply cert_log_le hy (by exact_mod_cast h.1) 16
  rw [← certExpP_cast]; exact_mod_cast h.2

/-- Lower `G`-cell (integral of `cert_flow`'s polynomial). -/
def tabGLow {K : Type*} [Field K] (p q lp lq : K) : K :=
  certCubicInt (lp - (lq - lp) / (q - p) * p) ((lq - lp) / (q - p))
    (2 / ((p + q) / 2)) (-1 / ((p + q) / 2) ^ 2) 1 0 p q

/-- Upper `G`-cell (tangent of `log` at `p`, chord of `1/s`). -/
def tabGUp {K : Type*} [Field K] (p q Lp : K) : K :=
  certCubicInt (Lp - p / (p - 1)) (1 / (p - 1)) ((p + q) / (p * q)) (-1 / (p * q)) 1 0 p q

theorem tabGLow_cast (p q lp lq : ℚ) :
    ((tabGLow p q lp lq : ℚ) : ℝ) = tabGLow (p : ℝ) q lp lq := by
  simp [tabGLow, certCubicInt]

theorem tabGUp_cast (p q Lp : ℚ) : ((tabGUp p q Lp : ℚ) : ℝ) = tabGUp (p : ℝ) q Lp := by
  simp [tabGUp, certCubicInt]

theorem tab_glow {p q lp lq : ℝ} (hp : 2 ≤ p) (hpq : p < q) (hq : q ≤ 4)
    (hlp : lp ≤ Real.log (p - 1)) (hlq : lq ≤ Real.log (q - 1)) (hll : lp ≤ lq) :
    tabGLow p q lp lq ≤ ∫ x in p..q, profileLower x := by
  unfold tabGLow
  rw [← certCubicInt_eq]
  apply intervalIntegral.integral_mono_on hpq.le
    (by apply Continuous.intervalIntegrable; fun_prop)
    (cert_intervalIntegrable_profileLower (by linarith) (by linarith))
  intro x hx
  have h := cert_flow hp hpq hq hlp hlq hll (by linarith) hx.1 hx.2 le_rfl (Or.inl le_rfl)
  refine le_trans (le_of_eq ?_) h
  ring

theorem tab_gup_pointwise {p q L x : ℝ} (hp : 2 ≤ p) (hpq : p < q) (hq : q ≤ 4)
    (hL : Real.log (p - 1) ≤ L) (hx : x ∈ Icc p q) :
    profileLower x ≤ (L - p / (p - 1) + 1 / (p - 1) * x) *
      ((p + q) / (p * q) + -1 / (p * q) * x) * (1 + 0 * x) := by
  obtain ⟨hx1, hx2⟩ := hx
  rw [cert_profileLower_eq (by linarith) (by linarith)]
  have hc1 : 0 < p - 1 := by linarith
  have hx0 : 0 < x - 1 := by linarith
  have hlog0 : 0 ≤ Real.log (x - 1) := Real.log_nonneg (by linarith)
  have htan : Real.log (x - 1) ≤ L - p / (p - 1) + 1 / (p - 1) * x := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx0 hc1)
    rw [Real.log_div hx0.ne' hc1.ne'] at h
    have : (x - 1) / (p - 1) - 1 = -p / (p - 1) + 1 / (p - 1) * x := by
      field_simp; ring
    rw [this] at h
    have : L - p / (p - 1) = L + -p / (p - 1) := by ring
    linarith
  have hchord : 1 / x ≤ (p + q) / (p * q) + -1 / (p * q) * x := by
    have h := cert_one_div_le_chord (w := x) (by linarith : 0 < p) (by linarith : 0 < q)
      (by nlinarith) (by linarith)
    have hpq0 : 0 < p * q := by nlinarith
    have : (p + q - x) / (p * q) = (p + q) / (p * q) + -1 / (p * q) * x := by
      field_simp; ring
    linarith
  rw [div_eq_mul_one_div, zero_mul, add_zero, mul_one]
  exact mul_le_mul htan hchord ((one_div_pos.2 (by linarith : (0:ℝ) < x)).le) (hlog0.trans htan)

theorem tab_gup {p q L : ℝ} (hp : 2 ≤ p) (hpq : p < q) (hq : q ≤ 4)
    (hL : Real.log (p - 1) ≤ L) : ∫ x in p..q, profileLower x ≤ tabGUp p q L := by
  unfold tabGUp
  rw [← certCubicInt_eq]
  apply intervalIntegral.integral_mono_on hpq.le
    (cert_intervalIntegrable_profileLower (by linarith) (by linarith))
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro x hx
  exact tab_gup_pointwise hp hpq hq hL hx

/-! ## The A-chain -/

abbrev TabA := ℚ × ℚ × ℚ × ℚ × ℚ

/-- Invariant of an A-entry. -/
def TabAInv (e : TabA) : Prop :=
  2 ≤ (e.1 : ℝ) ∧ (e.1 : ℝ) ≤ 4 ∧ (e.2.1 : ℝ) ≤ Real.log (e.1 - 1) ∧
    Real.log (e.1 - 1) ≤ (e.2.2.1 : ℝ) ∧ (e.2.2.2.1 : ℝ) ≤ ∫ x in (2:ℝ)..e.1, profileLower x ∧
    (∫ x in (2:ℝ)..e.1, profileLower x) ≤ e.2.2.2.2

def tabAStep (e e' : TabA) : Bool :=
  decide (2 ≤ e.1 ∧ e.1 < e'.1 ∧ e'.1 ≤ 4 ∧ e.2.1 ≤ e'.2.1 ∧
    e'.2.2.2.1 ≤ e.2.2.2.1 + tabGLow e.1 e'.1 e.2.1 e'.2.1 ∧
    e.2.2.2.2 + tabGUp e.1 e'.1 e.2.2.1 ≤ e'.2.2.2.2) &&
  certLogLowOk (e'.1 - 1) e'.2.1 && tabLogUpOk (e'.1 - 1) e'.2.2.1

def tabAChain : TabA → List TabA → Bool
  | _, [] => true
  | e, e' :: rest => tabAStep e e' && tabAChain e' rest

theorem tabAStep_sound {e e' : TabA} (h : tabAStep e e' = true) (he : TabAInv e) :
    TabAInv e' := by
  obtain ⟨s, l, L, g, G⟩ := e
  obtain ⟨s', l', L', g', G'⟩ := e'
  simp only [tabAStep, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h2, hlt, h4, hll, hg, hG⟩, hlo⟩, hup⟩ := h
  obtain ⟨e2, e4, el, eL, eg, eG⟩ := he
  simp only at e2 e4 el eL eg eG ⊢
  have h2R : (2:ℝ) ≤ s := by exact_mod_cast h2
  have hltR : (s:ℝ) < s' := by exact_mod_cast hlt
  have h4R : (s':ℝ) ≤ 4 := by exact_mod_cast h4
  have hllR : (l:ℝ) ≤ l' := by exact_mod_cast hll
  have hloR := certLogLowOk_sound hlo
  have hupR := tabLogUpOk_sound (by push_cast; linarith) hup
  push_cast at hloR hupR
  have hgR : (g':ℝ) ≤ g + tabGLow (s:ℝ) s' l l' := by
    rw [← tabGLow_cast]; exact_mod_cast hg
  have hGR : (G:ℝ) + tabGUp (s:ℝ) s' L ≤ G' := by
    rw [← tabGUp_cast]; exact_mod_cast hG
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (cert_intervalIntegrable_profileLower (a := 2) (b := s) (by norm_num) (by linarith))
    (cert_intervalIntegrable_profileLower (a := s) (b := s') (by linarith) (by linarith))
  have c1 := tab_glow h2R hltR h4R el hloR hllR
  have c2 := tab_gup h2R hltR h4R eL
  refine ⟨by linarith, h4R, hloR, hupR, ?_, ?_⟩ <;> rw [← hsplit] <;> linarith

theorem tabAChain_sound : ∀ (L : List TabA) (e : TabA), tabAChain e L = true → TabAInv e →
    ∀ e' ∈ L, TabAInv e'
  | [], _, _, _, _, h => by simp at h
  | e' :: rest, e, h, he, x, hx => by
    simp only [tabAChain, Bool.and_eq_true] at h
    have he' := tabAStep_sound h.1 he
    rcases List.mem_cons.1 hx with rfl | hx
    · exact he'
    · exact tabAChain_sound rest e' h.2 he' x hx

theorem tabAInv_two : TabAInv (2, 0, 0, 0, 0) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;> norm_num

end Goldbach1745928.V7.Weight
