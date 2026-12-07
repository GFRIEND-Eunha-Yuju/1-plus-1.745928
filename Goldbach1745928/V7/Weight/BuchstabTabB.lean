import Goldbach1745928.V7.Weight.BuchstabTab

/-!
# Rigorous profile tables, part B: `I(x) = ∫₃ˣ 𝓕` on `[3,5]` and `𝒻` on `[4,6]` (eunha2)

`𝓕(u) = (1 + G(u-1))/u` on `[3,5]`; on a cell `[p,q]`, `G(u-1)` lies between
`G(p-1) + (u-p) 𝒻(p-1)` and `G(p-1) + (u-p) 𝒻(q-1)` (`𝒻` nondecreasing on `[2,4]`).
`s 𝒻(s) = log 3 + I(s-1)` on `[4,6]`.
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem tab_intervalIntegrable_profileUpper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable profileUpper volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply cert_continuousOn_profileUpper.mono
  intro x hx
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at hx; exact lt_of_lt_of_le ha hx.1
  · rw [uIcc_of_ge h] at hx; exact lt_of_lt_of_le hb hx.1

theorem tab_integral_aff_inv {A B p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∫ u in p..q, (A * u⁻¹ + B) = A * Real.log (q / p) + B * (q - p) := by
  have hi : IntervalIntegrable (fun u : ℝ => u⁻¹) volume p q :=
    intervalIntegral.intervalIntegrable_inv (fun x hx => by
      rw [uIcc_of_le hpq] at hx; linarith [hx.1]) continuousOn_id
  rw [intervalIntegral.integral_add (hi.const_mul A) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_inv_of_pos hp (by linarith)]
  simp; ring

theorem tab_mul_log_ge {A r rl ru : ℝ} (hl : rl ≤ r) (hu : r ≤ ru) :
    min (A * rl) (A * ru) ≤ A * r := by
  rcases le_total 0 A with h | h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu h)

theorem tab_mul_log_le {A r rl ru : ℝ} (hl : rl ≤ r) (hu : r ≤ ru) :
    A * r ≤ max (A * rl) (A * ru) := by
  rcases le_total 0 A with h | h
  · exact (mul_le_mul_of_nonneg_left hu h).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hl h).trans (le_max_left _ _)

/-- Pointwise bounds for `𝓕` on an I-cell. -/
theorem tab_F_pointwise {p q g G fl fu u : ℝ} (hp : 3 ≤ p) (_hpq : p < q) (hq : q ≤ 5)
    (hg : g ≤ ∫ x in (2:ℝ)..(p - 1), profileLower x)
    (hG : (∫ x in (2:ℝ)..(p - 1), profileLower x) ≤ G)
    (hfl : fl ≤ profileLower (p - 1)) (hfu : profileLower (q - 1) ≤ fu) (hu : u ∈ Icc p q) :
    (1 + g - p * fl) * u⁻¹ + fl ≤ profileUpper u ∧
      profileUpper u ≤ (1 + G - p * fu) * u⁻¹ + fu := by
  obtain ⟨hu1, hu2⟩ := hu
  have hu0 : 0 < u := by linarith
  have hH := cert_certH_eq (s := u) (by linarith) (by linarith)
  have hFu : profileUpper u = certH u * u⁻¹ := by unfold certH; field_simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (cert_intervalIntegrable_profileLower (a := 2) (b := p - 1) (by norm_num) (by linarith))
    (cert_intervalIntegrable_profileLower (a := p - 1) (b := u - 1) (by linarith) (by linarith))
  have hlow : (u - p) * profileLower (p - 1) ≤ ∫ x in (p - 1)..(u - 1), profileLower x := by
    have := intervalIntegral.integral_mono_on (f := fun _ => profileLower (p - 1))
      (by linarith : p - 1 ≤ u - 1) intervalIntegrable_const
      (cert_intervalIntegrable_profileLower (by linarith) (by linarith))
      (fun x hx => cert_profileLower_mono (by linarith) hx.1 (by linarith [hx.2]))
    simp at this; linarith
  have hhigh : (∫ x in (p - 1)..(u - 1), profileLower x) ≤ (u - p) * profileLower (q - 1) := by
    have := intervalIntegral.integral_mono_on (g := fun _ => profileLower (q - 1))
      (by linarith : p - 1 ≤ u - 1)
      (cert_intervalIntegrable_profileLower (by linarith) (by linarith)) intervalIntegrable_const
      (fun x hx => cert_profileLower_mono (by linarith [hx.1]) (by linarith [hx.2]) (by linarith))
    simp at this; linarith
  have hup0 : 0 ≤ u - p := by linarith
  have e1 : (1 + g - p * fl) * u⁻¹ + fl = (1 + g + (u - p) * fl) * u⁻¹ := by field_simp; ring
  have e2 : (1 + G - p * fu) * u⁻¹ + fu = (1 + G + (u - p) * fu) * u⁻¹ := by field_simp; ring
  have hinv : 0 ≤ u⁻¹ := inv_nonneg.2 hu0.le
  rw [e1, e2, hFu, hH, ← hsplit]
  constructor
  · apply mul_le_mul_of_nonneg_right _ hinv
    nlinarith [mul_le_mul_of_nonneg_left hfl hup0]
  · apply mul_le_mul_of_nonneg_right _ hinv
    nlinarith [mul_le_mul_of_nonneg_left hfu hup0]

theorem tab_icell {p q g G fl fu rl ru : ℝ} (hp : 3 ≤ p) (hpq : p < q) (hq : q ≤ 5)
    (hg : g ≤ ∫ x in (2:ℝ)..(p - 1), profileLower x)
    (hG : (∫ x in (2:ℝ)..(p - 1), profileLower x) ≤ G)
    (hfl : fl ≤ profileLower (p - 1)) (hfu : profileLower (q - 1) ≤ fu)
    (hrl : rl ≤ Real.log (q / p)) (hru : Real.log (q / p) ≤ ru) :
    min ((1 + g - p * fl) * rl) ((1 + g - p * fl) * ru) + fl * (q - p) ≤
        ∫ u in p..q, profileUpper u ∧
      (∫ u in p..q, profileUpper u) ≤
        max ((1 + G - p * fu) * rl) ((1 + G - p * fu) * ru) + fu * (q - p) := by
  have hp0 : 0 < p := by linarith
  have hiF := tab_intervalIntegrable_profileUpper (a := p) (b := q) hp0 (by linarith)
  have hiA : ∀ A B : ℝ, IntervalIntegrable (fun u : ℝ => A * u⁻¹ + B) volume p q := fun A B =>
    ((intervalIntegral.intervalIntegrable_inv (fun x hx => by
      rw [uIcc_of_le hpq.le] at hx; simp only [id] at *; linarith [hx.1]) continuousOn_id).const_mul A).add
      intervalIntegrable_const
  have hpt := fun u hu => tab_F_pointwise hp hpq hq hg hG hfl hfu (u := u) hu
  have i1 := intervalIntegral.integral_mono_on hpq.le (hiA _ _) hiF fun u hu => (hpt u hu).1
  have i2 := intervalIntegral.integral_mono_on hpq.le hiF (hiA _ _) fun u hu => (hpt u hu).2
  rw [tab_integral_aff_inv hp0 hpq.le] at i1 i2
  exact ⟨by linarith [tab_mul_log_ge (A := 1 + g - p * fl) hrl hru],
    by linarith [tab_mul_log_le (A := 1 + G - p * fu) hrl hru]⟩

/-- `s 𝒻(s) = log 3 + ∫₃^{s-1} 𝓕` on `[4, ∞)`. -/
theorem tab_f_recurrence {s : ℝ} (hs : 4 ≤ s) :
    s * profileLower s = Real.log 3 + ∫ u in (3:ℝ)..(s - 1), profileUpper u := by
  have h := jr1965f_integral_recurrence (by norm_num : (2:ℝ) ≤ 4) hs
  have hsub := intervalIntegral.integral_comp_sub_right (fun t : ℝ => jr1965F t) (a := 4) (b := s) 1
  rw [hsub] at h
  norm_num at h
  have h4 : 4 * profileLower 4 = Real.log 3 := by
    rw [cert_profileLower_eq (by norm_num) le_rfl]; norm_num; ring
  rw [← h4]
  unfold profileLower profileUpper
  rw [intervalIntegral.integral_div, mul_div_assoc', mul_div_assoc', h, add_div]

/-! ## The B-chain -/

abbrev TabB := ℚ × ℚ × ℚ × ℚ × ℚ

/-- Invariant of a B-entry `(x, Ilo, Iup, rlo, rup)`. -/
def TabBInv (b : TabB) : Prop :=
  3 ≤ (b.1 : ℝ) ∧ (b.1 : ℝ) ≤ 5 ∧ (b.2.1 : ℝ) ≤ ∫ u in (3:ℝ)..b.1, profileUpper u ∧
    (∫ u in (3:ℝ)..b.1, profileUpper u) ≤ b.2.2.1

def tabILow (p q g fl rl ru : ℚ) : ℚ :=
  min ((1 + g - p * fl) * rl) ((1 + g - p * fl) * ru) + fl * (q - p)

def tabIUp (p q G fu rl ru : ℚ) : ℚ :=
  max ((1 + G - p * fu) * rl) ((1 + G - p * fu) * ru) + fu * (q - p)

/-- One B-step; `a`, `a'` are the A-entries at `p - 1`, `q - 1`. -/
def tabBStep (b b' : TabB) (a a' : TabA) : Bool :=
  decide (a.1 = b.1 - 1 ∧ a'.1 = b'.1 - 1 ∧ 3 ≤ b.1 ∧ b.1 < b'.1 ∧ b'.1 ≤ 5 ∧
    b'.2.1 ≤ b.2.1 + tabILow b.1 b'.1 a.2.2.2.1 (a.2.1 / a.1) b.2.2.2.1 b.2.2.2.2 ∧
    b.2.2.1 + tabIUp b.1 b'.1 a.2.2.2.2 (a'.2.2.1 / a'.1) b.2.2.2.1 b.2.2.2.2 ≤ b'.2.2.1) &&
  certLogLowOk (b'.1 / b.1) b.2.2.2.1 && tabLogUpOk (b'.1 / b.1) b.2.2.2.2

def tabBChain : TabB → List TabB → List TabA → Bool
  | _, [], _ => true
  | b, b' :: rest, a :: a' :: as => tabBStep b b' a a' && tabBChain b' rest (a' :: as)
  | _, _ :: _, _ => false

theorem tabBStep_sound {b b' : TabB} {a a' : TabA} (h : tabBStep b b' a a' = true)
    (hb : TabBInv b) (ha : TabAInv a) (ha' : TabAInv a') : TabBInv b' := by
  obtain ⟨x, I, J, rl, ru⟩ := b
  obtain ⟨x', I', J', rl', ru'⟩ := b'
  obtain ⟨s, l, L, g, G⟩ := a
  obtain ⟨s', l', L', g', G'⟩ := a'
  simp only [tabBStep, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs, hs', h3, hlt, h5, hI, hJ⟩, hlo⟩, hup⟩ := h
  obtain ⟨b3, b5, bI, bJ⟩ := hb
  obtain ⟨a2, a4, al, aL, ag, aG⟩ := ha
  obtain ⟨a2', a4', al', aL', ag', aG'⟩ := ha'
  simp only at *
  subst hs hs'
  have h3R : (3:ℝ) ≤ x := by exact_mod_cast h3
  have hltR : (x:ℝ) < x' := by exact_mod_cast hlt
  have h5R : (x':ℝ) ≤ 5 := by exact_mod_cast h5
  have hrl := certLogLowOk_sound hlo
  have hru := tabLogUpOk_sound (by push_cast; exact div_pos (by linarith) (by linarith)) hup
  push_cast at hrl hru a2 a4 al aL ag aG a2' a4' al' aL' ag' aG'
  have hfl : (l:ℝ) / (x - 1) ≤ profileLower (x - 1) := by
    rw [cert_profileLower_eq (by linarith) (by linarith)]
    exact div_le_div_of_nonneg_right (by ring_nf at al ⊢; linarith) (by linarith)
  have hfu : profileLower (x' - 1) ≤ (L':ℝ) / (x' - 1) := by
    rw [cert_profileLower_eq (by linarith) (by linarith)]
    exact div_le_div_of_nonneg_right (by ring_nf at aL' ⊢; linarith) (by linarith)
  have hc := tab_icell h3R hltR h5R ag aG hfl hfu hrl hru
  have hIR := (Rat.cast_le (K := ℝ)).2 hI
  simp only [tabILow] at hIR
  push_cast [Rat.cast_min] at hIR
  have hJR := (Rat.cast_le (K := ℝ)).2 hJ
  simp only [tabIUp] at hJR
  push_cast [Rat.cast_max] at hJR
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (tab_intervalIntegrable_profileUpper (a := 3) (b := x) (by norm_num) (by linarith))
    (tab_intervalIntegrable_profileUpper (a := x) (b := x') (by linarith) (by linarith))
  show 3 ≤ (x' : ℝ) ∧ (x' : ℝ) ≤ 5 ∧ (I' : ℝ) ≤ ∫ u in (3:ℝ)..x', profileUpper u ∧
    (∫ u in (3:ℝ)..x', profileUpper u) ≤ J'
  refine ⟨by linarith, h5R, ?_, ?_⟩ <;> rw [← hsplit] <;> linarith [hc.1, hc.2]

theorem tabBChain_sound : ∀ (LB : List TabB) (LA : List TabA) (b : TabB),
    tabBChain b LB LA = true → TabBInv b → (∀ a ∈ LA, TabAInv a) → ∀ b' ∈ LB, TabBInv b'
  | [], _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, h, _, _, _, _ => by simp [tabBChain] at h
  | _ :: _, [_], _, h, _, _, _, _ => by simp [tabBChain] at h
  | b' :: rest, a :: a' :: as, b, h, hb, hA, x, hx => by
    simp only [tabBChain, Bool.and_eq_true] at h
    have hb' := tabBStep_sound h.1 hb (hA a (by simp)) (hA a' (by simp))
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hb'
    · exact tabBChain_sound rest (a' :: as) b' h.2 hb'
        (fun e he => hA e (List.mem_cons_of_mem _ he)) x hx

theorem tabBInv_three (rl ru : ℚ) : TabBInv (3, 0, 0, rl, ru) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> norm_num

end Goldbach1745928.V7.Weight
