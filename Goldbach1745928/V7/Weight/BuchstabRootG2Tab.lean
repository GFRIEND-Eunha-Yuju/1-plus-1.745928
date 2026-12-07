import Goldbach1745928.V7.Weight.BuchstabRootG2TabData
import Goldbach1745928.V7.Weight.BuchstabPGConv

/-!
# `Γ`-increment table on `[2,6]` for `rootG2` (eunha2)

`Γ = pgG = ∫₂ˣ 𝒻`. Nodes `s_k = 2 + k/100` (`k ≤ 400`); `g2lo`, `g2up` are cumulative sums of
lower/upper bounds of `∫_{s_k}^{s_{k+1}} 𝒻`, so differences `Γ(s_k) − Γ(s_j)` are bracketed
with an error proportional to `k − j` (not to the absolute table width).
Steps on `[2,4]` reuse the A-chain cells (`tab_glow`, `tab_gup`); steps on `[4,6]` use
`s 𝒻(s) = log 3 + ∫₃^{s-1} 𝓕` with `𝓕` antitone. Generator: `scripts_eunha2/rootg2_tab.py`.
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral

def g2nd (k : ℕ) : ℚ := 2 + (k : ℚ) / 100
def g2lo (k : ℕ) : ℚ := (g2D.getD k default).1
def g2up (k : ℕ) : ℚ := (g2D.getD k default).2

theorem g2nd_cast (k : ℕ) : ((g2nd k : ℚ) : ℝ) = 2 + (k : ℝ) / 100 := by
  simp [g2nd]

/-! ## Steps on `[2,4]` -/

def g2StepA (k : ℕ) : Bool :=
  decide ((tabAAll.getD k default).2.1 ≤ (tabAAll.getD (k + 1) default).2.1 ∧
    g2lo (k + 1) ≤ g2lo k + tabGLow (tabAAll.getD k default).1 (tabAAll.getD (k + 1) default).1
      (tabAAll.getD k default).2.1 (tabAAll.getD (k + 1) default).2.1 ∧
    g2up k + tabGUp (tabAAll.getD k default).1 (tabAAll.getD (k + 1) default).1
      (tabAAll.getD k default).2.2.1 ≤ g2up (k + 1))

/-! ## Steps on `[4,6]` -/

def g2StepB (j : ℕ) : Bool :=
  let p : ℚ := 4 + (j : ℚ) / 100
  let q : ℚ := p + 1 / 100
  let Flo : ℚ := (1 + (tabAAll.getD (j + 1) default).2.2.2.1) / (q - 1)
  let Fup : ℚ := (1 + (tabAAll.getD j default).2.2.2.2) / (p - 1)
  let rl := (g2Logs.getD j default).1
  let ru := (g2Logs.getD j default).2
  let Al := tabL3lo + (tabBAll.getD j default).2.1 - p * Flo
  let Au := tabL3up + (tabBAll.getD j default).2.2.1 - p * Fup
  decide (g2lo (201 + j) ≤ g2lo (200 + j) + (min (Al * rl) (Al * ru) + Flo * (q - p)) ∧
    g2up (200 + j) + (max (Au * rl) (Au * ru) + Fup * (q - p)) ≤ g2up (201 + j)) &&
  certLogLowOk (q / p) rl && tabLogUpOk (q / p) ru

set_option maxHeartbeats 0 in
theorem g2StepA_check : (List.range 200).all g2StepA = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem g2StepB_check : (List.range 200).all g2StepB = true := by decide +kernel

theorem g2D_zero : g2lo 0 = 0 ∧ g2up 0 = 0 := by decide +kernel

/-- Increment of `Γ` over one cell. -/
def G2Step (k : ℕ) : Prop :=
  ((g2lo (k + 1) : ℝ) - g2lo k ≤ pgG (2 + ((k + 1 : ℕ) : ℝ) / 100) - pgG (2 + (k : ℝ) / 100)) ∧
    (pgG (2 + ((k + 1 : ℕ) : ℝ) / 100) - pgG (2 + (k : ℝ) / 100) ≤ (g2up (k + 1) : ℝ) - g2up k)

theorem g2_stepA {k : ℕ} (hk : k < 200) : G2Step k := by
  have hA := List.all_eq_true.1 g2StepA_check k (List.mem_range.2 hk)
  simp only [g2StepA, decide_eq_true_eq] at hA
  obtain ⟨hll, hlo, hup⟩ := hA
  obtain ⟨hs, hm⟩ := tabNode_A (k := k) (by omega)
  obtain ⟨hs', hm'⟩ := tabNode_A (k := k + 1) (by omega)
  obtain ⟨e2, e4, el, eL, -, -⟩ := tabAAll_inv _ hm
  obtain ⟨e2', e4', el', -, -, -⟩ := tabAAll_inv _ hm'
  set e := tabAAll.getD k default
  set e' := tabAAll.getD (k + 1) default
  have hsR : (e.1 : ℝ) = 2 + (k : ℝ) / 100 := by rw [hs]; push_cast; ring
  have hsR' : (e'.1 : ℝ) = 2 + ((k + 1 : ℕ) : ℝ) / 100 := by rw [hs']; push_cast; ring
  have hlt : (e.1 : ℝ) < e'.1 := by rw [hsR, hsR']; push_cast; linarith
  have hllR : (e.2.1 : ℝ) ≤ e'.2.1 := by exact_mod_cast hll
  have c1 := tab_glow e2 hlt e4' el el' hllR
  have c2 := tab_gup e2 hlt e4' eL
  have hloR : (g2lo (k + 1) : ℝ) ≤ g2lo k + tabGLow (e.1 : ℝ) e'.1 e.2.1 e'.2.1 := by
    rw [← tabGLow_cast]; exact_mod_cast hlo
  have hupR : (g2up k : ℝ) + tabGUp (e.1 : ℝ) e'.1 e.2.2.1 ≤ g2up (k + 1) := by
    rw [← tabGUp_cast]; exact_mod_cast hup
  have hsub := pgG_sub (e.1 : ℝ) e'.1
  rw [hsR, hsR'] at hsub c1 c2 hloR hupR
  constructor <;> linarith

theorem g2_profileUpper_anti {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    profileUpper b ≤ profileUpper a := by
  rw [← pU_eq ha, ← pU_eq (ha.trans hab)]; exact pU_anti hab

/-- One cell on `[4,6]`: `𝒻(t) = (log 3 + I(t-1))/t` with `I` linearly bracketed. -/
theorem g2_cellB {p q Ilo Iup Flo Fup L3lo L3up rl ru : ℝ} (hp : 4 ≤ p) (hpq : p < q)
    (hIlo : Ilo ≤ ∫ u in (3:ℝ)..(p - 1), profileUpper u)
    (hIup : (∫ u in (3:ℝ)..(p - 1), profileUpper u) ≤ Iup)
    (hFlo : Flo ≤ profileUpper (q - 1)) (hFup : profileUpper (p - 1) ≤ Fup)
    (hl3 : L3lo ≤ Real.log 3) (hu3 : Real.log 3 ≤ L3up)
    (hrl : rl ≤ Real.log (q / p)) (hru : Real.log (q / p) ≤ ru) :
    min ((L3lo + Ilo - p * Flo) * rl) ((L3lo + Ilo - p * Flo) * ru) + Flo * (q - p) ≤
        ∫ t in p..q, profileLower t ∧
      (∫ t in p..q, profileLower t) ≤
        max ((L3up + Iup - p * Fup) * rl) ((L3up + Iup - p * Fup) * ru) + Fup * (q - p) := by
  have hp0 : 0 < p := by linarith
  have hpt : ∀ t ∈ Icc p q, (L3lo + Ilo - p * Flo) * t⁻¹ + Flo ≤ profileLower t ∧
      profileLower t ≤ (L3up + Iup - p * Fup) * t⁻¹ + Fup := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    have ht0 : 0 < t := by linarith
    have hrec := tab_f_recurrence (s := t) (by linarith)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (tab_intervalIntegrable_profileUpper (a := 3) (b := p - 1) (by norm_num) (by linarith))
      (tab_intervalIntegrable_profileUpper (a := p - 1) (b := t - 1) (by linarith) (by linarith))
    have hlow : (t - p) * profileUpper (q - 1) ≤ ∫ u in (p - 1)..(t - 1), profileUpper u := by
      have := intervalIntegral.integral_mono_on (f := fun _ => profileUpper (q - 1))
        (by linarith : p - 1 ≤ t - 1) intervalIntegrable_const
        (tab_intervalIntegrable_profileUpper (by linarith) (by linarith))
        (fun u hu => g2_profileUpper_anti (by linarith [hu.1]) (by linarith [hu.2]))
      simp at this; linarith
    have hhigh : (∫ u in (p - 1)..(t - 1), profileUpper u) ≤ (t - p) * profileUpper (p - 1) := by
      have := intervalIntegral.integral_mono_on (g := fun _ => profileUpper (p - 1))
        (by linarith : p - 1 ≤ t - 1)
        (tab_intervalIntegrable_profileUpper (by linarith) (by linarith)) intervalIntegrable_const
        (fun u hu => g2_profileUpper_anti (by linarith) hu.1)
      simp at this; linarith
    have htp : 0 ≤ t - p := by linarith
    have m1 := mul_le_mul_of_nonneg_left hFlo htp
    have m2 := mul_le_mul_of_nonneg_left hFup htp
    have hfl : profileLower t = (Real.log 3 + ∫ u in (3:ℝ)..(t - 1), profileUpper u) * t⁻¹ := by
      field_simp; linarith
    have e1 : (L3lo + Ilo - p * Flo) * t⁻¹ + Flo = (L3lo + Ilo + (t - p) * Flo) * t⁻¹ := by
      field_simp; ring
    have e2 : (L3up + Iup - p * Fup) * t⁻¹ + Fup = (L3up + Iup + (t - p) * Fup) * t⁻¹ := by
      field_simp; ring
    have hinv : 0 ≤ t⁻¹ := inv_nonneg.2 ht0.le
    rw [e1, e2, hfl, ← hsplit]
    constructor
    · apply mul_le_mul_of_nonneg_right _ hinv; linarith
    · apply mul_le_mul_of_nonneg_right _ hinv; linarith
  have hiL := continuous_profileLower.intervalIntegrable (μ := volume) p q
  have hiA : ∀ A B : ℝ, IntervalIntegrable (fun u : ℝ => A * u⁻¹ + B) volume p q := fun A B =>
    ((intervalIntegral.intervalIntegrable_inv (fun x hx => by
      rw [uIcc_of_le hpq.le] at hx; simp only [id] at *; linarith [hx.1]) continuousOn_id).const_mul A).add
      intervalIntegrable_const
  have i1 := intervalIntegral.integral_mono_on hpq.le (hiA _ _) hiL fun u hu => (hpt u hu).1
  have i2 := intervalIntegral.integral_mono_on hpq.le hiL (hiA _ _) fun u hu => (hpt u hu).2
  rw [tab_integral_aff_inv hp0 hpq.le] at i1 i2
  exact ⟨by linarith [tab_mul_log_ge (A := L3lo + Ilo - p * Flo) hrl hru],
    by linarith [tab_mul_log_le (A := L3up + Iup - p * Fup) hrl hru]⟩

theorem g2_stepB {j : ℕ} (hj : j < 200) : G2Step (200 + j) := by
  have hB := List.all_eq_true.1 g2StepB_check j (List.mem_range.2 hj)
  simp only [g2StepB, Bool.and_eq_true, decide_eq_true_eq] at hB
  obtain ⟨⟨⟨hlo, hup⟩, hrl⟩, hru⟩ := hB
  have hjR : (j : ℝ) + 1 ≤ 200 := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := by positivity
  set p : ℚ := 4 + (j : ℚ) / 100 with hpdef
  have hpR : (p : ℝ) = 4 + (j : ℝ) / 100 := by rw [hpdef]; push_cast; ring
  have hqR : ((p + 1 / 100 : ℚ) : ℝ) = 4 + (j : ℝ) / 100 + 1 / 100 := by push_cast; rw [hpR]
  -- I(p-1)
  obtain ⟨hsB, hmB⟩ := tabNode_B (k := j) (by omega)
  obtain ⟨-, -, bI, bJ⟩ := tabBAll_inv _ hmB
  have hxB : ((tabBAll.getD j default).1 : ℝ) = (p : ℝ) - 1 := by
    rw [hsB, hpR]; push_cast; ring
  rw [hxB] at bI bJ
  -- 𝓕 bounds
  have hFlo := pU_lower (s := ((p + 1 / 100 : ℚ) : ℝ) - 1) (k := j + 1) (by omega)
    (by rw [hqR]; linarith) (by rw [hqR]; linarith) (Or.inr (by rw [hqR]; push_cast; linarith))
  have hFup := pU_upper (s := (p : ℝ) - 1) (k := j) (by omega) (by rw [hpR]; linarith)
    (by rw [hpR]; linarith)
  rw [pU_eq (by rw [hqR]; linarith)] at hFlo
  rw [pU_eq (by rw [hpR]; linarith)] at hFup
  have hl3lo := certLogLowOk_sound tabL3_check.1
  have hl3up := tabLogUpOk_sound (by norm_num) tabL3_check.2
  have hrlR := certLogLowOk_sound hrl
  have hruR := tabLogUpOk_sound (by push_cast; rw [hpR]; positivity) hru
  push_cast at hl3lo hl3up hrlR hruR
  have hpq : (p : ℝ) < p + 1 / 100 := by linarith
  have hc := g2_cellB (p := (p : ℝ)) (q := (p : ℝ) + 1 / 100) (by rw [hpR]; linarith) hpq
    bI bJ (by push_cast at hFlo; unfold pgGlo at hFlo; exact hFlo)
    (by unfold pgGup at hFup; exact hFup) hl3lo hl3up hrlR hruR
  have hloR := (Rat.cast_le (K := ℝ)).2 hlo
  have hupR := (Rat.cast_le (K := ℝ)).2 hup
  push_cast [Rat.cast_min, Rat.cast_max] at hloR hupR
  have hsub := pgG_sub (p : ℝ) ((p : ℝ) + 1 / 100)
  have e1 : (2 + ((200 + j : ℕ) : ℝ) / 100) = (p : ℝ) := by rw [hpR]; push_cast; ring
  have e2 : (2 + ((200 + j + 1 : ℕ) : ℝ) / 100) = (p : ℝ) + 1 / 100 := by
    rw [hpR]; push_cast; ring
  have e3 : 201 + j = 200 + j + 1 := by omega
  unfold G2Step
  rw [e1, e2, ← e3]
  have e4 : ((p : ℝ) + 1 / 100 - p) = 1 / 100 := by ring
  constructor <;> nlinarith [hc.1, hc.2]

theorem g2_step {k : ℕ} (hk : k < 400) : G2Step k := by
  rcases lt_or_ge k 200 with h | h
  · exact g2_stepA h
  · obtain ⟨j, rfl⟩ : ∃ j, k = 200 + j := ⟨k - 200, by omega⟩
    exact g2_stepB (by omega)

theorem g2_tele {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ 400) :
    ((g2lo k : ℝ) - g2lo j ≤ pgG (2 + (k : ℝ) / 100) - pgG (2 + (j : ℝ) / 100)) ∧
      (pgG (2 + (k : ℝ) / 100) - pgG (2 + (j : ℝ) / 100) ≤ (g2up k : ℝ) - g2up j) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h := g2_step (k := n) (by omega)
    have ih' := ih (by omega)
    unfold G2Step at h
    constructor <;> linarith [h.1, h.2, ih'.1, ih'.2]

/-! ## Evaluation of `Γ(u) − Γ(v)` at rational points of `[2,6]` -/

def g2idx (s : ℚ) : ℕ := min 399 (⌊(s - 2) * 100⌋).toNat

def g2dLo (u v : ℚ) : ℚ :=
  (u - g2nd (g2idx u)) * tabFLo (g2idx u) + (g2lo (g2idx u) - g2lo (g2idx v)) -
    (v - g2nd (g2idx v)) * tabFUp (g2idx v + 1)

def g2dUp (u v : ℚ) : ℚ :=
  (u - g2nd (g2idx u)) * tabFUp (g2idx u + 1) + (g2up (g2idx u) - g2up (g2idx v)) -
    (v - g2nd (g2idx v)) * tabFLo (g2idx v)

theorem g2idx_spec {s : ℚ} (h2 : 2 ≤ s) (h6 : s ≤ 6) :
    g2idx s ≤ 399 ∧ g2nd (g2idx s) ≤ s ∧ s ≤ g2nd (g2idx s + 1) := by
  have hpos : 0 ≤ ⌊(s - 2) * 100⌋ := Int.floor_nonneg.2 (by nlinarith)
  set m := ⌊(s - 2) * 100⌋ with hm
  have hf1 := Int.floor_le ((s - 2) * 100)
  have hf2 := Int.lt_floor_add_one ((s - 2) * 100)
  rw [← hm] at hf1 hf2
  have hmN : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hpos
  refine ⟨min_le_left _ _, ?_, ?_⟩
  · have hk : g2idx s ≤ m.toNat := min_le_right _ _
    have hkQ : ((g2idx s : ℕ) : ℚ) ≤ m.toNat := by exact_mod_cast hk
    unfold g2nd; rw [hmN] at hkQ; linarith
  · unfold g2idx g2nd
    rcases le_total m.toNat 399 with h | h
    · rw [min_eq_right h]; push_cast; rw [hmN]; linarith
    · rw [min_eq_left h]; push_cast; linarith

theorem g2idx_mono {u v : ℚ} (h : v ≤ u) : g2idx v ≤ g2idx u := by
  unfold g2idx
  exact min_le_min le_rfl (Int.toNat_le_toNat (Int.floor_mono (by linarith)))

theorem g2_point {s : ℚ} (h2 : 2 ≤ s) (h6 : s ≤ 6) :
    pgG (2 + ((g2idx s : ℕ) : ℝ) / 100) + ((s : ℝ) - g2nd (g2idx s)) * tabFLo (g2idx s) ≤ pgG s ∧
      pgG s ≤ pgG (2 + ((g2idx s : ℕ) : ℝ) / 100) +
        ((s : ℝ) - g2nd (g2idx s)) * tabFUp (g2idx s + 1) := by
  obtain ⟨hk, hn, hm⟩ := g2idx_spec h2 h6
  have hnR : ((g2nd (g2idx s) : ℚ) : ℝ) ≤ s := by exact_mod_cast hn
  have hmR : (s : ℝ) ≤ ((g2nd (g2idx s + 1) : ℚ) : ℝ) := by exact_mod_cast hm
  rw [g2nd_cast] at hnR hmR
  have hP := pgG_point_bounds hnR hmR
  have fl := (tabF_sound (k := g2idx s) (by omega)).1
  have fu := (tabF_sound (k := g2idx s + 1) (by omega)).2
  rw [g2nd_cast]
  have hd : (0 : ℝ) ≤ s - (2 + ((g2idx s : ℕ) : ℝ) / 100) := by linarith
  have m1 := mul_le_mul_of_nonneg_left fl hd
  have m2 := mul_le_mul_of_nonneg_left fu hd
  constructor <;> linarith [hP.1, hP.2]

theorem g2dLo_le {u v : ℚ} (hv : 2 ≤ v) (hvu : v ≤ u) (hu : u ≤ 6) :
    (g2dLo u v : ℝ) ≤ pgG u - pgG v := by
  have pu := g2_point (by linarith) hu
  have pv := g2_point hv (by linarith)
  have hk := g2idx_mono hvu
  have ht := g2_tele hk (by have := (g2idx_spec (by linarith) hu).1; omega)
  unfold g2dLo; push_cast
  linarith [pu.1, pv.2, ht.1]

theorem le_g2dUp {u v : ℚ} (hv : 2 ≤ v) (hvu : v ≤ u) (hu : u ≤ 6) :
    pgG u - pgG v ≤ (g2dUp u v : ℝ) := by
  have pu := g2_point (by linarith) hu
  have pv := g2_point hv (by linarith)
  have hk := g2idx_mono hvu
  have ht := g2_tele hk (by have := (g2idx_spec (by linarith) hu).1; omega)
  unfold g2dUp; push_cast
  linarith [pu.2, pv.1, ht.2]

end Goldbach1745928.V7.Weight
