import Goldbach1745928.V7.Weight.BuchstabTabF7Data

/-!
# The `H`-table `H(s) = s 𝓕(s)` on `[3,7]` (eunha2, root gain `g₁`)

`tabF7Lo m ≤ H(3 + m/100) ≤ tabF7Up m` for `m ≤ 400`. On `[3,5]` this is the `G`-table
(`H(s) = 1 + G(s-1)`); on `[5,7]` the increments `∫_a^{a+1/100} 𝒻` (`a ∈ [4,6)`) are bounded
through `J(x) = x 𝒻(x)`, `J' = 𝓕(x-1)` (decreasing), times the tangent / chord of `1/x`.
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral

def tabF7Node (m : ℕ) : ℚ := 3 + (m : ℚ) / 100

def tabF7Lo (m : ℕ) : ℚ := if m ≤ 200 then 1 + pgGlo m else tabF7LoData.getD (m - 201) 0
def tabF7Up (m : ℕ) : ℚ := if m ≤ 200 then 1 + pgGup m else tabF7UpData.getD (m - 201) 0

def tabF7Fl (j : ℕ) : ℚ := (1 + pgGlo j) / (3 + (j : ℚ) / 100)
def tabF7Fu (j : ℕ) : ℚ := (1 + pgGup j) / (3 + (j : ℚ) / 100)

/-- Lower bound of `∫_a^{a+1/100} 𝒻` from `J(x) ≥ Jl + (x-a) Fl` and the tangent of `1/x`. -/
def tabF7IncLoK {K : Type*} [Field K] (a Jl Fl : K) : K :=
  certCubicInt (Jl - a * Fl) Fl (2 / (a + 1 / 200)) (-1 / (a + 1 / 200) ^ 2) 1 0 a (a + 1 / 100)

/-- Upper bound of `∫_a^{a+1/100} 𝒻` from `J(x) ≤ Ju + (x-a) Fu` and the chord of `1/x`. -/
def tabF7IncUpK {K : Type*} [Field K] (a Ju Fu : K) : K :=
  certCubicInt (Ju - a * Fu) Fu ((a + (a + 1 / 100)) / (a * (a + 1 / 100)))
    (-1 / (a * (a + 1 / 100))) 1 0 a (a + 1 / 100)

def tabF7IncLo (k : ℕ) : ℚ :=
  tabF7IncLoK (2 + (k : ℚ) / 100) ((2 + (k : ℚ) / 100) * tabFLo k) (tabF7Fl (k + 1 - 200))

def tabF7IncUp (k : ℕ) : ℚ :=
  tabF7IncUpK (2 + (k : ℚ) / 100) ((2 + (k : ℚ) / 100) * tabFUp k) (tabF7Fu (k - 200))

set_option maxHeartbeats 0 in
theorem tabF7_check : (List.range 200).all (fun i =>
    decide (tabF7Lo (201 + i) ≤ tabF7Lo (200 + i) + tabF7IncLo (200 + i) ∧
      tabF7Up (200 + i) + tabF7IncUp (200 + i) ≤ tabF7Up (201 + i))) = true := by
  decide +kernel

/-! ## Soundness -/

theorem tabF7_certH_eq {s : ℝ} (h3 : 3 ≤ s) : certH s = 1 + pgG (s - 1) := by
  open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne in
  have h := jr1965F_integral_recurrence (by norm_num : (2:ℝ) ≤ 3) h3
  open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne in
  rw [jr1965F_eq_of_le_three le_rfl] at h
  open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne in
  have hsub := intervalIntegral.integral_comp_sub_right (fun t : ℝ => jr1965f t) (a := 3) (b := s) 1
  rw [hsub] at h
  norm_num at h
  unfold certH profileUpper pgG
  unfold profileLower
  rw [intervalIntegral.integral_div, ← mul_div_assoc, h, add_div]
  congr 1
  field_simp

theorem tabF7_J_diff {a x : ℝ} (ha : 4 ≤ a) (hax : a ≤ x) :
    x * profileLower x = a * profileLower a + ∫ u in (a - 1)..(x - 1), profileUpper u := by
  rw [tab_f_recurrence (by linarith), tab_f_recurrence ha, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals
      (tab_intervalIntegrable_profileUpper (by norm_num) (by linarith))
      (tab_intervalIntegrable_profileUpper (by linarith) (by linarith))]

theorem tabF7_inc_lo {a Jl Fl : ℝ} (ha : 4 ≤ a) (hJ : Jl ≤ a * profileLower a)
    (hF : Fl ≤ profileUpper (a + 1 / 100 - 1)) :
    tabF7IncLoK a Jl Fl ≤ ∫ x in a..(a + 1 / 100), profileLower x := by
  unfold tabF7IncLoK
  rw [← certCubicInt_eq]
  have hab : a ≤ a + 1 / 100 := by linarith
  apply intervalIntegral.integral_mono_on hab (by apply Continuous.intervalIntegrable; fun_prop)
    (cert_intervalIntegrable_profileLower (by linarith) (by linarith))
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  have hx0 : 0 < x := by linarith
  have hJx := tabF7_J_diff ha hx1
  have hI : (x - a) * profileUpper (a + 1 / 100 - 1) ≤ ∫ u in (a - 1)..(x - 1), profileUpper u := by
    have := intervalIntegral.integral_mono_on (f := fun _ => profileUpper (a + 1 / 100 - 1))
      (by linarith : a - 1 ≤ x - 1) intervalIntegrable_const
      (tab_intervalIntegrable_profileUpper (by linarith) (by linarith))
      (fun u hu => by
        have h1 : 1 ≤ u := by linarith [hu.1]
        have := pU_anti (show u ≤ a + 1 / 100 - 1 by linarith [hu.2])
        rwa [pU_eq h1, pU_eq (by linarith)] at this)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hX : Jl - a * Fl + Fl * x ≤ x * profileLower x := by
    have : (x - a) * Fl ≤ (x - a) * profileUpper (a + 1 / 100 - 1) :=
      mul_le_mul_of_nonneg_left hF (by linarith)
    nlinarith
  have hT0 : 0 ≤ 2 / (a + 1 / 200) + -1 / (a + 1 / 200) ^ 2 * x := by
    have hm : 0 < a + 1 / 200 := by linarith
    rw [show 2 / (a + 1 / 200) + -1 / (a + 1 / 200) ^ 2 * x =
      (2 * (a + 1 / 200) - x) / (a + 1 / 200) ^ 2 by field_simp; ring]
    apply div_nonneg (by linarith) (by positivity)
  have hT1 : 2 / (a + 1 / 200) + -1 / (a + 1 / 200) ^ 2 * x ≤ 1 / x := by
    have hm : 0 < a + 1 / 200 := by linarith
    rw [show 2 / (a + 1 / 200) + -1 / (a + 1 / 200) ^ 2 * x =
      (2 * (a + 1 / 200) - x) / (a + 1 / 200) ^ 2 by field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) hx0]
    nlinarith [sq_nonneg (x - (a + 1 / 200))]
  have hpL : profileLower x = x * profileLower x * (1 / x) := by field_simp
  have hpL0 : 0 ≤ profileLower x := cert_profileLower_nonneg hx0
  simp only [zero_mul, add_zero, mul_one]
  rcases le_total (Jl - a * Fl + Fl * x) 0 with hn | hp
  · have := mul_nonpos_of_nonpos_of_nonneg hn hT0
    linarith
  · rw [hpL]
    calc (Jl - a * Fl + Fl * x) * (2 / (a + 1 / 200) + -1 / (a + 1 / 200) ^ 2 * x)
        ≤ x * profileLower x * (2 / (a + 1 / 200) + -1 / (a + 1 / 200) ^ 2 * x) :=
          mul_le_mul_of_nonneg_right hX hT0
      _ ≤ x * profileLower x * (1 / x) :=
          mul_le_mul_of_nonneg_left hT1 (by positivity)

theorem tabF7_inc_up {a Ju Fu : ℝ} (ha : 4 ≤ a) (hJ : a * profileLower a ≤ Ju)
    (hF : profileUpper (a - 1) ≤ Fu) :
    (∫ x in a..(a + 1 / 100), profileLower x) ≤ tabF7IncUpK a Ju Fu := by
  unfold tabF7IncUpK
  rw [← certCubicInt_eq]
  have hab : a ≤ a + 1 / 100 := by linarith
  apply intervalIntegral.integral_mono_on hab
    (cert_intervalIntegrable_profileLower (by linarith) (by linarith))
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  have hx0 : 0 < x := by linarith
  have hJx := tabF7_J_diff ha hx1
  have hI : (∫ u in (a - 1)..(x - 1), profileUpper u) ≤ (x - a) * profileUpper (a - 1) := by
    have := intervalIntegral.integral_mono_on (g := fun _ => profileUpper (a - 1))
      (by linarith : a - 1 ≤ x - 1)
      (tab_intervalIntegrable_profileUpper (by linarith) (by linarith)) intervalIntegrable_const
      (fun u hu => by
        have h1 : 1 ≤ u := by linarith [hu.1]
        have := pU_anti (show a - 1 ≤ u by linarith [hu.1])
        rwa [pU_eq h1, pU_eq (by linarith)] at this)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hY : x * profileLower x ≤ Ju - a * Fu + Fu * x := by
    have : (x - a) * profileUpper (a - 1) ≤ (x - a) * Fu :=
      mul_le_mul_of_nonneg_left hF (by linarith)
    nlinarith
  have hpL0 : 0 ≤ profileLower x := cert_profileLower_nonneg hx0
  have hJ0 : 0 ≤ x * profileLower x := by positivity
  have hC : 1 / x ≤ (a + (a + 1 / 100)) / (a * (a + 1 / 100)) + -1 / (a * (a + 1 / 100)) * x := by
    have hp : 0 < a * (a + 1 / 100) := by positivity
    rw [show (a + (a + 1 / 100)) / (a * (a + 1 / 100)) + -1 / (a * (a + 1 / 100)) * x =
      (a + (a + 1 / 100) - x) / (a * (a + 1 / 100)) by field_simp; ring]
    rw [div_le_div_iff₀ hx0 hp]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - a) (by linarith : (0:ℝ) ≤ a + 1 / 100 - x)]
  have hpL : profileLower x = x * profileLower x * (1 / x) := by field_simp
  simp only [zero_mul, add_zero, mul_one]
  rw [hpL]
  calc x * profileLower x * (1 / x) ≤ (Ju - a * Fu + Fu * x) * (1 / x) :=
        mul_le_mul_of_nonneg_right hY (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hC (by linarith)

theorem tabF7IncLoK_cast (a Jl Fl : ℚ) :
    ((tabF7IncLoK a Jl Fl : ℚ) : ℝ) = tabF7IncLoK (a : ℝ) Jl Fl := by
  unfold tabF7IncLoK; rw [certCubicInt_cast]; push_cast; rfl

theorem tabF7IncUpK_cast (a Ju Fu : ℚ) :
    ((tabF7IncUpK a Ju Fu : ℚ) : ℝ) = tabF7IncUpK (a : ℝ) Ju Fu := by
  unfold tabF7IncUpK; rw [certCubicInt_cast]; push_cast; rfl

theorem pgG_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    pgG y = pgG x + ∫ t in x..y, profileLower t := by
  unfold pgG
  rw [intervalIntegral.integral_add_adjacent_intervals
    (cert_intervalIntegrable_profileLower (by norm_num) hx)
    (cert_intervalIntegrable_profileLower hx hy)]

theorem tabF7_step {i : ℕ} (hi : i < 200) :
    tabF7Lo (201 + i) ≤ tabF7Lo (200 + i) + tabF7IncLo (200 + i) ∧
      tabF7Up (200 + i) + tabF7IncUp (200 + i) ≤ tabF7Up (201 + i) := by
  have := (List.all_eq_true.1 tabF7_check) i (List.mem_range.2 hi)
  simpa using this

theorem tabF7_sound_aux_f {k : ℕ} (hk : k ≤ 400) :
    (tabFLo k : ℝ) ≤ profileLower (2 + (k : ℝ) / 100) ∧
      profileLower (2 + (k : ℝ) / 100) ≤ tabFUp k := tabF_sound hk

theorem tabF7_inc {i : ℕ} (hi : i < 200) :
    (tabF7IncLo (200 + i) : ℝ) ≤
        ∫ x in (2 + ((200 + i : ℕ) : ℝ) / 100)..(2 + ((200 + i : ℕ) : ℝ) / 100 + 1 / 100),
          profileLower x ∧
      (∫ x in (2 + ((200 + i : ℕ) : ℝ) / 100)..(2 + ((200 + i : ℕ) : ℝ) / 100 + 1 / 100),
          profileLower x) ≤ tabF7IncUp (200 + i) := by
  have hiR : (i : ℝ) + 1 ≤ 200 := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have ha : (4 : ℝ) ≤ 2 + ((200 + i : ℕ) : ℝ) / 100 := by push_cast; linarith
  have hk : 200 + i ≤ 400 := by omega
  obtain ⟨hfl, hfu⟩ := tabF7_sound_aux_f hk
  constructor
  · unfold tabF7IncLo
    rw [tabF7IncLoK_cast]
    push_cast
    apply tabF7_inc_lo (by linarith)
    · push_cast at hfl
      exact mul_le_mul_of_nonneg_left hfl (by linarith)
    · rw [show 200 + i - 199 = i + 1 by omega]
      unfold tabF7Fl
      have := pU_lower (s := 3 + ((i + 1 : ℕ) : ℝ) / 100) (k := i + 1) (by omega)
        (by push_cast; linarith) (by push_cast; linarith) (Or.inr le_rfl)
      rw [pU_eq (by push_cast; linarith)] at this
      push_cast at this ⊢
      convert this using 2; ring
  · unfold tabF7IncUp
    rw [tabF7IncUpK_cast]
    push_cast
    apply tabF7_inc_up (by linarith)
    · push_cast at hfu
      exact mul_le_mul_of_nonneg_left hfu (by linarith)
    · rw [show 200 + i - 200 = i by omega]
      unfold tabF7Fu
      have := pU_upper (s := 3 + (i : ℝ) / 100) (k := i) (by omega)
        (by linarith) le_rfl
      rw [pU_eq (by linarith)] at this
      push_cast
      convert this using 2; ring

theorem tabF7_sound_le200 {m : ℕ} (hm : m ≤ 200) :
    (tabF7Lo m : ℝ) ≤ certH (tabF7Node m) ∧ certH (tabF7Node m) ≤ tabF7Up m := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold tabF7Lo tabF7Up tabF7Node
  rw [if_pos hm, if_pos hm]
  push_cast
  rw [tabF7_certH_eq (by linarith)]
  have h := pgTab hm
  rw [show (3 : ℝ) + (m : ℝ) / 100 - 1 = 2 + (m : ℝ) / 100 by ring]
  constructor <;> linarith [h.1, h.2]

theorem tabF7_sound_aux : ∀ i : ℕ, i ≤ 200 →
    (tabF7Lo (200 + i) : ℝ) ≤ certH (tabF7Node (200 + i)) ∧
      certH (tabF7Node (200 + i)) ≤ tabF7Up (200 + i)
  | 0, _ => tabF7_sound_le200 le_rfl
  | i + 1, hi => by
    obtain ⟨ihl, ihu⟩ := tabF7_sound_aux i (by omega)
    obtain ⟨sl, su⟩ := tabF7_step (i := i) (by omega)
    obtain ⟨il, iu⟩ := tabF7_inc (i := i) (by omega)
    have slR : (tabF7Lo (201 + i) : ℝ) ≤ tabF7Lo (200 + i) + tabF7IncLo (200 + i) := by
      exact_mod_cast sl
    have suR : (tabF7Up (200 + i) : ℝ) + tabF7IncUp (200 + i) ≤ tabF7Up (201 + i) := by
      exact_mod_cast su
    have hiR : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have e1 : 200 + (i + 1) = 201 + i := by omega
    rw [e1]
    have hn : ((tabF7Node (201 + i) : ℚ) : ℝ) = 3 + ((201 + i : ℕ) : ℝ) / 100 := by
      unfold tabF7Node; push_cast; ring
    have hn' : ((tabF7Node (200 + i) : ℚ) : ℝ) = 3 + ((200 + i : ℕ) : ℝ) / 100 := by
      unfold tabF7Node; push_cast; ring
    rw [hn'] at ihl ihu
    rw [hn]
    rw [tabF7_certH_eq (by push_cast; linarith)] at ihl ihu ⊢
    have hadd := pgG_add (x := 2 + ((200 + i : ℕ) : ℝ) / 100) (y := 3 + ((201 + i : ℕ) : ℝ) / 100 - 1)
      (by push_cast; linarith) (by push_cast; linarith)
    have ey : (3 : ℝ) + ((201 + i : ℕ) : ℝ) / 100 - 1 = 2 + ((200 + i : ℕ) : ℝ) / 100 + 1 / 100 := by
      push_cast; ring
    have ex : (3 : ℝ) + ((200 + i : ℕ) : ℝ) / 100 - 1 = 2 + ((200 + i : ℕ) : ℝ) / 100 := by ring
    rw [ey] at hadd ⊢
    rw [ex] at ihl ihu
    constructor <;> linarith

theorem tabF7_sound {m : ℕ} (hm : m ≤ 400) :
    (tabF7Lo m : ℝ) ≤ certH (tabF7Node m) ∧ certH (tabF7Node m) ≤ tabF7Up m := by
  rcases le_total m 200 with h | h
  · exact tabF7_sound_le200 h
  · obtain ⟨i, rfl⟩ : ∃ i, m = 200 + i := ⟨m - 200, by omega⟩
    exact tabF7_sound_aux i (by omega)

end Goldbach1745928.V7.Weight
