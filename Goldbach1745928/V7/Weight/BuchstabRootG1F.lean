import Goldbach1745928.V7.Weight.BuchstabTabF7

/-!
# Affine bounds for `𝓕` on short intervals `[p,q] ⊂ [2,7]` (eunha2, root gain `g₁`)

`H(s) = s𝓕(s) = 1 + G(s-1)` is convex on `[2,∞)` (`G' = 𝒻` nondecreasing). Lower bound: the
tangent of `H` at the table node nearest to `(p+q)/2`; upper bound: the chord of `H` through
table nodes around `[p,q]`. Then `𝓕(s) = H(s)/s` with the tangent / chord of `1/s`.
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral

/-! ## `G` and `H` on `[1,∞)` -/

theorem g1_profileLower_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    profileLower x ≤ profileLower y := by
  have := pL_mono hxy
  rwa [pL_eq hx, pL_eq (by linarith)] at this

theorem g1_pgG_tangent {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    pgG x + (y - x) * profileLower x ≤ pgG y := by
  rcases le_total x y with h | h
  · rw [pgG_add (x := x) (y := y) (by linarith) (by linarith)]
    have := intervalIntegral.integral_mono_on (f := fun _ => profileLower x) h
      intervalIntegrable_const (cert_intervalIntegrable_profileLower (by linarith) (by linarith))
      (fun t ht => g1_profileLower_mono hx ht.1)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · rw [pgG_add (x := y) (y := x) (by linarith) (by linarith)]
    have := intervalIntegral.integral_mono_on (g := fun _ => profileLower x) h
      (cert_intervalIntegrable_profileLower (by linarith) (by linarith)) intervalIntegrable_const
      (fun t ht => g1_profileLower_mono (by linarith [ht.1]) ht.2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

theorem g1_pgG_chord {x s y : ℝ} (hx : 1 ≤ x) (hxs : x ≤ s) (hsy : s ≤ y) :
    (pgG s - pgG x) * (y - x) ≤ (pgG y - pgG x) * (s - x) := by
  have hA := pgG_add (x := x) (y := s) (by linarith) (by linarith)
  have hB := pgG_add (x := s) (y := y) (by linarith) (by linarith)
  have iA := intervalIntegral.integral_mono_on (g := fun _ => profileLower s) hxs
    (cert_intervalIntegrable_profileLower (by linarith) (by linarith)) intervalIntegrable_const
    (fun t ht => g1_profileLower_mono (by linarith [ht.1]) ht.2)
  have iB := intervalIntegral.integral_mono_on (f := fun _ => profileLower s) hsy
    intervalIntegrable_const (cert_intervalIntegrable_profileLower (by linarith) (by linarith))
    (fun t ht => g1_profileLower_mono (by linarith) ht.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at iA iB
  set A := ∫ t in x..s, profileLower t
  set B := ∫ t in s..y, profileLower t
  have h1 : A * (y - s) ≤ (s - x) * profileLower s * (y - s) :=
    mul_le_mul_of_nonneg_right iA (by linarith)
  have h2 : (s - x) * ((y - s) * profileLower s) ≤ (s - x) * B :=
    mul_le_mul_of_nonneg_left iB (by linarith)
  have e1 : pgG s - pgG x = A := by linarith
  have e2 : pgG y - pgG x = A + B := by linarith
  rw [e1, e2]
  nlinarith

theorem g1_pgG_le_two {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : pgG x = 0 := by
  have h := pgG_add (x := x) (y := 2) (by linarith) (by norm_num)
  have e0 : pgG 2 = 0 := by simp [pgG]
  have e : ∫ t in x..2, profileLower t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => by
      rw [uIcc_of_le h2] at ht
      exact cert_profileLower_of_le_two ht.2)]
    simp
  linarith

theorem g1_certH_eq {s : ℝ} (h2 : 2 ≤ s) : certH s = 1 + pgG (s - 1) := by
  rcases le_total s 3 with h3 | h3
  · rw [cert_certH_of_le_three (by linarith) h3, g1_pgG_le_two (by linarith) (by linarith)]
    ring
  · exact tabF7_certH_eq h3

theorem g1_certH_tangent {c s : ℝ} (hc : 2 ≤ c) (hs : 2 ≤ s) :
    certH c + (s - c) * profileLower (c - 1) ≤ certH s := by
  rw [g1_certH_eq hc, g1_certH_eq hs]
  have := g1_pgG_tangent (x := c - 1) (y := s - 1) (by linarith) (by linarith)
  have e : s - 1 - (c - 1) = s - c := by ring
  rw [e] at this
  linarith

theorem g1_certH_chord {a s b Ua Ub : ℝ} (ha : 2 ≤ a) (hab : a < b) (has : a ≤ s) (hsb : s ≤ b)
    (hUa : certH a ≤ Ua) (hUb : certH b ≤ Ub) :
    certH s ≤ Ua - a * ((Ub - Ua) / (b - a)) + (Ub - Ua) / (b - a) * s := by
  have hba : 0 < b - a := by linarith
  have hc := g1_pgG_chord (x := a - 1) (s := s - 1) (y := b - 1) (by linarith) (by linarith)
    (by linarith)
  rw [g1_certH_eq ha, g1_certH_eq (by linarith : 2 ≤ s), g1_certH_eq (by linarith : 2 ≤ b)] at *
  have e : Ua - a * ((Ub - Ua) / (b - a)) + (Ub - Ua) / (b - a) * s =
      (Ua * (b - s) + Ub * (s - a)) / (b - a) := by field_simp; ring
  rw [e, le_div_iff₀ hba]
  have e2 : b - 1 - (a - 1) = b - a := by ring
  have e3 : s - 1 - (a - 1) = s - a := by ring
  rw [e2, e3] at hc
  nlinarith [mul_le_mul_of_nonneg_right hUa (by linarith : (0:ℝ) ≤ b - s),
    mul_le_mul_of_nonneg_right hUb (by linarith : (0:ℝ) ≤ s - a)]

/-! ## `1/s` -/

theorem g1_inv_tangent {m s : ℝ} (hm : 0 < m) (hs : 0 < s) : 2 / m - s / m ^ 2 ≤ 1 / s := by
  rw [show 2 / m - s / m ^ 2 = (2 * m - s) / m ^ 2 by field_simp]
  rw [div_le_div_iff₀ (pow_pos hm 2) hs]
  nlinarith [sq_nonneg (s - m)]

theorem g1_inv_chord {p s q : ℝ} (hp : 0 < p) (hps : p ≤ s) (hsq : s ≤ q) :
    1 / s ≤ (p + q) / (p * q) - s / (p * q) := by
  have hs : 0 < s := by linarith
  rw [show (p + q) / (p * q) - s / (p * q) = (p + q - s) / (p * q) by field_simp]
  rw [div_le_div_iff₀ hs (mul_pos hp (by linarith))]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ s - p) (by linarith : (0:ℝ) ≤ q - s)]

/-! ## Rational bounds for `H` -/

def g1HLc (p q : ℚ) : ℕ := min 400 (⌊((p + q) / 2 - 3) * 100 + 1 / 2⌋.toNat)

def g1HL0 (p q : ℚ) : ℚ :=
  tabF7Lo (g1HLc p q) - tabF7Node (g1HLc p q) * tabFLo (g1HLc p q) -
    max 0 (tabF7Node (g1HLc p q) - p) * (tabFUp (g1HLc p q) - tabFLo (g1HLc p q))

def g1HL1 (p q : ℚ) : ℚ := tabFLo (g1HLc p q)

theorem g1_node_cast (m : ℕ) : ((tabF7Node m : ℚ) : ℝ) = 3 + (m : ℝ) / 100 := by
  unfold tabF7Node; push_cast; ring

theorem g1HL_sound {p q : ℚ} {s : ℝ} (hp : (2 : ℝ) ≤ p) (hps : (p : ℝ) ≤ s) :
    (g1HL0 p q : ℝ) + g1HL1 p q * s ≤ certH s := by
  have hc : g1HLc p q ≤ 400 := min_le_left _ _
  set c := g1HLc p q
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨fl, fu⟩ := tabF_sound hc
  obtain ⟨hl, -⟩ := tabF7_sound hc
  rw [g1_node_cast] at hl
  have ht := g1_certH_tangent (c := 3 + (c : ℝ) / 100) (s := s) (by linarith) (by linarith)
  have e : (3 : ℝ) + (c : ℝ) / 100 - 1 = 2 + (c : ℝ) / 100 := by ring
  rw [e] at ht
  unfold g1HL0 g1HL1
  push_cast
  rw [g1_node_cast]
  set n : ℝ := 3 + (c : ℝ) / 100
  set P := profileLower (2 + (c : ℝ) / 100)
  have hg : (0 : ℝ) ≤ (tabFUp c : ℝ) - tabFLo c := by linarith
  have hmx : (0 : ℝ) ≤ max 0 (n - p) := le_max_left _ _
  have hmx2 : n - p ≤ max 0 (n - p) := le_max_right _ _
  have key : (s - n) * (tabFLo c : ℝ) - max 0 (n - p) * ((tabFUp c : ℝ) - tabFLo c) ≤
      (s - n) * P := by
    rcases le_total n s with h | h
    · nlinarith [mul_le_mul_of_nonneg_left fl (by linarith : (0:ℝ) ≤ s - n), mul_nonneg hmx hg]
    · have h1 : (s - n) * P ≥ (s - n) * (tabFUp c : ℝ) :=
        mul_le_mul_of_nonpos_left fu (by linarith)
      have h2 : (n - s) * ((tabFUp c : ℝ) - tabFLo c) ≤ max 0 (n - p) * ((tabFUp c : ℝ) - tabFLo c) :=
        mul_le_mul_of_nonneg_right (by linarith) hg
      nlinarith
  linarith

def g1HUM (q : ℚ) : ℕ := ⌈(q - 3) * 100⌉.toNat
def g1HUm (p : ℚ) : ℕ := min 399 ⌊(p - 3) * 100⌋.toNat
def g1HUMM (p q : ℚ) : ℕ := if p < 3 then g1HUM q else max (g1HUM q) (g1HUm p + 1)
def g1HUa (p : ℚ) : ℚ := if p < 3 then p else tabF7Node (g1HUm p)
def g1HUua (p : ℚ) : ℚ := if p < 3 then 1 else tabF7Up (g1HUm p)
def g1HUsl (p q : ℚ) : ℚ :=
  (tabF7Up (g1HUMM p q) - g1HUua p) / (tabF7Node (g1HUMM p q) - g1HUa p)
def g1HU0 (p q : ℚ) : ℚ := if q ≤ 3 then 1 else g1HUua p - g1HUa p * g1HUsl p q
def g1HU1 (p q : ℚ) : ℚ := if q ≤ 3 then 0 else g1HUsl p q
def g1HUok (p q : ℚ) : Prop :=
  q ≤ 3 ∨ (g1HUMM p q ≤ 400 ∧ g1HUa p ≤ p ∧ q ≤ tabF7Node (g1HUMM p q) ∧
    g1HUa p < tabF7Node (g1HUMM p q))

instance (p q : ℚ) : Decidable (g1HUok p q) := by unfold g1HUok; infer_instance

theorem g1HU_sound {p q : ℚ} {s : ℝ} (hp : (2 : ℝ) ≤ p) (hps : (p : ℝ) ≤ s) (hsq : s ≤ q)
    (hok : g1HUok p q) : certH s ≤ (g1HU0 p q : ℝ) + g1HU1 p q * s := by
  unfold g1HU0 g1HU1
  by_cases hq : q ≤ 3
  · rw [if_pos hq, if_pos hq]
    have hqR : (q : ℝ) ≤ 3 := by exact_mod_cast hq
    rw [cert_certH_of_le_three (by linarith) (by linarith)]
    push_cast; linarith
  rw [if_neg hq, if_neg hq]
  obtain ⟨hM, ha, hb, hab⟩ := hok.resolve_left hq
  have haR : (g1HUa p : ℝ) ≤ p := by exact_mod_cast ha
  have hbR : (q : ℝ) ≤ tabF7Node (g1HUMM p q) := by exact_mod_cast hb
  have habR : (g1HUa p : ℝ) < tabF7Node (g1HUMM p q) := by exact_mod_cast hab
  have hUb := (tabF7_sound hM).2
  have hUa : certH (g1HUa p) ≤ g1HUua p ∧ (2 : ℝ) ≤ g1HUa p := by
    unfold g1HUa g1HUua
    by_cases h3 : p < 3
    · rw [if_pos h3, if_pos h3]
      have h3R : (p : ℝ) < 3 := by exact_mod_cast h3
      rw [cert_certH_of_le_three (by linarith) h3R.le]; push_cast
      exact ⟨le_rfl, hp⟩
    · rw [if_neg h3, if_neg h3]
      have hm : g1HUm p ≤ 400 := (min_le_left _ _).trans (by norm_num)
      refine ⟨(tabF7_sound hm).2, ?_⟩
      rw [g1_node_cast]; have := Nat.cast_nonneg (α := ℝ) (g1HUm p); linarith
  have := g1_certH_chord hUa.2 habR (haR.trans hps) (hsq.trans hbR) hUa.1 hUb
  unfold g1HUsl
  push_cast
  exact this

/-! ## Rational bounds for `𝓕 = H/s` -/

def g1FL0 (p q : ℚ) : ℚ :=
  if 0 ≤ g1HL0 p q then g1HL1 p q + g1HL0 p q * 2 / ((p + q) / 2)
  else g1HL1 p q + g1HL0 p q * (p + q) / (p * q)
def g1FL1 (p q : ℚ) : ℚ :=
  if 0 ≤ g1HL0 p q then -g1HL0 p q / ((p + q) / 2) ^ 2 else -g1HL0 p q / (p * q)
def g1FU0 (p q : ℚ) : ℚ :=
  if 0 ≤ g1HU0 p q then g1HU1 p q + g1HU0 p q * (p + q) / (p * q)
  else g1HU1 p q + g1HU0 p q * 2 / ((p + q) / 2)
def g1FU1 (p q : ℚ) : ℚ :=
  if 0 ≤ g1HU0 p q then -g1HU0 p q / (p * q) else -g1HU0 p q / ((p + q) / 2) ^ 2

theorem g1_pU_eq {s : ℝ} (hs : 1 ≤ s) : pU s = certH s / s := by
  rw [pU_eq hs]; unfold certH; field_simp

theorem g1FL_sound {p q : ℚ} {s : ℝ} (hp : (2 : ℝ) ≤ p) (hps : (p : ℝ) ≤ s) (hsq : s ≤ q) :
    (g1FL0 p q : ℝ) + g1FL1 p q * s ≤ pU s := by
  have hs0 : 0 < s := by linarith
  have hH := g1HL_sound (q := q) hp hps
  rw [g1_pU_eq (by linarith)]
  have hdiv : ((g1HL0 p q : ℝ) + g1HL1 p q * s) / s ≤ certH s / s :=
    div_le_div_of_nonneg_right hH hs0.le
  have e : ((g1HL0 p q : ℝ) + g1HL1 p q * s) / s = g1HL1 p q + g1HL0 p q * (1 / s) := by
    field_simp; ring
  rw [e] at hdiv
  unfold g1FL0 g1FL1
  by_cases h0 : 0 ≤ g1HL0 p q
  · rw [if_pos h0, if_pos h0]
    have h0R : (0 : ℝ) ≤ g1HL0 p q := by exact_mod_cast h0
    have hm : (0 : ℝ) < ((p : ℝ) + q) / 2 := by linarith
    have := mul_le_mul_of_nonneg_left (g1_inv_tangent hm hs0) h0R
    push_cast
    have e2 : (g1HL1 p q : ℝ) + g1HL0 p q * 2 / ((p + q) / 2) +
        -(g1HL0 p q : ℝ) / ((p + q) / 2) ^ 2 * s =
        g1HL1 p q + g1HL0 p q * (2 / ((p + q) / 2) - s / ((p + q) / 2) ^ 2) := by ring
    rw [e2]; linarith
  · rw [if_neg h0, if_neg h0]
    have h0R : (g1HL0 p q : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.1 h0))
    have := mul_le_mul_of_nonpos_left (g1_inv_chord (by linarith) hps hsq) h0R
    push_cast
    have e2 : (g1HL1 p q : ℝ) + g1HL0 p q * (p + q) / (p * q) + -(g1HL0 p q : ℝ) / (p * q) * s =
        g1HL1 p q + g1HL0 p q * ((p + q) / (p * q) - s / (p * q)) := by ring
    rw [e2]; linarith

theorem g1FU_sound {p q : ℚ} {s : ℝ} (hp : (2 : ℝ) ≤ p) (hps : (p : ℝ) ≤ s) (hsq : s ≤ q)
    (hok : g1HUok p q) : pU s ≤ (g1FU0 p q : ℝ) + g1FU1 p q * s := by
  have hs0 : 0 < s := by linarith
  have hH := g1HU_sound hp hps hsq hok
  rw [g1_pU_eq (by linarith)]
  have hdiv : certH s / s ≤ ((g1HU0 p q : ℝ) + g1HU1 p q * s) / s :=
    div_le_div_of_nonneg_right hH hs0.le
  have e : ((g1HU0 p q : ℝ) + g1HU1 p q * s) / s = g1HU1 p q + g1HU0 p q * (1 / s) := by
    field_simp; ring
  rw [e] at hdiv
  unfold g1FU0 g1FU1
  by_cases h0 : 0 ≤ g1HU0 p q
  · rw [if_pos h0, if_pos h0]
    have h0R : (0 : ℝ) ≤ g1HU0 p q := by exact_mod_cast h0
    have := mul_le_mul_of_nonneg_left (g1_inv_chord (by linarith) hps hsq) h0R
    push_cast
    have e2 : (g1HU1 p q : ℝ) + g1HU0 p q * (p + q) / (p * q) + -(g1HU0 p q : ℝ) / (p * q) * s =
        g1HU1 p q + g1HU0 p q * ((p + q) / (p * q) - s / (p * q)) := by ring
    rw [e2]; linarith
  · rw [if_neg h0, if_neg h0]
    have h0R : (g1HU0 p q : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.1 h0))
    have hm : (0 : ℝ) < ((p : ℝ) + q) / 2 := by linarith
    have := mul_le_mul_of_nonpos_left (g1_inv_tangent hm hs0) h0R
    push_cast
    have e2 : (g1HU1 p q : ℝ) + g1HU0 p q * 2 / ((p + q) / 2) +
        -(g1HU0 p q : ℝ) / ((p + q) / 2) ^ 2 * s =
        g1HU1 p q + g1HU0 p q * (2 / ((p + q) / 2) - s / ((p + q) / 2) ^ 2) := by ring
    rw [e2]; linarith

end Goldbach1745928.V7.Weight
