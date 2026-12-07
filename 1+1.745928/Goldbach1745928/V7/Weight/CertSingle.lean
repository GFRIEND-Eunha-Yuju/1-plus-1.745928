import Goldbach1745928.V7.Weight.CertCore

/-!
# Single-mark upper certificates (`S₄`–`S₇`)

On `[a,b)` the cap satisfies `T(u) - u = c - d u`, so the density is
`4 ∫ₐᵇ H(s(u)) / ((c - d u) u) du` with `s(u) = (c - d u)/α`, `H(s) = s 𝓕(s)`.
On each cell `[p,q]`: `H∘s` ≤ chord (convexity of `H` on `[2,5]`), `1/u` and `1/(c-du)` ≤ chords;
the product of three affine bounds is integrated exactly (`certCubicInt`).
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral Finset

/-! ## Mirror definitions

Exact copies of `singleDomain`, `constCut`, `singleCap` of `Terms.lean` (definitionally equal),
so that `Terms.lean` can import the certificates. -/

/-- Copy of `Terms.singleDomain`. -/
def certSingleDomain (a b : ℝ) : Set (Fin 1 → ℝ) := {t | a ≤ t 0 ∧ t 0 < b}

/-- Copy of `Terms.constCut`. -/
def certConstCut {r : ℕ} (c : ℝ) : (Fin r → ℝ) → ℝ := fun _ => c

/-- Copy of `Terms.singleCap`. -/
noncomputable def certSingleCap (u : ℝ) : ℝ :=
  if 2 * u < max (capV1 u) (1 / 2) then max (capV1 u) (1 / 2) else 1 / 2

theorem certSingleCap_low {u : ℝ} (h1 : 25 / 128 ≤ u) (h2 : u < 57 / 224) :
    certSingleCap u - u = 57 / 64 - 5 / 2 * u := by
  have hv : capV1 u = 57 / 64 - 3 * u / 2 := by
    unfold capV1
    rw [min_eq_right]
    rw [le_min_iff]; constructor <;> linarith
  have hm : max (capV1 u) (1 / 2) = 57 / 64 - 3 * u / 2 := by
    rw [hv, max_eq_left]; linarith
  unfold certSingleCap
  rw [hm, if_pos (by linarith)]
  ring

theorem certSingleCap_high {u : ℝ} (h1 : 57 / 224 ≤ u) :
    certSingleCap u - u = 1 / 2 - 1 * u := by
  have hv : capV1 u ≤ 57 / 64 - 3 * u / 2 := min_le_right _ _
  unfold certSingleCap
  rw [if_neg (by rw [not_lt, max_le_iff]; constructor <;> linarith)]
  ring

/-! ## Reduction to an interval integral -/

theorem cert_upperDensity_single (a b c d : ℝ) (hab : a ≤ b)
    (hT : ∀ u ∈ Ico a b, certSingleCap u - u = c - d * u) :
    upperDensity (certSingleDomain a b) (certConstCut (9 / 100)) (fun t => certSingleCap (t 0)) =
      4 * ∫ u in a..b, profileUpper ((c - d * u) / (9 / 100)) / (9 / 100 * u) := by
  unfold upperDensity
  congr 1
  have hD : certSingleDomain a b = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Ico a b := by
    ext t; simp [certSingleDomain, MeasurableEquiv.funUnique]
  rw [hD]
  have key := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _)
    (fun u => profileUpper ((certSingleCap u - u) / (9 / 100)) / (9 / 100 * u)) (Ico a b)
  have hfun : ∀ t : Fin 1 → ℝ,
      profileUpper (residual (certConstCut (9 / 100)) (fun t => certSingleCap (t 0)) t) /
        (certConstCut (9 / 100) t * ∏ i, t i) =
      profileUpper ((certSingleCap (MeasurableEquiv.funUnique (Fin 1) ℝ t) -
        MeasurableEquiv.funUnique (Fin 1) ℝ t) / (9 / 100)) /
        (9 / 100 * MeasurableEquiv.funUnique (Fin 1) ℝ t) := by
    intro t
    simp [residual, certConstCut, MeasurableEquiv.funUnique]
  simp_rw [hfun]
  erw [key]
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ico
  intro u hu
  simp only
  rw [hT u hu]

/-! ## The cell bound -/

theorem cert_single_pointwise {c d p q Hp Hq u : ℝ} (hd : 0 ≤ d) (hp : 0 < p) (hpq : p < q)
    (hwq : 0 < c - d * q) (hsp : (c - d * p) / (9 / 100) ≤ 5)
    (hsq : 2 ≤ (c - d * q) / (9 / 100))
    (hHp : certH ((c - d * p) / (9 / 100)) ≤ Hp) (hHq : certH ((c - d * q) / (9 / 100)) ≤ Hq)
    (hu : u ∈ Icc p q) :
    profileUpper ((c - d * u) / (9 / 100)) / (9 / 100 * u) ≤
      ((Hp * q - Hq * p) / (q - p) + (Hq - Hp) / (q - p) * u) *
        ((p + q) / (p * q) + -1 / (p * q) * u) *
        ((q / (c - d * p) - p / (c - d * q)) / (q - p) +
          (1 / (c - d * q) - 1 / (c - d * p)) / (q - p) * u) := by
  obtain ⟨hu1, hu2⟩ := hu
  have hqp : 0 < q - p := by linarith
  have hu0 : 0 < u := by linarith
  have hwu : 0 < c - d * u := by nlinarith
  have hwp : 0 < c - d * p := by nlinarith
  set s := fun x : ℝ => (c - d * x) / (9 / 100) with hs
  -- convexity chord for H
  have hθ : (q - u) / (q - p) + (u - p) / (q - p) = 1 := by field_simp; ring
  have hsu : s u = (q - u) / (q - p) * s p + (u - p) / (q - p) * s q := by
    simp only [hs]; field_simp; ring
  have hmem : ∀ x ∈ Icc p q, s x ∈ Icc (2:ℝ) 5 := by
    intro x hx
    simp only [hs]
    have h1 : d * x ≤ d * q := mul_le_mul_of_nonneg_left hx.2 hd
    have h2 : d * p ≤ d * x := mul_le_mul_of_nonneg_left hx.1 hd
    constructor
    · exact hsq.trans (div_le_div_of_nonneg_right (by linarith) (by norm_num))
    · exact (div_le_div_of_nonneg_right (by linarith) (by norm_num)).trans hsp
  have hconv := cert_convexOn_certH.2 (hmem p ⟨le_rfl, hpq.le⟩) (hmem q ⟨hpq.le, le_rfl⟩)
    (div_nonneg (by linarith) hqp.le) (div_nonneg (by linarith) hqp.le) hθ
  simp only [smul_eq_mul] at hconv
  rw [← hsu] at hconv
  have hH : certH (s u) ≤ (Hp * q - Hq * p) / (q - p) + (Hq - Hp) / (q - p) * u := by
    have e : (Hp * q - Hq * p) / (q - p) + (Hq - Hp) / (q - p) * u =
        (q - u) / (q - p) * Hp + (u - p) / (q - p) * Hq := by field_simp; ring
    rw [e]
    have h1 : (q - u) / (q - p) * certH (s p) ≤ (q - u) / (q - p) * Hp :=
      mul_le_mul_of_nonneg_left hHp (div_nonneg (by linarith) hqp.le)
    have h2 : (u - p) / (q - p) * certH (s q) ≤ (u - p) / (q - p) * Hq :=
      mul_le_mul_of_nonneg_left hHq (div_nonneg (by linarith) hqp.le)
    linarith
  -- chords of 1/u and 1/(c - d u)
  have hcu : 1 / u ≤ (p + q) / (p * q) + -1 / (p * q) * u := by
    have h := cert_one_div_le_chord (w := u) hp (by linarith : 0 < q) (by nlinarith) hu0
    have : (p + q - u) / (p * q) = (p + q) / (p * q) + -1 / (p * q) * u := by
      field_simp; ring
    linarith
  have hcw : 1 / (c - d * u) ≤ (q / (c - d * p) - p / (c - d * q)) / (q - p) +
      (1 / (c - d * q) - 1 / (c - d * p)) / (q - p) * u := by
    have hprod : (c - d * u - (c - d * p)) * (c - d * u - (c - d * q)) ≤ 0 := by
      have e : (c - d * u - (c - d * p)) * (c - d * u - (c - d * q)) =
          d ^ 2 * ((u - p) * (u - q)) := by ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d)
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    have h := cert_one_div_le_chord (w := c - d * u) hwp hwq hprod hwu
    have : (c - d * p + (c - d * q) - (c - d * u)) / ((c - d * p) * (c - d * q)) =
        (q / (c - d * p) - p / (c - d * q)) / (q - p) +
          (1 / (c - d * q) - 1 / (c - d * p)) / (q - p) * u := by
      field_simp; ring
    linarith
  have hsu0 : 0 < s u := by simp only [hs]; positivity
  have hrepr : profileUpper ((c - d * u) / (9 / 100)) / (9 / 100 * u) =
      certH (s u) * (1 / u) * (1 / (c - d * u)) := by
    simp only [hs, certH]; field_simp
  rw [hrepr]
  have hH0 : 0 ≤ certH (s u) := cert_certH_nonneg hsu0
  apply mul_le_mul (mul_le_mul hH hcu (by positivity) (hH0.trans hH)) hcw (by positivity)
  exact mul_nonneg (hH0.trans hH) ((one_div_pos.2 hu0).le.trans hcu)

/-- Rational cell bound (the `4 ∫` of the three chords). -/
def certSCell {K : Type*} [Field K] (c d p Hp q Hq : K) : K :=
  4 * certCubicInt ((Hp * q - Hq * p) / (q - p)) ((Hq - Hp) / (q - p))
    ((p + q) / (p * q)) (-1 / (p * q))
    ((q / (c - d * p) - p / (c - d * q)) / (q - p)) ((1 / (c - d * q) - 1 / (c - d * p)) / (q - p))
    p q

theorem certSCell_cast (c d p Hp q Hq : ℚ) :
    ((certSCell c d p Hp q Hq : ℚ) : ℝ) = certSCell (c : ℝ) d p Hp q Hq := by
  simp [certSCell, certCubicInt]

theorem cert_single_cell {c d p q Hp Hq : ℝ} (hd : 0 ≤ d) (hp : 0 < p) (hpq : p < q)
    (hwq : 0 < c - d * q) (hsp : (c - d * p) / (9 / 100) ≤ 5)
    (hsq : 2 ≤ (c - d * q) / (9 / 100))
    (hHp : certH ((c - d * p) / (9 / 100)) ≤ Hp) (hHq : certH ((c - d * q) / (9 / 100)) ≤ Hq) :
    4 * ∫ u in p..q, profileUpper ((c - d * u) / (9 / 100)) / (9 / 100 * u) ≤
      certSCell c d p Hp q Hq := by
  unfold certSCell
  rw [← certCubicInt_eq]
  gcongr
  apply intervalIntegral.integral_mono_on hpq.le _ (by apply Continuous.intervalIntegrable; fun_prop)
  · intro u hu; exact cert_single_pointwise hd hp hpq hwq hsp hsq hHp hHq hu
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hpq.le]
    apply ContinuousOn.div _ (by fun_prop) (fun x hx => by nlinarith [hx.1])
    apply cert_continuousOn_profileUpper.comp (by fun_prop)
    intro x hx
    simp only [Set.mem_Ioi]
    apply div_pos _ (by norm_num)
    nlinarith [hx.2]

theorem cert_single_integrable {c d p q : ℝ} (hd : 0 ≤ d) (hp : 0 < p) (hpq : p ≤ q)
    (hwq : 0 < c - d * q) :
    IntervalIntegrable (fun u => profileUpper ((c - d * u) / (9 / 100)) / (9 / 100 * u))
      volume p q := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hpq]
  apply ContinuousOn.div _ (by fun_prop) (fun x hx => by nlinarith [hx.1])
  apply cert_continuousOn_profileUpper.comp (by fun_prop)
  intro x hx
  simp only [Set.mem_Ioi]
  apply div_pos _ (by norm_num)
  nlinarith [hx.2]

/-! ## Chain checker -/

/-- A node `(u, H, e)`: `H ≥ H(s(u))`, justified by `s(u) ≤ 3` or by the `G`-table entry `e`. -/
abbrev CertNode := ℚ × ℚ × (ℚ × ℚ × ℚ)

def certNodeOk (G : List (ℚ × ℚ × ℚ)) (c d : ℚ) (n : CertNode) : Bool :=
  decide (0 < (c - d * n.1) / (9 / 100)) &&
    (decide ((c - d * n.1) / (9 / 100) ≤ 3 ∧ 1 ≤ n.2.1) ||
      (decide (3 ≤ (c - d * n.1) / (9 / 100) ∧ (c - d * n.1) / (9 / 100) - 1 ≤ n.2.2.1 ∧
        1 + n.2.2.2.2 ≤ n.2.1) && G.elem n.2.2))

def certCellOk (c d p _Hp q _Hq : ℚ) : Bool :=
  decide (0 < p ∧ p < q ∧ 0 < c - d * q ∧ (c - d * p) / (9 / 100) ≤ 5 ∧
    2 ≤ (c - d * q) / (9 / 100))

/-- Sum of the cell bounds along a node chain starting at `(p, Hp)`. -/
def certSSum (c d : ℚ) : ℚ × ℚ → List CertNode → ℚ
  | _, [] => 0
  | (p, Hp), n :: rest => certSCell c d p Hp n.1 n.2.1 + certSSum c d (n.1, n.2.1) rest

def certSOk (G : List (ℚ × ℚ × ℚ)) (c d : ℚ) : ℚ × ℚ → List CertNode → Bool
  | _, [] => true
  | (p, Hp), n :: rest => certNodeOk G c d n && certCellOk c d p Hp n.1 n.2.1 &&
      certSOk G c d (n.1, n.2.1) rest

def certSLast : ℚ → List CertNode → ℚ
  | p, [] => p
  | _, n :: rest => certSLast n.1 rest

theorem certNodeOk_sound {G : List (ℚ × ℚ × ℚ)} (hG : certGCheck 2 0 G = true) {c d : ℚ}
    {n : CertNode} (h : certNodeOk G c d n = true) :
    certH (((c : ℝ) - d * n.1) / (9 / 100)) ≤ n.2.1 := by
  have hGs := certGCheck_sound G 2 0 hG (by simp) (by norm_num)
  simp only [certNodeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hpos, hcase⟩ := h
  set s : ℚ := (c - d * n.1) / (9 / 100) with hs
  have hsR : (((c : ℝ) - d * n.1) / (9 / 100)) = (s : ℝ) := by rw [hs]; push_cast; ring
  rw [hsR]
  have hpos' : (0:ℝ) < s := by exact_mod_cast hpos
  rcases hcase with ⟨h3, h1⟩ | ⟨⟨h3, hx, hg⟩, hmem⟩
  · rw [cert_certH_of_le_three hpos' (by exact_mod_cast h3)]; exact_mod_cast h1
  · have he := hGs n.2.2 (List.elem_iff.1 hmem)
    obtain ⟨hx2, hx4, hint⟩ := he
    have hxR : (s : ℝ) - 1 ≤ n.2.2.1 := by exact_mod_cast hx
    have h3R : (3:ℝ) ≤ s := by exact_mod_cast h3
    rw [cert_certH_eq h3R (by linarith)]
    have hmono : (∫ x in (2:ℝ)..(s - 1), profileLower x) ≤
        ∫ x in (2:ℝ)..(n.2.2.1 : ℝ), profileLower x := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (cert_intervalIntegrable_profileLower (a := 2) (b := (s:ℝ) - 1) (by norm_num)
          (by linarith))
        (cert_intervalIntegrable_profileLower (a := (s:ℝ) - 1) (b := (n.2.2.1 : ℝ))
          (by linarith) (by linarith))
      have : 0 ≤ ∫ x in ((s:ℝ) - 1)..(n.2.2.1 : ℝ), profileLower x :=
        intervalIntegral.integral_nonneg hxR fun x hx =>
          cert_profileLower_nonneg (by linarith [hx.1])
      linarith
    have hgR : (1:ℝ) + n.2.2.2.2 ≤ n.2.1 := by exact_mod_cast hg
    linarith

theorem certSOk_sound {G : List (ℚ × ℚ × ℚ)} (hG : certGCheck 2 0 G = true) {c d : ℚ}
    (hd : (0:ℚ) ≤ d) : ∀ (L : List CertNode) (p Hp : ℚ),
    certSOk G c d (p, Hp) L = true → certH (((c : ℝ) - d * p) / (9 / 100)) ≤ Hp → 0 < p →
    4 * (∫ u in (p:ℝ)..(certSLast p L : ℝ),
        profileUpper (((c:ℝ) - d * u) / (9 / 100)) / (9 / 100 * u)) ≤ certSSum c d (p, Hp) L ∧
      p ≤ certSLast p L ∧ (L ≠ [] → 0 < c - d * certSLast p L)
  | [], p, Hp, _, _, _ => by simp [certSLast, certSSum]
  | n :: rest, p, Hp, hok, hHp, hp => by
    simp only [certSOk, Bool.and_eq_true] at hok
    obtain ⟨⟨hnode, hcell⟩, hrest⟩ := hok
    have hHq := certNodeOk_sound hG hnode
    simp only [certCellOk, decide_eq_true_eq] at hcell
    obtain ⟨hp0, hpq, hwq, hsp, hsq⟩ := hcell
    have hdR : (0:ℝ) ≤ d := by exact_mod_cast hd
    have hpR : (0:ℝ) < p := by exact_mod_cast hp0
    have hpqR : (p:ℝ) < n.1 := by exact_mod_cast hpq
    have hwqR : (0:ℝ) < c - d * n.1 := by exact_mod_cast hwq
    have hspR : ((c:ℝ) - d * p) / (9 / 100) ≤ 5 := by
      have := (Rat.cast_le (K := ℝ)).2 hsp; push_cast at this; linarith
    have hsqR : (2:ℝ) ≤ (c - d * n.1) / (9 / 100) := by
      have := (Rat.cast_le (K := ℝ)).2 hsq; push_cast at this; linarith
    have hcellR := cert_single_cell hdR hpR hpqR hwqR hspR hsqR hHp hHq
    obtain ⟨ih, hlast, hwl⟩ :=
      certSOk_sound hG hd rest n.1 n.2.1 hrest hHq (hp0.trans hpq)
    simp only [certSLast, certSSum]
    refine ⟨?_, hpq.le.trans hlast, fun _ => ?_⟩
    · have hint1 := cert_single_integrable (c := (c:ℝ)) hdR hpR hpqR.le hwqR
      by_cases hr : rest = []
      · subst hr
        simp only [certSLast, certSSum] at ih ⊢
        rw [← certSCell_cast] at hcellR
        push_cast
        linarith
      · have hwl' : (0:ℝ) < c - d * certSLast n.1 rest := by exact_mod_cast hwl hr
        have hint2 := cert_single_integrable (c := (c:ℝ)) hdR (hpR.trans hpqR)
          (by exact_mod_cast hlast) hwl'
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, mul_add]
        rw [← certSCell_cast] at hcellR
        push_cast
        linarith
    · by_cases hr : rest = []
      · subst hr; simpa [certSLast] using hwq
      · exact hwl hr

/-- Full single-mark check: `G`-table, node chain from `(a, Ha)`, total `≤ target`. -/
def certSingleCheck (G : List (ℚ × ℚ × ℚ)) (c d a Ha : ℚ) (e : ℚ × ℚ × ℚ) (L : List CertNode)
    (b target : ℚ) : Bool :=
  certGCheck 2 0 G && certNodeOk G c d (a, Ha, e) && certSOk G c d (a, Ha) L &&
    decide (certSLast a L = b ∧ 0 < a ∧ 0 ≤ d ∧ certSSum c d (a, Ha) L ≤ target)

theorem certSingleCheck_sound {G : List (ℚ × ℚ × ℚ)} {c d a Ha b target : ℚ} {e : ℚ × ℚ × ℚ}
    {L : List CertNode} (h : certSingleCheck G c d a Ha e L b target = true) :
    4 * (∫ u in (a:ℝ)..(b:ℝ),
        profileUpper (((c:ℝ) - d * u) / (9 / 100)) / (9 / 100 * u)) ≤ target := by
  simp only [certSingleCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hG, hnode⟩, hok⟩, hb, ha, hd, hsum⟩ := h
  have hHa := certNodeOk_sound hG hnode
  obtain ⟨h1, -, -⟩ := certSOk_sound hG hd L a Ha hok hHa ha
  rw [hb] at h1
  have : ((certSSum c d (a, Ha) L : ℚ) : ℝ) ≤ target := by exact_mod_cast hsum
  linarith

end Goldbach1745928.V7.Weight
