import Goldbach1745928.V7.Transfer.Factorization
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.ContinuousOn

/-!
# V7 §3.2: pointwise cap rules → `LegalLevel` → `MarkedTerm.LocallyLegal`

Exports for §4/§5.

* Monotonicity: `LegalLevel` is downward closed in the level (`LegalLevel.mono`).
* Pointwise Lichtman Prop 6.1 / 6.5 branches, every rank `k`:
  `legalLevel_of_threeMin` (branch (iv), `w(t₁,t₂,t₃)` without the activation
  indicator, ranks `r ≥ 1`, second/third slots may be residual primes),
  `legalLevel_of_psi13`, `legalLevel_of_psi23` (Prop 6.5 (ii), (iii), the two
  `ψ` branches of `V`), `legalLevel_of_threeW_swap` (`w(t₁,t₃,t₂)`, with the
  extra square test `t₁ + 2t₂ + t₃ ≤ L`, see the math issue log).
* Local legality near a point, rank-one boxes (`k = 1`), strict margins:
  `legalNear_half` (rule (a), `T ≤ 1/2`, BV), `legalNear_subset` (rule (b),
  `T ≤ v(s_I)` with strict mark squares and complement tests, `T < 3/5`),
  `legalNear_three` (rule (c), `t₀ < μ`, `T ≤ w(t₀, Y, Z)` with `Y`, `Z`
  bounding the second and third slots at the base point).  `locallyLegal_of_near`
  (lower, `MarkedTerm.LocallyLegal`) and `upperHypLegal_of_near` (`UpperHyp.legal`)
  assemble them.  `LegalNear` is legal on a full neighbourhood of `t` with residual
  cutoff `z t + δ₀`.
-/

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.ModulusFactorization

/-! ## Monotonicity in the capacity -/

theorem squareTests_mono {α : Type*} (w : α → ℝ) :
    ∀ {c c' : ℝ}, c ≤ c' → ∀ {l : List α}, SquareTests w c l → SquareTests w c' l
  | _, _, _, [], _ => trivial
  | _, _, hc, _ :: _, h => ⟨h.1.trans hc, squareTests_mono w (by linarith) h.2⟩

theorem cubeTests_mono {α : Type*} (w : α → ℝ) :
    ∀ {test : Bool} {c c' : ℝ}, c ≤ c' → ∀ {l : List α},
      CubeTests w test c l → CubeTests w test c' l
  | _, _, _, _, [], _ => trivial
  | _, _, _, hc, _ :: _, h =>
    ⟨fun ht => (h.1 ht).trans hc, cubeTests_mono w (by linarith) h.2⟩

theorem residualSupport_mono {upper : Bool} {c c' : ℝ} (hc : c ≤ c') {e : List ℝ}
    (h : ResidualSupport upper c e) : ResidualSupport upper c' e := by
  cases upper with
  | true =>
    simp only [ResidualSupport, ↓reduceIte] at h ⊢
    exact cubeTests_mono id hc h
  | false =>
    simp only [ResidualSupport, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact ⟨cubeTests_mono id hc h.1, fun y tl he => (h.2 y tl he).trans hc⟩

/-- `LegalLevel` is downward closed in the physical level. -/
theorem LegalLevel.mono {δ L L' z : ℝ} {k : ℕ} {upper : Bool} {t : List ℝ}
    (hL : L' ≤ L) (h : LegalLevel δ k upper L t z) : LegalLevel δ k upper L' t z := by
  refine ⟨by linarith [h.1], ?_⟩
  rcases h.2 with ⟨hk, hb⟩ | hf
  · exact Or.inl ⟨hk, by linarith⟩
  · exact Or.inr fun e hd hr hs => hf e hd hr (residualSupport_mono (by linarith) hs)

/-- `LegalLevel` is downward closed in the residual cutoff. -/
theorem LegalLevel.anti_cutoff {δ L z z' : ℝ} {k : ℕ} {upper : Bool} {t : List ℝ}
    (hz : z' ≤ z) (h : LegalLevel δ k upper L t z) : LegalLevel δ k upper L t z' :=
  ⟨h.1, h.2.imp id fun hf e hd hr hs =>
    hf e hd (fun y hy => ⟨(hr y hy).1, (hr y hy).2.trans_le hz⟩) hs⟩

/-- Below-half levels on rank-one boxes, with the margin `δ = 1/2 - L`. -/
theorem legalLevel_bv {L z : ℝ} {upper : Bool} {t : List ℝ} :
    LegalLevel (1 / 2 - L) 1 upper L t z :=
  legalLevel_belowHalf (by linarith)

/-! ## Perturbation of square tests and sums -/

theorem squareTests_map_perturb {α : Type*} (f g : α → ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∀ (l : List α) {c : ℝ}, (∀ x ∈ l, g x ≤ f x + η) → SquareTests id c (l.map f) →
      SquareTests id (c + (l.length + 2) * η) (l.map g)
  | [], _, _, _ => trivial
  | x :: xs, c, hfg, h => by
    have hx := hfg x (by simp)
    have hlen : (0 : ℝ) ≤ xs.length := Nat.cast_nonneg _
    obtain ⟨h1, h2⟩ := h
    simp only [id] at h1 h2
    have ih := squareTests_map_perturb f g hη xs (c := c - f x)
      (fun y hy => hfg y (by simp [hy])) h2
    refine ⟨?_, ?_⟩
    · simp only [id, List.length_cons, Nat.cast_add, Nat.cast_one]; nlinarith
    · refine squareTests_mono id ?_ ih
      simp only [id, List.length_cons, Nat.cast_add, Nat.cast_one]; nlinarith

theorem sum_map_perturb {α : Type*} (f g : α → ℝ) {η : ℝ} :
    ∀ (l : List α), (∀ x ∈ l, |g x - f x| ≤ η) →
      |(l.map g).sum - (l.map f).sum| ≤ l.length * η
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (by simp)
    have ih := sum_map_perturb f g xs (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc |g x + (xs.map g).sum - (f x + (xs.map f).sum)|
        = |(g x - f x) + ((xs.map g).sum - (xs.map f).sum)| := by ring_nf
      _ ≤ |g x - f x| + |(xs.map g).sum - (xs.map f).sum| := abs_add_le _ _
      _ ≤ η + xs.length * η := add_le_add hx ih
      _ = (xs.length + 1) * η := by ring

/-- Perturbation of the one-variable cap in both the residue exponent and the
argument. -/
theorem oneCap_perturb {δ s s' : ℝ} (hδ : 0 ≤ δ) :
    oneCap 1 s - 2 * |s' - s| - δ ≤ oneCap (1 + δ) s' := by
  have ha := le_abs_self (s' - s)
  have hb := neg_abs_le (s' - s)
  have e1 : ∀ x : ℝ, (1 - (3 / 2 - 2 * (7 / 32 : ℝ)) * x) / (1 + 7 / 32) = (32 - 34 * x) / 39 :=
    fun x => by ring
  unfold oneCap theta
  rw [e1, e1]
  have h1 := min_le_left ((1 + s) / 2) (min ((32 - 34 * s) / 39) (1 - (1 * (7 / 32) + 3 * s) / 2))
  have h2 := min_le_right ((1 + s) / 2) (min ((32 - 34 * s) / 39) (1 - (1 * (7 / 32) + 3 * s) / 2))
  have h3 := min_le_left ((32 - 34 * s) / 39) (1 - (1 * (7 / 32) + 3 * s) / 2)
  have h4 := min_le_right ((32 - 34 * s) / 39) (1 - (1 * (7 / 32) + 3 * s) / 2)
  simp only [le_min_iff]
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## Pointwise factorization branches -/

/-- A single prime below `μ` is factorable at every first scale. -/
theorem factorable_singleton {δ m : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ 1 / 100000) (hm0 : 0 ≤ m)
    (hm : 4 * m + (1 + δ) * theta ≤ 1) : Factorable δ [m] := by
  intro u hu₁ hu₂
  refine ⟨[], [m], [], by simp, ?_⟩
  simp only [List.sum_nil, List.sum_cons, add_zero]
  unfold theta at hm
  constructor <;> (try unfold theta) <;> linarith

/-- Lichtman Prop 6.5 (iv) / Lemma 6.4 on a whole modulus `m :: rest`, in the
min form of `w` (no activation indicator: below `(1+m)/2` the one-variable cap
is used).  `y` bounds every later slot (the `1 - 2y` entry), `z₃` bounds every
slot after the second. -/
theorem factorable_of_threeMin {δ L y z₃ m : ℝ} {rest : List ℝ}
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 100000) (hL : L + 2 * δ ≤ 3 / 5) (hL2 : 1 / 2 ≤ L)
    (hm0 : 0 ≤ m) (hm : 4 * m + (1 + δ) * theta ≤ 1)
    (hy : L + 4 * δ ≤ 1 - 2 * y) (hz₃ : 0 ≤ z₃)
    (h₁ : L + 4 * δ ≤ (66 - 34 * z₃) / 107)
    (h₂ : L + 4 * δ ≤ (5 - (1 + δ) * theta - 3 * z₃) / 8)
    (hrest_y : ∀ q ∈ rest, q ≤ y) (hrest_z : ∀ q ∈ rest.tail, q ≤ z₃)
    (hsq : SquareTests id L (m :: rest)) : Factorable δ (m :: rest) := by
  cases rest with
  | nil => exact factorable_singleton hδ hδmax hm0 hm
  | cons x rest' =>
    intro u hu₁ hu₂
    by_cases hc : L + 2 * δ ≤ (1 + m) / 2
    · have hcrit : CriticalInterval (1 + δ) (L + 2 * δ) (([m] : List ℝ).map id).sum := by
        rw [criticalInterval_iff_cap, oneCap_small (by linarith) (by simpa using hm)]
        simpa using hc
      have hfull : SquareTests id (L + 2 * δ - 2 * δ) (m :: x :: rest') := by
        rwa [show L + 2 * δ - 2 * δ = L by ring]
      have hcomp : SquareTests id (L + 2 * δ - 2 * δ - (([m] : List ℝ).map id).sum)
          (x :: rest') := by
        refine squareTests_mono id (le_of_eq ?_) hsq.2
        simp
      obtain ⟨l, mi, r, hp, hb⟩ := selected_factorization id (m :: x :: rest') [m] (x :: rest')
        (List.Perm.refl _) (δ := δ) (aR := 1 + δ) (T := L + 2 * δ) (u₀ := u - δ)
        hδ.le hδmax hL (by linarith) (by linarith) (by linarith) hcrit hfull hcomp
      exact ⟨l, mi, r, hp, by simpa only [List.map_id] using hb⟩
    · push_neg at hc
      have hx : x ≤ y := hrest_y x (by simp)
      have hw : L + 2 * δ ≤ threeW (1 + δ) (id m) (id x) z₃ := by
        unfold threeW activation
        rw [if_pos (by simp only [id, le_min_iff]; exact ⟨by linarith, by linarith, by linarith⟩)]
        simp only [id, le_min_iff]
        exact ⟨by linarith, by linarith, by linarith⟩
      obtain ⟨l, mi, r, hp, hb⟩ := threeW_factorization id (m :: x :: rest') rest' m x
        (List.Perm.refl _) (δ := δ) (aR := 1 + δ) (T := L + 2 * δ) (A := u - δ) (z := z₃)
        hδ.le hδmax (by linarith) hL (by linarith) (by linarith) hz₃ hw
        (by simp only [id]; linarith) (by simp only [id]; linarith) hrest_z
        (squareTests_mono id (le_of_eq (by simp only [id]; ring)) hsq.2.2)
      exact ⟨l, mi, r, hp, by simpa only [List.map_id] using hb⟩

/-- Prop 6.1 branch `w(t₁,·,·)` in min form, as a `LegalLevel`, for marks `m :: ts`
(rank `r ≥ 1`; the second and third slots may be residual primes below `z`).
`y` bounds the later marks and `z`; `z₃` bounds the marks after the second and `z`. -/
theorem legalLevel_of_threeMin {δ L z y z₃ m : ℝ} {k : ℕ} {upper : Bool} {ts : List ℝ}
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 100000) (hL : L + 2 * δ ≤ 3 / 5) (hL2 : 1 / 2 ≤ L)
    (hm0 : 0 ≤ m) (hm : 4 * m + (1 + δ) * theta ≤ 1)
    (hy : L + 4 * δ ≤ 1 - 2 * y) (hz₃ : 0 ≤ z₃)
    (h₁ : L + 4 * δ ≤ (66 - 34 * z₃) / 107)
    (h₂ : L + 4 * δ ≤ (5 - (1 + δ) * theta - 3 * z₃) / 8)
    (hts_y : ∀ q ∈ ts, q ≤ y) (hts_z : ∀ q ∈ ts.tail, q ≤ z₃) (hzy : z ≤ y) (hzz : z ≤ z₃)
    (hsq : SquareTests id L (m :: ts)) : LegalLevel δ k upper L (m :: ts) z := by
  refine ⟨by linarith, Or.inr ?_⟩
  intro e hdec hrange hsupp
  have hsqE : SquareTests id (L - (m :: ts).sum) e :=
    residual_squareTests hdec (fun y hy => (hrange y hy).1) hsupp
  have hfull : SquareTests id L ((m :: ts) ++ e) := by
    refine squareTests_append id L _ e hsq ?_
    rw [List.map_id]; exact hsqE
  rw [List.cons_append] at hfull ⊢
  refine factorable_of_threeMin hδ hδmax hL hL2 hm0 hm hy hz₃ h₁ h₂ ?_ ?_ hfull
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hts_y q hq
    · exact (hrange q hq).2.le.trans hzy
  · intro q hq
    cases ts with
    | nil =>
      simp only [List.nil_append] at hq
      exact (hrange q (List.mem_of_mem_tail hq)).2.le.trans hzz
    | cons a ts' =>
      simp only [List.cons_append, List.tail_cons] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hts_z q hq
      · exact (hrange q hq).2.le.trans hzz

/-- Lichtman Prop 6.5 (ii), branch `ψ(ϑ(t₁+t₃), t₁+2t₂+t₃)` of `V`: the subsum
`t₁ + t₃` lies in the critical interval and `p₂² ≤ D/(p₁p₃)`. -/
theorem legalLevel_of_psi13 {δ L z t₁ t₂ t₃ : ℝ} {k : ℕ} {upper : Bool} {ts : List ℝ}
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 100000) (hL : L + 2 * δ ≤ 3 / 5) (hL3 : 1 / 3 ≤ L)
    (hcap : L + 2 * δ ≤ oneCap (1 + δ) (t₁ + t₃)) (hψ : t₁ + 2 * t₂ + t₃ ≤ L)
    (hsq : SquareTests id L (t₁ :: t₂ :: t₃ :: ts)) :
    LegalLevel δ k upper L (t₁ :: t₂ :: t₃ :: ts) z := by
  refine legalLevel_of_selected (chosen := [t₁, t₃]) (restM := t₂ :: ts) hδ hδmax hL hL3
    (List.Perm.cons t₁ (List.Perm.swap t₃ t₂ ts)) ?_ hsq ?_
  · rw [criticalInterval_iff_cap]; simpa using hcap
  · obtain ⟨_, _, _, h4⟩ := hsq
    refine ⟨?_, ?_⟩
    · simp only [id, List.sum_cons, List.sum_nil]; linarith
    · refine squareTests_mono id (le_of_eq ?_) h4
      simp only [id, List.sum_cons, List.sum_nil]; ring

/-- Lichtman Prop 6.5 (iii), branch `ψ(ϑ(t₂+t₃), 2t₁+t₂+t₃)` of `V`. -/
theorem legalLevel_of_psi23 {δ L z t₁ t₂ t₃ : ℝ} {k : ℕ} {upper : Bool} {ts : List ℝ}
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 100000) (hL : L + 2 * δ ≤ 3 / 5) (hL3 : 1 / 3 ≤ L)
    (hcap : L + 2 * δ ≤ oneCap (1 + δ) (t₂ + t₃)) (hψ : 2 * t₁ + t₂ + t₃ ≤ L)
    (hsq : SquareTests id L (t₁ :: t₂ :: t₃ :: ts)) :
    LegalLevel δ k upper L (t₁ :: t₂ :: t₃ :: ts) z := by
  refine legalLevel_of_selected (chosen := [t₂, t₃]) (restM := t₁ :: ts) hδ hδmax hL hL3
    ((List.Perm.swap t₂ t₁ _).trans (List.Perm.cons t₂ (List.Perm.swap t₃ t₁ ts))) ?_ hsq ?_
  · rw [criticalInterval_iff_cap]; simpa using hcap
  · obtain ⟨_, _, _, h4⟩ := hsq
    refine ⟨?_, ?_⟩
    · simp only [id, List.sum_cons, List.sum_nil]; linarith
    · refine squareTests_mono id (le_of_eq ?_) h4
      simp only [id, List.sum_cons, List.sum_nil]; ring

/-- Branch `w(t₁,t₃,t₂)` of `V` (min form), proved with the additional square
test `t₁ + 2t₂ + t₃ ≤ L` (the greedy continuation processes `p₂` after `p₁, p₃`;
see the math issue log in `notes/sowon.md`).  `z₃` bounds `t₂` and later marks. -/
theorem legalLevel_of_threeW_swap {δ L z z₃ t₁ t₂ t₃ : ℝ} {k : ℕ} {upper : Bool}
    {ts : List ℝ}
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 100000) (hL : L + 2 * δ ≤ 3 / 5) (hL2 : 1 / 2 ≤ L)
    (hm0 : 0 ≤ t₁) (hm : 4 * t₁ + (1 + δ) * theta ≤ 1)
    (hy : L + 4 * δ ≤ 1 - 2 * t₃) (hz₃ : 0 ≤ z₃)
    (h₁ : L + 4 * δ ≤ (66 - 34 * z₃) / 107)
    (h₂ : L + 4 * δ ≤ (5 - (1 + δ) * theta - 3 * z₃) / 8)
    (ht₂ : t₂ ≤ z₃) (hts : ∀ q ∈ ts, q ≤ z₃) (hzz : z ≤ z₃)
    (hψ : t₁ + 2 * t₂ + t₃ ≤ L)
    (hsq : SquareTests id L (t₁ :: t₂ :: t₃ :: ts)) :
    LegalLevel δ k upper L (t₁ :: t₂ :: t₃ :: ts) z := by
  by_cases hc : L + 2 * δ ≤ (1 + t₁) / 2
  · refine legalLevel_of_oneCap hδ hδmax hL (by linarith) ?_ hsq
    rw [oneCap_small (by linarith) hm]; exact hc
  push_neg at hc
  refine ⟨by linarith, Or.inr ?_⟩
  intro e hdec hrange hsupp
  have hsqE : SquareTests id (L - (t₁ :: t₂ :: t₃ :: ts).sum) e :=
    residual_squareTests hdec (fun y hy => (hrange y hy).1) hsupp
  have hfull : SquareTests id L ((t₁ :: t₂ :: t₃ :: ts) ++ e) := by
    refine squareTests_append id L _ e hsq ?_
    rw [List.map_id]; exact hsqE
  simp only [List.cons_append] at hfull
  obtain ⟨_, _, _, h4⟩ := hfull
  show Factorable δ (t₁ :: t₂ :: t₃ :: (ts ++ e))
  intro u hu₁ hu₂
  have hw : L + 2 * δ ≤ threeW (1 + δ) (id t₁) (id t₃) z₃ := by
    unfold threeW activation
    rw [if_pos (by simp only [id, le_min_iff]; exact ⟨by linarith, by linarith, by linarith⟩)]
    simp only [id, le_min_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hsmall : ∀ q ∈ t₂ :: (ts ++ e), id q ≤ z₃ := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ht₂
    rcases List.mem_append.mp hq with hq | hq
    · exact hts q hq
    · exact (hrange q hq).2.le.trans hzz
  have hrest : SquareTests id (L + 2 * δ - 2 * δ - (id t₁ + id t₃)) (t₂ :: (ts ++ e)) := by
    refine ⟨by simp only [id]; linarith, squareTests_mono id (le_of_eq ?_) h4⟩
    simp only [id]; ring
  obtain ⟨l, mi, r, hp, hb⟩ := threeW_factorization id (t₁ :: t₂ :: t₃ :: (ts ++ e))
    (t₂ :: (ts ++ e)) t₁ t₃ (List.Perm.cons t₁ (List.Perm.swap t₃ t₂ _))
    (δ := δ) (aR := 1 + δ) (T := L + 2 * δ) (A := u - δ) (z := z₃)
    hδ.le hδmax (by linarith) hL (by linarith) (by linarith) hz₃ hw
    (by simp only [id]; linarith) (by simp only [id]; linarith) hsmall hrest
  exact ⟨l, mi, r, hp, by simpa only [List.map_id] using hb⟩

/-! ## Local legality near a point -/

/-- Levels `T₀ - λ` are legal, with some margin `δ ≤ δ₀`, for all marks in a
neighbourhood of `t` (not only in `D`), with residual cutoff `z t + δ₀` (base point
plus slack), as in `MarkedTerm.LocallyLegal`. -/
def LegalNear {r : ℕ} (k : ℕ) (upper : Bool)
    (z : (Fin r → ℝ) → ℝ) (T₀ : ℝ) (t : Fin r → ℝ) : Prop :=
  ∀ lam > 0, ∃ δ₀ > 0, ∃ O ∈ nhds t, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t' ∈ O,
    LegalLevel δ k upper (T₀ - lam) (List.ofFn t') (z t + δ₀)

theorem locallyLegal_of_near {r : ℕ} (m : MarkedTerm r) (k : ℕ) (upper : Bool)
    (active : (Fin r → ℝ) → Prop)
    (h : ∀ t ∈ m.D \ m.W, active t → LegalNear k upper m.z (m.T t) t) :
    m.LocallyLegal k upper active :=
  fun t ht ha => h t ht ha

/-- The same helpers give `UpperHyp.legal` (residual cutoff `z t`, smaller than
`z t + δ₀`). -/
theorem upperHypLegal_of_near {r : ℕ} (m : MarkedTerm r) (k : ℕ)
    (h : ∀ t ∈ m.D \ m.W, LegalNear k true m.z (m.T t) t) :
    ∀ t ∈ m.D \ m.W, ∀ lam > 0, ∃ δ₀ > 0, ∃ O ∈ nhds t,
      ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t' ∈ O,
        LegalLevel δ k true (m.T t - lam) (List.ofFn t') (m.z t - lam) := by
  intro t ht lam hlam
  obtain ⟨δ₀, hδ₀, O, hO, hl⟩ := h t ht lam hlam
  exact ⟨δ₀, hδ₀, O, hO, fun δ h0 h1 t' ht' =>
    (hl δ h0 h1 t' ht').anti_cutoff (by linarith)⟩

/-- It suffices to treat small `λ` (monotonicity in the level). -/
theorem legalNear_of_small {r : ℕ} {k : ℕ} {upper : Bool}
    {z : (Fin r → ℝ) → ℝ} {T₀ : ℝ} {t : Fin r → ℝ} (lam₀ : ℝ) (h₀ : 0 < lam₀)
    (h : ∀ lam, 0 < lam → lam ≤ lam₀ → ∃ δ₀ > 0, ∃ O ∈ nhds t,
      ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t' ∈ O,
      LegalLevel δ k upper (T₀ - lam) (List.ofFn t') (z t + δ₀)) :
    LegalNear k upper z T₀ t := by
  intro lam hlam
  obtain ⟨δ₀, hδ, O, hO, hl⟩ := h (min lam lam₀) (lt_min hlam h₀) (min_le_right _ _)
  exact ⟨δ₀, hδ, O, hO, fun δ h0 h1 t' ht' =>
    (hl δ h0 h1 t' ht').mono (by linarith [min_le_left lam lam₀])⟩

/-- Rule (a): a cap `T ≤ 1/2` on rank-one boxes (Bombieri–Vinogradov). -/
theorem legalNear_half {r : ℕ} {upper : Bool}
    {z : (Fin r → ℝ) → ℝ} {T₀ : ℝ} {t : Fin r → ℝ} (hT : T₀ ≤ 1 / 2) :
    LegalNear 1 upper z T₀ t := fun lam hlam =>
  ⟨lam, hlam, Set.univ, Filter.univ_mem, fun _ _ h _ _ => legalLevel_belowHalf (by linarith)⟩

theorem coord_lt_of_mem_ball {r : ℕ} {t t' : Fin r → ℝ} {η : ℝ} (hη : 0 < η)
    (h : t' ∈ Metric.ball t η) (i : Fin r) : |t' i - t i| < η := by
  have := (dist_pi_lt_iff hη).mp h i
  rwa [Real.dist_eq] at this

/-- The marks selected by `p` and the complementary marks, in index order. -/
def selMarks {r : ℕ} (p : Fin r → Bool) (t : Fin r → ℝ) : List ℝ :=
  ((List.finRange r).filter p).map t

def cmpMarks {r : ℕ} (p : Fin r → Bool) (t : Fin r → ℝ) : List ℝ :=
  ((List.finRange r).filter fun i => !p i).map t

theorem ofFn_perm_sel_cmp {r : ℕ} (p : Fin r → Bool) (t : Fin r → ℝ) :
    (List.ofFn t).Perm (selMarks p t ++ cmpMarks p t) := by
  have h := ((List.filter_append_perm p (List.finRange r)).map t).symm
  rw [List.map_append] at h
  rw [List.ofFn_eq_map]
  exact h

theorem squareTests_ofFn_perturb {r : ℕ} {t t' : Fin r → ℝ} {η c : ℝ} (hη : 0 ≤ η)
    (hc : ∀ i, |t' i - t i| ≤ η) (h : SquareTests id c (List.ofFn t)) :
    SquareTests id (c + (r + 2) * η) (List.ofFn t') := by
  rw [List.ofFn_eq_map] at h ⊢
  have := squareTests_map_perturb t t' hη (List.finRange r)
    (fun i _ => by linarith [le_abs_self (t' i - t i), hc i]) h
  rwa [List.length_finRange] at this

/-- Rule (b): `T₀ < 3/5`, `T₀ ≤ v(s_I)` (`I` = indices selected by `p`), strict mark
squares and strict complement tests (margin `μ`) at `t`; rank-one boxes. -/
theorem legalNear_subset {r : ℕ} {upper : Bool}
    {z : (Fin r → ℝ) → ℝ} {T₀ μ : ℝ} {t : Fin r → ℝ} (p : Fin r → Bool)
    (hT : T₀ < 3 / 5) (hμ : 0 < μ)
    (hcap : T₀ ≤ oneCap 1 (selMarks p t).sum)
    (hsq : SquareTests id (T₀ - μ) (List.ofFn t))
    (hcomp : SquareTests id (T₀ - μ - (selMarks p t).sum) (cmpMarks p t)) :
    LegalNear 1 upper z T₀ t := by
  refine legalNear_of_small (μ / 4) (by linarith) fun lam hlam hlamμ => ?_
  by_cases hb : T₀ - lam < 1 / 2
  · exact ⟨1 / 2 - (T₀ - lam), by linarith, Set.univ, Filter.univ_mem,
      fun _ _ h _ _ => legalLevel_belowHalf (by linarith)⟩
  push_neg at hb
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
  set η : ℝ := lam / (8 * ((r : ℝ) + 2)) with hηdef
  have hηpos : 0 < η := by positivity
  have hrη : ((r : ℝ) + 2) * η = lam / 8 := by
    rw [hηdef, mul_div_assoc', div_eq_div_iff (by positivity) (by norm_num)]; ring
  refine ⟨min (lam / 8) (1 / 100000), lt_min (by linarith) (by norm_num), Metric.ball t η,
    Metric.ball_mem_nhds t hηpos, fun δ hδpos hδle t' ht' => ?_⟩
  have hδ1 : δ ≤ lam / 8 := hδle.trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 / 100000 := hδle.trans (min_le_right _ _)
  have hc : ∀ i, |t' i - t i| ≤ η := fun i => (coord_lt_of_mem_ball hηpos ht' i).le
  have hlen_s : (((List.finRange r).filter p).length : ℝ) ≤ r := by
    exact_mod_cast (List.length_filter_le p _).trans (List.length_finRange).le
  have hlen_c : (((List.finRange r).filter fun i => !p i).length : ℝ) ≤ r := by
    exact_mod_cast (List.length_filter_le _ _).trans (List.length_finRange).le
  have hs : |(selMarks p t').sum - (selMarks p t).sum| ≤ r * η :=
    (sum_map_perturb t t' _ (fun i _ => hc i)).trans
      (mul_le_mul_of_nonneg_right hlen_s hηpos.le)
  have hs1 := le_abs_self ((selMarks p t').sum - (selMarks p t).sum)
  have hcη := mul_le_mul_of_nonneg_right hlen_c hηpos.le
  have hsqL : SquareTests id (T₀ - lam) (List.ofFn t') :=
    squareTests_mono id (by linarith) (squareTests_ofFn_perturb hηpos.le hc hsq)
  have hcompL : SquareTests id (T₀ - lam - (selMarks p t').sum) (cmpMarks p t') := by
    have := squareTests_map_perturb t t' hηpos.le ((List.finRange r).filter fun i => !p i)
      (fun i _ => by linarith [le_abs_self (t' i - t i), hc i]) hcomp
    exact squareTests_mono id (by linarith) this
  have hcrit : CriticalInterval (1 + δ) (T₀ - lam + 2 * δ) (selMarks p t').sum := by
    rw [criticalInterval_iff_cap]
    have := oneCap_perturb (s := (selMarks p t).sum) (s' := (selMarks p t').sum) hδpos.le
    linarith
  exact legalLevel_of_selected hδpos hδ2 (by linarith) (by linarith)
    (ofFn_perm_sel_cmp p t') hcrit hsqL hcompL

theorem ofFn_perturb_le {n : ℕ} {f f' : Fin n → ℝ} {c η : ℝ} (hf : ∀ i, f' i ≤ f i + η)
    (h : ∀ q ∈ List.ofFn f, q ≤ c) : ∀ q ∈ List.ofFn f', q ≤ c + η := by
  intro q hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  linarith [hf i, h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)]

theorem ofFn_tail_perturb_le {n : ℕ} {f f' : Fin n → ℝ} {c η : ℝ} (hf : ∀ i, f' i ≤ f i + η)
    (h : ∀ q ∈ (List.ofFn f).tail, q ≤ c) : ∀ q ∈ (List.ofFn f').tail, q ≤ c + η := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [List.ofFn_succ, List.tail_cons] at h ⊢
    exact ofFn_perturb_le (fun i => hf i.succ) h

/-- Rule (c): `t₀ < μ = 25/128`, `T₀ < 3/5`, `T₀ ≤ w(t₀, Y, Z)` where `Y t` bounds the
second slot (later marks and `z t`) and `Z t` the third slot (marks after the second
and `z t`), all at the base point `t`; strict mark squares; rank-one boxes. -/
theorem legalNear_three {n : ℕ} {upper : Bool}
    {z : (Fin (n + 1) → ℝ) → ℝ} {T₀ μ : ℝ} {t : Fin (n + 1) → ℝ}
    (Y Z : (Fin (n + 1) → ℝ) → ℝ)
    (hbound : 0 < t 0 ∧ 0 ≤ Z t ∧ z t ≤ Y t ∧ z t ≤ Z t ∧
      (∀ q ∈ List.ofFn (fun i : Fin n => t i.succ), q ≤ Y t) ∧
      (∀ q ∈ (List.ofFn fun i : Fin n => t i.succ).tail, q ≤ Z t))
    (hμ0 : t 0 < 25 / 128) (hT : T₀ < 3 / 5)
    (hw : T₀ ≤ threeW 1 (t 0) (Y t) (Z t)) (hμ : 0 < μ)
    (hsq : SquareTests id (T₀ - μ) (List.ofFn t)) :
    LegalNear 1 upper z T₀ t := by
  obtain ⟨ht0, hZ0, hzy, hzz, hts_y, hts_z⟩ := hbound
  refine legalNear_of_small (μ / 4) (by linarith) fun lam hlam hlamμ => ?_
  by_cases hb : T₀ - lam < 1 / 2
  · exact ⟨1 / 2 - (T₀ - lam), by linarith, Set.univ, Filter.univ_mem,
      fun _ _ h _ _ => legalLevel_belowHalf (by linarith)⟩
  push_neg at hb
  have hcap : T₀ ≤ min ((66 - 34 * Z t) / 107)
      (min ((5 - 1 * theta - 3 * Z t) / 8) (1 - 2 * Y t)) := by
    unfold threeW activation at hw
    split_ifs at hw
    · exact hw
    · linarith
  simp only [le_min_iff] at hcap
  obtain ⟨hA1, hA2, hA3⟩ := hcap
  have hθ : theta = 7 / 32 := rfl
  rw [hθ] at hA2
  have hgpos : 0 < 1 - 7 / 32 - 4 * t 0 := by linarith
  set g : ℝ := 1 - 7 / 32 - 4 * t 0 with hg
  set d : ℝ := min (min (lam / 16) (1 / 100000)) (g / 16) with hddef
  have hdpos : 0 < d := lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
  have hd1 : d ≤ lam / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have hd2 : d ≤ 1 / 100000 := (min_le_left _ _).trans (min_le_right _ _)
  have hd3 : d ≤ g / 16 := min_le_right _ _
  have hr2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 2 := by positivity
  set η₀ : ℝ := lam / (8 * (((n + 1 : ℕ) : ℝ) + 2)) with hη₀def
  have hη₀pos : 0 < η₀ := by positivity
  have hrη : (((n + 1 : ℕ) : ℝ) + 2) * η₀ = lam / 8 := by
    rw [hη₀def, mul_div_assoc', div_eq_div_iff (by positivity) (by norm_num)]; ring
  set η : ℝ := min (min η₀ d) (t 0 / 2) with hηdef
  have hηpos : 0 < η := lt_min (lt_min hη₀pos hdpos) (by linarith)
  have hη1 : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ t 0 / 2 := min_le_right _ _
  refine ⟨d, hdpos, Metric.ball t η, Metric.ball_mem_nhds t hηpos,
    fun δ hδpos hδle t' ht' => ?_⟩
  have hδ1 : δ ≤ lam / 16 := hδle.trans hd1
  have hδ2 : δ ≤ 1 / 100000 := hδle.trans hd2
  have hδ3 : δ ≤ g / 16 := hδle.trans hd3
  have hc : ∀ i, |t' i - t i| ≤ η := fun i => (coord_lt_of_mem_ball hηpos ht' i).le
  have hc' : ∀ i, t' i ≤ t i + d := fun i => by
    linarith [le_abs_self (t' i - t i), hc i]
  have h0 := abs_le.mp (hc 0)
  have hsqL : SquareTests id (T₀ - lam) (List.ofFn t') := by
    refine squareTests_mono id ?_ (squareTests_ofFn_perturb hηpos.le hc hsq)
    have := mul_le_mul_of_nonneg_left hη1 hr2.le
    linarith
  rw [List.ofFn_succ] at hsqL ⊢
  refine legalLevel_of_threeMin (y := Y t + d) (z₃ := Z t + d) hδpos hδ2 (by linarith)
    (by linarith) (by linarith) ?_ ?_ (by linarith) ?_ ?_
    (ofFn_perturb_le (fun i => hc' i.succ) hts_y)
    (ofFn_tail_perturb_le (fun i => hc' i.succ) hts_z) (by linarith) (by linarith) hsqL
  · rw [hθ]; linarith
  · linarith
  · linarith
  · rw [hθ]; linarith

theorem MarkedTerm.Regular.z_continuousWithinAt {r : ℕ} {m : MarkedTerm r} {h : ℝ}
    (hreg : m.Regular h) {t : Fin r → ℝ} (ht : t ∈ m.D \ m.W) :
    ContinuousWithinAt m.z m.D t :=
  (hreg.z_cont t ht).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (hreg.walls_closed.isOpen_compl.mem_nhds ht.2))

/-- Rule (c) for one mark: second and third slots are residual primes, `Y = Z = z`
(cap `w(t₁, z, z)`). -/
theorem legalNear_three_rankOne {m : MarkedTerm 1} {h : ℝ} (hreg : m.Regular h)
    {upper : Bool} {t : Fin 1 → ℝ} (ht : t ∈ m.D \ m.W) {μ : ℝ}
    (hμ0 : t 0 < 25 / 128) (hT : m.T t < 3 / 5)
    (hw : m.T t ≤ threeW 1 (t 0) (m.z t) (m.z t)) (hμ : 0 < μ)
    (hsq : SquareTests id (m.T t - μ) (List.ofFn t)) :
    LegalNear 1 upper m.z (m.T t) t :=
  legalNear_three (n := 0) m.z m.z
    ⟨hreg.h_pos.trans_le ((hreg.mem t ht.1).2 0).1,
      hreg.h_pos.le.trans (hreg.cutoff t ht.1).1, le_rfl, le_rfl, by simp, by simp⟩
    hμ0 hT hw hμ hsq

/-- Rule (c) for two marks: `Y = t₂`, `Z = z` (cap `w(t₁, t₂, z)`). -/
theorem legalNear_three_rankTwo {m : MarkedTerm 2} {h : ℝ} (hreg : m.Regular h)
    {upper : Bool} {t : Fin 2 → ℝ} (ht : t ∈ m.D \ m.W) {μ : ℝ}
    (hμ0 : t 0 < 25 / 128) (hT : m.T t < 3 / 5)
    (hw : m.T t ≤ threeW 1 (t 0) (t 1) (m.z t)) (hμ : 0 < μ)
    (hsq : SquareTests id (m.T t - μ) (List.ofFn t)) :
    LegalNear 1 upper m.z (m.T t) t :=
  legalNear_three (n := 1) (fun t' => t' 1) m.z
    ⟨hreg.h_pos.trans_le ((hreg.mem t ht.1).2 0).1,
      hreg.h_pos.le.trans (hreg.cutoff t ht.1).1, (hreg.cutoff t ht.1).2 1, le_rfl,
      by simp, by simp⟩
    hμ0 hT hw hμ hsq

/-! ## Conversions to `Fin`-sum forms -/

/-- Square tests of the mark list in the `Fin`-sum form
`∑_{i<j} t_i + 2 t_j ≤ c` (eunha's `MarkSquares`, non-strict). -/
theorem squareTests_ofFn_iff : ∀ {r : ℕ} (t : Fin r → ℝ) (c : ℝ),
    SquareTests id c (List.ofFn t) ↔
      ∀ j : Fin r, (∑ i ∈ Finset.univ.filter (· < j), t i) + 2 * t j ≤ c
  | 0, t, c => by simp [SquareTests]
  | n + 1, t, c => by
    rw [List.ofFn_succ, Fin.forall_fin_succ]
    simp only [SquareTests, id]
    rw [squareTests_ofFn_iff (fun i : Fin n => t i.succ) (c - t 0)]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, lt_self_iff_false, if_false,
      Fin.not_lt_zero, Finset.sum_const_zero, zero_add, Fin.succ_pos, if_true,
      Fin.succ_lt_succ_iff]
    exact and_congr Iff.rfl (forall_congr' fun j =>
      ⟨fun h => by linarith, fun h => by linarith⟩)

/-- The selected-mark sum for a `Finset` of indices. -/
theorem selMarks_sum {r : ℕ} (I : Finset (Fin r)) (t : Fin r → ℝ) :
    (selMarks (fun i => decide (i ∈ I)) t).sum = ∑ i ∈ I, t i := by
  unfold selMarks
  rw [← List.sum_toFinset t ((List.nodup_finRange r).filter _)]
  congr 1
  ext i
  simp

end Goldbach1745928.V7.Transfer
