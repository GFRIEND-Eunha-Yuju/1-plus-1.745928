import Goldbach1745928.V7.Upper.BoxCover1

/-!
# BoxCover, part 4: the multiplicative grid of original boxes

For a ratio `r > 1`, the box of index `J` is `∏ [⌈r^{Jᵢ}⌉, ⌈r^{Jᵢ+1}⌉)`; a natural
`x ≥ 1` lies in the `j`-th interval iff `j = ⌊log x / log r⌋`.
-/

open Finset MeasureTheory Set Filter

namespace Goldbach1745928.V7.Upper.BoxCover

open Transfer

/-- Grid index of a natural number. -/
noncomputable def gidx (r : ℝ) (x : ℕ) : ℕ := ⌊Real.log x / Real.log r⌋₊

/-- Grid index of a tuple. -/
noncomputable def gidxv {k : ℕ} (r : ℝ) (ℓ : Fin k → ℕ) : Fin k → ℕ := fun i => gidx r (ℓ i)

/-- The grid box of index `J`. -/
noncomputable def gbox {k : ℕ} (r : ℝ) (J : Fin k → ℕ) : Box k :=
  ⟨fun i => ⌈r ^ J i⌉₊, fun i => ⌈r ^ (J i + 1)⌉₊⟩

theorem gidx_log {r : ℝ} (hr : 1 < r) {x : ℕ} (hx : 1 ≤ x) :
    (gidx r x : ℝ) * Real.log r ≤ Real.log x ∧
      Real.log x < ((gidx r x : ℝ) + 1) * Real.log r := by
  have hlr : 0 < Real.log r := Real.log_pos hr
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  have h0 : 0 ≤ Real.log x / Real.log r := div_nonneg hlx hlr.le
  refine ⟨?_, ?_⟩
  · have := Nat.floor_le h0
    rw [le_div_iff₀ hlr] at this
    exact this
  · have := Nat.lt_floor_add_one (Real.log x / Real.log r)
    rw [div_lt_iff₀ hlr] at this
    exact this

theorem gidx_eq_iff {r : ℝ} (hr : 1 < r) {x : ℕ} (hx : 1 ≤ x) (J : ℕ) :
    gidx r x = J ↔ r ^ J ≤ (x : ℝ) ∧ (x : ℝ) < r ^ (J + 1) := by
  have hlr : 0 < Real.log r := Real.log_pos hr
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hr0 : 0 < r := by linarith
  unfold gidx
  rw [Nat.floor_eq_iff (div_nonneg hlx hlr.le), le_div_iff₀ hlr, div_lt_iff₀ hlr,
    ← Real.log_le_log_iff (by positivity) hx0, ← Real.log_lt_log_iff hx0 (by positivity),
    Real.log_pow, Real.log_pow]
  push_cast
  rfl

theorem gidx_spec {r : ℝ} (hr : 1 < r) {x : ℕ} (hx : 1 ≤ x) :
    r ^ gidx r x ≤ (x : ℝ) ∧ (x : ℝ) < r ^ (gidx r x + 1) :=
  (gidx_eq_iff hr hx _).1 rfl

theorem mem_gbox_tuples {k : ℕ} {r : ℝ} (hr : 1 < r) {J ℓ : Fin k → ℕ} :
    ℓ ∈ (gbox r J).tuples ↔ (∀ i, (ℓ i).Prime) ∧ gidxv r ℓ = J := by
  simp only [Box.tuples, gbox, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_Ico,
    funext_iff, gidxv, Nat.ceil_le, Nat.lt_ceil]
  constructor
  · intro h
    refine ⟨fun i => (h i).2, fun i => ?_⟩
    exact (gidx_eq_iff hr (h i).2.one_lt.le _).2 (h i).1
  · rintro ⟨hp, hJ⟩ i
    exact ⟨(gidx_eq_iff hr (hp i).one_lt.le _).1 (hJ i), hp i⟩

theorem gbox_admissible {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 11) {κ B r : ℝ} {N : ℕ}
    (hr1 : 1 < r) (hr2 : r ≤ 2) {ℓ : Fin k → ℕ} (hℓ : ∀ i, (ℓ i).Prime)
    (hκ : ∀ i, 2 * (N : ℝ) ^ κ ≤ ℓ i)
    (hlow : 2 ^ k * (N : ℝ) / Real.log N ^ B ≤ ∏ i, (ℓ i : ℝ))
    (hhigh : r ^ k * ∏ i, (ℓ i : ℝ) ≤ N) :
    (gbox r (gidxv r ℓ)).Admissible κ B N := by
  have hr0 : 0 < r := by linarith
  set P : Fin k → ℝ := fun i => r ^ gidxv r ℓ i with hP
  have hP0 : ∀ i, 0 < P i := fun i => by positivity
  have hPl : ∀ i, P i ≤ ℓ i := fun i => (gidx_spec hr1 (hℓ i).one_lt.le).1
  have hlP : ∀ i, (ℓ i : ℝ) < r * P i := fun i => by
    have := (gidx_spec hr1 (hℓ i).one_lt.le).2
    simp only [hP, gidxv]
    rw [pow_succ] at this
    linarith
  have hprodr : ∀ f : Fin k → ℝ, ∏ i, (r * f i) = r ^ k * ∏ i, f i := fun f => by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨hk1, hk, P, fun i => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have := hκ i
    have := hlP i
    nlinarith [hP0 i]
  · exact Nat.le_ceil _
  · show ((⌈r ^ (gidxv r ℓ i + 1)⌉₊ : ℕ) : ℝ) ≤ 2 * P i + 1
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ r ^ (gidxv r ℓ i + 1) by positivity)
    have h2 : r ^ (gidxv r ℓ i + 1) = r * P i := by simp only [hP]; ring
    rw [h2] at h1 ⊢
    nlinarith [hP0 i]
  · have h1 : ∏ i, (ℓ i : ℝ) ≤ r ^ k * ∏ i, P i := by
      rw [← hprodr]
      exact Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => (hlP i).le)
    have h2 : r ^ k * ∏ i, P i ≤ 2 ^ k * ∏ i, P i :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le hr2 k)
        (Finset.prod_nonneg fun i _ => (hP0 i).le)
    have h3 : (0 : ℝ) < 2 ^ k := by positivity
    have : 2 ^ k * ((N : ℝ) / Real.log N ^ B) ≤ 2 ^ k * ∏ i, P i := by
      rw [← mul_div_assoc]; linarith
    exact le_of_mul_le_mul_left this h3
  · intro p hp
    have hp' := (mem_gbox_tuples hr1).1 hp
    have hlt : ∀ i, (p i : ℝ) < r * ℓ i := fun i => by
      have h := (gidx_spec hr1 (hp'.1 i).one_lt.le).2
      have hJ : gidx r (p i) = gidxv r ℓ i := congrFun hp'.2 i
      rw [hJ, pow_succ] at h
      have := hPl i
      have : r ^ gidxv r ℓ i * r ≤ r * ℓ i := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left this hr0.le
      linarith
    have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
    have h1 : ∏ i, (p i : ℝ) < ∏ i, (r * ℓ i) :=
      Finset.prod_lt_prod_of_nonempty (fun i _ => by
        exact_mod_cast (hp'.1 i).pos) (fun i _ => hlt i) hne
    rw [hprodr] at h1
    have : ((∏ i, p i : ℕ) : ℝ) < N := by push_cast; linarith
    exact_mod_cast this

theorem card_image_gidxv_le {k : ℕ} {r : ℝ} (hr : 1 < r) {N : ℕ} (s : Finset (Fin k → ℕ))
    (hs : ∀ ℓ ∈ s, ∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ N) :
    ((s.image (gidxv r)).card : ℝ) ≤ (Real.log N / Real.log r + 1) ^ k := by
  have hlr : 0 < Real.log r := Real.log_pos hr
  set M := ⌊Real.log N / Real.log r⌋₊
  have hsub : s.image (gidxv r) ⊆ Fintype.piFinset fun _ : Fin k => range (M + 1) := by
    intro J hJ
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 hJ
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    apply div_le_div_of_nonneg_right _ hlr.le
    exact Real.log_le_log (by exact_mod_cast (hs ℓ hℓ i).1) (by exact_mod_cast (hs ℓ hℓ i).2)
  have hc := Finset.card_le_card hsub
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
    Fintype.card_fin] at hc
  have h0 : 0 ≤ Real.log N / Real.log r := div_nonneg (Real.log_natCast_nonneg N) hlr.le
  calc ((s.image (gidxv r)).card : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast hc
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith [Nat.floor_le h0]

/-- The tuples of the kept boxes lie in the slightly thickened tuple set. -/
theorem sum_card_gbox_le {k : ℕ} {r : ℝ} (hr : 1 < r) {N : ℕ} (hN : 2 ≤ N)
    {a b : Fin k → ℝ} {η : ℝ} (hη : Real.log r / Real.log N ≤ η) (Js : Finset (Fin k → ℕ))
    (hJs : ∀ J ∈ Js, (∃ ℓ, (∀ i, (ℓ i).Prime) ∧ exponentVector N ℓ ∈ Icc a b ∧ gidxv r ℓ = J) ∧
      ∀ p ∈ (gbox r J).tuples, ∏ i, p i < N) :
    ∑ J ∈ Js, (gbox r J).card ≤
      ((tupleSet k (fun i => a i - η) (fun i => b i + η) N).card : ℝ) := by
  classical
  have hlr : 0 < Real.log r := Real.log_pos hr
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hdisj : (Js : Set (Fin k → ℕ)).PairwiseDisjoint fun J => (gbox r J).tuples := by
    intro J _ J' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    exact hne (((mem_gbox_tuples hr).1 h1).2.symm.trans ((mem_gbox_tuples hr).1 h2).2)
  have hsum : ∑ J ∈ Js, (gbox r J).card = ((Js.biUnion fun J => (gbox r J).tuples).card : ℝ) := by
    rw [Finset.card_biUnion hdisj]
    push_cast
    rfl
  rw [hsum]
  norm_cast
  apply Finset.card_le_card
  intro p hp
  obtain ⟨J, hJ, hpJ⟩ := Finset.mem_biUnion.1 hp
  obtain ⟨⟨ℓ, hℓ, hexp, hℓJ⟩, hprod⟩ := hJs J hJ
  obtain ⟨hpp, hpJ'⟩ := (mem_gbox_tuples hr).1 hpJ
  have hpN := hprod p hpJ
  have hpos : 0 < ∏ i, p i := Finset.prod_pos fun i _ => (hpp i).pos
  simp only [tupleSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun i => lt_of_le_of_lt
    (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) hpN, hpp, hpN, ?_⟩
  rw [Set.mem_Icc] at hexp ⊢
  have key : ∀ i, |Real.log (p i) - Real.log (ℓ i)| ≤ Real.log r := fun i => by
    have h1 := gidx_log hr (hpp i).one_lt.le
    have h2 := gidx_log hr (hℓ i).one_lt.le
    have e1 : gidx r (p i) = J i := congrFun hpJ' i
    have e2 : gidx r (ℓ i) = J i := congrFun hℓJ i
    rw [e1] at h1
    rw [e2] at h2
    rw [abs_le]
    constructor <;> nlinarith
  have key2 : ∀ i, |exponentVector N p i - exponentVector N ℓ i| ≤ η := fun i => by
    simp only [exponentVector]
    rw [← sub_div, abs_div, abs_of_pos hlN]
    exact (div_le_div_of_nonneg_right (key i) hlN.le).trans hη
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := hexp.1 i
    have := (abs_le.1 (key2 i)).1
    linarith
  · have := hexp.2 i
    have := (abs_le.1 (key2 i)).2
    linarith

end Goldbach1745928.V7.Upper.BoxCover
