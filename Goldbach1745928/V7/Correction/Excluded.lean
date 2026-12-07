import Goldbach1745928.V7.Upper.Statement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# V7 §6: the excluded semiprimes from `FourMarkUpper`

`B_b(N)` (`excludedTriples b N`) counts prime triples `(p, r, q)` with
`p + r q = N` and `q^b < r ≤ q`. Take `κ = b / (2 (1 + b))`. Triples with
`r ≥ N^κ` are labelled pairs `(r, q)` with exponent vector in the closed set
`semiprimeSet b κ = {b t₁ ≤ t₀ ≤ t₁, κ ≤ t₀, κ ≤ t₁}`; the others have
`r q < N^{1/2}` and contribute `o(H_N)`. The simplex mass of the closed set is
`∫_{b/(1+b)}^{1/2} dt / (t (1 - t)) = log (1/b)` (V7 §6, last paragraph).
-/

open Finset MeasureTheory Filter
open scoped Topology

namespace Goldbach1745928.V7.Correction

open CorrectionGeometry CorrectionGeometry.ExactGrid Upper

/-- The closed exponent region of the excluded semiprimes, `t = (t_r, t_q)`. -/
def semiprimeSet (b κ : ℝ) : Set (Fin 2 → ℝ) :=
  {t | b * t 1 ≤ t 0 ∧ t 0 ≤ t 1 ∧ κ ≤ t 0 ∧ κ ≤ t 1}

theorem semiprimeSet_isClosed (b κ : ℝ) : IsClosed (semiprimeSet b κ) := by
  have c0 : Continuous fun t : Fin 2 → ℝ => t 0 := continuous_apply 0
  have c1 : Continuous fun t : Fin 2 → ℝ => t 1 := continuous_apply 1
  have cb : Continuous fun t : Fin 2 → ℝ => b * t 1 := continuous_const.mul c1
  have ck : Continuous fun _ : Fin 2 → ℝ => κ := continuous_const
  simp only [semiprimeSet, Set.ofPred_and]
  exact (isClosed_le cb c0).inter ((isClosed_le c0 c1).inter
    ((isClosed_le ck c0).inter (isClosed_le ck c1)))

theorem semiprimeSet_subset (b κ : ℝ) : semiprimeSet b κ ⊆ {t | ∀ i, κ ≤ t i} := by
  intro t ht i
  fin_cases i
  · exact ht.2.2.1
  · exact ht.2.2.2

/-- The geometric mass of the excluded semiprimes, V7 §6. -/
theorem semiprime_mass_integral {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1) :
    ∫ t in (b / (1 + b))..(1 / 2), 1 / (t * (1 - t)) = Real.log (1 / b) := by
  have h1b : 0 < 1 + b := by linarith
  have ha0 : 0 < b / (1 + b) := div_pos hb₀ h1b
  have hah : b / (1 + b) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h1b (by norm_num)]; linarith
  have hmem : ∀ x ∈ Set.uIcc (b / (1 + b)) (1 / 2), 0 < x ∧ x < 1 := by
    intro x hx
    rw [Set.uIcc_of_le hah] at hx
    exact ⟨ha0.trans_le hx.1, hx.2.trans_lt (by norm_num)⟩
  have hcongr : Set.EqOn (fun t : ℝ => 1 / (t * (1 - t))) (fun t => t⁻¹ - (-1) / (1 - t))
      (Set.uIcc (b / (1 + b)) (1 / 2)) := by
    intro x hx
    obtain ⟨h0, h1⟩ := hmem x hx
    have : (1 : ℝ) - x ≠ 0 := by linarith
    field_simp
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ x ∈ Set.uIcc (b / (1 + b)) (1 / 2),
      HasDerivAt (fun t => Real.log t - Real.log (1 - t)) (x⁻¹ - (-1) / (1 - x)) x := by
    intro x hx
    obtain ⟨h0, h1⟩ := hmem x hx
    exact (Real.hasDerivAt_log h0.ne').sub
      (((hasDerivAt_id' x).const_sub 1).log (by linarith))
  have hcont : ContinuousOn (fun t : ℝ => t⁻¹ - (-1) / (1 - t))
      (Set.uIcc (b / (1 + b)) (1 / 2)) := by
    apply ContinuousOn.sub
    · exact continuousOn_id.inv₀ fun x hx => (hmem x hx).1.ne'
    · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun x hx => by have := (hmem x hx).2; simp; linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have e1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have e2 : (1 : ℝ) - b / (1 + b) = 1 / (1 + b) := by field_simp; ring
  simp only [e1, e2]
  rw [Real.log_div hb₀.ne' h1b.ne', Real.log_div one_ne_zero h1b.ne']
  simp only [one_div, Real.log_one, Real.log_inv]
  ring

/-- The simplex mass of `semiprimeSet b κ` for `κ ≤ b / (1 + b)`. -/
theorem simplexMass_semiprimeSet {b κ : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1)
    (hκ : κ ≤ b / (1 + b)) : simplexMass 1 (semiprimeSet b κ) = Real.log (1 / b) := by
  have h1b : 0 < 1 + b := by linarith
  have hah : b / (1 + b) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h1b (by norm_num)]; linarith
  have hset : {t : Fin 1 → ℝ | simplexCoordinates t ∈ semiprimeSet b κ} =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (b / (1 + b)) (1 / 2) := by
    ext t
    have e0 : (simplexCoordinates t) 0 = t 0 := by simp [simplexCoordinates, Fin.snoc]
    have e1 : (simplexCoordinates t) 1 = 1 - t 0 := by
      simp [simplexCoordinates, Fin.snoc]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.funUnique_apply,
      Set.mem_Icc, semiprimeSet, e0, e1]
    change _ ↔ b / (1 + b) ≤ t 0 ∧ t 0 ≤ 1 / 2
    rw [div_le_iff₀ h1b]
    constructor
    · rintro ⟨h1, h2, -, -⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      have hk1 : κ ≤ t 0 := hκ.trans ((div_le_iff₀ h1b).mpr h1)
      refine ⟨by linarith, by linarith, hk1, by linarith⟩
  have hint : ∀ t : Fin 1 → ℝ, reciprocalDensity t =
      (fun y : ℝ => 1 / (y * (1 - y))) (MeasurableEquiv.funUnique (Fin 1) ℝ t) := by
    intro t
    simp only [reciprocalDensity, Fin.prod_univ_one, Fin.sum_univ_one,
      MeasurableEquiv.funUnique_apply]
    rw [one_div_mul_one_div]
    rfl
  unfold simplexMass
  rw [hset]
  simp_rw [hint]
  have key := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (fun y : ℝ => 1 / (y * (1 - y))) (Set.Icc (b / (1 + b)) (1 / 2))
  refine key.trans ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hah]
  exact semiprime_mass_integral hb₀ hb₁.le

/-- An ordered prime factorization `r ≤ q` of a semiprime is unique. -/
theorem pair_unique {r q s t : ℕ} (hr : r.Prime) (hq : q.Prime) (hs : s.Prime)
    (ht : t.Prime) (hrq : r ≤ q) (hst : s ≤ t) (h : r * q = s * t) : r = s ∧ q = t := by
  have h1 : r = s ∨ r = t := by
    have hd : r ∣ s * t := h ▸ dvd_mul_right r q
    rcases (Nat.Prime.dvd_mul hr).mp hd with h' | h'
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hs).mp h')
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr ht).mp h')
  have h2 : s = r ∨ s = q := by
    have hd : s ∣ r * q := h.symm ▸ dvd_mul_right s t
    rcases (Nat.Prime.dvd_mul hs).mp hd with h' | h'
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hs hr).mp h')
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hs hq).mp h')
  have key : r = s := by
    rcases h1 with h1 | h1
    · exact h1
    · rcases h2 with h2 | h2
      · exact h2.symm
      · omega
  subst key
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hr.pos h⟩

/-- Counting: triples with `r ≥ N^κ` inject into labelled pairs; the rest have
`p > N - N^{κ (1 + 1/b)}`. -/
theorem excludedTriples_card_le {b κ : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) (_hκ : 0 < κ)
    {N : ℕ} (hN : 2 ≤ N) :
    ((excludedTriples b N).card : ℝ) ≤
      (productTuples 2 (semiprimeSet b κ) N).card + ((N : ℝ) ^ (κ * (1 + 1 / b)) + 1) := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  set T := excludedTriples b N with hT
  set big := T.filter fun x => (N : ℝ) ^ κ ≤ (x.2.1 : ℝ) with hbigdef
  set small := T.filter fun x => ¬ (N : ℝ) ^ κ ≤ (x.2.1 : ℝ) with hsmalldef
  have hcover : T ⊆ big ∪ small := by
    intro x hx
    by_cases h : (N : ℝ) ^ κ ≤ (x.2.1 : ℝ)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, h⟩)
  have hTcard : T.card ≤ big.card + small.card :=
    (card_le_card hcover).trans (card_union_le _ _)
  have hbig : big.card ≤ (productTuples 2 (semiprimeSet b κ) N).card := by
    refine card_le_card_of_injOn (fun x => (x.1, ![x.2.1, x.2.2])) ?_ ?_
    · rintro ⟨p, r, q⟩ hx
      simp only [hbigdef, hT, excludedTriples, coe_filter, mem_filter, mem_product,
        mem_range, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨⟨hpN, hrN, hqN⟩, hp, hr, hq, hsum, hbad, hrq⟩, hbg⟩ := hx
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
      simp only [productTuples, coe_filter, mem_product, mem_range,
        Fintype.mem_piFinset, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_ofPred_eq]
      refine ⟨⟨hpN, fun i => ?_⟩, hp, fun i => ?_, by omega, ?_⟩
      · fin_cases i <;> simp <;> omega
      · fin_cases i <;> simpa
      · simp only [semiprimeSet, exponentVector, Set.mem_ofPred_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have hlogq : b * Real.log q < Real.log r := by
          rw [← Real.log_rpow hq0]; exact Real.log_lt_log (Real.rpow_pos_of_pos hq0 b) hbad
        have hlogrq : Real.log r ≤ Real.log q := Real.log_le_log hr0 (by exact_mod_cast hrq)
        have hlogk : κ * Real.log N ≤ Real.log r := by
          rw [← Real.log_rpow hNpos]
          exact Real.log_le_log (Real.rpow_pos_of_pos hNpos κ) hbg
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlogq.le hL.le
        · exact div_le_div_of_nonneg_right hlogrq hL.le
        · rw [le_div_iff₀ hL]; exact hlogk
        · rw [le_div_iff₀ hL]; linarith
    · rintro ⟨p, r, q⟩ _ ⟨p', r', q'⟩ _ hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨rfl, h⟩ := hxy
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      subst h0 h1
      rfl
  set θ := κ * (1 + 1 / b) with hθ
  set f := ⌊(N : ℝ) ^ θ⌋₊ with hf
  have hsmall : small.card ≤ f := by
    have hIco : (Ico (N - f) N).card ≤ f := by rw [Nat.card_Ico]; omega
    refine le_trans (card_le_card_of_injOn (fun x => x.1) ?_ ?_) hIco
    · rintro ⟨p, r, q⟩ hx
      simp only [hsmalldef, hT, excludedTriples, coe_filter, mem_filter, mem_product,
        mem_range, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨⟨hpN, hrN, hqN⟩, hp, hr, hq, hsum, hbad, hrq⟩, hsm⟩ := hx
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
      have hr' : (r : ℝ) < (N : ℝ) ^ κ := lt_of_not_ge hsm
      have hqb : (q : ℝ) ^ b < (N : ℝ) ^ κ := hbad.trans hr'
      have hq' : (q : ℝ) < (N : ℝ) ^ (κ * b⁻¹) := by
        have := Real.rpow_lt_rpow (Real.rpow_nonneg hq0.le b) hqb (inv_pos.mpr hb₀)
        rwa [Real.rpow_rpow_inv hq0.le hb₀.ne', ← Real.rpow_mul hNpos.le] at this
      have hprod : ((r * q : ℕ) : ℝ) ≤ (N : ℝ) ^ θ := by
        have h2 := mul_lt_mul'' hr' hq' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        rw [← Real.rpow_add hNpos] at h2
        have e : κ + κ * b⁻¹ = θ := by rw [hθ]; ring
        rw [e] at h2
        push_cast
        exact h2.le
      have hfl : r * q ≤ f := Nat.le_floor hprod
      simp only [coe_Ico, Set.mem_Ico]
      constructor <;> omega
    · rintro ⟨p, r, q⟩ hx ⟨p', r', q'⟩ hy (hpp : p = p')
      subst hpp
      simp only [hsmalldef, hT, excludedTriples, coe_filter, mem_filter, mem_product,
        mem_range, Set.mem_ofPred_eq] at hx hy
      obtain ⟨⟨_, _, hr, hq, hsum, _, hrq⟩, _⟩ := hx
      obtain ⟨⟨_, _, hr', hq', hsum', _, hrq'⟩, _⟩ := hy
      obtain ⟨rfl, rfl⟩ := pair_unique hr hq hr' hq' hrq hrq' (by omega)
      rfl
  have hfle : (f : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (Real.rpow_nonneg hNpos.le θ)
  have h1 : (T.card : ℝ) ≤ big.card + small.card := by exact_mod_cast hTcard
  have h2 : (big.card : ℝ) ≤ (productTuples 2 (semiprimeSet b κ) N).card := by
    exact_mod_cast hbig
  have h3 : (small.card : ℝ) ≤ f := by exact_mod_cast hsmall
  linarith

/-- The trivially bounded small products are `o(H_N)`. -/
theorem sqrt_div_H_tendsto_zero :
    Tendsto (fun N : ℕ => ((N : ℝ) ^ (1 / 2 : ℝ) + 1) / H N) atTop (𝓝 0) := by
  have hc0 : 0 < universalFactor := universalFactor_pos
  have hg : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have hg2 : Tendsto (fun x : ℝ => 2 / universalFactor * (Real.log x / x ^ (1 / 4 : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    simpa using (hg.pow 2).const_mul (2 / universalFactor)
  refine squeeze_zero' ?_ ?_ (hg2.comp tendsto_natCast_atTop_atTop)
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact div_nonneg (by positivity) (H_pos hN).le
  · filter_upwards [eventually_ge_atTop 2] with N hN
    simp only [Function.comp]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hNpos : (0 : ℝ) < N := by linarith
    set s := (N : ℝ) ^ (1 / 2 : ℝ) with hsdef
    have hs : s * s = N := by
      rw [hsdef, ← Real.rpow_add hNpos]; norm_num
    have hs1 : 1 ≤ s := Real.one_le_rpow hN1 (by norm_num)
    have h4 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num [hsdef]
    have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hsing := universalFactor_le_singularFactor N
    have hH : universalFactor * N / Real.log N ^ 2 ≤ H N := by
      unfold H
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsing hNpos.le)
        (sq_nonneg _)
    rw [div_pow, h4]
    calc (s + 1) / H N ≤ (s + 1) / (universalFactor * N / Real.log N ^ 2) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) hH
      _ = (s + 1) * Real.log N ^ 2 / (universalFactor * (s * s)) := by
          rw [hs]; field_simp
      _ ≤ (s + s) * Real.log N ^ 2 / (universalFactor * (s * s)) := by
          gcongr
      _ = 2 / universalFactor * (Real.log N ^ 2 / s) := by
          field_simp; ring

/-- **V7 §6, excluded semiprimes**, for every exponent `0 < b < 1`. -/
theorem excludedSemiprimes_of_upper_at (hU : FourMarkUpper) {b : ℝ} (hb₀ : 0 < b)
    (hb₁ : b < 1) :
    AsymptoticUpper (excludedNormalizedAt b) (refinedK * Real.log (1 / b)) := by
  set κ : ℝ := b / (2 * (1 + b)) with hκdef
  have h1b : 0 < 1 + b := by linarith
  have hκ : 0 < κ := by positivity
  have hκle : κ ≤ b / (1 + b) := by
    rw [hκdef, div_le_div_iff₀ (by positivity) h1b]; nlinarith
  have hθ : κ * (1 + 1 / b) = 1 / 2 := by
    rw [hκdef]; field_simp; ring
  have hup := hU 1 (by norm_num) κ hκ (semiprimeSet b κ) (semiprimeSet_isClosed b κ)
    (semiprimeSet_subset b κ)
  rw [simplexMass_semiprimeSet hb₀ hb₁ hκle] at hup
  intro ε hε
  obtain ⟨n₁, hn₁⟩ := hup (ε / 2) (by linarith)
  have hsmall := (sqrt_div_H_tendsto_zero.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp hsmall
  refine ⟨max 2 (max n₁ n₂), fun N hN he => ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hH := H_pos hN2
  have h1 := hn₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) he
  have h2 := hn₂ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hc := excludedTriples_card_le hb₀ hb₁ hκ hN2
  rw [hθ] at hc
  unfold excludedNormalizedAt
  unfold productNormalized at h1
  have hsplit : ((excludedTriples b N).card : ℝ) / H N ≤
      ((productTuples 2 (semiprimeSet b κ) N).card : ℝ) / H N +
        ((N : ℝ) ^ (1 / 2 : ℝ) + 1) / H N := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hc hH.le
  have h2' : ((N : ℝ) ^ (1 / 2 : ℝ) + 1) / H N < ε / 2 := h2
  linarith

/-- The field `excludedSemiprimes` of `RefinedAnalyticBounds refinedExponent`. -/
theorem excludedSemiprimes_of_upper (hU : FourMarkUpper) :
    AsymptoticUpper (excludedNormalizedAt refinedExponent)
      (refinedK * Real.log (1 / refinedExponent)) :=
  excludedSemiprimes_of_upper_at hU (by norm_num [refinedExponent])
    (by norm_num [refinedExponent])

end Goldbach1745928.V7.Correction
