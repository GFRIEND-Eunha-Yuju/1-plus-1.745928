import Goldbach1745928.V7.Lichtman.Lemma44Rankin

/-!
# Proof of `SmoothModuliRecip` (Rankin's trick)

For `q ∼ Q` write `q = t·s` with `s = sm(q; z)` and `t` the `z`-rough part. If `s > y`, then
`1/φ(q) ≤ y^{-η} · (s^η/φ(s)) · 1/φ(t)`, so summing,
`∑ 1/φ(q) ≤ y^{-η} (∑_{s smooth} s^η/φ(s)) (∑_{t ≤ 2Q} 1/φ(t))`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem smoothPart_ne_zero (n : ℕ) (z : ℝ) : smoothPart n z ≠ 0 := by
  unfold smoothPart
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  rw [Finset.mem_filter, Nat.support_factorization] at hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp.1).ne_zero

theorem smoothPart_mem_smoothNumbers (n : ℕ) (z : ℝ) :
    smoothPart n z ∈ Nat.smoothNumbers (⌊z⌋₊ + 1) := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hdvd
  have hpz := smoothPart_primeFactors_le n z p hp hdvd
  have : p ≤ ⌊z⌋₊ := Nat.le_floor hpz
  omega

theorem rough_smooth_coprime (n : ℕ) (z : ℝ) :
    Nat.Coprime (roughPart n z) (smoothPart n z) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have a := roughPart_allPrimeFactorsGt n z p hp h1
  have b := smoothPart_primeFactors_le n z p hp h2
  linarith

/-- Pointwise Rankin bound: if `s = sm(q;z) > y > 0` and `η ≥ 0`, then
`1/φ(q) ≤ (y^η)⁻¹ · rankinF η s · (1/φ(t))`. -/
theorem inv_totient_le_rankin {q : ℕ} (hq : q ≠ 0) (z : ℝ) {y η : ℝ} (hy : 0 < y)
    (hη : 0 ≤ η) (hs : y < (smoothPart q z : ℝ)) :
    (1 : ℝ) / q.totient ≤
      (y ^ η)⁻¹ * rankinF η (smoothPart q z) * (1 / (roughPart q z).totient) := by
  set s := smoothPart q z
  set t := roughPart q z
  have hts : t * s = q := rough_mul_smooth q hq z
  have hcop : t.Coprime s := rough_smooth_coprime q z
  have hs0 : s ≠ 0 := smoothPart_ne_zero q z
  have ht0 : t ≠ 0 := by rintro h; rw [h, zero_mul] at hts; exact hq hts.symm
  have hφs : (0 : ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs0)
  have hφt : (0 : ℝ) < t.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero ht0)
  have hφq : (q.totient : ℝ) = t.totient * s.totient := by
    rw [← hts, Nat.totient_mul hcop, Nat.cast_mul]
  have hyη : 0 < y ^ η := Real.rpow_pos_of_pos hy η
  have hsη : y ^ η ≤ (s : ℝ) ^ η := Real.rpow_le_rpow hy.le hs.le hη
  unfold rankinF
  rw [hφq]
  rw [show (y ^ η)⁻¹ * ((s : ℝ) ^ η / s.totient) * (1 / t.totient) =
      ((s : ℝ) ^ η / y ^ η) * (1 / (t.totient * s.totient)) by field_simp]
  have h1 : 1 ≤ (s : ℝ) ^ η / y ^ η := by rw [le_div_iff₀ hyη]; linarith
  have h2 : 0 ≤ 1 / ((t.totient : ℝ) * s.totient) := by positivity
  nlinarith

/-- Summed Rankin bound over a finite set of moduli with large smooth part. -/
theorem sum_inv_totient_smooth_le {F : Finset ℕ} (hF0 : ∀ q ∈ F, q ≠ 0) (T : ℕ)
    (hT : ∀ q ∈ F, q ≤ T) {z y η : ℝ} (hy : 0 < y) (hη : 0 ≤ η) (hη2 : η ≤ 1 / 2)
    (hz : 1 ≤ z) (hηz : η * Real.log z ≤ 1)
    (hs : ∀ q ∈ F, y < (smoothPart q z : ℝ)) :
    ∑ q ∈ F, (1 : ℝ) / q.totient ≤
      (y ^ η)⁻¹ * (∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 + 24 / (p : ℝ))) *
        AnalyticNumberTheory.LargeSieve.conductorHarmonicFactor T ^ 2 := by
  set f : ℕ → ℝ := rankinF η
  set g : ℕ → ℝ := fun t => 1 / (t.totient : ℝ)
  set φ : ℕ → ℕ × ℕ := fun q => (smoothPart q z, roughPart q z)
  have hinj : Set.InjOn φ F := by
    intro a ha b hb hab
    simp only [φ, Prod.mk.injEq] at hab
    rw [← rough_mul_smooth a (hF0 a ha) z, ← rough_mul_smooth b (hF0 b hb) z, hab.1, hab.2]
  have hg0 : ∀ t, 0 ≤ g t := fun t => by positivity
  have hf0 : ∀ s, 0 ≤ f s := fun s => rankinF_nonneg η s
  have hc0 : 0 ≤ (y ^ η)⁻¹ := by positivity
  have step1 : ∑ q ∈ F, (1 : ℝ) / q.totient ≤
      ∑ q ∈ F, (y ^ η)⁻¹ * (f (φ q).1 * g (φ q).2) := by
    refine Finset.sum_le_sum (fun q hq => ?_)
    have := inv_totient_le_rankin (hF0 q hq) z hy hη (hs q hq)
    simp only [f, g, φ]
    linarith [this, mul_assoc ((y ^ η)⁻¹) (rankinF η (smoothPart q z))
      (1 / ((roughPart q z).totient : ℝ))]
  have step2 : ∑ q ∈ F, (f (φ q).1 * g (φ q).2) =
      ∑ p ∈ F.image φ, f p.1 * g p.2 :=
    (Finset.sum_image (f := fun p : ℕ × ℕ => f p.1 * g p.2) hinj).symm
  have hsub : F.image φ ⊆ (F.image (fun q => smoothPart q z)) ×ˢ Finset.Icc 1 T := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_product, Finset.mem_Icc]
    refine ⟨Finset.mem_image_of_mem _ hq, ?_, ?_⟩
    · apply Nat.pos_of_ne_zero
      intro h0
      have := rough_mul_smooth q (hF0 q hq) z
      simp only [φ] at h0
      rw [h0, zero_mul] at this
      exact hF0 q hq this.symm
    · have h1 := rough_mul_smooth q (hF0 q hq) z
      have h2 := smoothPart_ne_zero q z
      have : roughPart q z ≤ q := by
        calc roughPart q z ≤ roughPart q z * smoothPart q z :=
              Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h2)
          _ = q := h1
      exact this.trans (hT q hq)
  have step3 : ∑ p ∈ F.image φ, f p.1 * g p.2 ≤
      (∑ s ∈ F.image (fun q => smoothPart q z), f s) * ∑ t ∈ Finset.Icc 1 T, g t := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => mul_nonneg (hf0 _) (hg0 _))
  have hS : (∑ s ∈ F.image (fun q => smoothPart q z), f s) ≤
      ∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 + 24 / (p : ℝ)) := by
    apply rankin_smooth_sum_le hη2 hz hηz hη
    intro s hs'
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hs'
    exact smoothPart_mem_smoothNumbers q z
  have hTsum : ∑ t ∈ Finset.Icc 1 T, g t ≤
      AnalyticNumberTheory.LargeSieve.conductorHarmonicFactor T ^ 2 := by
    have := AnalyticNumberTheory.LargeSieve.sum_inv_totient_le_harmonic_sq T
    simpa only [g, one_div] using this
  rw [← Finset.mul_sum, step2] at step1
  refine step1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (step3.trans ?_) hc0
  exact mul_le_mul hS hTsum (Finset.sum_nonneg (fun t _ => hg0 t))
    (Finset.prod_nonneg (fun p _ => by positivity))

/-- Eventual size conditions on `L = log x`, `LL = log log x`. -/
theorem eventually_smoothModuli_conditions (A : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, 26 + A ≤ Real.log (Real.log x) ∧
      3 * Real.log (Real.log x) ^ 3 ≤ Real.log x ∧ 2 ≤ Real.log x ∧ 1 ≤ x := by
  have hlog := Real.tendsto_log_atTop
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, 26 + A ≤ Real.log (Real.log x) :=
    (hlog.comp hlog).eventually (Filter.eventually_ge_atTop _)
  have hO := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / 3) (by norm_num)
  have h2' : ∀ᶠ L : ℝ in Filter.atTop, 3 * Real.log L ^ 3 ≤ L := by
    filter_upwards [hO, Filter.eventually_ge_atTop 0] with L hL hL0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg hL0] at hL
    have := le_abs_self (Real.log L ^ 3)
    linarith
  have h2 := hlog.eventually h2'
  have h3 := hlog.eventually (Filter.eventually_ge_atTop (2 : ℝ))
  filter_upwards [h1, h2, h3, Filter.eventually_ge_atTop (1 : ℝ)] with x a b c d
  exact ⟨a, b, c, d⟩

/-- Final numerical inequality: `e^{-LL²} (L/c)^{24} (2L)² ≤ (4/c^{24}) / L^A`. -/
theorem smoothModuli_numeric {A L c : ℝ} (hc : 0 < c) (hL : 1 < L)
    (hLL : 26 + A ≤ Real.log L) :
    Real.exp (-(Real.log L ^ 2)) * (L / c) ^ 24 * (2 * L) ^ 2 ≤ 4 / c ^ 24 / L ^ A := by
  have hL0 : 0 < L := by linarith
  set ℓ := Real.log L
  have hℓ : 0 < ℓ := Real.log_pos hL
  have hLe : L = Real.exp ℓ := (Real.exp_log hL0).symm
  have hA : L ^ A = Real.exp (ℓ * A) := by rw [Real.rpow_def_of_pos hL0]
  have h26 : L ^ (26 : ℕ) = Real.exp (26 * ℓ) := by
    rw [hLe, ← Real.exp_nat_mul]; norm_num
  have e1 : Real.exp (-(ℓ ^ 2)) * (L / c) ^ 24 * (2 * L) ^ 2 =
      4 / c ^ 24 * (L ^ (26 : ℕ) * Real.exp (-(ℓ ^ 2))) := by
    field_simp; ring
  rw [e1, div_div]
  rw [show 4 / (c ^ 24 * L ^ A) = (4 / c ^ 24) * (1 / L ^ A) by field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [h26, hA, ← Real.exp_add, one_div, ← Real.exp_neg, Real.exp_le_exp]
  nlinarith

/-- **`SmoothModuliRecip`** (Rankin's trick + Mertens). -/
theorem smoothModuliRecip : SmoothModuliRecip := by
  intro A hA
  obtain ⟨cpp, hcpp, hP⟩ := MathlibNt.SieveTheory.MertensTheorem.primeProduct_lower_bound
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (eventually_smoothModuli_conditions A)
  refine ⟨4 / cpp ^ 24, X₀, fun x hx Q hQ hQx => ?_⟩
  obtain ⟨hLL, hL3, hL2, hx1⟩ := hX₀ x hx
  set L := Real.log x with hLdef
  set ℓ := Real.log L with hℓdef
  have hx0 : 0 < x := by linarith
  have hℓ : 0 < ℓ := by linarith
  have hℓ3 : 0 < ℓ ^ 3 := by positivity
  have hL0 : 0 < L := by linarith
  set z := z0 x with hz
  set y := x ^ (1 / ℓ) with hy
  have hlogz : Real.log z = L / ℓ ^ 3 := by
    rw [hz, z0, Real.log_rpow hx0]; ring
  have hlogz3 : 3 ≤ Real.log z := by rw [hlogz, le_div_iff₀ hℓ3]; linarith
  have hlogy : Real.log y = L / ℓ := by rw [hy, Real.log_rpow hx0]; ring
  set η := 1 / Real.log z with hη
  have hηpos : 0 ≤ η := by positivity
  have hη2 : η ≤ 1 / 2 := by
    rw [hη, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hz0 : 0 < z := by rw [hz, z0]; positivity
  have hzexp : Real.exp 3 ≤ z := by
    rw [← Real.exp_log hz0]; exact Real.exp_le_exp.mpr hlogz3
  have hz20 : (4 : ℝ) ≤ z := by
    have := Real.add_one_le_exp 3
    linarith
  have hz1 : 1 ≤ z := by linarith
  have hηz : η * Real.log z ≤ 1 := by rw [hη, one_div_mul_cancel (by linarith)]
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyη : y ^ η = Real.exp (ℓ ^ 2) := by
    rw [Real.rpow_def_of_pos hy0, hlogy, hη, hlogz]
    congr 1
    field_simp
  -- moduli
  set F := (dyadic Q).filter
    (fun q => x ^ (1 / Real.log (Real.log x)) < (smoothPart q (z0 x) : ℝ))
  have hF0 : ∀ q ∈ F, q ≠ 0 := by
    intro q hq
    rw [Finset.mem_filter, mem_dyadic (by linarith)] at hq
    have : (0 : ℝ) < q := by linarith [hq.1.1]
    exact_mod_cast this.ne'
  have hFT : ∀ q ∈ F, q ≤ ⌊2 * Q⌋₊ := by
    intro q hq
    rw [Finset.mem_filter, mem_dyadic (by linarith)] at hq
    exact Nat.le_floor hq.1.2
  have hFs : ∀ q ∈ F, y < (smoothPart q z : ℝ) := fun q hq => (Finset.mem_filter.mp hq).2
  have hmain := sum_inv_totient_smooth_le hF0 ⌊2 * Q⌋₊ hFT hy0 hηpos hη2 hz1 hηz hFs
  refine hmain.trans ?_
  -- Euler product
  have hfl3 : 3 ≤ ⌊z⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hfl0 : (0 : ℝ) < ⌊z⌋₊ := by exact_mod_cast (by omega : 0 < ⌊z⌋₊)
  have hPm := hP ⌊z⌋₊ hfl3
  have hlogfl : Real.log ⌊z⌋₊ ≤ L := by
    calc Real.log ⌊z⌋₊ ≤ Real.log z := Real.log_le_log hfl0 (Nat.floor_le hz0.le)
      _ = L / ℓ ^ 3 := hlogz
      _ ≤ L := div_le_self hL0.le (one_le_pow₀ (by linarith))
  have hlogfl0 : 0 < Real.log ⌊z⌋₊ := Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊z⌋₊))
  have hPpos : 0 < MathlibNt.SieveTheory.MertensTheorem.primeProduct ⌊z⌋₊ :=
    lt_of_lt_of_le (by positivity) hPm
  have hprod : ∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 + 24 / (p : ℝ)) ≤ (L / cpp) ^ 24 := by
    refine (prod_one_add_le_primeProduct_inv ⌊z⌋₊).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ 24
    rw [inv_le_comm₀ hPpos (by positivity), inv_div]
    refine le_trans ?_ hPm
    exact div_le_div_of_nonneg_left hcpp.le hlogfl0 hlogfl
  -- harmonic factor
  have h2Q : (2 : ℝ) ≤ ⌊2 * Q⌋₊ := by
    have : (2 : ℕ) ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast this
  have hH : AnalyticNumberTheory.LargeSieve.conductorHarmonicFactor ⌊2 * Q⌋₊ ≤ 2 * L := by
    refine (AnalyticNumberTheory.LargeSieve.conductorHarmonicFactor_le _).trans ?_
    have h1 : Real.log ⌊2 * Q⌋₊ ≤ Real.log (2 * x) :=
      Real.log_le_log (by linarith) ((Nat.floor_le (by linarith)).trans (by linarith))
    rw [Real.log_mul (by norm_num) hx0.ne'] at h1
    have := Real.log_two_lt_d9
    linarith
  have hH0 : 0 ≤ AnalyticNumberTheory.LargeSieve.conductorHarmonicFactor ⌊2 * Q⌋₊ :=
    AnalyticNumberTheory.LargeSieve.conductorHarmonicFactor_nonneg _
  have hnum := smoothModuli_numeric (A := A) hcpp (by linarith : (1 : ℝ) < L) hLL
  rw [hyη, ← Real.exp_neg]
  calc Real.exp (-(ℓ ^ 2)) * (∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 + 24 / (p : ℝ))) *
        AnalyticNumberTheory.LargeSieve.conductorHarmonicFactor ⌊2 * Q⌋₊ ^ 2
      ≤ Real.exp (-(ℓ ^ 2)) * (L / cpp) ^ 24 * (2 * L) ^ 2 := by
        gcongr
    _ ≤ 4 / cpp ^ 24 / L ^ A := hnum

end

end Goldbach1745928.V7.Lichtman
