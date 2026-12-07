import Goldbach1745928.V7.Lichtman.DispersionE1Weil

/-!
# Lemma 4.7 (Weil route): the pointwise bound of one `q`-sum in the scales of `CoreScales`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

theorem invMod_coprime {k n : ℕ} (hn : 0 < n) (hk : k.Coprime n) : (invMod k n).Coprime n := by
  have : NeZero n := ⟨hn.ne'⟩
  have h := invMod_spec hn hk
  push_cast at h
  rw [mul_comm] at h
  exact (ZMod.isUnit_iff_coprime _ n).mp (IsUnit.of_mul_eq_one _ h)

theorem gcd_D_eq {n k : ℕ} (hn : 0 < n) (hk : k.Coprime n) (c : ℤ) :
    n.gcd (-c * (invMod k n : ℤ)).natAbs = n.gcd c.natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
  exact Nat.Coprime.gcd_mul_right_cancel_right _ (invMod_coprime hn hk)

theorem qSum_eq_zero_of_not_coprime (a h : ℤ) (M Q : ℝ) (k₁ k₂ n₁ n₂ : ℕ)
    (hc : ¬ (n₁.Coprime k₁ ∧ n₂.Coprime k₂)) : qSum a h M Q k₁ k₂ n₁ n₂ = 0 := by
  unfold qSum
  apply Finset.sum_eq_zero
  intro q _
  rw [if_neg]
  rintro ⟨h1, h2⟩
  exact hc ⟨Nat.Coprime.coprime_mul_left_right h1, Nat.Coprime.coprime_mul_left_right h2⟩

theorem pos_of_mem_dyadic {T : ℝ} (hT : 1 / 2 ≤ T) {n : ℕ} (hn : n ∈ dyadic T) :
    T < n ∧ (n : ℝ) ≤ 2 * T ∧ 0 < n := by
  have := (mem_dyadic (by linarith)).mp hn
  refine ⟨this.1, this.2, ?_⟩
  have : (0 : ℝ) < n := by linarith [this.1]
  exact_mod_cast this

theorem abs_le_of_mem_hRange {H : ℝ} {h : ℤ} (hh : h ∈ hRange H) (hH : 0 ≤ H) :
    |(h : ℝ)| ≤ H ∧ h ≠ 0 := by
  unfold hRange at hh
  rw [Finset.mem_filter, Finset.mem_Icc] at hh
  refine ⟨?_, hh.2⟩
  have h1 : |h| ≤ (⌊H⌋₊ : ℤ) := abs_le.mpr hh.1
  have h2 : (|h| : ℝ) ≤ ((⌊H⌋₊ : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  exact h2.trans (Nat.floor_le hH)

theorem prod4_le {E F S R e f s r : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F) (hS : 0 ≤ S) (hR : 0 ≤ R)
    (he : E ≤ e) (hf : F ≤ f) (hs : S ≤ s) (hr : R ≤ r) : E * F * (S * R) ≤ e * f * (s * r) := by
  have : 0 ≤ e := hE.trans he
  have : 0 ≤ f := hF.trans hf
  have : 0 ≤ s := hS.trans hs
  have : 0 ≤ r := hR.trans hr
  gcongr

/-- `x^{7δ} x^{ε/4+ε/1000} ≤ x^{ε/3}` for `δ = ε/100`. -/
theorem xpow_collect {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    (x ^ (ε / 100)) ^ 2 * (x ^ 4) ^ (ε / 100) * x ^ (ε / 100) * x ^ (ε / 4 + ε / 1000) ≤
      x ^ (ε / 3) := by
  have hx0 : 0 < x := by linarith
  have e1 : (x ^ (ε / 100)) ^ 2 = x ^ (2 * (ε / 100)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; push_cast; ring_nf
  have e2 : (x ^ 4) ^ (ε / 100) = x ^ (4 * (ε / 100)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; push_cast; ring_nf
  rw [e1, e2, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

theorem b7_aux {ℓ B c₀ Q m1 p q X u y : ℝ} (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B) (hc : 0 ≤ c₀)
    (hQ : 0 < Q) (hm1 : Q ≤ m1) (hp : p ≤ 32 * u * Q) (hq : q ≤ 32 * u * Q * (c₀ * y))
    (huy : u * y = X) (huX : u ≤ X) (hX : 1 ≤ X) :
    2 * B + (ℓ * p + 2 * π * B * q) / m1 ≤ (1 + 2 * B + 32 * ℓ + 64 * π * B * c₀) * X := by
  have hpi : 0 ≤ 2 * π * B := by positivity
  have hnum : ℓ * p + 2 * π * B * q ≤ Q * (32 * (ℓ + 2 * π * B * c₀) * X) := by
    have i1 := mul_le_mul_of_nonneg_left hp hℓ
    have i2 := mul_le_mul_of_nonneg_left hq hpi
    have i3 : ℓ * (32 * u * Q) ≤ ℓ * (32 * X * Q) := by
      apply mul_le_mul_of_nonneg_left _ hℓ
      have := mul_le_mul_of_nonneg_right huX hQ.le
      linarith
    have i4 : 2 * π * B * (32 * u * Q * (c₀ * y)) = Q * (32 * (2 * π * B * c₀) * X) := by
      rw [← huy]; ring
    have i5 : ℓ * (32 * X * Q) + Q * (32 * (2 * π * B * c₀) * X) =
        Q * (32 * (ℓ + 2 * π * B * c₀) * X) := by ring
    linarith
  have hK : 0 ≤ 32 * (ℓ + 2 * π * B * c₀) * X := by positivity
  have hdiv : (ℓ * p + 2 * π * B * q) / m1 ≤ 32 * (ℓ + 2 * π * B * c₀) * X := by
    rw [div_le_iff₀ (by linarith)]
    calc _ ≤ Q * (32 * (ℓ + 2 * π * B * c₀) * X) := hnum
      _ ≤ m1 * (32 * (ℓ + 2 * π * B * c₀) * X) := mul_le_mul_of_nonneg_right hm1 hK
      _ = _ := by ring
  have : 2 * B ≤ 2 * B * X := le_mul_of_one_le_right (by positivity) hX
  have e : (1 + 2 * B + 32 * ℓ + 64 * π * B * c₀) * X =
      X + 2 * B * X + 32 * (ℓ + 2 * π * B * c₀) * X := by ring
  rw [e]; linarith

theorem prod_bound {a1 a1' s s' t t' c w g n n' v v' m Q : ℝ} (ha : 0 ≤ a1) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hc : 0 ≤ c) (hw : 0 ≤ w) (hg : 0 ≤ g) (hn : 0 ≤ n) (hv : 0 ≤ v)
    (h1 : a1 ≤ a1') (h2 : s ≤ s') (h3 : t ≤ t') (h4 : w ≤ 4) (h5 : n ≤ n') (h6 : v ≤ v')
    (hm : Q ≤ m) (hQ : 0 < Q) :
    a1 * (s * t * (c * w * g * n) * v / m ^ 2) ≤ a1' * (s' * t' * (c * 4 * g * n') * v' / Q ^ 2) := by
  have : 0 < m := lt_of_lt_of_le hQ hm
  have : 0 ≤ a1' := ha.trans h1
  have : 0 ≤ s' := hs.trans h2
  have : 0 ≤ t' := ht.trans h3
  have : 0 ≤ n' := hn.trans h5
  have : 0 ≤ v' := hv.trans h6
  gcongr

/-- **Pointwise bound of the `q`-sums of `E₁`** in the scales of `CoreScales`. -/
theorem qSum_term_bound {ε c₀ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hc₀ : 1 ≤ c₀) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ x : ℝ, 1 ≤ x → ∀ (N M Q E F S R : ℝ) (a : ℤ),
      CoreScales ε c₀ x N M Q E F S R a →
      ∀ e ∈ dyadic E, ∀ f ∈ dyadic F, ∀ s₁ ∈ dyadic S, ∀ r₁ ∈ dyadic R,
      ∀ s₂ ∈ dyadic S, ∀ r₂ ∈ dyadic R, ∀ n₁ ∈ dyadic N, ∀ n₂ ∈ dyadic N,
      ∀ h ∈ hRange (dispH1 ε x M Q E F S R),
        ‖qSum a h M Q (e * f * (s₁ * r₁)) (e * f * (s₂ * r₂)) n₁ n₂‖ ≤
          K₀ * x ^ (ε / 3) * Real.sqrt N / ((E * F * (S * R)) ^ 2 * Q ^ 2) *
            Real.sqrt (n₁.gcd (a * h).natAbs) := by
  set δ : ℝ := ε / 100 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨B, ℓ, hB0, hℓ0, hB, hℓ⟩ := psiHat_bounds
  obtain ⟨C, hC, hCb⟩ := fArith_partial_bound hδ
  obtain ⟨Cτ, hCτ, hτ⟩ := card_divisors_le_rpow hδ
  set K7 : ℝ := 1 + 2 * B + 32 * ℓ + 64 * π * B * c₀ with hK7
  have hK7p : 0 < K7 := by positivity
  set P2 : ℝ := (1 + 1 / δ) * 64 ^ δ with hP2
  set P3 : ℝ := Cτ * (4 * c₀ ^ 2) ^ δ with hP3
  set P6 : ℝ := 2 * (2 * c₀) ^ δ with hP6
  refine ⟨P2 ^ 2 * P3 * (C * 4) * P6 * K7, by positivity, ?_⟩
  intro x hx N M Q E F S R a hs e he f hf s₁ hs₁ r₁ hr₁ s₂ hs₂ r₂ hr₂ n₁ hn₁ n₂ hn₂ h hh
  have hx0 : 0 < x := by linarith
  have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF; have hS := hs.hS; have hR := hs.hR
  have hN := hs.hN; have hM := hs.hM
  obtain ⟨hQN, hNx, hQEFSR, -, haNM⟩ := coreScales_facts hx hε hs
  obtain ⟨he1, he2, he0⟩ := pos_of_mem_dyadic hE he
  obtain ⟨hf1, hf2, hf0⟩ := pos_of_mem_dyadic hF hf
  obtain ⟨hs₁1, hs₁2, hs₁0⟩ := pos_of_mem_dyadic hS hs₁
  obtain ⟨hr₁1, hr₁2, hr₁0⟩ := pos_of_mem_dyadic hR hr₁
  obtain ⟨hs₂1, hs₂2, hs₂0⟩ := pos_of_mem_dyadic hS hs₂
  obtain ⟨hr₂1, hr₂2, hr₂0⟩ := pos_of_mem_dyadic hR hr₂
  obtain ⟨hn₁1, hn₁2, hn₁0⟩ := pos_of_mem_dyadic (by linarith) hn₁
  obtain ⟨hn₂1, hn₂2, hn₂0⟩ := pos_of_mem_dyadic (by linarith) hn₂
  set H := dispH1 ε x M Q E F S R with hHdef
  have hH0 : 0 ≤ H := by rw [hHdef]; unfold dispH1; positivity
  obtain ⟨hhH, hh0⟩ := abs_le_of_mem_hRange hh hH0
  have ha0 := hs.ha₀
  set k₁ := e * f * (s₁ * r₁) with hk₁
  set k₂ := e * f * (s₂ * r₂) with hk₂
  have hk₁0 : 0 < k₁ := by positivity
  have hk₂0 : 0 < k₂ := by positivity
  set EFSR := E * F * (S * R) with hEFSR
  have hEFSR0 : 0 < EFSR := by positivity
  have hk₁r : EFSR ≤ (k₁ : ℝ) := by
    rw [hk₁]; push_cast; exact prod4_le (by linarith) (by linarith) (by linarith) (by linarith)
      he1.le hf1.le hs₁1.le hr₁1.le
  have hk₂r : EFSR ≤ (k₂ : ℝ) := by
    rw [hk₂]; push_cast; exact prod4_le (by linarith) (by linarith) (by linarith) (by linarith)
      he1.le hf1.le hs₂1.le hr₂1.le
  have hk₂u : (k₂ : ℝ) ≤ 16 * EFSR := by
    rw [hk₂, hEFSR]; push_cast
    have := mul_le_mul (mul_le_mul he2 hf2 (by positivity) (by linarith))
      (mul_le_mul hs₂2 hr₂2 (by positivity) (by linarith)) (by positivity) (by positivity)
    linarith
  by_cases hc : n₁.Coprime k₁ ∧ n₂.Coprime k₂
  swap
  · rw [qSum_eq_zero_of_not_coprime _ _ _ _ _ _ _ _ hc, norm_zero]; positivity
  have h0 := qSum_bound hB hℓ (hCb) hC.le a h ha0 M Q k₁ k₂ n₁ n₂ hk₁0 hk₂0 hn₁0 hn₂0 hc.1 hc.2
  rw [gcd_D_eq hn₁0 hc.1.symm] at h0
  refine h0.trans ?_
  set θ : ℝ := ε / 4 + ε / 1000 with hθ
  have hxδ : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have hxθ : 1 ≤ x ^ θ := Real.one_le_rpow hx (by positivity)
  -- b2
  have hfl1 : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hfl2 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
  have b2 : (∑ t ∈ Icc 1 (⌊2 * Q⌋₊ * k₂), 1 / (t.totient : ℝ)) ≤ (P2 * x ^ δ) ^ 2 := by
    have hX1 : 1 ≤ ⌊2 * Q⌋₊ * k₂ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hXr : (((⌊2 * Q⌋₊ * k₂ : ℕ)) : ℝ) ≤ 64 * x := by
      push_cast
      have h1 : (⌊2 * Q⌋₊ : ℝ) * k₂ ≤ (2 * Q) * (16 * EFSR) :=
        mul_le_mul hfl2 hk₂u (by positivity) (by linarith)
      have hre : Q * (E * F) * (S * R) = Q * (E * F * (S * R)) := by ring
      have h2 : Q * EFSR ≤ 2 * x := by rw [hEFSR, ← hre]; exact hQEFSR
      calc (⌊2 * Q⌋₊ : ℝ) * k₂ ≤ (2 * Q) * (16 * EFSR) := h1
        _ = 32 * (Q * EFSR) := by ring
        _ ≤ 32 * (2 * x) := by linarith
        _ = 64 * x := by ring
    refine (sum_inv_totient_le _ hX1).trans ?_
    have hX1r : (1 : ℝ) ≤ (((⌊2 * Q⌋₊ * k₂ : ℕ)) : ℝ) := by exact_mod_cast hX1
    have h1 := one_add_log_le_rpow hδ hX1r
    have h2 : (((⌊2 * Q⌋₊ * k₂ : ℕ)) : ℝ) ^ δ ≤ (64 * x) ^ δ :=
      Real.rpow_le_rpow (by positivity) hXr hδ.le
    have h3 : (64 * x) ^ δ = 64 ^ δ * x ^ δ := Real.mul_rpow (by norm_num) hx0.le
    have h4 : 0 ≤ 1 + Real.log (((⌊2 * Q⌋₊ * k₂ : ℕ)) : ℝ) := by
      have := Real.log_nonneg hX1r; linarith
    have : 1 + Real.log (((⌊2 * Q⌋₊ * k₂ : ℕ)) : ℝ) ≤ P2 * x ^ δ := by
      rw [hP2, mul_assoc, ← h3]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    exact pow_le_pow_left₀ h4 this 2
  -- b3
  have b3 : ((a.natAbs * n₁ * n₂).divisors.card : ℝ) ≤ P3 * (x ^ 4) ^ δ := by
    have hA0 : 0 < a.natAbs * n₁ * n₂ := by
      have := Int.natAbs_pos.mpr ha0; positivity
    refine (hτ _ hA0).trans ?_
    rw [hP3, mul_assoc Cτ, ← Real.mul_rpow (by positivity) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hCτ.le
    apply Real.rpow_le_rpow (by positivity) _ hδ.le
    push_cast
    have ha1 : (|(a : ℝ)|) ≤ x ^ 2 := by
      have := hs.ha.le
      have h2 : x ^ (1 + ε / 4) ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      rw [show x ^ (2 : ℝ) = x ^ 2 by norm_cast] at h2
      linarith
    rw [Nat.cast_natAbs, Int.cast_abs]
    have hn₁x : (n₁ : ℝ) ≤ 2 * c₀ * x := by linarith
    have hn₂x : (n₂ : ℝ) ≤ 2 * c₀ * x := by linarith
    calc |(a : ℝ)| * n₁ * n₂ ≤ x ^ 2 * (2 * c₀ * x) * (2 * c₀ * x) := by
          gcongr
      _ = 4 * c₀ ^ 2 * x ^ 4 := by ring
  -- b4
  have b4 : 1 + ((⌊2 * Q⌋₊ : ℝ) + 1) / n₁ ≤ 4 := by
    have hn₁r : (0 : ℝ) < n₁ := by linarith
    have : ((⌊2 * Q⌋₊ : ℝ) + 1) / n₁ ≤ 3 := by
      rw [div_le_iff₀ hn₁r]; linarith
    linarith
  -- b6
  have b6 : (n₁ : ℝ) ^ (1 / 2 + δ : ℝ) ≤ P6 * Real.sqrt N * x ^ δ := by
    have hn₁r : (0 : ℝ) < n₁ := by linarith
    rw [Real.rpow_add hn₁r, hP6]
    have h1 : (n₁ : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt N := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt n₁ ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt hn₁2
        _ = Real.sqrt 2 * Real.sqrt N := Real.sqrt_mul (by norm_num) _
        _ ≤ 2 * Real.sqrt N := by
          gcongr
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : (n₁ : ℝ) ^ δ ≤ (2 * c₀) ^ δ * x ^ δ := by
      rw [← Real.mul_rpow (by positivity) hx0.le]
      exact Real.rpow_le_rpow hn₁r.le (by linarith) hδ.le
    calc (n₁ : ℝ) ^ (1 / 2 : ℝ) * (n₁ : ℝ) ^ δ ≤ (2 * Real.sqrt N) * ((2 * c₀) ^ δ * x ^ δ) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  -- b7
  have hk₁p : (0 : ℝ) < k₁ := by exact_mod_cast hk₁0
  have hMp : (0 : ℝ) < M := by linarith
  have hNp : (0 : ℝ) < N := by linarith
  have hQp : (0 : ℝ) < Q := by linarith
  have hm1 : Q ≤ ((⌊Q⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one Q).le
  set u : ℝ := x ^ (ε / 1000) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hx (by positivity)
  have hW : |(h : ℝ)| / k₁ ≤ 32 * u * Q / M := by
    calc |(h : ℝ)| / k₁ ≤ H / EFSR :=
          div_le_div₀ hH0 hhH hEFSR0 hk₁r
      _ = 32 * u * Q / M := by
          rw [hHdef, hEFSR, hu]; unfold dispH1; field_simp
  have hA1 : |(h : ℝ) * M / k₁| ≤ 32 * u * Q := by
    rw [abs_div, abs_mul, abs_of_pos hMp, abs_of_pos hk₁p]
    have : |(h : ℝ)| * M / k₁ = |(h : ℝ)| / k₁ * M := by ring
    rw [this]
    calc |(h : ℝ)| / k₁ * M ≤ 32 * u * Q / M * M := mul_le_mul_of_nonneg_right hW hMp.le
      _ = 32 * u * Q := by field_simp
  have hA2 : |(a : ℝ) * h / ((n₁ : ℝ) * k₁)| ≤ 32 * u * Q * (c₀ * x ^ (ε / 4)) := by
    have hn₁p : (0 : ℝ) < n₁ := by linarith
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n₁ * k₁)]
    have e : |(a : ℝ)| * |(h : ℝ)| / ((n₁ : ℝ) * k₁) = (|(a : ℝ)| / n₁) * (|(h : ℝ)| / k₁) := by
      field_simp
    rw [e]
    have h1 : |(a : ℝ)| / n₁ ≤ |(a : ℝ)| / N := div_le_div_of_nonneg_left (abs_nonneg _) hNp hn₁1.le
    calc (|(a : ℝ)| / n₁) * (|(h : ℝ)| / k₁) ≤ (|(a : ℝ)| / N) * (32 * u * Q / M) :=
          mul_le_mul h1 hW (by positivity) (by positivity)
      _ = 32 * u * Q * (|(a : ℝ)| / (N * M)) := by field_simp
      _ ≤ 32 * u * Q * (c₀ * x ^ (ε / 4)) := mul_le_mul_of_nonneg_left haNM (by positivity)
  have hθu : u * x ^ (ε / 4) = x ^ θ := by
    rw [hu, hθ, ← Real.rpow_add hx0]; ring_nf
  have huθ : u ≤ x ^ θ := by
    rw [← hθu]; exact le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hx (by positivity))
  have b7 : 2 * B + (ℓ * |(h : ℝ) * M / k₁| + 2 * π * B * |(a : ℝ) * h / ((n₁ : ℝ) * k₁)|) /
      ((⌊Q⌋₊ + 1 : ℕ) : ℝ) ≤ K7 * x ^ θ := by
    rw [hK7]
    exact b7_aux hℓ0 hB0 (by linarith) hQp hm1 hA1 hA2 hθu huθ hxθ
  -- final
  have hP2p : 0 < P2 := by positivity
  have hP3p : 0 < P3 := by positivity
  have hP6p : 0 < P6 := by positivity
  have hxc : (x ^ δ) ^ 2 * (x ^ 4) ^ δ * x ^ δ * x ^ θ ≤ x ^ (ε / 3) := by
    rw [hδdef, hθ]; exact xpow_collect hx hε
  clear_value δ K7 P2 P3 P6 H k₁ k₂ EFSR u θ
  have hsg : 0 ≤ Real.sqrt (n₁.gcd (a * h).natAbs) := Real.sqrt_nonneg _
  calc _ ≤ 1 / (EFSR * EFSR) * ((P2 * x ^ δ) ^ 2 * (P3 * (x ^ 4) ^ δ) *
        (C * 4 * Real.sqrt (n₁.gcd (a * h).natAbs) * (P6 * Real.sqrt N * x ^ δ)) *
        (K7 * x ^ θ) / Q ^ 2) := by
        have hk : 1 / ((k₁ : ℝ) * k₂) ≤ 1 / (EFSR * EFSR) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul hk₁r hk₂r hEFSR0.le (by linarith))
        refine prod_bound ?_ (Finset.sum_nonneg fun _ _ => ?_) ?_ hC.le ?_ hsg ?_ ?_
          hk b2 b3 b4 b6 b7 hm1 hQp
        · exact (one_div_pos.mpr (by positivity)).le
        · positivity
        · exact Nat.cast_nonneg _
        · positivity
        · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
        · exact add_nonneg (mul_nonneg zero_le_two hB0) (div_nonneg (add_nonneg
            (mul_nonneg hℓ0 (abs_nonneg _)) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
              Real.pi_pos.le) hB0) (abs_nonneg _))) (Nat.cast_nonneg _))
    _ = (P2 ^ 2 * P3 * (C * 4) * P6 * K7 * (Real.sqrt N / ((E * F * (S * R)) ^ 2 * Q ^ 2) *
          Real.sqrt (n₁.gcd (a * h).natAbs))) *
          ((x ^ δ) ^ 2 * (x ^ 4) ^ δ * x ^ δ * x ^ θ) := by
        rw [hEFSR]; ring
    _ ≤ (P2 ^ 2 * P3 * (C * 4) * P6 * K7 * (Real.sqrt N / ((E * F * (S * R)) ^ 2 * Q ^ 2) *
          Real.sqrt (n₁.gcd (a * h).natAbs))) * x ^ (ε / 3) := by
        exact mul_le_mul_of_nonneg_left hxc (by positivity)
    _ = _ := by rw [hEFSR]; ring

-- PLACEHOLDER_Q
end

end Goldbach1745928.V7.Lichtman
