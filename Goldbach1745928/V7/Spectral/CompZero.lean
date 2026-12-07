import Goldbach1745928.V7.Spectral.Thm102

/-!
# Completion step, leaf: the zero frequency (owner: yuju)

`S(0, k; q)` is a Ramanujan sum, `|S(0,k;q)| ≤ ∑_{f ∣ (k,q)} f` for `k ≠ 0`.  With
`|ǧ_0| ≤ W/(sc)`:
`∑_{c ≤ 2C} |S(0,an;sc)|/(sc) ≤ τ(an) (1 + log 2C) (an,s)/s`, and
`∑_{n ≤ N, s} ((an,s)/s)² ≪ N τ(s)/s'` (`s' = s/(a,s)`), whose `s`-sum is `≪ τ(a) max τ`.
Cauchy–Schwarz then gives the bound `≪_ε (|a|CNRS)^ε W √(NR) ‖b‖`.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

namespace Compl

namespace Z

lemma eAdd_int (t : ℤ) : eAdd (t : ℝ) = 1 := by
  unfold eAdd
  rw [show (2 * Real.pi * I * (((t : ℝ) : ℂ))) = (t : ℂ) * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I t

lemma eAdd_eq_one_iff (x : ℝ) : eAdd x = 1 ↔ ∃ t : ℤ, x = t := by
  constructor
  · intro h
    unfold eAdd at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨n, ?_⟩
    have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have : ((x : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
      apply mul_left_cancel₀ h2; rw [hn]; push_cast; ring
    exact_mod_cast this
  · rintro ⟨t, rfl⟩; exact eAdd_int t

lemma geom (k : ℤ) (m : ℕ) (hm : 0 < m) :
    ∑ z ∈ range m, eAdd ((k : ℝ) * z / m) = if (m : ℤ) ∣ k then (m : ℂ) else 0 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hz : ∀ z : ℕ, eAdd ((k : ℝ) * z / m) = eAdd ((k : ℝ) / m) ^ z := by
    intro z; rw [← Kl.eAdd_nat_mul]; congr 1; ring
  simp_rw [hz]
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    have : eAdd (((m * t : ℤ) : ℝ) / m) = 1 := by
      rw [show (((m * t : ℤ) : ℝ) / m) = ((t : ℤ) : ℝ) by push_cast; field_simp]
      exact eAdd_int t
    rw [this]; simp
  · have hne : eAdd ((k : ℝ) / m) ≠ 1 := by
      intro h1
      obtain ⟨t, ht⟩ := (eAdd_eq_one_iff _).mp h1
      apply h; refine ⟨t, ?_⟩
      have : (k : ℝ) = m * t := by rw [div_eq_iff hm'] at ht; linarith
      exact_mod_cast this
    have hpow : eAdd ((k : ℝ) / m) ^ m = 1 := by
      rw [← Kl.eAdd_nat_mul, show (m : ℝ) * (k / m) = ((k : ℤ) : ℝ) by field_simp]
      exact eAdd_int k
    have := geom_sum_mul (eAdd ((k : ℝ) / m)) m
    rw [hpow, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)

lemma natCast_inj_lt {x y q : ℕ} (hx : x < q) (hy : y < q) (h : (x : ZMod q) = y) : x = y := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  exact h

lemma inv_sum (k : ℤ) (q : ℕ) (hq : 0 < q) :
    kloosterman 0 k q =
      ∑ y ∈ (range q).filter (fun y => Nat.Coprime y q), eAdd ((k : ℝ) * y / q) := by
  unfold kloosterman
  simp only [Int.cast_zero, zero_mul, zero_add]
  have hcop : ∀ x, Nat.Coprime x q → Nat.Coprime (invMod x q) q := by
    intro x hx
    rw [← ZMod.isUnit_iff_coprime]
    exact isUnit_iff_exists_inv'.mpr ⟨_, Kl.inv_mul q x hq hx⟩
  apply Finset.sum_nbij (fun x => invMod x q)
  · intro x hx
    simp only [mem_filter, mem_range] at hx ⊢
    exact ⟨Kl.invMod_lt q x hq, hcop x hx.2⟩
  · intro x hx y hy hxy
    simp only [mem_coe, mem_filter, mem_range] at hx hy
    simp only at hxy
    have h1 := Kl.inv_mul q x hq hx.2
    have h2 := Kl.inv_mul q y hq hy.2
    rw [hxy] at h1
    apply natCast_inj_lt hx.1 hy.1
    calc (x : ZMod q) = x * (y * (invMod y q : ℕ)) := by rw [h2, mul_one]
      _ = y * (x * (invMod y q : ℕ)) := by ring
      _ = y := by rw [h1, mul_one]
  · intro y hy
    simp only [mem_coe, mem_filter, mem_range] at hy
    refine ⟨invMod y q, ?_, ?_⟩
    · simp only [mem_coe, mem_filter, mem_range]
      exact ⟨Kl.invMod_lt q y hq, hcop y hy.2⟩
    · simp only
      have h1 := Kl.inv_mul q (invMod y q) hq (hcop y hy.2)
      have h2 := Kl.inv_mul q y hq hy.2
      apply natCast_inj_lt (Kl.invMod_lt q _ hq) hy.1
      calc ((invMod (invMod y q) q : ℕ) : ZMod q)
          = (invMod (invMod y q) q : ℕ) * (y * (invMod y q : ℕ)) := by rw [h2, mul_one]
        _ = y * ((invMod y q : ℕ) * (invMod (invMod y q) q : ℕ)) := by ring
        _ = y := by rw [h1, mul_one]
  · intro x hx; rfl

lemma mob_sum (n : ℕ) :
    ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if n = 1 then 1 else 0 := by
  have := congrArg (fun f => f n) (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] at this
  exact this

lemma coprime_ind (y q : ℕ) (hq : 0 < q) (F : ℂ) :
    (if Nat.Coprime y q then F else 0) =
      ∑ d ∈ q.divisors, if d ∣ y then ((ArithmeticFunction.moebius d : ℤ) : ℂ) * F else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  have hf : q.divisors.filter (· ∣ y) = (Nat.gcd y q).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have : Nat.gcd y q ≠ 0 := Nat.gcd_ne_zero_right hq.ne'
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, h1⟩, this⟩
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, hq.ne'⟩, h1⟩
  rw [hf, mob_sum]
  by_cases h : Nat.Coprime y q
  · simp [h]
  · simp [h]

lemma ram (k : ℤ) (q : ℕ) (hq : 0 < q) :
    kloosterman 0 k q = ∑ d ∈ q.divisors,
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (if ((q / d : ℕ) : ℤ) ∣ k then ((q / d : ℕ) : ℂ) else 0) := by
  rw [inv_sum k q hq, Finset.sum_filter]
  simp_rw [coprime_ind _ q hq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  obtain ⟨m, hm⟩ : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hqd : q / d = m := by rw [hm, Nat.mul_div_cancel_left _ hd0]
  have hm0 : 0 < m := by rcases Nat.eq_zero_or_pos m with h | h <;> simp_all
  rw [hqd, ← geom k m hm0]
  apply Finset.sum_nbij' (fun y => y / d) (fun z => d * z)
  · intro y hy
    simp only [mem_filter, mem_range] at hy ⊢
    obtain ⟨t, rfl⟩ := hy.2
    rw [Nat.mul_div_cancel_left _ hd0]
    rw [hm] at hy; exact Nat.lt_of_mul_lt_mul_left hy.1
  · intro z hz
    simp only [mem_filter, mem_range] at hz ⊢
    refine ⟨?_, dvd_mul_right _ _⟩
    rw [hm]; exact Nat.mul_lt_mul_of_pos_left hz hd0
  · intro y hy
    simp only [mem_filter, mem_range] at hy
    exact Nat.mul_div_cancel' hy.2
  · intro z _
    exact Nat.mul_div_cancel_left _ hd0
  · intro y hy
    simp only [mem_filter, mem_range] at hy
    obtain ⟨t, rfl⟩ := hy.2
    simp only [Nat.mul_div_cancel_left _ hd0]
    congr 1
    rw [hm]; push_cast
    have : (d : ℝ) ≠ 0 := by positivity
    field_simp

end Z

/-- Ramanujan sum bound. -/
theorem norm_kloosterman_zero_le (k : ℤ) (_hk : k ≠ 0) (q : ℕ) (hq : 0 < q) :
    ‖kloosterman 0 k q‖ ≤ ∑ f ∈ q.divisors.filter (fun f : ℕ => (f : ℤ) ∣ k), (f : ℝ) := by
  rw [Z.ram k q hq, Finset.sum_filter]
  refine (norm_sum_le _ _).trans (le_of_le_of_eq (Finset.sum_le_sum (fun d _ => ?_))
    (Nat.sum_div_divisors q (fun f : ℕ => if (f : ℤ) ∣ k then (f : ℝ) else 0)))
  rw [norm_mul]
  have hμ : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  split_ifs
  · rw [Complex.norm_natCast]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hμ
  · simp

namespace Z

lemma harm_mult (f M : ℕ) (hf : 0 < f) :
    ∑ c ∈ (Icc 1 M).filter (fun c => f ∣ c), (1 : ℝ) / c ≤ (1 + Real.log M) / f := by
  have hsub : (Icc 1 M).filter (fun c => f ∣ c) ⊆ (Icc 1 M).image (fun j => f * j) := by
    intro c hc
    simp only [mem_filter, mem_Icc] at hc
    obtain ⟨⟨h1, h2⟩, j, rfl⟩ := hc
    simp only [mem_image, mem_Icc]
    refine ⟨j, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos j with h | h
      · simp [h] at h1
      · exact h
    · nlinarith
  calc _ ≤ ∑ c ∈ (Icc 1 M).image (fun j => f * j), (1 : ℝ) / c :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ j ∈ Icc 1 M, (1 : ℝ) / f * (1 / j) := by
        rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hf h)]
        refine sum_congr rfl (fun j _ => ?_)
        rw [one_div_mul_one_div]; push_cast; rfl
    _ = (1 / f) * ∑ j ∈ Icc 1 M, (1 : ℝ) / j := by rw [Finset.mul_sum]
    _ ≤ (1 / f) * (1 + Real.log M) := by
        gcongr
        have := harmonic_le_one_add_log M
        rw [harmonic_eq_sum_Icc] at this
        push_cast at this
        simpa [one_div] using this
    _ = _ := by ring

lemma c_sum (f s M : ℕ) (hf : 0 < f) (hs : 0 < s) :
    ∑ c ∈ (Icc 1 M).filter (fun c => f ∣ s * c), (f : ℝ) / (s * c) ≤
      (Nat.gcd f s : ℝ) / s * (1 + Real.log M) := by
  have hg : 0 < Nat.gcd f s := Nat.gcd_pos_of_pos_left _ hf
  have hf' : 0 < f / Nat.gcd f s := Nat.div_pos (Nat.gcd_le_left _ hf) hg
  have hff : f = Nat.gcd f s * (f / Nat.gcd f s) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left f s)).symm
  have hcop : Nat.Coprime (f / Nat.gcd f s) (s / Nat.gcd f s) := Nat.coprime_div_gcd_div_gcd hg
  have hsub : (Icc 1 M).filter (fun c => f ∣ s * c) ⊆
      (Icc 1 M).filter (fun c => f / Nat.gcd f s ∣ c) := by
    intro c hc
    simp only [mem_filter] at hc ⊢
    refine ⟨hc.1, ?_⟩
    have h1 : Nat.gcd f s * (f / Nat.gcd f s) ∣ Nat.gcd f s * ((s / Nat.gcd f s) * c) := by
      rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right f s), ← hff]; exact hc.2
    exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg h1)
  calc _ = (f / s : ℝ) * ∑ c ∈ (Icc 1 M).filter (fun c => f ∣ s * c), (1 : ℝ) / c := by
        rw [Finset.mul_sum]
        refine sum_congr rfl (fun c _ => by rw [div_mul_div_comm, mul_one])
    _ ≤ (f / s : ℝ) * ((1 + Real.log M) / (f / Nat.gcd f s : ℕ)) := by
        gcongr
        exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
          (harm_mult _ M hf')
    _ = _ := by
        have hfr : (f : ℝ) = (Nat.gcd f s : ℝ) * ((f / Nat.gcd f s : ℕ) : ℝ) := by
          exact_mod_cast hff
        have h0 : ((f / Nat.gcd f s : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hfr]; field_simp

lemma A_bound (a : ℤ) (ha : a ≠ 0) (n s M : ℕ) (hn : 0 < n) (hs : 0 < s) :
    ∑ c ∈ Icc 1 M, ‖kloosterman 0 (a * n) (s * c)‖ / ((s : ℝ) * c) ≤
      ((a.natAbs * n).divisors.card : ℝ) * ((Nat.gcd (a.natAbs * n) s : ℝ) / s) *
        (1 + Real.log M) := by
  set K := a.natAbs * n with hK
  have hK0 : 0 < K := Nat.mul_pos (Int.natAbs_pos.mpr ha) hn
  have hL : 0 ≤ 1 + Real.log M := by have := Real.log_natCast_nonneg M; linarith
  have step1 : ∀ c ∈ Icc 1 M, ‖kloosterman 0 (a * n) (s * c)‖ / ((s : ℝ) * c) ≤
      ∑ f ∈ K.divisors, if f ∣ s * c then (f : ℝ) / (s * c) else 0 := by
    intro c hc
    have hc0 : 0 < c := (mem_Icc.mp hc).1
    have hsc : 0 < s * c := Nat.mul_pos hs hc0
    have hk : a * (n : ℤ) ≠ 0 := mul_ne_zero ha (by exact_mod_cast hn.ne')
    have h := norm_kloosterman_zero_le (a * n) hk (s * c) hsc
    have hset : (s * c).divisors.filter (fun f : ℕ => (f : ℤ) ∣ a * n) =
        K.divisors.filter (fun f => f ∣ s * c) := by
      ext f
      simp only [mem_filter, Nat.mem_divisors, Int.natCast_dvd, Int.natAbs_mul,
        Int.natAbs_natCast, hK]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, hK0.ne'⟩, h1⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, hsc.ne'⟩, h1⟩
    rw [hset] at h
    rw [← Finset.sum_filter, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right h (by positivity)
  calc _ ≤ ∑ c ∈ Icc 1 M, ∑ f ∈ K.divisors, if f ∣ s * c then (f : ℝ) / (s * c) else 0 :=
        sum_le_sum step1
    _ = ∑ f ∈ K.divisors, ∑ c ∈ (Icc 1 M).filter (fun c => f ∣ s * c), (f : ℝ) / (s * c) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl (fun f _ => ?_)
        rw [Finset.sum_filter]
    _ ≤ ∑ f ∈ K.divisors, (Nat.gcd K s : ℝ) / s * (1 + Real.log M) := by
        refine sum_le_sum (fun f hf => (c_sum f s M (Nat.pos_of_mem_divisors hf) hs).trans ?_)
        gcongr
        exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hs)
          (Nat.gcd_dvd_gcd_of_dvd_left s (Nat.dvd_of_mem_divisors hf))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma count_dvd (d A M : ℕ) (hd : 0 < d) :
    (((Icc 1 M).filter (fun n => d ∣ A * n)).card : ℝ) ≤ M * Nat.gcd d A / d := by
  have hg : 0 < Nat.gcd d A := Nat.gcd_pos_of_pos_left _ hd
  have hdd : d = Nat.gcd d A * (d / Nat.gcd d A) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left d A)).symm
  have hd' : 0 < d / Nat.gcd d A := Nat.div_pos (Nat.gcd_le_left _ hd) hg
  have hcop : Nat.Coprime (d / Nat.gcd d A) (A / Nat.gcd d A) := Nat.coprime_div_gcd_div_gcd hg
  have hsub : (Icc 1 M).filter (fun n => d ∣ A * n) ⊆
      (Ioc 0 M).filter (fun n => d / Nat.gcd d A ∣ n) := by
    intro n hn
    simp only [mem_filter, mem_Icc, mem_Ioc] at hn ⊢
    refine ⟨⟨by omega, hn.1.2⟩, ?_⟩
    have h1 : Nat.gcd d A * (d / Nat.gcd d A) ∣ Nat.gcd d A * ((A / Nat.gcd d A) * n) := by
      rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d A), ← hdd]; exact hn.2
    exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg h1)
  have h1 := card_le_card hsub
  rw [Nat.Ioc_filter_dvd_card_eq_div] at h1
  calc (((Icc 1 M).filter (fun n => d ∣ A * n)).card : ℝ) ≤ ((M / (d / Nat.gcd d A) : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ (M : ℝ) / ((d / Nat.gcd d A : ℕ) : ℝ) := Nat.cast_div_le
    _ = _ := by
        have hdr : (d : ℝ) = (Nat.gcd d A : ℝ) * ((d / Nat.gcd d A : ℕ) : ℝ) := by
          exact_mod_cast hdd
        have h0 : ((d / Nat.gcd d A : ℕ) : ℝ) ≠ 0 := by positivity
        have h0' : ((Nat.gcd d A : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hdr]; field_simp

lemma n_sum (A s M : ℕ) (hs : 0 < s) :
    ∑ n ∈ Icc 1 M, (Nat.gcd (A * n) s : ℝ) ≤ M * s.divisors.card * Nat.gcd s A := by
  have step : ∀ n ∈ Icc 1 M, (Nat.gcd (A * n) s : ℝ) ≤
      ∑ d ∈ s.divisors, if d ∣ A * n then (d : ℝ) else 0 := by
    intro n _
    have hmem : Nat.gcd (A * n) s ∈ s.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hs.ne'⟩
    have := Finset.single_le_sum (f := fun d => if d ∣ A * n then (d : ℝ) else 0)
      (fun d _ => by positivity) hmem
    simpa [Nat.gcd_dvd_left] using this
  calc _ ≤ ∑ n ∈ Icc 1 M, ∑ d ∈ s.divisors, if d ∣ A * n then (d : ℝ) else 0 := sum_le_sum step
    _ = ∑ d ∈ s.divisors, (d : ℝ) * (((Icc 1 M).filter (fun n => d ∣ A * n)).card : ℝ) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl (fun d _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ d ∈ s.divisors, (d : ℝ) * (M * Nat.gcd d A / d) := by
        refine sum_le_sum (fun d hd => ?_)
        gcongr
        exact count_dvd d A M (Nat.pos_of_mem_divisors hd)
    _ ≤ ∑ d ∈ s.divisors, (M : ℝ) * Nat.gcd s A := by
        refine sum_le_sum (fun d hd => ?_)
        have hd0 : (d : ℝ) ≠ 0 := by have := Nat.pos_of_mem_divisors hd; positivity
        rw [mul_div_cancel₀ _ hd0]
        gcongr
        exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hs)
          (Nat.gcd_dvd_gcd_of_dvd_left A (Nat.dvd_of_mem_divisors hd))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma lt_of_mem_dyadic {S : ℝ} (hS : 0 ≤ S) {s : ℕ} (hs : s ∈ dyadic S) :
    S < s ∧ (s : ℝ) ≤ 2 * S := by
  simp only [dyadic, mem_Ioc] at hs
  exact ⟨(Nat.floor_lt hS).mp hs.1, (Nat.le_floor_iff (by linarith)).mp hs.2⟩

lemma s_sum (A : ℕ) (hA : 0 < A) (S : ℝ) (hS : 0 < S) :
    ∑ s ∈ dyadic S, (Nat.gcd s A : ℝ) / s ≤ 2 * A.divisors.card := by
  have step : ∀ s ∈ dyadic S, (Nat.gcd s A : ℝ) / s ≤
      ∑ e ∈ A.divisors, if e ∣ s then (e : ℝ) / s else 0 := by
    intro s _
    have hmem : Nat.gcd s A ∈ A.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hA.ne'⟩
    have := Finset.single_le_sum (f := fun e => if e ∣ s then (e : ℝ) / s else 0)
      (fun e _ => by positivity) hmem
    simpa [Nat.gcd_dvd_left] using this
  calc _ ≤ ∑ s ∈ dyadic S, ∑ e ∈ A.divisors, if e ∣ s then (e : ℝ) / s else 0 := sum_le_sum step
    _ = ∑ e ∈ A.divisors, ∑ s ∈ (dyadic S).filter (fun s => e ∣ s), (e : ℝ) / s := by
        rw [Finset.sum_comm]
        exact sum_congr rfl (fun e _ => (Finset.sum_filter _ _).symm)
    _ ≤ ∑ e ∈ A.divisors, (2 : ℝ) := by
        refine sum_le_sum (fun e he => ?_)
        have he0 : 0 < e := Nat.pos_of_mem_divisors he
        have he0' : (0 : ℝ) < e := by exact_mod_cast he0
        have hsub : (dyadic S).filter (fun s => e ∣ s) ⊆ (Ioc 0 ⌊2 * S⌋₊).filter (fun s => e ∣ s) :=
          filter_subset_filter _ (Ioc_subset_Ioc_left (Nat.zero_le _))
        have hcard := card_le_card hsub
        rw [Nat.Ioc_filter_dvd_card_eq_div] at hcard
        have hc2 : (((dyadic S).filter (fun s => e ∣ s)).card : ℝ) ≤ 2 * S / e := by
          calc (((dyadic S).filter (fun s => e ∣ s)).card : ℝ) ≤ ((⌊2 * S⌋₊ / e : ℕ) : ℝ) := by
                exact_mod_cast hcard
            _ ≤ (⌊2 * S⌋₊ : ℝ) / e := Nat.cast_div_le
            _ ≤ 2 * S / e := by gcongr; exact Nat.floor_le (by linarith)
        calc ∑ s ∈ (dyadic S).filter (fun s => e ∣ s), (e : ℝ) / s
            ≤ ∑ s ∈ (dyadic S).filter (fun s => e ∣ s), (e : ℝ) / S := by
              refine sum_le_sum (fun s hs => ?_)
              have := (lt_of_mem_dyadic hS.le (mem_filter.mp hs).1).1
              gcongr
          _ = (((dyadic S).filter (fun s => e ∣ s)).card : ℝ) * (e / S) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * S / e) * (e / S) := by gcongr
          _ = 2 := by field_simp
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma inner_bound (a : ℤ) (ha : a ≠ 0) (W : ℝ) (hW : 0 ≤ W) (w : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hw : ∀ c n r s, 0 < c → 0 < n → 0 < r → 0 < s → ‖w c n r s‖ ≤ W / ((s : ℝ) * c))
    (M n r s : ℕ) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) (Q : ℕ → Prop) [DecidablePred Q] :
    ‖∑ c ∈ (Icc 1 M).filter Q, w c n r s * kloosterman 0 (a * n) (s * c)‖ ≤
      W * (((a.natAbs * n).divisors.card : ℝ) * ((Nat.gcd (a.natAbs * n) s : ℝ) / s) *
        (1 + Real.log M)) := by
  calc _ ≤ ∑ c ∈ (Icc 1 M).filter Q, ‖w c n r s * kloosterman 0 (a * n) (s * c)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ c ∈ (Icc 1 M).filter Q, W * (‖kloosterman 0 (a * n) (s * c)‖ / ((s : ℝ) * c)) := by
        refine sum_le_sum (fun c hc => ?_)
        have hc0 : 0 < c := (mem_Icc.mp (mem_filter.mp hc).1).1
        rw [norm_mul, mul_div_assoc', mul_comm W, mul_div_assoc]
        rw [mul_comm]
        gcongr
        exact hw c n r s hc0 hn hr hs
    _ ≤ ∑ c ∈ Icc 1 M, W * (‖kloosterman 0 (a * n) (s * c)‖ / ((s : ℝ) * c)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = W * ∑ c ∈ Icc 1 M, ‖kloosterman 0 (a * n) (s * c)‖ / ((s : ℝ) * c) := by
        rw [Finset.mul_sum]
    _ ≤ _ := by gcongr; exact A_bound a ha n s M hn hs

end Z

/-- The zero-frequency contribution. -/
theorem zero_part_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ C N R S : ℝ, 1 ≤ C → 1 ≤ N → 1 ≤ R → 1 / 2 ≤ S →
    ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b →
    ∀ a : ℤ, a ≠ 0 → ∀ W : ℝ, 0 ≤ W → ∀ w : ℕ → ℕ → ℕ → ℕ → ℂ,
      (∀ c n r s, 0 < c → 0 < n → 0 < r → 0 < s → ‖w c n r s‖ ≤ W / ((s : ℝ) * c)) →
      ‖∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
        ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, b n r s *
          ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => Nat.Coprime c r),
            w c n r s * kloosterman 0 (a * n) (s * c)‖ ≤
        K * (|(a : ℝ)| * C * N * R * S) ^ ε * W * Real.sqrt (N * R) *
          Real.sqrt (bTildeNormSq b N R S 1) := by
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨K₁, hK₁, hτ⟩ := Kl.tau_bound hδ
  set Kc : ℝ := 1 + 2 ^ (ε / 3) / (ε / 3) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨2 * K₁ ^ 2 * Kc * 2 ^ ε, by positivity, ?_⟩
  intro C N R S hC hN hR hS b _hb a ha W hW w hw
  have hA0 : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hA1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast hA0
  have hAa : (a.natAbs : ℝ) = |(a : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hS0 : 0 < S := by linarith
  have h2P : (2 : ℝ) * (|(a : ℝ)| * C * N * R * S) = (a.natAbs : ℝ) * C * N * R * (2 * S) := by
    rw [hAa]; ring
  set P := |(a : ℝ)| * C * N * R * S with hP
  have hP0 : 0 ≤ P := by positivity
  set X := (2 * P) ^ (ε / 3) with hX
  have hCNR : 1 ≤ C * N * R :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hN) hR
  have h2S : (1 : ℝ) ≤ 2 * S := by linarith
  have h2P1 : 1 ≤ 2 * P := by
    rw [h2P, show (a.natAbs : ℝ) * C * N * R * (2 * S) = a.natAbs * (C * N * R) * (2 * S) by ring]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA1 hCNR) h2S
  have hX1 : 1 ≤ X := Real.one_le_rpow h2P1 hδ.le
  have hX0 : 0 ≤ X := by linarith
  have hXle : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * P → x ^ (ε / 3) ≤ X :=
    fun x hx h => Real.rpow_le_rpow hx h hδ.le
  have hτA : (a.natAbs.divisors.card : ℝ) ≤ K₁ * X := by
    refine (hτ _).trans ?_
    gcongr
    refine hXle _ (by positivity) ?_
    rw [h2P, show (a.natAbs : ℝ) * C * N * R * (2 * S) = a.natAbs * (C * N * R * (2 * S)) by ring]
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hCNR h2S)
  have hτs : ∀ s ∈ dyadic S, (s.divisors.card : ℝ) ≤ K₁ * X := by
    intro s hs
    refine (hτ _).trans ?_
    gcongr
    refine hXle _ (by positivity) ?_
    have hA2 : 1 ≤ (a.natAbs : ℝ) * C * N * R :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hA1 hC) hN) hR
    rw [h2P, show (a.natAbs : ℝ) * C * N * R * (2 * S) = (2 * S) * (a.natAbs * C * N * R) by ring]
    exact (Z.lt_of_mem_dyadic hS0.le hs).2.trans (le_mul_of_one_le_right (by positivity) hA2)
  have hτn : ∀ n ∈ Icc 1 ⌊N⌋₊, ((a.natAbs * n).divisors.card : ℝ) ≤ K₁ * X := by
    intro n hn
    refine (hτ _).trans ?_
    gcongr
    refine hXle _ (by positivity) ?_
    have hnN : (n : ℝ) ≤ N :=
      (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
    rw [h2P, show (a.natAbs : ℝ) * C * N * R * (2 * S) = (a.natAbs * N) * (C * R * (2 * S)) by ring]
    push_cast
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hR) h2S))
    gcongr
  have hL0 : 0 ≤ 1 + Real.log (⌊2 * C⌋₊ : ℕ) := by
    have := Real.log_natCast_nonneg ⌊2 * C⌋₊; linarith
  have hL : 1 + Real.log (⌊2 * C⌋₊ : ℕ) ≤ Kc * X := by
    have h1 := Real.log_le_rpow_div (Nat.cast_nonneg ⌊2 * C⌋₊) hδ
    have hM : ((⌊2 * C⌋₊ : ℕ) : ℝ) ≤ 2 * (2 * P) := by
      refine (Nat.floor_le (by linarith)).trans ?_
      rw [h2P, show (a.natAbs : ℝ) * C * N * R * (2 * S) = C * (a.natAbs * N * R * (2 * S)) by ring]
      have : 1 ≤ (a.natAbs : ℝ) * N * R * (2 * S) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hA1 hN) hR) h2S
      nlinarith
    have h2 : ((⌊2 * C⌋₊ : ℕ) : ℝ) ^ (ε / 3) ≤ 2 ^ (ε / 3) * X := by
      rw [hX, ← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hM hδ.le
    have h3 : Real.log (⌊2 * C⌋₊ : ℕ) ≤ 2 ^ (ε / 3) * X / (ε / 3) :=
      h1.trans (div_le_div_of_nonneg_right h2 hδ.le)
    rw [hKc]
    have : 2 ^ (ε / 3) * X / (ε / 3) = 2 ^ (ε / 3) / (ε / 3) * X := by ring
    nlinarith
  have hr0 : ∀ r ∈ dyadic R, 0 < r := fun r hr => by
    have := (Z.lt_of_mem_dyadic (by linarith) hr).1
    exact_mod_cast (by linarith : (0 : ℝ) < r)
  have hs0 : ∀ s ∈ dyadic S, 0 < s := fun s hs => by
    have := (Z.lt_of_mem_dyadic hS0.le hs).1
    exact_mod_cast (by linarith : (0 : ℝ) < s)
  have step1 : ‖∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
        ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, b n r s *
          ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => Nat.Coprime c r),
            w c n r s * kloosterman 0 (a * n) (s * c)‖ ≤
      ∑ r ∈ dyadic R, ∑ s ∈ dyadic S, ∑ n ∈ Icc 1 ⌊N⌋₊,
        ‖b n r s‖ * (W * (K₁ * X * (Kc * X) * ((Nat.gcd (a.natAbs * n) s : ℝ) / s))) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
    refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun s hs => ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)))
    have hs' := hs0 s (mem_filter.mp hs).1
    refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
    have hn0 : 0 < n := (mem_Icc.mp hn).1
    rw [norm_mul]
    gcongr
    refine (Z.inner_bound a ha W hW w hw _ n r s hn0 (hr0 r hr) hs' _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hW
    calc ((a.natAbs * n).divisors.card : ℝ) * ((Nat.gcd (a.natAbs * n) s : ℝ) / s) *
          (1 + Real.log (⌊2 * C⌋₊ : ℕ))
        = ((Nat.gcd (a.natAbs * n) s : ℝ) / s) *
          (((a.natAbs * n).divisors.card : ℝ) * (1 + Real.log (⌊2 * C⌋₊ : ℕ))) := by ring
      _ ≤ ((Nat.gcd (a.natAbs * n) s : ℝ) / s) * (K₁ * X * (Kc * X)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hτn n hn) hL hL0 (by positivity))
            (by positivity)
      _ = _ := by ring
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (dyadic R ×ˢ (dyadic S ×ˢ Icc 1 ⌊N⌋₊))
    (fun p => ‖b p.2.2 p.1 p.2.1‖) (fun p => (Nat.gcd (a.natAbs * p.2.2) p.2.1 : ℝ) / p.2.1)
  simp only [Finset.sum_product] at hcs
  have hB : ∑ r ∈ dyadic R, ∑ s ∈ dyadic S, ∑ n ∈ Icc 1 ⌊N⌋₊, ‖b n r s‖ ^ 2 ≤
      bTildeNormSq b N R S 1 := by
    have hsubR : dyadic R ⊆ Icc 1 ⌊2 * R⌋₊ := fun r hr => by
      simp only [dyadic, mem_Ioc, mem_Icc] at hr ⊢; omega
    have hsubS : dyadic S ⊆ Icc 1 ⌊2 * S⌋₊ := fun r hr => by
      simp only [dyadic, mem_Ioc, mem_Icc] at hr ⊢; omega
    calc _ ≤ ∑ r ∈ Icc 1 ⌊2 * R⌋₊, ∑ s ∈ dyadic S, ∑ n ∈ Icc 1 ⌊N⌋₊, ‖b n r s‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsubR (fun _ _ _ => by positivity)
      _ ≤ ∑ r ∈ Icc 1 ⌊2 * R⌋₊, ∑ s ∈ Icc 1 ⌊2 * S⌋₊, ∑ n ∈ Icc 1 ⌊N⌋₊, ‖b n r s‖ ^ 2 :=
          sum_le_sum fun r _ => sum_le_sum_of_subset_of_nonneg hsubS (fun _ _ _ => by positivity)
      _ = _ := by
          unfold bTildeNormSq
          simp only [mul_one]
          rw [eq_comm, Finset.sum_comm]
          refine sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
  have hGs : ∑ r ∈ dyadic R, ∑ s ∈ dyadic S, ∑ n ∈ Icc 1 ⌊N⌋₊,
      ((Nat.gcd (a.natAbs * n) s : ℝ) / s) ^ 2 ≤ (2 * K₁ * X) ^ 2 * (N * R) := by
    have hss : ∑ s ∈ dyadic S, ∑ n ∈ Icc 1 ⌊N⌋₊, (Nat.gcd (a.natAbs * n) s : ℝ) / s ≤
        N * (K₁ * X) * (2 * (K₁ * X)) := by
      calc _ = ∑ s ∈ dyadic S, (∑ n ∈ Icc 1 ⌊N⌋₊, (Nat.gcd (a.natAbs * n) s : ℝ)) / s := by
            refine sum_congr rfl fun s _ => ?_; rw [Finset.sum_div]
        _ ≤ ∑ s ∈ dyadic S, ((⌊N⌋₊ : ℕ) * s.divisors.card * Nat.gcd s a.natAbs : ℝ) / s := by
            refine sum_le_sum fun s hs => ?_
            gcongr
            exact Z.n_sum _ s _ (hs0 s hs)
        _ ≤ ∑ s ∈ dyadic S, N * (K₁ * X) * ((Nat.gcd s a.natAbs : ℝ) / s) := by
            refine sum_le_sum fun s hs => ?_
            rw [mul_div_assoc]
            gcongr
            · exact Nat.floor_le (by linarith)
            · exact hτs s hs
        _ = N * (K₁ * X) * ∑ s ∈ dyadic S, (Nat.gcd s a.natAbs : ℝ) / s := by rw [Finset.mul_sum]
        _ ≤ N * (K₁ * X) * (2 * (K₁ * X)) := by
            gcongr
            exact (Z.s_sum _ hA0 S hS0).trans (by linarith)
    have hcard : ((dyadic R).card : ℝ) ≤ 2 * R := by
      have : (dyadic R).card ≤ ⌊2 * R⌋₊ := by simp only [dyadic, Nat.card_Ioc]; omega
      exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
    calc _ ≤ ∑ r ∈ dyadic R, ∑ s ∈ dyadic S, ∑ n ∈ Icc 1 ⌊N⌋₊,
          (Nat.gcd (a.natAbs * n) s : ℝ) / s := by
          refine sum_le_sum fun r _ => sum_le_sum fun s hs => sum_le_sum fun n _ => ?_
          refine pow_le_of_le_one (by positivity) ?_ two_ne_zero
          refine div_le_one_of_le₀ ?_ (by positivity)
          exact_mod_cast Nat.gcd_le_right _ (hs0 s hs)
      _ = ((dyadic R).card : ℝ) * ∑ s ∈ dyadic S, ∑ n ∈ Icc 1 ⌊N⌋₊,
          (Nat.gcd (a.natAbs * n) s : ℝ) / s := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * R) * (N * (K₁ * X) * (2 * (K₁ * X))) := by
          gcongr
      _ = _ := by ring
  have hX3 : X ^ 3 = 2 ^ ε * P ^ ε := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by norm_num) hP0]
    norm_num
  have hsq : Real.sqrt ((2 * K₁ * X) ^ 2 * (N * R)) = 2 * K₁ * X * Real.sqrt (N * R) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  refine step1.trans ?_
  calc _ = W * K₁ * Kc * X ^ 2 * ∑ r ∈ dyadic R, ∑ s ∈ dyadic S, ∑ n ∈ Icc 1 ⌊N⌋₊,
        ‖b n r s‖ * ((Nat.gcd (a.natAbs * n) s : ℝ) / s) := by
        rw [Finset.mul_sum]; refine sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]; refine sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]; refine sum_congr rfl fun n _ => ?_
        ring
    _ ≤ W * K₁ * Kc * X ^ 2 * (Real.sqrt (bTildeNormSq b N R S 1) *
          Real.sqrt ((2 * K₁ * X) ^ 2 * (N * R))) := by
        gcongr
        refine hcs.trans ?_
        gcongr
    _ = _ := by
        rw [hsq]
        have : (2 * K₁ ^ 2 * Kc * 2 ^ ε) * P ^ ε = 2 * K₁ ^ 2 * Kc * X ^ 3 := by rw [hX3]; ring
        rw [this]; ring


end Compl

end Goldbach1745928.V7.Spectral
