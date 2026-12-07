import Goldbach1745928.V7.Lichtman.Prop52Statement
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean

/-!
# Divisor moments of `mn - a` (for the dispersion bound)

`∑_{m ≤ 3M} ∑_{n ∼ N, mn ≠ a} τ(|mn - a|)^B ≪_B MN (log MN)^{K_B}` for `|a| ≤ (MN)²`.
Elementary route: a short-interval moment bound via the greedy factorisation
`τ(n)^B ≤ 2^{sB} + ∑_{d | n, d ≤ n^{1/4}} τ(d)^{sB}`, then Cauchy–Schwarz with
`#{(m,n) : mn = j} ≤ τ(j)`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

namespace DivMoment

theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]; exact Finset.card_mul_le

theorem card_divisors_listProd_le (L : List ℕ) :
    L.prod.divisors.card ≤ (L.map fun l => l.divisors.card).prod := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.prod_cons, List.map_cons]
    exact (card_divisors_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

/-- Greedy splitting: `n = s * ∏ L` with `s ≤ y` and every `l ∈ L` either a prime `> y`
or a number in `(y, y²]`. -/
theorem greedy_split {y : ℕ} (hy : 1 ≤ y) :
    ∀ n : ℕ, 1 ≤ n → ∃ s : ℕ, ∃ L : List ℕ, s * L.prod = n ∧ s ≤ y ∧
      ∀ l ∈ L, y < l ∧ (l.Prime ∨ l ≤ y * y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · have hpp : n.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨m, hnm⟩ := Nat.minFac_dvd n
    generalize n.minFac = p at hpp hnm
    subst hnm
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at hn
      · exact h
    have hmlt : m < p * m := by
      have := hpp.two_le; nlinarith
    obtain ⟨s, L, hsL, hs, hL⟩ := ih m hmlt hm
    by_cases hpy : y < p
    · refine ⟨s, p :: L, ?_, hs, ?_⟩
      · simp only [List.prod_cons]; rw [← hsL]; ring
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact ⟨hpy, Or.inl hpp⟩
        · exact hL l hl
    · rw [not_lt] at hpy
      by_cases hps : p * s ≤ y
      · refine ⟨p * s, L, ?_, hps, hL⟩
        rw [mul_assoc, hsL]
      · rw [not_le] at hps
        refine ⟨1, (p * s) :: L, ?_, hy, ?_⟩
        · simp only [List.prod_cons]; rw [← hsL]; ring
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl
          · exact ⟨hps, Or.inr (Nat.mul_le_mul hpy hs)⟩
          · exact hL l hl
  · refine ⟨1, [], ?_, hy, by simp⟩
    simp; omega


/-- Landreau-type bound: `τ(n) ≤ 8 τ(d)^4` for some `d ∣ n` with `d² ≤ n`. -/
theorem exists_small_divisor_card_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ d, d ∣ n ∧ d * d ≤ n ∧ n.divisors.card ≤ 8 * d.divisors.card ^ 4 := by
  set S := n.divisors.filter (fun d : ℕ => d * d ≤ n) with hS
  have h1S : 1 ∈ S := by simp [hS]; omega
  obtain ⟨d, hdS, hdG⟩ := Finset.exists_mem_eq_sup S ⟨1, h1S⟩ (fun d : ℕ => d.divisors.card)
  set G := S.sup (fun d : ℕ => d.divisors.card) with hG
  have hdS' := hdS
  simp only [hS, Finset.mem_filter, Nat.mem_divisors] at hdS'
  refine ⟨d, hdS'.1.1, hdS'.2, ?_⟩
  rw [← hdG]
  have hle : ∀ e, e ∣ n → e * e ≤ n → e.divisors.card ≤ G := fun e he hee =>
    Finset.le_sup (f := fun d : ℕ => d.divisors.card)
      (by simp [hS, he, hee]; omega)
  have hG1 : 1 ≤ G := by
    have := hle 1 (one_dvd n) (by omega); simpa using this
  set y := Nat.sqrt (Nat.sqrt n) with hy
  have hy1 : 1 ≤ y := by
    rw [hy, Nat.le_sqrt, Nat.le_sqrt]; omega
  have hyy : y * y * (y * y) ≤ n := by
    have h1 : y * y ≤ Nat.sqrt n := Nat.sqrt_le _
    have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le _
    exact (Nat.mul_le_mul h1 h1).trans h2
  have hny : n < (y + 1) ^ 4 := by
    have h1 : Nat.sqrt n < (y + 1) * (y + 1) := Nat.lt_succ_sqrt _
    have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt _
    have h3 : Nat.sqrt n + 1 ≤ (y + 1) * (y + 1) := h1
    calc n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := h2
      _ ≤ ((y + 1) * (y + 1)) * ((y + 1) * (y + 1)) := Nat.mul_le_mul h3 h3
      _ = (y + 1) ^ 4 := by ring
  obtain ⟨s, L, hsL, hs, hL⟩ := greedy_split hy1 n hn
  have hLdvd : L.prod ∣ n := ⟨s, by rw [← hsL]; ring⟩
  have hsdvd : s ∣ n := ⟨L.prod, hsL.symm⟩
  have hsmall : ∀ e, e ∣ n → e ≤ y * y → e.divisors.card ≤ G := fun e he hey =>
    hle e he ((Nat.mul_le_mul hey hey).trans hyy)
  -- length bound
  have hlen : L.length ≤ 3 := by
    have hpow : (y + 1) ^ L.length ≤ L.prod := by
      have := List.pow_card_le_prod L (y + 1) (fun l hl => (hL l hl).1)
      exact this
    have hprod : L.prod ≤ n := Nat.le_of_dvd (by omega) hLdvd
    by_contra hc
    have : (y + 1) ^ 4 ≤ (y + 1) ^ L.length := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hLb : ∀ c ∈ L.map (fun l => l.divisors.card), c ≤ 2 * G := by
    intro c hc
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
    rcases (hL l hl).2 with hp | hl2
    · rw [Nat.Prime.divisors hp, Finset.card_pair hp.one_lt.ne]; omega
    · have := hsmall l ((List.dvd_prod hl).trans hLdvd) hl2; omega
  have hsG : s.divisors.card ≤ G := hsmall s hsdvd (hs.trans (Nat.le_mul_self y))
  calc n.divisors.card = (s * L.prod).divisors.card := by rw [hsL]
    _ ≤ s.divisors.card * (L.map fun l => l.divisors.card).prod :=
        (card_divisors_mul_le _ _).trans (Nat.mul_le_mul_left _ (card_divisors_listProd_le L))
    _ ≤ G * (2 * G) ^ L.length := by
        apply Nat.mul_le_mul hsG
        simpa using List.prod_le_pow_card _ _ hLb
    _ ≤ G * (2 * G) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hlen)
    _ = 8 * G ^ 4 := by ring


open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry in
theorem card_divisors_pow_le_fouvryTau (r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ((n.divisors.card : ℝ)) ^ r ≤ (fouvryTau (2 ^ r) n : ℝ) := by
  have := fouvryTau_pow_le 2 r hn
  rw [fouvryTau_two] at this
  exact_mod_cast this

theorem Icc_one_eq_Ioc_zero (N : ℕ) : Icc 1 N = Ioc 0 N := by
  ext; simp only [mem_Icc, mem_Ioc]; omega

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry in
theorem sum_card_divisors_pow_le (r : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ j ∈ Icc 1 ⌊x⌋₊, ((j.divisors.card : ℝ)) ^ r ≤ x * (1 + Real.log x) ^ (2 ^ r - 1) := by
  rw [Icc_one_eq_Ioc_zero]
  refine le_trans (sum_le_sum fun j hj => card_divisors_pow_le_fouvryTau r
    (mem_Ioc.mp hj).1.ne') ?_
  exact sum_fouvryTau_le_real (Nat.one_le_two_pow) hx

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry in
theorem sum_card_divisors_pow_div_le (r : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ j ∈ Icc 1 ⌊x⌋₊, ((j.divisors.card : ℝ)) ^ r / j ≤ (1 + Real.log x) ^ (2 ^ r) := by
  rw [Icc_one_eq_Ioc_zero]
  refine le_trans (sum_le_sum fun j hj => div_le_div_of_nonneg_right
    (card_divisors_pow_le_fouvryTau r (mem_Ioc.mp hj).1.ne') (Nat.cast_nonneg j)) ?_
  exact sum_fouvryTau_div_le_real _ hx

theorem card_filter_dvd_sub_le (J d : ℕ) (a : ℤ) :
    #{j ∈ (Icc 1 J : Finset ℕ) | (d : ℤ) ∣ ((j : ℕ) : ℤ) - a} ≤ J / d + 1 := by
  calc #{j ∈ (Icc 1 J : Finset ℕ) | (d : ℤ) ∣ ((j : ℕ) : ℤ) - a} ≤ #(range (J / d + 1)) := by
        apply Finset.card_le_card_of_injOn (fun j => j / d)
        · intro j hj
          simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hj
          simp only [coe_range, Set.mem_Iio]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hj.1.2)
        · intro j₁ hj₁ j₂ hj₂ h
          simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hj₁ hj₂
          simp only at h
          have h12 : (j₁ : ℤ) % d = (j₂ : ℤ) % d := by
            have e1 : (j₁ : ℤ) % d = a % d :=
              (Int.ModEq.eq ((Int.modEq_iff_dvd.mpr hj₁.2)).symm)
            have e2 : (j₂ : ℤ) % d = a % d :=
              (Int.ModEq.eq ((Int.modEq_iff_dvd.mpr hj₂.2)).symm)
            rw [e1, e2]
          have h12' : j₁ % d = j₂ % d := by exact_mod_cast h12
          rw [← Nat.div_add_mod j₁ d, ← Nat.div_add_mod j₂ d, h, h12']
    _ = J / d + 1 := card_range _


/-- Pointwise: `τ(|j - a|)^{2B} ≤ 64^B ∑_{d ≤ 3X, d ∣ j - a} τ(d)^{8B}`. -/
theorem sq_term_le (B : ℕ) {X : ℝ} (hX : 1 ≤ X) (a : ℤ) (ha : |(a : ℝ)| ≤ X ^ 2)
    {j : ℕ} (hj : (j : ℝ) ≤ 6 * X) :
    (if (j : ℤ) = a then (0 : ℝ) else ((((j : ℤ) - a).natAbs.divisors.card : ℝ)) ^ B) ^ 2 ≤
      64 ^ B * ∑ d ∈ Icc 1 ⌊3 * X⌋₊,
        (if (d : ℤ) ∣ (j : ℤ) - a then ((d.divisors.card : ℝ)) ^ (8 * B) else 0) := by
  have hnn : 0 ≤ ∑ d ∈ Icc 1 ⌊3 * X⌋₊,
      (if (d : ℤ) ∣ (j : ℤ) - a then ((d.divisors.card : ℝ)) ^ (8 * B) else 0) :=
    sum_nonneg fun d _ => by split_ifs <;> positivity
  split_ifs with hja
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  set k := ((j : ℤ) - a).natAbs with hk
  have hk0 : k ≠ 0 := by rw [hk]; omega
  obtain ⟨d, hdk, hdd, hτ⟩ := exists_small_divisor_card_le (Nat.one_le_iff_ne_zero.mpr hk0)
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdk (Nat.pos_of_ne_zero hk0)
  have hkR : (k : ℝ) = |(j : ℝ) - a| := by
    rw [hk, Nat.cast_natAbs]; push_cast; rfl
  have hdX : (d : ℝ) ≤ 3 * X := by
    have h1 : ((d : ℝ)) * d ≤ k := by exact_mod_cast hdd
    have h2 : |(j : ℝ) - a| ≤ j + |(a : ℝ)| :=
      abs_sub_le_iff.mpr ⟨by linarith [neg_abs_le (a : ℝ)],
        by linarith [le_abs_self (a : ℝ), (Nat.cast_nonneg j : (0:ℝ) ≤ j)]⟩
    nlinarith
  have hdD : d ∈ Icc 1 ⌊3 * X⌋₊ := mem_Icc.mpr ⟨hd1, Nat.le_floor hdX⟩
  have hdvd : (d : ℤ) ∣ (j : ℤ) - a := Int.natCast_dvd.mpr hdk
  calc ((k.divisors.card : ℝ) ^ B) ^ 2 = (k.divisors.card : ℝ) ^ (2 * B) := by ring
    _ ≤ (8 * (d.divisors.card : ℝ) ^ 4) ^ (2 * B) :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hτ) _
    _ = 64 ^ B * (d.divisors.card : ℝ) ^ (8 * B) := by
        have e1 : (8 : ℝ) ^ (2 * B) = 64 ^ B := by rw [pow_mul]; norm_num
        have e2 : ((d.divisors.card : ℝ) ^ 4) ^ (2 * B) = (d.divisors.card : ℝ) ^ (8 * B) := by
          rw [← pow_mul]; ring_nf
        rw [mul_pow, e1, e2]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hs := single_le_sum (f := fun d : ℕ =>
          (if (d : ℤ) ∣ (j : ℤ) - a then ((d.divisors.card : ℝ)) ^ (8 * B) else 0))
          (fun d _ => ite_nonneg (by positivity) le_rfl) hdD
        simp only [hdvd, if_true] at hs
        exact hs


theorem sum_sq_term_le (B : ℕ) {X : ℝ} (hX : 1 ≤ X) (a : ℤ) (ha : |(a : ℝ)| ≤ X ^ 2) :
    ∑ j ∈ Icc 1 ⌊6 * X⌋₊,
      (if (j : ℤ) = a then (0 : ℝ) else ((((j : ℤ) - a).natAbs.divisors.card : ℝ)) ^ B) ^ 2 ≤
      64 ^ B * (6 * X * (1 + Real.log (3 * X)) ^ (2 ^ (8 * B)) +
        3 * X * (1 + Real.log (3 * X)) ^ (2 ^ (8 * B) - 1)) := by
  have h3X : 1 ≤ 3 * X := by linarith
  calc _ ≤ ∑ j ∈ Icc 1 ⌊6 * X⌋₊, 64 ^ B * ∑ d ∈ Icc 1 ⌊3 * X⌋₊,
        (if (d : ℤ) ∣ (j : ℤ) - a then ((d.divisors.card : ℝ)) ^ (8 * B) else 0) := by
        apply sum_le_sum
        intro j hj
        apply sq_term_le B hX a ha
        exact (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hj).2
    _ = 64 ^ B * ∑ d ∈ Icc 1 ⌊3 * X⌋₊,
        (#{j ∈ (Icc 1 ⌊6 * X⌋₊ : Finset ℕ) | (d : ℤ) ∣ ((j : ℕ) : ℤ) - a} : ℝ) *
          ((d.divisors.card : ℝ)) ^ (8 * B) := by
        rw [← mul_sum, sum_comm]
        congr 1
        apply sum_congr rfl
        intro d _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ 64 ^ B * ∑ d ∈ Icc 1 ⌊3 * X⌋₊, (6 * X / d + 1) * ((d.divisors.card : ℝ)) ^ (8 * B) := by
        gcongr with d hd
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
        have h1 := card_filter_dvd_sub_le ⌊6 * X⌋₊ d a
        have h2 : (((⌊6 * X⌋₊ / d : ℕ)) : ℝ) ≤ (⌊6 * X⌋₊ : ℝ) / d := Nat.cast_div_le
        have h3 : (⌊6 * X⌋₊ : ℝ) / d ≤ 6 * X / d :=
          div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) (by linarith)
        have h1' : (#{j ∈ (Icc 1 ⌊6 * X⌋₊ : Finset ℕ) | (d : ℤ) ∣ ((j : ℕ) : ℤ) - a} : ℝ) ≤
            ((⌊6 * X⌋₊ / d : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        linarith
    _ = 64 ^ B * (6 * X * ∑ d ∈ Icc 1 ⌊3 * X⌋₊, ((d.divisors.card : ℝ)) ^ (8 * B) / d +
          ∑ d ∈ Icc 1 ⌊3 * X⌋₊, ((d.divisors.card : ℝ)) ^ (8 * B)) := by
        congr 1
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro d _
        ring
    _ ≤ _ := by
        gcongr
        · exact sum_card_divisors_pow_div_le _ h3X
        · exact sum_card_divisors_pow_le _ h3X


theorem one_add_log_mul_pow_le {X c : ℝ} (hX : 1 ≤ X) (hc1 : 1 ≤ c) (hc6 : c ≤ 6)
    {e E : ℕ} (heE : e ≤ E) :
    (1 + Real.log (c * X)) ^ e ≤ 6 ^ E * (Real.log X + 1) ^ E := by
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlc : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlc0 : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hsplit : Real.log (c * X) = Real.log c + Real.log X :=
    Real.log_mul (by linarith) (by linarith)
  have h0 : 0 ≤ 1 + Real.log (c * X) := by rw [hsplit]; linarith
  have h1 : 1 + Real.log (c * X) ≤ 6 * (Real.log X + 1) := by rw [hsplit]; linarith
  calc (1 + Real.log (c * X)) ^ e ≤ (6 * (Real.log X + 1)) ^ e := pow_le_pow_left₀ h0 h1 e
    _ ≤ (6 * (Real.log X + 1)) ^ E := pow_le_pow_right₀ (by linarith) heE
    _ = 6 ^ E * (Real.log X + 1) ^ E := mul_pow _ _ _

theorem fiber_card_le (P : Finset (ℕ × ℕ)) {j : ℕ} (hj : j ≠ 0) :
    #{x ∈ P | x.1 * x.2 = j} ≤ j.divisors.card := by
  calc #{x ∈ P | x.1 * x.2 = j} ≤ #(j.divisorsAntidiagonal) := by
        apply card_le_card
        intro x hx
        simp only [mem_filter] at hx
        simp [Nat.mem_divisorsAntidiagonal, hx.2, hj]
    _ = j.divisors.card := by rw [← Nat.map_div_right_divisors, card_map]

end DivMoment

/-- Divisor moments of `mn - a` over `m ≤ 3M`, `n ∼ N`, `mn ≠ a`. -/
theorem sum_card_divisors_mn_sub_pow (B : ℕ) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ (M N : ℝ) (a : ℤ), 1 ≤ M → 1 ≤ N →
      |(a : ℝ)| ≤ (M * N) ^ 2 →
      ∑ m ∈ Icc 1 ⌊3 * M⌋₊, ∑ n ∈ dyadic N,
        (if ((m * n : ℕ) : ℤ) = a then (0 : ℝ)
          else ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ B) ≤
        C * (M * N) * (Real.log (M * N) + 1) ^ K := by
  set E : ℕ := 2 ^ (8 * B) + 3 with hE
  refine ⟨(6 + 9 * 64 ^ B) * 6 ^ E, (E : ℝ), by positivity, by positivity, ?_⟩
  intro M N a hM hN ha
  rw [Real.rpow_natCast]
  set X := M * N with hXdef
  have hX : 1 ≤ X := by nlinarith
  set F : ℕ → ℝ := fun j => if (j : ℤ) = a then (0 : ℝ)
    else ((((j : ℤ) - a).natAbs.divisors.card : ℝ)) ^ B with hF
  have hF0 : ∀ j, 0 ≤ F j := fun j => by simp only [hF]; split_ifs <;> positivity
  set P := Icc 1 ⌊3 * M⌋₊ ×ˢ dyadic N with hP
  have hPimg : P.image (fun x => x.1 * x.2) ⊆ Icc 1 ⌊6 * X⌋₊ := by
    intro j hj
    obtain ⟨⟨m, n⟩, hx, rfl⟩ := mem_image.mp hj
    simp only [hP, dyadic, mem_product, mem_Icc, mem_Ioc] at hx
    have hm : (m : ℝ) ≤ 3 * M := (Nat.le_floor_iff (by linarith)).mp hx.1.2
    have hn : (n : ℝ) ≤ 2 * N := (Nat.le_floor_iff (by linarith)).mp hx.2.2
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hn1 : 1 ≤ n := by omega
    refine mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
      Nat.le_floor ?_⟩
    push_cast
    rw [hXdef]; nlinarith
  calc _ = ∑ x ∈ P, F (x.1 * x.2) := by rw [hP, sum_product]
    _ = ∑ j ∈ P.image (fun x => x.1 * x.2), #{x ∈ P | x.1 * x.2 = j} • F j := sum_comp _ _
    _ ≤ ∑ j ∈ P.image (fun x => x.1 * x.2), (((j.divisors.card : ℝ)) ^ 2 + F j ^ 2) := by
        apply sum_le_sum
        intro j hj
        have hj0 : j ≠ 0 := by have := mem_Icc.mp (hPimg hj); omega
        have hc : (#{x ∈ P | x.1 * x.2 = j} : ℝ) ≤ j.divisors.card := by
          exact_mod_cast DivMoment.fiber_card_le P hj0
        rw [nsmul_eq_mul]
        have := hF0 j
        nlinarith [sq_nonneg ((j.divisors.card : ℝ) - F j)]
    _ ≤ ∑ j ∈ Icc 1 ⌊6 * X⌋₊, (((j.divisors.card : ℝ)) ^ 2 + F j ^ 2) :=
        sum_le_sum_of_subset_of_nonneg hPimg (fun j _ _ => by positivity)
    _ = ∑ j ∈ Icc 1 ⌊6 * X⌋₊, ((j.divisors.card : ℝ)) ^ 2 +
          ∑ j ∈ Icc 1 ⌊6 * X⌋₊, F j ^ 2 := sum_add_distrib
    _ ≤ 6 * X * (1 + Real.log (6 * X)) ^ (2 ^ 2 - 1) +
          64 ^ B * (6 * X * (1 + Real.log (3 * X)) ^ (2 ^ (8 * B)) +
            3 * X * (1 + Real.log (3 * X)) ^ (2 ^ (8 * B) - 1)) :=
        add_le_add (DivMoment.sum_card_divisors_pow_le 2 (by linarith)) (DivMoment.sum_sq_term_le B hX a ha)
    _ ≤ 6 * X * (6 ^ E * (Real.log X + 1) ^ E) +
          64 ^ B * (6 * X * (6 ^ E * (Real.log X + 1) ^ E) +
            3 * X * (6 ^ E * (Real.log X + 1) ^ E)) := by
        gcongr
        · exact DivMoment.one_add_log_mul_pow_le hX (by norm_num) le_rfl (by rw [hE]; exact le_add_self)
        · exact DivMoment.one_add_log_mul_pow_le hX (by norm_num) (by norm_num) (Nat.le_add_right _ _)
        · exact DivMoment.one_add_log_mul_pow_le hX (by norm_num) (by norm_num)
            ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))
    _ = (6 + 9 * 64 ^ B) * 6 ^ E * X * (Real.log X + 1) ^ E := by ring

end Goldbach1745928.V7.Lichtman
