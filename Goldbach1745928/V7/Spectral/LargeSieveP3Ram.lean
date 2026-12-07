import Goldbach1745928.V7.Spectral.Kloosterman

/-!
# P3 leaf: Ramanujan sums (spec1)

`ramanujan_norm_le`: `‖∑_{a<c, (a,c)=1} e(ah/c)‖ ≤ ∑_{e ∣ c, e ∣ |h|} e` for `h ∈ ℤ`.

Ported (with `eAdd` and `h ∈ ℤ`) from calr3/ternary-goldbach (Apache-2.0),
`TernaryGoldbach/MinorArcs/Montgomery.lean` (`e_eq_one_iff`, `sum_e_range`,
`sum_moebius_divisors`) and `TernaryGoldbach/MajorArcs/Singular.lean` (`ramanujan_sum`),
via refs/gp (goldbach-proofs).
-/

open Finset Complex
open ArithmeticFunction (moebius)
open scoped ArithmeticFunction.Moebius

namespace Goldbach1745928.V7.Spectral.P3

theorem eAdd_eq_one_iff (t : ℝ) : eAdd t = 1 ↔ ∃ n : ℤ, t = n := by
  rw [eAdd, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    have : ((t : ℂ) - n) * (2 * Real.pi * I) = 0 := by rw [sub_mul, ← hn]; ring
    have := (mul_eq_zero.1 this).resolve_right hpi
    exact_mod_cast sub_eq_zero.1 this
  · rintro ⟨n, rfl⟩; exact ⟨n, by push_cast; ring⟩

theorem sum_eAdd_range (m n : ℕ) (hm : 1 ≤ m) :
    ∑ b ∈ range m, eAdd (b * n / m) = if m ∣ n then (m : ℂ) else 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hterm : ∀ b : ℕ, eAdd (b * n / m) = eAdd (n / m) ^ b := fun b => by
    rw [← Kl.eAdd_nat_mul]; congr 1; ring
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have : eAdd ((m : ℝ) * k / m) = 1 := (eAdd_eq_one_iff _).2 ⟨k, by push_cast; field_simp⟩
    push_cast
    simp [this]
  · have hne : eAdd (n / m) ≠ 1 := by
      intro h
      obtain ⟨k, hk⟩ := (eAdd_eq_one_iff _).1 h
      apply hdvd
      have : (n : ℝ) = m * k := by field_simp at hk; linarith
      have hk0 : (0 : ℤ) ≤ k := by
        by_contra hneg; push Not at hneg
        have : (k : ℝ) < 0 := by exact_mod_cast hneg
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [show (0 : ℝ) < m by positivity]
      have hz : (n : ℤ) = m * k := by exact_mod_cast this
      refine ⟨k.toNat, ?_⟩
      have : ((n : ℕ) : ℤ) = ((m * k.toNat : ℕ) : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg hk0]; exact hz
      exact_mod_cast this
    rw [geom_sum_eq hne]
    have : eAdd (n / m) ^ m = 1 := by
      rw [← Kl.eAdd_nat_mul, (eAdd_eq_one_iff _).2 ⟨n, by push_cast; field_simp⟩]
    rw [this]; simp

theorem sum_moebius_divisors (g : ℕ) (_hg : 1 ≤ g) :
    ∑ d ∈ g.divisors, (μ d : ℂ) = if g = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f g)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  simp [ArithmeticFunction.intCoe_apply]

theorem ramanujan_sum (q n : ℕ) (hq : 1 ≤ q) :
    ∑ a ∈ (range q).filter q.Coprime, eAdd (a * n / q) =
      ∑ d ∈ q.divisors, (μ d : ℂ) * (if q / d ∣ n then ((q / d : ℕ) : ℂ) else 0) := by
  rw [sum_filter]
  have h1 : ∀ a ∈ range q, (if q.Coprime a then eAdd (a * n / q) else 0) =
      ∑ d ∈ q.divisors, if d ∣ a then (μ d : ℂ) * eAdd (a * n / q) else 0 := by
    intro a _
    have hg : 1 ≤ Nat.gcd q a := Nat.gcd_pos_of_pos_left _ (by omega)
    have := sum_moebius_divisors (Nat.gcd q a) hg
    rw [← sum_filter]
    have hfilt : q.divisors.filter (· ∣ a) = (Nat.gcd q a).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    rw [hfilt, ← sum_mul, this]
    simp only [Nat.Coprime]
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.mem_divisors] at hd
  obtain ⟨⟨m, hm⟩, _⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
  have hqd : q / d = m := by rw [hm, Nat.mul_div_cancel_left _ hd0]
  rw [← sum_filter, ← mul_sum]
  have himg : (range q).filter (d ∣ ·) =
      (range m).map ⟨(d * ·), mul_right_injective₀ hd0.ne'⟩ := by
    ext a
    simp only [mem_filter, mem_range, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨ha, ⟨b, rfl⟩⟩
      exact ⟨b, by rw [hm] at ha; exact (Nat.mul_lt_mul_left hd0).1 ha, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨by rw [hm]; exact (Nat.mul_lt_mul_left hd0).2 hb, dvd_mul_right _ _⟩
  rw [himg, sum_map]
  have h3 : ∀ b ∈ range m, eAdd (((d * b : ℕ) : ℝ) * n / q) = eAdd (b * n / m) := by
    intro b _
    congr 1; rw [hm]; push_cast
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    field_simp
  simp only [Function.Embedding.coeFn_mk]
  rw [sum_congr rfl h3, sum_eAdd_range m n hm1, hqd]

theorem ramanujan_nat_le (q n : ℕ) (hq : 1 ≤ q) :
    ‖∑ a ∈ (range q).filter q.Coprime, eAdd (a * n / q)‖ ≤
      ∑ e ∈ q.divisors.filter (· ∣ n), (e : ℝ) := by
  rw [ramanujan_sum q n hq]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ d ∈ q.divisors, ‖(μ d : ℂ) * (if q / d ∣ n then ((q / d : ℕ) : ℂ) else 0)‖ ≤
      (if q / d ∣ n then ((q / d : ℕ) : ℝ) else 0) := by
    intro d _
    rw [norm_mul]
    have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    split_ifs
    · rw [Complex.norm_natCast]; exact mul_le_of_le_one_left (by positivity) hμ
    · simp
  refine (sum_le_sum hb).trans (le_of_eq ?_)
  rw [← sum_filter]
  refine sum_nbij' (fun d => q / d) (fun e => q / e) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd ⊢
    exact ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hd.1.2⟩, hd.2⟩
  · intro e he
    simp only [mem_filter, Nat.mem_divisors] at he ⊢
    refine ⟨⟨Nat.div_dvd_of_dvd he.1.1, he.1.2⟩, ?_⟩
    rw [Nat.div_div_self he.1.1 he.1.2]; exact he.2
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 hd.1.2
  · intro e he
    simp only [mem_filter, Nat.mem_divisors] at he
    exact Nat.div_div_self he.1.1 he.1.2
  · intro d _; rfl

lemma eAdd_neg (t : ℝ) : eAdd (-t) = (starRingEnd ℂ) (eAdd t) := by
  rw [eAdd, eAdd, ← Complex.exp_conj]; congr 1; simp [map_mul, Complex.conj_ofReal, map_ofNat]

/-- **Ramanujan sum bound**, integer argument, in the `kloosterman` filter convention. -/
theorem ramanujan_int_le (q : ℕ) (hq : 1 ≤ q) (h : ℤ) :
    ‖∑ a ∈ (range q).filter (fun x => Nat.Coprime x q), eAdd ((a : ℝ) * h / q)‖ ≤
      ∑ e ∈ q.divisors.filter (· ∣ h.natAbs), (e : ℝ) := by
  have hf : (range q).filter (fun x => Nat.Coprime x q) = (range q).filter q.Coprime := by
    ext x; simp [Nat.coprime_comm]
  rw [hf]
  rcases le_or_gt 0 h with h0 | h0
  · have : (h : ℝ) = (h.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast h0)]
    simp_rw [this]
    exact ramanujan_nat_le q h.natAbs hq
  · have : ∀ a : ℕ, eAdd ((a : ℝ) * h / q) =
        (starRingEnd ℂ) (eAdd ((a : ℝ) * (h.natAbs : ℕ) / q)) := by
      intro a
      rw [← eAdd_neg]; congr 1
      rw [Nat.cast_natAbs, abs_of_neg (by exact_mod_cast h0)]; push_cast; ring
    simp_rw [this]
    rw [← map_sum, Complex.norm_conj]
    exact ramanujan_nat_le q h.natAbs hq

end Goldbach1745928.V7.Spectral.P3
