import Goldbach1745928.V7.Spectral.LargeSieveP3Sum

/-!
# P3 leaf: the diagonal weight sum (spec1)

For `m₁ ∈ M ⊆ [lo, lo + L]`:
`∑_{m₂ ∈ M} (∑_{e | c, e | m₁ - m₂} e) · G(|m₁ - m₂|) ≤ 3Xσ(c) + 6τ(c)√(XY)`,
`G(0) = X`, `G(n) = min(X, Y/n²)`; then the Schur/AM-GM step for the double sum.
-/

open Finset

namespace Goldbach1745928.V7.Spectral.P3

lemma fiber_sum (Gn : ℕ → ℝ) (hG : ∀ n, 0 ≤ Gn n) {M : Finset ℤ} {lo : ℤ} {L : ℕ}
    (hM : ∀ m ∈ M, lo ≤ m ∧ m ≤ lo + L) {m1 : ℤ} (hm1 : m1 ∈ M) {e : ℕ} (he : 0 < e) :
    ∑ m2 ∈ M.filter (fun m2 => e ∣ (m1 - m2).natAbs), Gn (m1 - m2).natAbs ≤
      Gn 0 + 2 * ∑ n ∈ Icc 1 L, Gn (e * n) := by
  set S := M.filter (fun m2 => e ∣ (m1 - m2).natAbs)
  set φ : ℤ → ℤ := fun m2 => (m2 - m1) / e
  have heZ : (0 : ℤ) < e := by exact_mod_cast he
  have hdec : ∀ m2 ∈ S, m2 - m1 = e * φ m2 := by
    intro m2 hm2
    have hd : (e : ℤ) ∣ m1 - m2 := Int.natCast_dvd.2 (mem_filter.1 hm2).2
    have hd' : (e : ℤ) ∣ m2 - m1 := by
      rw [show m2 - m1 = -(m1 - m2) by ring]; exact dvd_neg.2 hd
    exact (Int.mul_ediv_cancel' hd').symm
  have hinj : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y := by
    intro x hx y hy h
    have := hdec x hx; have := hdec y hy
    rw [h] at *; linarith
  have hval : ∀ m2 ∈ S, Gn (m1 - m2).natAbs = (fun t : ℤ => Gn (e * t.natAbs)) (φ m2) := by
    intro m2 hm2
    simp only
    congr 1
    rw [show m1 - m2 = -(m2 - m1) by ring, Int.natAbs_neg, hdec m2 hm2, Int.natAbs_mul,
      Int.natAbs_natCast]
  rw [sum_congr rfl hval, ← sum_image (f := fun t : ℤ => Gn (e * t.natAbs)) hinj]
  have hsub : S.image φ ⊆ Icc (-(L : ℤ)) L := by
    intro t ht
    obtain ⟨m2, hm2, rfl⟩ := mem_image.1 ht
    have h1 := hM m1 hm1
    have h2 := hM m2 (mem_filter.1 hm2).1
    have hd := hdec m2 hm2
    have hb : |(e : ℤ) * φ m2| ≤ L := by rw [← hd, abs_le]; constructor <;> omega
    have : |φ m2| ≤ L := by
      calc |φ m2| ≤ |(e : ℤ)| * |φ m2| := le_mul_of_one_le_left (abs_nonneg _)
              (by rw [abs_of_pos heZ]; omega)
        _ = |(e : ℤ) * φ m2| := (abs_mul _ _).symm
        _ ≤ L := hb
    rw [mem_Icc]; exact abs_le.1 this
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hG _).trans ?_
  have := sum_Icc_sym (fun n => Gn (e * n)) L
  simpa using this

/-- Diagonal weight: `X` at `0`, `min(X, Y/n²)` otherwise. -/
noncomputable def gW (X Y : ℝ) (n : ℕ) : ℝ := if n = 0 then X else min X (Y / (n : ℝ) ^ 2)

lemma gW_nonneg {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (n : ℕ) : 0 ≤ gW X Y n := by
  unfold gW; split_ifs
  · exact hX
  · exact le_min hX (by positivity)

lemma gW_fiber {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) {e : ℕ} (he : 0 < e) (L : ℕ) :
    (e : ℝ) * (gW X Y 0 + 2 * ∑ n ∈ Icc 1 L, gW X Y (e * n)) ≤
      3 * X * e + 6 * Real.sqrt (X * Y) := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : ∑ n ∈ Icc 1 L, gW X Y (e * n) = ∑ n ∈ Icc 1 L, min X ((Y / (e : ℝ) ^ 2) / (n : ℝ) ^ 2) := by
    refine sum_congr rfl fun n hn => ?_
    have hn0 : e * n ≠ 0 := Nat.mul_ne_zero he.ne' (by simp at hn; omega)
    simp only [gW, hn0, if_false]
    congr 1; push_cast; rw [div_div, mul_pow]
  have h2 := sum_min_inv_sq hX (by positivity : 0 ≤ Y / (e : ℝ) ^ 2) L
  have h3 : Real.sqrt (X * (Y / (e : ℝ) ^ 2)) = Real.sqrt (X * Y) / e := by
    rw [show X * (Y / (e : ℝ) ^ 2) = X * Y / (e : ℝ) ^ 2 by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq heR.le]
  rw [h1, show gW X Y 0 = X by simp [gW]]
  rw [h3] at h2
  have : (e : ℝ) * (3 * (Real.sqrt (X * Y) / e)) = 3 * Real.sqrt (X * Y) := by field_simp
  nlinarith

theorem diag_weight {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (c : ℕ) {M : Finset ℤ} {lo : ℤ} {L : ℕ}
    (hM : ∀ m ∈ M, lo ≤ m ∧ m ≤ lo + L) {m1 : ℤ} (hm1 : m1 ∈ M) :
    ∑ m2 ∈ M, (∑ e ∈ c.divisors.filter (· ∣ (m1 - m2).natAbs), (e : ℝ)) *
        gW X Y (m1 - m2).natAbs ≤
      3 * X * (∑ e ∈ c.divisors, (e : ℝ)) + 6 * (c.divisors.card : ℝ) * Real.sqrt (X * Y) := by
  have hre : ∀ m2 ∈ M, (∑ e ∈ c.divisors.filter (· ∣ (m1 - m2).natAbs), (e : ℝ)) *
      gW X Y (m1 - m2).natAbs =
      ∑ e ∈ c.divisors, if e ∣ (m1 - m2).natAbs then (e : ℝ) * gW X Y (m1 - m2).natAbs else 0 := by
    intro m2 _
    rw [sum_filter, sum_mul]
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl hre, sum_comm]
  have hin : ∀ e ∈ c.divisors, ∑ m2 ∈ M,
      (if e ∣ (m1 - m2).natAbs then (e : ℝ) * gW X Y (m1 - m2).natAbs else 0) ≤
      3 * X * e + 6 * Real.sqrt (X * Y) := by
    intro e he
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    rw [← sum_filter, ← mul_sum]
    refine le_trans ?_ (gW_fiber hX hY he0 L)
    exact mul_le_mul_of_nonneg_left
      (fiber_sum (gW X Y) (gW_nonneg hX.le hY) hM hm1 he0) (by positivity)
  refine (sum_le_sum hin).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring

/-- Schur / AM-GM for a symmetric nonnegative weight. -/
theorem schur_sym (M : Finset ℤ) (a : ℤ → ℝ) (W : ℤ → ℤ → ℝ) (hW0 : ∀ m1 m2, 0 ≤ W m1 m2)
    (hsym : ∀ m1 m2, W m1 m2 = W m2 m1) {B : ℝ} (hB : ∀ m1 ∈ M, ∑ m2 ∈ M, W m1 m2 ≤ B) :
    ∑ m1 ∈ M, ∑ m2 ∈ M, a m1 * a m2 * W m1 m2 ≤ B * ∑ m ∈ M, a m ^ 2 := by
  have h1 : ∀ m1 m2, a m1 * a m2 * W m1 m2 ≤
      (a m1 ^ 2 * W m1 m2 + a m2 ^ 2 * W m2 m1) / 2 := by
    intro m1 m2
    rw [← hsym m1 m2]
    nlinarith [hW0 m1 m2, sq_nonneg (a m1 - a m2), mul_nonneg (hW0 m1 m2) (sq_nonneg (a m1 - a m2))]
  have h2 : ∑ m1 ∈ M, ∑ m2 ∈ M, (a m1 ^ 2 * W m1 m2 + a m2 ^ 2 * W m2 m1) / 2 =
      ∑ m1 ∈ M, a m1 ^ 2 * ∑ m2 ∈ M, W m1 m2 := by
    simp only [add_div, sum_add_distrib]
    rw [sum_comm (f := fun m1 m2 => a m2 ^ 2 * W m2 m1 / 2)]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m1 _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun m2 _ => ?_
    ring
  calc ∑ m1 ∈ M, ∑ m2 ∈ M, a m1 * a m2 * W m1 m2
      ≤ ∑ m1 ∈ M, ∑ m2 ∈ M, (a m1 ^ 2 * W m1 m2 + a m2 ^ 2 * W m2 m1) / 2 :=
        sum_le_sum fun m1 _ => sum_le_sum fun m2 _ => h1 m1 m2
    _ = ∑ m1 ∈ M, a m1 ^ 2 * ∑ m2 ∈ M, W m1 m2 := h2
    _ ≤ ∑ m1 ∈ M, a m1 ^ 2 * B :=
        sum_le_sum fun m1 hm1 => mul_le_mul_of_nonneg_left (hB m1 hm1) (sq_nonneg _)
    _ = B * ∑ m ∈ M, a m ^ 2 := by rw [← sum_mul, mul_comm]

end Goldbach1745928.V7.Spectral.P3
