import Goldbach1745928.V7.Transfer.LargeRoughSWMob

/-!
# `lem:rough-sw`, coefficient `a = μ`: assembly
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace Goldbach1745928.V7.Transfer.RoughSW

open Goldbach1745928.V7.Lichtman

theorem rough_mob_sw {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℝ → ℝ) (X₀ : ℝ), ∀ x : ℝ, X₀ ≤ x → ∀ U : ℝ, x ^ (3 * δ) ≤ U → U ≤ x →
      ∀ (lo hi : ℕ) (A : ℝ), 1 < A → ∀ d q c : ℕ, 1 ≤ d → 1 ≤ q → c.Coprime q →
        |rdisc (rseq (z0 x) lo hi (fun n => (μ n : ℝ))) U d q c| ≤
          K A * U * (d.divisors.card : ℝ) ^ 3 / Real.log U ^ A := by
  obtain ⟨cM, hcM, hMert⟩ := prod_24_le_log
  obtain ⟨X₀, hX⟩ := x_facts hδ
  have hms : ∀ A : ℝ, ∃ C X : ℝ, MobPrefix (A + 2) (2 * A) C X :=
    fun A => mobius_sw (A + 2) (2 * A)
  choose Cm Xm hm using hms
  set Λ : ℝ → ℝ := fun A => max 4 (2 * Real.log (Xm A))
  refine ⟨fun A => 4 * 2 ^ (A + 2) * max (Cm A) 0 + tailK δ cM A + 4 * Λ A ^ A + 4 +
      2 * (2 * A) ^ A, X₀, fun x hx U hxU hUx lo hi A hA d q c hd hq hc => ?_⟩
  obtain ⟨hx1, hx2, hx, hU0, hU1, hz0⟩ := hX x hx U hxU hUx
  have hA0 : 0 < A := by linarith
  have hd0 : d ≠ 0 := by omega
  rw [rdisc_rseq_eq hz0]
  set D := d * primorial ⌊z0 x⌋₊
  have hD0 : D ≠ 0 := mul_ne_zero hd0 (primorial_pos _).ne'
  set L := max ⌊U⌋₊ (lo - 1)
  set R := min ⌊2 * U⌋₊ (hi - 1)
  have hR : (R : ℝ) ≤ 2 * U :=
    le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (by linarith))
  set G : ℕ → ℝ := fun n => if n.Coprime D then (μ n : ℝ) else 0
  have hG : ∀ m, |G m| ≤ 1 := by
    intro m; simp only [G]; split_ifs
    · exact abs_mu_real m
    · simp
  -- common quantities
  set lU := Real.log U
  have hlU : 0 < lU ^ A := Real.rpow_pos_of_pos (by linarith) _
  have hτ : 1 ≤ (d.divisors.card : ℝ) ^ 3 := by
    have : 1 ≤ d.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hd0⟩
    exact one_le_pow₀ (by exact_mod_cast this)
  set P := U * (d.divisors.card : ℝ) ^ 3 / lU ^ A
  have hP0 : 0 ≤ P := by positivity
  have hUP : U / lU ^ A ≤ P := by
    simp only [P]; rw [mul_div_assoc]
    have : 0 ≤ U / lU ^ A := by positivity
    calc U / lU ^ A = 1 * (U / lU ^ A) := by ring
      _ ≤ (d.divisors.card : ℝ) ^ 3 * (U / lU ^ A) := mul_le_mul_of_nonneg_right hτ this
      _ = U * ((d.divisors.card : ℝ) ^ 3 / lU ^ A) := by ring
  have hK : ∀ k : ℝ, k * U * (d.divisors.card : ℝ) ^ 3 / lU ^ A = k * P := by
    intro k; simp only [P]; ring
  have hU1' : 1 ≤ U := le_of_lt ((Real.log_pos_iff hU0.le).mp (by linarith))
  have hlp := logpow_le hU1' hA0
  have hYU : U ^ (1 / 2 : ℝ) ≤ U := Real.rpow_le_self_of_one_le hU1' (by norm_num)
  have hpos1 : 0 ≤ 4 * 2 ^ (A + 2) * max (Cm A) 0 :=
    by have := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (A + 2); positivity
  have hpos2 : 0 ≤ tailK δ cM A := by unfold tailK; positivity
  have hΛ4 : 4 ≤ Λ A := le_max_left _ _
  have hpos3 : 0 ≤ 4 * Λ A ^ A := by
    have := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < Λ A) A; positivity
  have hpos4 : 0 ≤ 2 * (2 * A) ^ A := by
    have := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < 2 * A) A; positivity
  rw [hK]
  show _ ≤ (4 * 2 ^ (A + 2) * max (Cm A) 0 + tailK δ cM A + 4 * Λ A ^ A + 4 +
      2 * (2 * A) ^ A) * P
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases hbad : lU < Λ A
  · -- small `U`: trivial bound
    have h1 := pdisc_trivial hG (by omega : 0 < q) c L R
    have h2 : lU ^ A ≤ Λ A ^ A := Real.rpow_le_rpow (by linarith) hbad.le hA0.le
    have h3 : U ≤ Λ A ^ A * (U / lU ^ A) := by
      rw [mul_div_assoc', le_div_iff₀ hlU]
      nlinarith [mul_le_mul_of_nonneg_left h2 hU0.le]
    have h4 : Λ A ^ A * (U / lU ^ A) ≤ Λ A ^ A * P :=
      mul_le_mul_of_nonneg_left hUP (by linarith)
    nlinarith
  push Not at hbad
  by_cases hbig : lU ^ A < q
  · -- large modulus
    have h1 := pdisc_bigq hG (by omega : 0 < q) c L R
    have h2 : (R : ℝ) / q ≤ 2 * U / lU ^ A := by
      calc (R : ℝ) / q ≤ 2 * U / q := div_le_div_of_nonneg_right hR hqpos.le
        _ ≤ 2 * U / lU ^ A := div_le_div_of_nonneg_left (by linarith) hlU hbig.le
    have h3 : 1 ≤ (2 * A) ^ A * (U / lU ^ A) := by
      rw [mul_div_assoc', le_div_iff₀ hlU, one_mul]
      have := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < 2 * A) A
      nlinarith
    have h4 : (2 * A) ^ A * (U / lU ^ A) ≤ (2 * A) ^ A * P :=
      mul_le_mul_of_nonneg_left hUP (by linarith)
    have h5 : 2 * U / lU ^ A ≤ 2 * P := by rw [mul_div_assoc]; linarith
    nlinarith
  push Not at hbig
  -- main case
  have hXm : Xm A ≤ 2 * U ^ (1 / 2 : ℝ) := by
    have hY0 : 0 < U ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hU0 _
    by_cases hX0 : Xm A ≤ 0
    · linarith
    push Not at hX0
    have : Real.log (Xm A) ≤ Real.log (U ^ (1 / 2 : ℝ)) := by
      rw [Real.log_rpow hU0]
      have := le_trans (le_max_right _ _) hbad
      linarith
    have := (Real.log_le_log_iff hX0 hY0).mp this
    linarith
  have hmain := generic_bound (a := fun n => (μ n : ℝ)) (g := fun n => (μ n : ℝ))
    (h := fun b => if b.primeFactors ⊆ D.primeFactors then (1 : ℝ) else 0)
    hδ hcM hA0 hMert hx1 hx2 hx hU0 hU1 hUx hxU abs_mu_real hd0
    (fun b => by split_ifs <;> simp)
    (fun n _ => ident_mob hD0) (by omega) hc L R hR
    (fun b => 2 * max (Cm A) 0 * (2 * U / b) / (1 / 2 * lU) ^ (A + 2))
    (fun b => by
      have := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < 1 / 2 * lU) (A + 2)
      positivity)
    (fun b hb hbY r hr => mob_E_bound (hm A) hA0 hU0 (le_trans hΛ4 hbad) hXm hq hbig hr
      (mem_Icc.mp hb).1 hbY hR)
  have hsum := mob_main_sum (A := A) (C := max (Cm A) 0) (le_max_right _ _) hU0 rfl
    (by linarith [le_trans hΛ4 hbad]) R
  have h6 : 4 * 2 ^ (A + 2) * max (Cm A) 0 * U / lU ^ A ≤
      4 * 2 ^ (A + 2) * max (Cm A) 0 * P := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hUP hpos1
  have h7 : tailK δ cM A * U * (d.divisors.card : ℝ) ^ 3 / lU ^ A = tailK δ cM A * P := hK _
  have hP4 : 0 ≤ 4 * P := by positivity
  nlinarith

end Goldbach1745928.V7.Transfer.RoughSW
