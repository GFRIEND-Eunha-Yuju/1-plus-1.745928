import Goldbach1745928.V7.Transfer.LargeRoughSWGeneric

/-!
# `lem:rough-sw`, coefficient `a = 1`

`1_{(n,D)=1} = ∑_{b ∣ n} 1_{b∣D} μ(b)`; the plain discrepancies of `1` are `O(1)`, so the
`b ≤ U^{1/2}` part is `O(U^{1/2})`, and the tail is handled by Rankin.
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace Goldbach1745928.V7.Transfer.RoughSW

open Goldbach1745928.V7.Lichtman

theorem rough_one_sw {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℝ → ℝ) (X₀ : ℝ), ∀ x : ℝ, X₀ ≤ x → ∀ U : ℝ, x ^ (3 * δ) ≤ U → U ≤ x →
      ∀ (lo hi : ℕ) (A : ℝ), 1 < A → ∀ d q c : ℕ, 1 ≤ d → 1 ≤ q → c.Coprime q →
        |rdisc (rseq (z0 x) lo hi (fun _ => 1)) U d q c| ≤
          K A * U * (d.divisors.card : ℝ) ^ 3 / Real.log U ^ A := by
  obtain ⟨cM, hcM, hMert⟩ := prod_24_le_log
  obtain ⟨X₀, hX⟩ := x_facts hδ
  refine ⟨fun A => 2 * (2 * A) ^ A + tailK δ cM A, X₀,
    fun x hx U hxU hUx lo hi A hA d q c hd hq hc => ?_⟩
  obtain ⟨hx1, hx2, hx, hU0, hU1, hz0⟩ := hX x hx U hxU hUx
  have hA0 : 0 < A := by linarith
  have hd0 : d ≠ 0 := by omega
  rw [rdisc_rseq_eq hz0]
  set D := d * primorial ⌊z0 x⌋₊
  have hD0 : D ≠ 0 := mul_ne_zero hd0 (primorial_pos _).ne'
  set R := min ⌊2 * U⌋₊ (hi - 1)
  have hR : (R : ℝ) ≤ 2 * U :=
    le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (by linarith))
  have hmain := generic_bound (a := fun _ => 1) (g := fun _ => 1)
    (h := fun b => if b ∣ D then (μ b : ℝ) else 0) hδ hcM hA0 hMert hx1 hx2 hx hU0 hU1 hUx hxU
    (by simp) hd0
    (fun b => by
      by_cases hb : b ∣ D
      · rw [if_pos hb, if_pos (Nat.primeFactors_mono hb hD0)]; exact abs_mu_real b
      · rw [if_neg hb, abs_zero]; split_ifs <;> norm_num)
    (fun n hn => ident_one hn) (by omega) hc (max ⌊U⌋₊ (lo - 1)) R hR (fun _ => 2)
    (fun _ => by norm_num) (fun b _ _ r _ => pdisc_one_le (by omega) r _ _)
  refine hmain.trans ?_
  have hY0 : 0 ≤ U ^ (1 / 2 : ℝ) := (Real.rpow_pos_of_pos hU0 _).le
  have hcard := card_le_Y hY0 R
  have hsum : ∑ b ∈ Icc 1 R with ((b : ℕ) : ℝ) ≤ U ^ (1 / 2 : ℝ), (2 : ℝ) ≤
      2 * U ^ (1 / 2 : ℝ) := by
    rw [sum_const, nsmul_eq_mul]; linarith
  have hτ : 1 ≤ (d.divisors.card : ℝ) ^ 3 := by
    have : 1 ≤ d.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hd0⟩
    exact one_le_pow₀ (by exact_mod_cast this)
  have hlp := logpow_le (le_of_lt ((Real.log_pos_iff hU0.le).mp (by linarith))) hA0
  have hlU : 0 < Real.log U ^ A := Real.rpow_pos_of_pos (by linarith) _
  have hUU : U ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) = U := by
    rw [← Real.rpow_add hU0]; norm_num
  have h2 : 2 * U ^ (1 / 2 : ℝ) ≤ 2 * (2 * A) ^ A * U * (d.divisors.card : ℝ) ^ 3 /
      Real.log U ^ A := by
    rw [le_div_iff₀ hlU]
    have hpos : 0 ≤ 2 * (2 * A) ^ A * U := by positivity
    calc 2 * U ^ (1 / 2 : ℝ) * Real.log U ^ A ≤ 2 * U ^ (1 / 2 : ℝ) *
          ((2 * A) ^ A * U ^ (1 / 2 : ℝ)) := by gcongr
      _ = 2 * (2 * A) ^ A * (U ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ)) := by ring
      _ = 2 * (2 * A) ^ A * U := by rw [hUU]
      _ ≤ 2 * (2 * A) ^ A * U * (d.divisors.card : ℝ) ^ 3 := le_mul_of_one_le_right hpos hτ
  calc _ ≤ 2 * U ^ (1 / 2 : ℝ) + tailK δ cM A * U * (d.divisors.card : ℝ) ^ 3 /
        Real.log U ^ A := by linarith
    _ ≤ _ := by
        rw [add_mul, add_mul, add_div]
        linarith

end Goldbach1745928.V7.Transfer.RoughSW
