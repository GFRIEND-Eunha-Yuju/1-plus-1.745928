import Goldbach1745928.V7.Sieve.ProfData
import Goldbach1745928.V7.Upper.Caps

/-! # The initial term `4/ρ · 𝓕(Θ/ρ)` of (U)

`s 𝓕(s)` is nondecreasing on `[3, ∞)`, so `𝓕(x) ≤ (k/m) 𝓕(k/m) / x` for `3 ≤ x ≤ k/m`. -/

namespace Goldbach1745928.V7.Upper

open Sieve Set

theorem mul_vF_mono {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) : x * vF x ≤ y * vF y := by
  obtain ⟨hc, hd⟩ := P_facts (a := x) (b := y) (by linarith)
  exact taylor_mono hxy hc hd fun t ht => vf_nonneg (by linarith [ht.1])

theorem vF_le_of_grid {x y U : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) (hU : vF y ≤ U) :
    vF x ≤ y * U / x := by
  rw [le_div_iff₀ (by linarith), mul_comm]
  exact (mul_vF_mono hx hxy).trans (mul_le_mul_of_nonneg_left hU (by linarith))

theorem profTable_3022_Fu : (rowAt profTable 3022).Fu = 33094614594373 := by decide +kernel

theorem init_le : 4 / ρU * vF (ΘU / ρU) ≤ 6689761 / 1000000 := by
  have hrow := (profTable_ok (k := 3022) (by norm_num) (by norm_num)).2.1
  rw [profTable_3022_Fu] at hrow
  have h := vF_le_of_grid (x := ΘU / ρU) (y := ((3022 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ))
    (by norm_num [ΘU, ρU]) (by norm_num [ΘU, ρU]) hrow
  calc 4 / ρU * vF (ΘU / ρU) ≤ 4 / ρU * (((3022 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) *
        (((33094614594373 : ℤ) : ℝ) / ((10 ^ 14 : ℕ) : ℝ)) / (ΘU / ρU)) :=
      mul_le_mul_of_nonneg_left h (by norm_num [ρU])
    _ ≤ _ := by norm_num [ΘU, ρU]

end Goldbach1745928.V7.Upper
