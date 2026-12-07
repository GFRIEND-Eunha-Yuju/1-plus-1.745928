import Goldbach1745928.V7.Lichtman.Prop52Statement
import Goldbach1745928.V7.Lichtman.DispersionBDHMain
import Goldbach1745928.V7.Lichtman.DispersionBDHDiv
import Goldbach1745928.V7.Lichtman.DispersionBDHArith

/-!
# Barban–Davenport–Halberstam for Siegel–Walfisz sequences

For a 1-bounded real sequence `α` on `n ∼ N` satisfying `SiegelWalfiszAt`,
`∑_{s ≤ S} ∑_{(b,s)=1} (∑_{n ≡ b (s)} α_n - φ(s)⁻¹ ∑_{(n,s)=1} α_n)² ≪ N²/(log N)^A + S N (log N)^{K₀}`.
Route: Parseval over Dirichlet characters mod `s`, reduction to primitive characters
(`χ` mod `s = t u` induced by `χ*` mod `t`: `∑ α χ = ∑_{(n,u)=1} α χ*`), the large sieve
`chen1973Lemma2_equationThree_complex_fixed` for conductors `t > (log N)^{A'}` (for each fixed
`u` the sequence `α 1_{(·,u)=1}` is fixed), and `SiegelWalfiszAt` (with `d = u`) for small `t`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

/-- Barban–Davenport–Halberstam for Siegel–Walfisz sequences. -/
theorem bdh_sw (B : ℕ) (K : ℝ → ℝ) (A : ℝ) (hA : 0 < A) :
    ∃ C K₀ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ S : ℝ, 1 ≤ S → S ≤ N →
      ∀ α : ℕ → ℝ, (∀ n, |α n| ≤ 1) → SiegelWalfiszAt (fun n => (α n : ℂ)) N B K →
      ∑ s ∈ Icc 1 ⌊S⌋₊, ∑ b ∈ (range s).filter (fun b => b.Coprime s),
        ((∑ n ∈ dyadic N with n ≡ b [MOD s], α n) -
          (1 / (s.totient : ℝ)) * ∑ n ∈ dyadic N with n.Coprime s, α n) ^ 2 ≤
        C * N ^ 2 / Real.log N ^ A + C * S * N * Real.log N ^ K₀ := by
  set k : ℕ := 2 ^ (2 * B) with hk
  set A₂ : ℝ := 2 * A + ((4 + k : ℕ) : ℝ) with hA₂def
  have hA₂ : 1 < A₂ := by
    have : (4 : ℝ) ≤ ((4 + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 4 k
    rw [hA₂def]; linarith
  set c : ℝ := bdhLSConst
  have hc : 0 ≤ c := bdhLSConst_pos.le
  set κ : ℝ := K A₂
  refine ⟨8 * 2 ^ (2 * k) * κ ^ 2 + 24 * c, 2, Real.exp 1, ?_⟩
  intro N hN S hS1 hSN α hα hSW
  have hN0 : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hN
  set L : ℝ := Real.log N with hLdef
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hN0).mpr hN
  have hL0 : 0 < L := by linarith
  set y : ℝ := L ^ A with hydef
  have hy : 0 < y := Real.rpow_pos_of_pos hL0 A
  have hLA2 : L ^ A₂ = y ^ 2 * L ^ (4 + k) := by
    rw [hA₂def, Real.rpow_add hL0, Real.rpow_natCast, show 2 * A = A * ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast hL0.le]
  have hLA : L ^ (A + 2) = y * L ^ 2 := by
    rw [Real.rpow_add hL0, Real.rpow_two]
  set T₀ : ℕ := ⌈L ^ (A + 2)⌉₊ with hT₀def
  have hone : 1 ≤ L ^ (A + 2) := Real.one_le_rpow hL (by linarith)
  have hT1 : y * L ^ 2 ≤ (T₀ : ℝ) := hLA ▸ Nat.le_ceil _
  have hT2 : (T₀ : ℝ) ≤ 2 * y * L ^ 2 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ L ^ (A + 2))
    rw [← hT₀def, hLA] at this
    rw [hLA] at hone
    linarith
  have hT₀ : 0 < T₀ := by
    have : (0 : ℝ) < T₀ := lt_of_lt_of_le (by positivity) hT1
    exact_mod_cast this
  have hS0 : 0 ≤ S := by linarith
  have hlogS : 1 + Real.log S ≤ 2 * L := by
    have := Real.log_le_log (by linarith) hSN
    linarith
  have hlogS0 : 0 ≤ 1 + Real.log S := by
    have := Real.log_nonneg hS1
    linarith
  have hX1 := bdh_sum_tau_div_totient B hS1
  have hX2 := bdh_sum_inv_totient hS1
  have hI : ((dyadic N).card : ℝ) ≤ 2 * N := by
    have hab : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_le_floor (by linarith)
    simp only [dyadic, Nat.card_Ioc]
    rw [Nat.cast_sub hab]
    have h1 := Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * N)
    have h2 := Nat.lt_floor_add_one N
    linarith
  have hmain := bdh_main_bound hα hSW hA₂ T₀ hT₀ ⌊S⌋₊
  rw [hLA2] at hmain
  have harith := bdh_arith (k := k) (S := S) hL hy hT1 hT2
    (Finset.sum_nonneg fun u _ => by positivity)
    (hX1.trans (pow_le_pow_left₀ hlogS0 hlogS _))
    (Finset.sum_nonneg fun u _ => by positivity)
    (hX2.trans (pow_le_pow_left₀ hlogS0 hlogS _))
    (Nat.cast_nonneg _) hI (Nat.cast_nonneg _) (Nat.floor_le hS0) hc (κ := κ)
  refine hmain.trans (harith.trans ?_)
  rw [Real.rpow_two]
  have hN2 : 0 ≤ N ^ 2 / y := by positivity
  have hSNL : 0 ≤ S * N * L ^ 2 := by positivity
  have e1 : (8 * 2 ^ (2 * k) * κ ^ 2 + 16 * c) * N ^ 2 / y ≤
      (8 * 2 ^ (2 * k) * κ ^ 2 + 24 * c) * N ^ 2 / y := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hN2
  have e2 : 8 * c * S * N * L ^ 2 ≤ (8 * 2 ^ (2 * k) * κ ^ 2 + 24 * c) * S * N * L ^ 2 := by
    have : 8 * c ≤ 8 * 2 ^ (2 * k) * κ ^ 2 + 24 * c := by
      have : 0 ≤ 8 * 2 ^ (2 * k) * κ ^ 2 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right this hSNL
    linarith [this]
  linarith

end Goldbach1745928.V7.Lichtman
