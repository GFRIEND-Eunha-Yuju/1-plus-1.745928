import Goldbach1745928.V7.Transfer.UpperRosserEq
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Upper certificate (A): cube tests in exponent form

For positive integers `s` and `N > 1`, the prefix tests `cubicAccept (N^cap) 1` along `s`
are the exponent inequalities `∑_{i<j} y_i + 3 y_j < cap` at even (0-based) `j`,
`y = log p / log N`.
-/

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.Projection

/-- Exponent of a positive integer. -/
noncomputable def ex (N p : ℕ) : ℝ := Real.log p / Real.log N

theorem log_list_prod (l : List ℕ) (hpos : ∀ p ∈ l, 1 ≤ p) :
    Real.log ((l.prod : ℕ) : ℝ) = (l.map fun p : ℕ => Real.log (p : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    have hp : (0 : ℝ) < p := by exact_mod_cast hpos p (by simp)
    have hps : (0 : ℝ) < ((ps.prod : ℕ) : ℝ) := by
      exact_mod_cast List.prod_pos fun q hq => hpos q (by simp [hq])
    rw [List.prod_cons, Nat.cast_mul, Real.log_mul hp.ne' hps.ne', ih fun q hq => hpos q (by simp [hq])]
    simp

theorem sum_map_ex (N : ℕ) (l : List ℕ) :
    (l.map (ex N)).sum = (l.map fun q : ℕ => Real.log (q : ℝ)).sum / Real.log N := by
  induction l with
  | nil => simp
  | cons q qs ih => simp only [List.map_cons, List.sum_cons, ih, ex]; ring

theorem cube_lt_iff_exps {N : ℕ} (hN : 1 < N) {cap : ℝ} {l : List ℕ} {p : ℕ}
    (hpos : ∀ q ∈ l, 1 ≤ q) (hp : 1 ≤ p) :
    (((l.prod * p ^ 3 : ℕ) : ℝ) < (N : ℝ) ^ cap) ↔
      (l.map (ex N)).sum + 3 * ex N p < cap := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hl : 0 < Real.log N := Real.log_pos hN1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hlp : (0 : ℝ) < ((l.prod : ℕ) : ℝ) := by exact_mod_cast List.prod_pos fun q hq => hpos q hq
  have hx : (0 : ℝ) < ((l.prod * p ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (List.prod_pos fun q hq => hpos q hq) (pow_pos hp 3)
  rw [← Real.log_lt_log_iff hx (by positivity), Real.log_rpow (by linarith), Nat.cast_mul, Nat.cast_pow,
    Real.log_mul hlp.ne' (pow_pos hp0 3).ne', log_list_prod l hpos, Real.log_pow]
  have := sum_map_ex N l
  rw [this, ex]
  constructor
  · intro h
    have : ((l.map fun q : ℕ => Real.log (q : ℝ)).sum + 3 * Real.log p) / Real.log N < cap := by
      rw [div_lt_iff₀ hl]; push_cast at h; linarith
    rw [add_div] at this; linarith [show 3 * Real.log p / Real.log N = 3 * (Real.log p / Real.log N) by ring]
  · intro h
    have h' : ((l.map fun q : ℕ => Real.log (q : ℝ)).sum + 3 * Real.log p) / Real.log N < cap := by
      rw [add_div]; linarith [show 3 * Real.log p / Real.log N = 3 * (Real.log p / Real.log N) by ring]
    rw [div_lt_iff₀ hl] at h'; push_cast; linarith

/-- **Exponent form of the admitted cube tests.** -/
theorem allPref_iff_exps {N : ℕ} (hN : 1 < N) {cap : ℝ} {s : List ℕ} (hpos : ∀ p ∈ s, 1 ≤ p) :
    AllPref (cubicAccept ((N : ℝ) ^ cap) 1) [] s ↔
      ∀ j (hj : j < s.length), Even j → ((s.take j).map (ex N)).sum + 3 * ex N s[j] < cap := by
  rw [allPref_iff_cubes]
  refine forall_congr' fun j => forall_congr' fun hj => imp_congr_right fun _ => ?_
  exact cube_lt_iff_exps hN (fun q hq => hpos q (List.mem_of_mem_take hq)) (hpos _ (List.getElem_mem hj))

end Goldbach1745928.V7.Transfer
