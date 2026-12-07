import Goldbach1745928.V7.Transfer.LargeMT6

/-!
# V7 §3.8 (`medium_term`), part 7: the boundary and the bound at a fixed `N`

`mt_core`: with `Mc = ⌈(log N)^X⌉` cells of length `s = 2^r / Mc + 1`, the weight's `wErr` is
`≤ K₀ N / (log N)^a`, given the one-cell estimate at accuracy `11 + Y + X + a`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem facAF_supp {z : ℝ} {Y : ℕ} {f : SlotKind × ℕ} {a : ℕ} (h : facAF z Y f a ≠ 0) :
    2 ^ f.2 / 2 < a ∧ a ≤ 2 ^ f.2 := by
  rw [facAF_apply] at h
  split_ifs at h with hc
  · have := hc.1; rw [dy_eq, Finset.mem_Ioc] at this; exact this
  · exact absurd rfl h

/-- **The boundary error**, at `X = mtE + 2 (a + 12)`. -/
theorem mt_bdry_le {N Q : ℕ} {c : ℕ → ℝ} {Cc : ℝ} (hℓ : 2 ≤ Real.log N) (hQ : Q ≤ N)
    (hc : ∀ d, |c d| ≤ Cc) (z : ℝ) (Y : ℕ) (f : SlotKind × ℕ) {l : List (SlotKind × ℕ)}
    (hl : l.length ≤ 5) {G : ArithmeticFunction ℝ} {lo t lo₂ t₂ Mc : ℕ}
    (hG : ∀ m, |G m| ≤ Real.log N ^ 6 * (fouvryTau 6 m : ℝ))
    (hGs : ∀ m, G m ≠ 0 → lo₂ ≤ m ∧ m < t₂) (hNt : (t - 1) * (t₂ - 1) < N)
    (ht : 2 ≤ t) (hlo₂ : 1 ≤ lo₂) (a : ℕ) (hu0 : 0 < 2 ^ f.2 / 2) (h2u : 2 * (2 ^ f.2 / 2) = 2 ^ f.2)
    (hMc : 0 < Mc) (huX : Real.log N ^ (mtE + 2 * (a + 12)) ≤ ((2 ^ f.2 / 2 : ℕ) : ℝ))
    (hMcX : Real.log N ^ (mtE + 2 * (a + 12)) ≤ Mc) :
    |wErr N Q c (mtErr lo t (2 ^ f.2 / Mc + 1) (facAF z Y f) (prodFac z Y l) * G)| ≤
      (12 + 12) * 2 ^ mtE * Cc * N / Real.log N ^ a := by
  obtain ⟨hN3, hE0, hE⟩ := mt_log_facts hℓ
  have hℓ0 : 0 < Real.log N := by linarith
  have hCc : 0 ≤ Cc := (abs_nonneg _).trans (hc 0)
  have hH : LTN N (Real.log N ^ 5) 5 (prodFac z Y l) :=
    (prodFac_LTN hN3 z Y l).mono (by positivity) (pow_le_pow_right₀ (by linarith) hl) hl
  have hT : LTN N (Real.log N ^ 12) 12
      (absAF (facAF z Y f) * absAF (prodFac z Y l) * absAF G) := by
    have := ((facAF_LTN hN3 z Y f).abs.mul hH.abs hℓ0.le).mul
      (LTN.of_global (N := N) hG).abs (by positivity)
    rw [← pow_succ', ← pow_add] at this
    exact this
  have h1 := mt_boundary_le 12 (by omega) hQ hc (by positivity) (Nat.succ_pos (2 ^ f.2 / Mc)) hu0
    (fun a ha => (facAF_supp ha).1) hGs hT (lo := lo) (t := t)
  refine h1.trans (mt_sqrt_bnd hCc (by norm_num) (by linarith) (Nat.cast_nonneg _) ?_ hE0 hE)
  exact mt_bcard_le hu0 hMc h2u ht hlo₂ hNt (by positivity) huX hMcX

end Goldbach1745928.V7.Transfer
