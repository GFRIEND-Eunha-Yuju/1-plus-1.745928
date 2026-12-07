import Goldbach1745928.V7.Transfer.DistPieceDefs
import Goldbach1745928.V7.Transfer.LargeTop
import Goldbach1745928.V7.Transfer.LargeAsm2

/-!
# V7 §3.7–§3.9: boxes without a small slot (rank one and two)

Every slot has `hi_i > 2N^{1/3+δ/8} + 1`, so (products `< N`) the box has rank `≤ 2`.
Route: Heath-Brown identity (`HeathBrown.order_three_on_interval`,
`RoughConvolution`), rectangularization; a medium slot goes to Prop 5.2 with rough
Siegel–Walfisz (`PrimeSlotSW`), no medium slot goes to `SlotClassification` +
`TwoCompletedIntervals` (Weil), exceptional values via `ExceptionalValues`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open Filter

theorem trueDisc_largeSlots (h52 : Lichtman.LichtmanProp52) {κ B δ ε₀ M A : ℝ} {k : ℕ}
    (_hκ : 0 < κ) (hB : 0 < B) (hδ : 0 < δ) (hδmax : δ ≤ deltaMax κ) (hε₀ : 0 < ε₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (Q : ℕ) (P : Piece),
      (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) → (P.cells.length : ℝ) ≤ M → |P.coef| ≤ M →
      P.Legal δ ε₀ N Q → ∀ b : Box k, b.Admissible κ B N →
        (∀ i, 2 * (N : ℝ) ^ (1 / 3 + δ / 8) + 1 < (b.hi i : ℝ)) →
        |trueDisc N Q b (P.coeff N)| ≤ (N : ℝ) / Real.log N ^ A := by
  have hδ1 : δ ≤ 1 / 1000 := hδmax.trans (min_le_right _ _)
  obtain ⟨N₁, H1⟩ := lamCore1 h52 (M := M) (A := |A| + 1) hB hδ hδ1 hε₀
  obtain ⟨N₂, H2⟩ := lamCore2 h52 (M := M) (A := |A| + 1) hB hδ hδ1 hε₀
  set G : ℝ := ((⌊M⌋₊).factorial : ℝ) with hG
  set Cc : ℝ := |M| * G with hCc
  set e := ExceptionalValues.exceptionalExponent 2 1 with he
  obtain ⟨N₃, H3⟩ := eventually_atTop.mp (eventually_large_facts A Cc e)
  refine ⟨max N₁ (max N₂ N₃), fun N hN hev Q P hQ hl hc hP b hb hhi => ?_⟩
  have hN₁ : N ≥ N₁ := le_of_max_le_left hN
  have hN₂ : N ≥ N₂ := le_of_max_le_left (le_of_max_le_right hN)
  obtain ⟨hN2, hlog2, h3, hz, hK, h4⟩ := H3 N (le_of_max_le_right (le_of_max_le_right hN))
  obtain ⟨hk1, -, Pv, hPv, hprod, hlt⟩ := hb
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have htarget : 0 ≤ (N : ℝ) / Real.log N ^ A := by positivity
  by_cases hne : b.tuples.Nonempty
  swap
  · rw [trueDisc_of_empty b _ (Finset.not_nonempty_iff_eq_empty.mp hne), abs_zero]
    exact htarget
  set a : ℝ := (N : ℝ) ^ (1 / 3 + δ / 8) with ha
  have ha3 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ a :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hPN : ∀ i, 0 ≤ Pv i := fun i => ((hPv i).1).trans' (by positivity)
  have hloa : ∀ i, a < b.lo i := fun i => by
    have := hhi i; have := (hPv i).2.2; have := (hPv i).2.1; linarith
  have hk2 : k ≤ 2 := rank_le_two (by positivity) (by omega) b hloa hne hlt
  have hQN : Q ≤ N := by
    have : (Q : ℝ) ≤ N := hQ.trans
      ((Real.rpow_le_rpow_of_exponent_le hN1 (show (3 / 5 : ℝ) ≤ 1 by norm_num)).trans
        (by rw [Real.rpow_one]))
    exact_mod_cast this
  have hGle : (P.cells.length.factorial : ℝ) ≤ G := by
    have : P.cells.length ≤ ⌊M⌋₊ := Nat.le_floor hl
    rw [hG]; exact_mod_cast Nat.factorial_le this
  have hCc0 : 0 ≤ Cc := by positivity
  have hc' : ∀ d, |P.coeff N d| ≤ Cc := fun d =>
    (Piece.coeff_abs_le hP d).trans
      (mul_le_mul (hc.trans (le_abs_self M)) hGle (by positivity) (abs_nonneg _))
  obtain ⟨b', hlo', htup, hhi', hmax, hlt'⟩ := b.trim hne
  rw [trueDisc_congr htup.symm]
  have hltb' : ∀ p ∈ b'.tuples, ∏ j, p j < N := htup ▸ hlt
  have hmaxN := hlt _ hmax
  -- per-slot facts
  have hloa' : ∀ i, a < b'.lo i := fun i => by rw [hlo']; exact hloa i
  have hlo3 : ∀ i, (3 : ℝ) ≤ b'.lo i := fun i => by linarith [hloa' i]
  have hlo2 : ∀ i, 2 ≤ b'.lo i := fun i => by exact_mod_cast (show (2 : ℝ) ≤ b'.lo i by linarith [hlo3 i])
  have hlog1 : ∀ i, 1 ≤ Real.log (b'.lo i) := fun i => by
    rw [Real.le_log_iff_exp_le (by linarith [hlo3 i])]
    linarith [Real.exp_one_lt_d9, hlo3 i]
  have hz' : ∀ i, Lichtman.z0 N < b'.lo i := fun i => by linarith [hloa' i]
  have hhi2 : ∀ i, b'.hi i ≤ 2 * b'.lo i + 1 := fun i => by
    have h1 := (hPv i).2.2; have h2 := (hPv i).2.1
    have : (b.hi i : ℝ) ≤ 2 * b.lo i + 1 := by linarith
    have : b.hi i ≤ 2 * b.lo i + 1 := by exact_mod_cast this
    rw [hlo']; exact (hhi' i).trans this
  have hlogle : ∀ t : ℕ, 0 < t → t ≤ N → Real.log t ≤ Real.log N := fun t h0 ht =>
    Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast ht)
  have hR0 : (0 : ℝ) ≤ (N : ℝ) ^ (99 / 100 : ℝ) := by positivity
  have hE0 : (0 : ℝ) ≤ (N : ℝ) / Real.log N ^ (|A| + 1) := by positivity
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · -- rank one
    rw [trueDisc_eq_wErr_one b' _ hltb']
    simp only [Fin.prod_univ_one] at hprod hmaxN
    have hprod' : (N : ℝ) / Real.log N ^ B ≤ b'.lo 0 := by
      rw [hlo']; exact hprod.trans (hPv 0).2.1
    refine (assemble1 (by omega) hQN hc' (hz' 0) (hlo2 0) (hlog1 0) (hlt' 0).le hE0 hR0
      (fun t h1 h2 => H1 N hN₁ hev Q P hQ hl hc hP (b'.lo 0) t (hloa' 0) h1
        (h2.trans (hhi2 0)) hprod' (by omega))
      (fun t h1 h2 => ?_)).trans ?_
    · have hs := sqrt_mul_le_geom (t := 1) (u := t) (by omega)
        (ha3.trans ((hloa' 0).le.trans (by exact_mod_cast h1))) (by
          push_cast; rw [one_mul]
          have : t ≤ N := by omega
          have : (t : ℝ) ≤ N := by exact_mod_cast this
          linarith)
      rw [Nat.cast_one] at hs
      exact pp_err_le e hlog2 hCc0 (by omega) zero_le_one (by linarith) zero_le_one hs hK
    · have := large_absorb hN0 hlog2 h4 le_rfl le_rfl
      linarith
  · -- rank two
    rw [trueDisc_eq_wErr_two b' _ hltb']
    simp only [Fin.prod_univ_two] at hprod hmaxN
    have hprod' : (N : ℝ) / Real.log N ^ B ≤ (b'.lo 0 : ℝ) * b'.lo 1 := by
      rw [hlo']
      exact hprod.trans (mul_le_mul (hPv 0).2.1 (hPv 1).2.1 (hPN 1)
        (Nat.cast_nonneg _))
    -- `(t₀ - 1)(t₁ - 1) < N` and `t₀ t₁ ≤ 4N`
    have hprodlt : ∀ t0 t1, t0 ≤ b'.hi 0 → t1 ≤ b'.hi 1 → (t0 - 1) * (t1 - 1) < N :=
      fun t0 t1 h0 h1 => lt_of_le_of_lt
        (Nat.mul_le_mul (Nat.sub_le_sub_right h0 1) (Nat.sub_le_sub_right h1 1)) hmaxN
    have h4N : ∀ t0 t1, 2 ≤ t0 → 2 ≤ t1 → t0 ≤ b'.hi 0 → t1 ≤ b'.hi 1 →
        ((t0 : ℝ) * t1 ≤ 4 * N ∧ t0 ≤ N ∧ t1 ≤ N) := by
      intro t0 t1 a0 a1 h0 h1
      have hlt := hprodlt t0 t1 h0 h1
      have e0 : t0 ≤ 2 * (t0 - 1) := by omega
      have e1 : t1 ≤ 2 * (t1 - 1) := by omega
      have : t0 * t1 ≤ 4 * N := by
        calc t0 * t1 ≤ (2 * (t0 - 1)) * (2 * (t1 - 1)) := Nat.mul_le_mul e0 e1
          _ = 4 * ((t0 - 1) * (t1 - 1)) := by ring
          _ ≤ 4 * N := by omega
      have p0 : t0 - 1 ≤ (t0 - 1) * (t1 - 1) := Nat.le_mul_of_pos_right _ (by omega)
      have p1 : t1 - 1 ≤ (t0 - 1) * (t1 - 1) := Nat.le_mul_of_pos_left _ (by omega)
      exact ⟨by exact_mod_cast this, by omega, by omega⟩
    have hcard : ∀ lo t : ℕ, ((Finset.Ico lo t).card : ℝ) ≤ t := fun lo t => by
      rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le t lo
    have hR : ∀ t0 t1, b'.lo 0 ≤ t0 → t0 ≤ b'.hi 0 → b'.lo 1 ≤ t1 → t1 ≤ b'.hi 1 →
        ∀ lo : ℕ, Cc * (Real.log t1 * Real.log t0) * Real.sqrt
          (((Nat.sqrt t1 * Nat.log 2 t1 : ℝ) * ((Finset.Ico lo t0).card : ℝ)) *
            (12 * N * (1 + Real.log (2 * N)) ^ e)) ≤ (N : ℝ) ^ (99 / 100 : ℝ) := by
      intro t0 t1 a0 b0 a1 b1 lo
      obtain ⟨hm, ht0, ht1⟩ := h4N t0 t1 ((hlo2 0).trans a0) ((hlo2 1).trans a1) b0 b1
      have hs := sqrt_mul_le_geom (t := t0) (u := t1) (by omega)
        (ha3.trans ((hloa' 1).le.trans (by exact_mod_cast a1))) hm
      refine pp_err_le e hlog2 hCc0 ht1 (Real.log_natCast_nonneg _)
        (hlogle t0 (by have := hlo2 0; omega) ht0) (Nat.cast_nonneg _)
        ((mul_le_mul_of_nonneg_left (hcard lo t0) (Nat.cast_nonneg _)).trans hs) hK
    refine (assemble2 (by omega) hQN hc' (hz' 0) (hz' 1) (hlo2 0) (hlo2 1) (hlog1 0)
      (hlog1 1) (hlt' 0).le (hlt' 1).le hE0 hR0
      (fun t0 t1 a0 b0 a1 b1 => H2 N hN₂ hev Q P hQ hl hc hP (b'.lo 0) t0 (b'.lo 1) t1
        (hloa' 0) a0 (b0.trans (hhi2 0)) (hloa' 1) a1 (b1.trans (hhi2 1)) hprod'
        (hprodlt t0 t1 b0 b1))
      (fun t0 t1 a0 b0 a1 b1 => hR t0 t1 a0 b0 a1 b1 _)
      (fun t0 t1 a0 b0 a1 b1 => ?_)).trans (large_absorb hN0 hlog2 h4 le_rfl le_rfl)
    -- the symmetric error, slots swapped
    obtain ⟨hm, ht0, ht1⟩ := h4N t0 t1 ((hlo2 0).trans a0) ((hlo2 1).trans a1) b0 b1
    have hs := sqrt_mul_le_geom (t := t1) (u := t0) (by omega)
      (ha3.trans ((hloa' 0).le.trans (by exact_mod_cast a0))) (by linarith)
    exact pp_err_le e hlog2 hCc0 ht0 (Real.log_natCast_nonneg _)
      (hlogle t1 (by have := hlo2 1; omega) ht1) (Nat.cast_nonneg _)
      ((mul_le_mul_of_nonneg_left (hcard _ t1) (Nat.cast_nonneg _)).trans hs) hK

end Goldbach1745928.V7.Transfer
