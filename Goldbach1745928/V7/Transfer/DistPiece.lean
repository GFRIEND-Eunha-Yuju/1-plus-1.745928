import Goldbach1745928.V7.Transfer.DistMean
import Goldbach1745928.V7.Transfer.DistLeaf

/-!
# V7 §3.6–§3.9: proof of `distOK_piece` from the per-box leaf `trueDisc_piece_le`

`disc = trueDisc + meanErr` (`disc_eq_trueDisc_add`); `meanErr` saves `N^{-κ}` up to
logarithms (`meanErr_le`, `|coeff| ≤ |coef|·(#cells)!`); `trueDisc` saves any power of
`log N` per box (`trueDisc_piece_le`, Prop 5.2 / Heath-Brown); the `≤ (log N)^C` boxes
are absorbed by `polylog_absorb`.
-/

open Finset Filter
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass

/-- `K (log N)^r ≤ N^κ / 2` eventually. -/
theorem eventually_logpow_le {κ : ℝ} (hκ : 0 < κ) (r K : ℝ) :
    ∀ᶠ N : ℕ in atTop, K * Real.log N ^ r ≤ (N : ℝ) ^ κ / 2 := by
  have hc : 0 < 1 / (2 * (|K| + 1)) := by positivity
  have h := tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_rpow_atTop r hκ).bound hc)
  filter_upwards [h, eventually_ge_atTop 1] with N hN hN1
  simp only [Real.norm_eq_abs] at hN
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hL : 0 ≤ Real.log N := Real.log_nonneg hN1'
  have hLr : 0 ≤ Real.log N ^ r := Real.rpow_nonneg hL _
  have hNk : 0 ≤ (N : ℝ) ^ κ := by positivity
  rw [abs_of_nonneg hLr, abs_of_nonneg hNk] at hN
  have hK1 : 0 < |K| + 1 := by positivity
  calc K * Real.log N ^ r ≤ (|K| + 1) * Real.log N ^ r :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) hLr
    _ ≤ (|K| + 1) * (1 / (2 * (|K| + 1)) * (N : ℝ) ^ κ) :=
        mul_le_mul_of_nonneg_left hN hK1.le
    _ = (N : ℝ) ^ κ / 2 := by field_simp

theorem distOK_piece_proved (h52 : Lichtman.LichtmanProp52) {κ B C η δ ε₀ M : ℝ} {k : ℕ}
    (hκ : 0 < κ) (hB : 0 < B) (hη : 0 < η) (hδ : 0 < δ) (hδmax : δ ≤ deltaMax κ)
    (hε₀ : 0 < ε₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (Q : ℕ) (P : Piece),
      (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) → (P.cells.length : ℝ) ≤ M → |P.coef| ≤ M →
      P.Legal δ ε₀ N Q →
      ∀ bs : List (Box k), (bs.length : ℝ) ≤ Real.log N ^ C →
        (∀ b ∈ bs, b.Admissible κ B N) →
        (bs.map fun b => |disc N Q b (P.coeff N)|).sum ≤ η * H N := by
  set A := |C| + 4 with hA
  obtain ⟨N₁, hN₁⟩ := trueDisc_piece_le (A := A) (M := M) (k := k) h52 hκ hB hδ hδmax hε₀
  set F : ℝ := ((⌈M⌉₊).factorial : ℝ) with hF
  set K : ℝ := |M| * F with hK
  set K' : ℝ := 4 * 2 ^ 11 * 11 * K with hK'
  have hlogtend := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : 0 < η * universalFactor := mul_pos hη universalFactor_pos
  have hev := (eventually_logpow_le hκ (A + 2) K').and
    ((hlogtend.eventually_ge_atTop (max 1 (2 / (η * universalFactor)))).and
      ((eventually_ge_atTop (max N₁ 2)).and
        ((tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop |>.eventually_ge_atTop 2)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun N hN hevN Q P hQ hlenM hcoef hP bs hlen hadm => ?_⟩
  obtain ⟨hlogp, hLbig, hNbig, hNκ⟩ := hN₀ N hN
  simp only [Function.comp] at hLbig hNκ
  set L := Real.log N with hLdef
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hLbig
  have hL0 : 0 < L := by linarith
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hNbig
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hF0 : 0 ≤ F := by positivity
  have hK0 : 0 ≤ K := by positivity
  -- coefficient bound
  have hcoeff : ∀ d, |P.coeff N d| ≤ K := fun d => by
    refine (Piece.coeff_abs_le hP d).trans (mul_le_mul (hcoef.trans (le_abs_self M)) ?_
      (by positivity) (abs_nonneg _))
    have : P.cells.length ≤ ⌈M⌉₊ := by
      have := hlenM.trans (Nat.le_ceil M); exact_mod_cast this
    rw [hF]; exact_mod_cast Nat.factorial_le this
  have hsupp : ∀ d, P.coeff N d ≠ 0 → 1 ≤ d ∧ d ≤ Q := fun d hd => by
    refine ⟨?_, hP.supp d hd⟩
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exfalso; apply hd; subst h0; simp [Piece.coeff]
    · exact h0
  -- harmonic bound
  have hHQ : harmonicSum Q ≤ 1 + L := by
    refine (harmonicSum_le_one_add_log Q).trans ?_
    rcases Nat.eq_zero_or_pos Q with h0 | h0
    · subst h0; simp only [Nat.cast_zero, Real.log_zero]; linarith
    · have hQN : (Q : ℝ) ≤ N := hQ.trans (by
        simpa using Real.rpow_le_rpow_of_exponent_le hN1' (show (3 / 5 : ℝ) ≤ 1 by norm_num))
      have := Real.log_le_log (by exact_mod_cast h0) hQN
      linarith
  have hH0 := harmonicSum_nonneg Q
  -- per-box bound
  have hbox : ∀ b ∈ bs, |disc N Q b (P.coeff N)| ≤ (2 / L) * ((N : ℝ) / L ^ (|C| + 3)) := by
    intro b hb
    have hadmb := hadm b hb
    have hlt : ∀ p ∈ b.tuples, ∏ j, p j < N := by
      obtain ⟨_, _, _, _, _, h⟩ := hadmb; exact h
    have hk11 : k ≤ 11 := hadmb.2.1
    have hlo : ∀ p ∈ b.tuples, ∀ i, ((N : ℝ) ^ κ - 1) + 1 ≤ (p i : ℝ) := by
      intro p hp i
      obtain ⟨_, _, Pv, hPv, _, _⟩ := hadmb
      have := (b.mem_tuples hp i).1
      have : (b.lo i : ℝ) ≤ p i := by exact_mod_cast this
      linarith [(hPv i).1, (hPv i).2.1]
    have hy : 0 < (N : ℝ) ^ κ - 1 := by linarith
    have hm := meanErr_le (Q := Q) b hcoeff hy hlo
    have hcard := Box.card_le hadmb hκ.le (by omega)
    have hcard0 : 0 ≤ b.card := by unfold Box.card; positivity
    have htrue := hN₁ N ((le_max_left _ _).trans hNbig) hevN Q P hQ hlenM hcoef hP b hadmb
    rw [disc_eq_trueDisc_add b hsupp hlt]
    have hmean : |meanErr Q b (P.coeff N)| ≤ (N : ℝ) / L ^ A := by
      refine hm.trans ?_
      have hk : (k : ℝ) ≤ 11 := by exact_mod_cast hk11
      have h2k : (2 : ℝ) ^ k ≤ 2 ^ 11 := pow_le_pow_right₀ (by norm_num) hk11
      have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
      rw [div_le_div_iff₀ hy hLA]
      have hpow : L ^ (A + 2) = L ^ A * L ^ 2 := by
        rw [Real.rpow_add hL0]; norm_cast
      have hsq : (1 + L) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
      calc b.card * k * K * harmonicSum Q ^ 2 * L ^ A
          ≤ (2 ^ 11 * N) * 11 * K * (4 * L ^ 2) * L ^ A := by
            gcongr
            · exact hcard.trans (mul_le_mul_of_nonneg_right h2k (by positivity))
            · exact (pow_le_pow_left₀ hH0 hHQ 2).trans hsq
        _ = N * (K' * L ^ (A + 2)) := by rw [hpow, hK']; ring
        _ ≤ N * ((N : ℝ) ^ κ - 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith
    have hsplit : (N : ℝ) / L ^ A = (1 / L) * ((N : ℝ) / L ^ (|C| + 3)) := by
      rw [hA, show |C| + 4 = (|C| + 3) + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
      field_simp
    calc |trueDisc N Q b (P.coeff N) + meanErr Q b (P.coeff N)|
        ≤ |trueDisc N Q b (P.coeff N)| + |meanErr Q b (P.coeff N)| := abs_add_le _ _
      _ ≤ (N : ℝ) / L ^ A + (N : ℝ) / L ^ A := add_le_add htrue hmean
      _ = (2 / L) * ((N : ℝ) / L ^ (|C| + 3)) := by rw [hsplit]; ring
  refine (list_sum_le_card_mul bs _ hbox).trans ?_
  have e : (bs.length : ℝ) * ((2 / L) * ((N : ℝ) / L ^ (|C| + 3))) =
      (bs.length : ℝ) * ((2 / L) * (N : ℝ) / L ^ (|C| + 3)) := by ring
  rw [e]
  refine polylog_absorb hN2 hL1 hlen (Nat.cast_nonneg _) (by positivity) ?_
  have h2 : 2 / (η * universalFactor) ≤ L := (le_max_right _ _).trans hLbig
  rw [div_le_iff₀ hL0]
  rw [div_le_iff₀ hc] at h2
  nlinarith

end Goldbach1745928.V7.Transfer
