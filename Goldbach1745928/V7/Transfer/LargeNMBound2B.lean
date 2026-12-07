import Goldbach1745928.V7.Transfer.LargeNMBound2A

/-!
# V7 `lem:no-medium-slot`: two long factors in one slot, the two analytic bounds

`nm2_main`: the rectangle (cell) combination, via `eng_full`;
`nm2_err`: the boundary error, via `wErr_exceptional_lt`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem nm2_setup {N : ℕ} {δ : ℝ} (hN : 1 ≤ N) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3) (z : ℝ) (Y : ℕ)
    (sh : List (SlotKind × ℕ)) (hlen : sh.length ≤ 6)
    (hsh : ∀ f ∈ sh, (2 : ℝ) ^ f.2 ≤ 2 * (N : ℝ) ^ (3 * δ)) :
    1 ≤ 2 * (N : ℝ) ^ (3 * δ) ∧ 0 ≤ (1 + Real.log (2 * (N : ℝ) ^ (3 * δ))) ^ 6 ∧
      (1 + Real.log (2 * (N : ℝ) ^ (3 * δ))) ^ 6 ≤ (1 + Real.log (2 * N)) ^ 6 ∧
      ∀ s, |prodFac z Y sh s| ≤
        (1 + Real.log (2 * (N : ℝ) ^ (3 * δ))) ^ 6 * (fouvryTau sh.length s : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp1 : 1 ≤ (N : ℝ) ^ (3 * δ) := Real.one_le_rpow hN1 (by linarith)
  have hX1 : 1 ≤ 2 * (N : ℝ) ^ (3 * δ) := by linarith
  have hXN : 2 * (N : ℝ) ^ (3 * δ) ≤ 2 * N := by
    have : (N : ℝ) ^ (3 * δ) ≤ N := by
      simpa using Real.rpow_le_rpow_of_exponent_le hN1 (show 3 * δ ≤ 1 by linarith)
    linarith
  have hlX := Real.log_nonneg hX1
  have hlXN := Real.log_le_log (by linarith) hXN
  refine ⟨hX1, by positivity, pow_le_pow_left₀ (by linarith) (by linarith) 6, fun s => ?_⟩
  exact (prodFac_abs_le sh hX1 hsh s).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith) hlen) (Nat.cast_nonneg _))

theorem nm2_main : ∃ C > 0, ∀ (N Q : ℕ) (c : ℕ → ℝ) (Cc δ : ℝ) (sh : List (SlotKind × ℕ))
    (Y : ℕ) (k₁ k₂ : SlotKind) (r₁ r₂ lo t H J m : ℕ), 1 ≤ Q → Q ≤ N → (∀ d, |c d| ≤ Cc) →
    (∀ d, c d ≠ 0 → d.Coprime N) → 0 ≤ δ → δ ≤ 1 / 3 → sh.length ≤ 6 →
    (∀ f ∈ sh, (2 : ℝ) ^ f.2 ≤ 2 * (N : ℝ) ^ (3 * δ)) → k₁ ≠ .mob → k₂ ≠ .mob → t ≤ N →
    (J : ℝ) ≤ (1 + Real.log N) ^ m →
    |wErr N Q c (cellMain (prodFac (Lichtman.z0 N) Y sh) (Lichtman.z0 N) k₁ k₂ r₁ r₂ lo t N H J)|
      ≤ (2 * (N : ℝ) ^ (3 * δ) * (1 + Real.log (2 * (N : ℝ) ^ (3 * δ)))) ^ 12 *
          (1 + Real.log N) ^ m *
          (yNM N ^ 2 * (C * Cc * (Q : ℝ) ^ (3 / 2 + 1 / 100 : ℝ) * (1 + Real.log (2 * N)) ^ 2)) +
        2 * Cc * (1 + Real.log (2 * N)) ^ 8 * Real.sqrt (((excSet N).card : ℝ) *
          (12 * N * (1 + Real.log (2 * N)) ^ ExceptionalValues.exceptionalExponent 10 1)) := by
  obtain ⟨C, hC, heng⟩ := eng_full (ε := 1 / 100) (by norm_num)
  refine ⟨C, hC, fun N Q c Cc δ sh Y k₁ k₂ r₁ r₂ lo t H J m hQ1 hQN hc hcop hδ0 hδ3 hlen hsh
    hk₁ hk₂ ht hJm => ?_⟩
  have hN : 1 ≤ N := le_trans hQ1 hQN
  have hCc : 0 ≤ Cc := (abs_nonneg _).trans (hc 0)
  have hlN := Real.log_natCast_nonneg N
  obtain ⟨hX1, hK60, hK6, ha⟩ := nm2_setup hN hδ0 hδ3 (Lichtman.z0 N) Y sh hlen hsh
  set X : ℝ := 2 * (N : ℝ) ^ (3 * δ) with hXdef
  set a := prodFac (Lichtman.z0 N) Y sh
  set K6 := (1 + Real.log X) ^ 6 with hK6def
  have hM : |wErr N Q c (cellMain a (Lichtman.z0 N) k₁ k₂ r₁ r₂ lo t N H J)| ≤ _ :=
    heng N Q c Cc hQ1 hQN hc hcop (ℕ × ℕ) (Ico 1 N ×ˢ range J) (fun σ => σ.1) (fun σ => a σ.1)
      (fun σ => cA r₁ H σ.2) (fun σ => cB r₁ H σ.2)
      (fun σ => max (2 ^ r₂ / 2 + 1) ((lo + σ.1 * cA r₁ H σ.2 - 1) / (σ.1 * cA r₁ H σ.2)))
      (fun σ => min (2 ^ r₂ + 1)
        ((t + σ.1 * (cB r₁ H σ.2 - 1) - 1) / (σ.1 * (cB r₁ H σ.2 - 1))))
      k₁ k₂ hk₁ hk₂ (nm2_ge r₁ r₂ lo N H J) (nm2_lt r₁ r₂ lo t N H J ht) K6 10
      (nm2_div a hlen hK60 ha r₁ r₂ lo t N H J)
  refine hM.trans (add_le_add ?_ ?_)
  · have hsum : ∑ σ ∈ Ico 1 N ×ˢ range J, |a σ.1| ≤
        (X * (1 + Real.log X)) ^ 12 * (1 + Real.log N) ^ m := by
      rw [sum_product]
      simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
      have hl1 := prodFac_l1 (Y := Y) (z := Lichtman.z0 N) sh hX1 hsh N
      have hlX := Real.log_nonneg hX1
      have h12 : (X * (1 + Real.log X)) ^ sh.length ≤ (X * (1 + Real.log X)) ^ 12 :=
        pow_le_pow_right₀ (by nlinarith) (by omega)
      have h0 : 0 ≤ ∑ s ∈ Ico 1 N, |a s| := sum_nonneg fun _ _ => abs_nonneg _
      calc _ ≤ (1 + Real.log N) ^ m * (X * (1 + Real.log X)) ^ 12 :=
            mul_le_mul hJm (hl1.trans h12) h0 (by positivity)
        _ = _ := mul_comm _ _
    refine mul_le_mul_of_nonneg_right hsum ?_
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hC.le hCc)
      (by positivity)) (sq_nonneg _))
  · have : Cc * (2 * (1 + Real.log (2 * N)) ^ 2 * K6) ≤ 2 * Cc * (1 + Real.log (2 * N)) ^ 8 := by
      calc Cc * (2 * (1 + Real.log (2 * N)) ^ 2 * K6)
          ≤ Cc * (2 * (1 + Real.log (2 * N)) ^ 2 * (1 + Real.log (2 * N)) ^ 6) := by gcongr
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)

theorem nm2_err {N Q : ℕ} {c : ℕ → ℝ} {Cc δ : ℝ} (sh : List (SlotKind × ℕ)) (Y : ℕ)
    (k₁ k₂ : SlotKind) (r₁ r₂ lo t H J : ℕ) (hQ1 : 1 ≤ Q) (hQN : Q ≤ N)
    (hc : ∀ d, |c d| ≤ Cc) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3) (hlen : sh.length ≤ 6)
    (hsh : ∀ f ∈ sh, (2 : ℝ) ^ f.2 ≤ 2 * (N : ℝ) ^ (3 * δ)) (hk₁ : k₁ ≠ .mob) (hk₂ : k₂ ≠ .mob)
    (ht : t ≤ N) (hH : 1 ≤ H) (hJ : 2 ^ r₁ + 1 ≤ 2 ^ r₁ / 2 + 1 + J * H) :
    |wErr N Q c (cutAF lo t (prodFac (Lichtman.z0 N) Y sh * facAF (Lichtman.z0 N) Y (k₁, r₁) *
        facAF (Lichtman.z0 N) Y (k₂, r₂)) -
        cellMain (prodFac (Lichtman.z0 N) Y sh) (Lichtman.z0 N) k₁ k₂ r₁ r₂ lo t N H J)| ≤
      Cc * (1 + Real.log (2 * N)) ^ 8 * Real.sqrt ((((range N).filter (fun n => lo ≤ n ∧
        n < t ∧ (n * (2 ^ r₁ / 2 + 1) < lo * (2 ^ r₁ / 2 + 1 + H) ∨
          t * (2 ^ r₁ / 2 + 1) ≤ n * (2 ^ r₁ / 2 + 1 + H)))).card : ℝ) *
        (12 * N * (1 + Real.log (2 * N)) ^ ExceptionalValues.exceptionalExponent 10 1)) := by
  have hN : 1 ≤ N := le_trans hQ1 hQN
  have hCc : 0 ≤ Cc := (abs_nonneg _).trans (hc 0)
  have hlN := Real.log_natCast_nonneg N
  obtain ⟨hX1, hK60, hK6, ha⟩ := nm2_setup hN hδ0 hδ3 (Lichtman.z0 N) Y sh hlen hsh
  set a := prodFac (Lichtman.z0 N) Y sh
  set K6 := (1 + Real.log (2 * (N : ℝ) ^ (3 * δ))) ^ 6 with hK6def
  have hD0 : 0 ≤ (1 + Real.log N) ^ 2 * K6 := by positivity
  refine (wErr_exceptional_lt 10 hN hQN hc hD0 _ _ (fun n hnr hne => mem_filter.2 ⟨hnr,
    cell_supp a _ Y k₁ k₂ r₁ r₂ lo t N H J hk₁ hk₂ ht hH hJ n hne⟩) (fun n hn =>
    (cell_abs a _ Y k₁ k₂ r₁ r₂ lo t N H J hk₁ hk₂ ht hH hJ n).trans
      (nm2_errpt a k₁ k₂ hlen hK60 ha r₁ r₂ N hn))).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCc) (Real.sqrt_nonneg _)
  have hl2 : Real.log N ≤ Real.log (2 * N) := Real.log_le_log (by exact_mod_cast hN) (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  calc (1 + Real.log N) ^ 2 * K6 ≤ (1 + Real.log (2 * N)) ^ 2 * (1 + Real.log (2 * N)) ^ 6 := by
        gcongr
    _ = _ := by ring

end Goldbach1745928.V7.Transfer
