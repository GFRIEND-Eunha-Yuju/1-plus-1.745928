import Goldbach1745928.V7.Transfer.LargeNMEngine
import Goldbach1745928.V7.Transfer.LargeNMClass2
import Goldbach1745928.V7.Transfer.LargeNMCells
import Goldbach1745928.V7.Transfer.LargeNMNum
import Goldbach1745928.V7.Transfer.LargeNMBound2B

/-!
# V7 `lem:no-medium-slot`: two long factors in one slot (cells)
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem nm_two_long {A δ Cc : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (Q : ℕ) (c : ℕ → ℝ), 1 ≤ Q → (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) →
      (∀ d, |c d| ≤ Cc) → (∀ d, c d ≠ 0 → d.Coprime N) →
      ∀ (sh : List (SlotKind × ℕ)) (Y : ℕ) (k₁ k₂ : SlotKind) (r₁ r₂ lo t : ℕ),
        sh.length ≤ 6 → (∀ f ∈ sh, (2 : ℝ) ^ f.2 ≤ 2 * (N : ℝ) ^ (3 * δ)) →
        k₁ ≠ .mob → k₂ ≠ .mob → t ≤ N → (N : ℝ) ^ (1 / 3 : ℝ) < (2 : ℝ) ^ r₁ →
        |wErr N Q c (cutAF lo t (prodFac (Lichtman.z0 N) Y sh *
          facAF (Lichtman.z0 N) Y (k₁, r₁) * facAF (Lichtman.z0 N) Y (k₂, r₂)))| ≤
          (N : ℝ) / Real.log N ^ A := by
  obtain ⟨C, hC, hmain⟩ := nm2_main
  set e := ExceptionalValues.exceptionalExponent 10 1 with he
  set A₂ : ℝ := 2 * |A| + 2 * ((8 : ℕ) : ℝ) + (e : ℝ) + 2 with hA₂
  have hA₂0 : 0 < A₂ := by positivity
  obtain ⟨Kx, Nx, hKx⟩ := excSet_card A₂ hA₂0
  set m := ⌈A₂⌉₊ with hm
  obtain ⟨N1, h1⟩ := nm_num_main A hδ hδ1 (C * Cc) m
  obtain ⟨N2, h2⟩ := nm_num_exc A Kx (2 * Cc) 8 e
  obtain ⟨N3, h3⟩ := nm_num_exc A 3 Cc 8 e
  obtain ⟨N4, h4⟩ := nm_num_bd m
  refine ⟨max (max (max N1 N2) (max N3 N4)) (max ⌈Nx⌉₊ 3), fun N hN Q c hQ1 hQ hc hcop sh Y
    k₁ k₂ r₁ r₂ lo t hlen hsh hk₁ hk₂ ht hr₁ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨⟨⟨hN1, hN2⟩, hN3, hN4⟩, hNx, hN3'⟩ := hN
  have hNpos : 1 ≤ N := by omega
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hn0 : (0 : ℝ) < N := by linarith
  have hn3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3'
  have hℓ1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hn0]; linarith [Real.exp_one_lt_d9]
  have hQN : Q ≤ N := by
    have : (Q : ℝ) ≤ N := hQ.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show (3 / 5 : ℝ) ≤ 1 by norm_num))
    exact_mod_cast this
  have hCc : 0 ≤ Cc := (abs_nonneg _).trans (hc 0)
  set ℓ := Real.log N with hℓ
  have hℓ0 : 0 ≤ ℓ := by linarith
  set Lnat := (⌊ℓ⌋₊ + 1) ^ m with hLnat
  have hL1 : 1 ≤ Lnat := Nat.one_le_pow _ _ (by omega)
  obtain ⟨R, hR⟩ : ∃ R, R = 2 ^ r₁ := ⟨_, rfl⟩
  set P := 2 ^ r₁ / 2 + 1 with hP
  set H := P / Lnat + 1 with hHdef
  set J := P / H + 1 with hJdef
  have hH : 1 ≤ H := Nat.le_add_left 1 _
  have hPH : P < J * H := by rw [hJdef, add_mul, one_mul]; exact Nat.lt_div_mul_add hH
  have hJ : 2 ^ r₁ + 1 ≤ 2 ^ r₁ / 2 + 1 + J * H := by
    rw [← hR] at hP ⊢; omega
  have hJL : J ≤ Lnat := by
    have : P / H < Lnat := (Nat.div_lt_iff_lt_mul hH).2 (by
      calc P < P / Lnat * Lnat + Lnat := Nat.lt_div_mul_add hL1
        _ = Lnat * H := by rw [hHdef]; ring)
    exact Nat.succ_le_of_lt this
  have hLnatR : (Lnat : ℝ) = ((⌊ℓ⌋₊ : ℝ) + 1) ^ m := by rw [hLnat]; push_cast; ring
  have hLup : (Lnat : ℝ) ≤ (1 + ℓ) ^ m := by
    rw [hLnatR]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le hℓ0]) m
  have hLlo : ℓ ^ m ≤ (Lnat : ℝ) := by
    rw [hLnatR]; exact pow_le_pow_left₀ hℓ0 (Nat.lt_floor_add_one ℓ).le m
  have hJm : (J : ℝ) ≤ (1 + ℓ) ^ m := (Nat.cast_le.2 hJL).trans hLup
  have hPr : (N : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ P := by
    have h2 : R ≤ 2 * (R / 2) + 1 := by omega
    have h2' : (2 : ℝ) ^ r₁ ≤ 2 * ((2 ^ r₁ / 2 : ℕ) : ℝ) + 1 := by
      rw [hR] at h2; exact_mod_cast h2
    have : (P : ℝ) = ((2 ^ r₁ / 2 : ℕ) : ℝ) + 1 := by rw [hP, Nat.cast_add, Nat.cast_one]
    linarith
  have hM := hmain N Q c Cc δ sh Y k₁ k₂ r₁ r₂ lo t H J m hQ1 hQN hc hcop hδ.le (by linarith)
    hlen hsh hk₁ hk₂ ht hJm
  have hE := nm2_err (c := c) sh Y k₁ k₂ r₁ r₂ lo t H J hQ1 hQN hc hδ.le (by linarith) hlen hsh
    hk₁ hk₂ ht hH hJ
  have hsplit : wErr N Q c (cutAF lo t (prodFac (Lichtman.z0 N) Y sh *
      facAF (Lichtman.z0 N) Y (k₁, r₁) * facAF (Lichtman.z0 N) Y (k₂, r₂))) =
      wErr N Q c (cellMain (prodFac (Lichtman.z0 N) Y sh) (Lichtman.z0 N) k₁ k₂ r₁ r₂ lo t N H J) +
      wErr N Q c (cutAF lo t (prodFac (Lichtman.z0 N) Y sh *
        facAF (Lichtman.z0 N) Y (k₁, r₁) * facAF (Lichtman.z0 N) Y (k₂, r₂)) -
        cellMain (prodFac (Lichtman.z0 N) Y sh) (Lichtman.z0 N) k₁ k₂ r₁ r₂ lo t N H J) := by
    rw [← wErr_add, add_sub_cancel]
  rw [hsplit]
  have b1 := h1 N hN1 Q hQ
  have b2 := h2 N hN2 _ (Nat.cast_nonneg _)
    (hKx N (le_trans (Nat.le_ceil _) (by exact_mod_cast hNx)))
  have hP0 : (0 : ℝ) < P := by positivity
  have hL0 : (0 : ℝ) < Lnat := by exact_mod_cast hL1
  have hℓm : 0 < ℓ ^ m := by positivity
  have hℓA₂ : 0 < ℓ ^ A₂ := Real.rpow_pos_of_pos (by linarith) _
  have hS := nm2_count N lo t P H (Nat.le_add_left 1 _) ht
  have c1 : (((range N).filter (fun n => lo ≤ n ∧ n < t ∧ (n * P < lo * (P + H) ∨
      t * P ≤ n * (P + H)))).card : ℝ) ≤ 2 * ((N * H / P : ℕ) : ℝ) + 1 := by exact_mod_cast hS
  have c2 : ((N * H / P : ℕ) : ℝ) ≤ (N : ℝ) * H / P := by
    have := Nat.cast_div_le (α := ℝ) (m := N * H) (n := P); push_cast at this; exact this
  have c3 : (H : ℝ) ≤ P / Lnat + 1 := by
    have := Nat.cast_div_le (α := ℝ) (m := P) (n := Lnat)
    rw [hHdef, Nat.cast_add, Nat.cast_one]; linarith
  have c4 : (N : ℝ) * H / P ≤ N / Lnat + N / P := by
    rw [div_le_iff₀ hP0]
    calc (N : ℝ) * H ≤ N * (P / Lnat + 1) := by gcongr
      _ = (N / Lnat + N / P) * P := by field_simp
  have c5 : (N : ℝ) / Lnat ≤ N / ℓ ^ m := div_le_div_of_nonneg_left hn0.le hℓm hLlo
  have c6 := h4 N hN4 P hPr
  have c7 : (N : ℝ) / ℓ ^ m ≤ N / ℓ ^ A₂ := by
    refine div_le_div_of_nonneg_left hn0.le hℓA₂ ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hℓ1 (Nat.le_ceil _)
  have e1 : 2 * (N : ℝ) / P = 2 * (N / P) := by ring
  have e2 : 3 * (N : ℝ) / ℓ ^ A₂ = 3 * (N / ℓ ^ A₂) := by ring
  have b3 := h3 N hN3 (((range N).filter (fun n => lo ≤ n ∧ n < t ∧ (n * P < lo * (P + H) ∨
      t * P ≤ n * (P + H)))).card : ℝ) (Nat.cast_nonneg _) (by rw [e2]; linarith)
  have hAp : 0 < Real.log N ^ A := Real.rpow_pos_of_pos (by linarith) _
  have e3 : (N : ℝ) / (4 * Real.log N ^ A) = (N / Real.log N ^ A) / 4 := by ring
  have hpos : 0 ≤ (N : ℝ) / Real.log N ^ A := by positivity
  refine (abs_add_le _ _).trans ?_
  show _ ≤ (N : ℝ) / Real.log N ^ A
  linarith

end Goldbach1745928.V7.Transfer
