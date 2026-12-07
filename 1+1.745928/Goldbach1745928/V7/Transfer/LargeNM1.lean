import Goldbach1745928.V7.Transfer.LargeNMBound
import Goldbach1745928.V7.Transfer.LargeNMBound2
import Goldbach1745928.V7.Transfer.LargeNMSplit

/-!
# V7 `lem:no-medium-slot`, rank one

Without medium factors, every factor is short (`2^r < 2N^{3δ}`) or long (`2^r > N^{1/3+δ/4}`);
long Möbius factors vanish (`hbY lo` is too small), and there are one or two long factors.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem noMedium1_proved {B δ Cc A : ℝ} (_hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : ℕ) (c : ℕ → ℝ), (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) →
      (∀ d, |c d| ≤ Cc) → (∀ d, c d ≠ 0 → d.Coprime N) →
      ∀ (l : List (SlotKind × ℕ)) (lo t : ℕ), l.length ≤ 6 → (∀ f ∈ l, ¬ IsMed N δ f) →
        (N : ℝ) ^ (1 / 3 + δ / 8) < lo → lo ≤ t → t ≤ 2 * lo + 1 →
        (N : ℝ) / Real.log N ^ B ≤ lo → t - 1 < N →
        |wErr N Q c (cutAF lo t (prodFac (Lichtman.z0 N) (hbY lo) l))| ≤
          (N : ℝ) / Real.log N ^ A := by
  obtain ⟨N₁, hN₁⟩ := nm_num_class hδ hδ1
  obtain ⟨N₂, hN₂⟩ := nm_one_long (A := A) (Cc := Cc) hδ hδ1
  obtain ⟨N₃, hN₃⟩ := nm_two_long (A := A) (Cc := Cc) hδ hδ1
  refine ⟨max N₁ (max N₂ N₃), fun N hN Q c hQ hc hcop l lo t hl6 hlm hlo hlot ht _ htN => ?_⟩
  obtain ⟨h16, hsh6', hcube, hM3, -, -, hM13⟩ := hN₁ N (le_of_max_le_left hN)
  have hN2 := hN₂ N (le_trans (le_max_left _ _) (le_of_max_le_right hN))
  have hN3 := hN₃ N (le_trans (le_max_right _ _) (le_of_max_le_right hN))
  have hzero : ∀ F, F = 0 → |wErr N Q c (cutAF lo t F)| ≤ (N : ℝ) / Real.log N ^ A := by
    rintro F rfl; rw [cutAF_zero']; exact nm_zero_bound N Q c A
  rcases Nat.eq_zero_or_pos Q with rfl | hQ1
  · rw [wErr_Q_zero, abs_zero]
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Real.log_natCast_nonneg N) A)
  rcases lt_or_ge lo t with hlt | hge
  swap
  · rw [cutAF_of_ge _ hge, ← cutAF_zero' lo t]; exact hzero 0 rfl
  have hloN : lo < N := by omega
  obtain ⟨sh, lg, hsplit, hsh6, -, hsh, hlg⟩ := nm_split (Lichtman.z0 N) (hbY lo) l hlm hl6
  rw [hsplit]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  set M : ℝ := (N : ℝ) ^ (1 / 3 + δ / 4) / 2 with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hM1 : 1 ≤ M := by
    by_contra h
    have : M ^ 3 ≤ 1 := pow_le_one₀ hM0 (by linarith)
    have : (16 : ℝ) ≤ N := by exact_mod_cast h16
    linarith
  have hlgM : ∀ f ∈ lg, M ≤ (2 : ℝ) ^ f.2 / 2 := fun f hf => by
    have := hlg f hf; rw [hMdef]; linarith
  have hX1 : (1 : ℝ) ≤ 2 * (N : ℝ) ^ (3 * δ) := by
    have := Real.one_le_rpow hN1 (by linarith : 0 ≤ 3 * δ); linarith
  rcases lg with _ | ⟨⟨k₁, r₁⟩, _ | ⟨⟨k₂, r₂⟩, _ | ⟨f₃, rest⟩⟩⟩
  · have h13 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 + δ / 8) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [nm_cut_nil hX1 hsh hsh6 (by linarith), ← cutAF_zero' lo t]; exact hzero 0 rfl
  · by_cases hk : k₁ = .mob
    · subst hk
      refine hzero _ ?_
      rw [prodFac_single, nm_mob_zero hloN hcube (hlg (.mob, r₁) (by simp)), mul_zero]
    · rw [prodFac_single]
      exact hN2 Q c hQ1 hQ hc hcop sh (hbY lo) k₁ r₁ lo t hsh6 hsh hk (by omega)
  · by_cases hk : k₁ = .mob
    · subst hk
      refine hzero _ ?_
      rw [prodFac_pair, nm_mob_zero hloN hcube (hlg (.mob, r₁) (by simp)), zero_mul, mul_zero]
    by_cases hk' : k₂ = .mob
    · subst hk'
      refine hzero _ ?_
      rw [prodFac_pair, nm_mob_zero hloN hcube (hlg (.mob, r₂) (by simp)), mul_zero, mul_zero]
    rw [prodFac_pair, ← mul_assoc]
    have h1 := hlg _ (by simp : ((k₁, r₁) : SlotKind × ℕ) ∈ [(k₁, r₁), (k₂, r₂)])
    have h13 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 + δ / 4) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    exact hN3 Q c hQ1 hQ hc hcop sh (hbY lo) k₁ k₂ r₁ r₂ lo t hsh6 hsh hk hk' (by omega)
      (lt_of_le_of_lt h13 h1)
  · rw [cutAF_eq_zero (fun n _ hn h => ?_), ← cutAF_zero' lo t]
    · exact hzero 0 rfl
    · have h3 := nm_slot_ge hM1 hlgM (k := 3) (by simp) h
      have : (n : ℝ) < N := by exact_mod_cast (show n < N by omega)
      linarith

end Goldbach1745928.V7.Transfer
