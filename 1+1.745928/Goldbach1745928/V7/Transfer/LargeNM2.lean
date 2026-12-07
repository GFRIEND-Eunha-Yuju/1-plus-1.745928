import Goldbach1745928.V7.Transfer.LargeNMBound
import Goldbach1745928.V7.Transfer.LargeNMSplit

/-!
# V7 `lem:no-medium-slot`, rank two

Each slot has exactly one long factor (two long factors in one slot would make the product
exceed `N`), so `nm_rank_two` applies.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem noMedium2_proved {B δ Cc A : ℝ} (_hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : ℕ) (c : ℕ → ℝ), (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) →
      (∀ d, |c d| ≤ Cc) → (∀ d, c d ≠ 0 → d.Coprime N) →
      ∀ (l₁ l₂ : List (SlotKind × ℕ)) (lo₁ t₁ lo₂ t₂ : ℕ), l₁.length ≤ 6 → l₂.length ≤ 6 →
        (∀ f ∈ l₁, ¬ IsMed N δ f) → (∀ f ∈ l₂, ¬ IsMed N δ f) →
        (N : ℝ) ^ (1 / 3 + δ / 8) < lo₁ → lo₁ ≤ t₁ → t₁ ≤ 2 * lo₁ + 1 →
        (N : ℝ) ^ (1 / 3 + δ / 8) < lo₂ → lo₂ ≤ t₂ → t₂ ≤ 2 * lo₂ + 1 →
        (N : ℝ) / Real.log N ^ B ≤ (lo₁ : ℝ) * lo₂ → (t₁ - 1) * (t₂ - 1) < N →
        |wErr N Q c (cutAF lo₁ t₁ (prodFac (Lichtman.z0 N) (hbY lo₁) l₁) *
            cutAF lo₂ t₂ (prodFac (Lichtman.z0 N) (hbY lo₂) l₂))| ≤
          (N : ℝ) / Real.log N ^ A := by
  obtain ⟨N₁, hN₁⟩ := nm_num_class hδ hδ1
  obtain ⟨N₂, hN₂⟩ := nm_rank_two (A := A) (Cc := Cc) hδ hδ1
  refine ⟨max N₁ N₂, fun N hN Q c hQ hc hcop l₁ l₂ lo₁ t₁ lo₂ t₂ h61 h62 hm1 hm2 hlo1 hlot1 _
    hlo2 hlot2 _ _ htN => ?_⟩
  obtain ⟨h16, hX6, hcube, hM3, hMP, -, hM13⟩ := hN₁ N (le_of_max_le_left hN)
  have hN2 := hN₂ N (le_of_max_le_right hN)
  have hzero : ∀ F, F = 0 → |wErr N Q c F| ≤ (N : ℝ) / Real.log N ^ A := by
    rintro F rfl; exact nm_zero_bound N Q c A
  rcases Nat.eq_zero_or_pos Q with rfl | hQ1
  · rw [wErr_Q_zero, abs_zero]
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Real.log_natCast_nonneg N) A)
  rcases lt_or_ge lo₁ t₁ with hlt1 | hge
  swap
  · exact hzero _ (by rw [cutAF_of_ge _ hge, zero_mul])
  rcases lt_or_ge lo₂ t₂ with hlt2 | hge
  swap
  · exact hzero _ (by rw [cutAF_of_ge _ hge, mul_zero])
  set P : ℝ := (N : ℝ) ^ (1 / 3 + δ / 8) with hPdef
  have hP0 : 0 ≤ P := by positivity
  have hlo1' : 1 ≤ lo₁ := by
    have : (0 : ℝ) < lo₁ := lt_of_le_of_lt hP0 hlo1
    exact_mod_cast this
  have hlo2' : 1 ≤ lo₂ := by
    have : (0 : ℝ) < lo₂ := lt_of_le_of_lt hP0 hlo2
    exact_mod_cast this
  have hloN1 : lo₁ < N := lt_of_le_of_lt ((show lo₁ ≤ t₁ - 1 by omega).trans
    (Nat.le_mul_of_pos_right _ (show 0 < t₂ - 1 by omega))) htN
  have hloN2 : lo₂ < N := lt_of_le_of_lt ((show lo₂ ≤ t₂ - 1 by omega).trans
    (Nat.le_mul_of_pos_left _ (show 0 < t₁ - 1 by omega))) htN
  have htN' : (t₂ - 1) * (t₁ - 1) < N := by rw [Nat.mul_comm]; exact htN
  obtain ⟨sh₁, lg₁, hs1, hsh61, -, hsh1, hlg1⟩ := nm_split (Lichtman.z0 N) (hbY lo₁) l₁ hm1 h61
  obtain ⟨sh₂, lg₂, hs2, hsh62, -, hsh2, hlg2⟩ := nm_split (Lichtman.z0 N) (hbY lo₂) l₂ hm2 h62
  rw [hs1, hs2]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  set M : ℝ := (N : ℝ) ^ (1 / 3 + δ / 4) / 2 with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hM1 : 1 ≤ M := by
    by_contra h
    have : M ^ 3 ≤ 1 := pow_le_one₀ hM0 (by linarith)
    have : (16 : ℝ) ≤ N := by exact_mod_cast h16
    linarith
  have hlgM1 : ∀ f ∈ lg₁, M ≤ (2 : ℝ) ^ f.2 / 2 := fun f hf => by
    have := hlg1 f hf; rw [hMdef]; linarith
  have hlgM2 : ∀ f ∈ lg₂, M ≤ (2 : ℝ) ^ f.2 / 2 := fun f hf => by
    have := hlg2 f hf; rw [hMdef]; linarith
  have hX1 : (1 : ℝ) ≤ 2 * (N : ℝ) ^ (3 * δ) := by
    have := Real.one_le_rpow hN1 (by linarith : 0 ≤ 3 * δ); linarith
  have h13 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ P := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hG : ∀ {lo t : ℕ} (F : ArithmeticFunction ℝ), P < lo →
      ∀ n, cutAF lo t F n ≠ 0 → P < (n : ℝ) ∧ n < t := fun F hP n hn => by
    obtain ⟨h1, h2, -⟩ := cutAF_ne_zero hn
    exact ⟨lt_of_lt_of_le hP (by exact_mod_cast h1), h2⟩
  have hMP' : (N : ℝ) ≤ M ^ 2 * P := hMP
  rcases lg₁ with _ | ⟨⟨k₁, r₁⟩, _ | ⟨f₂, rest⟩⟩
  · exact hzero _ (by rw [nm_cut_nil hX1 hsh1 hsh61 (by linarith), zero_mul])
  swap
  · exact hzero _ (nm_cut_two_zero hM1 hlgM1 (by simp) hP0 hMP' (hG _ hlo2) htN)
  rcases lg₂ with _ | ⟨⟨k₂, r₂⟩, _ | ⟨f₂, rest⟩⟩
  · exact hzero _ (by rw [nm_cut_nil hX1 hsh2 hsh62 (by linarith), mul_zero])
  swap
  · exact hzero _ (by
      rw [mul_comm]; exact nm_cut_two_zero hM1 hlgM2 (by simp) hP0 hMP' (hG _ hlo1) htN')
  rw [prodFac_single, prodFac_single]
  by_cases hk1 : k₁ = .mob
  · subst hk1
    exact hzero _ (by
      rw [nm_mob_zero hloN1 hcube (hlg1 (.mob, r₁) (by simp)), mul_zero, cutAF_zero', zero_mul])
  by_cases hk2 : k₂ = .mob
  · subst hk2
    exact hzero _ (by
      rw [nm_mob_zero hloN2 hcube (hlg2 (.mob, r₂) (by simp)), mul_zero, cutAF_zero', mul_zero])
  exact hN2 Q c hQ1 hQ hc hcop sh₁ sh₂ (hbY lo₁) (hbY lo₂) k₁ k₂ r₁ r₂ lo₁ t₁ lo₂ t₂ hsh61 hsh62
    hsh1 hsh2 hk1 hk2 hlo1' hlo2' htN

end Goldbach1745928.V7.Transfer
