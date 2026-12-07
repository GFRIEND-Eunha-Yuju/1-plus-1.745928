import Goldbach1745928.V7.Weight.BuchstabTabF
import Goldbach1745928.V7.Weight.BuchstabProfile

/-!
# `𝓕` on `[1,5]` through the `G`-table (eunha2, pair gain)

`G(x) = ∫₂ˣ 𝒻`; `𝓕(s) = (1 + G(s−1))/s` on `[3,5]`, `= 1/s` on `[1,3]`.
Table bounds `pgGlo k ≤ G(2 + k/100) ≤ pgGup k` (the A-chain of `BuchstabTab`).
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral

def pgGlo (k : ℕ) : ℚ := (tabAAll.getD k default).2.2.2.1
def pgGup (k : ℕ) : ℚ := (tabAAll.getD k default).2.2.2.2

noncomputable def pgG (x : ℝ) : ℝ := ∫ t in (2:ℝ)..x, profileLower t

theorem pgG_mono {a b : ℝ} (h2 : 2 ≤ a) (hab : a ≤ b) : pgG a ≤ pgG b := by
  unfold pgG
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (cert_intervalIntegrable_profileLower (a := 2) (b := a) (by norm_num) (by linarith))
    (cert_intervalIntegrable_profileLower (a := a) (b := b) (by linarith) (by linarith))
  have : 0 ≤ ∫ x in a..b, profileLower x :=
    intervalIntegral.integral_nonneg hab fun x hx => cert_profileLower_nonneg (by linarith [hx.1])
  linarith

theorem pgG_nonneg {a : ℝ} (h2 : 2 ≤ a) : 0 ≤ pgG a := by
  have := pgG_mono le_rfl h2
  have e : pgG 2 = 0 := by simp [pgG]
  linarith

theorem pgTab {k : ℕ} (hk : k ≤ 200) :
    (pgGlo k : ℝ) ≤ pgG (2 + (k : ℝ) / 100) ∧ pgG (2 + (k : ℝ) / 100) ≤ pgGup k := by
  obtain ⟨hs, hm⟩ := tabNode_A hk
  obtain ⟨-, -, -, -, hl, hu⟩ := tabAAll_inv _ hm
  have hsR : ((tabAAll.getD k default).1 : ℝ) = 2 + (k : ℝ) / 100 := by
    rw [hs]; push_cast; ring
  rw [hsR] at hl hu
  exact ⟨hl, hu⟩

theorem pgGup_nonneg {k : ℕ} (hk : k ≤ 200) : (0 : ℝ) ≤ pgGup k :=
  (pgG_nonneg (by have : (0:ℝ) ≤ (k : ℝ) / 100 := by positivity
                  linarith : (2:ℝ) ≤ 2 + (k : ℝ) / 100)).trans (pgTab hk).2

theorem pgGlo_zero : pgGlo 0 = 0 := rfl

theorem pU_eq_G {s : ℝ} (h3 : 3 ≤ s) (h5 : s ≤ 5) : pU s = (1 + pgG (s - 1)) / s := by
  rw [pU_eq (by linarith)]
  have h := cert_certH_eq h3 h5
  unfold certH at h
  unfold pgG
  rw [← h]
  field_simp

theorem pU_ge_inv {s : ℝ} (h1 : 1 ≤ s) (h5 : s ≤ 5) : 1 / s ≤ pU s := by
  rcases le_total s 3 with h3 | h3
  · rw [pU_eq h1, cert_profileUpper_of_le_three h3]
  · rw [pU_eq_G h3 h5]
    have := pgG_nonneg (show (2:ℝ) ≤ s - 1 by linarith)
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem pU_lower {s : ℝ} {k : ℕ} (hk : k ≤ 200) (h1 : 1 ≤ s) (h5 : s ≤ 5)
    (hks : k = 0 ∨ 3 + (k : ℝ) / 100 ≤ s) : (1 + (pgGlo k : ℝ)) / s ≤ pU s := by
  rcases hks with h0 | h3
  · subst h0; rw [pgGlo_zero]; simpa using pU_ge_inv h1 h5
  · have h3' : 3 ≤ s := by have : (0:ℝ) ≤ (k : ℝ) / 100 := by positivity
                           linarith
    rw [pU_eq_G h3' h5]
    have hk0 : (0:ℝ) ≤ (k : ℝ) / 100 := by positivity
    have := (pgTab hk).1.trans (pgG_mono (a := 2 + (k : ℝ) / 100) (b := s - 1) (by linarith)
      (by linarith))
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem pU_upper {s : ℝ} {k : ℕ} (hk : k ≤ 200) (h1 : 1 ≤ s) (hks : s ≤ 3 + (k : ℝ) / 100) :
    pU s ≤ (1 + (pgGup k : ℝ)) / s := by
  have hG := pgGup_nonneg hk
  rcases le_total s 3 with h3 | h3
  · rw [pU_eq h1, cert_profileUpper_of_le_three h3]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · have hkR : (k : ℝ) ≤ 200 := by exact_mod_cast hk
    rw [pU_eq_G h3 (by linarith)]
    have := (pgG_mono (show (2:ℝ) ≤ s - 1 by linarith)
      (show s - 1 ≤ 2 + (k : ℝ) / 100 by linarith)).trans (pgTab hk).2
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)

end Goldbach1745928.V7.Weight
