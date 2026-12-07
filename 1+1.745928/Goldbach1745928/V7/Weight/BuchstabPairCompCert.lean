import Goldbach1745928.V7.Weight.BuchstabPairComp
import Goldbach1745928.V7.Weight.BuchstabPCS8AData
import Goldbach1745928.V7.Weight.BuchstabPCS8BData
import Goldbach1745928.V7.Weight.BuchstabPCS8CData
import Goldbach1745928.V7.Weight.BuchstabPCS9Data

/-! # Pair components for `S₈`, `S₉` (eunha2) -/

namespace Goldbach1745928.V7.Weight

open MeasureTheory Set

theorem pairCap_ge_half_v {t : Fin 2 → ℝ} (_h0 : 0 ≤ t 0) (hd : t 0 ≤ 25 / 128)
    (h1 : t 1 < 31 / 200) : (1 + t 0) / 2 ≤ pairCap t := by
  have hv : capV1 (t 0) = (1 + t 0) / 2 := cert_capV1_le_d0 hd
  have hraw : (1 + t 0) / 2 ≤ pairCapRaw t := by
    unfold pairCapRaw; rw [if_pos hd, ← hv]
    simp only [le_max_iff, le_refl, true_or]
  unfold pairCap
  rw [if_pos (by linarith)]
  exact hraw

theorem pc_hv {c d : ℝ} {z : ℝ × ℝ} (hz0 : 0 ≤ z.1) (hzd : z.1 ≤ 25 / 128) (hz1 : z.2 < 31 / 200)
    (h : c - d * z.1 ≤ (1 + z.1) / 2 - z.1) :
    c - d * z.1 ≤ pairCap ((MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm z) - z.1 := by
  have := pairCap_ge_half_v (t := (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm z)
    hz0 hzd hz1
  have e : (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm z 0 = z.1 := rfl
  rw [e] at this
  linarith

theorem pc_dom {a b c d : ℝ} {diag : Bool} {ye : ℝ}
    (h : ∀ x y : ℝ, (a ≤ x ∧ x < b ∧ c ≤ y ∧ y < d ∧ y < x) ↔
      (a ≤ x ∧ x < b ∧ c ≤ y ∧ y < certTop diag ye x)) :
    pairDomain a b c d =
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹' certRegion diag a b c ye := by
  ext t
  exact h (t 0) (t 1)

theorem pcS8A_check : certPairCheckF (9 / 20) (0) true (9 / 100) (0) (9 / 100) pcS8AStrips
    (1 / 10) pcS8ATarget = true := by decide +kernel

theorem pcS8A : (pcS8ATarget : ℝ) ≤
    lowerDensity (pairDomain (9 / 100) (1 / 10) (9 / 100) (31 / 200)) (constCut α3) pairCap := by
  have hD : pairDomain (9 / 100) (1 / 10) (9 / 100) (31 / 200) =
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹'
        certRegion true (9 / 100) (1 / 10) (9 / 100) (0) := by
    ext t
    simp only [pairDomain, certRegion, certTop, mem_preimage, mem_ofPred_eq, if_true]
    change _ ↔ (9 / 100) ≤ t 0 ∧ t 0 < (1 / 10) ∧ (9 / 100) ≤ t 1 ∧ t 1 < _
    constructor
    · rintro ⟨h1, h2, h3, -, h5⟩; exact ⟨h1, h2, h3, h5⟩
    · rintro ⟨h1, h2, h3, h5⟩
      have e : (MeasurableEquiv.finTwoArrow t).1 = t 0 := rfl
      rw [e] at h5; exact ⟨h1, h2, h3, by linarith, h5⟩
  obtain ⟨hle, hint⟩ := pc_reduce (a := 9 / 100) (b := 1 / 10) (ys := 9 / 100) (ye := 0) (diag := true)
    (c := 9 / 20) (d := 0) (by norm_num) (by norm_num) (by norm_num) (fun x hx => by simp only [certTop, if_true]; exact hx.1) hD
    (fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := hz
      simp only [certTop, if_true] at h4
      exact pc_hv (by linarith) (by linarith) (by linarith) (by linarith))
    (fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := hz; rw [div_le_iff₀ (by norm_num)]; linarith)
  have h := certPairCheckF_sound pcS8A_check (by push_cast; exact hint)
  push_cast at h
  linarith

theorem pcS8B_check : certPairCheckF (1 / 2) (1 / 2) false (9 / 100) (1 / 10) (1 / 10) pcS8BStrips
    (31 / 200) pcS8BTarget = true := by decide +kernel

theorem pcS8B : (pcS8BTarget : ℝ) ≤
    lowerDensity (pairDomain (1 / 10) (31 / 200) (9 / 100) (1 / 10)) (constCut α3) pairCap := by
  have hD : pairDomain (1 / 10) (31 / 200) (9 / 100) (1 / 10) =
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹'
        certRegion false (1 / 10) (31 / 200) (9 / 100) (1 / 10) := by
    ext t
    simp only [pairDomain, certRegion, certTop, mem_preimage, mem_ofPred_eq,
      Bool.false_eq_true, if_false]
    change _ ↔ (1 / 10) ≤ t 0 ∧ t 0 < (31 / 200) ∧ (9 / 100) ≤ t 1 ∧ t 1 < _
    constructor
    · rintro ⟨h1, h2, h3, h4, -⟩; exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4, by linarith⟩
  obtain ⟨hle, hint⟩ := pc_reduce (a := 1 / 10) (b := 31 / 200) (ys := 9 / 100) (ye := 1 / 10) (diag := false)
    (c := 1 / 2) (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (fun x hx => by simp only [certTop, Bool.false_eq_true, if_false]; norm_num) hD
    (fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := hz
      simp only [certTop, Bool.false_eq_true, if_false] at h4
      exact pc_hv (by linarith) (by linarith) (by linarith) (by linarith))
    (fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := hz; rw [div_le_iff₀ (by norm_num)]; linarith)
  have h := certPairCheckF_sound pcS8B_check (by push_cast; exact hint)
  push_cast at h
  linarith

theorem pcS8C_check : certPairCheckF (1 / 2) (1 / 2) true (1 / 10) (0) (1 / 10) pcS8CStrips
    (31 / 200) pcS8CTarget = true := by decide +kernel

theorem pcS8C : (pcS8CTarget : ℝ) ≤
    lowerDensity (pairDomain (1 / 10) (31 / 200) (1 / 10) (31 / 200)) (constCut α3) pairCap := by
  have hD : pairDomain (1 / 10) (31 / 200) (1 / 10) (31 / 200) =
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹'
        certRegion true (1 / 10) (31 / 200) (1 / 10) (0) := by
    ext t
    simp only [pairDomain, certRegion, certTop, mem_preimage, mem_ofPred_eq, if_true]
    change _ ↔ (1 / 10) ≤ t 0 ∧ t 0 < (31 / 200) ∧ (1 / 10) ≤ t 1 ∧ t 1 < _
    constructor
    · rintro ⟨h1, h2, h3, -, h5⟩; exact ⟨h1, h2, h3, h5⟩
    · rintro ⟨h1, h2, h3, h5⟩
      have e : (MeasurableEquiv.finTwoArrow t).1 = t 0 := rfl
      rw [e] at h5; exact ⟨h1, h2, h3, by linarith, h5⟩
  obtain ⟨hle, hint⟩ := pc_reduce (a := 1 / 10) (b := 31 / 200) (ys := 1 / 10) (ye := 0) (diag := true)
    (c := 1 / 2) (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (fun x hx => by simp only [certTop, if_true]; exact hx.1) hD
    (fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := hz
      simp only [certTop, if_true] at h4
      exact pc_hv (by linarith) (by linarith) (by linarith) (by linarith))
    (fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := hz; rw [div_le_iff₀ (by norm_num)]; linarith)
  have h := certPairCheckF_sound pcS8C_check (by push_cast; exact hint)
  push_cast at h
  linarith

theorem pcS9_check : certPairCheckF (1 / 2) (1 / 2) false (9 / 100) (31 / 200) (31 / 200) pcS9Strips
    (25 / 128) pcS9Target = true := by decide +kernel

theorem pcS9 : (pcS9Target : ℝ) ≤
    lowerDensity (pairDomain (31 / 200) (25 / 128) (9 / 100) (31 / 200)) (constCut α3) pairCap := by
  have hD : pairDomain (31 / 200) (25 / 128) (9 / 100) (31 / 200) =
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹'
        certRegion false (31 / 200) (25 / 128) (9 / 100) (31 / 200) := by
    ext t
    simp only [pairDomain, certRegion, certTop, mem_preimage, mem_ofPred_eq,
      Bool.false_eq_true, if_false]
    change _ ↔ (31 / 200) ≤ t 0 ∧ t 0 < (25 / 128) ∧ (9 / 100) ≤ t 1 ∧ t 1 < _
    constructor
    · rintro ⟨h1, h2, h3, h4, -⟩; exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4, by linarith⟩
  obtain ⟨hle, hint⟩ := pc_reduce (a := 31 / 200) (b := 25 / 128) (ys := 9 / 100) (ye := 31 / 200) (diag := false)
    (c := 1 / 2) (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (fun x hx => by simp only [certTop, Bool.false_eq_true, if_false]; norm_num) hD
    (fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := hz
      simp only [certTop, Bool.false_eq_true, if_false] at h4
      exact pc_hv (by linarith) (by linarith) (by linarith) (by linarith))
    (fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := hz; rw [div_le_iff₀ (by norm_num)]; linarith)
  have h := certPairCheckF_sound pcS9_check (by push_cast; exact hint)
  push_cast at h
  linarith

end Goldbach1745928.V7.Weight
