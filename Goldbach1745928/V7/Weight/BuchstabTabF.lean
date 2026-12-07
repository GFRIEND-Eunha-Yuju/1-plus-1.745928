import Goldbach1745928.V7.Weight.BuchstabTabData

/-!
# The `𝒻`-table on `[2,6]` (eunha2)

`tabFLo k ≤ 𝒻(2 + k/100) ≤ tabFUp k` for `k ≤ 400` (kernel-checked chains A and B).
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral

def tabAHead : TabA := (2, 0, 0, 0, 0)
def tabAAll : List TabA := tabAHead :: tabAData
def tabBAll : List TabB := tabBHead :: tabBData

theorem tabA_check : tabAChain tabAHead tabAData = true := by decide +kernel
theorem tabB_check : tabBChain tabBHead tabBData tabAAll = true := by decide +kernel
theorem tabL3_check : certLogLowOk 3 tabL3lo = true ∧ tabLogUpOk 3 tabL3up = true := by
  decide +kernel
theorem tabNodes_check : (List.range 201).all (fun k =>
    decide ((tabAAll.getD k default).1 = 2 + (k : ℚ) / 100 ∧
      (tabBAll.getD k default).1 = 3 + (k : ℚ) / 100)) = true ∧
    tabAAll.length = 201 ∧ tabBAll.length = 201 ∧ tabBHead.2.1 = 0 ∧ tabBHead.2.2.1 = 0 ∧
    tabBHead.1 = 3 := by
  decide +kernel

theorem tabAAll_inv : ∀ e ∈ tabAAll, TabAInv e := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · exact tabAInv_two
  · exact tabAChain_sound _ _ tabA_check tabAInv_two e he

theorem tabBAll_inv : ∀ b ∈ tabBAll, TabBInv b := by
  have h0 : TabBInv tabBHead := by
    have e : tabBHead = (3, 0, 0, tabBHead.2.2.2.1, tabBHead.2.2.2.2) := by decide +kernel
    rw [e]; exact tabBInv_three _ _
  intro b hb
  rcases List.mem_cons.1 hb with rfl | hb
  · exact h0
  · exact tabBChain_sound _ _ _ tabB_check h0 tabAAll_inv b hb

/-- Lower table value of `𝒻(2 + k/100)`. -/
def tabFLo (k : ℕ) : ℚ :=
  if k ≤ 200 then (tabAAll.getD k default).2.1 / (2 + (k : ℚ) / 100)
  else (tabL3lo + (tabBAll.getD (k - 200) default).2.1) / (2 + (k : ℚ) / 100)

/-- Upper table value of `𝒻(2 + k/100)`. -/
def tabFUp (k : ℕ) : ℚ :=
  if k ≤ 200 then (tabAAll.getD k default).2.2.1 / (2 + (k : ℚ) / 100)
  else (tabL3up + (tabBAll.getD (k - 200) default).2.2.1) / (2 + (k : ℚ) / 100)

theorem tabNode_A {k : ℕ} (hk : k ≤ 200) : (tabAAll.getD k default).1 = 2 + (k : ℚ) / 100 ∧
    tabAAll.getD k default ∈ tabAAll := by
  obtain ⟨h, hA, -⟩ := tabNodes_check
  have hk' : k ∈ List.range 201 := List.mem_range.2 (by omega)
  have := (List.all_eq_true.1 h) k hk'
  simp only [decide_eq_true_eq] at this
  refine ⟨this.1, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact List.getElem_mem _

theorem tabNode_B {k : ℕ} (hk : k ≤ 200) : (tabBAll.getD k default).1 = 3 + (k : ℚ) / 100 ∧
    tabBAll.getD k default ∈ tabBAll := by
  obtain ⟨h, -, hB, -⟩ := tabNodes_check
  have hk' : k ∈ List.range 201 := List.mem_range.2 (by omega)
  have := (List.all_eq_true.1 h) k hk'
  simp only [decide_eq_true_eq] at this
  refine ⟨this.2, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact List.getElem_mem _

theorem tabF_sound {k : ℕ} (hk : k ≤ 400) :
    (tabFLo k : ℝ) ≤ profileLower (2 + (k : ℝ) / 100) ∧
      profileLower (2 + (k : ℝ) / 100) ≤ tabFUp k := by
  have hs0 : (0 : ℝ) < 2 + (k : ℝ) / 100 := by positivity
  by_cases h2 : k ≤ 200
  · obtain ⟨hs, hm⟩ := tabNode_A h2
    obtain ⟨a2, a4, al, aL, -, -⟩ := tabAAll_inv _ hm
    have hsR : ((tabAAll.getD k default).1 : ℝ) = 2 + (k : ℝ) / 100 := by
      rw [hs]; push_cast; ring
    rw [hsR] at a2 a4 al aL
    simp only [tabFLo, tabFUp, if_pos h2]
    push_cast
    rw [cert_profileLower_eq a2 a4]
    exact ⟨div_le_div_of_nonneg_right al hs0.le, div_le_div_of_nonneg_right aL hs0.le⟩
  · have hk2 : k - 200 ≤ 200 := by omega
    obtain ⟨hs, hm⟩ := tabNode_B hk2
    obtain ⟨b3, b5, bI, bJ⟩ := tabBAll_inv _ hm
    have hsR : ((tabBAll.getD (k - 200) default).1 : ℝ) = 2 + (k : ℝ) / 100 - 1 := by
      rw [hs]; push_cast
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsR] at b3 b5 bI bJ
    have hrec := tab_f_recurrence (s := 2 + (k : ℝ) / 100) (by linarith)
    have hl3lo := certLogLowOk_sound tabL3_check.1
    have hl3up := tabLogUpOk_sound (by norm_num) tabL3_check.2
    push_cast at hl3lo hl3up
    have hpL : profileLower (2 + (k : ℝ) / 100) =
        (Real.log 3 + ∫ u in (3:ℝ)..(2 + (k : ℝ) / 100 - 1), profileUpper u) /
          (2 + (k : ℝ) / 100) := by
      rw [← hrec]; field_simp
    simp only [tabFLo, tabFUp, if_neg h2]
    push_cast
    rw [hpL]
    exact ⟨div_le_div_of_nonneg_right (by linarith) hs0.le,
      div_le_div_of_nonneg_right (by linarith) hs0.le⟩

end Goldbach1745928.V7.Weight
