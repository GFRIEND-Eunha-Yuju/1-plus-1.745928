import Goldbach1745928.V7.Weight.BuchstabRootRed
import Goldbach1745928.V7.Weight.BuchstabRootG1
import Goldbach1745928.V7.Weight.BuchstabRootG2
import Goldbach1745928.V7.Weight.BuchstabRootG3

/-!
# `cert_root_s1`, `cert_root_s2` and the `S₁`, `S₂` lower bounds (eunha2)

`rootTreeDensity z = base + g₁ + g₂ + g₃ − strip` (`rootTreeDensity_eq`, formula (B));
`S₁`: base + g₁ (g₂, g₃ ≥ 0); `S₂`: base + g₁ + g₂ + g₃; strip ≤ 10⁻⁶.
-/

namespace Goldbach1745928.V7.Weight

theorem cert_root_s1_proved : transcriptEndpoints.s1 ≤ rootTreeDensity (9 / 100) := by
  have hz : hRoot < 9 / 100 := by norm_num [hRoot]
  rw [rootTreeDensity_eq hz (by norm_num)]
  have := rootBase_s1
  have := rootG1_s1
  have := rootG2_nonneg hz (by norm_num)
  have := rootG3_nonneg hz (by norm_num)
  have := rootStrip_le hz (by norm_num)
  have hs : transcriptEndpoints.s1 ≤ 124702 / 10000 + 561 / 100000 - 1 / 10 ^ 6 := by
    simp only [transcriptEndpoints]; norm_num
  linarith

theorem cert_root_s2_proved : transcriptEndpoints.s2 ≤ rootTreeDensity (31 / 200) := by
  have hz : hRoot < 31 / 200 := by norm_num [hRoot]
  rw [rootTreeDensity_eq hz le_rfl]
  have := rootBase_s2
  have := rootG1_s2
  have := rootG2_s2
  have := rootG3_s2
  have := rootStrip_le hz le_rfl
  have hs : transcriptEndpoints.s2 ≤
      6291472 / 1000000 + 6110 / 10000 + 116 / 10000 + 379 / 10000 - 1 / 10 ^ 6 := by
    simp only [transcriptEndpoints]; norm_num
  linarith

theorem s1_lower_proved (hT : MarkedTransferDraft) :
    AsymptoticLower (sieveNormalizedMark 0) transcriptEndpoints.s1 :=
  s1_lower_of_cert cert_root_s1_proved hT

theorem s2_lower_proved (hT : MarkedTransferDraft) :
    AsymptoticLower (sieveNormalizedMark 1) transcriptEndpoints.s2 :=
  s2_lower_of_cert cert_root_s2_proved hT

end Goldbach1745928.V7.Weight
