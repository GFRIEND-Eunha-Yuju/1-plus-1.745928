import Goldbach1745928.V7.Weight.Terms
import Goldbach1745928.V7.Weight.BuchstabPairFinal

/-!
# Assembly of the eleven directed bounds (V7 §5)

The five Buchstab-tree terms `s1_lower, s2_lower, s3_upper, s8_lower, s9_lower` live here
(not in `Terms.lean`) so that their proofs by member eunha2 (files `Buchstab*.lean`, which
import `Terms.lean`) can be plugged in without an import cycle: replace a `sorry` below by
`exact <name>_proved hT` and add the import.
-/

namespace Goldbach1745928.V7.Weight

/-- `S₁`: root lower with the three-level Buchstab improvement `g₁ + g₂ + g₃`
(`root.py`). Needs: Buchstab expansion to depth 3 at cutoff `h = 1/500`, transfer at the
caps `T₀ = .49` (BV), `T₁, T₂, T₃ = V`, formula (B), certificate. -/
theorem s1_lower (hT : MarkedTransferDraft) :
    AsymptoticLower (sieveNormalizedMark 0) transcriptEndpoints.s1  := by
  exact s1_lower_proved hT

/-- `S₂`: as `S₁` at cutoff `β`. -/
theorem s2_lower (hT : MarkedTransferDraft) :
    AsymptoticLower (sieveNormalizedMark 1) transcriptEndpoints.s2  := by
  exact s2_lower_proved hT

/-- `S₃`: single-mark upper on `[α, d₀)` minus the derivative saving (`single_gain.py`). -/
theorem s3_upper (hT : MarkedTransferDraft) :
    AsymptoticUpper (sieveNormalizedMark 2) transcriptEndpoints.s3 := by
  exact s3_upper_proved hT

/-- `S₈`: pair lower on `A × A` plus the third-upper gain (`pair_gain.py`). -/
theorem s8_lower (hT : MarkedTransferDraft) :
    AsymptoticLower (sieveNormalizedMark 7) transcriptEndpoints.s8 := by
  exact s8_lower_proved hT

/-- `S₉`: pair lower on `B × A` plus the third-upper gain (`pair_gain.py`). -/
theorem s9_lower (hT : MarkedTransferDraft) :
    AsymptoticLower (sieveNormalizedMark 8) transcriptEndpoints.s9 := by
  exact s9_lower_proved hT

/-- V7 §5 target, against the local transfer draft. -/
theorem signedWeight_of_transferDraft (hT : MarkedTransferDraft) :
    AsymptoticLower weightedNormalized refinedL :=
  weightedLower_of_sieveBounds (s1_lower hT) (s2_lower hT) (s3_upper hT) (s4_upper hT)
    (s5_upper hT) (s6_upper hT) (s7_upper hT) (s8_lower hT) (s9_lower hT) (s10_lower hT)
    (sBB_lower hT)


end Goldbach1745928.V7.Weight
