import Goldbach1745928.V7.Weight.BuchstabRootG1Cell

/-!
# Kernel-checked cell sums for the root gain `g₁` (eunha2)

`S₁` (`z = 9/100`): 40 cells on `[49/800, 9/100]`. `S₂` (`z = 31/200`): 5 blocks of 100 cells on
`[49/800, 31/200]`. Generator: `scripts_eunha2/g1cell.py`.
-/

namespace Goldbach1745928.V7.Weight

set_option maxHeartbeats 0 in
theorem g1S1_blk : (366950691517 / 250000000000000 : ℚ) ≤ g1Blk (49 / 800) (23 / 32000) 40 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem g1S2_blk0 : (1169020169 / 5000000000000 : ℚ) ≤ g1Blk (49 / 800) (3 / 16000) 100 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem g1S2_blk1 : (4567656123817 / 1000000000000000 : ℚ) ≤
    g1Blk (2 / 25) (3 / 16000) 100 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem g1S2_blk2 : (2671675327309 / 125000000000000 : ℚ) ≤
    g1Blk (79 / 800) (3 / 16000) 100 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem g1S2_blk3 : (27155357415161 / 500000000000000 : ℚ) ≤
    g1Blk (47 / 400) (3 / 16000) 100 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem g1S2_blk4 : (36134991401701 / 500000000000000 : ℚ) ≤
    g1Blk (109 / 800) (3 / 16000) 100 := by
  decide +kernel

end Goldbach1745928.V7.Weight
