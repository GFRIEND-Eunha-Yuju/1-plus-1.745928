import Goldbach1745928.V7.Upper.UCert.UMainCert
import Goldbach1745928.V7.Upper.Num.Init

/-! # The upper bound for `U_*` from the `U` certificate -/

namespace Goldbach1745928.V7.Upper.Num

open Sieve

theorem UStar_eq : UStar vF vf = 4 / ρU * vF (ΘU / ρU) + 4 * ∫ t in threeMarkDomain, hU t := rfl

theorem uStar_le : UStar vF vf ≤ 6689761 / 1000000 + 4 * (1 / 10 ^ 9 + (29956638959905923 : ℝ) / 10 ^ 18) := by
  rw [UStar_eq]
  have h1 := init_le
  have h2 := integral_hU_le UMain_chk
  push_cast at h2
  linarith

end Goldbach1745928.V7.Upper.Num
