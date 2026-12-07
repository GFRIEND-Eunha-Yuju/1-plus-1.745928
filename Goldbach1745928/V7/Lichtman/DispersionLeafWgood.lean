import Goldbach1745928.V7.Lichtman.DispersionAssemble
import Goldbach1745928.V7.Lichtman.DispersionWgoodH6

/-! # Dispersion leaf `LeafWgood` (see DispersionWDefs.lean and notes/sinb2.md) -/

namespace Goldbach1745928.V7.Lichtman

noncomputable section

theorem leafWgood_proved : LeafWgood := by
  exact wgh_leafWgood

end

end Goldbach1745928.V7.Lichtman
