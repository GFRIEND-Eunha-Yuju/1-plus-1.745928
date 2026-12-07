import Goldbach1745928.V7.Upper.BoxCover
import Goldbach1745928.V7.Upper.BoxSieve
import Goldbach1745928.V7.Upper.BoxLimit

/-!
# V7 §4: `productBoxUpper_of_transfer` (assembly of the split)

The bound is stated for `max (U_* - G₄) 0` because the geometric step
(`productBoxUpper_of_primeBoxUpper`) only uses upper bounds on the tuple mass,
which needs a nonnegative coefficient.
-/

open Finset MeasureTheory Set

namespace Goldbach1745928.V7.Upper

open Transfer

theorem productBoxUpper_of_transfer_proved (hT : MarkedTransfer) {F f : ℝ → ℝ}
    (hF : SieveProfiles F f) {g : FourthMark} (hg : g.Valid) (hb : g.Boxed) :
    ProductBoxUpper (max (UStar F f - G4Gain F g) 0) := by
  refine productBoxUpper_of_primeBoxUpper (le_max_right _ _) ?_
  refine primeBoxUpper_mono (le_max_left _ _) (primeBoxUpper_of_forall_gt fun c hc => ?_)
  obtain ⟨h, ρ', ε, hp, hle⟩ := fourMarkDensity_limit hF hg hb hc
  exact primeBoxUpper_mono hle (primeBoxUpper_fourMark hT hF hg hb hp)

end Goldbach1745928.V7.Upper
