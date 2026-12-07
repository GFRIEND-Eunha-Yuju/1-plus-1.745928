import Goldbach1745928.V7.Transfer.Factorization
import Goldbach1745928.V7.Transfer.Dist
import Goldbach1745928.V7.Lichtman.Prop52Statement

/-!
# V7 §3: `LichtmanProp52 → MarkedTransfer` (skeleton)

Proof plan (V7 §3.2–§3.10).  Each step lists the existing library file that
already contains its combinatorial or analytic core.

* `lem:slack` — `ModulusFactorization.distribution_of_factorBounds` (proved).
* Prop 6.1 / Lemma 6.3 / Lemma 6.4 — `ModulusFactorization.selected_factorization`,
  `greedy_two_bins`, `greedy_three_bins`, `threeW_factorization` (proved);
  transported to `LegalLevel` in `V7/Transfer/Factorization.lean`.
* `lem:cap-walls`, `lem:boundary-strip` — encoded in `MarkedTerm.Regular` and
  `LocallyLegal`; the strip measure estimate is part of the sorries below.
* `lem:projection` — `Projection.cubic_projection`, `cubic_mass_bounds`,
  `cubic_pointwise_bounds` (proved).
* `lem:box-realization` — `LabelledConvolution.threefold_coefficients`,
  `group_coefficient_le_factorial`, `coeff_zero_of_not_coprime` (proved).
* `lem:restoration` — `Restoration.restored_sum_bounds`, `RoughSquareRemoval`.
* `lem:exceptional-values` — `ExceptionalValues.exceptional_signed_sq_le`.
* `lem:rectangularization` — `HeathBrown.order_three_on_interval`,
  `RoughConvolution.order_three_on_rough_support`.
* `lem:rough-sw` — `PrimeSlotSW.prime_slot_sw_eventually`.
* `lem:completed-intervals` — `TwoCompletedIntervals`, `LongVariableDistribution`.
* `lem:no-medium-slot` — `SlotClassification`.
* below-half terms — `BelowHalfDistribution.signed_window_below_half`.
-/

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.V7.Lichtman

/-- Upper half of `lem:marked-transfer` from Lichtman Proposition 5.2. -/
theorem markedTransferUpper_of_prop52 (h52 : LichtmanProp52) {F f : ℝ → ℝ}
    (hFf : SieveProfiles F f) : MarkedTransferUpper F :=
  markedTransferUpper_of_inputs (upperInputs_of_prop52 h52 hFf)

/-- Lower half of `lem:marked-transfer` from Lichtman Proposition 5.2. -/
theorem markedTransferLower_of_prop52 (h52 : LichtmanProp52) {F f : ℝ → ℝ}
    (hFf : SieveProfiles F f) : MarkedTransferLower f :=
  markedTransferLower_of_inputs (lowerInputs_of_prop52 h52 hFf)

/-- V7 Lemma `lem:marked-transfer` from Lichtman Proposition 5.2. -/
theorem markedTransfer_of_prop52 (h52 : LichtmanProp52) : MarkedTransfer :=
  fun _ _ hFf => ⟨markedTransferUpper_of_prop52 h52 hFf, markedTransferLower_of_prop52 h52 hFf⟩

end Goldbach1745928.V7.Transfer
