import Goldbach1745928.V7.Spectral.ExceptionalAvg
import Goldbach1745928.V7.Spectral.Exceptional919
import Goldbach1745928.V7.Spectral.ExceptionalUpper
import Goldbach1745928.V7.Spectral.ExceptionalPolar
import Goldbach1745928.V7.Spectral.ExceptionalTwistTest
import Goldbach1745928.V7.Spectral.ExceptionalSwitch
import Goldbach1745928.V7.Spectral.Exceptional92
import Goldbach1745928.V7.Spectral.Exceptional95
import Goldbach1745928.V7.Spectral.ExceptionalWeak

/-!
# Exceptional spectrum (owner: spec2): root file

* `ExceptionalFixed.lean`: `exceptional_fixedLevel_proved` (Lichtman Theorem 9.1, with an
  extra `1 + log q` factor) from `KuznetsovHyp`, `KimSarnakHyp`, `MaassLS`, `HoloLS`, `EisLS`.
* `ExceptionalLS.lean`: `exceptional_fixedLevel_of_LS` (same, from the published
  `SpectralLargeSieve D`).
* `ExceptionalAvg.lean`, `ExceptionalPartial.lean`: Theorem 9.5 leaves (`excS`, (9.10),
  interpolation, partial summation (9.23)).
* `Exceptional919.lean`: `excS_919` (Lichtman (9.19)); inputs in `ExceptionalSplit`,
  `ExceptionalLower`, `ExceptionalSep`, `ExceptionalAbel`, `ExceptionalKl94`, `ExceptionalT`,
  `ExceptionalTq`.
-/
