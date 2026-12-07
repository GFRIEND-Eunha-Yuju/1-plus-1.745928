import Goldbach1745928.V7.Lichtman.DispersionChain
import Goldbach1745928.V7.Lichtman.Lemma44Bilinear
import Goldbach1745928.V7.Lichtman.DispersionReal
import Goldbach1745928.V7.Lichtman.DispersionSplitMain
import Goldbach1745928.V7.Lichtman.DispersionCS
import Goldbach1745928.V7.Lichtman.DispersionE1Outer
import Goldbach1745928.V7.Lichtman.DispersionLemma47Weil
import Goldbach1745928.V7.Lichtman.DispersionL46Proof
import Goldbach1745928.V7.Lichtman.Lemma51Thm
import Goldbach1745928.V7.Lichtman.DispersionCSX
import Goldbach1745928.V7.Lichtman.DispersionLeafU
import Goldbach1745928.V7.Lichtman.DispersionLeafV
import Goldbach1745928.V7.Lichtman.DispersionLeafWbad
import Goldbach1745928.V7.Lichtman.DispersionLeafWgood
import Goldbach1745928.V7.Lichtman.DispersionLeafWmain

/-!
# Lichtman Prop 5.2 (`|a| < x^{1+ε/4}` form) from Lemma 5.1: top-level wiring

Sorry leaves (owner sinb2), each listed in `notes/sinb2.md`:
* `dispBoundX`           — dispersion (Maynard I Lemmas 13.1–13.3, `E = 1`; the
                           Cauchy–Schwarz step `prop45_of_dispBound` is proved);
* (`e3Bound_of_lemma51O` — Lichtman Lemma 4.6 + general Lemma 5.1: PROVED, `DispersionL46*.lean`).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

/-- Complex 1-bounded coefficients reduce to real ones (each split into real and imaginary
parts; `32` terms). -/
theorem prop52A_of_real (h : Prop52AReal) : LichtmanProp52A :=
  prop52A_of_real_proved h

/-- Rough/smooth split + Lemma 4.4 + dyadic decomposition. -/
theorem prop52AReal_of_core (h : CoreBound) : Prop52AReal :=
  prop52AReal_of_core_proved h

/-- Maynard I, Prop 13.4 with `E = 1` (Lichtman Prop 4.5), in the specialised form, with the
diagonal `mn = a` removed and the gap exponent chosen per `x` (see `notes/sinb2.md`,
math issue 3). (The older `DispBound` is false in part of the range and is no longer used.) -/
theorem dispBoundX : DispBoundX :=
  dispBoundX_of_leaves leafU_proved leafV_proved leafWbad_proved leafWgood_proved leafWmain_proved

theorem prop45U : Prop45U := prop45U_of_dispBoundX dispBoundX

/-- Lichtman Lemma 4.7 (Maynard II Lemma 6.10), proved by partial summation in `q` and the
Weil bound over the `q`-sum (`DispersionLemma47Weil.lean`). -/
theorem lemma47 : Lemma47 := lemma47_proved

/-- Lichtman Lemma 4.6 followed by Lemma 5.1 (general outer form `LichtmanLemma51O`, which is
what the partial summation of Lemma 4.6 needs; see `notes/sinb2.md`). -/
theorem e3Bound_of_lemma51O (h51 : LichtmanLemma51O) : E3Bound :=
  e3Bound_of_lemma51O_proved h51

/-- **Lichtman Prop 5.2** (with `|a| < x^{1+ε/4}`) from Lemma 5.1 (general outer form). -/
theorem prop52A_of_lemma51OU (h51 : LichtmanLemma51OU) : LichtmanProp52A :=
  prop52A_of_real (prop52AReal_of_core
    (coreBound_of_partsU prop45U lemma47 (e3BoundU_of_lemma51OU h51)))

/-- **Lichtman Prop 5.2** (`LichtmanProp52`, as published by sinb: `Qᵢ ≥ 1/2`,
`|a| < x^{1+ε/4}`) from the general Lemma 5.1. -/
theorem prop52_of_lemma51OU_proved (h51 : LichtmanLemma51OU) : LichtmanProp52 :=
  prop52A_of_lemma51OU h51

/-- **Lichtman Prop 5.2 from Theorem 1.8** (`q₀ = 1`), via sinb's `lemma51O_of_thm18`. -/
theorem prop52_of_thm18 (h18 : Spectral.LichtmanThm18Q1) : LichtmanProp52 :=
  prop52_of_lemma51OU_proved (lemma51OU_of_thm18 h18)

end

end Goldbach1745928.V7.Lichtman
