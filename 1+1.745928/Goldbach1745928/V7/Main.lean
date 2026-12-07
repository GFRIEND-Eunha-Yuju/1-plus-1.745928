import Goldbach1745928.V7.Correction
import Goldbach1745928.V7.Spectral.Statements
import Goldbach1745928.V7.Lichtman.Prop52Statement
import Goldbach1745928.V7.Transfer.Statement
import Goldbach1745928.V7.Spectral
import Goldbach1745928.V7.Lichtman
import Goldbach1745928.V7.Transfer
import Goldbach1745928.V7.Upper
import Goldbach1745928.V7.Weight

/-!
# V7 main theorem: assembly

The chain of V7 is

  `KuznetsovHyp, KimSarnakHyp` →(Yuju) `LichtmanThm18` →(SinB) `LichtmanProp52`
  →(Sowon) `MarkedTransfer` →(Yerin) `FourMarkUpper`, →(Eunha) signed weight;
  `FourMarkUpper` →(Umji) high-rank correction and excluded semiprimes.

`v7_main_of_chain` assembles `RefinedAnalyticBounds refinedExponent` from the
producers' implications. The `Prop`s that are not yet published on the member
branches enter as variables; `FourMarkUpper` is Yerin's published statement and
the two §6 implications are the ones of `Goldbach1745928.V7.Correction`.
Once every member has proved and published its implication, `v7_main` is
obtained by instantiating this theorem.
-/

namespace Goldbach1745928.V7

open Filter

/-- Assembly of the three fields of `RefinedAnalyticBounds refinedExponent`
from the implications of the proof chain. -/
theorem v7_main_of_chain {KuznetsovHyp KimSarnakHyp LichtmanThm18 LichtmanProp52
      MarkedTransfer : Prop}
    (h18 : KuznetsovHyp → KimSarnakHyp → LichtmanThm18)
    (h52 : LichtmanThm18 → LichtmanProp52)
    (hMT : LichtmanProp52 → MarkedTransfer)
    (hU : MarkedTransfer → Upper.FourMarkUpper)
    (hW : MarkedTransfer → AsymptoticLower weightedNormalized refinedL)
    (hK : KuznetsovHyp) (hKS : KimSarnakHyp) : RefinedAnalyticBounds refinedExponent :=
  have hmt : MarkedTransfer := hMT (h52 (h18 hK hKS))
  ⟨hW hmt, Correction.highRankCorrection_of_upper (hU hmt),
    Correction.excludedSemiprimes_of_upper (hU hmt)⟩

/-- The §6 part alone: `FourMarkUpper` and the signed-weight bound give the
refined analytic bounds. -/
theorem refinedAnalyticBounds_of_upper (hU : Upper.FourMarkUpper)
    (hW : AsymptoticLower weightedNormalized refinedL) :
    RefinedAnalyticBounds refinedExponent :=
  ⟨hW, Correction.highRankCorrection_of_upper hU, Correction.excludedSemiprimes_of_upper hU⟩

/-- The representation statement of V7 from the chain. -/
theorem v7_representation_of_chain {KuznetsovHyp KimSarnakHyp LichtmanThm18 LichtmanProp52
      MarkedTransfer : Prop}
    (h18 : KuznetsovHyp → KimSarnakHyp → LichtmanThm18)
    (h52 : LichtmanThm18 → LichtmanProp52)
    (hMT : LichtmanProp52 → MarkedTransfer)
    (hU : MarkedTransfer → Upper.FourMarkUpper)
    (hW : MarkedTransfer → AsymptoticLower weightedNormalized refinedL)
    (hK : KuznetsovHyp) (hKS : KimSarnakHyp) :
    EventuallyEven fun N => ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r * q ∧ (r : ℝ) ≤ (q : ℝ) ^ refinedExponent :=
  representation_of_refinedAnalyticBounds
    (v7_main_of_chain h18 h52 hMT hU hW hK hKS)

/-- The chain with the members' published statements. The remaining
hypotheses `h18 … hW` are the implications still to be proved by Yuju, SinB,
Sowon, Yerin and Eunha; when they are discharged this is `v7_main`. -/
theorem v7_main_of_links (D : Spectral.SpectralFamily)
    (h18 : Spectral.KuznetsovHyp D → Spectral.KimSarnakHyp D → Spectral.LichtmanThm18)
    (h52 : Spectral.LichtmanThm18 → Lichtman.LichtmanProp52)
    (hMT : Lichtman.LichtmanProp52 → Transfer.MarkedTransfer)
    (hU : Transfer.MarkedTransfer → Upper.FourMarkUpper)
    (hW : Transfer.MarkedTransfer → AsymptoticLower weightedNormalized refinedL)
    (hK : Spectral.KuznetsovHyp D) (hKS : Spectral.KimSarnakHyp D) :
    RefinedAnalyticBounds refinedExponent :=
  v7_main_of_chain h18 h52 hMT hU hW hK hKS

/-- **V7 main theorem.** The three analytic inputs of `RefinedAnalyticBounds refinedExponent`
from exactly three named hypotheses (user decisions, Waves 4/6/11): `hK` the Kuznetsov formula
(both kinds, with the Petersson field), `hKS` the Kim–Sarnak bound θ ≤ 7/64, and `hABL` the
Assing–Blomer–Li factorization (Lichtman Lemma 9.6; Adv. Math., DOI 10.1016/j.aim.2021.108076).
Chain: Thm 1.8 (Spectral) → Prop 5.2 (Lichtman) → marked transfer (Transfer) → `FourMarkUpper`
(Upper) and the signed weight (Weight); §6 correction and excluded semiprimes (Correction). -/
theorem v7_main {D : Spectral.SpectralFamily}
    (hK : Spectral.KuznetsovHyp D) (hKS : Spectral.KimSarnakHyp D)
    (hABL : Spectral.ABLFactorizationHyp D) :
    RefinedAnalyticBounds refinedExponent :=
  have hmt := Transfer.markedTransfer_of_prop52
    (Lichtman.prop52_of_thm18 (Spectral.lichtmanThm18Q1_of_hyp hK hKS hABL))
  ⟨Weight.signedWeight_of_transfer hmt,
   Correction.highRankCorrection_of_upper (Upper.fourMarkUpper_of_transfer hmt),
   Correction.excludedSemiprimes_of_upper (Upper.fourMarkUpper_of_transfer hmt)⟩

end Goldbach1745928.V7
