import Goldbach1745928.V7.Main
import Goldbach1745928.V7.Spectral
import Goldbach1745928.V7.Lichtman
import Goldbach1745928.V7.Transfer
import Goldbach1745928.V7.Upper
import Goldbach1745928.V7.Weight

namespace Goldbach1745928.V7

/-- Integration: every producer's actual theorem is used. Hypotheses (Wave 4, user
decision): `hK` Kuznetsov, `hKS` Kim–Sarnak, `hABL` Assing–Blomer–Li factorization
(Lichtman Lemma 9.6; Adv. Math., DOI 10.1016/j.aim.2021.108076). No link parameters
remain: Prop 5.2 comes from sinb2's `prop52_of_thm18` (Lemma 5.1 outer form from Thm 1.8, then dispersion).
Once every line below is axiom-clean this becomes `v7_main {D} hK hKS hABL`. -/
theorem v7_main_integration {D : Spectral.SpectralFamily}
    (hABL : Spectral.ABLFactorizationHyp D)
    (hK : Spectral.KuznetsovHyp D) (hKS : Spectral.KimSarnakHyp D) :
    RefinedAnalyticBounds refinedExponent :=
  have hmt := Transfer.markedTransfer_of_prop52
    (Lichtman.prop52_of_thm18 (Spectral.lichtmanThm18Q1_of_hyp hK hKS hABL))
  ⟨Weight.signedWeight_of_transfer hmt,
   Correction.highRankCorrection_of_upper (Upper.fourMarkUpper_of_transfer hmt),
   Correction.excludedSemiprimes_of_upper (Upper.fourMarkUpper_of_transfer hmt)⟩

end Goldbach1745928.V7

#print axioms Goldbach1745928.V7.v7_main_integration
#print axioms Goldbach1745928.V7.v7_main
#print axioms Goldbach1745928.V7.Spectral.lichtmanThm18Q1_of_hyp
#print axioms Goldbach1745928.V7.Transfer.markedTransfer_of_prop52
#print axioms Goldbach1745928.V7.Upper.fourMarkUpper_of_transfer
#print axioms Goldbach1745928.V7.Weight.signedWeight_of_transfer
#print axioms Goldbach1745928.V7.Correction.highRankCorrection_of_upper
#print axioms Goldbach1745928.V7.Correction.excludedSemiprimes_of_upper
#print axioms Goldbach1745928.V7.Upper.fourMarkUpper_of_productBoxUpper
#print axioms Goldbach1745928.V7.Transfer.legalLevel_of_threeW
#print axioms Goldbach1745928.V7.Lichtman.prop52_of_thm18
#print axioms Goldbach1745928.V7.Lichtman.lemma51O_of_thm18
#print axioms Goldbach1745928.V7.Lichtman.dispBoundX
