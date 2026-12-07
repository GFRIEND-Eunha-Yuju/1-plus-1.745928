import Goldbach1745928.V7.Weight.CertS5Data
import Goldbach1745928.Certificate

/-! # `cert_s5`: `S5 ≤ transcript` (single mark on `[1 / 4, 57 / 224)`) -/

namespace Goldbach1745928.V7.Weight

theorem certS5_check : certSingleCheck certS5G (57 / 64) (5 / 2) certS5Head.1 certS5Head.2.1
    certS5Head.2.2 certS5N (57 / 224) (272399240070581 / 1000000000000000) = true := by
  decide +kernel

theorem cert_s5_core : upperDensity (certSingleDomain (1 / 4) (57 / 224)) (certConstCut (9 / 100))
    (fun t => certSingleCap (t 0)) ≤ transcriptEndpoints.s5 := by
  rw [cert_upperDensity_single (1 / 4) (57 / 224) (57 / 64) (5 / 2) (by norm_num)
    (fun u hu => certSingleCap_low (by linarith [hu.1]) hu.2)]
  have h := certSingleCheck_sound certS5_check
  simp only [certS5Head] at h
  norm_num at h ⊢
  simpa [transcriptEndpoints] using h

end Goldbach1745928.V7.Weight
