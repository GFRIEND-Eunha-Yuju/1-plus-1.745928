import Goldbach1745928.V7.Weight.CertS6Data
import Goldbach1745928.Certificate

/-! # `cert_s6`: `S6 ≤ transcript` (single mark on `[57 / 224, 29 / 100)`) -/

namespace Goldbach1745928.V7.Weight

theorem certS6_check : certSingleCheck certS6G (1 / 2) (1) certS6Head.1 certS6Head.2.1
    certS6Head.2.2 certS6N (29 / 100) (459350772621713 / 200000000000000) = true := by
  decide +kernel

theorem cert_s6_core : upperDensity (certSingleDomain (57 / 224) (29 / 100)) (certConstCut (9 / 100))
    (fun t => certSingleCap (t 0)) ≤ transcriptEndpoints.s6 := by
  rw [cert_upperDensity_single (57 / 224) (29 / 100) (1 / 2) (1) (by norm_num)
    (fun u hu => certSingleCap_high hu.1)]
  have h := certSingleCheck_sound certS6_check
  simp only [certS6Head] at h
  norm_num at h ⊢
  simpa [transcriptEndpoints] using h

end Goldbach1745928.V7.Weight
