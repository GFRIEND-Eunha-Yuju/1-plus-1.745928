import Goldbach1745928.V7.Weight.CertS7Data
import Goldbach1745928.Certificate

/-! # `cert_s7`: `S7 ≤ transcript` (single mark on `[25 / 128, 29 / 125)`) -/

namespace Goldbach1745928.V7.Weight

theorem certS7_check : certSingleCheck certS7G (57 / 64) (5 / 2) certS7Head.1 certS7Head.2.1
    certS7Head.2.2 certS7N (29 / 125) (2207972642452751 / 1000000000000000) = true := by
  decide +kernel

theorem cert_s7_core : upperDensity (certSingleDomain (25 / 128) (29 / 125)) (certConstCut (9 / 100))
    (fun t => certSingleCap (t 0)) ≤ transcriptEndpoints.s7 := by
  rw [cert_upperDensity_single (25 / 128) (29 / 125) (57 / 64) (5 / 2) (by norm_num)
    (fun u hu => certSingleCap_low hu.1 (by linarith [hu.2]))]
  have h := certSingleCheck_sound certS7_check
  simp only [certS7Head] at h
  norm_num at h ⊢
  simpa [transcriptEndpoints] using h

end Goldbach1745928.V7.Weight
