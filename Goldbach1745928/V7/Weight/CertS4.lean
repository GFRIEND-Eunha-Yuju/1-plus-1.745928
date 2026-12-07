import Goldbach1745928.V7.Weight.CertS4Data
import Goldbach1745928.Certificate

/-! # `cert_s4`: `S₄ ≤ transcript` (single mark on `[d₀, 1/4)`) -/

namespace Goldbach1745928.V7.Weight

theorem certS4_check : certSingleCheck certS4G (57 / 64) (5 / 2) certS4Head.1 certS4Head.2.1
    certS4Head.2.2 certS4N (1 / 4) (3259340659879813 / 1000000000000000) = true := by
  decide +kernel

theorem cert_s4_core : upperDensity (certSingleDomain (25 / 128) (1 / 4)) (certConstCut (9 / 100))
    (fun t => certSingleCap (t 0)) ≤ transcriptEndpoints.s4 := by
  rw [cert_upperDensity_single (25 / 128) (1 / 4) (57 / 64) (5 / 2) (by norm_num)
    (fun u hu => certSingleCap_low hu.1 (by linarith [hu.2]))]
  have h := certSingleCheck_sound certS4_check
  simp only [certS4Head] at h
  norm_num at h ⊢
  simpa [transcriptEndpoints] using h

end Goldbach1745928.V7.Weight
