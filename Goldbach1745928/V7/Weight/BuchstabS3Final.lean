import Goldbach1745928.V7.Weight.BuchstabS3Comp
import Goldbach1745928.V7.Weight.BuchstabS3GainCert

/-! # `S₃` upper bound: final assembly (eunha2)

`s3TreeDensity = U(single, α, T) − s3Gain ≤ 9.6993 − s3Gain ≤ transcript` once
`s3Gain ≥ 0.0038357` (`cert_s3_gain`; true value ≈ 0.0056). -/

namespace Goldbach1745928.V7.Weight

/-- Lower bound for the Buchstab saving of `S₃` (`BuchstabS3GainCert`). -/
theorem cert_s3_gain : (38357 : ℝ) / 10 ^ 7 ≤ s3Gain := cert_s3_gain_proved

/-- Numerical certificate (`components.py` S3 entry minus the `single_gain.py` saving). -/
theorem cert_s3_tree : s3TreeDensity ≤ transcriptEndpoints.s3 := by
  rw [s3TreeDensity_eq]
  have h1 := cert_s3_comp
  have h2 := cert_s3_gain
  simp only [transcriptEndpoints]
  norm_num at h2 ⊢
  linarith

theorem s3_upper_proved (hT : MarkedTransferDraft) :
    AsymptoticUpper (sieveNormalizedMark 2) transcriptEndpoints.s3 := by
  refine asymptoticUpper_mono_const (fun ε hε => ?_) cert_s3_tree
  obtain ⟨n, hn⟩ := s3Tree_transfer hT ε hε
  refine ⟨max n 2, fun N hN he => ?_⟩
  show sieveNormalizedMark 2 N ≤ s3TreeDensity + ε
  rw [sieveNormalizedMark_single (le_of_max_le_right hN) he 2 α3 d03 (by norm_num [α3])
    (fun _ => rfl)]
  exact hn N (le_of_max_le_left hN) he

end Goldbach1745928.V7.Weight
