import Goldbach1745928.V7.Weight.CertS10Data
import Goldbach1745928.V7.Weight.CertPairReduce
import Goldbach1745928.Certificate

/-! # `cert_s10`: `transcript ≤ S₁₀` (pair `[d₀,σ) × [α,β)`) -/

namespace Goldbach1745928.V7.Weight

open MeasureTheory Set

theorem certS10_check : certPairCheckF (57 / 64) (5 / 2) false (9 / 100) (31 / 200) (25 / 128)
    certS10Strips (29 / 125) (178112306973303 / 250000000000000) = true := by
  decide +kernel

theorem cert_s10_core (hmeas : Measurable certPairCap)
    (hlt : ∀ t : Fin 2 → ℝ, 0 ≤ t 1 → certPairCap t < 3 / 5) :
    transcriptEndpoints.s10 ≤
      lowerDensity (certPairDomain (25 / 128) (29 / 125) (9 / 100) (31 / 200))
        (certConstCut (9 / 100)) certPairCap := by
  have hD : certPairDomain (25 / 128) (29 / 125) (9 / 100) (31 / 200) =
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹'
        certRegion false (25 / 128) (29 / 125) (9 / 100) (31 / 200) := by
    ext t
    simp only [certPairDomain, certRegion, certTop, mem_preimage, mem_ofPred_eq]
    change _ ↔ 25 / 128 ≤ t 0 ∧ t 0 < 29 / 125 ∧ 9 / 100 ≤ t 1 ∧ t 1 < 31 / 200
    constructor
    · rintro ⟨h1, h2, h3, h4, -⟩; exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4, by linarith⟩
  obtain ⟨hle, hint⟩ := cert_pair_reduce (c := 57 / 64) (d := 5 / 2) (by norm_num) (by norm_num)
    (by norm_num) (fun x _ => by simp only [certTop]; norm_num) hD hmeas hlt
    (fun z hz => by rw [cert_capV1_ge_d0 hz.1]; ring)
    (fun z hz => by linarith [hz.1, hz.2.2.1])
    (fun z hz => by
      rw [div_le_iff₀ (by norm_num)]; linarith [hz.1, hz.2.2.1])
  have h := certPairCheckF_sound certS10_check (by push_cast; exact hint)
  push_cast at h
  have : transcriptEndpoints.s10 = 178112306973303 / 250000000000000 := rfl
  rw [this]
  linarith

end Goldbach1745928.V7.Weight
