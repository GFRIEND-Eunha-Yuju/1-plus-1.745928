import Goldbach1745928.V7.Weight.CertSBBData
import Goldbach1745928.V7.Weight.CertPairReduce
import Goldbach1745928.Certificate

/-! # `cert_sBB`: `transcript ≤ S_BB` (ordered pairs in `[β,d₀)²`) -/

namespace Goldbach1745928.V7.Weight

open MeasureTheory Set

theorem certSBB_check : certPairCheckF (1 / 2) (1 / 2) true (31 / 200) (25 / 128) (31 / 200)
    certSBBStrips (25 / 128) (228061287264107 / 1000000000000000) = true := by
  decide +kernel

theorem cert_sBB_core (hmeas : Measurable certPairCap)
    (hlt : ∀ t : Fin 2 → ℝ, 0 ≤ t 1 → certPairCap t < 3 / 5) :
    transcriptEndpoints.sBB ≤
      lowerDensity (certPairDomain (31 / 200) (25 / 128) (31 / 200) (25 / 128))
        (certConstCut (9 / 100)) certPairCap := by
  have hD : certPairDomain (31 / 200) (25 / 128) (31 / 200) (25 / 128) =
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹'
        certRegion true (31 / 200) (25 / 128) (31 / 200) (25 / 128) := by
    ext t
    simp only [certPairDomain, certRegion, certTop, mem_preimage, mem_ofPred_eq]
    change _ ↔ 31 / 200 ≤ t 0 ∧ t 0 < 25 / 128 ∧ 31 / 200 ≤ t 1 ∧ t 1 < t 0
    constructor
    · rintro ⟨h1, h2, h3, -, h5⟩; exact ⟨h1, h2, h3, h5⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, by linarith, h4⟩
  obtain ⟨hle, hint⟩ := cert_pair_reduce (c := 1 / 2) (d := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (fun x hx => by simp only [certTop, if_true]; exact hx.1) hD hmeas hlt
    (fun z hz => by rw [cert_capV1_le_d0 hz.2.1.le]; ring)
    (fun z hz => by linarith [hz.1, hz.2.2.1])
    (fun z hz => by
      rw [div_le_iff₀ (by norm_num)]; linarith [hz.1, hz.2.2.1])
  have h := certPairCheckF_sound certSBB_check (by push_cast; exact hint)
  push_cast at h
  have : transcriptEndpoints.sBB = 228061287264107 / 1000000000000000 := rfl
  rw [this]
  linarith

end Goldbach1745928.V7.Weight
