import Goldbach1745928.V7.Spectral.LargeSieveHoloAL
import Goldbach1745928.V7.Spectral.LargeSieveInfty

/-!
# L7g: `S_{σσ}(m,n;c) = e(mλ) e(−nλ) S(m,n;c)` at both Lichtman cusps (spec1)
-/

open Finset

namespace Goldbach1745928.V7.Spectral

open HoloAL in
theorem kloostermanSum_twist {q : ℕ} {σ : SL2R} {μ : ℝ} (h : LichtmanCusp q σ μ) {c : ℕ}
    (hc : 0 < c) (hdvd : q ∣ c) :
    ∃ l : ℝ, ∀ m n : ℤ, kloostermanSum q σ σ m n c =
      eAdd (m * l) * eAdd (-(n * l)) * kloosterman m n c := by
  cases h with
  | infty q hq =>
    refine ⟨0, fun m n => ?_⟩
    rw [kloostermanSum_one_eq hc hdvd]
    simp [eAdd]
  | invS r s hr hs hrs =>
    obtain ⟨y, w, hsy⟩ := bezout hrs
    obtain ⟨c', hc'⟩ := hdvd
    have hcc : (c : ℤ) = r * s * (c' : ℤ) := by rw [hc']; push_cast; ring
    refine ⟨(((y * s * c' : ℤ) : ℝ)) / c, fun m n => ?_⟩
    have key : kloostermanSum (r * s) (sigmaCusp r s) (sigmaCusp r s) m n c =
        eAdd ((((m - n) * (y * s * c') : ℤ) : ℝ) / c) * kloostermanSum (r * s) 1 1 m n c := by
      rw [kloostermanSum_one ⟨c', hc'⟩ m n, Finset.mul_sum]
      unfold kloostermanSum
      rw [doubleCosetReps_sigma hr hs hc hcc rfl hsy, finsum_mem_coe_finset,
        Finset.sum_image (shiftPair_injOn _)]
      exact Finset.sum_congr rfl fun p _ => term_eq c hc _ m n p
    rw [key, kloostermanSum_one_eq hc ⟨c', hc'⟩, ← Kl.eAdd_add]
    congr 2
    push_cast; ring

end Goldbach1745928.V7.Spectral
