import Goldbach1745928.V7.Weight.Assembly
import Goldbach1745928.V7.Transfer.Statement
import Goldbach1745928.V7.Weight.Legal
import Goldbach1745928.V7.Weight.Cover
import Goldbach1745928.V7.Sieve.Profiles

/-!
# Consuming sowon's `MarkedTransfer` in §5

`signedWeight_of_transfer` is the §5 target. It reduces to `signedWeight_of_transferDraft`
through `markedTransferDraft_of_markedTransfer`, whose proof is assembled here from four
bridge lemmas:
* `profiles_sieveProfiles`: the profiles of `TransferDraft` satisfy `SieveProfiles`;
* `prime_cover_lower` / `prime_cover_upper`: specialization of the box statements to the
  original prime sequence (dyadic rank-one boxes `[N/2^{j+1}, N/2^j)`, `j ≤ B log₂ log N`,
  discarding `p < N/(log N)^B` and `p ∣ N`, and `∑ X · C(N)/log N = (1 + o(1)) H_N` by PNT);
* `MarkedData.regular`, `MarkedData.lowerHyp`, `MarkedData.upperHyp`: the draft legality
  `CapLegal` implies sowon's `Regular`/`LowerHyp`/`UpperHyp` on rank-one boxes
  (BV branch: `LegalLevel` with `k = 1`; Lichtman branch: Factorization.lean lemmas).
-/

namespace Goldbach1745928.V7.Weight

open Finset MeasureTheory Filter
open scoped Classical

/-- The draft data as a `MarkedTerm`, with the wall set chosen from `M.walls`. -/
noncomputable def MarkedData.toTerm {r : ℕ} (M : MarkedData r) : Transfer.MarkedTerm r :=
  ⟨M.D, M.z, M.T, M.walls.choose⟩

theorem profiles_sieveProfiles : Transfer.SieveProfiles profileUpper profileLower :=
  Sieve.sieveProfiles_vF_vf

theorem MarkedData.cap_lt {r : ℕ} (M : MarkedData r) {t : Fin r → ℝ} (ht : t ∈ M.D) :
    M.T t < 3 / 5 := by
  rcases M.legal t ht with h | h
  · linarith
  · exact h.1

theorem MarkedData.regular {r : ℕ} (M : MarkedData r) : M.toTerm.Regular M.h where
  h_pos := M.h_pos
  measurable := M.measurableSet_D
  frontier_null := M.frontier_null
  mem t ht := ⟨M.decreasing t ht, fun i => ⟨M.marks_ge t ht i, M.marks_le t ht i⟩⟩
  cutoff t ht := ⟨M.cutoff_ge t ht, M.cutoff_le t ht⟩
  cap_lt _ ht := M.cap_lt ht
  walls_closed := M.walls.choose_spec.1
  walls_null := M.walls.choose_spec.2.1
  z_cont := M.continuousOn_z.mono (Set.sdiff_subset.trans subset_closure)
  T_cont := M.walls.choose_spec.2.2.mono (Set.sdiff_subset_sdiff_left subset_closure)

theorem MarkedData.lowerHyp {r : ℕ} (M : MarkedData r) : M.toTerm.LowerHyp 1 :=
  ⟨Transfer.locallyLegal_of_near _ _ _ _ fun _ ht _ => capLegal_near M ht.1⟩

theorem MarkedData.upperHyp {r : ℕ} (M : MarkedData r) (hc : UpperDraftHyp M) :
    M.toTerm.UpperHyp 1 := by
  obtain ⟨c, hc0, Tfb, -, hct⟩ := hc
  have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
  set c' : ℝ := min (c / (16 * ((r : ℝ) + 2))) (1 / 100000) with hc'
  have hc'0 : 0 < c' := lt_min (by positivity) (by norm_num)
  have hc'1 : ((r : ℝ) + 2) * c' ≤ c / 16 := by
    calc ((r : ℝ) + 2) * c' ≤ ((r : ℝ) + 2) * (c / (16 * ((r : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hr2.le
      _ = c / 16 := by field_simp
  have hc'c : c' ≤ c / 16 := by nlinarith
  refine ⟨⟨c, hc0, fun t ht => (hct t ht).1⟩,
    Transfer.upperHypLegal_of_near _ _ fun _ ht => capLegal_near M ht.1,
    ⟨Tfb, c', hc'0, fun t ht => ⟨?_, fun t' ht' δ hδ hδc => ?_⟩⟩⟩
  · have h1 := (hct t ht).2.1
    have hz : 0 ≤ M.z t := M.h_pos.le.trans (M.cutoff_ge t ht)
    have : (1 + c') * M.z t ≤ (1 + c) * M.z t :=
      mul_le_mul_of_nonneg_right (by linarith) hz
    exact this.trans h1
  · have hz : 0 ≤ M.z t := M.h_pos.le.trans (M.cutoff_ge t ht)
    refine (legalLevel_of_uniformLegal (M.decreasing t ht) hz (M.cutoff_le t ht) hc0 hδ
      (hδc.trans hc'c) (hδc.trans (min_le_right _ _)) hc'0.le hc'1
      (fun i => (Transfer.coord_lt_of_mem_ball hc'0 (Metric.mem_ball.mpr ht') i).le)
      (hct t ht).2.2).anti_cutoff (show M.z t / 2 ≤ M.z t by linarith)

theorem prime_cover_lower {f : ℝ → ℝ} (hL : Transfer.MarkedTransferLower f) {r : ℕ}
    (m : Transfer.MarkedTerm r) (h : ℝ) (hreg : m.Regular h) (hlow : m.LowerHyp 1) :
    AsymptoticLower (markedNormalized r m.D m.z) (Transfer.markedDensity f m.D m.z m.T) :=
  cover_lower hL m h hreg hlow

theorem prime_cover_upper {F : ℝ → ℝ} (hU : Transfer.MarkedTransferUpper F) {r : ℕ}
    (m : Transfer.MarkedTerm r) (h : ℝ) (hreg : m.Regular h) (hup : m.UpperHyp 1) :
    AsymptoticUpper (markedNormalized r m.D m.z) (Transfer.markedDensity F m.D m.z m.T) :=
  cover_upper hU m h hreg hup

theorem markedTransferDraft_of_markedTransfer (hT : Transfer.MarkedTransfer) :
    MarkedTransferDraft := by
  intro r M
  obtain ⟨hU, hL⟩ := hT _ _ profiles_sieveProfiles
  exact ⟨prime_cover_lower hL M.toTerm M.h M.regular M.lowerHyp,
    fun hc => prime_cover_upper hU M.toTerm M.h M.regular (M.upperHyp hc)⟩

/-- V7 §5 target: the signed weight lower bound from the marked transfer. -/
theorem signedWeight_of_transfer (hT : Transfer.MarkedTransfer) :
    AsymptoticLower weightedNormalized refinedL :=
  signedWeight_of_transferDraft (markedTransferDraft_of_markedTransfer hT)

end Goldbach1745928.V7.Weight
