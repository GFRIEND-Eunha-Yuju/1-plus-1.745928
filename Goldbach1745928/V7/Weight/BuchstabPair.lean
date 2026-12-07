import Goldbach1745928.V7.Weight.BuchstabPairData

/-!
# `S₈`, `S₉` lower bounds with the third-upper gain (V7 §5, `pair_gain.py`; eunha2)

On the positive region `P δ = {t₀ + t₁ + 2α + δ < pairCap t}` the pair count is expanded
from `α` to `h`:
`S(𝒜_{p₁p₂}, N^α) = S(𝒜_{p₁p₂}, N^h) − Σ_{p₃ ∈ [N^h, N^α)} S(𝒜_{p₁p₂p₃}, p₃)`;
lower for the first term (cap `pairCap`), upper for the third children with the improved cap
`pairCap3 = max(pairCap(t₀,t₁), level3(t₀,t₁,t₂))`. Off `P δ` the direct lower at `α` is kept.
-/

namespace Goldbach1745928.V7.Weight

open Finset MeasureTheory
open scoped Classical

/-- Exact identity of the pair tree. -/
theorem pairTree_eq {N : ℕ} (hN : 2 ≤ N) (a b c d δ : ℝ) (hc : α3 ≤ c) :
    markedNormalized 2 (pairDomain a b c d) (constCut α3) N =
      markedNormalized 2 (pairDomain a b c d ∩ pairPos δ) (constCut hRoot) N
        - markedNormalized 3 (pairD3 a b c d δ) lastCut N
        + markedNormalized 2 (pairDomain a b c d \ pairPos δ) (constCut α3) N := by
  have e1 := markedNormalized_split N 2 (pairDomain a b c d) (pairPos δ) (constCut α3)
  have e2 := markedNormalized_buchstab hN (pairDomain a b c d ∩ pairPos δ) (constCut α3) hRoot
    (fun _ _ => by simp only [constCut]; norm_num [hRoot, α3])
    (fun t ht i => by
      have h1 : c ≤ t 1 := ht.1.2.2.1
      have h10 : t 1 < t 0 := ht.1.2.2.2.2
      simp only [constCut]
      fin_cases i
      · show α3 ≤ t 0; linarith
      · show α3 ≤ t 1; linarith)
  unfold pairD3
  linarith

/-- Density lower bound of the pair tree. -/
noncomputable def pairTreeDensity (a b c d δ : ℝ) : ℝ :=
  lowerDensity (pairDomain a b c d ∩ pairPos δ) (constCut hRoot) pairCap
    - upperDensity (pairD3 a b c d δ) lastCut pairCap3
    + lowerDensity (pairDomain a b c d \ pairPos δ) (constCut α3) pairCap

/-- Data for the three applications; `hcase` as in `pairData` (S₈: `A × A`, S₉: `B × A`). -/
theorem pairTreeData_exists (a b c d : ℝ) (hc : α3 ≤ c) (hb : b ≤ 25 / 128)
    (hd : d ≤ 31 / 200) :
    (∃ M : MarkedData 2, M.D = pairDomain a b c d ∩ pairPos δPair ∧ M.z = constCut hRoot ∧
      M.T = pairCap) ∧
    (∃ M : MarkedData 3, M.D = pairD3 a b c d δPair ∧ M.z = lastCut ∧ M.T = pairCap3 ∧
      UpperDraftHyp M) ∧
    (∃ M : MarkedData 2, M.D = pairDomain a b c d \ pairPos δPair ∧ M.z = constCut α3 ∧
      M.T = pairCap) :=
  ⟨pairData1_exists a b c d hc hb hd, pairData3_exists a b c d hc hb hd,
    pairData2_exists a b c d hc hb hd⟩

theorem pairTree_transfer (hT : MarkedTransferDraft) (a b c d : ℝ) (hc : α3 ≤ c)
    (hb : b ≤ 25 / 128) (hd : d ≤ 31 / 200) :
    AsymptoticLower (markedNormalized 2 (pairDomain a b c d) (constCut α3))
      (pairTreeDensity a b c d δPair) := by
  obtain ⟨⟨M1, hD1, hz1, hT1⟩, ⟨M3, hD3, hz3, hT3, hm3⟩, ⟨M2, hD2, hz2, hT2⟩⟩ :=
    pairTreeData_exists a b c d hc hb hd
  have k1 := (hT 2 M1).1
  have k3 := (hT 3 M3).2 hm3
  have k2 := (hT 2 M2).1
  rw [hD1, hz1, hT1] at k1
  rw [hD3, hz3, hT3] at k3
  rw [hD2, hz2, hT2] at k2
  intro ε hε
  obtain ⟨n1, l1⟩ := k1 (ε / 3) (by positivity)
  obtain ⟨n3, l3⟩ := k3 (ε / 3) (by positivity)
  obtain ⟨n2, l2⟩ := k2 (ε / 3) (by positivity)
  refine ⟨max (max n1 n2) (max n3 2), fun N hN he => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  show pairTreeDensity a b c d δPair - ε ≤ _
  rw [pairTree_eq hN.2.2 a b c d δPair hc]
  unfold pairTreeDensity
  linarith [l1 N hN.1.1 he, l3 N hN.2.1 he, l2 N hN.1.2 he]

/-- `S₈` from its tree certificate (proved in `BuchstabPairFinal`). -/
theorem s8_lower_of_cert (cert_s8_tree : transcriptEndpoints.s8 ≤
    pairTreeDensity (9 / 100) (31 / 200) (9 / 100) (31 / 200) δPair) (hT : MarkedTransferDraft) :
    AsymptoticLower (sieveNormalizedMark 7) transcriptEndpoints.s8 := by
  refine asymptoticLower_mono_const (fun ε hε => ?_) cert_s8_tree
  obtain ⟨n, hn⟩ := pairTree_transfer hT (9 / 100) (31 / 200) (9 / 100) (31 / 200)
    (by norm_num [α3]) (by norm_num)
    (by norm_num) ε hε
  refine ⟨max n 2, fun N hN he => ?_⟩
  show _ - ε ≤ sieveNormalizedMark 7 N
  rw [sieveNormalizedMark_pairSame (le_of_max_le_right hN) he 7 (9 / 100) (31 / 200)
    (by norm_num) (fun _ => rfl)]
  exact hn N (le_of_max_le_left hN) he

/-- `S₉` from its tree certificate (proved in `BuchstabPairFinal`). -/
theorem s9_lower_of_cert (cert_s9_tree : transcriptEndpoints.s9 ≤
    pairTreeDensity (31 / 200) (25 / 128) (9 / 100) (31 / 200) δPair) (hT : MarkedTransferDraft) :
    AsymptoticLower (sieveNormalizedMark 8) transcriptEndpoints.s9 := by
  refine asymptoticLower_mono_const (fun ε hε => ?_) cert_s9_tree
  obtain ⟨n, hn⟩ := pairTree_transfer hT (31 / 200) (25 / 128) (9 / 100) (31 / 200)
    (by norm_num [α3]) (by norm_num)
    (by norm_num) ε hε
  refine ⟨max n 2, fun N hN he => ?_⟩
  show _ - ε ≤ sieveNormalizedMark 8 N
  rw [sieveNormalizedMark_pairProduct (le_of_max_le_right hN) he 8 (31 / 200) (25 / 128)
    (9 / 100) (31 / 200) (by norm_num) (by norm_num) (fun _ => rfl)]
  exact hn N (le_of_max_le_left hN) he

end Goldbach1745928.V7.Weight
