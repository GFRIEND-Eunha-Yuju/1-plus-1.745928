import Goldbach1745928.V7.Weight.BuchstabPGFinal
import Goldbach1745928.V7.Weight.BuchstabPGS8Sum
import Goldbach1745928.V7.Weight.BuchstabPGS9Sum
import Goldbach1745928.V7.Weight.BuchstabRootFinal

/-!
# `cert_s8_tree`, `cert_s9_tree` and the `S₈`, `S₉` lower bounds (eunha2)

`pairTreeDensity = L(pairDomain, α, pairCap) + pairGain` (`pairTreeDensity_eq`); the component
by `BuchstabPairCompCert`, the gain by the strip certificates `BuchstabPG{S8,S9}C*` summed in
`BuchstabPG{S8,S9}Sum` and integrated by `BuchstabPGChain`.
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set Finset

theorem pg_gain_cert {dm : ZDom} {G : PGGrid} {rows : ℕ → List (ℕ × ℕ)} {T : ℚ}
    (hT : T ≤ ∑ i ∈ Finset.range G.NX, pgStrip dm G i (rows i))
    (hlen : ∀ i, (rows i).length ≤ G.NY)
    (hc : α3 ≤ (zdR dm).2.2.1) (ha : 0 ≤ (zdR dm).1)
    (hab : (zdR dm).1 ≤ (zdR dm).2.1) (hcd : (zdR dm).2.2.1 ≤ (zdR dm).2.2.2)
    (hb : (zdR dm).2.1 ≤ 1) (hd : (zdR dm).2.2.2 ≤ 1)
    (hX0 : pgXr G 0 = (zdR dm).1) (hX1 : (zdR dm).2.1 ≤ pgXr G G.NX)
    (hY0 : (zdR dm).2.2.1 ≤ pgYr G 0) (hY1 : pgYr G G.NY ≤ (zdR dm).2.2.2)
    (hU0 : hRoot ≤ pgUr G 0) (hU1 : pgUr G G.NU ≤ α3) :
    4 * (T : ℝ) ≤ pairGain (zdR dm).1 (zdR dm).2.1 (zdR dm).2.2.1 (zdR dm).2.2.2 δPair := by
  have hc0 : 0 < (zdR dm).2.2.1 := lt_of_lt_of_le (by norm_num [α3]) hc
  have h1 := pg_strips_le hc0 G rows hlen
  have h2 := pg_gain_ge hc ha hab hcd hb hd hX1 hY0 (pgYr_mono G (Nat.zero_le _)) hY1 hU0
    (pgUr_mono G (Nat.zero_le _)) hU1
  rw [hX0] at h1
  have h3 : (T : ℝ) ≤ ((∑ i ∈ Finset.range G.NX, pgStrip dm G i (rows i) : ℚ) : ℝ) := by
    exact_mod_cast hT
  linarith

theorem zdR_S8 : zdR pgS8D = (9 / 100, 31 / 200, 9 / 100, 31 / 200) := by
  simp only [zdR, pgS8D]; norm_num

theorem zdR_S9 : zdR pgS9D = (31 / 200, 25 / 128, 9 / 100, 31 / 200) := by
  simp only [zdR, pgS9D]; norm_num

theorem pg_gain_S8 : 4 * (pgS8Total : ℝ) ≤
    pairGain (9 / 100) (31 / 200) (9 / 100) (31 / 200) δPair := by
  have h := pg_gain_cert (dm := pgS8D) (G := pgS8G) pgS8Sum pgS8Rows_len
    (by rw [zdR_S8]; norm_num [α3]) (by rw [zdR_S8]; norm_num) (by rw [zdR_S8]; norm_num)
    (by rw [zdR_S8]; norm_num) (by rw [zdR_S8]; norm_num) (by rw [zdR_S8]; norm_num)
    (by rw [zdR_S8]; norm_num [pgXr, pgS8G]) (by rw [zdR_S8]; norm_num [pgXr, pgS8G])
    (by rw [zdR_S8]; norm_num [pgYr, pgS8G]) (by rw [zdR_S8]; norm_num [pgYr, pgS8G])
    (by norm_num [pgUr, pgS8G, hRoot]) (by norm_num [pgUr, pgS8G, α3])
  simpa only [zdR_S8] using h

theorem pg_gain_S9 : 4 * (pgS9Total : ℝ) ≤
    pairGain (31 / 200) (25 / 128) (9 / 100) (31 / 200) δPair := by
  have h := pg_gain_cert (dm := pgS9D) (G := pgS9G) pgS9Sum pgS9Rows_len
    (by rw [zdR_S9]; norm_num [α3]) (by rw [zdR_S9]; norm_num) (by rw [zdR_S9]; norm_num)
    (by rw [zdR_S9]; norm_num) (by rw [zdR_S9]; norm_num) (by rw [zdR_S9]; norm_num)
    (by rw [zdR_S9]; norm_num [pgXr, pgS9G]) (by rw [zdR_S9]; norm_num [pgXr, pgS9G])
    (by rw [zdR_S9]; norm_num [pgYr, pgS9G]) (by rw [zdR_S9]; norm_num [pgYr, pgS9G])
    (by norm_num [pgUr, pgS9G, hRoot]) (by norm_num [pgUr, pgS9G, α3])
  simpa only [zdR_S9] using h

theorem cert_s8_tree_proved : transcriptEndpoints.s8 ≤
    pairTreeDensity (9 / 100) (31 / 200) (9 / 100) (31 / 200) δPair := by
  rw [pairTreeDensity_eq (by norm_num [α3]) (by unfold δPair; positivity)]
  have hL := s8_comp
  have hG := pg_gain_S8
  have hs : transcriptEndpoints.s8 ≤
      ((pcS8ATarget + pcS8BTarget + pcS8CTarget : ℚ) : ℝ) + 4 * (pgS8Total : ℝ) := by
    simp only [transcriptEndpoints, pcS8ATarget, pcS8BTarget, pcS8CTarget, pgS8Total]
    push_cast; norm_num
  linarith

theorem cert_s9_tree_proved : transcriptEndpoints.s9 ≤
    pairTreeDensity (31 / 200) (25 / 128) (9 / 100) (31 / 200) δPair := by
  rw [pairTreeDensity_eq (by norm_num [α3]) (by unfold δPair; positivity)]
  have hL := pcS9
  have hG := pg_gain_S9
  have hs : transcriptEndpoints.s9 ≤ (pcS9Target : ℝ) + 4 * (pgS9Total : ℝ) := by
    simp only [transcriptEndpoints, pcS9Target, pgS9Total]
    push_cast; norm_num
  linarith

theorem s8_lower_proved (hT : MarkedTransferDraft) :
    AsymptoticLower (sieveNormalizedMark 7) transcriptEndpoints.s8 :=
  s8_lower_of_cert cert_s8_tree_proved hT

theorem s9_lower_proved (hT : MarkedTransferDraft) :
    AsymptoticLower (sieveNormalizedMark 8) transcriptEndpoints.s9 :=
  s9_lower_of_cert cert_s9_tree_proved hT

end Goldbach1745928.V7.Weight
