import Goldbach1745928.V7.Upper.BoxDefs
import Goldbach1745928.V7.Upper.BoxCover5
import Goldbach1745928.V7.Upper.BoxCover3

/-!
# V7 §4/§6: from admissible original boxes to closed exponent boxes

`productBoxUpper_of_primeBoxUpper`: an exponent box `[a, b]` is covered, up to
`o(H_N)` tuples, by a polylogarithmic family of admissible original boxes
(`Transfer.Box.Admissible`), whose total tuple mass is
`(simplexMass + o(1)) N / log N` (PNT for the last prime, Mertens for the others).
-/

open Finset MeasureTheory Set

namespace Goldbach1745928.V7.Upper

open Transfer

set_option maxHeartbeats 2000000 in
open BoxCover in
theorem productBoxUpper_of_primeBoxUpper {c : ℝ} (hc : 0 ≤ c) (h : PrimeBoxUpper c) :
    ProductBoxUpper c := by
  classical
  intro d hd a b ha ε hε
  have hk1 : 1 ≤ d + 1 := by omega
  have hk11 : d + 1 ≤ 11 := hd.2
  obtain ⟨α, hα, haα⟩ : ∃ α > 0, ∀ i, α ≤ a i :=
    ⟨Finset.univ.inf' Finset.univ_nonempty a,
      (Finset.lt_inf'_iff _).mpr fun i _ => ha i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  set m := simplexMass d (Icc a b) with hm
  have hm0 : 0 ≤ m := simplexMass_nonneg ha
  set δ0 : ℝ := min 1 (ε / (4 * (c + 1))) with hδ0
  have hδ0pos : 0 < δ0 := lt_min one_pos (by positivity)
  obtain ⟨ε0, hε0, hthick⟩ := simplexMass_thicken (b := b) ha hδ0pos
  set η : ℝ := min ε0 (min (α / 2) (min 1 (ε / (4 * (c + m + 4))))) with hηdef
  have hηpos : 0 < η := lt_min hε0 (lt_min (by linarith) (lt_min one_pos (by positivity)))
  have hηε0 : η ≤ ε0 := min_le_left _ _
  have hηα : η ≤ α / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηε : η ≤ ε / (4 * (c + m + 4)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmη : simplexMass d (Icc (fun i => a i - η) (fun i => b i + η)) ≤ m + δ0 :=
    hthick η hηpos hηε0
  have haη : ∀ i, 0 < a i - η := fun i => by linarith [haα i]
  obtain ⟨N1, hN1⟩ := tupleSet_upper (b := fun i => b i + η) haη hηpos
  set κ : ℝ := α / 2 with hκ
  have hκpos : 0 < κ := by positivity
  obtain ⟨N2, hN2⟩ := h κ ((d + 1 + 4 : ℕ) : ℝ) (d + 1) (by omega) hk11 hκpos (by positivity)
    ((((d + 1 + 4) + 2) * (d + 1) : ℕ) : ℝ) η hηpos
  have huF := universalFactor_pos
  obtain ⟨N3, hN3⟩ := eventually_facts (d + 1) hk1 hκpos hηpos
    (ε := ε / 4 * universalFactor) (by positivity)
  refine ⟨max N1 (max N2 N3), fun N hN he => ?_⟩
  have hNN1 : N1 ≤ N := (le_max_left _ _).trans hN
  have hNN2 : N2 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNN3 : N3 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨hN2', hL3, hkδ, hLη, hκN, hbad⟩ := hN3 N hNN3
  set L := Real.log N with hL
  set A : ℕ := d + 1 + 4 with hA
  set δN : ℝ := 1 / L ^ A with hδN
  have hLpos : 0 < L := by linarith
  have hδpos : 0 < δN := by positivity
  have hδ1 : δN ≤ 1 := by
    have : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast hk1
    nlinarith
  set r : ℝ := 1 + δN with hr
  have hr1 : 1 < r := by linarith
  have hr2 : r ≤ 2 := by linarith
  have hlogr : Real.log r / L ≤ η := by
    have h1 : Real.log r ≤ δN := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < r); linarith
    calc Real.log r / L ≤ 1 / L := div_le_div_of_nonneg_right (h1.trans hδ1) hLpos.le
      _ ≤ η := hLη
  set E := goodTuples (d + 1) (Icc a b) N with hE
  set Jg := (E.image (gidxv r)).filter fun J => (gbox r J).Admissible κ (A : ℝ) N with hJg
  set bs := Jg.toList.map (gbox r) with hbs
  have hEmem : ∀ ℓ ∈ E, (∀ i, ℓ i < N) ∧ (∀ i, (ℓ i).Prime) ∧ (∏ i, ℓ i) < N ∧
      (N - ∏ i, ℓ i).Prime ∧ exponentVector N ℓ ∈ Icc a b := fun ℓ hℓ => by
    simp only [hE, goodTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hℓ
    exact ⟨hℓ.1, hℓ.2⟩
  have hlen : (bs.length : ℝ) ≤ L ^ ((((A + 2) * (d + 1) : ℕ)) : ℝ) := by
    rw [hbs, List.length_map, Finset.length_toList]
    calc (Jg.card : ℝ) ≤ (E.image (gidxv r)).card := by
          exact_mod_cast Finset.card_filter_le _ _
      _ ≤ (L / Real.log r + 1) ^ (d + 1) := card_image_gidxv_le hr1 E fun ℓ hℓ i =>
          ⟨((hEmem ℓ hℓ).2.1 i).one_lt.le, ((hEmem ℓ hℓ).1 i).le⟩
      _ ≤ _ := boxes_count_le (d + 1) A hL3
  have hadm : ∀ bx ∈ bs, bx.Admissible κ (A : ℝ) N := by
    intro bx hbx
    rw [hbs, List.mem_map] at hbx
    obtain ⟨J, hJ, rfl⟩ := hbx
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hJ)).2
  have hP := hN2 N hNN2 he bs hlen hadm
  rw [hbs, List.map_map, List.map_map, Finset.sum_map_toList, Finset.sum_map_toList] at hP
  simp only [Function.comp_def] at hP
  set sF := singularFactor N with hsF
  have hsF : universalFactor ≤ sF := universalFactor_le_singularFactor N
  have hHdef : H N = sF * N / L ^ 2 := rfl
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hHpos : 0 < H N := H_pos hN2'
  -- the kept boxes lie in the thickened tuple set
  have hcard : ∑ J ∈ Jg, (gbox r J).card ≤
      ((tupleSet (d + 1) (fun i => a i - η) (fun i => b i + η) N).card : ℝ) := by
    refine sum_card_gbox_le hr1 hN2' hlogr Jg fun J hJ => ⟨?_, ?_⟩
    · obtain ⟨hJi, -⟩ := Finset.mem_filter.mp hJ
      obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hJi
      exact ⟨ℓ, (hEmem ℓ hℓ).2.1, (hEmem ℓ hℓ).2.2.2.2, rfl⟩
    · obtain ⟨-, -, P, -, -, hlt⟩ := (Finset.mem_filter.mp hJ).2
      exact hlt
  have hT := hN1 N hNN1
  have hmain : ∑ J ∈ Jg, primeCount N (gbox r J) ≤
      (c + η) * (simplexMass d (Icc (fun i => a i - η) (fun i => b i + η)) + η) * H N + η * H N := by
    refine hP.trans ((add_le_add_iff_right _).mpr ?_)
    have e : ∑ J ∈ Jg, (c + η) * sF * (gbox r J).card / L =
        (c + η) * sF / L * ∑ J ∈ Jg, (gbox r J).card := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ => by ring
    rw [e]
    have hcoef : 0 ≤ (c + η) * sF / L := by
      have := huF.trans_le hsF; positivity
    calc (c + η) * sF / L * ∑ J ∈ Jg, (gbox r J).card
        ≤ (c + η) * sF / L * ((simplexMass d (Icc (fun i => a i - η) (fun i => b i + η)) + η) *
            N / L) := mul_le_mul_of_nonneg_left (hcard.trans hT) hcoef
      _ = _ := by rw [hHdef]; field_simp
  -- the exceptional tuples
  set bad1 := E.filter fun ℓ => (∏ i, (ℓ i : ℝ)) < 2 ^ (d + 1) * (N : ℝ) / L ^ ((A : ℕ) : ℝ)
    with hbad1
  set bad2 := E.filter fun ℓ => (N : ℝ) < r ^ (d + 1) * ∏ i, (ℓ i : ℝ) with hbad2
  set good := E.filter fun ℓ =>
    ¬ (∏ i, (ℓ i : ℝ)) < 2 ^ (d + 1) * (N : ℝ) / L ^ ((A : ℕ) : ℝ) ∧
      ¬ (N : ℝ) < r ^ (d + 1) * ∏ i, (ℓ i : ℝ) with hgood
  have hEsplit : (E.card : ℝ) ≤ good.card + bad1.card + bad2.card := by
    have hsub : E ⊆ good ∪ bad1 ∪ bad2 := by
      intro ℓ hℓ
      by_cases h1 : (∏ i, (ℓ i : ℝ)) < 2 ^ (d + 1) * (N : ℝ) / L ^ ((A : ℕ) : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hℓ, h1⟩))
      by_cases h2 : (N : ℝ) < r ^ (d + 1) * ∏ i, (ℓ i : ℝ)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hℓ, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hℓ, h1, h2⟩))
    have := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (add_le_add_left (Finset.card_union_le _ _) _))
    exact_mod_cast this
  have hgoodle : (good.card : ℝ) ≤ ∑ J ∈ Jg, primeCount N (gbox r J) := by
    have hsub : good ⊆ Jg.biUnion fun J =>
        (gbox r J).tuples.filter fun p => (N - ∏ j, p j).Prime := by
      intro ℓ hℓ
      obtain ⟨hℓE, h1, h2⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨hlt, hpr, -, hNp, hexp⟩ := hEmem ℓ hℓE
      have hκℓ : ∀ i, 2 * (N : ℝ) ^ κ ≤ ℓ i := fun i => by
        have h3 : (N : ℝ) ^ (2 * κ) ≤ ℓ i :=
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
            (by rw [hκ]; linarith [haα i] : 2 * κ ≤ a i)).trans
            (rpow_le_of_le_exponent hN2' (hpr i).one_lt.le (hexp.1 i))
        linarith
      refine Finset.mem_biUnion.mpr ⟨gidxv r ℓ, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ hℓE, ?_⟩, Finset.mem_filter.mpr
          ⟨(mem_gbox_tuples hr1).mpr ⟨hpr, rfl⟩, hNp⟩⟩
      exact gbox_admissible hk1 hk11 hr1 hr2 hpr hκℓ (not_lt.mp h1) (not_lt.mp h2)
    calc (good.card : ℝ) ≤ ((Jg.biUnion fun J =>
          (gbox r J).tuples.filter fun p => (N - ∏ j, p j).Prime).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ J ∈ Jg, (((gbox r J).tuples.filter fun p => (N - ∏ j, p j).Prime).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = _ := Finset.sum_congr rfl fun J _ => by
          rw [primeCount, Finset.sum_boole]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow0 : 0 ≤ (L / Real.log 2) ^ (d + 1) := by positivity
  have hprodcast : ∀ ℓ : Fin (d + 1) → ℕ, ((∏ i, ℓ i : ℕ) : ℝ) = ∏ i, (ℓ i : ℝ) := fun ℓ => by
    push_cast; rfl
  have hLA : L ^ ((A : ℕ) : ℝ) = L ^ A := Real.rpow_natCast L A
  have hb1 : (bad1.card : ℝ) ≤ (2 ^ (d + 1) * N / L ^ A + 1) * (L / Real.log 2) ^ (d + 1) := by
    refine (card_le_of_prod_mem N bad1 ((range N).filter fun n : ℕ =>
        (n : ℝ) < 2 ^ (d + 1) * N / L ^ A) (fun ℓ hℓ => ?_)
        (fun n hn => (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le)).trans ?_
    · obtain ⟨hℓE, h1⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨-, hpr, hlt, -, -⟩ := hEmem ℓ hℓE
      refine ⟨hpr, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩⟩
      rw [hprodcast, ← hLA]; exact h1
    · exact mul_le_mul_of_nonneg_right (card_filter_lt_le N (by positivity)) hpow0
  have hb2 : (bad2.card : ℝ) ≤ ((d + 1 : ℕ) * δN * N + 1) * (L / Real.log 2) ^ (d + 1) := by
    refine (card_le_of_prod_mem N bad2 ((range N).filter fun n : ℕ =>
        (N : ℝ) < (1 + δN) ^ (d + 1) * (n : ℝ)) (fun ℓ hℓ => ?_)
        (fun n hn => (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le)).trans ?_
    · obtain ⟨hℓE, h2⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨-, hpr, hlt, -, -⟩ := hEmem ℓ hℓE
      refine ⟨hpr, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩⟩
      rw [hprodcast]; exact h2
    · exact mul_le_mul_of_nonneg_right (card_filter_gt_le N (d + 1) hδpos.le hkδ) hpow0
  have hbadH : (bad1.card : ℝ) + bad2.card ≤ ε / 4 * H N := by
    have e : (2 ^ (d + 1) * N / L ^ A + 1) * (L / Real.log 2) ^ (d + 1) +
        ((d + 1 : ℕ) * δN * N + 1) * (L / Real.log 2) ^ (d + 1) =
        ((2 ^ (d + 1) + ((d + 1 : ℕ) : ℝ)) * N / L ^ A + 2) * (L / Real.log 2) ^ (d + 1) := by
      rw [hδN]; ring
    have h4 : ε / 4 * universalFactor * (N / L ^ 2) ≤ ε / 4 * H N := by
      rw [hHdef]
      have : universalFactor * (N / L ^ 2) ≤ sF * N / L ^ 2 := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hsF (by positivity)
      calc ε / 4 * universalFactor * (N / L ^ 2) = ε / 4 * (universalFactor * (N / L ^ 2)) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hcardP : ((productTuples (d + 1) (Icc a b) N).card : ℝ) ≤ E.card := by
    exact_mod_cast card_productTuples_le_goodTuples (d + 1) (Icc a b) N
  set mη := simplexMass d (Icc (fun i => a i - η) (fun i => b i + η)) with hmηdef
  have htot : ((productTuples (d + 1) (Icc a b) N).card : ℝ) ≤
      ((c + η) * (mη + η) + η + ε / 4) * H N := by
    have e : ((c + η) * (mη + η) + η + ε / 4) * H N =
        (c + η) * (mη + η) * H N + η * H N + ε / 4 * H N := by ring
    rw [e]
    linarith only [hcardP, hEsplit, hgoodle, hmain, hbadH]
  have hfin : (c + η) * (mη + η) + η + ε / 4 ≤ c * m + ε := by
    have h5 : c * δ0 ≤ ε / 4 := by
      have : δ0 ≤ ε / (4 * (c + 1)) := min_le_right _ _
      calc c * δ0 ≤ c * (ε / (4 * (c + 1))) := mul_le_mul_of_nonneg_left this hc
        _ ≤ ε / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h6 : η * (c + m + 4) ≤ ε / 4 := by
      rw [le_div_iff₀ (by positivity)] at hηε; linarith
    have hδ01 : δ0 ≤ 1 := min_le_left _ _
    have h7 : (c + η) * (mη + η) ≤ (c + η) * (m + δ0 + η) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  show (productTuples (d + 1) (Icc a b) N).card / H N ≤ c * m + ε
  rw [div_le_iff₀ hHpos]
  exact htot.trans (mul_le_mul_of_nonneg_right hfin hHpos.le)

end Goldbach1745928.V7.Upper
