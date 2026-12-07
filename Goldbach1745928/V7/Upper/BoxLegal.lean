import Goldbach1745928.V7.Upper.BoxDefs
import Goldbach1745928.V7.Transfer.LocalLegal

/-!
# V7 §4: pointwise legality of the caps `.49`, `v(t₁)`, `T₃` and the cell caps

All statements are pointwise with an explicit margin `δ` depending only on the
level deficit `λ`, so they give both local legality and uniform fallbacks, on
boxes of every rank `k` (no Bombieri–Vinogradov branch is used).
-/

open Finset

namespace Goldbach1745928.V7.Upper

open Transfer ModulusFactorization

theorem vCap_eq_oneCap (t : ℝ) : vCap t = oneCap 1 t := by
  unfold vCap oneCap theta
  rw [min_assoc]; congr 2 <;> ring

theorem vCap_le (t : ℝ) : vCap t ≤ 3 / 5 := by
  unfold vCap
  by_cases ht : t ≤ 1 / 5
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
  · exact (min_le_right _ _).trans (by linarith)

theorem half_le_vCap {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ ρU) : 1 / 2 ≤ vCap t := by
  unfold vCap ρU at *
  simp only [le_min_iff]; refine ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem vCap_sub_three {t : ℝ} (h1 : t ≤ ρU) : 5 / 2 * (ρU - t) ≤ vCap t - 3 * t := by
  unfold vCap ρU at *
  have : 5 / 2 * (19 / 96 - t) + 3 * t ≤ min (min ((1 + t) / 2) ((32 - 34 * t) / 39))
      (57 / 64 - 3 * t / 2) := by
    simp only [le_min_iff]; refine ⟨⟨by linarith, by linarith⟩, by linarith⟩
  linarith

theorem psiCap_le {A B : ℝ} (hA : 0 ≤ A) : psiCap A B ≤ A := by
  unfold psiCap; split_ifs <;> linarith

theorem wCap_le (x y z : ℝ) (hz : 0 ≤ z) : wCap x y z ≤ 3 / 5 := by
  unfold wCap psiCap; split_ifs
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
  · norm_num

theorem psi_vCap_le (s B : ℝ) : psiCap (vCap s) B ≤ 3 / 5 := by
  unfold psiCap; split_ifs
  · exact vCap_le s
  · norm_num

theorem VCap_le {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : VCap x y z ≤ 3 / 5 := by
  unfold VCap
  simp only [max_le_iff]
  exact ⟨⟨⟨vCap_le _, vCap_le _⟩, vCap_le _, vCap_le _⟩, ⟨wCap_le _ _ _ hz, wCap_le _ _ _ hy⟩,
    psi_vCap_le _ _, psi_vCap_le _ _⟩

theorem vCap_le_VCap (x y z : ℝ) : vCap x ≤ VCap x y z := by
  unfold VCap
  exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem T3Cap_le {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : T3Cap x y z ≤ 3 / 5 := by
  unfold T3Cap; split_ifs
  · exact VCap_le hy hz
  · exact vCap_le x

theorem vCap_le_T3Cap (x y z : ℝ) : vCap x ≤ T3Cap x y z := by
  unfold T3Cap; split_ifs
  · exact vCap_le_VCap x y z
  · exact le_rfl

/-! ## Pointwise legality -/

/-- The margin used for a level deficit `λ`. -/
noncomputable def δof (lam : ℝ) : ℝ := min (lam / 16) (1 / 100000)

theorem δof_pos {lam : ℝ} (h : 0 < lam) : 0 < δof lam := lt_min (by linarith) (by norm_num)
theorem δof_le {lam : ℝ} : δof lam ≤ lam / 16 := min_le_left _ _
theorem δof_le' {lam : ℝ} : δof lam ≤ 1 / 100000 := min_le_right _ _

/-- Legal for every margin `0 < δ ≤ d` (`Factorable δ` is not monotone in `δ`). -/
def LegalUpTo (d : ℝ) (k : ℕ) (upper : Bool) (L : ℝ) (t : List ℝ) (z : ℝ) : Prop :=
  ∀ δ, 0 < δ → δ ≤ d → LegalLevel δ k upper L t z

theorem LegalUpTo.mono {d L L' z : ℝ} {k : ℕ} {upper : Bool} {t : List ℝ}
    (hL : L' ≤ L) (h : LegalUpTo d k upper L t z) : LegalUpTo d k upper L' t z :=
  fun δ h0 h1 => (h δ h0 h1).mono hL

theorem oneCap_ge {δ s : ℝ} (hδ : 0 ≤ δ) : vCap s - δ ≤ oneCap (1 + δ) s := by
  have := oneCap_perturb (s := s) (s' := s) hδ
  rw [vCap_eq_oneCap]; simpa using this

/-- Subset branch: `T₀ ≤ v(Σ chosen)`. -/
theorem legal_selected {k : ℕ} {upper : Bool} {T₀ lam z : ℝ} {t chosen restM : List ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 100) (hT1 : 1 / 2 ≤ T₀) (hT2 : T₀ ≤ 3 / 5)
    (hperm : t.Perm (chosen ++ restM)) (hcap : T₀ ≤ vCap chosen.sum)
    (hsq : SquareTests id (T₀ - lam) t) (hcomp : SquareTests id (T₀ - lam - chosen.sum) restM) :
    LegalUpTo (δof lam) k upper (T₀ - lam) t z := by
  intro δ hδ hδle
  have h1 : δ ≤ lam / 16 := hδle.trans δof_le
  refine legalLevel_of_selected hδ (hδle.trans δof_le') (by linarith) (by linarith) hperm ?_ hsq hcomp
  rw [criticalInterval_iff_cap]
  have := oneCap_ge (s := chosen.sum) hδ.le
  linarith

/-- The unmarked root at level `.49`. -/
theorem legal_root {k : ℕ} {upper : Bool} {lam z : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 100) :
    LegalUpTo (δof lam) k upper (49 / 100 - lam) [] z := by
  intro δ hδ hδle
  have h1 : δ ≤ lam / 16 := hδle.trans δof_le
  refine legalLevel_of_selected (chosen := []) (restM := []) hδ (hδle.trans δof_le') (by linarith)
    (by linarith) (List.Perm.refl _) ?_ trivial trivial
  rw [criticalInterval_iff_cap]
  have := oneCap_ge (s := 0) hδ.le
  have h0 : vCap 0 = 1 / 2 := by norm_num [vCap]
  simp only [List.sum_nil]
  linarith

/-- The one-variable cap `v(t₁)`. -/
theorem legal_vCap {k : ℕ} {upper : Bool} {x lam z : ℝ} {ts : List ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ ρU) (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 100)
    (hsq : SquareTests id (vCap x - lam) (x :: ts)) :
    LegalUpTo (δof lam) k upper (vCap x - lam) (x :: ts) z := by
  refine legal_selected (chosen := [x]) (restM := ts) hlam hlam1 (half_le_vCap hx0 hx)
    (vCap_le x) (List.Perm.refl _) (by simp) hsq ?_
  have := hsq.2
  simpa using this

theorem max_cases4 {a b c d : ℝ} :
    max (max a b) (max c d) = a ∨ max (max a b) (max c d) = b ∨
      max (max a b) (max c d) = c ∨ max (max a b) (max c d) = d := by
  rcases max_choice (max a b) (max c d) with h | h <;> rw [h]
  · rcases max_choice a b with h' | h' <;> simp [h']
  · rcases max_choice c d with h' | h' <;> simp [h']

/-- Hypotheses on three leading marks `x > y > z` used for the cap `T₃`. -/
structure T3Data (x y z lam : ℝ) : Prop where
  z_pos : 0 < z
  zy : z < y
  yx : y < x
  three : 3 * x + lam ≤ vCap x
  lam_pos : 0 < lam
  lam_le : lam ≤ 1 / 100
  lam_z : 2 * lam ≤ z
  gap13 : x + 2 * y + z ≤ vCap (x + z) → x + 2 * y + z + lam ≤ vCap (x + z)
  gap23 : 2 * x + y + z ≤ vCap (y + z) → 2 * x + y + z + lam ≤ vCap (y + z)

theorem T3Data.x_le {x y z lam : ℝ} (d : T3Data x y z lam) : x ≤ ρU := by
  have h := d.three
  have : vCap x ≤ 57 / 64 - 3 * x / 2 := min_le_right _ _
  unfold ρU; linarith [d.lam_pos]

/-- Pointwise legality of `T₃ - λ` for marks `x :: y :: z :: ts`. -/
theorem legal_T3 {k : ℕ} {upper : Bool} {x y z lam zc : ℝ} {ts : List ℝ}
    (d : T3Data x y z lam) (hzc0 : 0 ≤ zc) (hzc : zc ≤ z) (hts : ∀ q ∈ ts, q ≤ z)
    (hsq : SquareTests id (T3Cap x y z - lam) (x :: y :: z :: ts)) :
    LegalUpTo (δof lam) k upper (T3Cap x y z - lam) (x :: y :: z :: ts) zc := by
  intro δ hδ0 hδle
  have hxρ := d.x_le
  obtain ⟨hz, hzy, hyx, h3, hlam, hlam1, hlamz, hg13, hg23⟩ := d
  set T := T3Cap x y z with hTdef
  have hvT : vCap x ≤ T := vCap_le_T3Cap x y z
  have hT1 : 1 / 2 ≤ T := (half_le_vCap (by linarith) hxρ).trans hvT
  have hT2 : T ≤ 3 / 5 := T3Cap_le (by linarith) hz.le
  have hδ := hδ0
  have hδ1 : δ ≤ lam / 16 := hδle.trans δof_le
  have hδ2 : δ ≤ 1 / 100000 := hδle.trans δof_le'
  have hθ : theta = 7 / 32 := rfl
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hsq
  simp only [id] at hs1 hs2 hs3
  -- subset branch helper
  have hsub : ∀ (chosen restM : List ℝ), (x :: y :: z :: ts).Perm (chosen ++ restM) →
      T ≤ vCap chosen.sum → SquareTests id (T - lam - chosen.sum) restM →
      LegalLevel δ k upper (T - lam) (x :: y :: z :: ts) zc :=
    fun chosen restM hp hc hcomp =>
      legal_selected hlam hlam1 hT1 hT2 hp hc ⟨hs1, hs2, hs3, hs4⟩ hcomp δ hδ0 hδle
  have hx : T = vCap x → LegalLevel δ k upper (T - lam) (x :: y :: z :: ts) zc :=
    fun hT => hsub [x] (y :: z :: ts) (List.Perm.refl _) (by simp [hT])
      ⟨by simp only [List.sum_cons, List.sum_nil, id]; linarith,
        by simp only [List.sum_cons, List.sum_nil, id]; linarith,
        squareTests_mono id (by simp only [id, List.sum_cons, List.sum_nil]; linarith) hs4⟩
  by_cases hμ : x ≤ μU
  swap
  · exact hx (by rw [hTdef]; unfold T3Cap; rw [if_neg hμ])
  have hTV : T = VCap x y z := by rw [hTdef]; unfold T3Cap; rw [if_pos hμ]
  unfold VCap at hTV
  rcases max_choice (max (max (vCap x) (vCap y)) (max (vCap (x + y)) (vCap (x + y + z))))
    (max (max (wCap x y z) (wCap x z y))
      (max (psiCap (vCap (x + z)) (x + 2 * y + z)) (psiCap (vCap (y + z)) (2 * x + y + z))))
    with hm | hm <;> rw [hm] at hTV
  · rcases max_cases4 with h | h | h | h <;> rw [h] at hTV
    · exact hx hTV
    · refine hsub [y] (x :: z :: ts) (List.Perm.swap y x _) (by simp [hTV]) ?_
      exact ⟨by simp only [List.sum_cons, List.sum_nil, id]; linarith,
        by simp only [List.sum_cons, List.sum_nil, id]; linarith,
        squareTests_mono id (by simp only [id, List.sum_cons, List.sum_nil]; linarith) hs4⟩
    · refine hsub [x, y] (z :: ts) (List.Perm.refl _) (by simp [hTV]) ?_
      exact ⟨by simp only [List.sum_cons, List.sum_nil, id]; linarith,
        squareTests_mono id (by simp only [id, List.sum_cons, List.sum_nil]; linarith) hs4⟩
    · refine hsub [x, y, z] ts (List.Perm.refl _) (by simp [hTV, add_assoc]) ?_
      exact squareTests_mono id (by simp only [id, List.sum_cons, List.sum_nil]; linarith) hs4
  · rcases max_cases4 with h | h | h | h <;> rw [h] at hTV
    · -- w(x, y, z)
      unfold wCap psiCap at hTV
      split_ifs at hTV with ha
      swap
      · linarith
      have hm1 := min_le_left (min ((66 - 34 * z) / 107) (153 / 256 - 3 * z / 8)) (1 - 2 * y)
      have hm2 := min_le_right (min ((66 - 34 * z) / 107) (153 / 256 - 3 * z / 8)) (1 - 2 * y)
      have hm3 := min_le_left ((66 - 34 * z) / 107) (153 / 256 - 3 * z / 8)
      have hm4 := min_le_right ((66 - 34 * z) / 107) (153 / 256 - 3 * z / 8)
      refine legalLevel_of_threeMin (y := y) (z₃ := z) hδ hδ2 (by linarith) (by linarith)
        (by linarith) ?_ (by linarith) hz.le (by linarith) ?_ ?_ ?_ (by linarith) hzc
        ⟨hs1, hs2, hs3, hs4⟩
      · rw [hθ]; nlinarith
      · rw [hθ]; nlinarith
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | rfl | hq
        · exact le_rfl
        · linarith
        · linarith [hts q hq]
      · intro q hq
        simp only [List.tail_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact le_rfl
        · exact hts q hq
    · -- w(x, z, y)
      unfold wCap psiCap at hTV
      split_ifs at hTV with ha
      swap
      · linarith
      have hm1 := min_le_left (min ((66 - 34 * y) / 107) (153 / 256 - 3 * y / 8)) (1 - 2 * z)
      have hm2 := min_le_right (min ((66 - 34 * y) / 107) (153 / 256 - 3 * y / 8)) (1 - 2 * z)
      have hm3 := min_le_left ((66 - 34 * y) / 107) (153 / 256 - 3 * y / 8)
      have hm4 := min_le_right ((66 - 34 * y) / 107) (153 / 256 - 3 * y / 8)
      refine legalLevel_of_threeW_swap (z₃ := y) hδ hδ2 (by linarith) (by linarith)
        (by linarith) ?_ (by linarith) (by linarith) (by linarith) ?_ le_rfl
        (fun q hq => by linarith [hts q hq]) (by linarith) (by linarith) ⟨hs1, hs2, hs3, hs4⟩
      · rw [hθ]; nlinarith
      · rw [hθ]; nlinarith
    · -- ψ(v(x+z), x+2y+z)
      unfold psiCap at hTV
      split_ifs at hTV with ha
      swap
      · linarith
      have hg := hg13 ha
      have hc := oneCap_ge (s := x + z) hδ.le
      exact legalLevel_of_psi13 hδ hδ2 (by linarith) (by linarith) (by linarith) (by linarith)
        ⟨hs1, hs2, hs3, hs4⟩
    · -- ψ(v(y+z), 2x+y+z)
      unfold psiCap at hTV
      split_ifs at hTV with ha
      swap
      · linarith
      have hg := hg23 ha
      have hc := oneCap_ge (s := y + z) hδ.le
      exact legalLevel_of_psi23 hδ hδ2 (by linarith) (by linarith) (by linarith) (by linarith)
        ⟨hs1, hs2, hs3, hs4⟩


/-! ## The cell caps of `four_endpoint.py` -/

theorem squareTests_map_of_sorted {r : ℕ} (t : Fin r → ℝ) :
    ∀ (l : List (Fin r)), l.Pairwise (· < ·) → ∀ c : ℝ,
      (∀ j ∈ l, ((l.filter fun i => decide (i < j)).map t).sum + 2 * t j ≤ c) →
      SquareTests id c (l.map t)
  | [], _, _, _ => trivial
  | a :: l, hl, c, h => by
    rw [List.pairwise_cons] at hl
    refine ⟨?_, squareTests_map_of_sorted t l hl.2 (c - t a) fun j hj => ?_⟩
    · have := h a (by simp)
      have e : ((a :: l).filter fun i => decide (i < a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i hi
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hi
        · simp
        · simpa using (hl.1 i hi).le.not_gt
      rw [e] at this; simpa using this
    · have := h j (by simp [hj])
      have hlt : a < j := hl.1 j hj
      rw [List.filter_cons_of_pos (by simpa using hlt)] at this
      simp only [List.map_cons, List.sum_cons] at this
      linarith

theorem cmp_sum_eq {r : ℕ} (I : Finset (Fin r)) (t : Fin r → ℝ) (j : Fin r) :
    ((((List.finRange r).filter fun i => !decide (i ∈ I)).filter
        fun i => decide (i < j)).map t).sum =
      ∑ i ∈ Finset.univ.filter (fun i => i < j ∧ i ∉ I), t i := by
  rw [← List.sum_toFinset t (((List.nodup_finRange r).filter _).filter _)]
  congr 1
  ext i
  simp

/-- Legality of a constant cell cap `c ≤ v(s_I)` with strict margins `λ`. -/
theorem legal_cell {k : ℕ} {upper : Bool} {I : Finset (Fin 4)} {c lam zc : ℝ}
    {t : Fin 4 → ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 100) (hc1 : 1 / 2 ≤ c)
    (hcap : c ≤ vCap (∑ i ∈ I, t i))
    (hsq : SquareTests id (c - lam) (List.ofFn t))
    (hcomp : ∀ j ∉ I, (∑ i ∈ I, t i) +
      (∑ i ∈ Finset.univ.filter (fun i => i < j ∧ i ∉ I), t i) + 2 * t j + lam ≤ c) :
    LegalUpTo (δof lam) k upper (c - lam) (List.ofFn t) zc := by
  have hc2 : c ≤ 3 / 5 := hcap.trans (vCap_le _)
  refine legal_selected (chosen := selMarks (fun i => decide (i ∈ I)) t)
    (restM := cmpMarks (fun i => decide (i ∈ I)) t) hlam hlam1 hc1 hc2
    (ofFn_perm_sel_cmp _ t) (by rw [selMarks_sum]; exact hcap) hsq ?_
  rw [selMarks_sum]
  refine squareTests_map_of_sorted t _ ((List.sortedLT_finRange 4).pairwise.filter _) _ fun j hj => ?_
  have hjI : j ∉ I := by simpa using (List.mem_filter.mp hj).2
  rw [cmp_sum_eq]
  linarith [hcomp j hjI]


theorem vCap_lt (t : ℝ) : vCap t < 3 / 5 := by
  unfold vCap
  by_cases ht : t < 1 / 5
  · exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  · exact (min_le_right _ _).trans_lt (by linarith)

theorem vCap_lip (a b : ℝ) : vCap a - 2 * |b - a| ≤ vCap b := by
  have := oneCap_perturb (s := a) (s' := b) (le_refl 0)
  rw [vCap_eq_oneCap, vCap_eq_oneCap]; simpa using this

theorem T3Cap_lt {x y z : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) : T3Cap x y z < 3 / 5 := by
  unfold T3Cap
  split_ifs
  · unfold VCap
    simp only [max_lt_iff]
    have hw : ∀ a b c : ℝ, 0 ≤ c → wCap a b c < 3 / 5 := fun a b c hc => by
      unfold wCap psiCap; split_ifs
      · exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
      · norm_num
    have hp : ∀ s B : ℝ, psiCap (vCap s) B < 3 / 5 := fun s B => by
      unfold psiCap; split_ifs
      · exact vCap_lt s
      · norm_num
    exact ⟨⟨⟨vCap_lt _, vCap_lt _⟩, vCap_lt _, vCap_lt _⟩, ⟨hw _ _ _ hz, hw _ _ _ hy⟩, hp _ _, hp _ _⟩
  · exact vCap_lt x

/-- Perturbed form of `legal_T3`: marks `x' :: y' :: z' :: ts` within `η ≤ λ/16` of the base
point `(x, y, z)` (later marks below `z + η`), level `T₃(x,y,z) - λ` at the base point, gap
margins `2λ` at the base point, residual cutoff `zc ≤ z + λ/4`. -/
theorem legal_T3_perturb {k : ℕ} {upper : Bool} {x y z lam zc η x' y' z' : ℝ} {ts : List ℝ}
    (d : T3Data x y z (2 * lam)) (hη : 0 ≤ η) (hηl : η ≤ lam / 16)
    (hx' : |x' - x| ≤ η) (hy' : |y' - y| ≤ η) (hz' : |z' - z| ≤ η)
    (hzc : zc ≤ z + lam / 4) (hts : ∀ q ∈ ts, q ≤ z + η)
    (hsq : SquareTests id (T3Cap x y z - lam) (x' :: y' :: z' :: ts)) :
    LegalUpTo (δof lam) k upper (T3Cap x y z - lam) (x' :: y' :: z' :: ts) zc := by
  intro δ hδ0 hδle
  have hxρ := d.x_le
  obtain ⟨hz, hzy, hyx, h3, hlam2, hlam1, hlamz, hg13, hg23⟩ := d
  have hlam : 0 < lam := by linarith
  have ax := abs_le.mp hx'
  have ay := abs_le.mp hy'
  have az := abs_le.mp hz'
  set T := T3Cap x y z with hTdef
  have hvT : vCap x ≤ T := vCap_le_T3Cap x y z
  have hT1 : 1 / 2 ≤ T := (half_le_vCap (by linarith) hxρ).trans hvT
  have hT2 : T ≤ 3 / 5 := T3Cap_le (by linarith) hz.le
  have hδ := hδ0
  have hδ1 : δ ≤ lam / 16 := hδle.trans δof_le
  have hδ2 : δ ≤ 1 / 100000 := hδle.trans δof_le'
  have hθ : theta = 7 / 32 := rfl
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hsq
  simp only [id] at hs1 hs2 hs3
  have hsub : ∀ (chosen restM : List ℝ), (x' :: y' :: z' :: ts).Perm (chosen ++ restM) →
      T - lam / 2 ≤ vCap chosen.sum → SquareTests id (T - lam - chosen.sum) restM →
      LegalLevel δ k upper (T - lam) (x' :: y' :: z' :: ts) zc := by
    intro chosen restM hp hc hcomp
    refine legalLevel_of_selected hδ hδ2 (by linarith) (by linarith) hp ?_
      ⟨hs1, hs2, hs3, hs4⟩ hcomp
    rw [criticalInterval_iff_cap]
    have := oneCap_ge (s := chosen.sum) hδ.le
    linarith
  have hx : T = vCap x → LegalLevel δ k upper (T - lam) (x' :: y' :: z' :: ts) zc := by
    intro hT
    have := vCap_lip x x'
    refine hsub [x'] (y' :: z' :: ts) (List.Perm.refl _) (by simp; linarith) ?_
    exact ⟨by simp only [List.sum_cons, List.sum_nil, id]; linarith,
      by simp only [List.sum_cons, List.sum_nil, id]; linarith,
      squareTests_mono id (by simp only [id, List.sum_cons, List.sum_nil]; linarith) hs4⟩
  by_cases hμ : x ≤ μU
  swap
  · exact hx (by rw [hTdef]; unfold T3Cap; rw [if_neg hμ])
  have hTV : T = VCap x y z := by rw [hTdef]; unfold T3Cap; rw [if_pos hμ]
  unfold VCap at hTV
  rcases max_choice (max (max (vCap x) (vCap y)) (max (vCap (x + y)) (vCap (x + y + z))))
    (max (max (wCap x y z) (wCap x z y))
      (max (psiCap (vCap (x + z)) (x + 2 * y + z)) (psiCap (vCap (y + z)) (2 * x + y + z))))
    with hm | hm <;> rw [hm] at hTV
  · rcases max_cases4 with h | h | h | h <;> rw [h] at hTV
    · exact hx hTV
    · have := vCap_lip y y'
      refine hsub [y'] (x' :: z' :: ts) (List.Perm.swap y' x' _) (by simp; linarith) ?_
      exact ⟨by simp only [List.sum_cons, List.sum_nil, id]; linarith,
        by simp only [List.sum_cons, List.sum_nil, id]; linarith,
        squareTests_mono id (by simp only [id, List.sum_cons, List.sum_nil]; linarith) hs4⟩
    · have := vCap_lip (x + y) (x' + y')
      have e : |x' + y' - (x + y)| ≤ 2 * η := by
        rw [abs_le]; constructor <;> linarith
      refine hsub [x', y'] (z' :: ts) (List.Perm.refl _) (by simp; linarith) ?_
      exact ⟨by simp only [List.sum_cons, List.sum_nil, id]; linarith,
        squareTests_mono id (by simp only [id, List.sum_cons, List.sum_nil]; linarith) hs4⟩
    · have := vCap_lip (x + y + z) (x' + y' + z')
      have e : |x' + y' + z' - (x + y + z)| ≤ 3 * η := by
        rw [abs_le]; constructor <;> linarith
      refine hsub [x', y', z'] ts (List.Perm.refl _) (by simp [← add_assoc]; linarith) ?_
      exact squareTests_mono id (by simp only [id, List.sum_cons, List.sum_nil]; linarith) hs4
  · rcases max_cases4 with h | h | h | h <;> rw [h] at hTV
    · -- w(x, y, z)
      unfold wCap psiCap at hTV
      split_ifs at hTV with ha
      swap
      · linarith
      have hm1 := min_le_left (min ((66 - 34 * z) / 107) (153 / 256 - 3 * z / 8)) (1 - 2 * y)
      have hm2 := min_le_right (min ((66 - 34 * z) / 107) (153 / 256 - 3 * z / 8)) (1 - 2 * y)
      have hm3 := min_le_left ((66 - 34 * z) / 107) (153 / 256 - 3 * z / 8)
      have hm4 := min_le_right ((66 - 34 * z) / 107) (153 / 256 - 3 * z / 8)
      refine legalLevel_of_threeMin (y := y + η + lam / 4) (z₃ := z + η + lam / 4) hδ hδ2
        (by linarith) (by linarith) (by linarith) ?_ (by linarith) (by linarith) (by linarith)
        ?_ ?_ ?_ (by linarith) (by linarith) ⟨hs1, hs2, hs3, hs4⟩
      · rw [hθ]; nlinarith
      · rw [hθ]; nlinarith
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | rfl | hq
        · linarith
        · linarith
        · linarith [hts q hq]
      · intro q hq
        simp only [List.tail_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · linarith
        · linarith [hts q hq]
    · -- w(x, z, y)
      unfold wCap psiCap at hTV
      split_ifs at hTV with ha
      swap
      · linarith
      have hm1 := min_le_left (min ((66 - 34 * y) / 107) (153 / 256 - 3 * y / 8)) (1 - 2 * z)
      have hm2 := min_le_right (min ((66 - 34 * y) / 107) (153 / 256 - 3 * y / 8)) (1 - 2 * z)
      have hm3 := min_le_left ((66 - 34 * y) / 107) (153 / 256 - 3 * y / 8)
      have hm4 := min_le_right ((66 - 34 * y) / 107) (153 / 256 - 3 * y / 8)
      have hA : (1 + x) / 2 ≤ T := hTV ▸ ha
      have hB1 : T ≤ (66 - 34 * y) / 107 := hTV ▸ hm1.trans hm3
      have hB2 : T ≤ 153 / 256 - 3 * y / 8 := hTV ▸ hm1.trans hm4
      have hB3 : T ≤ 1 - 2 * z := hTV ▸ hm2
      clear hm1 hm2 hm3 hm4 hg13 hg23 hsub hx hTV ha hm h
      have hx0 : 0 ≤ x' := by linarith only [ax.1, hz, hzy, hyx, hηl, hlamz, hlam]
      have hmm : 4 * x' + (1 + δ) * theta ≤ 1 := by
        rw [hθ]; linarith only [hA, hB2, ax.2, hηl, hδ1, hlam, hz, hzy, hlamz]
      have hψ : x' + 2 * y' + z' ≤ T - lam := by
        linarith only [ax.2, ay.2, az.2, hA, hB2, hyx, hzy, hT1, hlam1, hηl, hlam]
      refine legalLevel_of_threeW_swap (z₃ := y + η + lam / 4) hδ hδ2
        (by linarith only [hT2, hlam, hδ1])
        (by linarith only [hA, hz, hzy, hyx, hlamz, hlam]) hx0 hmm
        (by linarith only [hB3, az.2, hδ1, hηl, hlam])
        (by linarith only [hz, hzy, hη, hlam])
        (by linarith only [hB1, hδ1, hηl, hlam, hη])
        (by rw [hθ]; linarith only [hB2, hδ1, hηl, hlam, hη, hδ2, hδ])
        (by linarith only [ay.2, hlam]) (fun q hq => by linarith only [hts q hq, hzy, hlam])
        (by linarith only [hzc, hzy, hη]) hψ ⟨hs1, hs2, hs3, hs4⟩
    · -- ψ(v(x+z), x+2y+z)
      unfold psiCap at hTV
      split_ifs at hTV with ha
      swap
      · linarith
      have hg := hg13 ha
      have hc := oneCap_ge (s := x' + z') hδ.le
      have hl := vCap_lip (x + z) (x' + z')
      have e : |x' + z' - (x + z)| ≤ 2 * η := by
        rw [abs_le]; constructor <;> linarith
      exact legalLevel_of_psi13 hδ hδ2 (by linarith) (by linarith) (by linarith) (by linarith)
        ⟨hs1, hs2, hs3, hs4⟩
    · -- ψ(v(y+z), 2x+y+z)
      unfold psiCap at hTV
      split_ifs at hTV with ha
      swap
      · linarith
      have hg := hg23 ha
      have hc := oneCap_ge (s := y' + z') hδ.le
      have hl := vCap_lip (y + z) (y' + z')
      have e : |y' + z' - (y + z)| ≤ 2 * η := by
        rw [abs_le]; constructor <;> linarith
      exact legalLevel_of_psi23 hδ hδ2 (by linarith) (by linarith) (by linarith) (by linarith)
        ⟨hs1, hs2, hs3, hs4⟩

end Goldbach1745928.V7.Upper
