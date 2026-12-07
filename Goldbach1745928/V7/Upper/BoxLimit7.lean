import Goldbach1745928.V7.Upper.BoxLimit6

/-!
# V7 §4, limit of the four-mark density: the walls of `T₃` are null, `C₄ ⊆ ⋃ fourD`
-/

open Finset MeasureTheory Set Filter Topology

namespace Goldbach1745928.V7.Upper

open Transfer Sieve

/-- An affine hyperplane of `ℝ⁴`. -/
def hp (a b c d e : ℝ) : Set (Fin 4 → ℝ) := {t | a * t 0 + b * t 1 + c * t 2 + d * t 3 = e}

theorem volume_hp {a : ℝ} (ha : a ≠ 0) (b c d e : ℝ) : volume (hp a b c d e) = 0 := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := a • LinearMap.proj 0 + b • LinearMap.proj 1 +
    c • LinearMap.proj 2 + d • LinearMap.proj 3
  have hL : ∀ t, L t = a * t 0 + b * t 1 + c * t 2 + d * t 3 := fun t => by simp [L]
  have hK : volume (LinearMap.ker L : Set (Fin 4 → ℝ)) = 0 := by
    refine Measure.addHaar_submodule volume _ fun htop => ha ?_
    have : Pi.single 0 1 ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hL] at this
    simpa using this
  rcases (hp a b c d e).eq_empty_or_nonempty with h | ⟨p, hp'⟩
  · rw [h, measure_empty]
  have : hp a b c d e = (fun t => t + -p) ⁻¹' (LinearMap.ker L : Set (Fin 4 → ℝ)) := by
    ext t
    simp only [hp, mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, hL] at hp' ⊢
    simp only [Pi.add_apply, Pi.neg_apply]
    constructor <;> intro H <;> linarith
  rw [this, measure_preimage_add_right]; exact hK

/-- The walls of `T₃` and the hyperplane `t₁ = μ`, lifted to `ℝ⁴`. -/
def wallZ : Set (Fin 4 → ℝ) :=
  {t | gapW1 (init3 t) = 0 ∨ gapW2 (init3 t) = 0 ∨ gap13 (init3 t) = 0 ∨ gap23 (init3 t) = 0 ∨
    t 0 = μU}

theorem min3_cases (x y z : ℝ) : min (min x y) z = x ∨ min (min x y) z = y ∨ min (min x y) z = z := by
  rcases min_choice x y with h | h <;> rcases min_choice (min x y) z with h' | h' <;>
    simp_all

theorem volume_wallZ : volume wallZ = 0 := by
  have hsub : wallZ ⊆
      hp (1/2) 0 (34/107) 0 (66/107 - 1/2) ∪ (hp (1/2) 0 (3/8) 0 (153/256 - 1/2) ∪
      (hp (1/2) 2 0 0 (1/2) ∪ (hp (1/2) (34/107) 0 0 (66/107 - 1/2) ∪
      (hp (1/2) (3/8) 0 0 (153/256 - 1/2) ∪ (hp (1/2) 0 2 0 (1/2) ∪
      (hp (1/2) 2 (1/2) 0 (1/2) ∪ (hp (73/39) 2 (73/39) 0 (32/39) ∪
      (hp (5/2) 2 (5/2) 0 (57/64) ∪ (hp 2 (1/2) (1/2) 0 (1/2) ∪
      (hp 2 (73/39) (73/39) 0 (32/39) ∪ (hp 2 (5/2) (5/2) 0 (57/64) ∪ hp 1 0 0 0 μU))))))))))) := by
    intro t ht
    have e0 : init3 t 0 = t 0 := rfl
    have e1 : init3 t 1 = t 1 := rfl
    have e2 : init3 t 2 = t 2 := rfl
    simp only [mem_union, hp, mem_ofPred_eq]
    rcases ht with h | h | h | h | h
    · unfold gapW1 at h; rw [e0, e1, e2] at h
      rcases min3_cases ((66 - 34 * t 2) / 107) (153 / 256 - 3 * t 2 / 8) (1 - 2 * t 1) with
        k | k | k <;> rw [k] at h
      · left; linarith
      · right; left; linarith
      · right; right; left; linarith
    · unfold gapW2 at h; rw [e0, e1, e2] at h
      rcases min3_cases ((66 - 34 * t 1) / 107) (153 / 256 - 3 * t 1 / 8) (1 - 2 * t 2) with
        k | k | k <;> rw [k] at h
      · right; right; right; left; linarith
      · right; right; right; right; left; linarith
      · right; right; right; right; right; left; linarith
    · unfold gap13 vCap at h; rw [e0, e1, e2] at h
      rcases min3_cases ((1 + (t 0 + t 2)) / 2) ((32 - 34 * (t 0 + t 2)) / 39)
        (57 / 64 - 3 * (t 0 + t 2) / 2) with k | k | k <;> rw [k] at h
      · right; right; right; right; right; right; left; linarith
      · right; right; right; right; right; right; right; left; linarith
      · right; right; right; right; right; right; right; right; left; linarith
    · unfold gap23 vCap at h; rw [e0, e1, e2] at h
      rcases min3_cases ((1 + (t 1 + t 2)) / 2) ((32 - 34 * (t 1 + t 2)) / 39)
        (57 / 64 - 3 * (t 1 + t 2) / 2) with k | k | k <;> rw [k] at h
      · right; right; right; right; right; right; right; right; right; left; linarith
      · right; right; right; right; right; right; right; right; right; right; left; linarith
      · right; right; right; right; right; right; right; right; right; right; right; left
        linarith
    · right; right; right; right; right; right; right; right; right; right; right; right
      linarith
  refine measure_mono_null hsub ?_
  simp only [measure_union_null_iff]
  refine ⟨volume_hp (by norm_num) _ _ _ _, volume_hp (by norm_num) _ _ _ _,
    volume_hp (by norm_num) _ _ _ _, volume_hp (by norm_num) _ _ _ _,
    volume_hp (by norm_num) _ _ _ _, volume_hp (by norm_num) _ _ _ _,
    volume_hp (by norm_num) _ _ _ _, volume_hp (by norm_num) _ _ _ _,
    volume_hp (by norm_num) _ _ _ _, volume_hp (by norm_num) _ _ _ _,
    volume_hp (by norm_num) _ _ _ _, volume_hp (by norm_num) _ _ _ _,
    volume_hp (by norm_num) _ _ _ _⟩

/-- Off the walls of `T₃`, strict expansion gives membership in `expandSet ε` for all small
`ε` (to be supplied by `Upper/BoxWalls.lean`, `mem_expandSet_of_lt`). -/
def WallsHyp : Prop :=
  ∀ t : Fin 3 → ℝ, t 0 + t 1 + 3 * t 2 < T3v t → gapW1 t ≠ 0 → gapW2 t ≠ 0 → gap13 t ≠ 0 →
    gap23 t ≠ 0 → t 0 ≠ μU → ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → t ∈ expandSet ε

theorem fourD_half {h ρ' ε : ℝ} (hε : 0 < ε) : fourD h ρ' ε ⊆ fourD h ρ' (ε / 2) :=
  fun _ ⟨⟨a, b⟩, c⟩ => ⟨⟨a, expandSet_half hε b⟩, c⟩

/-- `C₄` is covered by the four-mark domains up to small measure as `ε ↓ 0`. -/
theorem volume_C_diff_fourD (hW : WallsHyp) {g : FourthMark} (hg : g.Valid) {h₀ : ℝ}
    (hm : ∀ t ∈ g.C, h₀ ≤ t 3) {h ρ' : ℝ} (hhh : h ≤ h₀) (hρ : μU < ρ') {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 / 1000 ∧ volume.real (g.C \ fourD h ρ' ε) ≤ δ := by
  set e : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 10)
  have he : ∀ n, 0 < e n := fun n => by positivity
  have hmono : ∀ n m, n ≤ m → fourD h ρ' (e n) ⊆ fourD h ρ' (e m) := by
    intro n m hnm
    induction hnm with
    | refl => exact le_rfl
    | @step k _ ih =>
      refine ih.trans ?_
      have : e (k + 1) = e k / 2 := by simp only [e]; ring
      rw [this]; exact fourD_half (he _)
  set S : ℕ → Set (Fin 4 → ℝ) := fun n => g.C \ fourD h ρ' (e n)
  have hanti : Antitone S := fun n m hnm => sdiff_subset_sdiff_right (hmono n m hnm)
  have hmeas : ∀ n, NullMeasurableSet (S n) volume := fun n =>
    (hg.measurable.diff (measurableSet_fourD _)).nullMeasurableSet
  have hfin : ∃ n, volume (S n) ≠ ⊤ := ⟨0, ((measure_mono (sdiff_subset.trans
    (C_sub_hbox hg hm))).trans_lt (volume_hbox_lt_top 4 h₀)).ne⟩
  have hI : (⋂ n, S n) ⊆ wallZ := by
    intro t ht
    rw [mem_iInter] at ht
    have htC : t ∈ g.C := (ht 0).1
    by_contra hZ
    simp only [wallZ, mem_ofPred_eq, not_or] at hZ
    obtain ⟨z1, z2, z3, z4, z5⟩ := hZ
    obtain ⟨a, b, c, d, e', -, -⟩ := C_facts hg hm htC
    obtain ⟨ε₀, hε₀, hmem⟩ := hW (init3 t) (hg.expand t htC) z1 z2 z3 z4 z5
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε₀ (by norm_num : (1 / 2 : ℝ) < 1)
    have hen : e n ≤ ε₀ := le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)) hn.le
    refine (ht n).2 ⟨⟨⟨?_, c, d, ?_⟩, hmem _ (he n) hen⟩, by linarith, b⟩
    · change h ≤ t 2; linarith
    · change t 0 < ρ'; linarith
  have hT := tendsto_measure_iInter_atTop hmeas hanti hfin
  rw [measure_mono_null hI volume_wallZ] at hT
  obtain ⟨N, hN⟩ := (hT.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))).exists
  refine ⟨e N, he N, ?_, ENNReal.toReal_le_of_le_ofReal hδ.le hN.le⟩
  calc e N ≤ (1 / 2 : ℝ) ^ 10 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ 1 / 1000 := by norm_num

end Goldbach1745928.V7.Upper
