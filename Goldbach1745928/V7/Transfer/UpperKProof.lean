import Goldbach1745928.V7.Transfer.UpperKStmt
import Goldbach1745928.V7.Transfer.LowerProof

/-!
# Upper certificate (A): proofs of `UpperInnerK` and `GridCover` (sowon, for sowon2)
-/

open MeasureTheory
open scoped ENNReal Classical

namespace Goldbach1745928.V7.Transfer

theorem upperInnerK_proved : UpperInnerK := by
  intro r m h hreg ε hε
  set U := interior m.D \ m.W with hUdef
  have hUo : IsOpen U := isOpen_interior.sdiff hreg.walls_closed
  have hUD : U ⊆ m.D := fun t ht => interior_subset ht.1
  have hUf : volume U ≠ ⊤ := ((measure_mono hUD).trans_lt (volume_D_lt_top hreg)).ne
  obtain ⟨K, hKU, hKc, hKf, hKv⟩ := exists_inner_compact_null_frontier hUo hUf
    (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨K, hKc, hKf, fun t ht => ⟨hUD (hKU ht), (hKU ht).2⟩, ?_⟩
  have hN : volume (frontier m.D ∪ m.W) = 0 := measure_union_null hreg.frontier_null hreg.walls_null
  have hsub : m.D \ K ⊆ (U \ K) ∪ (frontier m.D ∪ m.W) := by
    intro t ⟨htD, htK⟩
    by_cases hW : t ∈ m.W
    · exact Or.inr (Or.inr hW)
    by_cases hI : t ∈ interior m.D
    · exact Or.inl ⟨⟨hI, hW⟩, htK⟩
    · exact Or.inr (Or.inl ⟨subset_closure htD, hI⟩)
  calc volume (m.D \ K) ≤ volume ((U \ K) ∪ (frontier m.D ∪ m.W)) := measure_mono hsub
    _ ≤ volume (U \ K) + volume (frontier m.D ∪ m.W) := measure_union_le _ _
    _ = volume (U \ K) := by rw [hN, add_zero]
    _ < ENNReal.ofReal ε := hKv

theorem gridCover_proved : GridCover := by
  intro r D K M hM hD t ht
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set jm : Fin r → ℕ := fun i => ⌈(M : ℝ) * t i⌉₊ - 1 with hjm
  have hpos : ∀ i, 0 < (M : ℝ) * t i := fun i => mul_pos hM' (hD t ht i).1
  have hc1 : ∀ i, 1 ≤ ⌈(M : ℝ) * t i⌉₊ := fun i => Nat.one_le_iff_ne_zero.mpr
    (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (hpos i)))
  have hcast : ∀ i, ((jm i : ℕ) : ℝ) + 1 = (⌈(M : ℝ) * t i⌉₊ : ℝ) := by
    intro i; simp only [hjm]; rw [Nat.cast_sub (hc1 i)]; simp
  have hmem : t ∈ (gridBox M jm).set := by
    intro i
    simp only [gridBox]
    refine ⟨?_, ?_⟩
    · rw [div_lt_iff₀ hM']
      have h1 := Nat.ceil_lt_add_one (hpos i).le
      have h2 := hcast i
      nlinarith
    · rw [le_div_iff₀ hM', hcast i]
      have := Nat.le_ceil ((M : ℝ) * t i)
      linarith
  have hrange : jm ∈ Fintype.piFinset fun _ => Finset.range M := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hle : ⌈(M : ℝ) * t i⌉₊ ≤ M := by
      rw [Nat.ceil_le]
      have := (hD t ht i).2
      nlinarith
    have := hc1 i
    simp only [hjm]
    omega
  by_cases hsel : jm ∈ gridSel M K
  · exact ⟨jm, Finset.mem_union_left _ hsel, hmem⟩
  · refine ⟨jm, Finset.mem_union_right _ ?_, hmem⟩
    simp only [badSel, Finset.mem_filter]
    exact ⟨hrange, ⟨t, hmem, ht⟩, hsel⟩

end Goldbach1745928.V7.Transfer
