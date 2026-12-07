import Goldbach1745928.V7.Transfer.UpperResLegal
import Goldbach1745928.V7.Transfer.UpperData
import Goldbach1745928.V7.Transfer.UpperLevel

/-!
# Upper certificate (A): all pieces of one mark box are admissible

`box_ok`: from the legal level of the mark box and the slack conditions, every joint piece of
the box (outer boxes of even rank, inner boxes of odd rank) has total exponent `≤ 3/5`, is
factorable or BV, and its products `∏ℓ · e` (`e < flLevel N ε`) are `≤ ⌊N^{3/5}⌋`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem flLevel_le {N : ℕ} (hN : 1 < N) {ε : ℝ} {e : ℕ} (he : e < flLevel N ε) :
    (e : ℝ) ≤ (N : ℝ) ^ ε := by
  have h1 : e ≤ ⌊(N : ℝ) ^ ε / 2⌋₊ := Nat.lt_add_one_iff.mp he
  have h2 := (Nat.le_floor_iff (by positivity)).mp h1
  have : (0 : ℝ) ≤ (N : ℝ) ^ ε := by positivity
  linarith

theorem box_ok {r k N n m₀ : ℕ} (hN : 1 < N) (hn : 0 < n) {τ δ L zc μ ε Z cN Jb : ℝ}
    (hτ : 2 ≤ (N : ℝ) ^ τ) (hτ0 : 0 ≤ τ) (hδ : 0 ≤ δ) (Bm : EBox r)
    (hbm : ∀ i, 0 ≤ Bm.b i)
    (hlegL : LegalLevel δ k true L (List.ofFn fun i => Bm.b i + τ) zc)
    (hJb : ∀ j, (SpG n m₀ Z cN j).Nonempty → (j : ℝ) + 2 ≤ Jb)
    (hzc : Z + 1 / n + τ + ε + μ ≤ zc)
    (hcapc : cN + Jb * (1 / n + τ) ≤ L - (List.ofFn fun i => Bm.b i + τ).sum - μ)
    (hε : 0 < ε) (hεμ : 4 * ε ≤ μ) (hεz : ε + μ ≤ zc)
    (hcap : 3 * ε + μ ≤ L - (List.ofFn fun i => Bm.b i + τ).sum) :
    (∀ j, ∀ B ∈ SpG n m₀ Z cN j ∪ SmG n m₀ Z cN j, ∀ c : ℝ, ∀ sm : ℕ → ℝ,
      (∑ i, (Bm.append B).b i + ε ≤ 3 / 5) ∧
      (Factorable δ ((BPiece.toPiece N ε ⟨r + j, Bm.append B, c, sm⟩).exps N) ∨
        (k = 1 ∧ ∑ i, (Bm.append B).b i + ε ≤ 1 / 2 - δ))) ∧
    (∀ j, ∀ B ∈ SpG n m₀ Z cN j, ∀ ℓ ∈ cellTuples N ((Bm.append B).cells N),
      ∀ e < flLevel N ε, (∏ v, ℓ v) * e ≤ ⌊(N : ℝ) ^ (3 / 5 : ℝ)⌋₊) := by
  have H : ∀ j, ∀ B ∈ SpG n m₀ Z cN j ∪ SmG n m₀ Z cN j, ∀ c : ℝ, ∀ sm : ℕ → ℝ,
      (∑ i, (Bm.append B).b i + ε ≤ 3 / 5) ∧
      (Factorable δ ((BPiece.toPiece N ε ⟨r + j, Bm.append B, c, sm⟩).exps N) ∨
        (k = 1 ∧ ∑ i, (Bm.append B).b i + ε ≤ 1 / 2 - δ)) := by
    intro j B hB c sm
    have hne : (SpG n m₀ Z cN j).Nonempty := by
      rcases Finset.mem_union.mp hB with h | h
      · exact ⟨B, h⟩
      · exact ⟨B, SmG_sub_SpG n m₀ Z cN j h⟩
    exact resid_box_case hN hn hτ hτ0 hδ Bm hbm hlegL hB (hJb j hne) hzc hcapc hε hεμ hεz hcap
  refine ⟨H, fun j B hB ℓ hℓ e he => ?_⟩
  have hlev := (H j B (Finset.mem_union_left _ hB) 0 0).1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hN0 : (0 : ℝ) < N := by linarith
  refine Nat.le_floor ?_
  rw [Nat.cast_mul]
  calc ((∏ v, ℓ v : ℕ) : ℝ) * e ≤ (N : ℝ) ^ (∑ i, (Bm.append B).b i) * (N : ℝ) ^ ε :=
        mul_le_mul (prod_cell_le hN _ hℓ) (flLevel_le hN he) (Nat.cast_nonneg _) (by positivity)
    _ = (N : ℝ) ^ (∑ i, (Bm.append B).b i + ε) := (Real.rpow_add hN0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 hlev

end Goldbach1745928.V7.Transfer
