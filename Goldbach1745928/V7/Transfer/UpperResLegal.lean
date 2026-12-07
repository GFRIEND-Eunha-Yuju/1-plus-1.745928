import Goldbach1745928.V7.Transfer.UpperPieceLegal
import Goldbach1745928.V7.Transfer.UpperBdProof

/-!
# Upper certificate (A): legality of all pieces of one mark box

`resid_box_case`: for a residual grid box `B ∈ SpG ∪ SmG` (level `cN`, top `Z`), the joint
piece `Bm × B` satisfies the conclusion of `jointPiece_case`, given the legal level `L` at the
mark list `b_m + τ` with cutoff `zc` and the slack conditions.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem cubeOKl_shift {cap d : ℝ} (hd : 0 ≤ d) {l : List ℝ} (h : cubeOKl cap l) {J : ℝ}
    (hJ : (l.length : ℝ) + 2 ≤ J) : cubeOKl (cap + J * d) (l.map (· + d)) := by
  intro k hk hev
  rw [List.length_map] at hk
  have h1 := h k hk hev
  have e : ((l.map (· + d)).take k).sum = (l.take k).sum + k * d := by
    rw [← List.map_take, List.sum_map_add, List.map_const', List.sum_replicate, List.length_take,
      min_eq_left hk.le, nsmul_eq_mul]
    simp
  rw [e, List.getElem_map]
  have hk' : (k : ℝ) + 3 ≤ J := by
    have : (k : ℝ) + 1 ≤ l.length := by exact_mod_cast hk
    linarith
  nlinarith

theorem resid_box_case {r j k N n m₀ : ℕ} (hN : 1 < N) (hn : 0 < n) {τ δ L zc μ ε c Z cN Jb : ℝ}
    {sm : ℕ → ℝ} (hτ : 2 ≤ (N : ℝ) ^ τ) (hτ0 : 0 ≤ τ) (hδ : 0 ≤ δ) (Bm : EBox r)
    (hbm : ∀ i, 0 ≤ Bm.b i)
    (hlegL : LegalLevel δ k true L (List.ofFn fun i => Bm.b i + τ) zc)
    {B : EBox j} (hB : B ∈ SpG n m₀ Z cN j ∪ SmG n m₀ Z cN j) (hjJ : (j : ℝ) + 2 ≤ Jb)
    (hzc : Z + 1 / n + τ + ε + μ ≤ zc)
    (hcapc : cN + Jb * (1 / n + τ) ≤ L - (List.ofFn fun i => Bm.b i + τ).sum - μ)
    (hε : 0 < ε) (hεμ : 4 * ε ≤ μ) (hεz : ε + μ ≤ zc)
    (hcap : 3 * ε + μ ≤ L - (List.ofFn fun i => Bm.b i + τ).sum) :
    (∑ i, (Bm.append B).b i + ε ≤ 3 / 5) ∧
      (Factorable δ ((BPiece.toPiece N ε ⟨r + j, Bm.append B, c, sm⟩).exps N) ∨
        (k = 1 ∧ ∑ i, (Bm.append B).b i + ε ≤ 1 / 2 - δ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbl : ∀ i, B.b i < Z + 1 / n := grid_b_lt hB
  -- the residual box data
  obtain ⟨idx, hanti, hb, hcube⟩ : ∃ idx : Fin j → ℕ, Antitone idx ∧
      (∀ i, B.b i = ((idx i : ℝ) + 1) / n) ∧ (cubeOKl cN (List.ofFn fun i => B.b i - 1 / n) ∨
        cubeOKl cN (List.ofFn fun i => B.b i)) := by
    rcases Finset.mem_union.mp hB with hB | hB
    · obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨-, -, ha, -, hc⟩ := Finset.mem_filter.mp hidx
      refine ⟨idx, ha, fun i => rfl, Or.inl ?_⟩
      have : (fun i => (gridBox n idx).b i - 1 / n) = fun i => (idx i : ℝ) / n := by
        funext i; simp only [gridBox]; field_simp; ring
      rw [this]; exact hc
    · obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨-, -, ha, -, hc⟩ := Finset.mem_filter.mp hidx
      exact ⟨idx, ha.antitone, fun i => rfl, Or.inr hc⟩
  have hby : ∀ i, 0 < B.b i := fun i => by rw [hb i]; positivity
  have hpw : (List.ofFn fun i => B.b i + τ).Pairwise (· ≥ ·) := by
    rw [List.pairwise_ofFn]
    intro i i' hii'
    have h1 : idx i' ≤ idx i := hanti hii'.le
    have : ((idx i' : ℝ) + 1) / n ≤ ((idx i : ℝ) + 1) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show idx i' + 1 ≤ idx i + 1 by omega)) hn'.le
    rw [hb i, hb i']; show _ ≥ _; linarith
  have hlen : ((List.ofFn fun i => B.b i).length : ℝ) + 2 ≤ Jb := by
    rw [List.length_ofFn]; exact hjJ
  have hcube' : cubeOKl (L - (List.ofFn fun i => Bm.b i + τ).sum - μ)
      (List.ofFn fun i => B.b i + τ) := by
    rcases hcube with hc | hc
    · have hs := cubeOKl_shift (d := 1 / n + τ) (by positivity) hc
        (J := Jb) (by rw [List.length_ofFn]; exact hjJ)
      rw [List.map_ofFn] at hs
      have e : ((· + (1 / (n : ℝ) + τ)) ∘ fun i => B.b i - 1 / n) = fun i => B.b i + τ := by
        funext i; simp; ring
      rw [e] at hs
      intro k hk hev
      have := hs k hk hev; linarith
    · have hs := cubeOKl_shift (d := τ) hτ0 hc (J := Jb) hlen
      rw [List.map_ofFn] at hs
      intro k hk hev
      have := hs k hk hev
      have h0 : Jb * τ ≤ Jb * (1 / n + τ) :=
        mul_le_mul_of_nonneg_left (by have : (0:ℝ) ≤ 1 / n := by positivity
                                      linarith) (by linarith [(j.cast_nonneg : (0:ℝ) ≤ j)])
      simp only [Function.comp_def] at this
      linarith
  exact jointPiece_case hN hτ hτ0 hδ Bm B hbm hby hlegL hpw
    (fun i => by linarith [hbl i]) hcube' hε hεμ hεz hcap

end Goldbach1745928.V7.Transfer
