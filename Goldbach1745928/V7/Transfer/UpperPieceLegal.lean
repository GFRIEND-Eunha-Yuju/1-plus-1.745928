import Goldbach1745928.V7.Transfer.UpperCert
import Goldbach1745928.V7.Transfer.UpperCubeSum
import Goldbach1745928.V7.Transfer.UpperLegalE4
import Goldbach1745928.V7.Transfer.UpperJoin
import Goldbach1745928.V7.Transfer.LowerFLAnalytic

/-!
# Upper certificate (A): legality of one joint piece

`jointPiece_case`: if the level `L` is legal (upper) at mark list `b_m + τ` with residual cutoff
`zc`, and the residual upper corners `b_y` (weakly decreasing, cube tests with margin `μ`)
satisfy the cutoff slack, then the joint piece `Bm × By` at small level `ε` has total exponent
`≤ 3/5` and is factorable or (rank one) below `1/2 - δ`.
-/

namespace Goldbach1745928.V7.Transfer

theorem ofFn_append_add {r j : ℕ} (Bm : EBox r) (By : EBox j) (τ : ℝ) :
    List.ofFn (fun i => (Bm.append By).b i + τ) =
      List.ofFn (fun i => Bm.b i + τ) ++ List.ofFn (fun i => By.b i + τ) := by
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [EBox.append]

theorem sum_append_b {r j : ℕ} (Bm : EBox r) (By : EBox j) :
    ∑ i, (Bm.append By).b i = ∑ i, Bm.b i + ∑ i, By.b i := by
  rw [Fin.sum_univ_add]; simp [EBox.append]

theorem jointPiece_case {r j k N : ℕ} (hN : 1 < N) {τ δ L zc μ ε c : ℝ} {sm : ℕ → ℝ}
    (hτ : 2 ≤ (N : ℝ) ^ τ) (hτ0 : 0 ≤ τ) (hδ : 0 ≤ δ) (Bm : EBox r) (By : EBox j)
    (hbm : ∀ i, 0 ≤ Bm.b i) (hby : ∀ i, 0 < By.b i)
    (hlegL : LegalLevel δ k true L (List.ofFn fun i => Bm.b i + τ) zc)
    (hy : (List.ofFn fun i => By.b i + τ).Pairwise (· ≥ ·))
    (hz : ∀ i, By.b i + τ + ε + μ ≤ zc)
    (hcube : cubeOKl (L - (List.ofFn fun i => Bm.b i + τ).sum - μ)
      (List.ofFn fun i => By.b i + τ))
    (hε : 0 < ε) (hεμ : 4 * ε ≤ μ) (hεz : ε + μ ≤ zc)
    (hcap : 3 * ε + μ ≤ L - (List.ofFn fun i => Bm.b i + τ).sum) :
    (∑ i, (Bm.append By).b i + ε ≤ 3 / 5) ∧
      (Factorable δ ((BPiece.toPiece N ε ⟨r + j, Bm.append By, c, sm⟩).exps N) ∨
        (k = 1 ∧ ∑ i, (Bm.append By).b i + ε ≤ 1 / 2 - δ)) := by
  set t := List.ofFn fun i => Bm.b i + τ
  set y := List.ofFn fun i => By.b i + τ
  have hypos : ∀ v ∈ y, 0 < v := fun v hv => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv; have := hby i; linarith
  have hsy : y.sum ≤ L - t.sum - μ :=
    sum_le_of_cubeOKl (by linarith) hy (fun v hv => (hypos v hv).le) hcube
  have ht : t.sum = ∑ i, Bm.b i + r * τ := by
    simp only [t, List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hys : y.sum = ∑ i, By.b i + j * τ := by
    simp only [y, List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hrτ : (0 : ℝ) ≤ r * τ := by positivity
  have hjτ : (0 : ℝ) ≤ j * τ := by positivity
  have htot : ∑ i, (Bm.append By).b i + ε ≤ L := by
    rw [sum_append_b]; linarith
  obtain ⟨hL, hcase⟩ := hlegL
  refine ⟨by linarith, ?_⟩
  rcases hcase with hbv | hall
  · exact Or.inr ⟨hbv.1, by linarith [hbv.2]⟩
  · left
    have hF := upperPiece_factorable_proved hall hy hypos
      (fun v hv => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv; exact hz i) hcube hε hεμ hεz hcap
    refine factorable_mono ?_ hF
    have hb0 : ∀ i, 0 ≤ (Bm.append By).b i := fun i =>
      Fin.addCases (fun i => by simpa [EBox.append] using hbm i)
        (fun i => by simpa [EBox.append] using (hby i).le) i
    have := flPiece_exps_le (ξ := 0) (ε := ε) (D := 0) hN (Bm.append By) hτ hb0
    rwa [ofFn_append_add] at this

end Goldbach1745928.V7.Transfer
