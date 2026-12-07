import Goldbach1745928.V7.Transfer.LowerFLMean
import Goldbach1745928.V7.Transfer.LowerFLLegal

/-!
# Fundamental-lemma certificate: support bounds and the certificate at fixed `N`

* `flPiece_coeff_supp`: `(γ * λ)(d) ≠ 0 ⇒ 1 ≤ d ≤ N^{Σ b + ε}` and `(d, N) = 1`.
* `flPiece_legal`: an FL piece is `Legal` whenever its exponent list is factorable.
* `fl_certificate`: the sum of FL pieces over a finite family of boxes, split into
  factorable pieces and below-half (BV) pieces, is certified.
-/

open Finset
open scoped Classical
open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace Goldbach1745928.V7.Transfer

theorem factorable_one (ts : List ℝ) : Factorable 1 ts := by
  intro u h1 h2; exfalso; linarith

theorem prod_cell_le {r : ℕ} {N : ℕ} (hN : 1 < N) (B : EBox r) {ℓ : Fin (B.cells N).length → ℕ}
    (hℓ : ℓ ∈ cellTuples N (B.cells N)) :
    ((∏ v, ℓ v : ℕ) : ℝ) ≤ (N : ℝ) ^ (∑ i, B.b i) := by
  have hlen : (B.cells N).length = r := List.length_ofFn
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Real.rpow_sum_of_pos hN0, Nat.cast_prod]
  rw [show (∏ i, (N : ℝ) ^ B.b i) = ∏ v : Fin (B.cells N).length, (N : ℝ) ^ B.b (Fin.cast hlen v)
    from (Fintype.prod_equiv (finCongr hlen) _ _ fun _ => rfl).symm]
  refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun v _ => ?_
  have h := (cellTuples_mem hℓ v).2.1
  rw [EBox.cells_get N B hlen] at h
  have : ℓ v ≤ ⌊(N : ℝ) ^ B.b (Fin.cast hlen v)⌋₊ := Nat.lt_add_one_iff.mp h
  exact (Nat.le_floor_iff (by positivity)).mp this

/-- Support of an FL piece coefficient. -/
theorem flPiece_coeff_supp {r : ℕ} {N : ℕ} (hN : 1 < N) {ξ ε : ℝ} {D : ℕ}
    (hDε : ∀ e : ℕ, e < D → (e : ℝ) ≤ (N : ℝ) ^ ε) (B : EBox r) {d : ℕ}
    (hd : (flPiece N ξ D ε B).coeff N d ≠ 0) :
    1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ (∑ i, B.b i + ε) ∧ d.Coprime N := by
  have hd0 : d ≠ 0 := by
    rintro rfl; apply hd; simp [Piece.coeff]
  rw [flPiece_coeff_eq N ξ D ε B hd0] at hd
  obtain ⟨ℓ, hℓ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hqd : (∏ v, ℓ v) ∣ d := by by_contra h; exact hne (if_neg h)
  rw [if_pos hqd] at hne
  obtain ⟨heP, heD⟩ := flSmall_supp hne
  have hde : d = (∏ v, ℓ v) * (d / ∏ v, ℓ v) := (Nat.mul_div_cancel' hqd).symm
  refine ⟨Nat.one_le_iff_ne_zero.mpr hd0, ?_, ?_⟩
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [Real.rpow_add hN0]
    calc (d : ℝ) = ((∏ v, ℓ v : ℕ) : ℝ) * ((d / ∏ v, ℓ v : ℕ) : ℝ) := by
          rw [← Nat.cast_mul, ← hde]
      _ ≤ _ := mul_le_mul (prod_cell_le hN B hℓ) (hDε _ heD) (Nat.cast_nonneg _) (by positivity)
  · rw [hde]
    refine Nat.Coprime.mul_left (Nat.Coprime.prod_left fun v _ => ?_)
      (goldbachS1_dvd_prodPrimes_coprime_N heP)
    obtain ⟨_, _, hp⟩ := cellTuples_mem hℓ v
    have hall : ℓ v ∈ allowedPrimes N := by
      simp only [cellTuples, Fintype.mem_piFinset, Finset.mem_filter] at hℓ
      exact (hℓ v).2
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (Finset.mem_filter.mp hall).2.2.2

/-- An FL piece is legal when its exponent list is factorable. -/
theorem flPiece_legal {r : ℕ} {N : ℕ} (hN : 1 < N) {ξ ε δ : ℝ} {D Q : ℕ} (hε : 0 < ε)
    (hDε : ∀ e : ℕ, e < D → (e : ℝ) ≤ (N : ℝ) ^ ε) (B : EBox r) (hεa : ∀ i, ε < B.a i)
    (hQ : ∀ d : ℕ, (d : ℝ) ≤ (N : ℝ) ^ (∑ i, B.b i + ε) → d ≤ Q)
    (hf : Factorable δ ((flPiece N ξ D ε B).exps N)) : (flPiece N ξ D ε B).Legal δ ε N Q := by
  have hlen : (B.cells N).length = r := List.length_ofFn
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  refine ⟨hε, le_rfl, fun e he => ?_, fun e => ?_, hf, fun d hd => ?_, fun c hc => ?_⟩
  · obtain ⟨heP, heD⟩ := flSmall_supp he
    have hP0 := goldbachS1ProdPrimes_ne_zero N ((N : ℝ) ^ ξ)
    exact ⟨Nat.one_le_iff_ne_zero.mpr fun h0 => hP0 (Nat.eq_zero_of_zero_dvd (h0 ▸ heP)),
      hDε e heD, goldbachS1_dvd_prodPrimes_coprime_N heP⟩
  · exact MathlibNt.SieveTheory.LinearSieve.abs_lowerRosserWeight_le_one _ _ _
  · have h := (flPiece_coeff_supp hN hDε B hd).2.1
    exact hQ d h
  · intro p e hp hlo he hdvd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    obtain ⟨heP, heD⟩ := flSmall_supp he
    have hP0 := goldbachS1ProdPrimes_ne_zero N ((N : ℝ) ^ ξ)
    have he0 : e ≠ 0 := fun h0 => hP0 (Nat.eq_zero_of_zero_dvd (h0 ▸ heP))
    have hpe : p ≤ e := Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hdvd
    have h1 : ⌊(N : ℝ) ^ B.a i⌋₊ + 1 ≤ p := hlo
    have e2 : (N : ℝ) ^ (B.a i) < (p : ℝ) := (Nat.floor_lt (by positivity)).mp (by omega)
    have e1 : (N : ℝ) ^ ε < (N : ℝ) ^ (B.a i) := Real.rpow_lt_rpow_of_exponent_lt hN1 (hεa i)
    have e3 : (p : ℝ) ≤ e := by exact_mod_cast hpe
    linarith [hDε e heD]

theorem flPiece_coeff_abs_le {r : ℕ} {N : ℕ} (hN : 1 < N) {ξ ε : ℝ} {D : ℕ} (hε : 0 < ε)
    (hDε : ∀ e : ℕ, e < D → (e : ℝ) ≤ (N : ℝ) ^ ε) (B : EBox r) (hεa : ∀ i, ε < B.a i) (d : ℕ) :
    |(flPiece N ξ D ε B).coeff N d| ≤ (r.factorial : ℝ) := by
  have hL := flPiece_legal (ξ := ξ) (D := D) (δ := 1) (Q := ⌈(N : ℝ) ^ (∑ i, B.b i + ε)⌉₊) hN hε hDε B hεa
    (fun d hd => by exact_mod_cast hd.trans (Nat.le_ceil _)) (factorable_one _)
  have := Piece.coeff_abs_le hL d
  simpa [flPiece, EBox.cells] using this

/-- The FL coefficient: the sum of the FL pieces of a family of boxes. -/
noncomputable def flRho {r : ℕ} {ι : Type*} (N : ℕ) (ξ : ℝ) (D : ℕ) (ε : ℝ) (s : Finset ι)
    (g : ι → EBox r) (d : ℕ) : ℝ :=
  (s.toList.map fun j => (flPiece N ξ D ε (g j)).coeff N d).sum

theorem flRho_eq {r : ℕ} {ι : Type*} (N : ℕ) (ξ : ℝ) (D : ℕ) (ε : ℝ) (s : Finset ι)
    (g : ι → EBox r) (d : ℕ) :
    flRho N ξ D ε s g d = ∑ j ∈ s, (flPiece N ξ D ε (g j)).coeff N d := by
  unfold flRho; rw [Finset.sum_map_toList]

/-- **The FL certificate at fixed `N`.** -/
theorem fl_certificate {r k N : ℕ} (hN : 1 < N) {ξ ε δ : ℝ} {D : ℕ} (hε : 0 < ε)
    (hDε : ∀ e : ℕ, e < D → (e : ℝ) ≤ (N : ℝ) ^ ε) {ι : Type*} (s : Finset ι) (g : ι → EBox r)
    (hεa : ∀ j ∈ s, ∀ i, ε < (g j).a i)
    (hlev : ∀ j ∈ s, ∑ i, (g j).b i + ε ≤ 3 / 5)
    (hcase : ∀ j ∈ s, Factorable δ ((flPiece N ξ D ε (g j)).exps N) ∨
      (k = 1 ∧ ∑ i, (g j).b i + ε ≤ 1 / 2 - δ)) :
    Certificate δ ε ((s.card : ℝ) * r.factorial + r + s.card + 1) k N
      ⌊(N : ℝ) ^ (3 / 5 : ℝ)⌋₊ (flRho N ξ D ε s g) := by
  set Q := ⌊(N : ℝ) ^ (3 / 5 : ℝ)⌋₊
  set M : ℝ := (s.card : ℝ) * r.factorial + r + s.card + 1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hQ : ∀ j ∈ s, ∀ d : ℕ, (d : ℝ) ≤ (N : ℝ) ^ (∑ i, (g j).b i + ε) → d ≤ Q := by
    intro j hj d hd
    exact Nat.le_floor (hd.trans (Real.rpow_le_rpow_of_exponent_le hN1 (hlev j hj)))
  have hsupp : ∀ j ∈ s, ∀ d, (flPiece N ξ D ε (g j)).coeff N d ≠ 0 → 1 ≤ d ∧ d ≤ Q :=
    fun j hj d hd => let h := flPiece_coeff_supp hN hDε (g j) hd; ⟨h.1, hQ j hj d h.2.1⟩
  have hfac : (r.factorial : ℝ) ≥ 0 := by positivity
  set F : ι → Prop := fun j => Factorable δ ((flPiece N ξ D ε (g j)).exps N)
  refine ⟨Nat.floor_le (by positivity), ⟨fun d => ∑ j ∈ s.filter (fun j => ¬ F j),
      (flPiece N ξ D ε (g j)).coeff N d, (s.filter F).toList.map fun j => flPiece N ξ D ε (g j),
      fun d => ?_, fun d => ?_, fun d hd => ?_, ?_, fun P hP => ?_⟩, fun d hd => ?_⟩
  · rw [flRho_eq, List.map_map, add_comm]
    simp only [Function.comp_def]
    rw [Finset.sum_map_toList, Finset.sum_filter_add_sum_filter_not]
  · calc |∑ j ∈ s.filter (fun j => ¬ F j), (flPiece N ξ D ε (g j)).coeff N d|
        ≤ ∑ j ∈ s.filter (fun j => ¬ F j), |(flPiece N ξ D ε (g j)).coeff N d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ s.filter (fun j => ¬ F j), (r.factorial : ℝ) := Finset.sum_le_sum fun j hj =>
          flPiece_coeff_abs_le hN hε hDε (g j) (hεa j (Finset.mem_filter.mp hj).1) d
      _ ≤ ∑ j ∈ s, (r.factorial : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ => hfac
      _ ≤ M := by simp only [Finset.sum_const, nsmul_eq_mul, M]; linarith [(r.cast_nonneg : (0:ℝ) ≤ r)]
  · obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    obtain ⟨hjs, hnf⟩ := Finset.mem_filter.mp hj
    have hk := (hcase j hjs).resolve_left hnf
    obtain ⟨h1, h2, h3⟩ := flPiece_coeff_supp hN hDε (g j) hne
    have hb : (d : ℝ) ≤ (N : ℝ) ^ (1 / 2 - δ) :=
      h2.trans (Real.rpow_le_rpow_of_exponent_le hN1 hk.2)
    exact ⟨hk.1, h1, hQ j hjs d h2, hb, h3⟩
  · rw [List.length_map, Finset.length_toList]
    have : ((s.filter F).card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_filter_le _ _
    simp only [M]; nlinarith [(r.cast_nonneg : (0:ℝ) ≤ r)]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hP
    obtain ⟨hjs, hf⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hj)
    refine ⟨?_, ?_, flPiece_legal hN hε hDε (g j) (hεa j hjs) (hQ j hjs) hf⟩
    · show ((g j).cells N).length ≤ M
      rw [EBox.cells, List.length_ofFn]
      simp only [M]; nlinarith [(s.card.cast_nonneg : (0:ℝ) ≤ s.card)]
    · show |(1 : ℝ)| ≤ M
      simp only [M, abs_one]; nlinarith [(s.card.cast_nonneg : (0:ℝ) ≤ s.card),
        (r.cast_nonneg : (0:ℝ) ≤ r)]
  · rw [flRho_eq] at hd
    obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    exact hsupp j hj d hne

end Goldbach1745928.V7.Transfer
