import Goldbach1745928.V7.Spectral.LargeSieveSepB

/-!
# γ-blocks with large argument: assembly of the cells (owner: spec1)

`(M, M+L]` is cut into `P` cells of length `≤ ℓ` (`L ≤ Pℓ`); `cos Φ − 1 = (e^{iΦ}+e^{-iΦ})/2 − 1`;
each `e^{±iΦ}` is summed over the `P²` cell pairs with `cellBound`, and Cauchy–Schwarz over the
cells gives the factor `P`.  Result:
`≤ (2/G)(e^{2Y(ℓ−1)/N} P Λ(ℓ) + Λ(L)) ‖α‖ ‖β‖`.
-/

noncomputable section

open Finset AnalyticNumberTheory.LargeSieve Complex

namespace Goldbach1745928.V7.Spectral

lemma sum_Icc_split {E : Type*} [AddCommMonoid E] (f : ℤ → E) (a b c : ℤ) (hab : a ≤ b)
    (hbc : b ≤ c) :
    ∑ m ∈ Finset.Icc (a + 1) c, f m =
      ∑ m ∈ Finset.Icc (a + 1) b, f m + ∑ m ∈ Finset.Icc (b + 1) c, f m := by
  rw [← Finset.sum_union]
  · congr 1; ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  · rw [Finset.disjoint_left]; intro m h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega

/-- Cell endpoints `h i = min(iℓ, L)`. -/
def cellEnd (ℓ L i : ℕ) : ℕ := min (i * ℓ) L

lemma cellEnd_mono (ℓ L i : ℕ) : cellEnd ℓ L i ≤ cellEnd ℓ L (i + 1) := by
  unfold cellEnd; exact min_le_min_right _ (by nlinarith)

lemma sum_cells {E : Type*} [AddCommMonoid E] (f : ℤ → E) (M : ℤ) (ℓ L P : ℕ)
    (hPℓ : L ≤ P * ℓ) :
    ∑ m ∈ Finset.Icc (M + 1) (M + L), f m =
      ∑ i ∈ Finset.range P, ∑ m ∈ Finset.Icc (M + cellEnd ℓ L i + 1)
        (M + cellEnd ℓ L i + (cellEnd ℓ L (i + 1) - cellEnd ℓ L i : ℕ)), f m := by
  have hgen : ∀ K : ℕ, ∑ m ∈ Finset.Icc (M + 1) (M + cellEnd ℓ L K), f m =
      ∑ i ∈ Finset.range K, ∑ m ∈ Finset.Icc (M + cellEnd ℓ L i + 1)
        (M + cellEnd ℓ L i + (cellEnd ℓ L (i + 1) - cellEnd ℓ L i : ℕ)), f m := by
    intro K
    induction K with
    | zero => simp [cellEnd]
    | succ K ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hm := cellEnd_mono ℓ L K
      rw [sum_Icc_split f M (M + cellEnd ℓ L K) (M + cellEnd ℓ L (K + 1)) (by omega)
        (by omega)]
      congr 2
      push_cast [Nat.cast_sub hm]
      ring_nf
  have hP : cellEnd ℓ L P = L := by unfold cellEnd; exact min_eq_right hPℓ
  rw [← hgen P, hP]

lemma sum_cells2 {E : Type*} [AddCommMonoid E] (g : ℤ → ℤ → E) (M : ℤ) (ℓ L P : ℕ)
    (hPℓ : L ≤ P * ℓ) :
    ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L), g m n =
      ∑ i ∈ Finset.range P, ∑ j ∈ Finset.range P,
        ∑ m ∈ Finset.Icc (M + cellEnd ℓ L i + 1)
          (M + cellEnd ℓ L i + (cellEnd ℓ L (i + 1) - cellEnd ℓ L i : ℕ)),
        ∑ n ∈ Finset.Icc (M + cellEnd ℓ L j + 1)
          (M + cellEnd ℓ L j + (cellEnd ℓ L (j + 1) - cellEnd ℓ L j : ℕ)), g m n := by
  rw [sum_cells (fun m => ∑ n ∈ Finset.Icc (M + 1) (M + L), g m n) M ℓ L P hPℓ]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [sum_cells (g _) M ℓ L P hPℓ]
  rw [Finset.sum_comm]

lemma cosW_eq (θ : ℝ) (m n : ℤ) (γ : ℝ) :
    cosW θ m n γ = (expW 1 θ m n γ + expW (-1) θ m n γ) / 2 - 1 := by
  unfold cosW expW
  rw [Complex.ofReal_sub, Complex.ofReal_cos, Complex.cos, Complex.ofReal_one]
  congr 3 <;> push_cast <;> ring_nf

lemma largeSieveBound_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (δ : ℝ) :
    largeSieveBound N₁ δ ≤ largeSieveBound N₂ δ := by
  unfold largeSieveBound
  have : (N₁ : ℝ) ≤ N₂ := by exact_mod_cast h
  linarith

/-- `∑_{i<P} ‖α‖_{cell i} ≤ √P ‖α‖`. -/
lemma sum_l2_cells (M : ℤ) (ℓ L P : ℕ) (hPℓ : L ≤ P * ℓ) (α : ℤ → ℂ) :
    ∑ i ∈ Finset.range P, l2I (M + cellEnd ℓ L i) (cellEnd ℓ L (i + 1) - cellEnd ℓ L i) α ≤
      Real.sqrt P * l2I M L α := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range P) (fun _ => (1 : ℝ))
    (fun i => l2I (M + cellEnd ℓ L i) (cellEnd ℓ L (i + 1) - cellEnd ℓ L i) α)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  unfold l2I
  rw [sum_cells (fun m => ‖α m‖ ^ 2) M ℓ L P hPℓ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]

set_option maxHeartbeats 1000000 in
/-- All cell pairs for `e^{isΦ}`. -/
theorem cellsBound {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (M : ℤ) (L : ℕ) (N θ s : ℝ) (hN : 0 < N)
    (hθ : 0 ≤ θ) (hs : |s| ≤ 1) (hI1 : N ≤ (M : ℝ) + 1) (hI2 : (M : ℝ) + L ≤ 2 * N)
    (P ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hPℓ : L ≤ P * ℓ) (α β : ℤ → ℂ) :
    ‖∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          α m * β n * kloostermanSum q σ σ m n γ * expW s θ m n γ‖ ≤
      Real.exp (2 * (16 * Real.pi * θ * N / G * (((ℓ : ℝ) - 1) / N))) * (2 / G) *
        largeSieveBound ℓ ((q : ℝ) / G ^ 2) * P * l2I M L α * l2I M L β := by
  set E := Real.exp (2 * (16 * Real.pi * θ * N / G * (((ℓ : ℝ) - 1) / N)))
  set Λ := largeSieveBound ℓ ((q : ℝ) / G ^ 2)
  set ε := ((ℓ : ℝ) - 1) / N
  set A : ℕ → ℤ := fun i => M + cellEnd ℓ L i
  set ln : ℕ → ℕ := fun i => cellEnd ℓ L (i + 1) - cellEnd ℓ L i
  set T : ℕ → ℕ → ℂ := fun i j => ∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
      ∑ m ∈ Finset.Icc (A i + 1) (A i + ln i), ∑ n ∈ Finset.Icc (A j + 1) (A j + ln j),
        α m * β n * kloostermanSum q σ σ m n γ * expW s θ m n γ
  have hsplit : ∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          α m * β n * kloostermanSum q σ σ m n γ * expW s θ m n γ =
      ∑ i ∈ Finset.range P, ∑ j ∈ Finset.range P, T i j := by
    simp only [T]
    simp_rw [sum_cells2 _ M ℓ L P hPℓ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [hsplit]
  have hcell : ∀ i ∈ Finset.range P, ∀ j ∈ Finset.range P,
      ‖T i j‖ ≤ E * (2 / G) * Λ * (l2I (A i) (ln i) α * l2I (A j) (ln j) β) := by
    intro i _ j _
    have hmi := cellEnd_mono ℓ L i
    have hmj := cellEnd_mono ℓ L j
    have hLi : cellEnd ℓ L (i + 1) ≤ L := min_le_right _ _
    have hLj : cellEnd ℓ L (j + 1) ≤ L := min_le_right _ _
    have hli : ln i ≤ ℓ := by
      have : (i + 1) * ℓ = i * ℓ + ℓ := by ring
      simp only [ln, cellEnd]; rw [this]; omega
    have hlj : ln j ≤ ℓ := by
      have : (j + 1) * ℓ = j * ℓ + ℓ := by ring
      simp only [ln, cellEnd]; rw [this]; omega
    have eAi : (A i : ℝ) + ln i = M + cellEnd ℓ L (i + 1) := by
      simp only [A, ln]; push_cast [Nat.cast_sub hmi]; ring
    have eAj : (A j : ℝ) + ln j = M + cellEnd ℓ L (j + 1) := by
      simp only [A, ln]; push_cast [Nat.cast_sub hmj]; ring
    have hLr : ∀ k, (cellEnd ℓ L k : ℝ) ≤ L := fun k => by
      exact_mod_cast (min_le_right _ _ : cellEnd ℓ L k ≤ L)
    have hεN : ((ℓ : ℝ) - 1) = ε * N := by simp only [ε]; field_simp
    have hlir : (ln i : ℝ) ≤ ℓ := by exact_mod_cast hli
    have hljr : (ln j : ℝ) ≤ ℓ := by exact_mod_cast hlj
    have h := cellBound hq hσ hll hdi C hG hC (A i) (A j) (ln i) (ln j) N θ ε s hN hθ hs
      (by simp only [A]; push_cast; have := (Nat.cast_nonneg (cellEnd ℓ L i) : (0:ℝ) ≤ _); linarith)
      (by rw [eAi]; have := hLr (i + 1); linarith)
      (by linarith)
      (by simp only [A]; push_cast; have := (Nat.cast_nonneg (cellEnd ℓ L j) : (0:ℝ) ≤ _); linarith)
      (by rw [eAj]; have := hLr (j + 1); linarith)
      (by linarith) α β
    refine h.trans ?_
    have h1 : Real.sqrt (largeSieveBound (ln i) ((q : ℝ) / G ^ 2)) *
        Real.sqrt (largeSieveBound (ln j) ((q : ℝ) / G ^ 2)) ≤ Λ := by
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
      have hδ : (0 : ℝ) < (q : ℝ) / G ^ 2 := by positivity
      calc _ ≤ Real.sqrt Λ * Real.sqrt Λ := by
            gcongr
            · exact largeSieveBound_mono hli _
            · exact largeSieveBound_mono hlj _
        _ = Λ := Real.mul_self_sqrt (largeSieveBound_nonneg ℓ hδ)
    have := l2I_nonneg (A i) (ln i) α
    have := l2I_nonneg (A j) (ln j) β
    have hE : 0 ≤ E * (2 / G) := by positivity
    calc E * (2 / G) * Real.sqrt (largeSieveBound (ln i) ((q : ℝ) / G ^ 2)) *
          Real.sqrt (largeSieveBound (ln j) ((q : ℝ) / G ^ 2)) * l2I (A i) (ln i) α *
          l2I (A j) (ln j) β
        = E * (2 / G) * (Real.sqrt (largeSieveBound (ln i) ((q : ℝ) / G ^ 2)) *
          Real.sqrt (largeSieveBound (ln j) ((q : ℝ) / G ^ 2))) *
          (l2I (A i) (ln i) α * l2I (A j) (ln j) β) := by ring
      _ ≤ _ := by gcongr
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => hcell i hi j hj))).trans ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hA := sum_l2_cells M ℓ L P hPℓ α
  have hB := sum_l2_cells M ℓ L P hPℓ β
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hδ : (0 : ℝ) < (q : ℝ) / G ^ 2 := by positivity
  have hΛ : 0 ≤ Λ := largeSieveBound_nonneg ℓ hδ
  have hK : 0 ≤ E * (2 / G) * Λ := by positivity
  have h0 : 0 ≤ ∑ i ∈ Finset.range P, l2I (A i) (ln i) α :=
    Finset.sum_nonneg fun i _ => l2I_nonneg _ _ _
  have h0' : 0 ≤ ∑ i ∈ Finset.range P, l2I (A i) (ln i) β :=
    Finset.sum_nonneg fun i _ => l2I_nonneg _ _ _
  have hP : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc E * (2 / G) * Λ * ((∑ i ∈ Finset.range P, l2I (A i) (ln i) α) *
        ∑ i ∈ Finset.range P, l2I (A i) (ln i) β)
      ≤ E * (2 / G) * Λ * ((Real.sqrt P * l2I M L α) * (Real.sqrt P * l2I M L β)) := by
        have := l2I_nonneg M L α
        have := Real.sqrt_nonneg (P : ℝ)
        gcongr
    _ = E * (2 / G) * Λ * P * l2I M L α * l2I M L β := by
        conv_rhs => rw [← hP]
        ring

/-- The unweighted block `∑_γ γ⁻¹ ∑ α β S`. -/
theorem blockOne {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (M : ℤ) (L : ℕ) (α β : ℤ → ℂ) :
    ‖∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          α m * β n * kloostermanSum q σ σ m n γ * 1‖ ≤
      (2 / G) * largeSieveBound L ((q : ℝ) / G ^ 2) * l2I M L α * l2I M L β := by
  have hW : (0 : ℝ) ≤ 2 / G := by positivity
  have key := bilinKl_series (ι := Unit) hq hσ hll hdi C (fun γ hγ => (hC γ hγ).2) M M L L α β
    (fun γ => (((1 : ℝ) / γ : ℝ) : ℂ)) (2 / G) hW
    (fun γ hγ => by
      obtain ⟨h1, -⟩ := hC γ hγ
      have hγ0 : 0 < γ := by linarith
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ hγ0 hG]
      linarith)
    (fun _ => 1) (fun _ => zero_le_one) (summable_of_hasFiniteSupport (Set.toFinite _))
    (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => 1)
    (fun _ _ _ _ _ _ => by simp)
  refine key.trans (le_of_eq ?_)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hδ : (0 : ℝ) < (q : ℝ) / G ^ 2 := by positivity
  rw [tsum_fintype, Fintype.sum_unique, one_mul, mul_assoc (2 / G),
    Real.mul_self_sqrt (largeSieveBound_nonneg L hδ)]

/-- **Block with large argument.** -/
theorem blockB {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (M : ℤ) (L : ℕ) (N θ : ℝ) (hN : 0 < N)
    (hθ : 0 ≤ θ) (hI1 : N ≤ (M : ℝ) + 1) (hI2 : (M : ℝ) + L ≤ 2 * N)
    (P ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hPℓ : L ≤ P * ℓ) (α β : ℤ → ℂ) :
    ‖∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          α m * β n * kloostermanSum q σ σ m n γ * cosW θ m n γ‖ ≤
      (2 / G) * (Real.exp (2 * (16 * Real.pi * θ * N / G * (((ℓ : ℝ) - 1) / N))) * P *
          largeSieveBound ℓ ((q : ℝ) / G ^ 2) + largeSieveBound L ((q : ℝ) / G ^ 2)) *
        l2I M L α * l2I M L β := by
  set I := Finset.Icc (M + 1) (M + L)
  set f : ℝ → ℤ → ℤ → ℂ := fun γ m n => (((1 : ℝ) / γ : ℝ) : ℂ) *
    (α m * β n * kloostermanSum q σ σ m n γ)
  have hT : ∀ F : ℤ → ℤ → ℝ → ℂ, ∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
      ∑ m ∈ I, ∑ n ∈ I, α m * β n * kloostermanSum q σ σ m n γ * F m n γ =
      ∑ γ ∈ C, ∑ m ∈ I, ∑ n ∈ I, f γ m n * F m n γ := fun F => by
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    ring
  have hlin : ∑ γ ∈ C, ∑ m ∈ I, ∑ n ∈ I, f γ m n * cosW θ m n γ =
      (1 / 2 : ℂ) * (∑ γ ∈ C, ∑ m ∈ I, ∑ n ∈ I, f γ m n * expW 1 θ m n γ) +
      (1 / 2 : ℂ) * (∑ γ ∈ C, ∑ m ∈ I, ∑ n ∈ I, f γ m n * expW (-1) θ m n γ) -
      ∑ γ ∈ C, ∑ m ∈ I, ∑ n ∈ I, f γ m n * 1 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun n _ => ?_
    rw [cosW_eq]; ring
  rw [hT, hlin, ← hT, ← hT, ← hT]
  have h1 := cellsBound hq hσ hll hdi C hG hC M L N θ 1 hN hθ (by simp) hI1 hI2 P ℓ hℓ hPℓ α β
  have h2 := cellsBound hq hσ hll hdi C hG hC M L N θ (-1) hN hθ (by simp) hI1 hI2 P ℓ hℓ hPℓ
    α β
  have h3 := blockOne hq hσ hll hdi C hG hC M L α β
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) h3).trans ?_
  rw [norm_mul, norm_mul]
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [this]
  have := l2I_nonneg M L α
  have := l2I_nonneg M L β
  nlinarith [h1, h2]

end Goldbach1745928.V7.Spectral
