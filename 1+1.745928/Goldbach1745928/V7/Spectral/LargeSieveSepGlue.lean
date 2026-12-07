import Goldbach1745928.V7.Spectral.LargeSieveGlue

/-!
# Bilinear Kloosterman large sieve: two intervals, series of separated weights (owner: spec1)

* `bilinKl_conj2`: `m ∈ (M₁, M₁+N₁]`, `n ∈ (M₂, M₂+N₂]` (different intervals), bound
  `W √Λ(N₁) √Λ(N₂) ‖α‖ ‖β‖`.
* `bilinKl_series`: weights `F(m,n,γ) = ∑ᵢ cᵢ uᵢ(m) vᵢ(n) wᵢ(γ)` with `cᵢ ≥ 0` summable and
  `|u|,|v|,|w| ≤ 1`: bound `(∑ cᵢ) W √Λ(N₁) √Λ(N₂) ‖α‖ ‖β‖`.
-/

noncomputable section

open Finset AnalyticNumberTheory.LargeSieve

namespace Goldbach1745928.V7.Spectral

lemma bilin_expand2 {q : ℕ} {σ : SL2R} (hdi : DiagInt q σ) (M₁ M₂ : ℤ) (N₁ N₂ : ℕ)
    (α β : ℤ → ℂ) (γ : ℝ) :
    ∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + N₁), ∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + N₂),
        α m * β n * kloostermanSum q σ σ m n γ =
      ∑ p ∈ repsFin hdi γ, expSum M₁ N₁ α (p.1 / γ) * expSum M₂ N₂ β (p.2 / γ) := by
  unfold expSum
  simp_rw [Finset.sum_mul_sum, kloostermanSum_eq_sum hdi, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [charReal_eq_eAdd, charReal_eq_eAdd]
  have : eAdd (((m : ℝ) * p.1 + (n : ℝ) * p.2) / γ) =
      eAdd ((m : ℝ) * (p.1 / γ)) * eAdd ((n : ℝ) * (p.2 / γ)) := by
    rw [← Kl.eAdd_add]; congr 1; ring
  rw [this]; ring

/-- `‖·‖₂` on an interval. -/
def l2I (M : ℤ) (N : ℕ) (α : ℤ → ℂ) : ℝ :=
  Real.sqrt (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖α n‖ ^ 2)

lemma l2I_nonneg (M : ℤ) (N : ℕ) (α : ℤ → ℂ) : 0 ≤ l2I M N α := Real.sqrt_nonneg _

/-- **Bilinear Kloosterman large sieve, two intervals.** -/
theorem bilinKl_conj2 {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ}
    (hC : ∀ γ ∈ C, γ ≤ G) (M₁ M₂ : ℤ) (N₁ N₂ : ℕ) (α β : ℤ → ℂ) (w : ℝ → ℂ) (W : ℝ)
    (hw : ∀ γ, ‖w γ‖ ≤ W) :
    ‖∑ γ ∈ C, w γ *
        ∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + N₁), ∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + N₂),
          α m * β n * kloostermanSum q σ σ m n γ‖ ≤
      W * Real.sqrt (largeSieveBound N₁ ((q : ℝ) / G ^ 2)) *
        Real.sqrt (largeSieveBound N₂ ((q : ℝ) / G ^ 2)) * l2I M₁ N₁ α * l2I M₂ N₂ β := by
  set S := C.sigma (fun γ => repsFin hdi γ)
  set Λ₁ := largeSieveBound N₁ ((q : ℝ) / G ^ 2)
  set Λ₂ := largeSieveBound N₂ ((q : ℝ) / G ^ 2)
  have hW : 0 ≤ W := (norm_nonneg _).trans (hw 0)
  have hΛ₁ : 0 ≤ Λ₁ := largeSieveBound_nonneg' N₁ q G
  have hΛ₂ : 0 ≤ Λ₂ := largeSieveBound_nonneg' N₂ q G
  have hS : RepFamily q σ G S := by
    intro x hx
    rw [Finset.mem_sigma] at hx
    exact ⟨hC _ hx.1, (Set.Finite.mem_toFinset _).mp hx.2⟩
  set A : (Σ _ : ℝ, ℝ × ℝ) → ℝ := fun x => ‖expSum M₁ N₁ α (ptL x)‖
  set B : (Σ _ : ℝ, ℝ × ℝ) → ℝ := fun x => ‖expSum M₂ N₂ β (ptR x)‖
  have step1 : ‖∑ γ ∈ C, w γ *
        ∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + N₁), ∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + N₂),
          α m * β n * kloostermanSum q σ σ m n γ‖ ≤ W * ∑ x ∈ S, A x * B x := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
    rw [norm_mul, bilin_expand2 hdi]
    refine mul_le_mul (hw γ) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_))
      (norm_nonneg _) hW
    rw [norm_mul]; rfl
  have step2 := Real.sum_mul_le_sqrt_mul_sqrt S A B
  have hA : ∑ x ∈ S, A x ^ 2 ≤ Λ₁ * ∑ n ∈ Finset.Icc (M₁ + 1) (M₁ + N₁), ‖α n‖ ^ 2 :=
    conjLargeSieveL hq hσ hll S hS M₁ N₁ α
  have hB : ∑ x ∈ S, B x ^ 2 ≤ Λ₂ * ∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + N₂), ‖β n‖ ^ 2 :=
    conjLargeSieveR hq hσ hll S hS M₂ N₂ β
  refine step1.trans ?_
  have e : Real.sqrt Λ₁ * Real.sqrt Λ₂ * l2I M₁ N₁ α * l2I M₂ N₂ β =
      Real.sqrt (Λ₁ * ∑ n ∈ Finset.Icc (M₁ + 1) (M₁ + N₁), ‖α n‖ ^ 2) *
        Real.sqrt (Λ₂ * ∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + N₂), ‖β n‖ ^ 2) := by
    unfold l2I
    rw [Real.sqrt_mul hΛ₁, Real.sqrt_mul hΛ₂]; ring
  rw [show W * Real.sqrt Λ₁ * Real.sqrt Λ₂ * l2I M₁ N₁ α * l2I M₂ N₂ β =
    W * (Real.sqrt Λ₁ * Real.sqrt Λ₂ * l2I M₁ N₁ α * l2I M₂ N₂ β) by ring, e]
  refine mul_le_mul_of_nonneg_left (step2.trans ?_) hW
  exact mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

/-- **Series of separated weights.** -/
theorem bilinKl_series_aux {ι : Type*} {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ}
    (hC : ∀ γ ∈ C, γ ≤ G) (M₁ M₂ : ℤ) (N₁ N₂ : ℕ) (α β : ℤ → ℂ) (ω : ℝ → ℂ) (W : ℝ)
    (hω : ∀ γ, ‖ω γ‖ ≤ W) (c : ι → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc : Summable c)
    (u v : ι → ℤ → ℂ) (w : ι → ℝ → ℂ) (hu : ∀ i m, ‖u i m‖ ≤ 1) (hv : ∀ i n, ‖v i n‖ ≤ 1)
    (hw : ∀ i γ, ‖w i γ‖ ≤ 1) (F : ℤ → ℤ → ℝ → ℂ)
    (hF : ∀ γ ∈ C, ∀ m ∈ Finset.Icc (M₁ + 1) (M₁ + N₁), ∀ n ∈ Finset.Icc (M₂ + 1) (M₂ + N₂),
      HasSum (fun i => (c i : ℂ) * u i m * v i n * w i γ) (F m n γ)) :
    ‖∑ γ ∈ C, ω γ *
        ∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + N₁), ∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + N₂),
          α m * β n * kloostermanSum q σ σ m n γ * F m n γ‖ ≤
      (∑' i, c i) * W * Real.sqrt (largeSieveBound N₁ ((q : ℝ) / G ^ 2)) *
        Real.sqrt (largeSieveBound N₂ ((q : ℝ) / G ^ 2)) * l2I M₁ N₁ α * l2I M₂ N₂ β := by
  set I₁ := Finset.Icc (M₁ + 1) (M₁ + N₁)
  set I₂ := Finset.Icc (M₂ + 1) (M₂ + N₂)
  set K := W * Real.sqrt (largeSieveBound N₁ ((q : ℝ) / G ^ 2)) *
        Real.sqrt (largeSieveBound N₂ ((q : ℝ) / G ^ 2)) * l2I M₁ N₁ α * l2I M₂ N₂ β
  set T : ι → ℂ := fun i => (c i : ℂ) * ∑ γ ∈ C, (ω γ * w i γ) *
      ∑ m ∈ I₁, ∑ n ∈ I₂, (α m * u i m) * (β n * v i n) * kloostermanSum q σ σ m n γ
  have hT : HasSum T (∑ γ ∈ C, ω γ * ∑ m ∈ I₁, ∑ n ∈ I₂,
      α m * β n * kloostermanSum q σ σ m n γ * F m n γ) := by
    have h1 : HasSum (fun i => ∑ γ ∈ C, ω γ * ∑ m ∈ I₁, ∑ n ∈ I₂,
        α m * β n * kloostermanSum q σ σ m n γ * ((c i : ℂ) * u i m * v i n * w i γ))
        (∑ γ ∈ C, ω γ * ∑ m ∈ I₁, ∑ n ∈ I₂,
          α m * β n * kloostermanSum q σ σ m n γ * F m n γ) :=
      hasSum_sum fun γ hγ => (hasSum_sum fun m hm => hasSum_sum fun n hn =>
        (hF γ hγ m hm n hn).mul_left _).mul_left _
    refine h1.congr_fun fun i => ?_
    simp only [T, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun n _ => ?_
    ring
  have hbd : ∀ i, ‖T i‖ ≤ c i * K := by
    intro i
    simp only [T]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 i)]
    refine mul_le_mul_of_nonneg_left ?_ (hc0 i)
    have hW : ∀ γ, ‖ω γ * w i γ‖ ≤ W := fun γ => by
      rw [norm_mul]
      have := hw i γ
      have h0 := norm_nonneg (ω γ)
      nlinarith [hω γ]
    refine (bilinKl_conj2 hq hσ hll hdi C hC M₁ M₂ N₁ N₂ (fun m => α m * u i m)
      (fun n => β n * v i n) (fun γ => ω γ * w i γ) W hW).trans ?_
    have hW0 : 0 ≤ W := (norm_nonneg _).trans (hω 0)
    simp only [K]
    have h1 : l2I M₁ N₁ (fun m => α m * u i m) ≤ l2I M₁ N₁ α := l2_mul_le I₁ α (u i) (hu i)
    have h2 : l2I M₂ N₂ (fun n => β n * v i n) ≤ l2I M₂ N₂ β := l2_mul_le I₂ β (v i) (hv i)
    have := l2I_nonneg M₁ N₁ (fun m => α m * u i m)
    have := l2I_nonneg M₂ N₂ (fun n => β n * v i n)
    have := l2I_nonneg M₁ N₁ α
    have := Real.sqrt_nonneg (largeSieveBound N₁ ((q : ℝ) / G ^ 2))
    have := Real.sqrt_nonneg (largeSieveBound N₂ ((q : ℝ) / G ^ 2))
    gcongr
  have := hT.norm_le_of_bounded (hc.hasSum.mul_right K) hbd
  refine this.trans (le_of_eq ?_)
  simp only [K]; ring

/-- `bilinKl_series` with all bounds required only on the summation ranges. -/
theorem bilinKl_series {ι : Type*} {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ}
    (hC : ∀ γ ∈ C, γ ≤ G) (M₁ M₂ : ℤ) (N₁ N₂ : ℕ) (α β : ℤ → ℂ) (ω : ℝ → ℂ) (W : ℝ)
    (hW : 0 ≤ W) (hω : ∀ γ ∈ C, ‖ω γ‖ ≤ W) (c : ι → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc : Summable c)
    (u v : ι → ℤ → ℂ) (w : ι → ℝ → ℂ)
    (hu : ∀ i, ∀ m ∈ Finset.Icc (M₁ + 1) (M₁ + N₁), ‖u i m‖ ≤ 1)
    (hv : ∀ i, ∀ n ∈ Finset.Icc (M₂ + 1) (M₂ + N₂), ‖v i n‖ ≤ 1)
    (hw : ∀ i, ∀ γ ∈ C, ‖w i γ‖ ≤ 1) (F : ℤ → ℤ → ℝ → ℂ)
    (hF : ∀ γ ∈ C, ∀ m ∈ Finset.Icc (M₁ + 1) (M₁ + N₁), ∀ n ∈ Finset.Icc (M₂ + 1) (M₂ + N₂),
      HasSum (fun i => (c i : ℂ) * u i m * v i n * w i γ) (F m n γ)) :
    ‖∑ γ ∈ C, ω γ *
        ∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + N₁), ∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + N₂),
          α m * β n * kloostermanSum q σ σ m n γ * F m n γ‖ ≤
      (∑' i, c i) * W * Real.sqrt (largeSieveBound N₁ ((q : ℝ) / G ^ 2)) *
        Real.sqrt (largeSieveBound N₂ ((q : ℝ) / G ^ 2)) * l2I M₁ N₁ α * l2I M₂ N₂ β := by
  classical
  set I₁ := Finset.Icc (M₁ + 1) (M₁ + N₁)
  set I₂ := Finset.Icc (M₂ + 1) (M₂ + N₂)
  have key := bilinKl_series_aux hq hσ hll hdi C hC M₁ M₂ N₁ N₂ α β
    (fun γ => if γ ∈ C then ω γ else 0) W
    (fun γ => by split_ifs with h; exacts [hω γ h, by simpa using hW]) c hc0 hc
    (fun i m => if m ∈ I₁ then u i m else 0) (fun i n => if n ∈ I₂ then v i n else 0)
    (fun i γ => if γ ∈ C then w i γ else 0)
    (fun i m => by split_ifs with h; exacts [hu i m h, by simp])
    (fun i n => by split_ifs with h; exacts [hv i n h, by simp])
    (fun i γ => by split_ifs with h; exacts [hw i γ h, by simp]) F
    (fun γ hγ m hm n hn => by
      have hm' : m ∈ I₁ := hm
      have hn' : n ∈ I₂ := hn
      simp only [hm', hn', hγ, if_true]; exact hF γ hγ m hm n hn)
  refine le_of_eq_of_le ?_ key
  congr 1
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [if_pos hγ]

end Goldbach1745928.V7.Spectral
