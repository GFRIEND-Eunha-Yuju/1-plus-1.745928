import Goldbach1745928.V7.Spectral.LargeSieveSigmaDef

/-!
# One dyadic γ-block of the cosine-weighted Kloosterman form (owner: spec1)

`‖∑_{γ∈C} ∑_{m,n∼N} ā_m a_n γ⁻¹ S(m,n;γ)(cos(4π√(mn)θ/γ) − 1)‖ ≤ blockMaj q N θ G ‖a‖²`
for `γ ∈ [G/2, G]`, from `blockA` (`X ≤ G`) and `blockB` (`X > G`, `P = ⌈X/G⌉`,
`ℓ = max 1 ⌈L/P⌉`), `X = 16πθN`.
-/

noncomputable section

open Finset ComplexConjugate AnalyticNumberTheory.LargeSieve

namespace Goldbach1745928.V7.Spectral

lemma sum_dyadic_eq {E : Type*} [AddCommMonoid E] (N : ℝ) (hN : 0 ≤ N) (F : ℤ → E) :
    ∑ m ∈ dyadic N, F (m : ℤ) =
      ∑ z ∈ Finset.Icc ((⌊N⌋₊ : ℤ) + 1) ((⌊N⌋₊ : ℤ) + ((⌊2 * N⌋₊ - ⌊N⌋₊ : ℕ) : ℤ)), F z := by
  have hle : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_le_floor (by linarith)
  refine Finset.sum_nbij' (fun m => (m : ℤ)) (fun z => z.toNat) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [dyadic, Finset.mem_Ioc] at hm
    simp only [Finset.mem_Icc]
    push_cast [Nat.cast_sub hle]
    omega
  · intro z hz
    simp only [Finset.mem_Icc] at hz
    push_cast [Nat.cast_sub hle] at hz
    simp only [dyadic, Finset.mem_Ioc]
    omega
  · intro m _; simp
  · intro z hz
    simp only [Finset.mem_Icc] at hz
    show ((z.toNat : ℕ) : ℤ) = z
    omega
  · intro m _; rfl

lemma l2sq_eq (N : ℝ) (hN : 0 ≤ N) (a : ℕ → ℂ) :
    l2sq N a = (l2I (⌊N⌋₊ : ℤ) (⌊2 * N⌋₊ - ⌊N⌋₊) (fun z => a z.toNat)) ^ 2 := by
  unfold l2I l2sq
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  have := sum_dyadic_eq N hN (fun z => ‖a z.toNat‖ ^ 2)
  simpa using this

lemma l2I_conj (M : ℤ) (L : ℕ) (a : ℤ → ℂ) :
    l2I M L (fun z => conj (a z)) = l2I M L a := by
  unfold l2I; simp

/-- Numerics of the large-argument case. -/
lemma blockB_numerics {q : ℕ} (hq : 1 ≤ q) {N G Y lam L E : ℝ} {P ℓ : ℕ} (hN : 1 / 2 ≤ N)
    (hG : 0 < G) (hY : 1 < Y) (hlam : 0 ≤ lam) (hL0 : 0 ≤ L) (hL : L ≤ 3 * N)
    (hE : E ≤ Real.exp 6) (hE0 : 0 ≤ E) (hPℓ : (P : ℝ) * ℓ ≤ L + P) (hP : (P : ℝ) ≤ 2 * Y) :
    (2 / G) * (E * P * (ℓ + lam * (G ^ 2 / q)) + (L + lam * (G ^ 2 / q))) ≤
      2 * Real.exp 6 * ((6 * N + 2 * (Y * G) / G) / G + 3 * lam * (Y * G) * min 1 ((Y * G) / G) / q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have he6 : 1 ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  have hmin : min 1 ((Y * G) / G) = 1 := by
    rw [mul_div_assoc, div_self hG.ne', mul_one]; exact min_eq_left hY.le
  have hYG : 2 * (Y * G) / G = 2 * Y := by field_simp
  rw [hmin, hYG]
  have hG2 : 0 ≤ lam * (G ^ 2 / q) := by positivity
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have h1 : E * P * (ℓ + lam * (G ^ 2 / q)) ≤ Real.exp 6 * (3 * N + 2 * Y + 2 * Y * (lam * (G ^ 2 / q))) := by
    have : (P : ℝ) * (ℓ + lam * (G ^ 2 / q)) ≤ 3 * N + 2 * Y + 2 * Y * (lam * (G ^ 2 / q)) := by
      nlinarith
    calc E * P * (ℓ + lam * (G ^ 2 / q)) = E * (P * (ℓ + lam * (G ^ 2 / q))) := by ring
      _ ≤ Real.exp 6 * (3 * N + 2 * Y + 2 * Y * (lam * (G ^ 2 / q))) := by
        apply mul_le_mul hE this (by positivity) (by positivity)
  have h2 : L + lam * (G ^ 2 / q) ≤ Real.exp 6 * (3 * N + Y * (lam * (G ^ 2 / q))) := by
    have : L + lam * (G ^ 2 / q) ≤ 3 * N + Y * (lam * (G ^ 2 / q)) := by nlinarith
    have h0 : 0 ≤ 3 * N + Y * (lam * (G ^ 2 / q)) := by nlinarith
    nlinarith
  have hsum : E * P * (ℓ + lam * (G ^ 2 / q)) + (L + lam * (G ^ 2 / q)) ≤
      Real.exp 6 * (6 * N + 2 * Y + 3 * Y * (lam * (G ^ 2 / q))) := by nlinarith
  calc (2 / G) * (E * P * (ℓ + lam * (G ^ 2 / q)) + (L + lam * (G ^ 2 / q)))
      ≤ (2 / G) * (Real.exp 6 * (6 * N + 2 * Y + 3 * Y * (lam * (G ^ 2 / q)))) := by
        gcongr
    _ = 2 * Real.exp 6 * ((6 * N + 2 * Y) / G + 3 * lam * (Y * G) * 1 / q) := by
        field_simp

/-- Numerics of the small-argument case. -/
lemma blockA_numerics {q : ℕ} (hq : 1 ≤ q) {N G Y lam L : ℝ} (hN : 1 / 2 ≤ N)
    (hG : 0 < G) (hY0 : 0 ≤ Y) (hY : Y ≤ 1) (hlam : 0 ≤ lam) (_hL0 : 0 ≤ L) (hL : L ≤ 3 * N) :
    Y ^ 2 * (2 / G) * (L + lam * (G ^ 2 / q)) ≤
      2 * Real.exp 6 * ((6 * N + 2 * (Y * G) / G) / G + 3 * lam * (Y * G) * min 1 ((Y * G) / G) / q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have he6 : 1 ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  have hmin : min 1 ((Y * G) / G) = Y := by
    rw [mul_div_assoc, div_self hG.ne', mul_one]; exact min_eq_right hY
  have hYG : 2 * (Y * G) / G = 2 * Y := by field_simp
  rw [hmin, hYG]
  have hY2 : Y ^ 2 ≤ 1 := by nlinarith
  have e : Y ^ 2 * (2 / G) * (L + lam * (G ^ 2 / q)) =
      2 * (Y ^ 2 * L) / G + 2 * lam * (Y * G) * Y / q := by
    field_simp
  rw [e]
  have h1 : 2 * (Y ^ 2 * L) / G ≤ 2 * Real.exp 6 * ((6 * N + 2 * Y) / G) := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hG.le
    have : Y ^ 2 * L ≤ 3 * N := by nlinarith
    nlinarith
  have h2 : 2 * lam * (Y * G) * Y / q ≤ 2 * Real.exp 6 * (3 * lam * (Y * G) * Y / q) := by
    have : 0 ≤ lam * (Y * G) * Y / q := by positivity
    have e2 : 2 * lam * (Y * G) * Y / q = 2 * (lam * (Y * G) * Y / q) := by ring
    have e3 : 2 * Real.exp 6 * (3 * lam * (Y * G) * Y / q) =
        6 * Real.exp 6 * (lam * (Y * G) * Y / q) := by ring
    rw [e2, e3]; nlinarith
  nlinarith

/-- **One dyadic block.** -/
theorem block_le {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (N θ : ℝ) (hN : 1 / 2 ≤ N) (hθ : 0 < θ) (a : ℕ → ℂ) :
    ‖∑ γ ∈ C, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * cosW θ m n γ)‖ ≤
      blockMaj q N θ G * l2sq N a := by
  have hN0 : 0 ≤ N := by linarith
  have hN0' : 0 < N := by linarith
  set M : ℤ := (⌊N⌋₊ : ℤ)
  set L : ℕ := ⌊2 * N⌋₊ - ⌊N⌋₊
  set α : ℤ → ℂ := fun z => conj (a z.toNat)
  set β : ℤ → ℂ := fun z => a z.toNat
  set I := Finset.Icc (M + 1) (M + L)
  have hle : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_le_floor (by linarith)
  have hML : (M : ℝ) + L = ⌊2 * N⌋₊ := by
    simp only [M, L]; push_cast [Nat.cast_sub hle]; ring
  have hI1 : N ≤ (M : ℝ) + 1 := by simp only [M]; push_cast; exact (Nat.lt_floor_add_one N).le
  have hI2 : (M : ℝ) + L ≤ 2 * N := by rw [hML]; exact Nat.floor_le (by linarith)
  have hL3 : (L : ℝ) ≤ 3 * N := by
    have h1 : (M : ℝ) + 1 > N := by simp only [M]; push_cast; exact Nat.lt_floor_add_one N
    linarith
  have hIm : ∀ m ∈ I, 0 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * N := by
    intro m hm
    simp only [I, Finset.mem_Icc] at hm
    have h1 : (M : ℝ) + 1 ≤ m := by exact_mod_cast hm.1
    have h2 : (m : ℝ) ≤ M + L := by exact_mod_cast hm.2
    have : (0 : ℝ) ≤ M := by simp only [M]; positivity
    constructor <;> linarith
  -- rewrite the form over ℤ
  have hconv : ∑ γ ∈ C, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * cosW θ m n γ) =
      ∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) * ∑ m ∈ I, ∑ n ∈ I,
        α m * β n * kloostermanSum q σ σ m n γ * cosW θ m n γ := by
    refine Finset.sum_congr rfl fun γ _ => ?_
    have e1 := sum_dyadic_eq N hN0 (fun z => ∑ n ∈ dyadic N, α z * β n *
      ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z n γ * cosW θ z n γ))
    have e2 : ∀ z : ℤ, ∑ n ∈ dyadic N, α z * β n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z n γ * cosW θ z n γ) =
        ∑ w ∈ I, α z * β w *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z w γ * cosW θ z w γ) := fun z =>
      sum_dyadic_eq N hN0 (fun w => α z * β w *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z w γ * cosW θ z w γ))
    simp only [α, β, Int.toNat_natCast] at e1 e2
    rw [e1]
    simp only [α, β] at e2 ⊢
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [hconv]
  have hl2 : l2I M L α * l2I M L β = l2sq N a := by
    rw [l2sq_eq N hN0 a]
    simp only [α, l2I_conj]
    ring
  set X := 16 * Real.pi * θ * N with hX
  have hX0 : 0 < X := by positivity
  set Y := X / G with hY
  have hYG : Y * G = X := by simp only [Y]; field_simp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlam : 0 ≤ lsLam q G := by unfold lsLam; positivity
  have hmaj : blockMaj q N θ G = 2 * Real.exp 6 * ((6 * N + 2 * (Y * G) / G) / G +
      3 * lsLam q G * (Y * G) * min 1 ((Y * G) / G) / q) := by
    rw [hYG]; rfl
  rw [hmaj, ← hl2]
  have hl0 := l2I_nonneg M L α
  have hl0' := l2I_nonneg M L β
  have hΛ := fun L' : ℕ => largeSieveBound_eq L' q G
  rcases le_or_gt X G with hXG | hXG
  · -- small argument
    have h := blockA hq hσ hll hdi C hG hC M L N θ hN0' (by linarith) hIm (by rw [← hX]; exact hXG)
      α β
    rw [← hX] at h
    refine h.trans ?_
    have hΛn : 0 ≤ largeSieveBound L ((q : ℝ) / G ^ 2) := by rw [hΛ]; positivity
    rw [mul_assoc ((X / G) ^ 2 * (2 / G)), Real.mul_self_sqrt hΛn, hΛ]
    have hY1 : Y ≤ 1 := by simp only [Y]; rw [div_le_one hG]; exact hXG
    have := blockA_numerics hq hN hG (by positivity) hY1 hlam (Nat.cast_nonneg L) hL3
    calc Y ^ 2 * (2 / G) * (L + lsLam q G * (G ^ 2 / q)) * l2I M L α * l2I M L β
        = Y ^ 2 * (2 / G) * (L + lsLam q G * (G ^ 2 / q)) * (l2I M L α * l2I M L β) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (mul_nonneg hl0 hl0')
  · -- large argument
    have hY1 : 1 < Y := by simp only [Y]; rw [one_lt_div hG]; exact hXG
    set P : ℕ := ⌈Y⌉₊
    have hPY : Y ≤ P := Nat.le_ceil Y
    have hP1 : 1 ≤ P := by
      have : (1 : ℝ) < P := lt_of_lt_of_le hY1 hPY
      exact_mod_cast this.le
    have hPr : (0 : ℝ) < P := by exact_mod_cast hP1
    have hP2 : (P : ℝ) ≤ 2 * Y := by
      have h0 : (P : ℝ) < Y + 1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Y)
      linarith
    set ℓ : ℕ := max 1 ⌈(L : ℝ) / P⌉₊
    have hℓ1 : 1 ≤ ℓ := le_max_left _ _
    have hℓ : (ℓ : ℝ) - 1 ≤ L / P := by
      rcases le_total ⌈(L : ℝ) / P⌉₊ 1 with h | h
      · have : ℓ = 1 := max_eq_left h
        rw [this]; simp; positivity
      · have : ℓ = ⌈(L : ℝ) / P⌉₊ := max_eq_right h
        rw [this]
        have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ L / P); linarith
    have hPℓ : L ≤ P * ℓ := by
      have h1 : (L : ℝ) / P ≤ ℓ := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
      have : (L : ℝ) ≤ P * ℓ := by rw [div_le_iff₀ hPr] at h1; linarith
      exact_mod_cast this
    have hPℓr : (P : ℝ) * ℓ ≤ L + P := by
      have : (P : ℝ) * ((ℓ : ℝ) - 1) ≤ L := by
        calc (P : ℝ) * ((ℓ : ℝ) - 1) ≤ P * (L / P) := by gcongr
          _ = L := by field_simp
      linarith
    have h := blockB hq hσ hll hdi C hG hC M L N θ hN0' (by linarith) hI1 hI2 P ℓ hℓ1 hPℓ α β
    rw [← hX, hΛ, hΛ] at h
    refine h.trans ?_
    set E := Real.exp (2 * (X / G * (((ℓ : ℝ) - 1) / N)))
    have hE : E ≤ Real.exp 6 := by
      apply Real.exp_le_exp.mpr
      have h1 : X / G * ((ℓ : ℝ) - 1) ≤ L := by
        calc X / G * ((ℓ : ℝ) - 1) ≤ P * (L / P) := by
              have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
              apply mul_le_mul hPY hℓ (by linarith) (by positivity)
          _ = L := by field_simp
      have : X / G * (((ℓ : ℝ) - 1) / N) ≤ 3 := by
        rw [← mul_div_assoc, div_le_iff₀ hN0']; linarith
      linarith
    have := blockB_numerics hq hN hG hY1 hlam (Nat.cast_nonneg L) hL3 hE (Real.exp_pos _).le
      hPℓr hP2
    calc 2 / G * (E * P * (ℓ + lsLam q G * (G ^ 2 / q)) + (L + lsLam q G * (G ^ 2 / q))) *
          l2I M L α * l2I M L β
        = 2 / G * (E * P * (ℓ + lsLam q G * (G ^ 2 / q)) + (L + lsLam q G * (G ^ 2 / q))) *
          (l2I M L α * l2I M L β) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (mul_nonneg hl0 hl0')

end Goldbach1745928.V7.Spectral
