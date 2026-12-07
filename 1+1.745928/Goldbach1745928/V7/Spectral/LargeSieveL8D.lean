import Goldbach1745928.V7.Spectral.LargeSieveL8A
import Goldbach1745928.V7.Spectral.LargeSieveL8C
import Goldbach1745928.V7.Spectral.LargeSieveSigmaBlock

/-!
# L8d: one dyadic γ-block of the difference kernel `cosW θ − cosW 1`, `1 ≤ θ ≤ 2`

`‖∑_{γ∈C} ∑_{m,n∼N} ā_m a_n γ⁻¹ S (cosW θ − cosW 1)‖ ≤ (θ−1)(1 + 16πN/G) blockMaj q N 2 G ‖a‖²`.
Far blocks (`32πN ≤ G`) by `blockAD`, medium blocks by `blockMD`.
-/

noncomputable section

open Finset ComplexConjugate AnalyticNumberTheory.LargeSieve

namespace Goldbach1745928.V7.Spectral

theorem blockD_le {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (N θ : ℝ) (hN : 1 / 2 ≤ N) (hθ1 : 1 ≤ θ) (hθ2 : θ ≤ 2)
    (a : ℕ → ℂ) :
    ‖∑ γ ∈ C, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * (cosW θ m n γ - cosW 1 m n γ))‖ ≤
      (θ - 1) * ((1 + 16 * Real.pi * N / G) * blockMaj q N 2 G) * l2sq N a := by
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
  have hconv : ∑ γ ∈ C, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * (cosW θ m n γ - cosW 1 m n γ)) =
      ∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) * ∑ m ∈ I, ∑ n ∈ I,
        α m * β n * kloostermanSum q σ σ m n γ * (cosW θ m n γ - cosW 1 m n γ) := by
    refine Finset.sum_congr rfl fun γ _ => ?_
    set D : ℤ → ℤ → ℂ := fun z w => cosW θ z w γ - cosW 1 z w γ
    have e1 := sum_dyadic_eq N hN0 (fun z => ∑ n ∈ dyadic N, α z * β n *
      ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z n γ * D z n))
    have e2 : ∀ z : ℤ, ∑ n ∈ dyadic N, α z * β n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z n γ * D z n) =
        ∑ w ∈ I, α z * β w *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z w γ * D z w) := fun z =>
      sum_dyadic_eq N hN0 (fun w => α z * β w *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z w γ * D z w))
    simp only [α, β, Int.toNat_natCast] at e1 e2
    simp only [D] at e1 e2 ⊢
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
  rw [← hl2]
  set X := 16 * Real.pi * 2 * N with hX
  have hX0 : 0 < X := by positivity
  set Y := X / G with hY
  have hYG : Y * G = X := by simp only [Y]; field_simp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlam : 0 ≤ lsLam q G := by unfold lsLam; positivity
  have hmaj : blockMaj q N 2 G = 2 * Real.exp 6 * ((6 * N + 2 * (Y * G) / G) / G +
      3 * lsLam q G * (Y * G) * min 1 ((Y * G) / G) / q) := by
    rw [hYG]; rfl
  have hB0 : 0 ≤ blockMaj q N 2 G := by
    unfold blockMaj
    have : 0 ≤ min 1 ((16 * Real.pi * 2 * N) / G) := le_min zero_le_one (by positivity)
    positivity
  have hfac : 16 * Real.pi * N / G * blockMaj q N 2 G ≤
      (1 + 16 * Real.pi * N / G) * blockMaj q N 2 G := by nlinarith
  have hl0 := l2I_nonneg M L α
  have hl0' := l2I_nonneg M L β
  have hll0 : 0 ≤ l2I M L α * l2I M L β := mul_nonneg hl0 hl0'
  have hθ0 : 0 ≤ θ - 1 := by linarith
  have hΛ := fun L' : ℕ => largeSieveBound_eq L' q G
  rcases le_or_gt X G with hXG | hXG
  · -- far block
    have h := blockAD hq hσ hll hdi C hG hC M L N θ hN0' hθ1 hIm
      (by have : 16 * Real.pi * θ * N ≤ X := by rw [hX]; gcongr
          linarith) α β
    refine h.trans ?_
    have hΛn : 0 ≤ largeSieveBound L ((q : ℝ) / G ^ 2) := by rw [hΛ]; positivity
    have hY1 : Y ≤ 1 := by simp only [Y]; rw [div_le_one hG]; exact hXG
    have hnum := blockA_numerics hq hN hG (by positivity) hY1 hlam (Nat.cast_nonneg L) hL3
    rw [← hmaj] at hnum
    have hθY : 2 * θ * (16 * Real.pi * N / G) ^ 2 ≤ Y ^ 2 := by
      have : Y = 2 * (16 * Real.pi * N / G) := by simp only [Y, X]; ring
      rw [this]
      have : 0 ≤ (16 * Real.pi * N / G) ^ 2 := by positivity
      nlinarith
    calc 2 * (θ - 1) * θ * (16 * Real.pi * N / G) ^ 2 * (2 / G) *
          Real.sqrt (largeSieveBound L ((q : ℝ) / G ^ 2)) *
          Real.sqrt (largeSieveBound L ((q : ℝ) / G ^ 2)) * l2I M L α * l2I M L β
        = (θ - 1) * (2 * θ * (16 * Real.pi * N / G) ^ 2 * (2 / G) *
          largeSieveBound L ((q : ℝ) / G ^ 2)) * (l2I M L α * l2I M L β) := by
          rw [mul_assoc (2 * (θ - 1) * θ * (16 * Real.pi * N / G) ^ 2 * (2 / G)),
            Real.mul_self_sqrt hΛn]; ring
      _ ≤ (θ - 1) * (Y ^ 2 * (2 / G) * (L + lsLam q G * (G ^ 2 / q))) *
          (l2I M L α * l2I M L β) := by
          rw [hΛ]; gcongr
      _ ≤ (θ - 1) * blockMaj q N 2 G * (l2I M L α * l2I M L β) := by gcongr
      _ ≤ (θ - 1) * ((1 + 16 * Real.pi * N / G) * blockMaj q N 2 G) * (l2I M L α * l2I M L β) := by
          gcongr; nlinarith [show 0 ≤ 16 * Real.pi * N / G by positivity]
      _ = _ := by ring
  · -- medium block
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
    have h := blockMD hq hσ hll hdi C hG hC M L N hN0' hI1 hI2 P ℓ hℓ1 hPℓ α β hθ1
    refine h.trans ?_
    set E := Real.exp (2 * (16 * Real.pi * θ * N / G * (((ℓ : ℝ) - 1) / N)))
    have hE : E ≤ Real.exp 6 := by
      apply Real.exp_le_exp.mpr
      have hθY : 16 * Real.pi * θ * N / G ≤ Y := by
        simp only [Y, X]; gcongr
      have hl1 : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by
        have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
        linarith
      have h1 : 16 * Real.pi * θ * N / G * ((ℓ : ℝ) - 1) ≤ L := by
        calc 16 * Real.pi * θ * N / G * ((ℓ : ℝ) - 1) ≤ P * (L / P) :=
              mul_le_mul (hθY.trans hPY) hℓ hl1 (by positivity)
          _ = L := by field_simp
      have : 16 * Real.pi * θ * N / G * (((ℓ : ℝ) - 1) / N) ≤ 3 := by
        rw [← mul_div_assoc, div_le_iff₀ hN0']; linarith
      linarith
    have hnum := blockB_numerics hq hN hG hY1 hlam (Nat.cast_nonneg L) hL3 hE (Real.exp_pos _).le
      hPℓr hP2
    rw [← hmaj] at hnum
    have hmed : medMaj q G N θ P ℓ ≤ 16 * Real.pi * N / G * blockMaj q N 2 G := by
      unfold medMaj
      rw [hΛ]
      have hx : 0 ≤ (L : ℝ) + lsLam q G * (G ^ 2 / q) := by positivity
      have h2 : E * (2 / G) * (ℓ + lsLam q G * (G ^ 2 / q)) * P ≤ blockMaj q N 2 G := by
        refine le_trans ?_ hnum
        have : 0 ≤ 2 / G * (L + lsLam q G * (G ^ 2 / q)) := by positivity
        have e : E * (2 / G) * (ℓ + lsLam q G * (G ^ 2 / q)) * P =
            2 / G * (E * P * (ℓ + lsLam q G * (G ^ 2 / q))) := by ring
        rw [e, mul_add]
        linarith
      have h8 : 0 ≤ 8 * Real.pi / G * (2 * N) := by positivity
      calc 8 * Real.pi / G * (E * (2 / G) * (ℓ + lsLam q G * (G ^ 2 / q)) * P * (2 * N))
          = 8 * Real.pi / G * (2 * N) * (E * (2 / G) * (ℓ + lsLam q G * (G ^ 2 / q)) * P) := by
            ring
        _ ≤ 8 * Real.pi / G * (2 * N) * blockMaj q N 2 G := mul_le_mul_of_nonneg_left h2 h8
        _ = _ := by ring
    calc (θ - 1) * (medMaj q G N θ P ℓ * l2I M L α * l2I M L β)
        = (θ - 1) * medMaj q G N θ P ℓ * (l2I M L α * l2I M L β) := by ring
      _ ≤ (θ - 1) * ((1 + 16 * Real.pi * N / G) * blockMaj q N 2 G) * (l2I M L α * l2I M L β) := by
          gcongr; exact hmed.trans hfac
      _ = _ := by ring

end Goldbach1745928.V7.Spectral
