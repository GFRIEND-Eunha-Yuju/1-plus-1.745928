import Goldbach1745928.V7.Spectral.LargeSieveSigma

/-!
# Holomorphic part, large moduli: one dyadic block of `J_ℓ − [ℓ=1]x/2` (owner: spec1)

`besselJ ℓ x = ∑_k (-1)^k (x/2)^{2k+ℓ}/(k!(k+ℓ)!)`; removing the `k = 0` term when `ℓ = 1`,
every remaining term has degree `≥ 2`.  With `x/2 = (Y/2)·(G/2γ)·√(m/2N)·√(n/2N)`,
`Y = 16πN/G ≤ 1`, the weight separates and costs `∑_k c_k ≤ Y²/2`, so the block is
`≤ (Y²/G)(3N + λ(G)G²/q) ‖a‖²` (`remMaj`).
-/

noncomputable section

open Complex Finset ComplexConjugate AnalyticNumberTheory.LargeSieve

namespace Goldbach1745928.V7.Spectral

namespace HoloRem

/-- The real coefficient of the Bessel series. -/
def bT (ℓ : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  (-1) ^ k * (x / 2) ^ (2 * k + ℓ) / ((k.factorial : ℝ) * ((k + ℓ).factorial : ℝ))

lemma besselJ_term (ℓ : ℕ) (x : ℝ) (k : ℕ) :
    (-1 : ℂ) ^ k * ((x / 2 : ℝ) : ℂ) ^ (2 * (k : ℂ) + (ℓ : ℂ)) /
      ((k.factorial : ℂ) * Complex.Gamma ((k : ℂ) + (ℓ : ℂ) + 1)) = ((bT ℓ x k : ℝ) : ℂ) := by
  have e1 : (2 * (k : ℂ) + (ℓ : ℂ)) = ((2 * k + ℓ : ℕ) : ℂ) := by push_cast; ring
  have e2 : (k : ℂ) + (ℓ : ℂ) + 1 = ((k + ℓ : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [e1, e2, Complex.cpow_natCast, Complex.Gamma_nat_eq_factorial]
  unfold bT
  push_cast
  ring

lemma bT_abs_le (ℓ : ℕ) (x : ℝ) (k : ℕ) :
    |bT ℓ x k| ≤ |x / 2| ^ ℓ * ((x / 2) ^ 2) ^ k / (k.factorial : ℝ) := by
  unfold bT
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hkl : (1 : ℝ) ≤ (k + ℓ).factorial := by
    have : 1 ≤ (k + ℓ).factorial := Nat.factorial_pos _
    exact_mod_cast this
  rw [abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (mul_pos hk (by linarith))]
  have e : |x / 2| ^ (2 * k + ℓ) = |x / 2| ^ ℓ * ((x / 2) ^ 2) ^ k := by
    rw [pow_add, pow_mul, sq_abs]; ring
  rw [e]
  have h0 : 0 ≤ |x / 2| ^ ℓ * ((x / 2) ^ 2) ^ k := by positivity
  rw [div_le_div_iff₀ (by positivity) hk]
  have := mul_le_mul_of_nonneg_left hkl (mul_nonneg h0 hk.le)
  nlinarith

lemma bT_summable (ℓ : ℕ) (x : ℝ) : Summable (bT ℓ x) := by
  refine Summable.of_norm_bounded
    (((Real.summable_pow_div_factorial ((x / 2) ^ 2)).mul_left (|x / 2| ^ ℓ))) fun k => ?_
  rw [Real.norm_eq_abs]
  refine (bT_abs_le ℓ x k).trans (le_of_eq ?_)
  ring

lemma besselJ_hasSum (ℓ : ℕ) (x : ℝ) :
    HasSum (fun k => ((bT ℓ x k : ℝ) : ℂ)) (besselJ (ℓ : ℂ) x) := by
  have h := Complex.hasSum_ofReal.mpr (bT_summable ℓ x).hasSum
  unfold besselJ
  simp_rw [besselJ_term]
  rw [h.tsum_eq]
  exact h

/-- The Bessel series with the linear term removed when `ℓ = 1`. -/
def bR (ℓ : ℕ) (x : ℝ) (k : ℕ) : ℝ := (if ℓ = 1 ∧ k = 0 then 0 else 1) * bT ℓ x k

lemma besselRem_hasSum (ℓ : ℕ) (x : ℝ) :
    HasSum (fun k => ((bR ℓ x k : ℝ) : ℂ))
      (besselJ (ℓ : ℂ) x - if ℓ = 1 then ((x / 2 : ℝ) : ℂ) else 0) := by
  have h := besselJ_hasSum ℓ x
  by_cases hl : ℓ = 1
  · subst hl
    have h2 := h.update 0 0
    have e0 : ((bT 1 x 0 : ℝ) : ℂ) = ((x / 2 : ℝ) : ℂ) := by
      unfold bT; simp
    rw [if_pos rfl]
    have h3 : HasSum (fun k => ((bR 1 x k : ℝ) : ℂ))
        (0 - ((bT 1 x 0 : ℝ) : ℂ) + besselJ ((1 : ℕ) : ℂ) x) := by
      refine h2.congr_fun fun k => ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [bR]
      · rw [Function.update_of_ne (by omega)]
        simp [bR, show k ≠ 0 by omega]
    rw [e0] at h3
    convert h3 using 1
    ring
  · rw [if_neg hl, sub_zero]
    convert h using 1
    funext k
    simp [bR, hl]

lemma two_pow_le_factorial_succ (k : ℕ) : 2 ^ k ≤ (k + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith

lemma coef_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (Z : ℝ) (hZ0 : 0 ≤ Z) (hZ : Z ≤ 1) (k : ℕ) :
    (if ℓ = 1 ∧ k = 0 then 0 else 1) * (Z ^ (2 * k + ℓ) /
      ((k.factorial : ℝ) * ((k + ℓ).factorial : ℝ))) ≤ Z ^ 2 * (1 / 2) ^ k := by
  split_ifs with h
  · rw [zero_mul]; positivity
  · rw [one_mul]
    have hp : Z ^ (2 * k + ℓ) ≤ Z ^ 2 := pow_le_pow_of_le_one hZ0 hZ (by omega)
    have hf : 2 ^ k ≤ k.factorial * (k + ℓ).factorial := by
      have h1 := two_pow_le_factorial_succ k
      have h2 : (k + 1).factorial ≤ (k + ℓ).factorial := Nat.factorial_le (by omega)
      have h3 : 1 ≤ k.factorial := Nat.factorial_pos k
      nlinarith
    have hf' : (2 : ℝ) ^ k ≤ (k.factorial : ℝ) * ((k + ℓ).factorial : ℝ) := by exact_mod_cast hf
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    rw [one_div_pow, mul_one_div]
    calc Z ^ (2 * k + ℓ) / ((k.factorial : ℝ) * ((k + ℓ).factorial : ℝ))
        ≤ Z ^ 2 / ((k.factorial : ℝ) * ((k + ℓ).factorial : ℝ)) := by gcongr
      _ ≤ Z ^ 2 / 2 ^ k := by gcongr

end HoloRem

open HoloRem

/-- The weight `J_ℓ(x) − [ℓ = 1] x/2`, `x = 4π√|mn|/γ`. -/
def remW (ℓ : ℕ) (m n : ℤ) (γ : ℝ) : ℂ :=
  besselJ (ℓ : ℂ) (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ) -
    if ℓ = 1 then (((4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ) / 2 : ℝ) : ℂ) else 0

/-- The per-block majorant. -/
def remMaj (q : ℕ) (N G : ℝ) : ℝ :=
  (16 * Real.pi * N / G) ^ 2 / G * (3 * N + lsLam q G * (G ^ 2 / q))


lemma remW_hasSum (ℓ : ℕ) {N G γ : ℝ} (hN : 0 < N) (hG : 0 < G) (hγ : 0 < γ) {m n : ℤ}
    (hm0 : 0 ≤ (m : ℝ)) (hn0 : 0 ≤ (n : ℝ)) :
    HasSum (fun k : ℕ =>
      ((((if ℓ = 1 ∧ k = 0 then 0 else 1) * ((16 * Real.pi * N / G / 2) ^ (2 * k + ℓ) /
        ((k.factorial : ℝ) * ((k + ℓ).factorial : ℝ)))) : ℝ) : ℂ) *
      (((Real.sqrt ((m : ℝ) / (2 * N))) ^ (2 * k + ℓ) : ℝ) : ℂ) *
      (((Real.sqrt ((n : ℝ) / (2 * N))) ^ (2 * k + ℓ) : ℝ) : ℂ) *
      ((((-1) ^ k * (G / (2 * γ)) ^ (2 * k + ℓ)) : ℝ) : ℂ)) (remW ℓ m n γ) := by
  unfold remW
  refine (besselRem_hasSum ℓ _).congr_fun fun k => ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hs : Real.sqrt ((m : ℝ) / (2 * N)) * Real.sqrt ((n : ℝ) / (2 * N)) =
      Real.sqrt (|(m : ℝ) * n|) / (2 * N) := by
    rw [← Real.sqrt_mul (div_nonneg hm0 (by positivity)), abs_of_nonneg (mul_nonneg hm0 hn0),
      show (m : ℝ) / (2 * N) * (n / (2 * N)) = (m * n) / (2 * N) ^ 2 by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  have hx : 4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ / 2 =
      16 * Real.pi * N / G / 2 * (G / (2 * γ)) *
        (Real.sqrt ((m : ℝ) / (2 * N)) * Real.sqrt ((n : ℝ) / (2 * N))) := by
    rw [hs]; field_simp; ring
  unfold bR bT
  rw [hx, mul_pow, mul_pow, mul_pow]
  ring

/-- **One dyadic block** of the remainder kernel, `16πN ≤ G`. -/
theorem remBlock1 {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (N : ℝ) (hN : 1 / 2 ≤ N) (hNG : 16 * Real.pi * N ≤ G)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a : ℕ → ℂ) :
    ‖∑ γ ∈ C, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * remW ℓ m n γ)‖ ≤
      remMaj q N G * l2sq N a := by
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
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * remW ℓ m n γ) =
      ∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) * ∑ m ∈ I, ∑ n ∈ I,
        α m * β n * kloostermanSum q σ σ m n γ * remW ℓ m n γ := by
    refine Finset.sum_congr rfl fun γ _ => ?_
    have e1 := sum_dyadic_eq N hN0 (fun z => ∑ n ∈ dyadic N, α z * β n *
      ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z n γ * remW ℓ z n γ))
    have e2 : ∀ z : ℤ, ∑ n ∈ dyadic N, α z * β n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z n γ * remW ℓ z n γ) =
        ∑ w ∈ I, α z * β w *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z w γ * remW ℓ z w γ) := fun z =>
      sum_dyadic_eq N hN0 (fun w => α z * β w *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z w γ * remW ℓ z w γ))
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
  rw [← hl2]
  have hl0 := l2I_nonneg M L α
  have hl0' := l2I_nonneg M L β
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlam : 0 ≤ lsLam q G := by unfold lsLam; positivity
  set Y := 16 * Real.pi * N / G with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hY1 : Y ≤ 1 := by rw [hYdef, div_le_one hG]; exact hNG
  have hZ0 : 0 ≤ Y / 2 := by positivity
  have hZ1 : Y / 2 ≤ 1 := by linarith
  set c : ℕ → ℝ := fun k => (if ℓ = 1 ∧ k = 0 then 0 else 1) * ((Y / 2) ^ (2 * k + ℓ) /
      ((k.factorial : ℝ) * ((k + ℓ).factorial : ℝ))) with hcdef
  have hc0 : ∀ k, 0 ≤ c k := fun k => by
    simp only [c]; split_ifs <;> positivity
  have hcle : ∀ k, c k ≤ (Y / 2) ^ 2 * (1 / 2) ^ k := coef_bound ℓ hℓ (Y / 2) hZ0 hZ1
  have hgs : Summable (fun k : ℕ => (Y / 2) ^ 2 * (1 / 2 : ℝ) ^ k) :=
    summable_geometric_two.mul_left _
  have hc : Summable c := Summable.of_nonneg_of_le hc0 hcle hgs
  have hcs : ∑' k, c k ≤ Y ^ 2 / 2 := by
    calc ∑' k, c k ≤ ∑' k : ℕ, (Y / 2) ^ 2 * (1 / 2 : ℝ) ^ k := hc.tsum_le_tsum hcle hgs
      _ = Y ^ 2 / 2 := by rw [tsum_mul_left, tsum_geometric_two]; ring
  have hW : (0 : ℝ) ≤ 2 / G := by positivity
  have key := bilinKl_series hq hσ hll hdi C (fun γ hγ => (hC γ hγ).2) M M L L α β
    (fun γ => (((1 : ℝ) / γ : ℝ) : ℂ)) (2 / G) hW
    (fun γ hγ => by
      obtain ⟨h1, -⟩ := hC γ hγ
      have hγ0 : 0 < γ := by linarith
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ hγ0 hG]
      linarith)
    c hc0 hc
    (fun k m => (((Real.sqrt ((m : ℝ) / (2 * N))) ^ (2 * k + ℓ) : ℝ) : ℂ))
    (fun k n => (((Real.sqrt ((n : ℝ) / (2 * N))) ^ (2 * k + ℓ) : ℝ) : ℂ))
    (fun k γ => ((((-1) ^ k * (G / (2 * γ)) ^ (2 * k + ℓ)) : ℝ) : ℂ))
    (fun k m hm => by
      obtain ⟨h0, h1⟩ := hIm m hm
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine pow_le_one₀ (by positivity) ?_
      rw [Real.sqrt_le_one]
      rw [div_le_one (by positivity)]; exact h1)
    (fun k n hn => by
      obtain ⟨h0, h1⟩ := hIm n hn
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine pow_le_one₀ (by positivity) ?_
      rw [Real.sqrt_le_one]
      rw [div_le_one (by positivity)]; exact h1)
    (fun k γ hγ => by
      obtain ⟨h1, h2⟩ := hC γ hγ
      have hγ0 : 0 < γ := by linarith
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith))
    (remW ℓ)
    (fun γ hγ m hm n hn => by
      obtain ⟨h1, -⟩ := hC γ hγ
      have hγ0 : 0 < γ := by linarith
      exact remW_hasSum ℓ hN0' hG hγ0 (hIm m hm).1 (hIm n hn).1)
  refine key.trans ?_
  have hΛ := largeSieveBound_eq L q G
  have hΛn : 0 ≤ largeSieveBound L ((q : ℝ) / G ^ 2) := by rw [hΛ]; positivity
  rw [mul_assoc ((∑' k, c k) * (2 / G)), Real.mul_self_sqrt hΛn, hΛ]
  have hnum : (∑' k, c k) * (2 / G) * (L + lsLam q G * (G ^ 2 / q)) ≤ remMaj q N G := by
    unfold remMaj
    rw [← hYdef]
    have h1 : (L : ℝ) + lsLam q G * (G ^ 2 / q) ≤ 3 * N + lsLam q G * (G ^ 2 / q) := by
      linarith
    have h2 : (0 : ℝ) ≤ L + lsLam q G * (G ^ 2 / q) := by positivity
    calc (∑' k, c k) * (2 / G) * (L + lsLam q G * (G ^ 2 / q))
        ≤ (Y ^ 2 / 2) * (2 / G) * (3 * N + lsLam q G * (G ^ 2 / q)) := by
          gcongr
      _ = Y ^ 2 / G * (3 * N + lsLam q G * (G ^ 2 / q)) := by field_simp
  calc (∑' k, c k) * (2 / G) * (L + lsLam q G * (G ^ 2 / q)) * l2I M L α * l2I M L β
      = ((∑' k, c k) * (2 / G) * (L + lsLam q G * (G ^ 2 / q))) *
          (l2I M L α * l2I M L β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum (mul_nonneg hl0 hl0')

end Goldbach1745928.V7.Spectral
