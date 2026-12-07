import Goldbach1745928.V7.Spectral.LargeSieveHoloLinBlock
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWeilBridge

/-!
# Holomorphic part, `k = 2` linear term: very large moduli by the Weil bound (owner: spec1)

If `‖S(m,n;γ)‖ ≤ A √γ` for all `m, n ∼ N`, the `γ`-term of the linear part is
`≤ 4πN(N+1) A γ^{-3/2} ‖a‖²`.  With `A = Cτ γ^{1/12} √(2N)` (Weil + divisor bound) a block
`γ ∈ [G/2, G]` of positive integers costs `≪ N^{5/2} G^{-5/12}`.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

namespace HoloLin

lemma card_dyadic_le' (N : ℝ) (hN : 0 ≤ N) : ((dyadic N).card : ℝ) ≤ N + 1 := by
  unfold dyadic
  rw [Nat.card_Ioc]
  have h1 := Nat.floor_le (by linarith : (0:ℝ) ≤ 2 * N)
  have h2 : N < ⌊N⌋₊ + 1 := Nat.lt_floor_add_one N
  have hle : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_le_floor (by linarith)
  push_cast [Nat.cast_sub hle]
  linarith

lemma sum_norm_sq_le (N : ℝ) (hN : 0 ≤ N) (a : ℕ → ℂ) :
    (∑ m ∈ dyadic N, ‖a m‖) ^ 2 ≤ (N + 1) * l2sq N a := by
  have h := sq_sum_le_card_mul_sum_sq (s := dyadic N) (f := fun m => ‖a m‖)
  unfold l2sq
  refine h.trans ?_
  gcongr
  exact card_dyadic_le' N hN

/-- One `γ`, given `‖S(m,n;γ)‖ ≤ A√γ`. -/
lemma linTerm_le {q : ℕ} {σ : SL2R} (N : ℝ) (hN : 1 / 2 ≤ N) (a : ℕ → ℂ) {γ : ℝ}
    (hγ : 0 < γ) (A : ℝ) (hA : 0 ≤ A)
    (hS : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N,
      ‖kloostermanSum q σ σ m n γ‖ ≤ A * Real.sqrt γ) :
    ‖∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * linW m n γ)‖ ≤
      4 * Real.pi * N * (N + 1) * A / (γ * Real.sqrt γ) * l2sq N a := by
  have hN0 : 0 ≤ N := by linarith
  have hpi := Real.pi_pos
  have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hterm : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N,
      ‖conj (a m) * a n * ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
        linW m n γ)‖ ≤
      (4 * Real.pi * N * A / (γ * Real.sqrt γ)) * (‖a m‖ * ‖a n‖) := by
    intro m hm n hn
    have hm2 : (m : ℝ) ≤ 2 * N := by
      unfold dyadic at hm; rw [Finset.mem_Ioc] at hm
      exact (Nat.cast_le.mpr hm.2).trans (Nat.floor_le (by linarith))
    have hn2 : (n : ℝ) ≤ 2 * N := by
      unfold dyadic at hn; rw [Finset.mem_Ioc] at hn
      exact (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (by linarith))
    have hsq : Real.sqrt (|((m : ℤ) : ℝ) * ((n : ℤ) : ℝ)|) ≤ 2 * N := by
      push_cast
      rw [abs_of_nonneg (by positivity), Real.sqrt_le_left (by positivity)]
      nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m), (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hW : ‖linW m n γ‖ ≤ 4 * Real.pi * N / γ := by
      unfold linW
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [div_div, div_le_div_iff₀ (by positivity) hγ]
      have := mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ 4 * Real.pi * γ)
      push_cast at this ⊢
      nlinarith
    rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hS' := hS m hm n hn
    have e : 4 * Real.pi * N * A / (γ * Real.sqrt γ) =
        (1 / γ) * (A * Real.sqrt γ) * (4 * Real.pi * N / γ) := by
      field_simp
      rw [Real.sq_sqrt hγ.le]
    rw [e]
    have h0 : 0 ≤ ‖a m‖ * ‖a n‖ := by positivity
    calc ‖a m‖ * ‖a n‖ * (1 / γ * ‖kloostermanSum q σ σ m n γ‖ * ‖linW m n γ‖)
        ≤ ‖a m‖ * ‖a n‖ * (1 / γ * (A * Real.sqrt γ) * (4 * Real.pi * N / γ)) := by
          gcongr
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun m hm => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun n hn => hterm m hm n hn)).trans ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hK : 0 ≤ 4 * Real.pi * N * A / (γ * Real.sqrt γ) := by positivity
  have hs := sum_norm_sq_le N hN0 a
  calc 4 * Real.pi * N * A / (γ * Real.sqrt γ) *
        ((∑ m ∈ dyadic N, ‖a m‖) * ∑ m ∈ dyadic N, ‖a m‖)
      = 4 * Real.pi * N * A / (γ * Real.sqrt γ) * (∑ m ∈ dyadic N, ‖a m‖) ^ 2 := by ring
    _ ≤ 4 * Real.pi * N * A / (γ * Real.sqrt γ) * ((N + 1) * l2sq N a) := by gcongr
    _ = _ := by ring


open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry in
lemma tau_le : ∃ Cτ : ℝ, 0 < Cτ ∧ ∀ n : ℕ, 0 < n →
    (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ ((1 : ℝ) / 12) := by
  obtain ⟨C, hC, h⟩ := divisors_completion_loss (ε := (1 : ℝ) / 12) (by norm_num)
  refine ⟨C, hC, fun n hn => ?_⟩
  have h1 := h n hn
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h0 : (0 : ℝ) ≤ n.divisors.card := Nat.cast_nonneg _
  nlinarith

/-- Weil + divisor bound in the form used by `linTerm_le`. -/
lemma weil_form (Cτ : ℝ) (hCτ : 0 < Cτ)
    (hτ : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ ((1 : ℝ) / 12))
    {c : ℕ} (hc : 0 < c) (N : ℝ) (m : ℤ) (n : ℕ) (hn : n ∈ dyadic N) (S : ℂ)
    (hS : ‖S‖ ≤ (c.divisors.card : ℝ) * Real.sqrt (c.gcd ((m : ZMod c).val.gcd
      (n : ℤ).natAbs)) * Real.sqrt c) :
    ‖S‖ ≤ (Cτ * (c : ℝ) ^ ((1 : ℝ) / 12) * Real.sqrt (2 * N)) * Real.sqrt c := by
  have hn' : 0 < n ∧ (n : ℝ) ≤ 2 * N := by
    unfold dyadic at hn; rw [Finset.mem_Ioc] at hn
    refine ⟨by omega, (Nat.cast_le.mpr hn.2).trans (Nat.floor_le ?_)⟩
    by_contra h; push Not at h
    have : ⌊2 * N⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    omega
  have hg : (c.gcd ((m : ZMod c).val.gcd (n : ℤ).natAbs) : ℝ) ≤ 2 * N := by
    refine le_trans ?_ hn'.2
    have h1 : c.gcd ((m : ZMod c).val.gcd (n : ℤ).natAbs) ≤ n := by
      refine (Nat.gcd_le_right _ ?_).trans (Nat.gcd_le_right _ ?_)
      · exact Nat.gcd_pos_of_pos_right _ (by simpa using hn'.1)
      · simpa using hn'.1
    exact_mod_cast h1
  refine hS.trans ?_
  have := hτ c hc
  have hsq := Real.sqrt_le_sqrt hg
  gcongr

lemma card_le_of_nat {C : Finset ℝ} {G : ℝ} (hG : 0 ≤ G)
    (hC : ∀ γ ∈ C, γ ≤ G ∧ ∃ z : ℕ, 0 < z ∧ γ = z) : (C.card : ℝ) ≤ G := by
  have h : C.card ≤ (Finset.Icc 1 ⌊G⌋₊).card := by
    refine Finset.card_le_card_of_injOn (fun γ => ⌊γ⌋₊) ?_ ?_
    · intro γ hγ
      obtain ⟨h1, z, hz, rfl⟩ := hC γ hγ
      simp only [Finset.coe_Icc, Set.mem_Icc, Nat.floor_natCast]
      exact ⟨hz, Nat.le_floor h1⟩
    · intro x hx y hy hxy
      obtain ⟨-, z, -, rfl⟩ := hC x hx
      obtain ⟨-, w, -, rfl⟩ := hC y hy
      simp only [Nat.floor_natCast] at hxy
      rw [hxy]
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hG)

/-- A dyadic block of positive integer moduli `γ ∈ [G/2, G]`, Weil-type bound. -/
lemma weilBlock {q : ℕ} {σ : SL2R} (N : ℝ) (hN : 1 / 2 ≤ N) (a : ℕ → ℂ) (Cτ : ℝ)
    (hCτ : 0 < Cτ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G ∧ ∃ z : ℕ, 0 < z ∧ γ = z)
    (hS : ∀ γ ∈ C, ∀ m ∈ dyadic N, ∀ n ∈ dyadic N, ‖kloostermanSum q σ σ m n γ‖ ≤
      (Cτ * γ ^ ((1 : ℝ) / 12) * Real.sqrt (2 * N)) * Real.sqrt γ) :
    ‖∑ γ ∈ C, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * linW m n γ)‖ ≤
      16 * Real.pi * N * (N + 1) * Cτ * Real.sqrt (2 * N) * G ^ (-(5 : ℝ) / 12) *
        l2sq N a := by
  have hpi := Real.pi_pos
  have hN0 : 0 ≤ N := by linarith
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun _ _ => by positivity
  set K := 4 * Real.pi * N * (N + 1) * Cτ * Real.sqrt (2 * N) with hK
  have hK0 : 0 ≤ K := by positivity
  have hγ : ∀ γ ∈ C, 4 * Real.pi * N * (N + 1) *
      (Cτ * γ ^ ((1 : ℝ) / 12) * Real.sqrt (2 * N)) / (γ * Real.sqrt γ) * l2sq N a ≤
      K * (G / 2) ^ (-(17 : ℝ) / 12) * l2sq N a := by
    intro γ hγC
    obtain ⟨h1, h2, -⟩ := hC γ hγC
    have hγ0 : 0 < γ := by linarith
    have e : 4 * Real.pi * N * (N + 1) *
        (Cτ * γ ^ ((1 : ℝ) / 12) * Real.sqrt (2 * N)) / (γ * Real.sqrt γ) =
        K * γ ^ (-(17 : ℝ) / 12) := by
      have hs : γ * Real.sqrt γ = γ ^ ((1 : ℝ) + 1 / 2) := by
        rw [Real.rpow_add hγ0, Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hs, hK, show -(17 : ℝ) / 12 = 1 / 12 - (1 + 1 / 2) by norm_num,
        Real.rpow_sub hγ0]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)) hK0) hl
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ γ ∈ C, ‖∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * linW m n γ)‖ ≤
      K * (G / 2) ^ (-(17 : ℝ) / 12) * l2sq N a := by
    intro γ hγC
    obtain ⟨h1, h2, -⟩ := hC γ hγC
    have hγ0 : 0 < γ := by linarith
    exact (linTerm_le N hN a hγ0 _ (by positivity) (hS γ hγC)).trans (hγ γ hγC)
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := card_le_of_nat hG.le (fun γ hγ => ⟨(hC γ hγ).2.1, (hC γ hγ).2.2⟩)
  have e2 : G * (G / 2) ^ (-(17 : ℝ) / 12) = (2 : ℝ) ^ ((17 : ℝ) / 12) * G ^ (-(5 : ℝ) / 12) := by
    rw [Real.div_rpow hG.le (by norm_num), show (-(17:ℝ)/12) = -((17:ℝ)/12) by ring,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_neg hG.le,
      show -(5:ℝ)/12 = 1 - 17/12 by norm_num, Real.rpow_sub hG, Real.rpow_one]
    have : 0 < G ^ ((17:ℝ)/12) := by positivity
    field_simp
  have h2 : (2 : ℝ) ^ ((17 : ℝ) / 12) ≤ 4 := by
    calc (2 : ℝ) ^ ((17 : ℝ) / 12) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have hGp : 0 ≤ G ^ (-(5 : ℝ) / 12) := by positivity
  calc (C.card : ℝ) * (K * (G / 2) ^ (-(17 : ℝ) / 12) * l2sq N a)
      ≤ G * (K * (G / 2) ^ (-(17 : ℝ) / 12) * l2sq N a) := by gcongr
    _ = K * ((2 : ℝ) ^ ((17 : ℝ) / 12) * G ^ (-(5 : ℝ) / 12)) * l2sq N a := by
        rw [← e2]; ring
    _ ≤ K * (4 * G ^ (-(5 : ℝ) / 12)) * l2sq N a := by gcongr
    _ = _ := by rw [hK]; ring

end HoloLin

end Goldbach1745928.V7.Spectral
