import Goldbach1745928.V7.Spectral.Thm102Reg
import Goldbach1745928.V7.Spectral.ExceptionalCases

/-!
# Spectral layer, Theorem 10.2: exceptional Maass part of a block (owner: yuju)

Plan step (d5b), per block `(r, s)`.  Lichtman (10.8)–(10.9): with `Y = 1/Z` and an
`n''`-dependent `X₀ ≥ 1`, split `1 + Y^{2t} ≤ 2 (1 + Y/√X₀)^{2t} X₀^t` and apply ABL per
spectral fiber (`abl_cs`).  The `n`-side is left as an abstract bound `W n''` (Theorem 9.1 at
the cusp `1/s` with `'X' = X₀`), the `m`-side as the weighted sum with `(1+Y/√X₀)^{4t}`
(Theorem 9.5 after summing over `(r, s)`).
-/

noncomputable section

open Finset ComplexConjugate Complex
open scoped Classical

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- `(1 + Y/√X₀)^{2t} X₀^t ≥ max(1, Y^{2t})` (so `1 + Y^{2t} ≤ 2·…`). -/
lemma exc_split {X0 Y t : ℝ} (hX0 : 1 ≤ X0) (hY : 0 < Y) (ht : 0 ≤ t) :
    1 + Y ^ (2 * t) ≤ 2 * ((1 + Y / Real.sqrt X0) ^ (2 * t) * X0 ^ t) := by
  have hs : 0 < Real.sqrt X0 := Real.sqrt_pos.mpr (by linarith)
  have hs1 : 1 ≤ Real.sqrt X0 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hX0
  have e : (1 + Y / Real.sqrt X0) ^ (2 * t) * X0 ^ t = (Real.sqrt X0 + Y) ^ (2 * t) := by
    have hX : X0 ^ t = Real.sqrt X0 ^ (2 * t) := by
      rw [Real.rpow_mul hs.le, Real.rpow_two, Real.sq_sqrt (by linarith)]
    rw [hX, ← Real.mul_rpow (by positivity) hs.le]
    congr 1; field_simp
  rw [e]
  have h1 : 1 ≤ (Real.sqrt X0 + Y) ^ (2 * t) := Real.one_le_rpow (by linarith) (by linarith)
  have h2 : Y ^ (2 * t) ≤ (Real.sqrt X0 + Y) ^ (2 * t) :=
    Real.rpow_le_rpow hY.le (by linarith) (by linarith)
  linarith

/-- Exceptional spectral weight bound `2 Cb (1 + Z^{-2t})/(1+Z)` (`0` off the exceptional
spectrum). -/
def excΦ (Cb Z : ℝ) (x : ℂ) : ℝ :=
  if 0 < x.im then 2 * Cb * (1 + Z ^ (-2 * x.im)) / (1 + Z) else 0

/-- `m`-side splitting factor `√c (1 + Y/√X₀)^{2t}`. -/
def excU (c Y : ℝ) (X0 : ℕ → ℝ) (n : ℕ) (x : ℂ) : ℝ :=
  if 0 < x.im then Real.sqrt c * (1 + Y / Real.sqrt (X0 n)) ^ (2 * x.im) else 0

/-- `n`-side splitting factor `√c X₀^t`. -/
def excV (c : ℝ) (X0 : ℕ → ℝ) (n : ℕ) (x : ℂ) : ℝ :=
  if 0 < x.im then Real.sqrt c * X0 n ^ x.im else 0

lemma excU_nonneg (c Y : ℝ) (hY : 0 ≤ Y) (X0 : ℕ → ℝ) (n : ℕ) (x : ℂ) :
    0 ≤ excU c Y X0 n x := by
  unfold excU; split_ifs
  · have : 0 ≤ 1 + Y / Real.sqrt (X0 n) := by
      have := Real.sqrt_nonneg (X0 n); positivity
    positivity
  · exact le_rfl

lemma excV_nonneg (c : ℝ) (X0 : ℕ → ℝ) (hX0 : ∀ n, 1 ≤ X0 n) (n : ℕ) (x : ℂ) :
    0 ≤ excV c X0 n x := by
  unfold excV; split_ifs
  · have := hX0 n; have : 0 ≤ X0 n ^ x.im := Real.rpow_nonneg (by linarith) _; positivity
  · exact le_rfl

lemma excΦ_le {Cb Z Y : ℝ} (hCb : 0 ≤ Cb) (hZ : 0 < Z) (hY : Z⁻¹ ≤ Y) (X0 : ℕ → ℝ)
    (hX0 : ∀ n, 1 ≤ X0 n) (n : ℕ) (x : ℂ) :
    excΦ Cb Z x ≤ excU (4 * Cb / (1 + Z)) Y X0 n x * excV (4 * Cb / (1 + Z)) X0 n x := by
  unfold excΦ excU excV
  split_ifs with h
  · set t := x.im
    have hc : 0 ≤ 4 * Cb / (1 + Z) := by positivity
    have hY0 : 0 < Y := lt_of_lt_of_le (inv_pos.mpr hZ) hY
    have hsp := exc_split (hX0 n) hY0 h.le
    have hZt : Z ^ (-2 * t) ≤ Y ^ (2 * t) := by
      rw [show -2 * t = -(2 * t) by ring, Real.rpow_neg hZ.le, ← Real.inv_rpow hZ.le]
      exact Real.rpow_le_rpow (by positivity) hY (by linarith)
    replace hsp : 1 + Z ^ (-2 * t) ≤ 2 * ((1 + Y / Real.sqrt (X0 n)) ^ (2 * t) * X0 n ^ t) := by
      linarith
    calc 2 * Cb * (1 + Z ^ (-2 * t)) / (1 + Z)
        ≤ 2 * Cb * (2 * ((1 + Y / Real.sqrt (X0 n)) ^ (2 * t) * X0 n ^ t)) / (1 + Z) := by
          gcongr
      _ = (Real.sqrt (4 * Cb / (1 + Z)) * Real.sqrt (4 * Cb / (1 + Z))) *
            ((1 + Y / Real.sqrt (X0 n)) ^ (2 * t) * X0 n ^ t) := by
          rw [Real.mul_self_sqrt hc]; ring
      _ = _ := by ring
  · simp

/-- (d5b) **Exceptional Maass part of a block** (per `(r, s)`): ABL per fiber with the
`n''`-dependent splitting `X₀ = X0 n''`. -/
theorem exc_block {q : ℕ} (Dq : SpectralData q) (σ : SL2R) (g : ℂ → ℂ) {Cb Z : ℝ}
    (hCb : 0 ≤ Cb) (hZ : 0 < Z) (hKS : ∀ j, (Dq.κ j).im ≤ 7 / 64)
    (hg : ∀ t : ℝ, 0 < t → t < 1 / 2 → ‖g (t * I)‖ ≤ Cb * (1 + Z ^ (-2 * t)) / (1 + Z))
    (a' : ℤ) (M N : ℝ) (A B : ℕ → ℂ) {CA : ℝ} (hCA : 0 ≤ CA) (u : ℕ → ℕ → ℂ)
    (hABL : ∀ x : ℂ, (∀ n'' ∈ smoothDivisors a' (2 * (N / 2)),
        Summable (fun i => ind Dq.κ x i * ‖ablPieceTw a' (N / 2) B (Dq.ρ i σ) (u n'') n''‖ ^ 2)) →
      Summable (fun i => ind Dq.κ x i * ‖ablLeft a' (N / 2) B (Dq.ρ i σ)‖ ^ 2) ∧
      Real.sqrt (∑' i, ind Dq.κ x i * ‖ablLeft a' (N / 2) B (Dq.ρ i σ)‖ ^ 2) ≤
        CA * ∑ n'' ∈ smoothDivisors a' (2 * (N / 2)), (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
          Real.sqrt (∑' i, ind Dq.κ x i * ‖ablPieceTw a' (N / 2) B (Dq.ρ i σ) (u n'') n''‖ ^ 2))
    (Y : ℝ) (hY : Z⁻¹ ≤ Y) (X0 : ℕ → ℝ) (hX0 : ∀ n, 1 ≤ X0 n) (W : ℕ → ℝ)
    (h91 : ∀ n'' ∈ smoothDivisors a' (2 * (N / 2)), ∀ G : Finset Dq.MaassIdx,
      ∑ j ∈ G.filter (fun j => Dq.IsExceptional j), X0 n'' ^ (2 * (Dq.κ j).im) *
        ‖maassLin Dq j σ (N / 2 / n'') (pieceCoefTw a' B (u n'') n'')‖ ^ 2 ≤ W n'')
    (F : Finset Dq.MaassIdx) :
    ∑ j ∈ F.filter (fun j => Dq.IsExceptional j),
        ‖g (Dq.κ j) / Complex.cosh (Real.pi * Dq.κ j)‖ *
          ‖conj (maassLin Dq j 1 M (fun m => conj (A m)))‖ *
          ‖ablLeft a' (N / 2) B (Dq.ρ j σ)‖ ≤
      CA * ∑ n'' ∈ smoothDivisors a' (2 * (N / 2)), (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
        (Real.sqrt (4 * Cb / (1 + Z) * ∑ j ∈ F.filter (fun j => Dq.IsExceptional j),
            (1 + Y / Real.sqrt (X0 n'')) ^ (4 * (Dq.κ j).im) *
              ‖maassLin Dq j 1 M (fun m => conj (A m))‖ ^ 2) *
          Real.sqrt (4 * Cb / (1 + Z) * W n'')) := by
  set S := smoothDivisors a' (2 * (N / 2))
  set c : ℝ := 4 * Cb / (1 + Z) with hcdef
  have hc : 0 ≤ c := by positivity
  set E := F.filter (fun j => Dq.IsExceptional j)
  set φ : Dq.MaassIdx → ℂ := fun j =>
    if Dq.IsExceptional j then g (Dq.κ j) / Complex.cosh (Real.pi * Dq.κ j) else 0
  have hφ : ∀ j, ‖φ j‖ ≤ excΦ Cb Z (Dq.κ j) := by
    intro j
    by_cases hj : Dq.IsExceptional j
    · obtain ⟨e, ht0, ht, _, hcosh, hc0, _⟩ := exc_facts Dq hKS j hj
      set t := (Dq.κ j).im
      have hcos : 1 / 2 ≤ Real.cos (Real.pi * t) := by
        rw [← Real.cos_pi_div_three]
        apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        nlinarith [Real.pi_pos]
      have hgt := hg t ht0 (by linarith)
      simp only [φ, if_pos hj, excΦ]
      rw [norm_div, hcosh, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0, e]
      rw [div_le_iff₀ hc0]
      have him : ((t : ℂ) * I).im = t := by simp
      rw [him, if_pos ht0]
      have h0 : 0 ≤ Cb * (1 + Z ^ (-2 * t)) / (1 + Z) := by
        have : 0 ≤ Z ^ (-2 * t) := Real.rpow_nonneg hZ.le _
        positivity
      have : ‖g (↑t * I)‖ ≤ 2 * Cb * (1 + Z ^ (-2 * t)) / (1 + Z) * (1 / 2) := by
        rw [show 2 * Cb * (1 + Z ^ (-2 * t)) / (1 + Z) * (1 / 2) =
          Cb * (1 + Z ^ (-2 * t)) / (1 + Z) by ring]
        exact hgt
      refine this.trans (mul_le_mul_of_nonneg_left hcos ?_)
      have : 2 * Cb * (1 + Z ^ (-2 * t)) / (1 + Z) = 2 * (Cb * (1 + Z ^ (-2 * t)) / (1 + Z)) := by
        ring
      rw [this]; linarith
    · simp only [φ, if_neg hj, norm_zero]
      unfold excΦ; split_ifs
      · have := Real.rpow_nonneg hZ.le (-2 * (Dq.κ j).im); positivity
      · exact le_rfl
  -- n-side: summability and the bound by `c W`
  have hP : ∀ n'' ∈ S, Summable (fun i => excV c X0 n'' (Dq.κ i) ^ 2 *
        ‖ablPieceTw a' (N / 2) B (Dq.ρ i σ) (u n'') n''‖ ^ 2) ∧
      ∑' i, excV c X0 n'' (Dq.κ i) ^ 2 * ‖ablPieceTw a' (N / 2) B (Dq.ρ i σ) (u n'') n''‖ ^ 2 ≤
        c * W n'' := by
    intro n'' hn
    refine tsum_bound _ (fun i => by positivity) _ fun G => ?_
    have e : ∀ i, excV c X0 n'' (Dq.κ i) ^ 2 * ‖ablPieceTw a' (N / 2) B (Dq.ρ i σ) (u n'') n''‖ ^ 2 =
        if Dq.IsExceptional i then c * (X0 n'' ^ (2 * (Dq.κ i).im) *
          ‖maassLin Dq i σ (N / 2 / n'') (pieceCoefTw a' B (u n'') n'')‖ ^ 2) else 0 := by
      intro i
      unfold excV SpectralData.IsExceptional
      split_ifs with h
      · rw [ablPieceTw_eq_maassLin, mul_pow, Real.sq_sqrt hc, ← Real.rpow_natCast,
          ← Real.rpow_mul (by linarith [hX0 n''])]
        push_cast; ring_nf
      · simp
    simp_rw [e]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h91 n'' hn G) hc
  have key := abl_cs Dq.κ S (fun n'' => (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2))
    (fun n'' => by positivity) CA hCA (fun j => ablLeft a' (N / 2) B (Dq.ρ j σ))
    (fun n'' j => ablPieceTw a' (N / 2) B (Dq.ρ j σ) (u n'') n'')
    (fun j => conj (maassLin Dq j 1 M (fun m => conj (A m)))) φ (excΦ Cb Z)
    (excU c Y X0) (excV c X0) (excU_nonneg c Y (le_trans (inv_pos.mpr hZ).le hY) X0)
    (excV_nonneg c X0 hX0) hφ (fun n _ x => excΦ_le hCb hZ hY X0 hX0 n x) (fun n'' hn => (hP n'' hn).1) hABL E
  have eL : ∑ j ∈ E, ‖g (Dq.κ j) / Complex.cosh (Real.pi * Dq.κ j)‖ *
        ‖conj (maassLin Dq j 1 M (fun m => conj (A m)))‖ *
        ‖ablLeft a' (N / 2) B (Dq.ρ j σ)‖ =
      ∑ j ∈ E, ‖φ j‖ * ‖conj (maassLin Dq j 1 M (fun m => conj (A m)))‖ *
        ‖ablLeft a' (N / 2) B (Dq.ρ j σ)‖ := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj2 : Dq.IsExceptional j := (Finset.mem_filter.mp hj).2
    simp only [φ, if_pos hj2]
  rw [eL]
  refine key.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n'' hn => ?_) hCA)
  refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt (le_of_eq ?_))
    (Real.sqrt_le_sqrt (hP n'' hn).2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : 0 < (Dq.κ j).im := (Finset.mem_filter.mp hj).2
  simp only [excU, if_pos hj', Complex.norm_conj]
  have h1 : 0 ≤ 1 + Y / Real.sqrt (X0 n'') := by
    have := Real.sqrt_nonneg (X0 n''); have := le_trans (inv_pos.mpr hZ).le hY; positivity
  rw [mul_pow, Real.sq_sqrt hc, ← Real.rpow_natCast, ← Real.rpow_mul h1]
  push_cast; ring_nf

end Thm102S

end Goldbach1745928.V7.Spectral
