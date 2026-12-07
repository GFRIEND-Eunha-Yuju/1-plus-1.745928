import Goldbach1745928.V7.Lichtman.DispersionSplit
import Goldbach1745928.V7.Lichtman.DispersionChain
import Goldbach1745928.V7.Lichtman.Lemma44Bilinear

/-!
# `prop52AReal_of_core_proved : CoreBound → Prop52AReal`

Lichtman §5, first paragraph of the proof of Prop 5.2: Lemma 4.4 (in the bilinear form
`lichtmanLemma44_bilinear`) removes moduli with a large `z₀`-smooth part in `q₂` or `q₃`;
the rest is reindexed by `q₂ = e s`, `q₃ = f r` (smooth × rough) and cut into
`O((log x)^4)` dyadic blocks, each a `coreSum`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem dyScale_mono {j J : ℕ} (h : j ≤ J) : dyScale j ≤ dyScale J := by
  unfold dyScale
  have : (2 : ℝ) ^ j ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) h
  linarith

theorem dyScale_succ (n : ℕ) : dyScale (n + 1) = (2 : ℝ) ^ n := by
  unfold dyScale; rw [pow_succ]; ring

/-- The top dyadic scale for `n`: `dyScale (log₂ n + 1) ≤ n` and `n < 2^(log₂ n + 1)`. -/
theorem dyScale_top_le {n : ℕ} (hn : n ≠ 0) : dyScale (Nat.log 2 n + 1) ≤ n := by
  rw [dyScale_succ]; exact_mod_cast Nat.pow_log_le_self 2 hn

/-- `log₂ n + 2 ≤ 5 log x` for `n ≤ 2x`, `log x ≥ 1`. -/
theorem natLog_add_two_le {x : ℝ} (hx0 : 0 < x) (hx : 1 ≤ Real.log x) {n : ℕ} (hn : (n : ℝ) ≤ 2 * x) :
    ((Nat.log 2 n : ℕ) : ℝ) + 2 ≤ 5 * Real.log x := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp; linarith
  have h2 : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hpos.ne'
  have hl2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log x := by
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 : Real.log n ≤ Real.log (2 * x) :=
      Real.log_le_log (by exact_mod_cast hpos) hn
    rw [Real.log_mul (by norm_num) hx0.ne'] at h4
    linarith
  have hL : ((Nat.log 2 n : ℕ) : ℝ) ≤ 1 + Real.log x / Real.log 2 := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith)]; nlinarith
  have : Real.log x / Real.log 2 ≤ Real.log x / 0.69 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hl2.le
  have : Real.log x / 0.69 ≤ 1.5 * Real.log x := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  linarith

section comm
variable {M : Type*} [AddCommMonoid M]

theorem sum_comm_out2 {ι₁ ι₂ ι₃ ι₄ : Type*} (A : Finset ι₁) (B : Finset ι₂) (C : Finset ι₃)
    (D : Finset ι₄) (f : ι₁ → ι₂ → ι₃ → ι₄ → M) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d =
      ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d := by
  calc _ = ∑ a ∈ A, ∑ c ∈ C, ∑ b ∈ B, ∑ d ∈ D, f a b c d :=
        sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, ∑ b ∈ B, f a b c d :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c ∈ C, ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, f a b c d := Finset.sum_comm
    _ = _ := sum_congr rfl fun _ _ => Finset.sum_comm

theorem sum_comm_in4 {ι₀ ι₁ ι₂ ι₃ ι₄ : Type*} (Q : Finset ι₀) (A : Finset ι₁) (B : Finset ι₂)
    (C : Finset ι₃) (D : Finset ι₄) (f : ι₀ → ι₁ → ι₂ → ι₃ → ι₄ → M) :
    ∑ q ∈ Q, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f q a b c d =
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ q ∈ Q, f q a b c d := by
  calc _ = ∑ a ∈ A, ∑ q ∈ Q, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f q a b c d := Finset.sum_comm
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ q ∈ Q, ∑ c ∈ C, ∑ d ∈ D, f q a b c d :=
        sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ q ∈ Q, ∑ d ∈ D, f q a b c d :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        Finset.sum_comm

end comm

/-- Coefficient of the `(smooth, rough)` pair `(e, s)` for moduli in `D`. -/
def pairCoef (D : Finset ℕ) (z : ℝ) (l : ℕ → ℝ) (e s : ℕ) : ℝ :=
  if e * s ∈ D ∧ smoothPart (e * s) z = e ∧ roughPart (e * s) z = s then l (e * s) else 0

/-- Two-modulus block decomposition. -/
theorem block_decomp (D₂ D₃ : Finset ℕ) (h₂ : 0 ∉ D₂) (h₃ : 0 ∉ D₃) (z : ℝ)
    (Je Js Jf Jr : ℕ) (l n : ℕ → ℝ) (X : ℕ → ℕ → ℂ)
    (hl : ∀ q ∈ D₂, l q ≠ 0 → smoothPart q z ≤ 2 ^ Je ∧ roughPart q z ≤ 2 ^ Js)
    (hn : ∀ q ∈ D₃, n q ≠ 0 → smoothPart q z ≤ 2 ^ Jf ∧ roughPart q z ≤ 2 ^ Jr) :
    ∑ q₂ ∈ D₂, ∑ q₃ ∈ D₃, ((l q₂ * n q₃ : ℝ) : ℂ) * X q₂ q₃ =
      ∑ j ∈ range (Je + 1), ∑ k ∈ range (Js + 1), ∑ j' ∈ range (Jf + 1),
        ∑ k' ∈ range (Jr + 1),
        ∑ e ∈ dyadic (dyScale j), ∑ f ∈ dyadic (dyScale j'), ∑ s ∈ dyadic (dyScale k),
          ∑ r ∈ dyadic (dyScale k'),
            ((pairCoef D₂ z l e s * pairCoef D₃ z n f r : ℝ) : ℂ) * X (e * s) (f * r) := by
  rw [sum_rough_smooth_dyadic D₂ h₂ z Je Js _ (fun q hq hne => hl q hq (fun h0 => hne (by
    simp [h0])))]
  apply sum_congr rfl; intro j _; apply sum_congr rfl; intro k _
  have inner : ∀ e s : ℕ,
      (if e * s ∈ D₂ ∧ smoothPart (e * s) z = e ∧ roughPart (e * s) z = s then
        ∑ q₃ ∈ D₃, ((l (e * s) * n q₃ : ℝ) : ℂ) * X (e * s) q₃ else 0) =
      ∑ j' ∈ range (Jf + 1), ∑ k' ∈ range (Jr + 1),
        ∑ f ∈ dyadic (dyScale j'), ∑ r ∈ dyadic (dyScale k'),
          ((pairCoef D₂ z l e s * pairCoef D₃ z n f r : ℝ) : ℂ) * X (e * s) (f * r) := by
    intro e s
    have h1 : (if e * s ∈ D₂ ∧ smoothPart (e * s) z = e ∧ roughPart (e * s) z = s then
        ∑ q₃ ∈ D₃, ((l (e * s) * n q₃ : ℝ) : ℂ) * X (e * s) q₃ else 0) =
        ∑ q₃ ∈ D₃, ((pairCoef D₂ z l e s * n q₃ : ℝ) : ℂ) * X (e * s) q₃ := by
      unfold pairCoef; split_ifs <;> simp
    rw [h1, sum_rough_smooth_dyadic D₃ h₃ z Jf Jr _ (fun q hq hne => hn q hq (fun h0 => hne (by
      simp [h0])))]
    apply sum_congr rfl; intro _ _; apply sum_congr rfl; intro _ _
    apply sum_congr rfl; intro f _; apply sum_congr rfl; intro r _
    unfold pairCoef; split_ifs <;> simp
  rw [sum_congr rfl fun e _ => sum_congr rfl fun s _ => inner e s]
  rw [sum_comm_out2]
  apply sum_congr rfl; intro _ _; apply sum_congr rfl; intro _ _
  apply sum_congr rfl; intro _ _
  exact Finset.sum_comm

theorem pairCoef_abs_le {D : Finset ℕ} {z : ℝ} {l : ℕ → ℝ} (hl : ∀ q, |l q| ≤ 1) (e s : ℕ) :
    |pairCoef D z l e s| ≤ 1 := by
  unfold pairCoef; split_ifs
  · exact hl _
  · simp

theorem pairCoef_support {D : Finset ℕ} {z : ℝ} {l : ℕ → ℝ} {e s : ℕ}
    (h : pairCoef D z l e s ≠ 0) :
    l (e * s) ≠ 0 ∧ AllPrimeFactorsGt z s ∧ e * s ∈ D ∧ smoothPart (e * s) z = e := by
  unfold pairCoef at h
  split_ifs at h with hc
  · refine ⟨h, ?_, hc.1, hc.2.1⟩
    rw [← hc.2.2]; exact roughPart_allPrimeFactorsGt _ _
  · exact absurd rfl h

/-- Large-`x` facts used in the split. -/
structure SplitLarge (ε x : ℝ) : Prop where
  x3 : 3 ≤ x
  log1 : 1 ≤ Real.log x
  h8 : (2 : ℝ) ^ 7 ≤ x ^ (ε / 2)
  hy : (x ^ (1 / Real.log (Real.log x))) ^ 2 ≤ x ^ (ε / 1000)
  hy1 : 1 ≤ x ^ (1 / Real.log (Real.log x))
  hyx : x ^ (1 / Real.log (Real.log x)) ≤ x

theorem splitLarge_eventually {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, ∀ x, X ≤ x → SplitLarge ε x := by
  refine ⟨max (max 3 ((2 : ℝ) ^ (14 / ε))) (Real.exp (Real.exp (2000 / ε + 1))), ?_⟩
  intro x hx
  have hx3 : 3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : (2 : ℝ) ^ (14 / ε) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp (Real.exp (2000 / ε + 1)) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < Real.log x := by linarith
  have hLx : Real.exp (2000 / ε + 1) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hxe
  have hLL : 2000 / ε + 1 ≤ Real.log (Real.log x) := by
    rw [Real.le_log_iff_exp_le hL0]; exact hLx
  have hLL0 : 0 < Real.log (Real.log x) := by
    have : 0 < 2000 / ε := by positivity
    linarith
  have hx1 : 1 ≤ x := by linarith
  refine ⟨hx3, hlog1, ?_, ?_, ?_, ?_⟩
  · have := Real.rpow_le_rpow (by positivity) hx2 (show 0 ≤ ε / 2 by positivity)
    rw [← Real.rpow_mul (by norm_num)] at this
    have e : 14 / ε * (ε / 2) = (7 : ℝ) := by field_simp; norm_num
    rw [e] at this
    norm_num at this ⊢; exact this
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    have h2 : 2 / (2000 / ε) = ε / 1000 := by field_simp; norm_num
    calc 1 / Real.log (Real.log x) * ((2 : ℕ) : ℝ) = 2 / Real.log (Real.log x) := by
          push_cast; ring
      _ ≤ 2 / (2000 / ε) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity); linarith
      _ = ε / 1000 := h2
  · exact Real.one_le_rpow hx1 (by positivity)
  · conv_rhs => rw [← Real.rpow_one x]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    rw [div_le_one hLL0]
    have : 0 < 2000 / ε := by positivity
    linarith

set_option maxHeartbeats 800000 in
/-- **Lichtman §5, first step**: Lemma 4.4 + rough/smooth dyadic split reduce
`Prop52AReal` to `CoreBound`. -/
theorem prop52AReal_of_core_proved (h : CoreBound) : Prop52AReal := by
  obtain ⟨ε₀, hε₀, H⟩ := h
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεlt c₀ hc₀ B K A hA
  obtain ⟨C, X₀, hX⟩ := H ε hε hεlt c₀ hc₀ B K (A + 4) (by linarith)
  obtain ⟨K₁, X₁, h44⟩ := lichtmanLemma44_bilinear_half ε hε c₀ hc₀ A hA
  obtain ⟨X₂, hX₂⟩ := splitLarge_eventually hε
  refine ⟨K₁ + 625 * max C 0, max (max X₀ X₁) X₂, ?_⟩
  intro x hx N M Q₁ Q₂ Q₃ hN hM hQ₁ hQ₂ hQ₃ hx1 hx2 a ha0 ha hsc α β γ lam ν hα hβ hγ hl hν
    hαr hsw hγa hla hνa
  have hxX₀ : X₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxX₁ : X₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hL := hX₂ x (le_trans (le_max_right _ _) hx)
  have hx0 : 0 < x := by linarith [hL.x3]
  have hxone : 1 ≤ x := by linarith [hL.x3]
  have hlog0 : 0 < Real.log x := by linarith [hL.log1]
  set y := x ^ (1 / Real.log (Real.log x)) with hydef
  set z := z0 x with hz
  -- scale facts
  have hQ23 : N ^ 2 * Q₂ * Q₃ ^ 2 < x := by
    calc _ < x ^ (1 - 8 * ε) := hsc.q23
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxone (by linarith)
      _ = x := Real.rpow_one x
  have hNQ : N * (Q₁ * Q₂ * Q₃) ≤ x ^ (1 - ε) := by
    have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 _
    have h1 : Q₁ * x ^ ε ≤ N := by have := hsc.q1; rw [lt_div_iff₀ hxe] at this; linarith
    have hQ₃2 : Q₃ ≤ 2 * Q₃ ^ 2 := by nlinarith
    have h2 : N * (Q₁ * Q₂ * Q₃) * x ^ ε ≤ 2 * (N ^ 2 * Q₂ * Q₃ ^ 2) := by
      have e : N * (Q₁ * Q₂ * Q₃) * x ^ ε = N * Q₂ * Q₃ * (Q₁ * x ^ ε) := by ring
      rw [e]
      have : N * Q₂ * Q₃ * (Q₁ * x ^ ε) ≤ N * Q₂ * Q₃ * N :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 : N * Q₂ * Q₃ * N ≤ 2 * (N ^ 2 * Q₂ * Q₃ ^ 2) := by
        calc N * Q₂ * Q₃ * N = N ^ 2 * Q₂ * Q₃ := by ring
          _ ≤ N ^ 2 * Q₂ * (2 * Q₃ ^ 2) := mul_le_mul_of_nonneg_left hQ₃2 (by positivity)
          _ = 2 * (N ^ 2 * Q₂ * Q₃ ^ 2) := by ring
      linarith
    have h28 : 2 ≤ x ^ (7 * ε) := by
      have := hL.h8
      have : x ^ (ε / 2) ≤ x ^ (7 * ε) := Real.rpow_le_rpow_of_exponent_le hxone (by linarith)
      linarith
    have h3 : 2 * (N ^ 2 * Q₂ * Q₃ ^ 2) < x ^ (1 - ε) * x ^ ε := by
      have hq := hsc.q23
      have e : x ^ (7 * ε) * x ^ (1 - 8 * ε) ≤ x ^ (1 - ε) * x ^ ε := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        exact Real.rpow_le_rpow_of_exponent_le hxone (by linarith)
      have h0 : 0 < x ^ (1 - 8 * ε) := Real.rpow_pos_of_pos hx0 _
      have : 2 * x ^ (1 - 8 * ε) ≤ x ^ (7 * ε) * x ^ (1 - 8 * ε) :=
        mul_le_mul_of_nonneg_right h28 h0.le
      linarith
    exact le_of_lt (lt_of_mul_lt_mul_right (lt_of_le_of_lt h2 h3) hxe.le)
  have h4x : 4 * (N ^ 2 * Q₂ * Q₃ ^ 2) ≤ x := by
    have h47 : 4 ≤ x ^ (7 * ε) := by
      have := hL.h8
      have : x ^ (ε / 2) ≤ x ^ (7 * ε) := Real.rpow_le_rpow_of_exponent_le hxone (by linarith)
      linarith
    have e : x ^ (7 * ε) * x ^ (1 - 8 * ε) = x ^ (1 - ε) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have h1e : x ^ (1 - ε) ≤ x := by
      calc x ^ (1 - ε) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxone (by linarith)
        _ = x := Real.rpow_one x
    have hq := hsc.q23
    have : 0 < x ^ (1 - 8 * ε) := Real.rpow_pos_of_pos hx0 _
    nlinarith
  have hQ₂x : Q₂ ≤ x := by
    have h1 : 1 ≤ N ^ 2 := one_le_pow₀ hN
    have : Q₂ ≤ 4 * (N ^ 2 * Q₂ * Q₃ ^ 2) := by
      have : (1 : ℝ) / 4 ≤ N ^ 2 * Q₃ ^ 2 := by nlinarith
      nlinarith
    linarith
  have hQ₃x : Q₃ ≤ x := by
    have h1 : 1 ≤ N ^ 2 := one_le_pow₀ hN
    have : Q₃ ≤ 4 * (N ^ 2 * Q₂ * Q₃ ^ 2) := by
      have : (1 : ℝ) / 2 ≤ N ^ 2 * Q₂ := by nlinarith
      nlinarith
    linarith
  -- truncated coefficients
  set lam' : ℕ → ℝ := fun q => if LargeSmoothPart x q then 0 else lam q with hlam'
  set ν' : ℕ → ℝ := fun q => if LargeSmoothPart x q then 0 else ν q with hν'
  set Δ : ℕ → ℂ := fun q =>
    lichtmanDelta (fun n => (α n : ℂ)) (fun n => (β n : ℂ)) N M a q with hΔ
  set w : ℕ → ℕ → ℕ → ℂ := fun q₁ q₂ q₃ => ((γ q₁ * lam q₂ * ν q₃ : ℝ) : ℂ) with hw
  set S1 : ℂ := ∑ q₁ ∈ dyadic Q₁, ∑ q₂ ∈ dyadic Q₂, ∑ q₃ ∈ dyadic Q₃,
    (if LargeSmoothPart x q₂ ∨ LargeSmoothPart x q₃ then w q₁ q₂ q₃ * Δ (q₁ * q₂ * q₃)
      else 0) with hS1
  set S2 : ℂ := ∑ q₁ ∈ dyadic Q₁, ∑ q₂ ∈ dyadic Q₂, ∑ q₃ ∈ dyadic Q₃,
    (γ q₁ : ℂ) * (((lam' q₂ * ν' q₃ : ℝ) : ℂ) * Δ (q₁ * q₂ * q₃)) with hS2
  have hsplit : prop52Sum (fun n => (α n : ℂ)) (fun n => (β n : ℂ)) (fun n => (γ n : ℂ))
      (fun n => (lam n : ℂ)) (fun n => (ν n : ℂ)) N M Q₁ Q₂ Q₃ a = S1 + S2 := by
    rw [hS1, hS2, ← sum_add_distrib]
    unfold prop52Sum
    apply sum_congr rfl; intro q₁ _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro q₂ _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro q₃ _
    simp only [hw, hΔ, hlam', hν']
    by_cases h2 : LargeSmoothPart x q₂ <;> by_cases h3 : LargeSmoothPart x q₃ <;>
      simp [h2, h3] ; ring
  -- the large-smooth-part terms
  have hS1b : ‖S1‖ ≤ K₁ * x / Real.log x ^ A := by
    have hb := h44 x hxX₁ N M Q₁ Q₂ Q₃ hN hM hQ₁ hQ₂ hQ₃ hx2 hNQ a (fun n => (α n : ℂ))
      (fun n => (β n : ℂ))
      (fun n => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hα n)
      (fun n => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hβ n) w
      (fun q₁ q₂ q₃ => by
        rw [hw, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_one₀ (mul_le_one₀ (hγ _) (abs_nonneg _) (hl _)) (abs_nonneg _) (hν _))
      (fun q₁ q₂ q₃ hne => by
        have hne' : γ q₁ * lam q₂ * ν q₃ ≠ 0 := by
          intro h0; apply hne; rw [hw]; simp only [h0, Complex.ofReal_zero]
        have h1 : γ q₁ ≠ 0 := fun h0 => hne' (by rw [h0]; ring)
        have h2 : lam q₂ ≠ 0 := fun h0 => hne' (by rw [h0]; ring)
        have h3 : ν q₃ ≠ 0 := fun h0 => hne' (by rw [h0]; ring)
        exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (hγa _ h1) (hla _ h2)) (hνa _ h3))
    refine le_trans ?_ hb
    refine (norm_sum_le _ _).trans (sum_le_sum fun q₁ _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun q₂ _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun q₃ _ => ?_)
    split_ifs <;> simp [hΔ]
  -- the dyadic block decomposition
  have hy1 : 1 ≤ y := hL.hy1
  have hfy : ⌊y⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy1)
    omega
  set Je := Nat.log 2 ⌊y⌋₊ + 1 with hJe
  set Js := Nat.log 2 ⌊2 * Q₂⌋₊ + 1 with hJs
  set Jr := Nat.log 2 ⌊2 * Q₃⌋₊ + 1 with hJr
  have h0D : ∀ {Q : ℝ}, 1 / 2 ≤ Q → 0 ∉ dyadic Q := fun {Q} hQ h => by
    have := ((mem_dyadic (by linarith)).mp h).1
    norm_num at this; linarith
  have hsm : ∀ q, ¬ LargeSmoothPart x q → smoothPart q z ≤ 2 ^ Je := fun q hq => by
    have h1 : (smoothPart q z : ℝ) ≤ y := not_lt.mp hq
    have h2 : smoothPart q z ≤ ⌊y⌋₊ := Nat.le_floor h1
    exact le_of_lt (lt_of_le_of_lt h2 (Nat.lt_pow_succ_log_self (by norm_num) _))
  have hro : ∀ {Q : ℝ}, 1 / 2 ≤ Q → ∀ q ∈ dyadic Q,
      roughPart q z ≤ 2 ^ (Nat.log 2 ⌊2 * Q⌋₊ + 1) := fun {Q} hQ q hq => by
    have hq' := (mem_dyadic (by linarith)).mp hq
    have hq0 : q ≠ 0 := by
      intro h0; rw [h0] at hq'; norm_num at hq'; linarith [hq'.1]
    have h2 : q ≤ ⌊2 * Q⌋₊ := Nat.le_floor hq'.2
    exact le_of_lt (lt_of_le_of_lt ((roughPart_le hq0 z).trans h2)
      (Nat.lt_pow_succ_log_self (by norm_num) _))
  have hlam'0 : ∀ q, lam' q ≠ 0 → ¬ LargeSmoothPart x q ∧ lam q ≠ 0 := fun q hq => by
    simp only [hlam'] at hq; split_ifs at hq with h
    · exact absurd rfl hq
    · exact ⟨h, hq⟩
  have hν'0 : ∀ q, ν' q ≠ 0 → ¬ LargeSmoothPart x q ∧ ν q ≠ 0 := fun q hq => by
    simp only [hν'] at hq; split_ifs at hq with h
    · exact absurd rfl hq
    · exact ⟨h, hq⟩
  set c := pairCoef (dyadic Q₂) z lam' with hc
  set c' := pairCoef (dyadic Q₃) z ν' with hc'
  have step : ∀ q₁, ∑ q₂ ∈ dyadic Q₂, ∑ q₃ ∈ dyadic Q₃,
      (γ q₁ : ℂ) * (((lam' q₂ * ν' q₃ : ℝ) : ℂ) * Δ (q₁ * q₂ * q₃)) =
      ∑ j ∈ range (Je + 1), ∑ k ∈ range (Js + 1), ∑ j' ∈ range (Je + 1),
        ∑ k' ∈ range (Jr + 1),
        ∑ e ∈ dyadic (dyScale j), ∑ f ∈ dyadic (dyScale j'), ∑ s ∈ dyadic (dyScale k),
          ∑ r ∈ dyadic (dyScale k'),
            ((γ q₁ * c e s * c' f r : ℝ) : ℂ) * Δ (q₁ * (e * f) * (s * r)) := by
    intro q₁
    have e1 : ∑ q₂ ∈ dyadic Q₂, ∑ q₃ ∈ dyadic Q₃,
        (γ q₁ : ℂ) * (((lam' q₂ * ν' q₃ : ℝ) : ℂ) * Δ (q₁ * q₂ * q₃)) =
        (γ q₁ : ℂ) * ∑ q₂ ∈ dyadic Q₂, ∑ q₃ ∈ dyadic Q₃,
          ((lam' q₂ * ν' q₃ : ℝ) : ℂ) * Δ (q₁ * q₂ * q₃) := by
      simp only [mul_sum]
    rw [e1, block_decomp (dyadic Q₂) (dyadic Q₃) (h0D hQ₂) (h0D hQ₃) z Je Js Je Jr lam' ν'
      (fun q₂ q₃ => Δ (q₁ * q₂ * q₃))
      (fun q hq hne => ⟨hsm q (hlam'0 q hne).1, hro hQ₂ q hq⟩)
      (fun q hq hne => ⟨hsm q (hν'0 q hne).1, hro hQ₃ q hq⟩)]
    simp only [mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun e _ => sum_congr rfl fun f _ =>
      sum_congr rfl fun s _ => sum_congr rfl fun r _ => ?_
    rw [show q₁ * (e * s) * (f * r) = q₁ * (e * f) * (s * r) by ring]
    push_cast; ring
  have hS2eq : S2 = ∑ j ∈ range (Je + 1), ∑ k ∈ range (Js + 1), ∑ j' ∈ range (Je + 1),
      ∑ k' ∈ range (Jr + 1), coreSum α β γ c c' N M Q₁ (dyScale j) (dyScale j') (dyScale k)
        (dyScale k') a := by
    rw [hS2, sum_congr rfl fun q₁ _ => step q₁, sum_comm_in4]
    rfl
  -- each block
  set b : ℝ := max C 0 * x / Real.log x ^ (A + 4) with hb
  have hblock : ∀ j ∈ range (Je + 1), ∀ k ∈ range (Js + 1), ∀ j' ∈ range (Je + 1),
      ∀ k' ∈ range (Jr + 1), ‖coreSum α β γ c c' N M Q₁ (dyScale j) (dyScale j') (dyScale k)
        (dyScale k') a‖ ≤ b := by
    intro j hj k hk j' hj' k' hk'
    have hyfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
    have hEy : ∀ i ∈ range (Je + 1), dyScale i ≤ y := fun i hi =>
      (dyScale_mono (Nat.lt_succ_iff.mp (mem_range.mp hi))).trans
        ((dyScale_top_le hfy).trans hyfl)
    have hQtop : ∀ {Q : ℝ}, 1 / 2 ≤ Q → ∀ i ∈ range (Nat.log 2 ⌊2 * Q⌋₊ + 1 + 1),
        dyScale i ≤ 2 * Q := fun {Q} hQ i hi => by
      have hf : ⌊2 * Q⌋₊ ≠ 0 := by
        have : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by push_cast; linarith)
        omega
      exact (dyScale_mono (Nat.lt_succ_iff.mp (mem_range.mp hi))).trans
        ((dyScale_top_le hf).trans (Nat.floor_le (by linarith)))
    have hsc' := coreScales_of (c₀ := c₀) (M := M) (by linarith [hL.x3]) hL.h8
      (by linarith) hL.hy hN hM hQ₁ hQ₂ hQ₃ hx1 hx2 ha0 ha hsc (dyScale_ge j) (hEy j hj)
      (dyScale_ge j') (hEy j' hj') (dyScale_ge k) (hQtop hQ₂ k hk) (dyScale_ge k')
      (hQtop hQ₃ k' hk')
    have hlam'b : ∀ q, |lam' q| ≤ 1 := fun q => by
      simp only [hlam']; split_ifs
      · simp
      · exact hl q
    have hν'b : ∀ q, |ν' q| ≤ 1 := fun q => by
      simp only [hν']; split_ifs
      · simp
      · exact hν q
    have hcf : CoreCoeffs x a α β γ c c' := by
      refine ⟨hα, hβ, hγ, fun e s => pairCoef_abs_le hlam'b e s,
        fun f r => pairCoef_abs_le hν'b f r, hαr, hγa, ?_, ?_⟩
      · intro e s hne
        obtain ⟨h1, h2, -, -⟩ := pairCoef_support hne
        exact ⟨h2, hla _ (hlam'0 _ h1).2⟩
      · intro f r hne
        obtain ⟨h1, h2, -, -⟩ := pairCoef_support hne
        exact ⟨h2, hνa _ (hν'0 _ h1).2⟩
    refine (hX x hxX₀ N M Q₁ _ _ _ _ a hsc' α β γ c c' hcf hsw).trans ?_
    rw [hb]
    gcongr
    exact le_max_left _ _
  have hcount : ∀ {n : ℕ}, (n : ℝ) ≤ 2 * x → ((Nat.log 2 n + 1 + 1 : ℕ) : ℝ) ≤ 5 * Real.log x :=
    fun {n} hn => by
      have := natLog_add_two_le hx0 hL.log1 hn
      push_cast; linarith
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hS2b : ‖S2‖ ≤ (5 * Real.log x) ^ 4 * b := by
    rw [hS2eq]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ j ∈ range (Je + 1), ∑ k ∈ range (Js + 1), ∑ j' ∈ range (Je + 1),
          ∑ k' ∈ range (Jr + 1), b := by
          refine sum_le_sum fun j hj => (norm_sum_le _ _).trans (sum_le_sum fun k hk =>
            (norm_sum_le _ _).trans (sum_le_sum fun j' hj' => (norm_sum_le _ _).trans
            (sum_le_sum fun k' hk' => hblock j hj k hk j' hj' k' hk')))
      _ = ((Je + 1 : ℕ) : ℝ) * (((Js + 1 : ℕ) : ℝ) * (((Je + 1 : ℕ) : ℝ) *
            (((Jr + 1 : ℕ) : ℝ) * b))) := by
          simp only [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (5 * Real.log x) * ((5 * Real.log x) * ((5 * Real.log x) *
            ((5 * Real.log x) * b))) := by
          have hyx : (⌊y⌋₊ : ℝ) ≤ 2 * x := by
            have := Nat.floor_le (show 0 ≤ y by linarith); linarith [hL.hyx]
          have h2 : (⌊2 * Q₂⌋₊ : ℝ) ≤ 2 * x :=
            (Nat.floor_le (by linarith only [hQ₂])).trans (by linarith only [hQ₂x])
          have h3 : (⌊2 * Q₃⌋₊ : ℝ) ≤ 2 * x :=
            (Nat.floor_le (by linarith only [hQ₃])).trans (by linarith only [hQ₃x])
          have a1 := hcount hyx
          have a2 := hcount h2
          have a3 := hcount h3
          have p5 : 0 ≤ 5 * Real.log x := by linarith
          gcongr
      _ = (5 * Real.log x) ^ 4 * b := by ring
  rw [hsplit]
  calc ‖S1 + S2‖ ≤ ‖S1‖ + ‖S2‖ := norm_add_le _ _
    _ ≤ K₁ * x / Real.log x ^ A + (5 * Real.log x) ^ 4 * b := add_le_add hS1b hS2b
    _ = (K₁ + 625 * max C 0) * x / Real.log x ^ A := by
        rw [hb, Real.rpow_add hlog0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        have : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hlog0 _
        field_simp
        ring

end

end Goldbach1745928.V7.Lichtman
