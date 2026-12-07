import Goldbach1745928.V7.Lichtman.Lemma44Bilinear

/-!
# Lemma 4.4 (bilinear form) with scales `Qᵢ ≥ 1/2`

`LichtmanProp52` allows `Qᵢ ≥ 1/2` (so that `q = 1 ∈ dyadic Qᵢ` is possible). This file
re-runs sinb's proof of `lichtmanLemma44_bilinear` with that range: for `Q < 1`,
`dyadic Q = {1}`, `1/φ(1) = 1 ≤ (2 log x)²` and `1` has no large smooth part.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem dyadic_eq_one {Q : ℝ} (h1 : 1 / 2 ≤ Q) (h2 : Q < 1) : dyadic Q = {1} := by
  unfold dyadic
  have e1 : ⌊Q⌋₊ = 0 := Nat.floor_eq_zero.mpr h2
  have e2 : ⌊2 * Q⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]; constructor <;> push_cast <;> linarith
  rw [e1, e2]; rfl

theorem not_largeSmoothPart_one {x : ℝ} (hx : 1 ≤ x) (hL : 1 ≤ Real.log x) :
    ¬ LargeSmoothPart x 1 := by
  unfold LargeSmoothPart
  have : smoothPart 1 (z0 x) = 1 := by simp [smoothPart]
  rw [this, not_lt]
  push_cast
  exact Real.one_le_rpow hx (one_div_nonneg.mpr (Real.log_nonneg hL))

theorem sum_dyadic_inv_totient_le_half {Q x : ℝ} (hQ : 1 / 2 ≤ Q) (hQx : Q ≤ x)
    (hL : 2 ≤ Real.log x) :
    ∑ q ∈ dyadic Q, (1 : ℝ) / q.totient ≤ (2 * Real.log x) ^ 2 := by
  rcases le_or_gt 1 Q with h | h
  · exact sum_dyadic_inv_totient_le h hQx hL
  · rw [dyadic_eq_one hQ h]
    simp only [Finset.sum_singleton, Nat.totient_one, Nat.cast_one, div_one]
    nlinarith

/-- Lemma 4.4 bilinear form, scales `Qᵢ ≥ 1/2`. -/
theorem lichtmanLemma44_bilinear_half :
    ∀ ε : ℝ, 0 < ε → ∀ c₀ : ℝ, 1 ≤ c₀ → ∀ A : ℝ, 0 < A →
    ∃ K X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
    ∀ N M Q₁ Q₂ Q₃ : ℝ, 1 ≤ N → 1 ≤ M → 1 / 2 ≤ Q₁ → 1 / 2 ≤ Q₂ → 1 / 2 ≤ Q₃ →
      N * M ≤ c₀ * x → N * (Q₁ * Q₂ * Q₃) ≤ x ^ (1 - ε) →
    ∀ a : ℤ, ∀ α β : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) → (∀ m, ‖β m‖ ≤ 1) →
    ∀ w : ℕ → ℕ → ℕ → ℂ, (∀ q₁ q₂ q₃, ‖w q₁ q₂ q₃‖ ≤ 1) →
      (∀ q₁ q₂ q₃, w q₁ q₂ q₃ ≠ 0 → (q₁ * q₂ * q₃).Coprime a.natAbs) →
      ∑ q₁ ∈ dyadic Q₁, ∑ q₂ ∈ dyadic Q₂, ∑ q₃ ∈ dyadic Q₃,
        (if LargeSmoothPart x q₂ ∨ LargeSmoothPart x q₃ then
          ‖w q₁ q₂ q₃ * lichtmanDelta α β N M a (q₁ * q₂ * q₃)‖ else 0) ≤
        K * x / Real.log x ^ A := by
  intro ε hε c₀ hc₀ A hA
  obtain ⟨K₁, X₁, hR⟩ := smoothModuliRecip (A + 4) (by linarith)
  have hev : ∀ᶠ x : ℝ in Filter.atTop, X₁ ≤ x ∧ 2 ≤ Real.log x ∧
      Real.log x ^ A ≤ x ^ ε ∧ 1 ≤ x ∧ 4 ≤ x ^ ε :=
    (Filter.eventually_ge_atTop X₁).and
      ((Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 2)).and
        ((eventually_logpow_le_rpow hε).and ((Filter.eventually_ge_atTop 1).and
          ((tendsto_rpow_atTop hε).eventually (Filter.eventually_ge_atTop 4)))))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨192 * c₀ * K₁ + 216, X₀, ?_⟩
  intro x hx N M Q₁ Q₂ Q₃ hN hM hQ₁ hQ₂ hQ₃ hNM hNQ a α β hα hβ w hw hwc
  obtain ⟨hxX, hL2, hLε, hx1, h4⟩ := hX₀ x hx
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  have hQQ : Q₁ * Q₂ * Q₃ ≤ x ^ (1 - ε) := by
    have : Q₁ * Q₂ * Q₃ ≤ N * (Q₁ * Q₂ * Q₃) := le_mul_of_one_le_left (by positivity) hN
    linarith
  have hx4 : 4 * x ^ (1 - ε) ≤ x := by
    calc 4 * x ^ (1 - ε) ≤ x ^ ε * x ^ (1 - ε) := by gcongr
      _ = x := by rw [← Real.rpow_add hx0]; simp
  have hQ₁x : Q₁ ≤ x := by
    have : Q₁ ≤ 4 * (Q₁ * Q₂ * Q₃) := by
      have : (1 : ℝ) / 4 ≤ Q₂ * Q₃ := by nlinarith
      nlinarith
    linarith
  have hQ₂x : Q₂ ≤ x := by
    have : Q₂ ≤ 4 * (Q₁ * Q₂ * Q₃) := by
      have : (1 : ℝ) / 4 ≤ Q₁ * Q₃ := by nlinarith
      nlinarith
    linarith
  have hQ₃x : Q₃ ≤ x := by
    have : Q₃ ≤ 4 * (Q₁ * Q₂ * Q₃) := by
      have : (1 : ℝ) / 4 ≤ Q₁ * Q₂ := by nlinarith
      nlinarith
    linarith
  have hpos : ∀ {Q : ℝ}, 1 / 2 ≤ Q → ∀ q ∈ dyadic Q, 0 < q := by
    intro Q hQ q hq
    rw [mem_dyadic (by linarith)] at hq
    have : (0 : ℝ) < q := by linarith [hq.1]
    exact_mod_cast this
  set g : ℕ → ℝ := fun q => 1 / (q.totient : ℝ)
  set b : ℕ → ℝ := fun q => (if LargeSmoothPart x q then 1 else 0) * g q
  have hg0 : ∀ q, 0 ≤ g q := fun q => by positivity
  have hb0 : ∀ q, 0 ≤ b q := fun q => by
    have : (0 : ℝ) ≤ (if LargeSmoothPart x q then 1 else 0) := by split_ifs <;> norm_num
    exact mul_nonneg this (hg0 q)
  -- termwise
  have hterm : ∀ q₁ ∈ dyadic Q₁, ∀ q₂ ∈ dyadic Q₂, ∀ q₃ ∈ dyadic Q₃,
      (if LargeSmoothPart x q₂ ∨ LargeSmoothPart x q₃ then
          ‖w q₁ q₂ q₃ * lichtmanDelta α β N M a (q₁ * q₂ * q₃)‖ else 0) ≤
        6 * N * M * (g q₁ * b q₂ * g q₃ + g q₁ * g q₂ * b q₃) + 8 * N := by
    intro q₁ h1 q₂ h2 q₃ h3
    exact triple_term_le hN hM α β hα hβ (w q₁ q₂ q₃) (hw q₁ q₂ q₃) (hpos hQ₁ q₁ h1)
      (hpos hQ₂ q₂ h2) (hpos hQ₃ q₃ h3) (hwc q₁ q₂ q₃) _ _
  have hsum : ∑ q₁ ∈ dyadic Q₁, ∑ q₂ ∈ dyadic Q₂, ∑ q₃ ∈ dyadic Q₃,
      (6 * N * M * (g q₁ * b q₂ * g q₃ + g q₁ * g q₂ * b q₃) + 8 * N) =
      6 * N * M * ((∑ q ∈ dyadic Q₁, g q) * (∑ q ∈ dyadic Q₂, b q) * (∑ q ∈ dyadic Q₃, g q) +
        (∑ q ∈ dyadic Q₁, g q) * (∑ q ∈ dyadic Q₂, g q) * (∑ q ∈ dyadic Q₃, b q)) +
      8 * N * (((dyadic Q₁).card : ℝ) * (dyadic Q₂).card * (dyadic Q₃).card) := by
    exact triple_sum_affine _ _ _ _ _ _ _ _ _ _ _
  have hle1 : ∑ q₁ ∈ dyadic Q₁, ∑ q₂ ∈ dyadic Q₂, ∑ q₃ ∈ dyadic Q₃,
      (if LargeSmoothPart x q₂ ∨ LargeSmoothPart x q₃ then
          ‖w q₁ q₂ q₃ * lichtmanDelta α β N M a (q₁ * q₂ * q₃)‖ else 0) ≤ _ :=
    Finset.sum_le_sum (fun q₁ h1 => Finset.sum_le_sum (fun q₂ h2 =>
      Finset.sum_le_sum (fun q₃ h3 => hterm q₁ h1 q₂ h2 q₃ h3)))
  rw [hsum] at hle1
  refine hle1.trans ?_
  -- the factors
  have hb_eq : ∀ Q : ℝ, ∑ q ∈ dyadic Q, b q =
      ∑ q ∈ (dyadic Q).filter (fun q => x ^ (1 / Real.log (Real.log x)) <
        (smoothPart q (z0 x) : ℝ)), (1 : ℝ) / q.totient := by
    intro Q
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [b, g]
    by_cases h : LargeSmoothPart x q
    · have h' : x ^ (1 / Real.log (Real.log x)) < (smoothPart q (z0 x) : ℝ) := h
      rw [if_pos h, if_pos h', one_mul]
    · have h' : ¬ x ^ (1 / Real.log (Real.log x)) < (smoothPart q (z0 x) : ℝ) := h
      rw [if_neg h, if_neg h', zero_mul]
  have hK0 : 0 ≤ K₁ / L ^ (A + 4) := (Finset.sum_nonneg fun q _ => by positivity).trans
    (hR x hxX 1 le_rfl hx1)
  have hB : ∀ Q : ℝ, 1 / 2 ≤ Q → Q ≤ x → ∑ q ∈ dyadic Q, b q ≤ K₁ / L ^ (A + 4) := by
    intro Q hQ hQx
    rcases le_or_gt 1 Q with h | h
    · rw [hb_eq]
      exact hR x hxX Q h hQx
    · rw [dyadic_eq_one hQ h, Finset.sum_singleton]
      simp only [b, if_neg (not_largeSmoothPart_one hx1 (by linarith)), zero_mul]
      exact hK0
  have hG : ∀ Q : ℝ, 1 / 2 ≤ Q → Q ≤ x → ∑ q ∈ dyadic Q, g q ≤ (2 * L) ^ 2 :=
    fun Q hQ hQx => sum_dyadic_inv_totient_le_half hQ hQx hL2
  set R := K₁ / L ^ (A + 4) with hRdef
  have hB2 := hB Q₂ hQ₂ hQ₂x
  have hB3 := hB Q₃ hQ₃ hQ₃x
  have hG1 := hG Q₁ hQ₁ hQ₁x
  have hG2 := hG Q₂ hQ₂ hQ₂x
  have hG3 := hG Q₃ hQ₃ hQ₃x
  have sb2 : 0 ≤ ∑ q ∈ dyadic Q₂, b q := Finset.sum_nonneg (fun q _ => hb0 q)
  have sb3 : 0 ≤ ∑ q ∈ dyadic Q₃, b q := Finset.sum_nonneg (fun q _ => hb0 q)
  have sg1 : 0 ≤ ∑ q ∈ dyadic Q₁, g q := Finset.sum_nonneg (fun q _ => hg0 q)
  have sg2 : 0 ≤ ∑ q ∈ dyadic Q₂, g q := Finset.sum_nonneg (fun q _ => hg0 q)
  have sg3 : 0 ≤ ∑ q ∈ dyadic Q₃, g q := Finset.sum_nonneg (fun q _ => hg0 q)
  have hR0 : 0 ≤ R := sb2.trans hB2
  have hL4 : 0 ≤ (2 * L) ^ 2 := by positivity
  have t1 : (∑ q ∈ dyadic Q₁, g q) * (∑ q ∈ dyadic Q₂, b q) * (∑ q ∈ dyadic Q₃, g q) ≤
      (2 * L) ^ 2 * R * (2 * L) ^ 2 :=
    mul_le_mul (mul_le_mul hG1 hB2 sb2 hL4) hG3 sg3 (mul_nonneg hL4 hR0)
  have t2 : (∑ q ∈ dyadic Q₁, g q) * (∑ q ∈ dyadic Q₂, g q) * (∑ q ∈ dyadic Q₃, b q) ≤
      (2 * L) ^ 2 * (2 * L) ^ 2 * R :=
    mul_le_mul (mul_le_mul hG1 hG2 sg2 hL4) hB3 sb3 (mul_nonneg hL4 hL4)
  have hc1 := card_dyadic_le (by linarith : (0 : ℝ) ≤ Q₁)
  have hc2 := card_dyadic_le (by linarith : (0 : ℝ) ≤ Q₂)
  have hc3 := card_dyadic_le (by linarith : (0 : ℝ) ≤ Q₃)
  have hcard : ((dyadic Q₁).card : ℝ) * (dyadic Q₂).card * (dyadic Q₃).card ≤
      27 * (Q₁ * Q₂ * Q₃) := by
    have e : 27 * (Q₁ * Q₂ * Q₃) = (3 * Q₁) * (3 * Q₂) * (3 * Q₃) := by ring
    rw [e]
    exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith))
      (by linarith) (by positivity) (by positivity)
  have hNM0 : 0 ≤ 6 * N * M := by positivity
  have part1 : 6 * N * M *
      ((∑ q ∈ dyadic Q₁, g q) * (∑ q ∈ dyadic Q₂, b q) * (∑ q ∈ dyadic Q₃, g q) +
        (∑ q ∈ dyadic Q₁, g q) * (∑ q ∈ dyadic Q₂, g q) * (∑ q ∈ dyadic Q₃, b q)) ≤
      192 * c₀ * K₁ * x / L ^ A := by
    have hLA : L ^ (A + 4) = L ^ A * L ^ 4 := by
      rw [Real.rpow_add hL0]
      congr 1
      exact_mod_cast Real.rpow_natCast L 4
    have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
    have e : 192 * c₀ * K₁ * x / L ^ A = (6 * (c₀ * x)) * (32 * L ^ 4 * R) := by
      rw [hRdef, hLA]; field_simp; ring
    rw [e]
    have hsum2 : (∑ q ∈ dyadic Q₁, g q) * (∑ q ∈ dyadic Q₂, b q) * (∑ q ∈ dyadic Q₃, g q) +
        (∑ q ∈ dyadic Q₁, g q) * (∑ q ∈ dyadic Q₂, g q) * (∑ q ∈ dyadic Q₃, b q) ≤
        32 * L ^ 4 * R := by
      have : (2 * L) ^ 2 * R * (2 * L) ^ 2 + (2 * L) ^ 2 * (2 * L) ^ 2 * R = 32 * L ^ 4 * R := by
        ring
      linarith [t1, t2]
    have hpos2 : 0 ≤ 32 * L ^ 4 * R := by positivity
    calc 6 * N * M * _ ≤ 6 * N * M * (32 * L ^ 4 * R) :=
          mul_le_mul_of_nonneg_left hsum2 hNM0
      _ ≤ (6 * (c₀ * x)) * (32 * L ^ 4 * R) := by
          apply mul_le_mul_of_nonneg_right _ hpos2; linarith
  have part2 : 8 * N * (((dyadic Q₁).card : ℝ) * (dyadic Q₂).card * (dyadic Q₃).card) ≤
      216 * x / L ^ A := by
    have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
    have h1 : 8 * N * (((dyadic Q₁).card : ℝ) * (dyadic Q₂).card * (dyadic Q₃).card) ≤
        216 * x ^ (1 - ε) := by
      calc 8 * N * (((dyadic Q₁).card : ℝ) * (dyadic Q₂).card * (dyadic Q₃).card)
          ≤ 8 * N * (27 * (Q₁ * Q₂ * Q₃)) :=
            mul_le_mul_of_nonneg_left hcard (by linarith)
        _ = 216 * (N * (Q₁ * Q₂ * Q₃)) := by ring
        _ ≤ 216 * x ^ (1 - ε) := by linarith
    have h2 : x ^ (1 - ε) ≤ x / L ^ A := by
      rw [Real.rpow_sub hx0, Real.rpow_one, div_le_div_iff₀ (Real.rpow_pos_of_pos hx0 ε) hLApos]
      exact mul_le_mul_of_nonneg_left hLε hx0.le
    calc _ ≤ 216 * x ^ (1 - ε) := h1
      _ ≤ 216 * (x / L ^ A) := by linarith
      _ = 216 * x / L ^ A := by ring
  have e : (192 * c₀ * K₁ + 216) * x / L ^ A = 192 * c₀ * K₁ * x / L ^ A + 216 * x / L ^ A := by
    ring
  rw [e]
  linarith

end

end Goldbach1745928.V7.Lichtman
