import Goldbach1745928.V7.Lichtman.Dispersion
import Goldbach1745928.V7.Lichtman.DispersionLemma44Half
import Goldbach1745928.V7.Lichtman.Prop52Proof

/-!
# Bookkeeping for `prop52AReal_of_core`: dyadic covers and the rough/smooth reindexing
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- The dyadic scales `2^j / 2`. -/
def dyScale (j : ℕ) : ℝ := (2 : ℝ) ^ j / 2

theorem dyScale_ge (j : ℕ) : 1 / 2 ≤ dyScale j := by
  unfold dyScale
  have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  linarith

theorem floor_two_pow (j : ℕ) : ⌊(2 : ℝ) ^ j⌋₊ = 2 ^ j := by
  rw [show (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]

theorem dyadic_dyScale_succ (j : ℕ) : dyadic (dyScale (j + 1)) = Ioc (2 ^ j) (2 ^ (j + 1)) := by
  unfold dyadic dyScale
  have h1 : (2 : ℝ) ^ (j + 1) / 2 = (2 : ℝ) ^ j := by rw [pow_succ]; ring
  have h2 : 2 * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 1) := by ring
  rw [h1, h2, floor_two_pow, floor_two_pow]

theorem dyadic_dyScale_zero : dyadic (dyScale 0) = Ioc 0 1 := by
  unfold dyadic dyScale
  norm_num

/-- `∑_{0<n≤2^J} f n = ∑_{j≤J} ∑_{n ∼ 2^j/2} f n`. -/
theorem sum_Ioc_two_pow_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (J : ℕ) :
    ∑ n ∈ Ioc 0 (2 ^ J), f n = ∑ j ∈ range (J + 1), ∑ n ∈ dyadic (dyScale j), f n := by
  induction J with
  | zero => simp only [dyadic_dyScale_zero, zero_add, range_one, sum_singleton, pow_zero]
  | succ J ih =>
    rw [sum_range_succ, ← ih, dyadic_dyScale_succ,
      Finset.sum_Ioc_consecutive _ (Nat.zero_le _)
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ J))]

/-- Rough/smooth reindexing of a sum over moduli. -/
theorem sum_rough_smooth {M : Type*} [AddCommMonoid M] (D T₁ T₂ : Finset ℕ) (hD : 0 ∉ D)
    (z : ℝ) (g : ℕ → M)
    (hg : ∀ q ∈ D, g q ≠ 0 → smoothPart q z ∈ T₁ ∧ roughPart q z ∈ T₂) :
    ∑ q ∈ D, g q = ∑ e ∈ T₁, ∑ s ∈ T₂,
      if e * s ∈ D ∧ smoothPart (e * s) z = e ∧ roughPart (e * s) z = s then g (e * s)
      else 0 := by
  rw [← Finset.sum_product']
  have key : ∀ q ∈ D, smoothPart q z * roughPart q z = q := fun q hq => by
    rw [mul_comm]; exact rough_mul_smooth q (fun h => hD (h ▸ hq)) z
  apply Finset.sum_bij_ne_zero (fun q _ _ => (smoothPart q z, roughPart q z))
  · intro q hq hne
    exact Finset.mem_product.mpr (hg q hq hne)
  · intro q₁ h₁ _ q₂ h₂ _ heq
    simp only [Prod.mk.injEq] at heq
    rw [← key q₁ h₁, ← key q₂ h₂, heq.1, heq.2]
  · rintro ⟨e, s⟩ _ hne
    by_cases hc : e * s ∈ D ∧ smoothPart (e * s) z = e ∧ roughPart (e * s) z = s
    · refine ⟨e * s, hc.1, ?_, ?_⟩
      · simp only [hc, and_self, if_true] at hne; exact hne
      · simp [hc.2.1, hc.2.2]
    · simp [hc] at hne
  · intro q hq _
    have hc : smoothPart q z * roughPart q z ∈ D ∧
        smoothPart (smoothPart q z * roughPart q z) z = smoothPart q z ∧
        roughPart (smoothPart q z * roughPart q z) z = roughPart q z := by
      rw [key q hq]; exact ⟨hq, rfl, rfl⟩
    simp only [hc, and_self, if_true]
    rw [key q hq]

/-- The scale conditions of one dyadic block. -/
theorem coreScales_of {ε c₀ x N M Q₁ Q₂ Q₃ E F S R y : ℝ} {a : ℤ} (hx : 1 < x)
    (h8 : (2 : ℝ) ^ 7 ≤ x ^ (ε / 2)) (hy0 : 0 ≤ y) (hy : y ^ 2 ≤ x ^ (ε / 1000))
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hQ₁ : 1 / 2 ≤ Q₁) (hQ₂ : 1 / 2 ≤ Q₂) (hQ₃ : 1 / 2 ≤ Q₃)
    (hx1 : x ≤ c₀ * (N * M)) (hx2 : N * M ≤ c₀ * x) (ha0 : a ≠ 0)
    (ha : (|(a : ℝ)|) < x ^ (1 + ε / 4)) (hsc : Prop52Scales ε x N Q₁ Q₂ Q₃ a)
    (hE : 1 / 2 ≤ E) (hE' : E ≤ y) (hF : 1 / 2 ≤ F) (hF' : F ≤ y)
    (hS : 1 / 2 ≤ S) (hS' : S ≤ 2 * Q₂) (hR : 1 / 2 ≤ R) (hR' : R ≤ 2 * Q₃) :
    CoreScales ε c₀ x N M Q₁ E F S R a := by
  have hx0 : 0 < x := by linarith
  have hS0 : 0 < S := by linarith
  have hR0 : 0 < R := by linarith
  have hsplit : ∀ t u : ℝ, x ^ (ε / 2) * x ^ t = x ^ u → u = ε / 2 + t → True :=
    fun _ _ _ _ => trivial
  clear hsplit
  have hmul : ∀ t : ℝ, (2 : ℝ) ^ 7 * x ^ t ≤ x ^ (ε / 2 + t) := fun t => by
    rw [Real.rpow_add hx0]; exact mul_le_mul_of_nonneg_right h8 (by positivity)
  refine ⟨hN, hM, hQ₁, hE, hF, hS, hR, hx1, hx2, ?_, hsc.q1, ?_, ha0, ha, ?_, ?_⟩
  · calc E * F ≤ y * y := mul_le_mul hE' hF' (by linarith) hy0
      _ = y ^ 2 := by ring
      _ ≤ _ := hy
  · have h1 := hsc.q23
    calc N ^ 2 * R ^ 2 * S ≤ N ^ 2 * (2 * Q₃) ^ 2 * (2 * Q₂) := by gcongr
      _ = 2 ^ 3 * (N ^ 2 * Q₂ * Q₃ ^ 2) := by ring
      _ ≤ 2 ^ 7 * (N ^ 2 * Q₂ * Q₃ ^ 2) := by
          gcongr <;> norm_num
      _ < 2 ^ 7 * x ^ (1 - 8 * ε) := by gcongr
      _ ≤ x ^ (ε / 2 + (1 - 8 * ε)) := hmul _
      _ = x ^ (1 - 15 * ε / 2) := by ring_nf
  · have h1 := hsc.resid
    have hA : 0 ≤ (|(a : ℝ)|) ^ lichtmanTheta := Real.rpow_nonneg (abs_nonneg _) _
    calc (|(a : ℝ)|) ^ lichtmanTheta * N * R ^ 2 * S ^ 5 * Q₁
        ≤ (|(a : ℝ)|) ^ lichtmanTheta * N * (2 * Q₃) ^ 2 * (2 * Q₂) ^ 5 * Q₁ := by gcongr
      _ = 2 ^ 7 * ((|(a : ℝ)|) ^ lichtmanTheta * N * Q₁ * Q₂ ^ 5 * Q₃ ^ 2) := by ring
      _ < 2 ^ 7 * x ^ (2 - 15 * ε) := by gcongr
      _ ≤ x ^ (ε / 2 + (2 - 15 * ε)) := hmul _
      _ = x ^ (2 - 29 * ε / 2) := by ring_nf
  · have h1 := hsc.spec
    have hN0 : 0 < N := by linarith
    have hθ : lichtmanTheta = 7 / 32 := rfl
    rw [show (N * R / S) ^ (2 * lichtmanTheta) * N * R ^ 2 * S ^ 5 * Q₁ =
      (N * R / S) ^ (2 * lichtmanTheta) * N * Q₁ * S ^ 5 * R ^ 2 by ring,
      spec_term_eq_v7 hN0 hS0 hR0]
    rw [spec_term_eq_v7 hN0 (by linarith) (by linarith)] at h1
    have e5 : (0 : ℝ) ≤ 5 - 2 * lichtmanTheta := by rw [hθ]; norm_num
    have e2 : (0 : ℝ) ≤ 2 + 2 * lichtmanTheta := by rw [hθ]; norm_num
    have hSp : S ^ ((5 : ℝ) - 2 * lichtmanTheta) ≤ (2 * Q₂) ^ ((5 : ℝ) - 2 * lichtmanTheta) :=
      Real.rpow_le_rpow hS0.le hS' e5
    have hRp : R ^ ((2 : ℝ) + 2 * lichtmanTheta) ≤ (2 * Q₃) ^ ((2 : ℝ) + 2 * lichtmanTheta) :=
      Real.rpow_le_rpow hR0.le hR' e2
    have h2 : (2 * Q₂) ^ ((5 : ℝ) - 2 * lichtmanTheta) * (2 * Q₃) ^ ((2 : ℝ) + 2 * lichtmanTheta)
        = 2 ^ 7 * (Q₂ ^ ((5 : ℝ) - 2 * lichtmanTheta) * Q₃ ^ ((2 : ℝ) + 2 * lichtmanTheta)) := by
      rw [Real.mul_rpow (by norm_num) (by linarith), Real.mul_rpow (by norm_num) (by linarith)]
      have : (2 : ℝ) ^ ((5 : ℝ) - 2 * lichtmanTheta) * 2 ^ ((2 : ℝ) + 2 * lichtmanTheta) =
          2 ^ 7 := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      calc _ = ((2 : ℝ) ^ ((5 : ℝ) - 2 * lichtmanTheta) * 2 ^ ((2 : ℝ) + 2 * lichtmanTheta)) *
              (Q₂ ^ ((5 : ℝ) - 2 * lichtmanTheta) * Q₃ ^ ((2 : ℝ) + 2 * lichtmanTheta)) := by ring
        _ = _ := by rw [this]
    have hNp : 0 ≤ N ^ (1 + 2 * lichtmanTheta) := Real.rpow_nonneg hN0.le _
    calc N ^ (1 + 2 * lichtmanTheta) * Q₁ * S ^ ((5 : ℝ) - 2 * lichtmanTheta) *
          R ^ ((2 : ℝ) + 2 * lichtmanTheta)
        ≤ N ^ (1 + 2 * lichtmanTheta) * Q₁ * (2 * Q₂) ^ ((5 : ℝ) - 2 * lichtmanTheta) *
          (2 * Q₃) ^ ((2 : ℝ) + 2 * lichtmanTheta) := by
          have : 0 ≤ N ^ (1 + 2 * lichtmanTheta) * Q₁ := by positivity
          calc _ = N ^ (1 + 2 * lichtmanTheta) * Q₁ * (S ^ ((5 : ℝ) - 2 * lichtmanTheta) *
                R ^ ((2 : ℝ) + 2 * lichtmanTheta)) := by ring
            _ ≤ N ^ (1 + 2 * lichtmanTheta) * Q₁ * ((2 * Q₂) ^ ((5 : ℝ) - 2 * lichtmanTheta) *
                (2 * Q₃) ^ ((2 : ℝ) + 2 * lichtmanTheta)) := by
                exact mul_le_mul_of_nonneg_left (mul_le_mul hSp hRp (Real.rpow_nonneg hR0.le _)
                    (Real.rpow_nonneg (by linarith) _)) this
            _ = _ := by ring
      _ = 2 ^ 7 * (N ^ (1 + 2 * lichtmanTheta) * Q₁ * Q₂ ^ ((5 : ℝ) - 2 * lichtmanTheta) *
          Q₃ ^ ((2 : ℝ) + 2 * lichtmanTheta)) := by
          calc _ = N ^ (1 + 2 * lichtmanTheta) * Q₁ * ((2 * Q₂) ^ ((5 : ℝ) - 2 * lichtmanTheta) *
                (2 * Q₃) ^ ((2 : ℝ) + 2 * lichtmanTheta)) := by ring
            _ = _ := by rw [h2]; ring
      _ < 2 ^ 7 * x ^ (2 - 15 * ε) := by gcongr
      _ ≤ x ^ (ε / 2 + (2 - 15 * ε)) := hmul _
      _ = x ^ (2 - 29 * ε / 2) := by ring_nf

theorem smoothPart_pos (n : ℕ) (z : ℝ) : 0 < smoothPart n z := by
  unfold smoothPart
  apply Finset.prod_pos
  intro p hp
  have : p.Prime := Nat.prime_of_mem_primeFactors
    (Nat.support_factorization n ▸ (Finset.mem_filter.mp hp).1)
  exact pow_pos this.pos _

theorem roughPart_pos (n : ℕ) (z : ℝ) : 0 < roughPart n z := by
  unfold roughPart
  apply Finset.prod_pos
  intro p hp
  have : p.Prime := Nat.prime_of_mem_primeFactors
    (Nat.support_factorization n ▸ (Finset.mem_filter.mp hp).1)
  exact pow_pos this.pos _

theorem roughPart_le {n : ℕ} (hn : n ≠ 0) (z : ℝ) : roughPart n z ≤ n := by
  conv_rhs => rw [← rough_mul_smooth n hn z]
  exact Nat.le_mul_of_pos_right _ (smoothPart_pos n z)

theorem smoothPart_le {n : ℕ} (hn : n ≠ 0) (z : ℝ) : smoothPart n z ≤ n := by
  conv_rhs => rw [← rough_mul_smooth n hn z]
  exact Nat.le_mul_of_pos_left _ (roughPart_pos n z)

/-- Rough/smooth reindexing followed by dyadic decomposition of both factors. -/
theorem sum_rough_smooth_dyadic {M : Type*} [AddCommMonoid M] (D : Finset ℕ) (hD : 0 ∉ D)
    (z : ℝ) (Je Js : ℕ) (g : ℕ → M)
    (hg : ∀ q ∈ D, g q ≠ 0 → smoothPart q z ≤ 2 ^ Je ∧ roughPart q z ≤ 2 ^ Js) :
    ∑ q ∈ D, g q = ∑ j ∈ range (Je + 1), ∑ k ∈ range (Js + 1),
      ∑ e ∈ dyadic (dyScale j), ∑ s ∈ dyadic (dyScale k),
        if e * s ∈ D ∧ smoothPart (e * s) z = e ∧ roughPart (e * s) z = s then g (e * s)
        else 0 := by
  rw [sum_rough_smooth D (Ioc 0 (2 ^ Je)) (Ioc 0 (2 ^ Js)) hD z g (fun q hq hne => by
    obtain ⟨h1, h2⟩ := hg q hq hne
    exact ⟨Finset.mem_Ioc.mpr ⟨smoothPart_pos q z, h1⟩,
      Finset.mem_Ioc.mpr ⟨roughPart_pos q z, h2⟩⟩)]
  rw [sum_Ioc_two_pow_eq]
  apply sum_congr rfl; intro j _
  rw [Finset.sum_congr rfl (fun e _ => sum_Ioc_two_pow_eq (fun s =>
    if e * s ∈ D ∧ smoothPart (e * s) z = e ∧ roughPart (e * s) z = s then g (e * s)
    else 0) Js)]
  exact Finset.sum_comm

end

end Goldbach1745928.V7.Lichtman
