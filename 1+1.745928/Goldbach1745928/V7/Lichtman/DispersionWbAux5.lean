import Goldbach1745928.V7.Lichtman.DispersionWbAux4
import Goldbach1745928.V7.Lichtman.DispersionUVAux

/-! # Aux for `LeafWbad`: reduction of `kSum ΦWB` to a sum over `(ℓ, m, n₁, n₂)` -/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- The majorant of one point `(ℓ, m, n₁, n₂)`. -/
def wbGT (z N Cl x : ℝ) (a : ℤ) (T₀ : ℝ) (ℓ m n₁ n₂ : ℕ) : ℝ :=
  if wbA a ℓ m n₁ ∧ wbA a ℓ m n₂ then
    (if wbBad z N Cl x a ℓ m n₁ n₂ then T₀ ^ 4 else 0) +
      (wbD a m n₁ ^ 6 + wbD a m n₂ ^ 6) / T₀ ^ 2
  else 0

theorem wbGT_nonneg (z N Cl x : ℝ) (a : ℤ) {T₀ : ℝ} (hT : 0 < T₀) (ℓ m n₁ n₂ : ℕ) :
    0 ≤ wbGT z N Cl x a T₀ ℓ m n₁ n₂ := by
  unfold wbGT
  have := wbD_nonneg a m n₁; have := wbD_nonneg a m n₂
  split_ifs <;> positivity

theorem indK_eq_wbI (a : ℤ) (ℓ ρ m n : ℕ) : indK a ℓ ρ m n = wbI a ℓ ρ m n := by
  unfold indK wbI wbX
  by_cases h : ((m * n : ℕ) : ℤ) = a
  · rw [if_pos h, if_neg]; rintro ⟨_, h2⟩; exact h2 (by rw [h, sub_self])
  · rw [if_neg h]
    have hne : ((m * n : ℕ) : ℤ) - a ≠ 0 := sub_ne_zero.mpr h
    have hiff : ((m * n : ℕ) : ℤ) ≡ a [ZMOD ((ℓ * ρ : ℕ) : ℤ)] ↔
        ((ℓ * ρ : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) - a :=
      ⟨fun h => Int.modEq_iff_dvd.mp h.symm, fun h => (Int.modEq_iff_dvd.mpr h).symm⟩
    by_cases h2 : ((ℓ * ρ : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) - a
    · rw [if_pos (hiff.mpr h2), if_pos ⟨h2, hne⟩]
    · rw [if_neg (fun h3 => h2 (hiff.mp h3)), if_neg (fun h3 => h2 h3.1)]

/-- `D₁²D₂² ≤ T⁴ + (D₁⁶ + D₂⁶)/T²`. -/
theorem wb_sq_split {D₁ D₂ T : ℝ} (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂) (hT : 0 < T) :
    D₁ ^ 2 * D₂ ^ 2 ≤ T ^ 4 + (D₁ ^ 6 + D₂ ^ 6) / T ^ 2 := by
  have hT2 : 0 < T ^ 2 := by positivity
  have hq : 0 ≤ (D₁ ^ 6 + D₂ ^ 6) / T ^ 2 := by positivity
  by_cases hc : D₁ * D₂ ≤ T ^ 2
  · have h0 : 0 ≤ D₁ * D₂ := mul_nonneg h1 h2
    have : (D₁ * D₂) ^ 2 ≤ (T ^ 2) ^ 2 := pow_le_pow_left₀ h0 hc 2
    nlinarith
  · push Not at hc
    have hp : 0 ≤ D₁ * D₂ := mul_nonneg h1 h2
    have amgm : 2 * (D₁ * D₂) ^ 3 ≤ D₁ ^ 6 + D₂ ^ 6 := by
      nlinarith [sq_nonneg (D₁ ^ 3 - D₂ ^ 3)]
    have k1 : D₁ ^ 2 * D₂ ^ 2 * T ^ 2 ≤ (D₁ * D₂) ^ 3 := by
      have : D₁ ^ 2 * D₂ ^ 2 * T ^ 2 ≤ D₁ ^ 2 * D₂ ^ 2 * (D₁ * D₂) :=
        mul_le_mul_of_nonneg_left hc.le (by positivity)
      nlinarith
    have k2 : D₁ ^ 2 * D₂ ^ 2 ≤ (D₁ ^ 6 + D₂ ^ 6) / T ^ 2 := by
      rw [le_div_iff₀ hT2]
      have : 0 ≤ (D₁ * D₂) ^ 3 := by positivity
      linarith
    have : 0 ≤ T ^ 4 := by positivity
    linarith

theorem allPrimeFactorsGt_mul {z : ℝ} {s r : ℕ} (hs : AllPrimeFactorsGt z s)
    (hr : AllPrimeFactorsGt z r) : AllPrimeFactorsGt z (s * r) := by
  intro p hp hd
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · exact hs p hp h
  · exact hr p hp h

/-- One tuple: `|λ| ΦWB ≤ [A₁ ∧ A₂ ∧ bad] · wbI₁ · wbI₂`. -/
theorem wb_tuple_le {z N Cl x : ℝ} {a : ℤ} (c c' : ℕ → ℕ → ℝ)
    (hc : ∀ e s, |c e s| ≤ 1) (hc' : ∀ f r, |c' f r| ≤ 1)
    (hcs : ∀ e s, c e s ≠ 0 → AllPrimeFactorsGt z s ∧ (e * s).Coprime a.natAbs)
    (hc'r : ∀ f r, c' f r ≠ 0 → AllPrimeFactorsGt z r ∧ (f * r).Coprime a.natAbs)
    {q : ℕ} (hqa : q.Coprime a.natAbs) (e f m n₁ n₂ : ℕ) (hn₁ : AllPrimeFactorsGt z n₁)
    (s₁ r₁ s₂ r₂ : ℕ) :
    |c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)| *
        ΦWB a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) m n₁ n₂ ≤
      (if wbA a (q * (e * f)) m n₁ ∧ wbA a (q * (e * f)) m n₂ ∧
          wbBad z N Cl x a (q * (e * f)) m n₁ n₂ then (1 : ℝ) else 0) *
        (wbI a (q * (e * f)) (s₁ * r₁) m n₁ * wbI a (q * (e * f)) (s₂ * r₂) m n₂) := by
  have hI1 := wbI_nonneg a (q * (e * f)) (s₁ * r₁) m n₁
  have hI2 := wbI_nonneg a (q * (e * f)) (s₂ * r₂) m n₂
  have hR : 0 ≤ (if wbA a (q * (e * f)) m n₁ ∧ wbA a (q * (e * f)) m n₂ ∧
      wbBad z N Cl x a (q * (e * f)) m n₁ n₂ then (1 : ℝ) else 0) *
      (wbI a (q * (e * f)) (s₁ * r₁) m n₁ * wbI a (q * (e * f)) (s₂ * r₂) m n₂) := by
    apply mul_nonneg _ (mul_nonneg hI1 hI2); split_ifs <;> norm_num
  by_cases hl : c e s₁ * c' f r₁ * (c e s₂ * c' f r₂) = 0
  · rw [hl, abs_zero, zero_mul]; exact hR
  unfold ΦWB
  by_cases hg : goodK a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) n₁ n₂
  · rw [if_pos hg, mul_zero]; exact hR
  rw [if_neg hg]
  unfold ΦW
  rw [indK_eq_wbI, indK_eq_wbI]
  have hlam : |c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_mul]
    have := hc e s₁; have := hc' f r₁; have := hc e s₂; have := hc' f r₂
    have h0 := abs_nonneg (c e s₁); have h0' := abs_nonneg (c' f r₁)
    have h0'' := abs_nonneg (c e s₂); have h0''' := abs_nonneg (c' f r₂)
    calc |c e s₁| * |c' f r₁| * (|c e s₂| * |c' f r₂|) ≤ 1 * 1 * (1 * 1) := by gcongr
      _ = 1 := by norm_num
  by_cases hw : wbI a (q * (e * f)) (s₁ * r₁) m n₁ * wbI a (q * (e * f)) (s₂ * r₂) m n₂ = 0
  · rw [hw, mul_zero, mul_zero]
  have hw1 : ((q * (e * f) * (s₁ * r₁) : ℕ) : ℤ) ∣ wbX a m n₁ ∧ wbX a m n₁ ≠ 0 := by
    by_contra h; apply hw; unfold wbI; rw [if_neg h, zero_mul]
  have hw2 : ((q * (e * f) * (s₂ * r₂) : ℕ) : ℤ) ∣ wbX a m n₂ ∧ wbX a m n₂ ≠ 0 := by
    by_contra h; apply hw; unfold wbI; rw [if_neg h, mul_zero]
  have hl1 := left_ne_zero_of_mul hl
  have hl2 := right_ne_zero_of_mul hl
  obtain ⟨hs₁r, hs₁a⟩ := hcs e s₁ (left_ne_zero_of_mul hl1)
  obtain ⟨hr₁r, hr₁a⟩ := hc'r f r₁ (right_ne_zero_of_mul hl1)
  obtain ⟨hs₂r, hs₂a⟩ := hcs e s₂ (left_ne_zero_of_mul hl2)
  obtain ⟨hr₂r, hr₂a⟩ := hc'r f r₂ (right_ne_zero_of_mul hl2)
  have hℓa : (q * (e * f)).Coprime a.natAbs :=
    Nat.Coprime.mul_left hqa (Nat.Coprime.mul_left (Nat.Coprime.coprime_mul_right hs₁a)
      (Nat.Coprime.coprime_mul_right hr₁a))
  have hρ₁a : (s₁ * r₁).Coprime a.natAbs :=
    Nat.Coprime.mul_left (Nat.Coprime.coprime_mul_left hs₁a) (Nat.Coprime.coprime_mul_left hr₁a)
  have hρ₂a : (s₂ * r₂).Coprime a.natAbs :=
    Nat.Coprime.mul_left (Nat.Coprime.coprime_mul_left hs₂a) (Nat.Coprime.coprime_mul_left hr₂a)
  have hbad := wb_bad_of_not_good hℓa hρ₁a hρ₂a (allPrimeFactorsGt_mul hs₂r hr₂r) hn₁
    hw1.1 hw2.1 hg
  have hA1 : wbA a (q * (e * f)) m n₁ :=
    ⟨(Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)).trans hw1.1, hw1.2, hℓa⟩
  have hA2 : wbA a (q * (e * f)) m n₂ :=
    ⟨(Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)).trans hw2.1, hw2.2, hℓa⟩
  rw [if_pos ⟨hA1, hA2, hbad⟩, one_mul]
  have : 0 ≤ wbI a (q * (e * f)) (s₁ * r₁) m n₁ * wbI a (q * (e * f)) (s₂ * r₂) m n₂ :=
    mul_nonneg hI1 hI2
  calc _ ≤ 1 * (wbI a (q * (e * f)) (s₁ * r₁) m n₁ * wbI a (q * (e * f)) (s₂ * r₂) m n₂) :=
        mul_le_mul_of_nonneg_right hlam this
    _ = _ := one_mul _

/-- The `ρ`-sums of one point are bounded by `wbGT`. -/
theorem wb_rho_le {z N Cl x T₀ : ℝ} (hT : 0 < T₀) {a : ℤ} (c c' : ℕ → ℕ → ℝ)
    (hc : ∀ e s, |c e s| ≤ 1) (hc' : ∀ f r, |c' f r| ≤ 1)
    (hcs : ∀ e s, c e s ≠ 0 → AllPrimeFactorsGt z s ∧ (e * s).Coprime a.natAbs)
    (hc'r : ∀ f r, c' f r ≠ 0 → AllPrimeFactorsGt z r ∧ (f * r).Coprime a.natAbs)
    {q : ℕ} (hqa : q.Coprime a.natAbs) (e f m n₁ n₂ : ℕ) (hn₁ : AllPrimeFactorsGt z n₁)
    (S R : ℝ) :
    ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
      |c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)| *
        ΦWB a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) m n₁ n₂ ≤
      wbGT z N Cl x a T₀ (q * (e * f)) m n₁ n₂ := by
  set ℓ := q * (e * f)
  set I : ℝ := if wbA a ℓ m n₁ ∧ wbA a ℓ m n₂ ∧ wbBad z N Cl x a ℓ m n₁ n₂ then 1 else 0
    with hIdef
  have hI0 : 0 ≤ I := by rw [hIdef]; split_ifs <;> norm_num
  calc _ ≤ ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
        I * (wbI a ℓ (s₁ * r₁) m n₁ * wbI a ℓ (s₂ * r₂) m n₂) :=
        sum_le_sum fun s₁ _ => sum_le_sum fun r₁ _ => sum_le_sum fun s₂ _ =>
          sum_le_sum fun r₂ _ =>
            wb_tuple_le c c' hc hc' hcs hc'r hqa e f m n₁ n₂ hn₁ s₁ r₁ s₂ r₂
    _ = I * ((∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, wbI a ℓ (s₁ * r₁) m n₁) *
          (∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R, wbI a ℓ (s₂ * r₂) m n₂)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine sum_congr rfl fun s₁ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine sum_congr rfl fun r₁ _ => ?_
        simp only [Finset.mul_sum]
    _ ≤ I * (wbD a m n₁ ^ 2 * wbD a m n₂ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hI0
        have h1 := wb_sum_pair_le (dyadic S) (dyadic R) ℓ (wbX a m n₁)
        have h2 := wb_sum_pair_le (dyadic S) (dyadic R) ℓ (wbX a m n₂)
        have p1 : 0 ≤ ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, wbI a ℓ (s₁ * r₁) m n₁ :=
          sum_nonneg fun _ _ => sum_nonneg fun _ _ => wbI_nonneg _ _ _ _ _
        unfold wbI at p1 ⊢
        unfold wbD
        exact mul_le_mul h1 h2 (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
          split_ifs <;> norm_num) (by positivity)
    _ ≤ wbGT z N Cl x a T₀ ℓ m n₁ n₂ := by
        unfold wbGT
        have d1 := wbD_nonneg a m n₁; have d2 := wbD_nonneg a m n₂
        have hs := wb_sq_split d1 d2 hT
        rw [hIdef]
        by_cases hA : wbA a ℓ m n₁ ∧ wbA a ℓ m n₂
        · rw [if_pos hA]
          by_cases hb : wbBad z N Cl x a ℓ m n₁ n₂
          · rw [if_pos ⟨hA.1, hA.2, hb⟩, if_pos hb, one_mul]; exact hs
          · rw [if_neg (fun h => hb h.2.2), if_neg hb, zero_mul]; positivity
        · rw [if_neg (fun h => hA ⟨h.1, h.2.1⟩), if_neg hA, zero_mul]

theorem wb_swap (N S R : ℝ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, g s₁ r₁ s₂ r₂ n₁ n₂ =
    ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R,
      ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R, g s₁ r₁ s₂ r₂ n₁ n₂ := by
  have h1 : ∀ (X : Finset ℕ) (G : ℕ → ℕ → ℕ → ℝ),
      ∑ y ∈ X, ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, G y n₁ n₂ =
        ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, ∑ y ∈ X, G y n₁ n₂ := by
    intro X G
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  rw [show (∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, g s₁ r₁ s₂ r₂ n₁ n₂) =
      ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S,
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, ∑ r₂ ∈ dyadic R, g s₁ r₁ s₂ r₂ n₁ n₂ from
    sum_congr rfl fun s₁ _ => sum_congr rfl fun r₁ _ => sum_congr rfl fun s₂ _ => h1 _ _]
  rw [show (∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S,
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, ∑ r₂ ∈ dyadic R, g s₁ r₁ s₂ r₂ n₁ n₂) =
      ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R,
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
        g s₁ r₁ s₂ r₂ n₁ n₂ from
    sum_congr rfl fun s₁ _ => sum_congr rfl fun r₁ _ => h1 _ _]
  rw [show (∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R,
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
        g s₁ r₁ s₂ r₂ n₁ n₂) =
      ∑ s₁ ∈ dyadic S, ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, ∑ r₁ ∈ dyadic R,
        ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R, g s₁ r₁ s₂ r₂ n₁ n₂ from
    sum_congr rfl fun s₁ _ => h1 _ _]
  exact h1 _ _

/-- **Reduction**: `|kSum ΦWB| ≤ ∑_{q,e,f,m,n₁,n₂} wbGT`. -/
theorem wb_reduce {x T₀ : ℝ} (hT : 0 < T₀) {a : ℤ} {α β γ : ℕ → ℝ} {c c' : ℕ → ℕ → ℝ}
    (hcc : CoreCoeffs x a α β γ c c') (N M Q E F S R Cl : ℝ) :
    |kSum α c c' a N M Q E F S R (ΦWB a N Cl x)| ≤
      ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ mRange M,
        ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, wbGT (z0 x) N Cl x a T₀ (q * (e * f)) m n₁ n₂ := by
  unfold kSum
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
  have hqa : q.Coprime a.natAbs := (Finset.mem_filter.mp hq).2
  have hΦ : ∀ ℓ ρ₁ ρ₂ n₁ n₂, 0 ≤ ΦWB a N Cl x ℓ ρ₁ ρ₂ m n₁ n₂ := by
    intro ℓ ρ₁ ρ₂ n₁ n₂
    have : ∀ ρ n, 0 ≤ indK a ℓ ρ m n := fun ρ n => by
      rw [indK_eq_wbI]; exact wbI_nonneg _ _ _ _ _
    unfold ΦWB ΦW; split_ifs
    · exact le_rfl
    · exact mul_nonneg (this _ _) (this _ _)
  rw [abs_mul, abs_of_nonneg (psi0_nonneg _)]
  have hψ1 : psi0 ((m : ℝ) / M) ≤ 1 :=
    MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.dyadicCutoff_le_one _
  have hin : |∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
      c e s₁ * c' f r₁ * (c e s₂ * c' f r₂) * ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
        α n₁ * α n₂ * ΦWB a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) m n₁ n₂| ≤
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, wbGT (z0 x) N Cl x a T₀ (q * (e * f)) m n₁ n₂ := by
    have hinner : ∀ s₁ r₁ s₂ r₂, |∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
        α n₁ * α n₂ * ΦWB a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) m n₁ n₂| ≤
        ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
          |α n₁| * |α n₂| * ΦWB a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) m n₁ n₂ := by
      intro s₁ r₁ s₂ r₂
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n₁ _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n₂ _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (hΦ _ _ _ _ _)]
    calc _ ≤ ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
          ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, |c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)| *
            (|α n₁| * |α n₂| * ΦWB a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) m n₁ n₂) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s₁ _ => ?_)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r₁ _ => ?_)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s₂ _ => ?_)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r₂ _ => ?_)
          rw [abs_mul]
          refine (mul_le_mul_of_nonneg_left (hinner s₁ r₁ s₂ r₂) (abs_nonneg _)).trans
            (le_of_eq ?_)
          simp only [Finset.mul_sum]
      _ = _ := wb_swap N S R _
      _ ≤ _ := sum_le_sum fun n₁ _ => sum_le_sum fun n₂ _ => ?_
    by_cases hα : α n₁ = 0
    · simp only [hα, abs_zero, zero_mul, mul_zero, sum_const_zero]
      exact wbGT_nonneg _ _ _ _ _ hT _ _ _ _
    have hr := hcc.hαr n₁ hα
    have hρ := wb_rho_le (N := N) (Cl := Cl) (x := x) hT c c' hcc.hc hcc.hc' hcc.hcs hcc.hc'r
      hqa e f m n₁ n₂ hr S R
    have hαα : |α n₁| * |α n₂| ≤ 1 := by
      have := hcc.hα n₁; have := hcc.hα n₂
      have := abs_nonneg (α n₁); have := abs_nonneg (α n₂)
      nlinarith
    have hρ0 : 0 ≤ ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
        |c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)| *
          ΦWB a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) m n₁ n₂ :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (abs_nonneg _) (hΦ _ _ _ _ _)
    calc _ = (|α n₁| * |α n₂|) * ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S,
          ∑ r₂ ∈ dyadic R, |c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)| *
            ΦWB a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) m n₁ n₂ := by
          simp only [Finset.mul_sum]
          refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
            sum_congr rfl fun _ _ => by ring
      _ ≤ 1 * wbGT (z0 x) N Cl x a T₀ (q * (e * f)) m n₁ n₂ :=
          mul_le_mul hαα hρ hρ0 zero_le_one
      _ = _ := one_mul _
  have h0 : 0 ≤ ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, wbGT (z0 x) N Cl x a T₀ (q * (e * f)) m n₁ n₂ :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => wbGT_nonneg _ _ _ _ _ hT _ _ _ _
  have := abs_nonneg (∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
      c e s₁ * c' f r₁ * (c e s₂ * c' f r₂) * ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
        α n₁ * α n₂ * ΦWB a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) m n₁ n₂)
  nlinarith [psi0_nonneg ((m : ℝ) / M)]

-- PLACEHOLDER_WB5

end

end Goldbach1745928.V7.Lichtman
