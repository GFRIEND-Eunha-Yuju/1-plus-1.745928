import Goldbach1745928.V7.Lichtman.DispersionWbAux2

/-!
# `LeafWbad`, step 1: pointwise bound of one tuple of `kSum ΦWB`

`wbG ℓ m n₁ n₂ = 1_{wbA₁ ∧ wbA₂ ∧ wbBad} τ(X₁)² τ(X₂)²` dominates the inner sum over
`s₁, r₁, s₂, r₂` (divisor counting `wb_sum_pair_le`).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

def wbG (z N Cl x : ℝ) (a : ℤ) (ℓ m n₁ n₂ : ℕ) : ℝ :=
  if wbA a ℓ m n₁ ∧ wbA a ℓ m n₂ ∧ wbBad z N Cl x a ℓ m n₁ n₂ then
    wbD a m n₁ ^ 2 * wbD a m n₂ ^ 2 else 0

theorem wbG_nonneg (z N Cl x : ℝ) (a : ℤ) (ℓ m n₁ n₂ : ℕ) : 0 ≤ wbG z N Cl x a ℓ m n₁ n₂ := by
  unfold wbG; split_ifs <;> positivity

theorem wbH_dvd_of_indK {a : ℤ} {ℓ ρ m n : ℕ} (h : indK a ℓ ρ m n ≠ 0) :
    ((ℓ * ρ : ℕ) : ℤ) ∣ wbX a m n ∧ wbX a m n ≠ 0 := by
  unfold indK at h
  split_ifs at h with h1 h2
  · exact absurd rfl h
  · refine ⟨?_, fun h0 => h1 (by unfold wbX at h0; omega)⟩
    exact (Int.ModEq.dvd h2.symm)
  · exact absurd rfl h

theorem wbH_indK_le (a : ℤ) (ℓ ρ m n : ℕ) : |indK a ℓ ρ m n| ≤ 1 := by
  unfold indK; split_ifs <;> norm_num

theorem wbH_rough_mul {z : ℝ} {s r : ℕ} (hs : AllPrimeFactorsGt z s) (hr : AllPrimeFactorsGt z r) :
    AllPrimeFactorsGt z (s * r) := by
  intro p hp hpd
  rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
  · exact hs p hp h
  · exact hr p hp h

theorem wbH_term_le {x : ℝ} {a : ℤ} {α β γ : ℕ → ℝ} {c c' : ℕ → ℕ → ℝ}
    (hco : CoreCoeffs x a α β γ c c') (N Cl : ℝ) {q e f s₁ r₁ s₂ r₂ m n₁ n₂ : ℕ}
    (hq : q.Coprime a.natAbs) :
    |c e s₁ * c' f r₁ * (c e s₂ * c' f r₂) *
        (α n₁ * α n₂ * ΦWB a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) m n₁ n₂)| ≤
      wbI a (q * (e * f)) (s₁ * r₁) m n₁ * wbI a (q * (e * f)) (s₂ * r₂) m n₂ *
        (if wbA a (q * (e * f)) m n₁ ∧ wbA a (q * (e * f)) m n₂ ∧
            wbBad (z0 x) N Cl x a (q * (e * f)) m n₁ n₂ then 1 else 0) := by
  set T := c e s₁ * c' f r₁ * (c e s₂ * c' f r₂) *
        (α n₁ * α n₂ * ΦWB a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) m n₁ n₂) with hT
  have hRHS0 : 0 ≤ wbI a (q * (e * f)) (s₁ * r₁) m n₁ * wbI a (q * (e * f)) (s₂ * r₂) m n₂ *
        (if wbA a (q * (e * f)) m n₁ ∧ wbA a (q * (e * f)) m n₂ ∧
            wbBad (z0 x) N Cl x a (q * (e * f)) m n₁ n₂ then (1 : ℝ) else 0) := by
    have := wbI_nonneg a (q * (e * f)) (s₁ * r₁) m n₁
    have := wbI_nonneg a (q * (e * f)) (s₂ * r₂) m n₂
    apply mul_nonneg (mul_nonneg ‹_› ‹_›); split_ifs <;> norm_num
  by_cases hT0 : T = 0
  · rw [hT0, abs_zero]; exact hRHS0
  -- all factors nonzero
  have hc1 : c e s₁ ≠ 0 := fun h => hT0 (by rw [hT, h]; ring)
  have hc2 : c' f r₁ ≠ 0 := fun h => hT0 (by rw [hT, h]; ring)
  have hc3 : c e s₂ ≠ 0 := fun h => hT0 (by rw [hT, h]; ring)
  have hc4 : c' f r₂ ≠ 0 := fun h => hT0 (by rw [hT, h]; ring)
  have ha1 : α n₁ ≠ 0 := fun h => hT0 (by rw [hT, h]; ring)
  have hΦ : ΦWB a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) m n₁ n₂ ≠ 0 :=
    fun h => hT0 (by rw [hT, h]; ring)
  unfold ΦWB at hΦ
  split_ifs at hΦ with hg
  · exact absurd rfl hΦ
  unfold ΦW at hΦ
  have hi1 : indK a (q * (e * f)) (s₁ * r₁) m n₁ ≠ 0 := fun h => hΦ (by rw [h]; ring)
  have hi2 : indK a (q * (e * f)) (s₂ * r₂) m n₂ ≠ 0 := fun h => hΦ (by rw [h]; ring)
  obtain ⟨hd1, hX1⟩ := wbH_dvd_of_indK hi1
  obtain ⟨hd2, hX2⟩ := wbH_dvd_of_indK hi2
  obtain ⟨hs1r, hs1a⟩ := hco.hcs e s₁ hc1
  obtain ⟨hr1r, hr1a⟩ := hco.hc'r f r₁ hc2
  obtain ⟨hs2r, hs2a⟩ := hco.hcs e s₂ hc3
  obtain ⟨hr2r, hr2a⟩ := hco.hc'r f r₂ hc4
  have hea : e.Coprime a.natAbs := Nat.Coprime.coprime_dvd_left (dvd_mul_right e s₁) hs1a
  have hfa : f.Coprime a.natAbs := Nat.Coprime.coprime_dvd_left (dvd_mul_right f r₁) hr1a
  have hs1a' : s₁.Coprime a.natAbs := Nat.Coprime.coprime_dvd_left (dvd_mul_left s₁ e) hs1a
  have hr1a' : r₁.Coprime a.natAbs := Nat.Coprime.coprime_dvd_left (dvd_mul_left r₁ f) hr1a
  have hs2a' : s₂.Coprime a.natAbs := Nat.Coprime.coprime_dvd_left (dvd_mul_left s₂ e) hs2a
  have hr2a' : r₂.Coprime a.natAbs := Nat.Coprime.coprime_dvd_left (dvd_mul_left r₂ f) hr2a
  have hℓ : (q * (e * f)).Coprime a.natAbs :=
    Nat.Coprime.mul_left hq (Nat.Coprime.mul_left hea hfa)
  have hbad := wb_bad_of_not_good (z := z0 x) hℓ (Nat.Coprime.mul_left hs1a' hr1a')
    (Nat.Coprime.mul_left hs2a' hr2a') (wbH_rough_mul hs2r hr2r) (hco.hαr n₁ ha1) hd1 hd2 hg
  have hA1 : wbA a (q * (e * f)) m n₁ :=
    ⟨(Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)).trans hd1, hX1, hℓ⟩
  have hA2 : wbA a (q * (e * f)) m n₂ :=
    ⟨(Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)).trans hd2, hX2, hℓ⟩
  have hI1 : wbI a (q * (e * f)) (s₁ * r₁) m n₁ = 1 := by unfold wbI; rw [if_pos ⟨hd1, hX1⟩]
  have hI2 : wbI a (q * (e * f)) (s₂ * r₂) m n₂ = 1 := by unfold wbI; rw [if_pos ⟨hd2, hX2⟩]
  rw [hI1, hI2, if_pos ⟨hA1, hA2, hbad⟩, hT]
  have b1 := hco.hc e s₁; have b2 := hco.hc' f r₁; have b3 := hco.hc e s₂
  have b4 := hco.hc' f r₂; have b5 := hco.hα n₁; have b6 := hco.hα n₂
  have b7 : |ΦWB a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) m n₁ n₂| ≤ 1 := by
    unfold ΦWB; rw [if_neg hg]
    unfold ΦW; rw [abs_mul]
    exact mul_le_one₀ (wbH_indK_le _ _ _ _ _) (abs_nonneg _) (wbH_indK_le _ _ _ _ _)
  simp only [abs_mul]
  have h12 := mul_le_one₀ b1 (abs_nonneg _) b2
  have h34 := mul_le_one₀ b3 (abs_nonneg _) b4
  have h56 := mul_le_one₀ b5 (abs_nonneg _) b6
  have h567 := mul_le_one₀ h56 (abs_nonneg _) b7
  have := mul_le_one₀ (mul_le_one₀ h12 (by positivity) h34) (by positivity) h567
  simpa [mul_assoc] using this

theorem wbH_inner_le {x : ℝ} {a : ℤ} {α β γ : ℕ → ℝ} {c c' : ℕ → ℕ → ℝ}
    (hco : CoreCoeffs x a α β γ c c') (N Cl S R : ℝ) (SN : Finset ℕ) {q e f m : ℕ}
    (hq : q.Coprime a.natAbs) :
    |∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
      (c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)) *
        ∑ n₁ ∈ SN, ∑ n₂ ∈ SN,
          α n₁ * α n₂ * ΦWB a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) m n₁ n₂| ≤
      ∑ n₁ ∈ SN, ∑ n₂ ∈ SN, wbG (z0 x) N Cl x a (q * (e * f)) m n₁ n₂ := by
  set ℓ := q * (e * f)
  set B : ℕ → ℕ → ℝ := fun n₁ n₂ => if wbA a ℓ m n₁ ∧ wbA a ℓ m n₂ ∧
            wbBad (z0 x) N Cl x a ℓ m n₁ n₂ then 1 else 0 with hB
  have hB0 : ∀ n₁ n₂, 0 ≤ B n₁ n₂ := fun _ _ => by simp only [hB]; split_ifs <;> norm_num
  have hP : ∀ n, ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, wbI a ℓ (s * r) m n ≤ wbD a m n ^ 2 := by
    intro n
    have := wb_sum_pair_le (dyadic S) (dyadic R) ℓ (wbX a m n)
    simpa [wbI, wbD] using this
  have hI0 := wbI_nonneg a ℓ
  calc _ ≤ ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
        ∑ n₁ ∈ SN, ∑ n₂ ∈ SN, wbI a ℓ (s₁ * r₁) m n₁ * wbI a ℓ (s₂ * r₂) m n₂ * B n₁ n₂ := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s₁ _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r₁ _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s₂ _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r₂ _ => ?_)
        rw [mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n₁ _ => ?_)
        rw [mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n₂ _ => ?_)
        exact wbH_term_le hco N Cl hq
    _ = ∑ n₁ ∈ SN, ∑ n₂ ∈ SN, B n₁ n₂ * ((∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
          wbI a ℓ (s₂ * r₂) m n₂) * (∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R,
          wbI a ℓ (s₁ * r₁) m n₁)) := by
        simp only [sum_mul, mul_sum]
        simp only [Finset.sum_comm (s := dyadic R) (t := SN), Finset.sum_comm (s := dyadic S) (t := SN)]
        refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
        ring
    _ ≤ _ := by
        refine sum_le_sum fun n₁ _ => sum_le_sum fun n₂ _ => ?_
        unfold wbG
        simp only [hB]
        split_ifs
        · rw [one_mul, mul_comm]
          exact mul_le_mul (hP n₁) (hP n₂)
            (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hI0 _ _ _) (by positivity)
        · simp

theorem wbH_kSum_le {x : ℝ} {a : ℤ} {α β γ : ℕ → ℝ} {c c' : ℕ → ℕ → ℝ}
    (hco : CoreCoeffs x a α β γ c c') (N M Q E F S R Cl : ℝ) :
    |kSum α c c' a N M Q E F S R (ΦWB a N Cl x)| ≤
      ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ mRange M,
        ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, wbG (z0 x) N Cl x a (q * (e * f)) m n₁ n₂ := by
  unfold kSum
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
  have hqa : q.Coprime a.natAbs := (mem_filter.mp hq).2
  rw [abs_mul]
  have h0 := psi0_nonneg ((m : ℝ) / M)
  have h1 : psi0 ((m : ℝ) / M) ≤ 1 :=
    MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.dyadicCutoff_le_one _
  have hi := wbH_inner_le hco N Cl S R (dyadic N) (e := e) (f := f) (m := m) hqa
  have hG : 0 ≤ ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, wbG (z0 x) N Cl x a (q * (e * f)) m n₁ n₂ :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => wbG_nonneg _ _ _ _ _ _ _ _ _
  rw [abs_of_nonneg h0]
  calc _ ≤ psi0 ((m : ℝ) / M) * ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
        wbG (z0 x) N Cl x a (q * (e * f)) m n₁ n₂ := mul_le_mul_of_nonneg_left hi h0
    _ ≤ _ := by nlinarith
end

end Goldbach1745928.V7.Lichtman
