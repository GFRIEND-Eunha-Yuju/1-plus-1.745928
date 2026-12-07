import Goldbach1745928.V7.Spectral.LargeSieveL7Mod

/-!
# L7f: `‖Bh‖ ≤ C7 √(N/c) ‖α‖ ‖β‖ √(p3Q)` for `c ≤ N` (spec1)

`P3Hyp` from `p3_trig`, and `Bh_bound` at `u₀ = √(c/N)`.
-/

open Real Finset

namespace Goldbach1745928.V7.Spectral.L7

open L6 P3

lemma p3Q_nonneg {Kp N : ℝ} (hKp : 0 < Kp) (hN : 0 < N) (A c L : ℕ) : 0 ≤ p3Q Kp N A c L := by
  unfold p3Q; positivity

/-- The `K`-free constant of L7f. -/
noncomputable def C7 : ℝ :=
  hC * (8 * π * Real.sqrt 6) + hC * Real.sqrt 3 + hC * Real.sqrt 6 / (4 * π) +
    Real.sqrt 3 * CR / (4 * π)

lemma C7_nonneg : 0 ≤ C7 := by
  unfold C7; have := hC_nonneg; have := CR_nonneg; have := Real.pi_pos; positivity

/-- **L7f**: per-modulus bound with the P3 constant `Kp`. -/
theorem Bh_p3 (A : ℕ) : ∃ Kp : ℝ, 0 < Kp ∧ ∀ {N : ℝ}, 20 * ((A : ℝ) + 2) ≤ N → 80 ≤ N →
    ∀ {c : ℕ}, 0 < c → (c : ℝ) ≤ N → ∀ {M : Finset ℤ}, (∀ m ∈ M, N ≤ m ∧ (m : ℝ) ≤ 2 * N) →
    ∀ {K : ℝ}, 1 ≤ K → ∀ α β : ℤ → ℂ,
    ‖Bh K c M α β‖ ≤ C7 * Real.sqrt (N / c) *
      (Lnorm M α * Lnorm M β * Real.sqrt (p3Q Kp N A c M.card)) := by
  obtain ⟨Kp, hKp, h⟩ := p3_trig A
  refine ⟨Kp, hKp, ?_⟩
  intro N hNA hN c hc hcN M hM K hK α β
  have hN0 : 0 < N := by linarith
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hQ := p3Q_nonneg hKp hN0 A c M.card
  have hP : P3Hyp c M (Real.sqrt (p3Q Kp N A c M.card)) := by
    intro θ hθ f hf α' β'
    have h2 := h hNA hN c hc hθ hM hM α' β' f hf
    have e : 3 * θ * ((∑ n ∈ M, ‖β' n‖ ^ 2) * (∑ m ∈ M, ‖α' m‖ ^ 2) * p3Q Kp N A c M.card) =
        (Real.sqrt (3 * θ) * Lnorm M α' * Lnorm M β' * Real.sqrt (p3Q Kp N A c M.card)) ^ 2 := by
      unfold Lnorm
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hQ,
        Real.sq_sqrt (sum_nonneg fun _ _ => by positivity),
        Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)]
      ring
    rw [e] at h2
    have hnn : 0 ≤ Real.sqrt (3 * θ) * Lnorm M α' * Lnorm M β' * Real.sqrt (p3Q Kp N A c M.card) := by
      have := Lnorm_nonneg M α'; have := Lnorm_nonneg M β'; positivity
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hnn (by norm_num)).1 h2
  set r := Real.sqrt (N / c) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = N / c := Real.sq_sqrt (by positivity)
  have hr1 : 1 ≤ r := by
    rw [hr]; exact Real.one_le_sqrt.2 (by rw [le_div_iff₀ hcR]; linarith)
  have hu₀ : 0 < 1 / r := by positivity
  have hu₁ : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr1
  have hb := Bh_bound hK hc hN0 hM (Real.sqrt_nonneg _) hP α β hu₀ hu₁
  refine hb.trans (le_of_eq ?_)
  have hc' : (c : ℝ) = N / r ^ 2 := by rw [hr2]; field_simp
  rw [hc']
  unfold C7
  have := Real.pi_pos.ne'
  field_simp
  ring

end Goldbach1745928.V7.Spectral.L7
