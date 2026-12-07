import Goldbach1745928.V7.Transfer.UpperGoodBox

/-!
# Upper certificate (A): eventual density bound for one bad mark box

Bad boxes use the residual top `Z = ξ` (no residual primes): `resL N ξ ξ = []`,
`SmG_j(ξ) = ∅` for `j ≥ 1`, so
`meanDensity ≤ rc(Bm)·((1+θ)A_N/ξ)·(1 + θ + (1+θ)β)`.
-/

open Filter Finset
open scoped Topology Classical

namespace Goldbach1745928.V7.Transfer

open AnalyticNumberTheory.Sieve Goldbach1745928.Projection
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

theorem resL_self (N : ℕ) (ξ : ℝ) : resL N ξ ξ = [] := by
  unfold resL
  rw [show ((allowedPrimes N).filter fun p => ξ < ex N p ∧ ex N p < ξ) = ∅ from
    Finset.filter_false_of_mem fun p _ h => by linarith [h.1, h.2]]
  simp

theorem SmG_self_empty {n m₀ : ℕ} (hn : 0 < n) (cap : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    SmG n m₀ ((m₀ : ℝ) / n) cap j = ∅ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [SmG, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  rintro idx - ⟨hm, -, hZ, -⟩
  have i0 : Fin j := ⟨0, hj⟩
  have h1 := hZ i0
  have h2 : (m₀ : ℝ) ≤ idx i0 := by exact_mod_cast hm i0
  rw [div_lt_div_iff_of_pos_right hn'] at h1
  linarith

theorem bad_box_eventually {r n m₀ : ℕ} (hn : 0 < n) (hm₀ : 1 ≤ m₀) {ε θ η₂ : ℝ}
    (hξε : 4 * ((m₀ : ℝ) / n) ≤ ε) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hκ : Real.exp 2 * Real.exp (-(ε / (2 * ((m₀ : ℝ) / n)))) ≤ θ / (4 * Sieve.normConst))
    (hη₂ : 0 < η₂) (capf : ℕ → ℝ) (hcapf : ∀ N, capf N ≤ 1) (Bm : EBox r)
    (hZa : ∀ i, (m₀ : ℝ) / n + 1 / n ≤ Bm.a i) (hξa : ∀ i, (m₀ : ℝ) / n ≤ Bm.a i) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ _hEven : Even N, ∀ Q : ℕ,
      (∀ j, ∀ B ∈ SpG n m₀ ((m₀ : ℝ) / n) (capf N) j, ∀ ℓ ∈ cellTuples N ((Bm.append B).cells N),
        ∀ e < flLevel N ε, (∏ v, ℓ v) * e ≤ Q) →
      meanDensity Q (markBoxRho N ((m₀ : ℝ) / n) (flLevel N ε) ε Bm n
          (SpG n m₀ ((m₀ : ℝ) / n) (capf N)) (SmG n m₀ ((m₀ : ℝ) / n) (capf N))) ≤
        resW N (goldbachNu : ℕ → ℝ) Bm *
          ((1 + θ) * (4 / Sieve.normConst * singularFactor N / Real.log N) / ((m₀ : ℝ) / n)) *
          (1 + θ + (1 + θ) * bdBudget n m₀ η₂) := by
  set ξ : ℝ := (m₀ : ℝ) / n
  have hξ : 0 < ξ := by positivity
  obtain ⟨N₂, hN₂⟩ := fl_V_bounds hξ hξε hθ hθ1 hκ
  obtain ⟨N₃, hN₃⟩ := sieveProduct_S1_upper hξ hθ hθ1.le
  obtain ⟨N₅, hN₅⟩ := bdSmall_proved n m₀ hn hm₀ η₂ hη₂
  refine ⟨max (max N₂ N₃) (max N₅ 2), fun N hN hEven Q hQ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨⟨h2, h3⟩, h5, h6⟩ := hN
  have hN1 : 1 < N := by omega
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN1)
  set A := 4 / Sieve.normConst * singularFactor N / Real.log N
  obtain ⟨hMU, hML⟩ := hN₂ N h2 hEven
  have hinj : ∀ j, ¬ Even j → ∀ B ∈ SmG n m₀ ξ (capf N) j, ∀ τ ∈ (Bm.append B).tuples N,
      Function.Injective τ := by
    intro j hj B hB
    have : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · exact absurd (Nat.even_iff.mpr rfl) hj
      · exact h
    rw [SmG_self_empty hn (capf N) this] at hB
    exact absurd hB (Finset.notMem_empty _)
  have hden := markBox_density (eps := ε) hN1 hn hm₀ (Bm := Bm) (hcapf N) hZa
    hξa hθ.le (Vw_nonneg N hEven ξ) hMU hML hQ hinj
  rw [resL_self] at hden
  simp only [admittedMass, cubicAccept, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
    List.map_nil, List.prod_nil] at hden
  have hVb : Vw N hEven ξ ≤ (1 + θ) * A / ξ := by
    have := hN₃ N h3 hEven 0 ξ le_rfl
    rw [two_exp_neg_gamma] at this
    rw [show (1 + θ) * A / ξ = 4 / Sieve.normConst * (1 + θ) * singularFactor N / (ξ * Real.log N)
      by simp only [A]; field_simp, le_div_iff₀ (by positivity)]
    exact this
  exact bad_box_arith (resW_nonneg Bm) hθ.le (bdMass_nonneg N n m₀ ξ (capf N)) hVb
    (Vw_nonneg N hEven ξ) (hN₅ N h5 ξ (capf N) (hcapf N)) hden

end Goldbach1745928.V7.Transfer
