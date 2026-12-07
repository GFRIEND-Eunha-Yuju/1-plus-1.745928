import Goldbach1745928.V7.Spectral.LargeSieveP3Box

/-!
# P3 leaf: off-diagonal `Csum` bound (spec1)

For `0 < |k| < c` and a drift `|β| ≤ (9/10)√N / c`, the smoothed sum
`Csum c (boxR N A) etaR k β` is `≪_A N (c/N)^A` (non-stationary phase, `psi_nsp_K`,
gap `δ = 1/(10c)`).
-/

open Finset

namespace Goldbach1745928.V7.Spectral.P3

open NSP Nat

/-- `k/c = j + r/c` with `1 ≤ r ≤ c - 1` when `0 < |k| < c`. -/
lemma frac_gap {c : ℕ} (hc : 0 < c) {k : ℤ} (hk : k ≠ 0) (hkc : |k| < c) :
    ∃ j : ℤ, ∃ r : ℤ, 1 ≤ r ∧ r + 1 ≤ c ∧ (k : ℝ) / c = j + r / c := by
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  refine ⟨k / c, k % c, ?_, ?_, ?_⟩
  · have h0 := Int.emod_nonneg k hc'.ne'
    rcases h0.lt_or_eq with h | h
    · omega
    · exfalso
      have hd : (c : ℤ) ∣ k := Int.dvd_of_emod_eq_zero h.symm
      exact hk (Int.eq_zero_of_abs_lt_dvd hd hkc)
  · have := Int.emod_lt_of_pos k hc'; omega
  · have h := Int.mul_ediv_add_emod k c
    have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    have : (k : ℝ) = c * ((k / c : ℤ) : ℝ) + ((k % c : ℤ) : ℝ) := by
      have h' : k = c * (k / c) + k % c := by linarith
      exact_mod_cast h'
    rw [this]; field_simp

theorem p3_off (A : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ {N : ℝ}, 20 * ((A : ℝ) + 2) ≤ N →
    ∀ (c : ℕ), 0 < c → ∀ {k : ℤ}, k ≠ 0 → |k| < c → ∀ {β : ℝ},
    |β| ≤ 9 / 10 * Real.sqrt N / c →
    ‖Csum c (boxR N A) (fun n => etaR N n) k β‖ ≤ 3 * N * K * (K * c / N) ^ A := by
  obtain ⟨C, hC0, hC⟩ := etaN_sym (A + 1)
  obtain ⟨K', hK'0, hK'⟩ := psi_nsp_K (J := A + 1) (A := A) (by omega) (by omega)
    (K0 := 80 * ((A + 1 + 1)! : ℝ)) (by
      have : (1 : ℝ) ≤ ((A + 1 + 1)! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
      linarith)
  refine ⟨max 1 (max C (10 * K')), by positivity, ?_⟩
  intro N hN c hc k hk hkc β hβ
  have hA : (0 : ℝ) ≤ A := A.cast_nonneg
  have hN0 : 0 < N := by linarith
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have bf := boxFacts (N := N) (A := A) hN
  obtain ⟨j, r, hr1, hrc, hkr⟩ := frac_gap hc hk hkc
  have hrc' : (r : ℝ) + 1 ≤ c := by exact_mod_cast hrc
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  -- drift bound
  have hdrift : |β| / Real.sqrt N ≤ 9 / 10 / c := by
    rw [div_le_iff₀ hsN]; calc |β| ≤ 9 / 10 * Real.sqrt N / c := hβ
      _ = 9 / 10 / c * Real.sqrt N := by ring
  have hη := (hC N hN0 (Set.Ioo ((boxA N : ℝ) - A) ((boxB N : ℝ) + A)) isOpen_Ioo).mono
    (D' := 4 / N) (by positivity) le_rfl
    (div_le_div_of_nonneg_right (by norm_num) hN0.le)
  have key := hK' hN0 bf.hlo4 bf.hhi hη hC0 bf.hab bf.hla bf.hbh bf.hsupp
    (κ := (k : ℝ) / c) (β := β) (δ := 1 / (10 * c)) (j := j) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith) ?hβT ?hgap
  case hβT =>
    have hb2 : |β| * Real.sqrt N ≤ 9 / 10 * N / c := by
      calc |β| * Real.sqrt N ≤ 9 / 10 * Real.sqrt N / c * Real.sqrt N :=
            mul_le_mul_of_nonneg_right hβ hsN.le
        _ = 9 / 10 * (Real.sqrt N * Real.sqrt N) / c := by ring
        _ = 9 / 10 * N / c := by rw [hsq]
    have hF : (0 : ℝ) ≤ ((A + 1 + 1)! : ℝ) := by positivity
    calc |β| * (2 * Real.sqrt N * ((A + 1 + 1)! : ℝ) * (4 / N))
        = 8 * ((A + 1 + 1)! : ℝ) * (|β| * Real.sqrt N) / N := by ring
      _ ≤ 8 * ((A + 1 + 1)! : ℝ) * (9 / 10 * N / c) / N := by gcongr
      _ = 72 / 10 * ((A + 1 + 1)! : ℝ) / c := by field_simp; ring
      _ ≤ 80 * ((A + 1 + 1)! : ℝ) * (1 / (10 * c)) := by
          rw [show 80 * ((A + 1 + 1)! : ℝ) * (1 / (10 * c)) = 8 * ((A + 1 + 1)! : ℝ) / c by
            field_simp; ring]
          exact div_le_div_of_nonneg_right (by linarith) hcR.le
  case hgap =>
    intro x hx
    have hx4 : N / 4 < x := lt_of_le_of_lt bf.hlo4 hx.1
    obtain ⟨hs0, hs1⟩ := sqrt_succ_sub_le hN0 hx4
    have hd : |β * (Real.sqrt (x + 1) - Real.sqrt x)| ≤ 9 / 10 / c := by
      rw [abs_mul, abs_of_nonneg hs0]
      calc |β| * (Real.sqrt (x + 1) - Real.sqrt x) ≤ |β| * (1 / Real.sqrt N) :=
            mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)
        _ = |β| / Real.sqrt N := by ring
        _ ≤ _ := hdrift
    have hd' := abs_le.1 hd
    rw [hkr]
    have e0 : (1 : ℝ) / (10 * c) + 9 / 10 / c = 1 / c := by field_simp; ring
    have e1 : (1 : ℝ) / c ≤ r / c := div_le_div_of_nonneg_right hr1' hcR.le
    have e2 : (r : ℝ) / c + 1 / c ≤ 1 := by
      rw [← add_div, div_le_one hcR]; exact hrc'
    constructor <;> linarith
  have hEq : Csum c (boxR N A) (fun n => etaR N n) k β =
      ∑ m ∈ Finset.Icc (boxA N) (boxB N + A), etaN N m * ePhase (psi ((k : ℝ) / c) β) m :=
    csum_eq_psi c _ N k β
  rw [hEq]
  refine key.trans ?_
  set K := max 1 (max C (10 * K'))
  have hK1 : C ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK2 : 10 * K' ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hq : K' / (1 / (10 * c) * N) ≤ K * c / N := by
    rw [show K' / (1 / (10 * c) * N) = 10 * K' * c / N by field_simp]
    gcongr
  have hlen0 : (0 : ℝ) ≤ (boxB N : ℝ) + A - boxA N + 1 := by
    have : (boxA N : ℝ) ≤ boxB N := by exact_mod_cast bf.hab
    linarith
  calc ((boxB N : ℝ) + A - boxA N + 1) * (C * (K' / (1 / (10 * c) * N)) ^ A)
      ≤ (3 * N) * (K * (K * c / N) ^ A) := by
        gcongr
        · exact bf.hlen
    _ = 3 * N * K * (K * c / N) ^ A := by ring

end Goldbach1745928.V7.Spectral.P3
