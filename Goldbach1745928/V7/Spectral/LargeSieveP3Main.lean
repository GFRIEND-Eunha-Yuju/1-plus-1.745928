import Goldbach1745928.V7.Spectral.LargeSieveP3Final

/-!
# P3 main statement (spec1)

DI Proposition 3 (amplitude `1`), for `m` in a short set `Mu` and `n ∈ Mv ⊆ [N, 2N]`:
`‖∑∑ u_m v_n S(m,n;c) e(θ'√m√n)‖² ≤ ‖v‖²‖u‖² (|Mu| c² 3NK(Kc/N)^A + 9Nσ(c) + 6τ(c)√(3N·8KN/θ'²))`.
-/

open Finset

namespace Goldbach1745928.V7.Spectral.P3

open NSP

theorem p3_main (A : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ {N : ℝ}, 20 * ((A : ℝ) + 2) ≤ N → 80 ≤ N →
    ∀ (c : ℕ), 0 < c → ∀ {θ' : ℝ}, θ' ≠ 0 → ∀ {Mu Mv : Finset ℤ} {lo : ℤ} {L : ℕ},
    (∀ m ∈ Mu, lo ≤ m ∧ m ≤ lo + L) → (∀ m ∈ Mu, N ≤ m ∧ (m : ℝ) ≤ 2 * N) →
    (∀ n ∈ Mv, N ≤ n ∧ (n : ℝ) ≤ 2 * N) →
    (∀ m1 ∈ Mu, ∀ m2 ∈ Mu, |θ'| * |Real.sqrt m1 - Real.sqrt m2| ≤ Real.sqrt N / (2 * c)) →
    ∀ (u v : ℤ → ℂ),
    ‖P3form c θ' Mu Mv u v‖ ^ 2 ≤ (∑ n ∈ Mv, ‖v n‖ ^ 2) * (∑ m ∈ Mu, ‖u m‖ ^ 2) *
      ((Mu.card : ℝ) * ((c : ℝ) ^ 2 * (3 * N * K * (K * c / N) ^ A)) +
        (3 * (3 * N) * (∑ e ∈ c.divisors, (e : ℝ)) +
          6 * (c.divisors.card : ℝ) * Real.sqrt (3 * N * (8 * K * N / θ' ^ 2)))) := by
  obtain ⟨K1, hK1, hoff⟩ := p3_off A
  obtain ⟨K2, hK2, hd⟩ := p3_diag
  refine ⟨max K1 K2, lt_max_of_lt_left hK1, ?_⟩
  intro N hNA hN c hc θ' hθ Mu Mv lo L hMu hMuN hMv hβ u v
  set K := max K1 K2
  have hN0 : 0 < N := by linarith
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  set Eoff := 3 * N * K * (K * c / N) ^ A
  set X := 3 * N
  set Y := 8 * K * N / θ' ^ 2
  have hY0 : 0 ≤ Y := by positivity
  have hX0 : 0 < X := by positivity
  have hMR : Mv ⊆ boxR N A := by
    intro n hn
    obtain ⟨h1, h2⟩ := hMv n hn
    have ha : (boxA N : ℝ) ≤ n := by
      have := Int.floor_le (N / 2); simp only [boxA]; linarith
    have hb : (n : ℝ) ≤ boxB N := by
      have := Int.le_ceil (5 * N / 2); simp only [boxB]; linarith
    simp only [boxR, mem_Icc]
    constructor
    · exact_mod_cast ha
    · have : n ≤ boxB N := by exact_mod_cast hb
      omega
  have key := p3_abstract c hc θ' (Mu := Mu) hMR u v (η := fun n => etaR N n)
    (fun n _ => etaR_nonneg _ _) (fun n hn => (etaR_one hN0 (hMv n hn).1 (hMv n hn).2).ge)
    (Eoff := Eoff) (by positivity) (fun m1 m2 => gW X (8 * K2 * N / θ' ^ 2) (m1 - m2).natAbs)
    ?hoff ?hdiag
  case hoff =>
    intro m1 hm1 m2 hm2 k hk hkc
    have hb : |θ' * (Real.sqrt m1 - Real.sqrt m2)| ≤ 9 / 10 * Real.sqrt N / c := by
      rw [abs_mul]; refine (hβ m1 hm1 m2 hm2).trans ?_
      rw [div_le_div_iff₀ (by positivity) hcR]
      nlinarith [Real.sqrt_nonneg N]
    refine (hoff hNA c hc hk hkc hb).trans ?_
    have hK1K : K1 ≤ K := le_max_left _ _
    show _ ≤ 3 * N * K * (K * c / N) ^ A
    gcongr
  case hdiag =>
    intro m1 hm1 m2 hm2
    exact p3_diag_gW hK2 hd hN A c hc hθ (hMuN m1 hm1) (hMuN m2 hm2) (hβ m1 hm1 m2 hm2)
  set B := (Mu.card : ℝ) * ((c : ℝ) ^ 2 * Eoff) +
    (3 * X * (∑ e ∈ c.divisors, (e : ℝ)) + 6 * (c.divisors.card : ℝ) * Real.sqrt (X * Y))
  have hY2 : 8 * K2 * N / θ' ^ 2 ≤ Y := by
    have : K2 ≤ K := le_max_right _ _
    show _ ≤ 8 * K * N / θ' ^ 2
    gcongr
  have hW : ∀ m1 ∈ Mu, ∑ m2 ∈ Mu, ((c : ℝ) ^ 2 * Eoff + (∑ e ∈ c.divisors.filter
      (· ∣ (m1 - m2).natAbs), (e : ℝ)) * gW X (8 * K2 * N / θ' ^ 2) (m1 - m2).natAbs) ≤ B := by
    intro m1 hm1
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    refine add_le_add le_rfl ((diag_weight hX0 (by positivity) c hMu hm1).trans ?_)
    gcongr
  have := schur_sym Mu (fun m => ‖u m‖) _ (fun m1 m2 => by
      have := gW_nonneg hX0.le (by positivity : (0 : ℝ) ≤ 8 * K2 * N / θ' ^ 2) (m1 - m2).natAbs
      positivity)
    (fun m1 m2 => by
      rw [show (m1 - m2).natAbs = (m2 - m1).natAbs by rw [← Int.natAbs_neg, neg_sub]]) hW
  refine key.trans ?_
  calc _ ≤ (∑ n ∈ Mv, ‖v n‖ ^ 2) * (B * ∑ m ∈ Mu, ‖u m‖ ^ 2) :=
        mul_le_mul_of_nonneg_left this (sum_nonneg fun _ _ => by positivity)
    _ = _ := by ring

end Goldbach1745928.V7.Spectral.P3
