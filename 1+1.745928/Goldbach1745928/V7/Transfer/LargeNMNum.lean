import Goldbach1745928.V7.Transfer.LargeNMDefs
import Goldbach1745928.V7.Transfer.LargeNMNumA

/-!
# V7 `lem:no-medium-slot`: eventual numerical inequalities
-/

open Finset Filter

namespace Goldbach1745928.V7.Transfer

theorem nm_num_main (A : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) (C : ℝ) (k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ Q : ℕ, (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) →
      (2 * (N : ℝ) ^ (3 * δ) * (1 + Real.log (2 * (N : ℝ) ^ (3 * δ)))) ^ 12 *
          (1 + Real.log N) ^ k *
          (yNM N ^ 2 * (C * (Q : ℝ) ^ (3 / 2 + 1 / 100 : ℝ) * (1 + Real.log (2 * N)) ^ 2)) ≤
        N / (4 * Real.log N ^ A) := by
  have ha : 36 * δ + 1 / 100 + 453 / 500 < 1 := by linarith
  have h := nmA_nat ((nmA_core ha (4 ^ 12 * 2 ^ k * max C 1 * 4 * 4)
      (((12 : ℕ) : ℝ) + (k : ℝ) + ((2 : ℕ) : ℝ) + A)).and
    ((nmA_log_ge 2).and ((nmA_loglog_ge 200).and (eventually_ge_atTop (1 : ℝ)))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨N₀, fun N hN Q hQ => ?_⟩
  obtain ⟨hc, hl2, hll, hn1⟩ := hN₀ N hN
  have hy : yNM N ^ 2 ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
    have hn0 : (0 : ℝ) < N := by linarith
    rw [yNM, ← Real.rpow_mul_natCast hn0.le]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have : 1 / Real.log (Real.log N) ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) hll
    push_cast; linarith
  have hy0 : 0 ≤ yNM N ^ 2 := by positivity
  set n : ℝ := (N : ℝ) with hn
  set ℓ := Real.log n with hℓ
  have hn0 : 0 < n := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hC1 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlog2 := Real.log_two_lt_d9
  have hlog2' := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlogF : Real.log (2 * n ^ (3 * δ)) = Real.log 2 + 3 * δ * ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn0]
  have hδℓ : 0 ≤ 3 * δ * ℓ := by positivity
  have hδℓ' : 3 * δ * ℓ ≤ ℓ := by nlinarith
  have hF0 : 0 ≤ 1 + Real.log (2 * n ^ (3 * δ)) := by rw [hlogF]; linarith
  have hF1 : 1 + Real.log (2 * n ^ (3 * δ)) ≤ 2 * ℓ := by rw [hlogF]; linarith
  have hF : (2 * n ^ (3 * δ) * (1 + Real.log (2 * n ^ (3 * δ)))) ^ 12 ≤
      (2 * n ^ (3 * δ) * (2 * ℓ)) ^ 12 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hF1 (by positivity)) 12
  have hk : (1 + ℓ) ^ k ≤ (2 * ℓ) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
  have hQ' : (Q : ℝ) ^ (3 / 2 + 1 / 100 : ℝ) ≤ n ^ (453 / 500 : ℝ) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hQ (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul hn0.le]; norm_num
  obtain ⟨hL1, hL2⟩ := nmA_L_le hn0 hl2
  have hCQ : C * (Q : ℝ) ^ (3 / 2 + 1 / 100 : ℝ) * (1 + Real.log (2 * n)) ^ 2 ≤
      max C 1 * n ^ (453 / 500 : ℝ) * (2 * ℓ) ^ 2 := by
    calc C * (Q : ℝ) ^ (3 / 2 + 1 / 100 : ℝ) * (1 + Real.log (2 * n)) ^ 2
        ≤ max C 1 * (Q : ℝ) ^ (3 / 2 + 1 / 100 : ℝ) * (1 + Real.log (2 * n)) ^ 2 := by
          gcongr; exact le_max_left _ _
      _ ≤ max C 1 * n ^ (453 / 500 : ℝ) * (2 * ℓ) ^ 2 := by
          gcongr
  have hid : (2 * n ^ (3 * δ) * (2 * ℓ)) ^ 12 * (2 * ℓ) ^ k *
      (n ^ (1 / 100 : ℝ) * (max C 1 * n ^ (453 / 500 : ℝ) * (2 * ℓ) ^ 2)) * (4 * ℓ ^ A) =
      4 ^ 12 * 2 ^ k * max C 1 * 4 * 4 * n ^ (36 * δ + 1 / 100 + 453 / 500) *
        ℓ ^ (((12 : ℕ) : ℝ) + (k : ℝ) + ((2 : ℕ) : ℝ) + A) := by
    rw [Real.rpow_add hℓ0, Real.rpow_add hℓ0, Real.rpow_add hℓ0, Real.rpow_natCast,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_add hn0, Real.rpow_add hn0,
      show 36 * δ = 3 * δ * ((12 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul_natCast hn0.le]
    ring
  rw [le_div_iff₀ (by positivity)]
  calc (2 * n ^ (3 * δ) * (1 + Real.log (2 * n ^ (3 * δ)))) ^ 12 * (1 + ℓ) ^ k *
        (yNM N ^ 2 * (C * (Q : ℝ) ^ (3 / 2 + 1 / 100 : ℝ) * (1 + Real.log (2 * n)) ^ 2)) *
        (4 * ℓ ^ A)
      ≤ (2 * n ^ (3 * δ) * (1 + Real.log (2 * n ^ (3 * δ)))) ^ 12 * (1 + ℓ) ^ k *
        (yNM N ^ 2 * (max C 1 * n ^ (453 / 500 : ℝ) * (2 * ℓ) ^ 2)) * (4 * ℓ ^ A) := by
        gcongr _ * _ * (_ * ?_) * _
    _ ≤ (2 * n ^ (3 * δ) * (2 * ℓ)) ^ 12 * (2 * ℓ) ^ k *
        (n ^ (1 / 100 : ℝ) * (max C 1 * n ^ (453 / 500 : ℝ) * (2 * ℓ) ^ 2)) * (4 * ℓ ^ A) := by
        gcongr ?_ * ?_ * (?_ * ?_) * _
    _ = _ := hid
    _ ≤ n := hc

theorem nm_num_exc (A K C : ℝ) (k e : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ X : ℝ, 0 ≤ X →
    X ≤ K * N / Real.log N ^ (2 * |A| + 2 * k + e + 2) →
    C * (1 + Real.log (2 * N)) ^ k * Real.sqrt (X * (12 * N * (1 + Real.log (2 * N)) ^ e)) ≤
      N / (4 * Real.log N ^ A) := by
  have h := nmA_nat ((nmA_log_ge
    (max (192 * max C 1 ^ 2 * max K 1 * 2 ^ (2 * k + e) + 1) 2)).and
    (eventually_ge_atTop (1 : ℝ)))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨N₀, fun N hN X hX0 hX => ?_⟩
  obtain ⟨hlM, hn1⟩ := hN₀ N hN
  set n : ℝ := (N : ℝ) with hn
  set ℓ := Real.log n with hℓ
  set C' := max C 1 with hC'
  set K' := max K 1 with hK'
  have hn0 : 0 < n := by linarith
  have hl2 : 2 ≤ ℓ := le_trans (le_max_right _ _) hlM
  have hlM' : 192 * C' ^ 2 * K' * 2 ^ (2 * k + e) + 1 ≤ ℓ := le_trans (le_max_left _ _) hlM
  have hℓ0 : 0 < ℓ := by linarith
  have hC1 : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK1 : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨hL1, hL2⟩ := nmA_L_le hn0 hl2
  set L := 1 + Real.log (2 * n) with hL
  have hL0 : 0 ≤ L := by linarith
  set S := Real.sqrt (X * (12 * n * L ^ e)) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hrA : 0 < ℓ ^ A := by positivity
  set E : ℝ := 2 * |A| + 2 * k + e + 2 with hE
  have hEpos : 0 < ℓ ^ E := by positivity
  set G := 192 * C' ^ 2 * (ℓ ^ A) ^ 2 * L ^ (2 * k + e) with hG
  have hG0 : 0 ≤ G := by positivity
  have hkey : G * K' ≤ ℓ ^ E := by
    have h1 : (ℓ ^ A) ^ 2 ≤ ℓ ^ (2 * |A|) := by
      rw [← Real.rpow_mul_natCast hℓ0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith [le_abs_self A])
    have h2 : L ^ (2 * k + e) ≤ (2 * ℓ) ^ (2 * k + e) := pow_le_pow_left₀ hL0 hL2 _
    have h3 : ℓ ^ E = ℓ ^ (2 * |A|) * ℓ ^ (2 * k + e) * ℓ ^ 2 := by
      rw [hE, Real.rpow_add hℓ0, Real.rpow_add hℓ0, Real.rpow_add hℓ0,
        show (2 : ℝ) * k = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        Real.rpow_natCast, Real.rpow_two, pow_add, mul_assoc (ℓ ^ (2 * |A|))]
    have hc0 : 192 * C' ^ 2 * K' * 2 ^ (2 * k + e) ≤ ℓ ^ 2 := by nlinarith
    calc G * K' ≤ 192 * C' ^ 2 * ℓ ^ (2 * |A|) * (2 * ℓ) ^ (2 * k + e) * K' := by
          rw [hG]; gcongr
      _ = (192 * C' ^ 2 * K' * 2 ^ (2 * k + e)) * (ℓ ^ (2 * |A|) * ℓ ^ (2 * k + e)) := by
          ring
      _ ≤ ℓ ^ 2 * (ℓ ^ (2 * |A|) * ℓ ^ (2 * k + e)) := by gcongr
      _ = ℓ ^ E := by rw [h3]; ring
  have hXE : X * ℓ ^ E ≤ K' * n := by
    have := (le_div_iff₀ hEpos).mp hX
    nlinarith [le_max_left K 1]
  have hGX : G * X ≤ n := by
    have : G * X * ℓ ^ E ≤ n * ℓ ^ E := by
      calc G * X * ℓ ^ E = G * (X * ℓ ^ E) := by ring
        _ ≤ G * (K' * n) := by gcongr
        _ = (G * K') * n := by ring
        _ ≤ ℓ ^ E * n := by gcongr
        _ = n * ℓ ^ E := by ring
    exact le_of_mul_le_mul_right this hEpos
  calc C * L ^ k * S ≤ C' * L ^ k * S :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hL0 _)) hS0
    _ ≤ n / (4 * ℓ ^ A) := by
      rw [le_div_iff₀ (by positivity)]
      have hlhs0 : 0 ≤ C' * L ^ k * S * (4 * ℓ ^ A) := by
        have := pow_nonneg hL0 k; positivity
      rw [← pow_le_pow_iff_left₀ hlhs0 hn0.le two_ne_zero]
      have hS2 : S ^ 2 = X * (12 * n * L ^ e) := Real.sq_sqrt (by positivity)
      have : (C' * L ^ k * S * (4 * ℓ ^ A)) ^ 2 = G * X * n := by
        rw [mul_pow, mul_pow, mul_pow, hS2, hG]; ring
      rw [this]; nlinarith

theorem nm_num_bd (m : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P : ℝ, (N : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ P →
    2 * N / P + 2 ≤ N / Real.log N ^ m := by
  have h := nmA_nat ((nmA_core (a := 2 / 3) (by norm_num) 6 (m : ℝ)).and
    ((eventually_ge_atTop (1 : ℝ)).and (nmA_log_ge 1)))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨N₀, fun N hN P hP => ?_⟩
  obtain ⟨hc, hn1, hl⟩ := hN₀ N hN
  rw [Real.rpow_natCast] at hc
  have hn0 : (0 : ℝ) < N := by linarith
  have h13 : 0 < (N : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hP0 : 0 < P := lt_of_lt_of_le (div_pos h13 two_pos) hP
  have h23 : 1 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hid : 4 * (N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) / 2) = 2 * N := by
    rw [show 4 * (N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) / 2) =
      2 * ((N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) by ring, ← Real.rpow_add hn0]
    norm_num
  have hdiv : 2 * (N : ℝ) / P ≤ 4 * (N : ℝ) ^ (2 / 3 : ℝ) := by
    rw [div_le_iff₀ hP0, ← hid]; gcongr
  rw [le_div_iff₀ (by positivity)]
  calc (2 * (N : ℝ) / P + 2) * Real.log N ^ m ≤ (6 * (N : ℝ) ^ (2 / 3 : ℝ)) * Real.log N ^ m := by
        gcongr; linarith
    _ ≤ N := hc

theorem nm_num_class {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    16 ≤ N ∧ (2 * (N : ℝ) ^ (3 * δ)) ^ 6 < (N : ℝ) ^ (1 / 3 : ℝ) ∧
    (2 * (N : ℝ)) ^ (1 / 3 : ℝ) < (N : ℝ) ^ (1 / 3 + δ / 4) / 2 ∧
    (N : ℝ) ≤ ((N : ℝ) ^ (1 / 3 + δ / 4) / 2) ^ 3 ∧
    (N : ℝ) ≤ ((N : ℝ) ^ (1 / 3 + δ / 4) / 2) ^ 2 * (N : ℝ) ^ (1 / 3 + δ / 8) ∧
    2 * (N : ℝ) ^ (3 * δ) ≤ N ∧ (N : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (N : ℝ) ^ (1 / 3 + δ / 4) / 2 := by
  have h := nmA_nat ((eventually_ge_atTop (16 : ℝ)).and
    ((nmA_lt (a := 18 * δ) (b := 1 / 3) (by linarith) 64).and
    ((nmA_lt (a := 1 / 3) (b := 1 / 3 + δ / 4) (by linarith) (2 * 2 ^ (1 / 3 : ℝ))).and
    ((nmA_lt (a := 1) (b := (1 / 3 + δ / 4) * (3 : ℕ)) (by push_cast; linarith) 8).and
    ((nmA_lt (a := 1) (b := (1 / 3 + δ / 4) * (2 : ℕ) + (1 / 3 + δ / 8)) (by push_cast; linarith)
      4).and
    (nmA_lt (a := 3 * δ) (b := 1) (by linarith) 2))))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h16, h2, h3, h4, h5, h6⟩ := hN₀ N hN
  have hn0 : (0 : ℝ) < N := by linarith
  have hn1 : (1 : ℝ) ≤ N := by linarith
  rw [Real.rpow_one] at h4 h5 h6
  refine ⟨by exact_mod_cast h16, ?_, ?_, ?_, ?_, h6.le, ?_⟩
  · rw [mul_pow, ← Real.rpow_mul_natCast hn0.le,
      show 3 * δ * ((6 : ℕ) : ℝ) = 18 * δ by push_cast; ring]
    norm_num; exact h2
  · rw [Real.mul_rpow (by norm_num) hn0.le, lt_div_iff₀ two_pos]; linarith
  · rw [div_pow, ← Real.rpow_mul_natCast hn0.le, le_div_iff₀ (by norm_num)]; linarith
  · rw [div_pow, ← Real.rpow_mul_natCast hn0.le, div_mul_eq_mul_div, ← Real.rpow_add hn0,
      le_div_iff₀ (by norm_num)]; linarith
  · gcongr
    linarith

end Goldbach1745928.V7.Transfer
