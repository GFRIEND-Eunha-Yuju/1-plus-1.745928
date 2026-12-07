import Goldbach1745928.V7.Lichtman.Lemma51Cover

/-!
# Lemma 5.1, step E (part 1): size bounds for the `J²` majorant and the `k = 0` term
(Lichtman (5.8)–(5.14)), in terms of `E = x^{ε/100}`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

theorem pieceT_b_le {X : ℝ} (hX : 1 ≤ X) {i : ℕ} (hi : i < 4) :
    pieceT (⌊X⌋₊ + 1) i ≤ 8 * X := by
  unfold pieceT
  have hb : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * X := by
    push_cast; have := Nat.floor_le (by linarith : (0:ℝ) ≤ X); linarith
  have hp : (3 / 2 : ℝ) ^ i ≤ (3 / 2) ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
  have h0 : (0 : ℝ) ≤ ((⌊X⌋₊ + 1 : ℕ) : ℝ) := by positivity
  calc 20 / 19 * ((⌊X⌋₊ + 1 : ℕ) : ℝ) * (3 / 2) ^ i ≤ 20 / 19 * (2 * X) * (3 / 2) ^ 3 := by
        gcongr
    _ ≤ 8 * X := by nlinarith

theorem pieceT_c_le {X : ℝ} (hX : 1 ≤ X) {i : ℕ} (hi : i < 6) :
    pieceT (⌊X⌋₊ + 1) i ≤ 16 * X := by
  unfold pieceT
  have hb : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * X := by
    push_cast; have := Nat.floor_le (by linarith : (0:ℝ) ≤ X); linarith
  have hp : (3 / 2 : ℝ) ^ i ≤ (3 / 2) ^ 5 := pow_le_pow_right₀ (by norm_num) (by omega)
  calc 20 / 19 * ((⌊X⌋₊ + 1 : ℕ) : ℝ) * (3 / 2) ^ i ≤ 20 / 19 * (2 * X) * (3 / 2) ^ 5 := by
        gcongr
    _ ≤ 16 * X := by nlinarith

/-- `NRS (N²R²S²)^{2θ} (S²)^{1-θ} (NRS²)^{1-2θ} = (NR/S)^{2θ} N²R²S⁵`. -/
theorem rpow_identity {N R S θ : ℝ} (hN : 0 < N) (hR : 0 < R) (hS : 0 < S) :
    N * R * S * (N ^ 2 * R ^ 2 * S ^ 2) ^ (2 * θ) * (S ^ 2) ^ (1 - θ) *
        (N * R * S ^ 2) ^ (1 - 2 * θ) =
      (N * R / S) ^ (2 * θ) * (N ^ 2 * R ^ 2 * S ^ 5) := by
  have l1 : 0 < N * R * S * (N ^ 2 * R ^ 2 * S ^ 2) ^ (2 * θ) * (S ^ 2) ^ (1 - θ) *
      (N * R * S ^ 2) ^ (1 - 2 * θ) := by positivity
  have l2 : 0 < (N * R / S) ^ (2 * θ) * (N ^ 2 * R ^ 2 * S ^ 5) := by positivity
  rw [← Real.exp_log l1, ← Real.exp_log l2]
  congr 1
  have hN' := hN.ne'; have hR' := hR.ne'; have hS' := hS.ne'
  have a1 : 0 < N ^ 2 * R ^ 2 * S ^ 2 := by positivity
  have a2 : 0 < N * R * S ^ 2 := by positivity
  have a3 : 0 < N * R / S := by positivity
  have r1 : Real.log ((N * R / S) ^ (2 * θ) * (N ^ 2 * R ^ 2 * S ^ 5)) =
      2 * θ * Real.log (N * R / S) + Real.log (N ^ 2 * R ^ 2 * S ^ 5) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow a3]
  have r2 : Real.log (N * R * S * (N ^ 2 * R ^ 2 * S ^ 2) ^ (2 * θ) * (S ^ 2) ^ (1 - θ) *
      (N * R * S ^ 2) ^ (1 - 2 * θ)) = Real.log (N * R * S) + 2 * θ * Real.log (N ^ 2 * R ^ 2 * S ^ 2)
      + (1 - θ) * Real.log (S ^ 2) + (1 - 2 * θ) * Real.log (N * R * S ^ 2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow a1, Real.log_rpow (by positivity),
      Real.log_rpow a2]
  rw [r1, r2]
  simp only [Real.log_mul, Real.log_div, Real.log_pow, ne_eq, hN', hR', hS',
    not_false_eq_true, pow_eq_zero_iff, OfNat.ofNat_ne_zero, mul_eq_zero, or_self]
  push_cast
  ring

theorem rpow_le_self_of_one_le {b t : ℝ} (hb : 1 ≤ b) (ht : t ≤ 1) : b ^ t ≤ b := by
  calc b ^ t ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb ht
    _ = b := Real.rpow_one b

theorem rpow_mul_const_le {c X t : ℝ} (hc : 1 ≤ c) (hX : 0 ≤ X) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (c * X) ^ t ≤ c * X ^ t := by
  rw [Real.mul_rpow (by linarith) hX]
  exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le hc ht1) (by positivity)

/-- **Size of the `J²` majorant** (Lichtman (5.8)–(5.9)). -/
theorem J2bd_scale {N R S M x A C D Y E nsd c₀ ε : ℝ} (hN : 0 < N) (hR : 0 < R) (hS : 1 ≤ S)
    (hM : 0 < M) (hx : 0 < x) (hc₀ : 0 ≤ c₀) (hE : 1 ≤ E) (hxε : 1 ≤ x ^ ε) (hn : 1 ≤ nsd)
    (hA1 : 1 ≤ A) (hA : A ≤ x * x ^ ε) (hxNM : x ≤ c₀ * (N * M))
    (hC0 : 0 ≤ C) (hC : C ≤ 13 * (N * R * S)) (hD0 : 0 ≤ D) (hD : D ≤ 7 * (N * R))
    (hY0 : 0 ≤ Y) (hY5 : Y ≤ 5 * S ^ 2) (hYE : Y ≤ 4 * E * (N * R ^ 2 * S ^ 3 / M)) :
    J2bd (7 / 32) A C D Y (2 * S ^ 2) nsd ≤
      (447174 + 2947 + 8 * c₀) * E * x ^ ε * nsd *
        (A ^ ((7 : ℝ) / 32) + (N * R / S) ^ (2 * ((7 : ℝ) / 32))) * (N ^ 2 * R ^ 2 * S ^ 5) := by
  unfold J2bd
  set θ : ℝ := 7 / 32
  set P := N ^ 2 * R ^ 2 * S ^ 5 with hPdef
  have hS0 : 0 < S := by linarith
  have hP : 0 < P := by positivity
  have hYZ : Y + 2 * S ^ 2 ≤ 7 * S ^ 2 := by linarith
  have hCDZ : C + D * (2 * S ^ 2) ≤ 27 * (N * R * S ^ 2) := by
    have : D * (2 * S ^ 2) ≤ 7 * (N * R) * (2 * S ^ 2) := by gcongr
    have : N * R * S ≤ N * R * S ^ 2 := by
      have : S ≤ S ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  -- (i)
  have t1 : C * (Y + 2 * S ^ 2) * (C + D * (2 * S ^ 2)) ≤ 2457 * P := by
    calc _ ≤ 13 * (N * R * S) * (7 * S ^ 2) * (27 * (N * R * S ^ 2)) := by gcongr
      _ = 2457 * P := by simp only [P]; ring
  -- (ii)
  have t2 : A * Y * (2 * S ^ 2) ≤ 8 * c₀ * E * x ^ ε * P := by
    have h1 : A * Y ≤ x * x ^ ε * (4 * E * (N * R ^ 2 * S ^ 3 / M)) :=
      mul_le_mul hA hYE hY0 (by positivity)
    have h2 : x * x ^ ε * (4 * E * (N * R ^ 2 * S ^ 3 / M)) ≤
        4 * c₀ * E * x ^ ε * (N ^ 2 * R ^ 2 * S ^ 3) := by
      have : x * (N * R ^ 2 * S ^ 3 / M) ≤ c₀ * (N ^ 2 * R ^ 2 * S ^ 3) := by
        rw [mul_div_assoc', div_le_iff₀ hM]
        have := mul_le_mul_of_nonneg_right hxNM (by positivity : 0 ≤ N * R ^ 2 * S ^ 3)
        nlinarith
      have hEx : 0 ≤ 4 * E * x ^ ε := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this hEx]
    have := mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity : 0 ≤ 2 * S ^ 2)
    calc A * Y * (2 * S ^ 2) ≤ 4 * c₀ * E * x ^ ε * (N ^ 2 * R ^ 2 * S ^ 3) * (2 * S ^ 2) := this
      _ = 8 * c₀ * E * x ^ ε * P := by simp only [P]; ring
  -- (iii)
  have hθ : (0 : ℝ) ≤ 2 * θ ∧ 2 * θ ≤ 1 ∧ 0 ≤ 1 - θ ∧ 1 - θ ≤ 1 ∧ 0 ≤ 1 - 2 * θ ∧ 1 - 2 * θ ≤ 1 := by
    simp only [θ]; norm_num
  have hsq : Real.sqrt (2 * S ^ 2) ≤ 2 * S := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have t3 : C * (C * D * Real.sqrt (2 * S ^ 2)) ^ (2 * θ) * (Y + 2 * S ^ 2) ^ (1 - θ) *
      (C + D * (2 * S ^ 2)) ^ (1 - 2 * θ) ≤ 447174 * ((N * R / S) ^ (2 * θ) * P) := by
    have a1 : (C * D * Real.sqrt (2 * S ^ 2)) ^ (2 * θ) ≤ 182 * (N ^ 2 * R ^ 2 * S ^ 2) ^ (2 * θ) := by
      refine le_trans (Real.rpow_le_rpow (by positivity) (?_ : _ ≤ 182 * (N ^ 2 * R ^ 2 * S ^ 2))
        hθ.1) (rpow_mul_const_le (by norm_num) (by positivity) hθ.1 hθ.2.1)
      calc C * D * Real.sqrt (2 * S ^ 2) ≤ 13 * (N * R * S) * (7 * (N * R)) * (2 * S) := by
            gcongr
        _ = 182 * (N ^ 2 * R ^ 2 * S ^ 2) := by ring
    have a2 : (Y + 2 * S ^ 2) ^ (1 - θ) ≤ 7 * (S ^ 2) ^ (1 - θ) :=
      le_trans (Real.rpow_le_rpow (by positivity) hYZ hθ.2.2.1)
        (rpow_mul_const_le (by norm_num) (by positivity) hθ.2.2.1 hθ.2.2.2.1)
    have a3 : (C + D * (2 * S ^ 2)) ^ (1 - 2 * θ) ≤ 27 * (N * R * S ^ 2) ^ (1 - 2 * θ) :=
      le_trans (Real.rpow_le_rpow (by positivity) hCDZ hθ.2.2.2.2.1)
        (rpow_mul_const_le (by norm_num) (by positivity) hθ.2.2.2.2.1 hθ.2.2.2.2.2)
    calc _ ≤ (13 * (N * R * S)) * (182 * (N ^ 2 * R ^ 2 * S ^ 2) ^ (2 * θ)) *
          (7 * (S ^ 2) ^ (1 - θ)) * (27 * (N * R * S ^ 2) ^ (1 - 2 * θ)) := by
          gcongr
      _ = 447174 * (N * R * S * (N ^ 2 * R ^ 2 * S ^ 2) ^ (2 * θ) * (S ^ 2) ^ (1 - θ) *
          (N * R * S ^ 2) ^ (1 - 2 * θ)) := by ring
      _ = _ := by rw [rpow_identity hN hR hS0]
  -- (iv)
  have t4 : D ^ 2 * Y * (2 * S ^ 2) ≤ 490 * P := by
    have : D ^ 2 ≤ (7 * (N * R)) ^ 2 := pow_le_pow_left₀ hD0 hD 2
    calc _ ≤ (7 * (N * R)) ^ 2 * (5 * S ^ 2) * (2 * S ^ 2) := by gcongr
      _ = 490 * (N ^ 2 * R ^ 2 * S ^ 4) := by ring
      _ ≤ 490 * P := by
        rw [hPdef]
        have : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ hS (by norm_num)
        gcongr
  -- combine
  have hAθ : 1 ≤ A ^ θ := Real.one_le_rpow hA1 (by simp only [θ]; norm_num)
  have hB0 : 0 ≤ (N * R / S) ^ (2 * θ) := by positivity
  have hEx : 1 ≤ E * x ^ ε := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ E * x ^ ε := mul_le_mul hE hxε zero_le_one (by linarith)
  have t2' : A * Y * (2 * S ^ 2) ≤ 8 * c₀ * (E * x ^ ε) * P := by
    calc _ ≤ 8 * c₀ * E * x ^ ε * P := t2
      _ = _ := by ring
  clear_value θ P
  set W := E * x ^ ε
  have hW0 : 0 ≤ W := by linarith
  have hnA : 1 ≤ nsd * A ^ θ := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ nsd * A ^ θ := mul_le_mul hn hAθ zero_le_one (by linarith)
  have hnA0 : 0 ≤ nsd * A ^ θ := by linarith
  have hWn : 1 ≤ W * nsd := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ W * nsd := mul_le_mul hEx hn zero_le_one hW0
  have hWnA : 1 ≤ W * (nsd * A ^ θ) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ W * (nsd * A ^ θ) := mul_le_mul hEx hnA zero_le_one hW0
  have hBP : 0 ≤ (N * R / S) ^ (2 * θ) * P := mul_nonneg hB0 hP.le
  have u1 : C * (Y + 2 * S ^ 2) * (C + D * (2 * S ^ 2)) + A * Y * (2 * S ^ 2) ≤
      (2457 + 8 * c₀) * W * P := by
    have : 2457 * P ≤ 2457 * W * P := by
      have := mul_le_mul_of_nonneg_left hEx (by positivity : (0:ℝ) ≤ 2457 * P)
      linarith
    have e : (2457 + 8 * c₀) * W * P = 2457 * W * P + 8 * c₀ * W * P := by ring
    linarith
  have s1 := mul_le_mul_of_nonneg_left u1 hnA0
  have s2 : 447174 * ((N * R / S) ^ (2 * θ) * P) ≤
      447174 * (W * nsd) * ((N * R / S) ^ (2 * θ) * P) := by
    have := mul_le_mul_of_nonneg_left hWn (by positivity : (0:ℝ) ≤ 447174 * ((N * R / S) ^ (2 * θ) * P))
    linarith
  have s3 : 490 * P ≤ 490 * (W * (nsd * A ^ θ)) * P := by
    have := mul_le_mul_of_nonneg_left hWnA (by positivity : (0:ℝ) ≤ 490 * P)
    linarith
  have s4 : 0 ≤ W * nsd * ((N * R / S) ^ (2 * θ) * P) := by positivity
  have s5 : 0 ≤ W * (nsd * A ^ θ) * P := by positivity
  have hfin : (447174 + 2947 + 8 * c₀) * W * nsd * (A ^ θ + (N * R / S) ^ (2 * θ)) * P =
      nsd * A ^ θ * ((2457 + 8 * c₀) * W * P) + 490 * (W * (nsd * A ^ θ)) * P +
      447174 * (W * nsd) * ((N * R / S) ^ (2 * θ) * P) +
      (2947 + 8 * c₀) * (W * nsd * ((N * R / S) ^ (2 * θ) * P)) +
      447174 * (W * (nsd * A ^ θ) * P) := by ring
  have hgoal : (447174 + 2947 + 8 * c₀) * E * x ^ ε * nsd * (A ^ θ + (N * R / S) ^ (2 * θ)) * P =
      (447174 + 2947 + 8 * c₀) * W * nsd * (A ^ θ + (N * R / S) ^ (2 * θ)) * P := by
    simp only [W]; ring
  rw [hgoal, hfin]
  have s6 : 0 ≤ (2947 + 8 * c₀) * (W * nsd * ((N * R / S) ^ (2 * θ) * P)) := by positivity
  have s7 : 0 ≤ 447174 * (W * (nsd * A ^ θ) * P) := by positivity
  linarith

end

end Goldbach1745928.V7.Lichtman
