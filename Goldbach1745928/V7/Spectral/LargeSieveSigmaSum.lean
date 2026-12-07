import Goldbach1745928.V7.Spectral.LargeSieveSigmaDef

/-!
# Summing the block majorants over dyadic `G = q 2^{k+1}` (owner: spec1)
-/

noncomputable section

namespace Goldbach1745928.V7.Spectral

lemma geom_finset_le (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (S : Finset ℕ) :
    ∑ k ∈ S, r ^ k ≤ (1 - r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum S (fun i _ => pow_nonneg h0 i)

lemma lsLam_le_rpow (δ : ℝ) (hδ : 0 < δ) (q : ℕ) (hq : 1 ≤ q) (G : ℝ) (hG : (q : ℝ) ≤ G) :
    lsLam q G ≤ (4 / ((δ / 2) * Real.log 2) + 14) * G ^ (δ / 2) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hG1 : 1 ≤ G := le_trans hq' hG
  have hG0 : 0 < G := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqG : (q : ℝ) ≤ G ^ 2 := by nlinarith
  have hy0 : 0 ≤ Real.log (1 / ((q : ℝ) / G ^ 2)) / Real.log 2 := by
    apply div_nonneg _ hl2.le
    apply Real.log_nonneg
    rw [one_div_div, le_div_iff₀ (by linarith)]
    linarith
  have hyle : Real.log (1 / ((q : ℝ) / G ^ 2)) / Real.log 2 ≤ 2 * Real.log G / Real.log 2 := by
    apply div_le_div_of_nonneg_right _ hl2.le
    rw [one_div_div, Real.log_div (by positivity) (by positivity), Real.log_pow]
    have : 0 ≤ Real.log q := Real.log_nonneg hq'
    push_cast
    linarith
  have hc := (Nat.ceil_lt_add_one hy0).le
  have hlog : Real.log G ≤ G ^ (δ / 2) / (δ / 2) := Real.log_le_rpow_div hG0.le (by linarith)
  have hGη : 1 ≤ G ^ (δ / 2) := Real.one_le_rpow hG1 (by linarith)
  have h3 : 2 * Real.log G / Real.log 2 ≤ 2 * (G ^ (δ / 2) / (δ / 2)) / Real.log 2 := by
    gcongr
  have h4 : 2 * (2 * (G ^ (δ / 2) / (δ / 2)) / Real.log 2) =
      (4 / ((δ / 2) * Real.log 2)) * G ^ (δ / 2) := by
    field_simp
    ring
  unfold lsLam
  linarith

lemma key_min (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (G X : ℝ) (hG : 0 < G) (hX : 0 < X) :
    G ^ (δ / 2) * min 1 (X / G) * G ^ (δ / 2) ≤ X ^ δ := by
  have hGG : G ^ (δ / 2) * G ^ (δ / 2) = G ^ δ := by rw [← Real.rpow_add hG]; ring_nf
  rcases le_or_gt G X with h | h
  · calc G ^ (δ / 2) * min 1 (X / G) * G ^ (δ / 2) ≤ G ^ (δ / 2) * 1 * G ^ (δ / 2) := by
          gcongr; exact min_le_left _ _
      _ = G ^ δ := by rw [mul_one, hGG]
      _ ≤ X ^ δ := Real.rpow_le_rpow hG.le h hδ.le
  · calc G ^ (δ / 2) * min 1 (X / G) * G ^ (δ / 2) ≤ G ^ (δ / 2) * (X / G) * G ^ (δ / 2) := by
          gcongr; exact min_le_right _ _
      _ = X * G ^ (δ - 1) := by
          rw [Real.rpow_sub hG, Real.rpow_one, ← hGG]; field_simp
      _ ≤ X * X ^ (δ - 1) := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hX h.le (by linarith)) hX.le
      _ = X ^ δ := by rw [Real.rpow_sub hX, Real.rpow_one]; field_simp

lemma blockMaj_term_le (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (q : ℕ) (hq : 1 ≤ q) (N θ : ℝ)
    (hN : 1 / 2 ≤ N) (hθ : 1 ≤ θ) (k : ℕ) :
    blockMaj q N θ ((q : ℝ) * 2 ^ (k + 1)) ≤
      (2 * Real.exp 6 * (6 * N + 2 * (16 * Real.pi * θ * N))) / q * (1 / 2) ^ k +
      (6 * Real.exp 6 * (4 / ((δ / 2) * Real.log 2) + 14)) *
        (16 * Real.pi * θ * N) ^ (1 + δ) / q * (1 / 2 ^ (δ / 2)) ^ k := by
  set G : ℝ := (q : ℝ) * 2 ^ (k + 1) with hGdef
  set X : ℝ := 16 * Real.pi * θ * N with hXdef
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hGq : (q : ℝ) ≤ G := by
    rw [hGdef]; have : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hG1 : 1 ≤ G := le_trans hq' hGq
  have hG0 : 0 < G := by linarith
  have hX0 : 0 < X := by rw [hXdef]; have := Real.pi_pos; positivity
  have hinvG : 1 / G ≤ 1 / q * (1 / 2) ^ k := by
    rw [hGdef, one_div_pow, ← one_div_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  -- first part
  have h1 : 2 * Real.exp 6 * ((6 * N + 2 * X / G) / G) ≤
      (2 * Real.exp 6 * (6 * N + 2 * X)) / q * (1 / 2) ^ k := by
    have hXG : X / G ≤ X := div_le_self hX0.le hG1
    have ha : 6 * N + 2 * X / G ≤ 6 * N + 2 * X := by
      have : 2 * X / G = 2 * (X / G) := by ring
      linarith
    have hb : 0 ≤ 6 * N + 2 * X / G := by positivity
    calc 2 * Real.exp 6 * ((6 * N + 2 * X / G) / G)
        = 2 * Real.exp 6 * (6 * N + 2 * X / G) * (1 / G) := by ring
      _ ≤ 2 * Real.exp 6 * (6 * N + 2 * X) * (1 / q * (1 / 2) ^ k) := by
          gcongr
      _ = _ := by ring
  -- second part
  set c : ℝ := 4 / ((δ / 2) * Real.log 2) + 14 with hc
  set r : ℝ := 1 / 2 ^ (δ / 2) with hr
  have hGη : 1 / G ^ (δ / 2) ≤ r ^ k := by
    have hpow : ((2 : ℝ) ^ (k + 1)) ^ (δ / 2) = (2 ^ (δ / 2)) ^ (k + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), mul_comm]
    have h2η : 1 ≤ (2 : ℝ) ^ (δ / 2) := Real.one_le_rpow (by norm_num) (by linarith)
    have hqη : 1 ≤ (q : ℝ) ^ (δ / 2) := Real.one_le_rpow hq' (by linarith)
    have hlow : (2 ^ (δ / 2)) ^ k ≤ G ^ (δ / 2) := by
      rw [hGdef, Real.mul_rpow hq0.le (by positivity), hpow, pow_succ]
      have : 0 ≤ ((2 : ℝ) ^ (δ / 2)) ^ k := by positivity
      exact le_trans (le_mul_of_one_le_right this h2η)
        (le_mul_of_one_le_left (by positivity) hqη)
    rw [hr, one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hlow
  have h2 : 2 * Real.exp 6 * (3 * lsLam q G * X * min 1 (X / G) / q) ≤
      (6 * Real.exp 6 * c) * X ^ (1 + δ) / q * r ^ k := by
    have hm0 : 0 ≤ min 1 (X / G) := le_min zero_le_one (by positivity)
    have hL := lsLam_le_rpow δ hδ q hq G hGq
    have hkey := key_min δ hδ hδ1 G X hG0 hX0
    have hGp : 0 < G ^ (δ / 2) := by positivity
    have hk2 : G ^ (δ / 2) * min 1 (X / G) ≤ X ^ δ * (1 / G ^ (δ / 2)) := by
      rw [mul_one_div, le_div_iff₀ hGp]; exact hkey
    have hc0 : 0 ≤ c := by rw [hc]; have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
    have hLm : lsLam q G * min 1 (X / G) ≤ c * (X ^ δ * r ^ k) := by
      calc lsLam q G * min 1 (X / G) ≤ c * G ^ (δ / 2) * min 1 (X / G) :=
            mul_le_mul_of_nonneg_right hL hm0
        _ = c * (G ^ (δ / 2) * min 1 (X / G)) := by ring
        _ ≤ c * (X ^ δ * (1 / G ^ (δ / 2))) := mul_le_mul_of_nonneg_left hk2 hc0
        _ ≤ c * (X ^ δ * r ^ k) := by gcongr
    have hX1 : X ^ (1 + δ) = X * X ^ δ := by rw [Real.rpow_add hX0, Real.rpow_one]
    rw [hX1]
    calc 2 * Real.exp 6 * (3 * lsLam q G * X * min 1 (X / G) / q)
        = 6 * Real.exp 6 * X / q * (lsLam q G * min 1 (X / G)) := by ring
      _ ≤ 6 * Real.exp 6 * X / q * (c * (X ^ δ * r ^ k)) := by gcongr
      _ = _ := by ring
  unfold blockMaj
  rw [mul_add]
  exact add_le_add h1 h2

theorem block_sum_le (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → ∀ N θ : ℝ, 1 / 2 ≤ N → 1 ≤ θ → ∀ S : Finset ℕ,
      ∑ k ∈ S, blockMaj q N θ ((q : ℝ) * 2 ^ (k + 1)) ≤ C * (θ * N) ^ (1 + δ) / q := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi := Real.pi_pos
  set c : ℝ := 4 / ((δ / 2) * Real.log 2) + 14 with hc
  set r : ℝ := 1 / 2 ^ (δ / 2) with hr
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have h2η : 1 < (2 : ℝ) ^ (δ / 2) := Real.one_lt_rpow (by norm_num) (by linarith)
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; exact h2η
  have hs0 : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
  set A' : ℝ := 2 * Real.exp 6 * (12 + 64 * Real.pi) with hA'
  set B' : ℝ := 6 * Real.exp 6 * c * (16 * Real.pi) ^ (1 + δ) with hB'
  have hA'0 : 0 ≤ A' := by rw [hA']; positivity
  have hB'0 : 0 ≤ B' := by rw [hB']; positivity
  refine ⟨A' * 2 + B' * (1 - r)⁻¹, by positivity, ?_⟩
  intro q hq N θ hN hθ S
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set P : ℝ := θ * N with hPdef
  have hP : 1 / 2 ≤ P := by rw [hPdef]; nlinarith
  have hP0 : 0 < P := by linarith
  have hNP : N ≤ P := by rw [hPdef]; nlinarith
  have hPδ : 1 ≤ 2 * P ^ δ := by
    have h1 : ((1 : ℝ) / 2) ^ (1 : ℝ) ≤ (1 / 2) ^ δ :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hδ1
    have h2 : ((1 : ℝ) / 2) ^ δ ≤ P ^ δ := Real.rpow_le_rpow (by norm_num) hP hδ.le
    rw [Real.rpow_one] at h1
    linarith
  have hP1 : P ^ (1 + δ) = P * P ^ δ := by rw [Real.rpow_add hP0, Real.rpow_one]
  have hPle : P ≤ 2 * P ^ (1 + δ) := by rw [hP1]; nlinarith
  have hXP : 16 * Real.pi * θ * N = 16 * Real.pi * P := by rw [hPdef]; ring
  have ha : 2 * Real.exp 6 * (6 * N + 2 * (16 * Real.pi * θ * N)) ≤ A' * P ^ (1 + δ) := by
    rw [hXP, hA']
    have : 6 * N + 2 * (16 * Real.pi * P) ≤ (12 + 64 * Real.pi) * P ^ (1 + δ) := by
      nlinarith
    calc 2 * Real.exp 6 * (6 * N + 2 * (16 * Real.pi * P))
        ≤ 2 * Real.exp 6 * ((12 + 64 * Real.pi) * P ^ (1 + δ)) := by gcongr
      _ = _ := by ring
  have hb : 6 * Real.exp 6 * c * (16 * Real.pi * θ * N) ^ (1 + δ) = B' * P ^ (1 + δ) := by
    rw [hXP, Real.mul_rpow (by positivity) hP0.le, hB']; ring
  have hgeom2 : ∑ k ∈ S, ((1 : ℝ) / 2) ^ k ≤ 2 := by
    have := geom_finset_le (1 / 2) (by norm_num) (by norm_num) S
    norm_num at this ⊢; linarith
  have hgeomr := geom_finset_le r hr0 hr1 S
  calc ∑ k ∈ S, blockMaj q N θ ((q : ℝ) * 2 ^ (k + 1))
      ≤ ∑ k ∈ S, ((2 * Real.exp 6 * (6 * N + 2 * (16 * Real.pi * θ * N))) / q * (1 / 2) ^ k +
          (6 * Real.exp 6 * c) * (16 * Real.pi * θ * N) ^ (1 + δ) / q * r ^ k) :=
        Finset.sum_le_sum (fun k _ => blockMaj_term_le δ hδ hδ1 q hq N θ hN hθ k)
    _ = (2 * Real.exp 6 * (6 * N + 2 * (16 * Real.pi * θ * N))) / q * ∑ k ∈ S, (1 / 2 : ℝ) ^ k +
          (6 * Real.exp 6 * c) * (16 * Real.pi * θ * N) ^ (1 + δ) / q * ∑ k ∈ S, r ^ k := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (A' * P ^ (1 + δ)) / q * 2 + (B' * P ^ (1 + δ)) / q * (1 - r)⁻¹ := by
        rw [← hb]
        have hPp : 0 ≤ P ^ (1 + δ) := by positivity
        gcongr
    _ = (A' * 2 + B' * (1 - r)⁻¹) * P ^ (1 + δ) / q := by ring

end Goldbach1745928.V7.Spectral
