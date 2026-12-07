import Goldbach1745928.V7.Lichtman.Lemma51

/-!
# Proof skeleton: Lemma 5.1 (+ Lemma 4.4, Prop 4.5, Lemmas 4.6, 4.7) ⟹ Proposition 5.2

Lichtman §5, proof of Proposition 5.2:
1. split `q₂ = q₂'q₂''`, `q₃ = q₃'q₃''` into `z₀`-rough and `z₀`-smooth parts
   (`rough_mul_smooth`, proved below), dyadically decompose;
2. Lemma 4.4 disposes of `Q₂'' > y₀` or `Q₃'' > y₀`;
3. Proposition 4.5 (dispersion; Maynard [27, Prop. 14.4]) reduces to `E₁, E₂`;
4. Lemma 4.7 bounds `E₁` (Weil bound) under `DRN^{3/2} < x^{1-2ε}`, `Q₁DR < x^{1-2ε}`;
5. Lemma 4.6 turns `E₂` into `E'`, which is `W` of Lemma 5.1.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

/-- The `z`-rough part of `n`: `∏_{p > z} p^{v_p(n)}`. -/
def roughPart (n : ℕ) (z : ℝ) : ℕ :=
  (n.factorization.support.filter (fun p : ℕ => ¬ (p : ℝ) ≤ z)).prod
    (fun p : ℕ => p ^ n.factorization p)

/-- `n = roughPart n z * smoothPart n z` for `n ≠ 0`. -/
theorem rough_mul_smooth (n : ℕ) (hn : n ≠ 0) (z : ℝ) :
    roughPart n z * smoothPart n z = n := by
  unfold roughPart smoothPart
  rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
  exact Nat.prod_factorization_pow_eq_self hn

/-- The rough part has all prime factors `> z`. -/
theorem roughPart_allPrimeFactorsGt (n : ℕ) (z : ℝ) :
    AllPrimeFactorsGt z (roughPart n z) := by
  intro p hp hdvd
  unfold roughPart at hdvd
  obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
  rw [Finset.mem_filter] at hr
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hr.1)
  have : p = r := (Nat.prime_dvd_prime_iff_eq hp hrp).mp (hp.dvd_of_dvd_pow hpr)
  subst this
  exact lt_of_not_ge hr.2

/-- The smooth part has all prime factors `≤ z`. -/
theorem smoothPart_primeFactors_le (n : ℕ) (z : ℝ) :
    ∀ p : ℕ, p.Prime → p ∣ smoothPart n z → (p : ℝ) ≤ z := by
  intro p hp hdvd
  unfold smoothPart at hdvd
  obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
  rw [Finset.mem_filter] at hr
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hr.1)
  have : p = r := (Nat.prime_dvd_prime_iff_eq hp hrp).mp (hp.dvd_of_dvd_pow hpr)
  subst this
  exact hr.2

/-- `u · \overline{u} ≡ 1 (mod v)` for `(u, v) = 1`. -/
theorem invMod_spec {u v : ℕ} (hv : 0 < v) (h : u.Coprime v) :
    ((u * invMod u v : ℕ) : ZMod v) = 1 := by
  have : NeZero v := ⟨hv.ne'⟩
  unfold invMod
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact ZMod.coe_mul_inv_eq_one u h

/-- Bezout reciprocity `\overline{u}/v + \overline{v}/u ≡ 1/(uv) (mod 1)` for coprime
`u, v ≥ 1` (used in Lichtman, proof of Lemma 4.6, and in the change of variables in the
proof of Lemma 5.1). -/
theorem bezout_reciprocity {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (h : u.Coprime v) :
    ∃ k : ℤ, (invMod u v : ℝ) / v + (invMod v u : ℝ) / u = 1 / ((u : ℝ) * v) + k := by
  have : NeZero v := ⟨hv.ne'⟩
  have : NeZero u := ⟨hu.ne'⟩
  have h1 := invMod_spec hv h
  have h2 := invMod_spec hu h.symm
  have dv : (v : ℤ) ∣ ((u : ℤ) * invMod u v + (v : ℤ) * invMod v u) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at h1 ⊢
    rw [h1]
    simp
  have du : (u : ℤ) ∣ ((u : ℤ) * invMod u v + (v : ℤ) * invMod v u) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at h2 ⊢
    rw [h2]
    simp
  obtain ⟨k, hk⟩ := (Nat.isCoprime_iff_coprime.mpr h).mul_dvd du dv
  have hu' : (u : ℝ) ≠ 0 := by positivity
  have hv' : (v : ℝ) ≠ 0 := by positivity
  have hk' : (u : ℝ) * (invMod u v : ℝ) + (v : ℝ) * (invMod v u : ℝ) - 1 =
      (u : ℝ) * v * k := by exact_mod_cast hk
  refine ⟨k, ?_⟩
  have e : (invMod u v : ℝ) / v + (invMod v u : ℝ) / u - (1 / ((u : ℝ) * v) + k) =
      ((u : ℝ) * (invMod u v : ℝ) + (v : ℝ) * (invMod v u : ℝ) - 1 - (u : ℝ) * v * k) /
        ((u : ℝ) * v) := by
    field_simp
    ring
  rw [hk', sub_self, zero_div] at e
  linarith

-- `prop52_of_lemma51` is proved by sinb2 as `prop52_of_lemma51_proved` (Lichtman/Dispersion*.lean).

end

end Goldbach1745928.V7.Lichtman
