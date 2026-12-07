import Goldbach1745928.V7.Transfer.UpperMainAux

/-!
# Upper certificate (A): arithmetic of the good-box value

`good_phi_le`: the good-box bracket of `good_box_eventually` is at most
`nc·vF(x/y)/y + E₀` and nonnegative, for `h/2 ≤ y ≤ 1`, `x/y ≥ 1`, `ξ = 1/q`, `θ ≤ 1/2`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

/-- The good-box bracket. -/
noncomputable def goodPhi (x y ρ θ β ξ : ℝ) : ℝ :=
  (jr1965F (x / y) + ρ) * (1 + θ) / y + (1 + θ) ^ 2 * β / ξ +
    θ * (1 + θ) ^ 2 * y / ((1 - θ) * ξ ^ 2)

theorem xi_eq {q m₀ n : ℕ} (hm₀ : 1 ≤ m₀) (hn : n = q * m₀) : (m₀ : ℝ) / n = 1 / q := by
  subst hn
  have : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  push_cast
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · field_simp

theorem good_phi_le {x y ρ θ β h : ℝ} {q : ℕ} (hq : 1 ≤ q) (hh : 0 < h) (hy : h / 2 ≤ y)
    (hy1 : y ≤ 1) (hxy : 1 ≤ x / y) (hρ : 0 < ρ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hβ : 0 ≤ β) :
    0 ≤ goodPhi x y ρ θ β (1 / q) ∧
    goodPhi x y ρ θ β (1 / q) ≤ Sieve.normConst * Sieve.vF (x / y) / y +
      (θ * Sieve.normConst / h * 2 + 4 * ρ / h + 4 * q * β + 5 * θ * q ^ 2) := by
  have hnc := Sieve.normConst_pos
  have hy0 : 0 < y := by linarith
  have hV0 : 0 ≤ Sieve.vF (x / y) := le_trans (by positivity) (Sieve.limit_le_vF hxy)
  have hV1 := vF_le_one hxy
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hiy : 1 / y ≤ 2 / h := by
    rw [div_le_div_iff₀ hy0 hh]; linarith
  unfold goodPhi
  rw [Sieve.jr1965F_eq_normConst_mul_vF]
  set V := Sieve.vF (x / y)
  have e2 : (1 + θ) ^ 2 * β / (1 / (q : ℝ)) = (1 + θ) ^ 2 * β * q := by field_simp
  have e3 : θ * (1 + θ) ^ 2 * y / ((1 - θ) * (1 / (q : ℝ)) ^ 2) =
      θ * (1 + θ) ^ 2 * y * q ^ 2 / (1 - θ) := by field_simp
  rw [e2, e3]
  have h1θ : 0 < 1 - θ := by linarith
  have t3 : θ * (1 + θ) ^ 2 * y * q ^ 2 / (1 - θ) ≤ 5 * θ * q ^ 2 := by
    rw [div_le_iff₀ h1θ]
    have : (1 + θ) ^ 2 * y ≤ 9 / 4 := by nlinarith
    have hq2 : (0 : ℝ) ≤ θ * q ^ 2 := by positivity
    nlinarith
  have t2 : (1 + θ) ^ 2 * β * q ≤ 4 * q * β := by
    have : (1 + θ) ^ 2 ≤ 4 := by nlinarith
    have : 0 ≤ β * q := by positivity
    nlinarith
  have t1 : (Sieve.normConst * V + ρ) * (1 + θ) / y ≤
      Sieve.normConst * V / y + (θ * Sieve.normConst / h * 2 + 4 * ρ / h) := by
    have ea : (Sieve.normConst * V + ρ) * (1 + θ) / y =
        Sieve.normConst * V / y + (θ * (Sieve.normConst * V) + ρ * (1 + θ)) * (1 / y) := by
      field_simp; ring
    rw [ea]
    have hb : θ * (Sieve.normConst * V) + ρ * (1 + θ) ≤ θ * Sieve.normConst + ρ * 2 := by
      have := mul_le_mul_of_nonneg_left hV1 (mul_nonneg hθ.le hnc.le)
      nlinarith
    have hb0 : 0 ≤ θ * (Sieve.normConst * V) + ρ * (1 + θ) := by positivity
    have := mul_le_mul hb hiy (by positivity) (by positivity)
    have e : (θ * Sieve.normConst + ρ * 2) * (2 / h) =
        θ * Sieve.normConst / h * 2 + 4 * ρ / h := by field_simp; ring
    linarith
  refine ⟨by positivity, by linarith⟩

theorem fam_density {ι : Type*} [DecidableEq ι] (G Bd : Finset ι) (hdisj : Disjoint G Bd)
    (md X Xl Φ : ι → ℝ) {A Ψ κ Φmax S₁ S₂ : ℝ} (hA : 0 ≤ A) (hκ : 0 ≤ κ)
    (hXl : ∀ b ∈ G ∪ Bd, X b ≤ Xl b + κ) (hΦ0 : ∀ b ∈ G, 0 ≤ Φ b)
    (hΦm : ∀ b ∈ G, Φ b ≤ Φmax) (hΨ : 0 ≤ Ψ) (hmdG : ∀ b ∈ G, md b ≤ X b * A * Φ b)
    (hmdB : ∀ b ∈ Bd, md b ≤ X b * A * Ψ) (hS1 : ∑ b ∈ G, Xl b * Φ b ≤ S₁)
    (hS2 : ∑ b ∈ Bd, Xl b ≤ S₂) :
    ∑ b ∈ G ∪ Bd, md b ≤ A * (S₁ + Ψ * S₂ + κ * (G.card * Φmax + Bd.card * Ψ)) := by
  rw [Finset.sum_union hdisj]
  have h1 : ∑ b ∈ G, md b ≤ A * (S₁ + κ * (G.card * Φmax)) := by
    calc ∑ b ∈ G, md b ≤ ∑ b ∈ G, A * (Xl b * Φ b + κ * Φmax) := Finset.sum_le_sum fun b hb => by
          refine (hmdG b hb).trans ?_
          have hx := hXl b (Finset.mem_union_left _ hb)
          have := mul_le_mul_of_nonneg_right hx (hΦ0 b hb)
          have : κ * Φ b ≤ κ * Φmax := mul_le_mul_of_nonneg_left (hΦm b hb) hκ
          nlinarith
      _ = A * (∑ b ∈ G, Xl b * Φ b + G.card * (κ * Φmax)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ A * (S₁ + κ * (G.card * Φmax)) := by
          refine mul_le_mul_of_nonneg_left ?_ hA; nlinarith
  have h2 : ∑ b ∈ Bd, md b ≤ A * (Ψ * S₂ + κ * (Bd.card * Ψ)) := by
    calc ∑ b ∈ Bd, md b ≤ ∑ b ∈ Bd, A * (Ψ * Xl b + κ * Ψ) := Finset.sum_le_sum fun b hb => by
          refine (hmdB b hb).trans ?_
          have hx := hXl b (Finset.mem_union_right _ hb)
          have := mul_le_mul_of_nonneg_right hx hΨ
          nlinarith
      _ = A * (Ψ * ∑ b ∈ Bd, Xl b + Bd.card * (κ * Ψ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.mul_sum]
      _ ≤ A * (Ψ * S₂ + κ * (Bd.card * Ψ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hA; nlinarith [mul_le_mul_of_nonneg_left hS2 hΨ]
  nlinarith

/-- Base point of a good grid box. -/
noncomputable def tbase {r : ℕ} (M : ℕ) (b : Fin r → ℕ) : Fin r → ℝ := fun i => ((b i : ℝ) + 2) / M

/-- A point of `D` in a bad box. -/
noncomputable def xbad {r : ℕ} (M : ℕ) (D _K : Set (Fin r → ℝ)) (b : Fin r → ℕ) : Fin r → ℝ :=
  if h : ((gridBox M b).set ∩ D).Nonempty then h.choose else 0

theorem xbad_mem {r : ℕ} {M : ℕ} {D K : Set (Fin r → ℝ)} {b : Fin r → ℕ}
    (hb : b ∈ badSel M D K) : xbad M D K b ∈ (gridBox M b).set ∩ D := by
  have h := (Finset.mem_filter.mp hb).2.1
  unfold xbad; rw [dif_pos h]; exact h.choose_spec

end Goldbach1745928.V7.Transfer
