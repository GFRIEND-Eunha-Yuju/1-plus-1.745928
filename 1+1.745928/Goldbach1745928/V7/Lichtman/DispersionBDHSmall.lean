import MathlibNt.AnalyticNumberTheory.LargeSieve.ConductorChangeLevelLedger
import Goldbach1745928.V7.Lichtman.Prop52Statement

/-!
# BDH helpers: small conductors via Siegel–Walfisz

For a primitive character `ψ` modulo `t ≥ 2` and `u ≥ 1`,
`|∑_{n ∼ N, (n,u)=1} α_n ψ(n)| ≤ φ(t) K(A) N τ(u)^B (log N)^{-A}`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real AnalyticNumberTheory.LargeSieve

/-- Grouping a character sum by residues modulo `t`. -/
lemma bdh_sum_char_group {t : ℕ} [NeZero t] (J : Finset ℕ) (f : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ t) :
    ∑ n ∈ J, f n * ψ n = ∑ c ∈ range t, ψ c * ∑ n ∈ J with n ≡ c [MOD t], f n := by
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hmod : ∀ c ∈ range t, (n ≡ c [MOD t] ↔ n % t = c) := by
    intro c hc
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hc)]
  rw [Finset.sum_congr rfl fun c hc => by rw [if_congr (hmod c hc) rfl rfl]]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq (range t) (n % t) (fun c => ψ c * f n),
    if_pos (Finset.mem_range.mpr (Nat.mod_lt n (NeZero.pos t))), ZMod.natCast_mod]
  ring

/-- Small conductors: the Siegel–Walfisz bound for a twisted sum. -/
theorem bdh_small {α : ℕ → ℝ} {N : ℝ} {B : ℕ} {K : ℝ → ℝ}
    (hSW : SiegelWalfiszAt (fun n => (α n : ℂ)) N B K) {A₂ : ℝ} (hA₂ : 1 < A₂)
    {t u : ℕ} (ht : 2 ≤ t) (hu : 1 ≤ u) (ψ : PrimitiveCharacter t) :
    ‖∑ n ∈ dyadic N with n.Coprime u, (α n : ℂ) * ψ.1 n‖ ≤
      t.totient * (K A₂ * N * (u.divisors.card : ℝ) ^ B / Real.log N ^ A₂) := by
  have : NeZero t := ⟨by omega⟩
  set E : ℝ := K A₂ * N * (u.divisors.card : ℝ) ^ B / Real.log N ^ A₂ with hE
  set Y : ℂ := (1 / (t.totient : ℂ)) * ∑ n ∈ dyadic N with n.Coprime (u * t), (α n : ℂ)
  set X : ℕ → ℂ := fun c => ∑ n ∈ dyadic N with (n ≡ c [MOD t] ∧ n.Coprime u), (α n : ℂ)
    with hX
  have hψ1 : ψ.1 ≠ 1 := by
    intro h
    have h2 := ψ.2
    rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at h2
    omega
  have h1 : ∑ n ∈ dyadic N with n.Coprime u, (α n : ℂ) * ψ.1 n =
      ∑ c ∈ range t, ψ.1 c * X c := by
    rw [bdh_sum_char_group]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [hX, Finset.filter_filter]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_filter]
    tauto
  have h2 : ∑ c ∈ range t, ψ.1 c = 0 := by
    rw [← sum_zmod_eq_sum_range]
    exact MulChar.sum_eq_zero_of_ne_one hψ1
  have h3 : ∑ c ∈ range t, ψ.1 c * X c =
      ∑ c ∈ (range t).filter (fun c => c.Coprime t), ψ.1 c * (X c - Y) := by
    have : ∑ c ∈ range t, ψ.1 c * X c = ∑ c ∈ range t, ψ.1 c * (X c - Y) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h2, zero_mul, sub_zero]
    rw [this, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · rfl
    · have hu' : ¬ IsUnit (c : ZMod t) := fun h => hc ((ZMod.isUnit_iff_coprime c t).mp h)
      rw [MulChar.map_nonunit _ hu', zero_mul]
  rw [h1, h3]
  have hcard : ((range t).filter (fun c => c.Coprime t)).card = t.totient := by
    rw [Nat.totient]
    congr 1
    exact Finset.filter_congr fun c _ => Nat.coprime_comm
  calc _ ≤ ∑ c ∈ (range t).filter (fun c => c.Coprime t), ‖ψ.1 c * (X c - Y)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ c ∈ (range t).filter (fun c => c.Coprime t), E := by
        refine Finset.sum_le_sum fun c hc => ?_
        rw [norm_mul]
        have hcop : c.Coprime t := (Finset.mem_filter.mp hc).2
        have hsw := hSW A₂ hA₂ u t c hu (by omega) hcop
        calc ‖ψ.1 c‖ * ‖X c - Y‖ ≤ 1 * ‖X c - Y‖ :=
              mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
          _ ≤ E := by rw [one_mul]; exact hsw
    _ = t.totient * E := by rw [Finset.sum_const, hcard, nsmul_eq_mul]

end Goldbach1745928.V7.Lichtman
