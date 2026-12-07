import Goldbach1745928.V7.Lichtman.DispersionBDHReindex
import Goldbach1745928.V7.Lichtman.DispersionBDHSmall
import Goldbach1745928.V7.Lichtman.DispersionBDHLarge

/-!
# BDH helpers: the main inequality before choosing parameters

With `G(t,u) = ∑_{ψ prim mod t} |∑_{n∼N,(n,u)=1} α ψ|²`, the BDH sum is at most
`T₀³ (K N/(log N)^{A₂})² ∑_u τ(u)^{2B}/φ(u) + C (S + #I/T₀) #I ∑_u 1/φ(u)`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real AnalyticNumberTheory.LargeSieve

/-- The primitive character mass of the sequence `α 1_{(·,u)=1}` at conductor `t`. -/
noncomputable def bdhG (α : ℕ → ℝ) (N : ℝ) (t u : ℕ) : ℝ :=
  ∑ ψ : PrimitiveCharacter t, ‖∑ n ∈ dyadic N with n.Coprime u, (α n : ℂ) * ψ.1 n‖ ^ 2

lemma bdhG_nonneg (α : ℕ → ℝ) (N : ℝ) (t u : ℕ) : 0 ≤ bdhG α N t u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Small conductors, for fixed `u`. -/
lemma bdh_small_part {α : ℕ → ℝ} {N : ℝ} {B : ℕ} {K : ℝ → ℝ}
    (hSW : SiegelWalfiszAt (fun n => (α n : ℂ)) N B K) {A₂ : ℝ} (hA₂ : 1 < A₂)
    (T₀ u : ℕ) (hu : 1 ≤ u) :
    ∑ t ∈ Icc 2 T₀, (1 / (t.totient : ℝ)) * bdhG α N t u ≤
      (T₀ : ℝ) ^ 3 * (K A₂ * N / Real.log N ^ A₂) ^ 2 * ((u.divisors.card : ℝ) ^ B) ^ 2 := by
  set E : ℝ := K A₂ * N * (u.divisors.card : ℝ) ^ B / Real.log N ^ A₂ with hE
  have hterm : ∀ t ∈ Icc 2 T₀, (1 / (t.totient : ℝ)) * bdhG α N t u ≤ (T₀ : ℝ) ^ 2 * E ^ 2 := by
    intro t ht
    obtain ⟨ht2, htT⟩ := Finset.mem_Icc.mp ht
    have hφ : (0 : ℝ) < t.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hφT : (t.totient : ℝ) ≤ T₀ := by
      exact_mod_cast (Nat.totient_le t).trans htT
    have hG : bdhG α N t u ≤ (t.totient : ℝ) * ((t.totient : ℝ) * E) ^ 2 := by
      unfold bdhG
      calc _ ≤ ∑ _ψ : PrimitiveCharacter t, ((t.totient : ℝ) * E) ^ 2 := by
            refine Finset.sum_le_sum fun ψ _ => ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (bdh_small hSW hA₂ ht2 hu ψ) 2
        _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact_mod_cast primitiveCharacter_card_le_totient_basic t (by omega)
    calc (1 / (t.totient : ℝ)) * bdhG α N t u
        ≤ (1 / (t.totient : ℝ)) * ((t.totient : ℝ) * ((t.totient : ℝ) * E) ^ 2) :=
          mul_le_mul_of_nonneg_left hG (by positivity)
      _ = (t.totient : ℝ) ^ 2 * E ^ 2 := by field_simp
      _ ≤ (T₀ : ℝ) ^ 2 * E ^ 2 := by gcongr
  calc _ ≤ ∑ _t ∈ Icc 2 T₀, (T₀ : ℝ) ^ 2 * E ^ 2 := Finset.sum_le_sum hterm
    _ ≤ (T₀ : ℝ) * ((T₀ : ℝ) ^ 2 * E ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : (Icc 2 T₀).card ≤ T₀ := by simp
        exact_mod_cast this
    _ = _ := by rw [hE]; ring

/-- Large conductors, for fixed `u`. -/
lemma bdh_large_part {α : ℕ → ℝ} (hα : ∀ n, |α n| ≤ 1) (N : ℝ) (T₀ Q u : ℕ) (hT₀ : 0 < T₀) :
    ∑ t ∈ Ioc T₀ Q, (1 / (t.totient : ℝ)) * bdhG α N t u ≤
      bdhLSConst * ((Q : ℝ) + ((dyadic N).card : ℝ) / T₀) * ((dyadic N).card : ℝ) := by
  set f : ℕ → ℂ := fun n => if n.Coprime u then (α n : ℂ) else 0 with hf
  have hG : ∀ t, bdhG α N t u =
      ∑ ψ : PrimitiveCharacter t, ‖∑ n ∈ dyadic N, f n * ψ.1 n‖ ^ 2 := by
    intro t
    unfold bdhG
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [Finset.sum_filter]
    congr 2
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hf, ite_mul, zero_mul]
  simp_rw [hG]
  refine (bdh_large N f T₀ Q hT₀).trans ?_
  have hQ : 0 ≤ (Q : ℝ) + ((dyadic N).card : ℝ) / T₀ := by positivity
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg bdhLSConst_pos.le hQ)
  calc _ ≤ ∑ _n ∈ dyadic N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have : ‖f n‖ ≤ 1 := by
          simp only [hf]
          split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs]; exact hα n
          · simp
        nlinarith [norm_nonneg (f n)]
    _ = _ := by simp

/-- Splitting the conductor range at `T₀`. -/
lemma bdh_split_sum (h : ℕ → ℝ) (hh : ∀ t, 0 ≤ h t) (T₀ Q : ℕ) :
    ∑ t ∈ Icc 2 Q, h t ≤ ∑ t ∈ Icc 2 T₀, h t + ∑ t ∈ Ioc T₀ Q, h t := by
  have hdisj : Disjoint (Icc 2 T₀) (Ioc T₀ Q) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
  rw [← Finset.sum_union hdisj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => hh t
  intro t ht
  rw [Finset.mem_Icc] at ht
  rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
  omega

/-- The BDH sum, bounded by small-conductor (Siegel–Walfisz) and large-conductor
(large sieve) contributions. -/
theorem bdh_main_bound {α : ℕ → ℝ} (hα : ∀ n, |α n| ≤ 1) {N : ℝ} {B : ℕ} {K : ℝ → ℝ}
    (hSW : SiegelWalfiszAt (fun n => (α n : ℂ)) N B K) {A₂ : ℝ} (hA₂ : 1 < A₂)
    (T₀ : ℕ) (hT₀ : 0 < T₀) (Sn : ℕ) :
    ∑ s ∈ Icc 1 Sn, ∑ b ∈ (range s).filter (fun b => b.Coprime s),
        ((∑ n ∈ dyadic N with n ≡ b [MOD s], α n) -
          (1 / (s.totient : ℝ)) * ∑ n ∈ dyadic N with n.Coprime s, α n) ^ 2 ≤
      (T₀ : ℝ) ^ 3 * (K A₂ * N / Real.log N ^ A₂) ^ 2 *
          ∑ u ∈ Icc 1 Sn, ((u.divisors.card : ℝ) ^ B) ^ 2 / (u.totient : ℝ) +
        bdhLSConst * ((Sn : ℝ) + ((dyadic N).card : ℝ) / T₀) * ((dyadic N).card : ℝ) *
          ∑ u ∈ Icc 1 Sn, 1 / (u.totient : ℝ) := by
  have h1 : ∀ s ∈ Icc 1 Sn, ∑ b ∈ (range s).filter (fun b => b.Coprime s),
        ((∑ n ∈ dyadic N with n ≡ b [MOD s], α n) -
          (1 / (s.totient : ℝ)) * ∑ n ∈ dyadic N with n.Coprime s, α n) ^ 2 =
      (1 / (s.totient : ℝ)) * ∑ t ∈ nonprincipalConductors s, bdhG α N t (s / t) := by
    intro s hs
    have hs0 : 0 < s := (Finset.mem_Icc.mp hs).1
    rw [bdh_parseval hs0, bdh_conductor hs0]
    rfl
  rw [Finset.sum_congr rfl h1]
  refine (bdh_reindex Sn (fun t u => bdhG α N t u) (bdhG_nonneg α N)).trans ?_
  set a : ℝ := (T₀ : ℝ) ^ 3 * (K A₂ * N / Real.log N ^ A₂) ^ 2
  set c : ℝ := bdhLSConst * ((Sn : ℝ) + ((dyadic N).card : ℝ) / T₀) * ((dyadic N).card : ℝ)
  have hper : ∀ u ∈ Icc 1 Sn, ∑ t ∈ Icc 2 (Sn / u), (1 / (t.totient : ℝ)) * bdhG α N t u ≤
      a * ((u.divisors.card : ℝ) ^ B) ^ 2 + c := by
    intro u hu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    refine (bdh_split_sum _ (fun t => mul_nonneg (by positivity) (bdhG_nonneg α N t u))
      T₀ (Sn / u)).trans (add_le_add (bdh_small_part hSW hA₂ T₀ u hu1) ?_)
    refine (bdh_large_part hα N T₀ (Sn / u) u hT₀).trans ?_
    have hQ : ((Sn / u : ℕ) : ℝ) ≤ Sn := by exact_mod_cast Nat.div_le_self Sn u
    have := bdhLSConst_pos
    have h0 : (0 : ℝ) ≤ (dyadic N).card := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) this.le) h0
  calc _ ≤ ∑ u ∈ Icc 1 Sn, (1 / (u.totient : ℝ)) * (a * ((u.divisors.card : ℝ) ^ B) ^ 2 + c) :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hper u hu) (by positivity)
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        ring

end Goldbach1745928.V7.Lichtman
