import MathlibNt.AnalyticNumberTheory.LargeSieve.ConductorChangeLevelLedger
import Goldbach1745928.V7.Lichtman.Prop52Statement

/-!
# BDH helpers: Parseval over Dirichlet characters and reduction to primitive characters

For `s ≥ 1`, `∑_{(b,s)=1} (∑_{n ≡ b} α - φ(s)⁻¹ ∑_{(n,s)=1} α)² = φ(s)⁻¹ ∑_{χ ≠ 1} |∑ α χ|²`,
and `∑_{χ ≠ 1 mod s} |∑ α χ|² = ∑_{t ∣ s, t ≥ 2} ∑_{ψ prim mod t} |∑_{(n,s/t)=1} α ψ|²`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real AnalyticNumberTheory.LargeSieve

/-- Grouping a character sum by residue classes. -/
lemma bdh_sum_zmod_star_char {s : ℕ} [NeZero s] (I : Finset ℕ) (α : ℕ → ℝ)
    (χ : DirichletCharacter ℂ s) :
    ∑ x : ZMod s, star (χ x) * ((∑ n ∈ I with n ≡ x.val [MOD s], α n : ℝ) : ℂ) =
      ∑ n ∈ I, (α n : ℂ) * star (χ n) := by
  simp_rw [Complex.ofReal_sum, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : ∀ x : ZMod s, (n ≡ x.val [MOD s]) ↔ (n : ZMod s) = x := by
    intro x
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  simp_rw [h]
  simp [mul_comm]

/-- Parseval for the residue-class discrepancies modulo `s`. -/
theorem bdh_parseval {s : ℕ} (hs : 0 < s) (I : Finset ℕ) (α : ℕ → ℝ) :
    ∑ b ∈ (range s).filter (fun b => b.Coprime s),
      ((∑ n ∈ I with n ≡ b [MOD s], α n) -
        (1 / (s.totient : ℝ)) * ∑ n ∈ I with n.Coprime s, α n) ^ 2 =
    (1 / (s.totient : ℝ)) *
      ∑ χ ∈ nonprincipalCharacters s, ‖∑ n ∈ I, (α n : ℂ) * χ n‖ ^ 2 := by
  have : NeZero s := ⟨hs.ne'⟩
  set c : ℝ := (1 / (s.totient : ℝ)) * ∑ n ∈ I with n.Coprime s, α n with hc
  set E : ZMod s → ℝ := fun x => (∑ n ∈ I with n ≡ x.val [MOD s], α n) - c with hE
  have hφ : (0 : ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs
  have hpar := charParseval_units (fun x => ((E x : ℝ) : ℂ))
  -- right side of Parseval
  have hR : (∑ x : ZMod s, (if IsUnit x then ‖((E x : ℝ) : ℂ)‖ ^ 2 else 0)) =
      ∑ b ∈ (range s).filter (fun b => b.Coprime s),
        ((∑ n ∈ I with n ≡ b [MOD s], α n) - c) ^ 2 := by
    rw [sum_zmod_eq_sum_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbs : b < s := Finset.mem_range.mp hb
    by_cases h : b.Coprime s
    · have hu : IsUnit (b : ZMod s) := (ZMod.isUnit_iff_coprime b s).mpr h
      rw [if_pos hu, if_pos h]
      simp only [hE, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        ZMod.val_natCast, Nat.mod_eq_of_lt hbs]
    · have hu : ¬ IsUnit (b : ZMod s) := fun hu => h ((ZMod.isUnit_iff_coprime b s).mp hu)
      rw [if_neg hu, if_neg h]
  -- left side
  have hsum1 : ∑ x : ZMod s, star ((1 : DirichletCharacter ℂ s) x) = (s.totient : ℂ) := by
    rw [sum_zmod_eq_sum_range, Nat.totient, Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : b.Coprime s
    · have hu : IsUnit (b : ZMod s) := (ZMod.isUnit_iff_coprime b s).mpr h
      simp [MulChar.one_apply hu, h.symm]
    · have hu : ¬ IsUnit (b : ZMod s) := fun hu => h ((ZMod.isUnit_iff_coprime b s).mp hu)
      have h' : ¬ s.Coprime b := fun h' => h h'.symm
      simp [MulChar.map_nonunit _ hu, h']
  have hL : ∀ χ : DirichletCharacter ℂ s,
      ∑ x : ZMod s, star (χ x) * ((E x : ℝ) : ℂ) =
        (∑ n ∈ I, (α n : ℂ) * star (χ n)) - (c : ℂ) * ∑ x : ZMod s, star (χ x) := by
    intro χ
    simp only [hE, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib,
      bdh_sum_zmod_star_char I α χ]
    rw [Finset.mul_sum]
    simp only [mul_comm]
  have hprin : ‖∑ x : ZMod s, star ((1 : DirichletCharacter ℂ s) x) * ((E x : ℝ) : ℂ)‖ ^ 2
      = 0 := by
    have h1 : ∑ n ∈ I, (α n : ℂ) * star ((1 : DirichletCharacter ℂ s) n) =
        ((∑ n ∈ I with n.Coprime s, α n : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : n.Coprime s
      · have hu : IsUnit (n : ZMod s) := (ZMod.isUnit_iff_coprime n s).mpr h
        simp [MulChar.one_apply hu, h]
      · have hu : ¬ IsUnit (n : ZMod s) := fun hu => h ((ZMod.isUnit_iff_coprime n s).mp hu)
        simp [MulChar.map_nonunit _ hu, h]
    rw [hL, hsum1, h1, hc]
    have hφ' : (s.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
    push_cast
    field_simp
    simp
  have hnp : ∀ χ ∈ nonprincipalCharacters s,
      ‖∑ x : ZMod s, star (χ x) * ((E x : ℝ) : ℂ)‖ ^ 2 = ‖∑ n ∈ I, (α n : ℂ) * χ n‖ ^ 2 := by
    intro χ hχ
    rw [mem_nonprincipalCharacters] at hχ
    rw [hL, ← star_sum, MulChar.sum_eq_zero_of_ne_one hχ, star_zero, mul_zero, sub_zero]
    have : ∑ n ∈ I, (α n : ℂ) * star (χ n) = star (∑ n ∈ I, (α n : ℂ) * χ n) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [this, norm_star]
  rw [sum_allCharacters_eq_principal_add_nonprincipal, hprin, zero_add,
    Finset.sum_congr rfl hnp, hR] at hpar
  rw [hpar]
  field_simp

/-- A character induced from level `t ∣ s` only sees `n` coprime to `s / t`. -/
lemma bdh_sum_changeLevel {t s : ℕ} (hts : t ∣ s) (I : Finset ℕ) (α : ℕ → ℝ)
    (ψ : DirichletCharacter ℂ t) :
    ∑ n ∈ I, (α n : ℂ) * DirichletCharacter.changeLevel hts ψ n =
      ∑ n ∈ I with n.Coprime (s / t), (α n : ℂ) * ψ n := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hst : s = t * (s / t) := (Nat.mul_div_cancel' hts).symm
  by_cases hns : n.Coprime s
  · have hn' : IsCoprime (n : ℤ) (s : ℤ) := Nat.isCoprime_iff_coprime.mpr hns
    have hc := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hts hn'
    simp only [Int.cast_natCast] at hc
    have hu : n.Coprime (s / t) := by
      rw [hst] at hns; exact (Nat.coprime_mul_iff_right.mp hns).2
    rw [hc, if_pos hu]
  · have hu : ¬ IsUnit (n : ZMod s) := fun hu => hns ((ZMod.isUnit_iff_coprime n s).mp hu)
    rw [MulChar.map_nonunit _ hu, mul_zero]
    split_ifs with hu'
    · have hnt : ¬ n.Coprime t := by
        intro hnt; apply hns; rw [hst]; exact Nat.Coprime.mul_right hnt hu'
      have hu2 : ¬ IsUnit (n : ZMod t) := fun hu => hnt ((ZMod.isUnit_iff_coprime n t).mp hu)
      rw [MulChar.map_nonunit _ hu2, mul_zero]
    · rfl

/-- Nonprincipal characters modulo `s`, grouped by their primitive inducing characters. -/
theorem bdh_conductor {s : ℕ} (hs : 0 < s) (I : Finset ℕ) (α : ℕ → ℝ) :
    ∑ χ ∈ nonprincipalCharacters s, ‖∑ n ∈ I, (α n : ℂ) * χ n‖ ^ 2 =
      ∑ t ∈ nonprincipalConductors s, ∑ ψ : PrimitiveCharacter t,
        ‖∑ n ∈ I with n.Coprime (s / t), (α n : ℂ) * ψ.1 n‖ ^ 2 := by
  rw [← sum_nonprincipal_by_conductor hs
    (fun t ψ => ‖∑ n ∈ I with n.Coprime (s / t), (α n : ℂ) * ψ.1 n‖ ^ 2)]
  refine Finset.sum_congr rfl fun χ _ => ?_
  have h := changeLevel_conductorPrimitiveCharacter χ
  have hpt : ∀ n : ℕ, χ n = DirichletCharacter.changeLevel χ.conductor_dvd_level
      (conductorPrimitiveCharacter χ).1 n := fun n => by rw [h]
  simp_rw [hpt]
  rw [bdh_sum_changeLevel χ.conductor_dvd_level I α]

end Goldbach1745928.V7.Lichtman
