import Goldbach1745928.V7.Lichtman.DispersionWbadH1

/-!
# `LeafWbad`, step 2: counting `n₂` for fixed `ℓ, m, n₁`

* `wbH_card_A` : `#{n ∼ N : ℓ ∣ mn - a ≠ 0} ≤ N/ℓ + 1`;
* `wbH_card_bad` : `#{n₂ ∼ N : wbA₂, wbBad} ≤ (ω(X₁) + ω(n₁)) (N/(ℓz) + 1) + 2w/ℓ + 1`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem wbH_dyadic_bounds {N : ℝ} (hN : 0 ≤ N) {n : ℕ} (hn : n ∈ dyadic N) :
    N ≤ (n : ℝ) ∧ (n : ℝ) ≤ N + N := by
  have := (mem_dyadic hN).mp hn
  constructor <;> linarith [this.1, this.2]

theorem wbH_card_A {N : ℝ} (hN : 0 ≤ N) {a : ℤ} {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) :
    (((dyadic N).filter (fun n => wbA a ℓ m n)).card : ℝ) ≤ N / ℓ + 1 := by
  apply wb_card_le_of_pairwise _ hℓ N N hN
  · intro n hn; exact wbH_dyadic_bounds hN (mem_filter.mp hn).1
  · intro n hn n' hn'
    have h1 := (mem_filter.mp hn).2; have h2 := (mem_filter.mp hn').2
    exact wb_dvd_sub_of_dvd h1.2.2 h1.1 h2.1

theorem wbH_card_Sa {N : ℝ} (hN : 0 ≤ N) {z : ℝ} (hz : 0 < z) {a : ℤ} {ℓ m p : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓa : ℓ.Coprime a.natAbs) :
    (((dyadic N).filter (fun n => z < p ∧ p.Coprime a.natAbs ∧
        ((ℓ * p : ℕ) : ℤ) ∣ wbX a m n)).card : ℝ) ≤ N / (ℓ * z) + 1 := by
  by_cases hp : z < p ∧ p.Coprime a.natAbs
  · have hp1 : 1 ≤ p := by
      have : (0 : ℝ) < p := hz.trans hp.1
      exact_mod_cast this
    have hd : 1 ≤ ℓ * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hc := wb_card_le_of_pairwise ((dyadic N).filter (fun n => z < p ∧ p.Coprime a.natAbs ∧
        ((ℓ * p : ℕ) : ℤ) ∣ wbX a m n)) hd N N hN
      (fun n hn => wbH_dyadic_bounds hN (mem_filter.mp hn).1)
      (fun n hn n' hn' => wb_dvd_sub_of_dvd (Nat.Coprime.mul_left hℓa hp.2)
        (mem_filter.mp hn).2.2.2 (mem_filter.mp hn').2.2.2)
    refine hc.trans ?_
    have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    push_cast
    gcongr
    exact hp.1.le
  · rw [filter_false_of_mem (fun n _ h => hp ⟨h.1, h.2.1⟩)]
    simp only [card_empty, Nat.cast_zero]
    have : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    positivity

theorem wbH_card_Sb {N : ℝ} (hN : 0 ≤ N) {z : ℝ} (hz : 0 < z) {a : ℤ} {ℓ m p : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓa : ℓ.Coprime a.natAbs) :
    (((dyadic N).filter (fun n => z < p ∧ p.Prime ∧ p ∣ n ∧ ¬ p ∣ ℓ ∧
        (ℓ : ℤ) ∣ wbX a m n)).card : ℝ) ≤ N / (ℓ * z) + 1 := by
  by_cases hp : z < p ∧ p.Prime ∧ ¬ p ∣ ℓ
  · have hd : 1 ≤ ℓ * p := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) hp.2.1.ne_zero)
    have hcop : IsCoprime (ℓ : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr
      ((Nat.Prime.coprime_iff_not_dvd hp.2.1).mpr hp.2.2).symm
    have hc := wb_card_le_of_pairwise ((dyadic N).filter (fun n => z < p ∧ p.Prime ∧ p ∣ n ∧
        ¬ p ∣ ℓ ∧ (ℓ : ℤ) ∣ wbX a m n)) hd N N hN
      (fun n hn => wbH_dyadic_bounds hN (mem_filter.mp hn).1)
      (fun n hn n' hn' => by
        have h1 := (mem_filter.mp hn).2; have h2 := (mem_filter.mp hn').2
        have hl := wb_dvd_sub_of_dvd hℓa h1.2.2.2.2 h2.2.2.2.2
        have hpd : (p : ℤ) ∣ (n : ℤ) - n' := dvd_sub (Int.natCast_dvd_natCast.mpr h1.2.2.1)
          (Int.natCast_dvd_natCast.mpr h2.2.2.1)
        push_cast
        exact hcop.mul_dvd hl hpd)
    refine hc.trans ?_
    have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    push_cast
    gcongr
    exact hp.1.le
  · rw [filter_false_of_mem (fun n _ h => hp ⟨h.1, h.2.1, h.2.2.2.1⟩)]
    simp only [card_empty, Nat.cast_zero]
    have : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    positivity

theorem wbH_card_Sc {N : ℝ} (_hN : 0 ≤ N) {w : ℝ} (hw : 0 ≤ w) {a : ℤ} {ℓ m n₁ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓa : ℓ.Coprime a.natAbs) :
    (((dyadic N).filter (fun (n : ℕ) => |(n₁ : ℝ) - n| < w ∧
        (ℓ : ℤ) ∣ wbX a m n)).card : ℝ) ≤ 2 * w / ℓ + 1 := by
  have hc := wb_card_le_of_pairwise ((dyadic N).filter (fun (n : ℕ) => |(n₁ : ℝ) - n| < w ∧
        (ℓ : ℤ) ∣ wbX a m n)) hℓ ((n₁ : ℝ) - w) (2 * w) (by linarith)
      (fun n hn => by
        have := (abs_lt.mp (mem_filter.mp hn).2.1)
        constructor <;> linarith [this.1, this.2])
      (fun n hn n' hn' => wb_dvd_sub_of_dvd hℓa (mem_filter.mp hn).2.2 (mem_filter.mp hn').2.2)
  exact hc

theorem wbH_card_bad {N : ℝ} (hN : 0 ≤ N) {z : ℝ} (hz : 0 < z) (Cl x : ℝ)
    (hw : 0 ≤ N / Real.log x ^ Cl) {a : ℤ} {ℓ m n₁ : ℕ} (hℓ : 1 ≤ ℓ)
    (hA : wbA a ℓ m n₁) (hn₁ : n₁ ≠ 0) :
    (((dyadic N).filter (fun n₂ => wbA a ℓ m n₂ ∧ wbBad z N Cl x a ℓ m n₁ n₂)).card : ℝ) ≤
      (((wbX a m n₁).natAbs.primeFactors.card : ℝ) + (n₁.primeFactors.card : ℝ)) *
        (N / (ℓ * z) + 1) + (2 * (N / Real.log x ^ Cl) / ℓ + 1) := by
  set P₁ := (wbX a m n₁).natAbs.primeFactors
  set P₂ := n₁.primeFactors
  set Sa : ℕ → Finset ℕ := fun p => (dyadic N).filter (fun n => z < p ∧ p.Coprime a.natAbs ∧
        ((ℓ * p : ℕ) : ℤ) ∣ wbX a m n)
  set Sb : ℕ → Finset ℕ := fun p => (dyadic N).filter (fun n => z < p ∧ p.Prime ∧ p ∣ n ∧
        ¬ p ∣ ℓ ∧ (ℓ : ℤ) ∣ wbX a m n)
  set Sc := (dyadic N).filter (fun (n : ℕ) => |(n₁ : ℝ) - n| < N / Real.log x ^ Cl ∧
        (ℓ : ℤ) ∣ wbX a m n)
  have hsub : (dyadic N).filter (fun n₂ => wbA a ℓ m n₂ ∧ wbBad z N Cl x a ℓ m n₁ n₂) ⊆
      (P₁.biUnion Sa ∪ P₂.biUnion Sb) ∪ Sc := by
    intro n hn
    obtain ⟨hnd, hA₂, hb⟩ := mem_filter.mp hn
    rcases hb with ⟨p, hp, hzp, hpa, hp1, hp2⟩ | ⟨p, hp, hzp, h1, h2, hpl, hl⟩ | ⟨hc, hl⟩
    · refine mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨p, ?_, ?_⟩))
      · exact Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hp1,
          Int.natAbs_ne_zero.mpr hA.2.1⟩
      · exact mem_filter.mpr ⟨hnd, hzp, hpa, hp2⟩
    · refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨p, ?_, ?_⟩))
      · exact Nat.mem_primeFactors.mpr ⟨hp, h1, hn₁⟩
      · exact mem_filter.mpr ⟨hnd, hzp, hp, h2, hpl, hl⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨hnd, hc, hl⟩)
  have hℓa := hA.2.2
  have ha : ∀ p, ((Sa p).card : ℝ) ≤ N / (ℓ * z) + 1 := fun p => wbH_card_Sa hN hz hℓ hℓa
  have hb : ∀ p, ((Sb p).card : ℝ) ≤ N / (ℓ * z) + 1 := fun p => wbH_card_Sb hN hz hℓ hℓa
  have hc : (Sc.card : ℝ) ≤ 2 * (N / Real.log x ^ Cl) / ℓ + 1 := wbH_card_Sc hN hw hℓ hℓa
  have hA' : ((P₁.biUnion Sa).card : ℝ) ≤ P₁.card * (N / (ℓ * z) + 1) := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    push_cast
    calc _ ≤ ∑ p ∈ P₁, (N / (ℓ * z) + 1) := sum_le_sum fun p _ => ha p
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hB' : ((P₂.biUnion Sb).card : ℝ) ≤ P₂.card * (N / (ℓ * z) + 1) := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    push_cast
    calc _ ≤ ∑ p ∈ P₂, (N / (ℓ * z) + 1) := sum_le_sum fun p _ => hb p
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have h1 := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)
  have h2 := Nat.cast_le (α := ℝ) |>.mpr (card_union_le (P₁.biUnion Sa ∪ P₂.biUnion Sb) Sc)
  have h3 := Nat.cast_le (α := ℝ) |>.mpr (card_union_le (P₁.biUnion Sa) (P₂.biUnion Sb))
  push_cast at h1 h2 h3
  nlinarith

-- PLACEHOLDER_H2
end

end Goldbach1745928.V7.Lichtman
