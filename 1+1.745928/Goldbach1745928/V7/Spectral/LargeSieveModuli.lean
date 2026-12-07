import Goldbach1745928.V7.Spectral.LargeSieveSepB2

/-!
# Moduli at Lichtman's cusps: integrality, `∑ γ⁻²`, trivial Kloosterman bound (owner: spec1)
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral

lemma lichtmanCusp_mu {q : ℕ} {σ : SL2R} {μ : ℝ} (h : LichtmanCusp q σ μ) : μ = 1 / (q : ℝ) := by
  cases h with
  | infty q hq => rfl
  | invS r s hr hs hrs => push_cast; rfl

/-- Every modulus is `q z` with `z ≥ 1` a natural number. -/
theorem modulus_eq_mul {q : ℕ} {σ : SL2R} (hll : LowerLeftDvd q σ) {γ : ℝ}
    (hγ : γ ∈ modulusSet q σ σ) : ∃ z : ℕ, 1 ≤ z ∧ γ = q * z := by
  obtain ⟨hγ0, h, hh, he⟩ := hγ
  obtain ⟨z, hz⟩ := hll h hh
  rw [he] at hz
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hz0 : 0 < z := by
    by_contra hc
    push Not at hc
    have : (z : ℝ) ≤ 0 := by exact_mod_cast hc
    nlinarith
  refine ⟨z.toNat, by omega, ?_⟩
  rw [hz]
  congr 1
  have : ((z.toNat : ℤ) : ℝ) = (z : ℝ) := by rw [Int.toNat_of_nonneg hz0.le]
  rw [← this]; rfl

/-- `∑_γ γ⁻²` over the moduli converges. -/
theorem summable_modulus_inv_sq {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hll : LowerLeftDvd q σ) :
    Summable (fun γ : modulusSet q σ σ => (1 : ℝ) / (γ : ℝ) ^ 2) := by
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set f : modulusSet q σ σ → ℕ := fun γ => ⌊(γ : ℝ) / q⌋₊
  have hf : ∀ γ : modulusSet q σ σ, (γ : ℝ) = q * f γ := by
    intro γ
    obtain ⟨z, -, hz⟩ := modulus_eq_mul hll γ.2
    simp only [f, hz]
    rw [mul_div_cancel_left₀ _ (by positivity : (q : ℝ) ≠ 0), Nat.floor_natCast]
  have hf1 : ∀ γ : modulusSet q σ σ, 1 ≤ f γ := by
    intro γ
    obtain ⟨z, hz1, hz⟩ := modulus_eq_mul hll γ.2
    simp only [f, hz]
    rw [mul_div_cancel_left₀ _ (by positivity : (q : ℝ) ≠ 0), Nat.floor_natCast]
    exact hz1
  have hinj : Function.Injective f := by
    intro γ γ' h
    apply Subtype.ext
    rw [hf γ, hf γ', h]
  have hs : Summable (fun z : ℕ => (1 : ℝ) / (z : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun γ => by positivity) (fun γ => ?_) (hs.comp_injective hinj)
  simp only [Function.comp]
  rw [hf γ]
  have h1 : (1 : ℝ) ≤ f γ := by exact_mod_cast hf1 γ
  apply one_div_le_one_div_of_le (by positivity)
  rw [mul_pow]
  have : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have h2 : (0 : ℝ) ≤ (f γ : ℝ) ^ 2 := by positivity
  nlinarith

/-- Trivial bound `|S(m,n;γ)| ≤ γ + 1`. -/
theorem norm_kloostermanSum_le_succ {q : ℕ} {σ : SL2R} (hσ : IsScalingMatrix q σ)
    (hdi : DiagInt q σ) (m n : ℤ) {γ : ℝ} (hγ : 0 < γ) :
    ‖kloostermanSum q σ σ m n γ‖ ≤ γ + 1 := by
  rw [kloostermanSum_eq_sum hdi]
  refine (norm_sum_le _ _).trans ?_
  simp only [Kl.norm_eAdd, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmaps : ∀ p ∈ repsFin hdi γ, ⌊p.2⌋ ∈ Finset.Ico (0 : ℤ) ⌈γ⌉ := by
    intro p hp
    have hp' : p ∈ doubleCosetReps q σ σ γ := (Set.Finite.mem_toFinset _).mp hp
    obtain ⟨-, -, -, hd0, hdγ, -⟩ := exists_of_mem_reps hp'
    rw [Finset.mem_Ico]
    exact ⟨Int.floor_nonneg.mpr hd0, Int.floor_lt.mpr (hdγ.trans_le (Int.le_ceil γ))⟩
  have hinj : Set.InjOn (fun p : ℝ × ℝ => ⌊p.2⌋) (repsFin hdi γ : Set (ℝ × ℝ)) := by
    intro p hp p' hp' h
    have hp1 : p ∈ doubleCosetReps q σ σ γ := (Set.Finite.mem_toFinset _).mp hp
    have hp2 : p' ∈ doubleCosetReps q σ σ γ := (Set.Finite.mem_toFinset _).mp hp'
    have hint : ∀ x ∈ doubleCosetReps q σ σ γ, ∃ z : ℤ, x.2 = z := by
      intro x hx
      obtain ⟨-, -, -, -, -, g, hg, -, -, e11⟩ := exists_of_mem_reps hx
      obtain ⟨-, ⟨z, hz⟩⟩ := hdi g hg
      exact ⟨z, by rw [← e11, hz]⟩
    obtain ⟨z, hz⟩ := hint p hp1
    obtain ⟨z', hz'⟩ := hint p' hp2
    simp only [hz, hz', Int.floor_intCast] at h
    have h2 : p.2 = p'.2 := by rw [hz, hz', h]
    have := (reps_sep_right hσ hp1 hp2 0).2 (by rw [h2]; push_cast; ring)
    exact this.2.1
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Ico, sub_zero] at hcard
  have hc : ((repsFin hdi γ).card : ℝ) ≤ (⌈γ⌉.toNat : ℝ) := by exact_mod_cast hcard
  have hc2 : (⌈γ⌉.toNat : ℝ) ≤ γ + 1 := by
    have h0 : 0 ≤ ⌈γ⌉ := Int.ceil_nonneg hγ.le
    have : ((⌈γ⌉.toNat : ℤ) : ℝ) = (⌈γ⌉ : ℝ) := by rw [Int.toNat_of_nonneg h0]
    rw [show ((⌈γ⌉.toNat : ℕ) : ℝ) = ((⌈γ⌉.toNat : ℤ) : ℝ) by rfl, this]
    exact (Int.ceil_lt_add_one γ).le
  linarith

end Goldbach1745928.V7.Spectral
