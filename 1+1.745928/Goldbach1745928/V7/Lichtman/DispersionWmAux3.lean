import Goldbach1745928.V7.Lichtman.DispersionWmAux2

/-!
# `LeafWmain` helpers III: residue classes and the variance identity

For `ℓ ≥ 1`, `B = {b < ℓ : (b,ℓ) = 1}`, `S_b = Σ_{n∼N, n ≡ b (ℓ)} αₙ`, `A = Σ_{n∼N,(n,ℓ)=1} αₙ`:
* `wm_sum_S` : `Σ_b S_b = A`;
* `wm_Z_eq` : `Σ_{n₁ ≡ n₂ (ℓ), (n₁n₂,ℓ)=1} αα = Σ_b S_b²`;
* `wm_V_eq` : `Σ_b (S_b - A/φ(ℓ))² = Σ_b S_b² - A²/φ(ℓ)` (`wmV` is the BDH summand).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

def wmB (ℓ : ℕ) : Finset ℕ := (range ℓ).filter (fun b => b.Coprime ℓ)

def wmS (α : ℕ → ℝ) (N : ℝ) (ℓ b : ℕ) : ℝ := ∑ n ∈ dyadic N with n ≡ b [MOD ℓ], α n

def wmA (α : ℕ → ℝ) (N : ℝ) (ℓ : ℕ) : ℝ := ∑ n ∈ dyadic N with n.Coprime ℓ, α n

/-- The BDH summand at modulus `ℓ`. -/
def wmV (α : ℕ → ℝ) (N : ℝ) (ℓ : ℕ) : ℝ :=
  ∑ b ∈ wmB ℓ, (wmS α N ℓ b - (1 / (ℓ.totient : ℝ)) * wmA α N ℓ) ^ 2

def wmZ (α : ℕ → ℝ) (N : ℝ) (ℓ : ℕ) : ℝ :=
  ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ *
    (if n₁ ≡ n₂ [MOD ℓ] ∧ n₁.Coprime ℓ ∧ n₂.Coprime ℓ then (1 : ℝ) else 0)

theorem wmA_eq_aCop (α : ℕ → ℝ) (N : ℝ) (ℓ : ℕ) : wmA α N ℓ = aCop α N ℓ := by
  unfold wmA aCop; rw [sum_filter]

theorem wm_coprime_mod {n ℓ : ℕ} : (n % ℓ).Coprime ℓ ↔ n.Coprime ℓ := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec ℓ n, Nat.gcd_comm ℓ n]

theorem wm_indic {ℓ : ℕ} (hℓ : 0 < ℓ) (n : ℕ) (c : ℝ) :
    ∑ b ∈ wmB ℓ, (if n ≡ b [MOD ℓ] then c else 0) = if n.Coprime ℓ then c else 0 := by
  have : ∀ b ∈ wmB ℓ, (if n ≡ b [MOD ℓ] then c else 0) = if n % ℓ = b then c else 0 := by
    intro b hb
    have hb' : b < ℓ := mem_range.mp (mem_filter.mp hb).1
    have : n ≡ b [MOD ℓ] ↔ n % ℓ = b := by
      unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hb']
    simp only [this]
  rw [sum_congr rfl this, sum_ite_eq]
  congr 1
  apply propext
  unfold wmB
  rw [mem_filter, mem_range, wm_coprime_mod]
  exact ⟨fun h => h.2, fun h => ⟨Nat.mod_lt _ hℓ, h⟩⟩

theorem wm_sum_S (α : ℕ → ℝ) (N : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∑ b ∈ wmB ℓ, wmS α N ℓ b = wmA α N ℓ := by
  unfold wmS wmA
  simp_rw [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun n _ => wm_indic hℓ n (α n)

theorem wm_Z_eq (α : ℕ → ℝ) (N : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    wmZ α N ℓ = ∑ b ∈ wmB ℓ, wmS α N ℓ b ^ 2 := by
  unfold wmZ wmS
  simp_rw [sum_filter, sq, sum_mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun n₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n₂ _ => ?_
  have : ∀ b ∈ wmB ℓ, ((if n₁ ≡ b [MOD ℓ] then α n₁ else 0) *
      (if n₂ ≡ b [MOD ℓ] then α n₂ else 0)) =
      if n₁ ≡ b [MOD ℓ] then (if n₂ ≡ n₁ [MOD ℓ] then α n₁ * α n₂ else 0) else 0 := by
    intro b _
    by_cases h1 : n₁ ≡ b [MOD ℓ]
    · have : n₂ ≡ b [MOD ℓ] ↔ n₂ ≡ n₁ [MOD ℓ] :=
        ⟨fun h => h.trans h1.symm, fun h => h.trans h1⟩
      simp only [h1, if_true, this]
      split_ifs <;> ring
    · simp [h1]
  rw [sum_congr rfl this, wm_indic hℓ]
  by_cases h1 : n₁.Coprime ℓ
  · by_cases h2 : n₂ ≡ n₁ [MOD ℓ]
    · have h3 : n₂.Coprime ℓ := by
        rw [← wm_coprime_mod, h2, wm_coprime_mod]; exact h1
      rw [if_pos h1, if_pos h2, if_pos ⟨h2.symm, h1, h3⟩, mul_one]
    · have : ¬ n₁ ≡ n₂ [MOD ℓ] := fun h => h2 h.symm
      rw [if_pos h1, if_neg h2, if_neg (fun h => this h.1), mul_zero]
  · rw [if_neg h1, if_neg (fun h => h1 h.2.1), mul_zero]

theorem wm_card_B (ℓ : ℕ) : ((wmB ℓ).card : ℝ) = (ℓ.totient : ℝ) := by
  unfold wmB
  rw [Nat.totient]
  congr 2
  ext b; simp [Nat.coprime_comm]

theorem wm_V_eq (α : ℕ → ℝ) (N : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    wmV α N ℓ = wmZ α N ℓ - wmA α N ℓ ^ 2 / (ℓ.totient : ℝ) := by
  have hφ : (0 : ℝ) < ℓ.totient := by exact_mod_cast Nat.totient_pos.mpr hℓ
  unfold wmV
  rw [wm_Z_eq α N hℓ]
  set μ := (1 / (ℓ.totient : ℝ)) * wmA α N ℓ
  have : ∀ b ∈ wmB ℓ, (wmS α N ℓ b - μ) ^ 2 = wmS α N ℓ b ^ 2 - 2 * μ * wmS α N ℓ b + μ ^ 2 :=
    fun b _ => by ring
  rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, wm_sum_S α N hℓ,
    sum_const, nsmul_eq_mul, wm_card_B]
  simp only [μ]
  field_simp
  ring

theorem wm_V_nonneg (α : ℕ → ℝ) (N : ℝ) (ℓ : ℕ) : 0 ≤ wmV α N ℓ :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- `Σ_b (S_b - A/φ)² ≤ (N+1)(1 + 2N/ℓ)`. -/
theorem wm_V_le (α : ℕ → ℝ) (hα : ∀ n, |α n| ≤ 1) {N : ℝ} (hN : 0 ≤ N) {ℓ : ℕ}
    (hℓ : 0 < ℓ) : wmV α N ℓ ≤ (N + 1) * (1 + 2 * N / ℓ) := by
  have hφ : (0 : ℝ) < ℓ.totient := by exact_mod_cast Nat.totient_pos.mpr hℓ
  rw [wm_V_eq α N hℓ]
  have h0 : 0 ≤ wmA α N ℓ ^ 2 / (ℓ.totient : ℝ) := by positivity
  have hZ : wmZ α N ℓ ≤ ∑ n₁ ∈ dyadic N, (1 + 2 * N / ℓ) := by
    unfold wmZ
    refine sum_le_sum fun n₁ _ => ?_
    calc ∑ n₂ ∈ dyadic N, α n₁ * α n₂ *
          (if n₁ ≡ n₂ [MOD ℓ] ∧ n₁.Coprime ℓ ∧ n₂.Coprime ℓ then (1 : ℝ) else 0)
        ≤ ∑ n₂ ∈ dyadic N, (if n₂ ≡ n₁ [MOD ℓ] then (1 : ℝ) else 0) := by
          refine sum_le_sum fun n₂ _ => ?_
          have h12 : |α n₁ * α n₂| ≤ 1 := by
            rw [abs_mul]; nlinarith [hα n₁, hα n₂, abs_nonneg (α n₁), abs_nonneg (α n₂)]
          split_ifs with h h'
          · have := le_abs_self (α n₁ * α n₂); linarith
          · exact absurd h.1.symm h'
          · norm_num
          · norm_num
      _ ≤ 1 + 2 * N / ℓ := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          exact wm_card_dyadic_modEq_le hN n₁ hℓ
  rw [sum_const, nsmul_eq_mul] at hZ
  have hc := card_dyadic_le hN
  have : 0 ≤ 1 + 2 * N / ℓ := by positivity
  nlinarith

end

end Goldbach1745928.V7.Lichtman
