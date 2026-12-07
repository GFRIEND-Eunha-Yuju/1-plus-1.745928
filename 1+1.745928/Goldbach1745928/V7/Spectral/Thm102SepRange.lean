import Goldbach1745928.V7.Spectral.Thm102Sep

/-!
# Spectral layer, Theorem 10.2: ranges of `x`, `c`, `ξ` in the separation step (owner: yuju)

`x = P√(mn)/c` with `P = Pk a r s` (`x_eq`).  For `m ∼ M`, `n ∈ (N/2, N]`:
* `c ∈ (C, 2C]` ⇒ `2Z₀ ≤ x ≤ 8Z₀` (`x_range`);
* `χ(x/(Z₀2^ℓ)) ≠ 0`, `ℓ < 3` ⇒ `C/4 ≤ c ≤ 8C` (`c_range`), and then for `s ∼ S`,
  `Ξ/16 ≤ m/(sc) ≤ 8Ξ`, `Ξ = M/(SC)` (`xi_range`).
-/

noncomputable section

open Complex

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

lemma mem_dyadic_real {X : ℝ} (hX : 0 ≤ X) {m : ℕ} (h : m ∈ dyadic X) :
    X < m ∧ (m : ℝ) ≤ 2 * X := by
  simp only [dyadic, Finset.mem_Ioc] at h
  exact ⟨(Nat.floor_lt hX).mp h.1, (Nat.le_floor_iff (by linarith)).mp h.2⟩

lemma x_eq (a : ℤ) (c m n r s : ℕ) :
    4 * Real.pi * Real.sqrt (|(a : ℝ)| * m * n) / (c * s * Real.sqrt r) =
      Pk a r s * Real.sqrt ((m : ℝ) * n) / c := by
  unfold Pk
  rw [mul_assoc (|(a : ℝ)|), Real.sqrt_mul (abs_nonneg _)]
  rcases Nat.eq_zero_or_pos c with h | h
  · subst h; simp
  have : (c : ℝ) ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos s with h' | h'
  · subst h'; simp
  rcases Nat.eq_zero_or_pos r with h'' | h''
  · subst h''; simp
  have : (s : ℝ) ≠ 0 := by positivity
  have : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast h'')).ne'
  field_simp

lemma sqrt_mn_range {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) {m n : ℕ} (hm : m ∈ dyadic M)
    (hn : n ∈ dyadic (N / 2)) :
    Real.sqrt (M * N / 2) ≤ Real.sqrt ((m : ℝ) * n) ∧
      Real.sqrt ((m : ℝ) * n) ≤ 2 * Real.sqrt (M * N / 2) := by
  obtain ⟨m1, m2⟩ := mem_dyadic_real hM hm
  obtain ⟨n1, n2⟩ := mem_dyadic_real (by linarith) hn
  constructor
  · apply Real.sqrt_le_sqrt
    have := mul_le_mul m1.le n1.le (by linarith) (by linarith)
    linarith
  · rw [show 2 * Real.sqrt (M * N / 2) = Real.sqrt (4 * (M * N / 2)) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    have := mul_le_mul m2 n2 (by positivity) (by linarith)
    linarith

theorem x_range (a : ℤ) (ha : a ≠ 0) {C M N : ℝ} (hC : 0 < C) (hM : 0 ≤ M) (hN : 0 ≤ N)
    {c m n r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hc1 : C < c) (hc2 : (c : ℝ) ≤ 2 * C)
    (hm : m ∈ dyadic M) (hn : n ∈ dyadic (N / 2)) :
    2 * Z0 a C M N r s ≤ Pk a r s * Real.sqrt ((m : ℝ) * n) / c ∧
      Pk a r s * Real.sqrt ((m : ℝ) * n) / c ≤ Z0 a C M N r s * 2 ^ 3 := by
  obtain ⟨t1, t2⟩ := sqrt_mn_range hM hN hm hn
  have hP : 0 < Pk a r s := by
    unfold Pk
    have : 0 < |(a : ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
    have : (0 : ℝ) < r := by exact_mod_cast hr
    have : (0 : ℝ) < s := by exact_mod_cast hs
    positivity
  have hc0 : (0 : ℝ) < c := by linarith
  have hT := Real.sqrt_nonneg (M * N / 2)
  unfold Z0
  constructor
  · rw [le_div_iff₀ hc0]
    have : Pk a r s * Real.sqrt (M * N / 2) * c ≤ Pk a r s * Real.sqrt (M * N / 2) * (2 * C) :=
      mul_le_mul_of_nonneg_left hc2 (by positivity)
    have h2 := mul_le_mul_of_nonneg_left t1 hP.le
    field_simp
    nlinarith
  · rw [div_le_iff₀ hc0]
    have h2 := mul_le_mul_of_nonneg_left t2 hP.le
    have : Pk a r s * Real.sqrt (M * N / 2) * C ≤ Pk a r s * Real.sqrt (M * N / 2) * c :=
      mul_le_mul_of_nonneg_left hc1.le (by positivity)
    field_simp
    nlinarith

theorem c_range (a : ℤ) (ha : a ≠ 0) {C M N : ℝ} (hC : 0 < C) (hM : 0 < M) (hN : 0 < N)
    {c m n r s ℓ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) (hℓ : ℓ < 3)
    (hm : m ∈ dyadic M) (hn : n ∈ dyadic (N / 2))
    (hχ : chiP (Pk a r s * Real.sqrt ((m : ℝ) * n) / c / (Z0 a C M N r s * 2 ^ ℓ)) ≠ 0) :
    C / 4 ≤ c ∧ (c : ℝ) ≤ 8 * C := by
  obtain ⟨t1, t2⟩ := sqrt_mn_range hM.le hN.le hm hn
  have hP : 0 < Pk a r s := by
    unfold Pk
    have : 0 < |(a : ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
    have : (0 : ℝ) < r := by exact_mod_cast hr
    have : (0 : ℝ) < s := by exact_mod_cast hs
    positivity
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hT : 0 < Real.sqrt (M * N / 2) := Real.sqrt_pos.mpr (by positivity)
  have hZ : 0 < Z0 a C M N r s := by unfold Z0; positivity
  have h2l : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  have h2u : (2 : ℝ) ^ ℓ ≤ 4 := by
    have : (2 : ℝ) ^ ℓ ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  set x := Pk a r s * Real.sqrt ((m : ℝ) * n) / c with hx
  have hlo : ¬ x / (Z0 a C M N r s * 2 ^ ℓ) ≤ 1 := fun h => hχ (chiP_of_le h)
  have hhi : ¬ 4 ≤ x / (Z0 a C M N r s * 2 ^ ℓ) := fun h => hχ (chiP_of_ge h)
  push Not at hlo hhi
  rw [lt_div_iff₀ (by positivity), one_mul] at hlo
  rw [div_lt_iff₀ (by positivity)] at hhi
  have xl : Z0 a C M N r s ≤ x := by nlinarith
  have xu : x ≤ 16 * Z0 a C M N r s := by nlinarith
  unfold Z0 at xl xu
  rw [hx] at xl xu
  rw [le_div_iff₀ hc0] at xl
  rw [div_le_iff₀ hc0] at xu
  constructor
  · -- `P T c/(4C)·... ≤`: from xu, P T ≤ P √mn ≤ 16 P T c/(4C)
    have h1 := mul_le_mul_of_nonneg_left t1 hP.le
    have : Pk a r s * Real.sqrt (M * N / 2) ≤ 4 * Pk a r s * Real.sqrt (M * N / 2) * c / C := by
      field_simp at xu ⊢; nlinarith
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
    have hPT : 0 < Pk a r s * Real.sqrt (M * N / 2) := by positivity
    rw [le_div_iff₀ hC] at this
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_left t2 hP.le
    have hPT : 0 < Pk a r s * Real.sqrt (M * N / 2) := by positivity
    field_simp at xl
    nlinarith

theorem xi_range {C M S : ℝ} (hC : 0 < C) (hM : 0 ≤ M) (hS : 0 < S) {c m s : ℕ}
    (hc1 : C / 4 ≤ c) (hc2 : (c : ℝ) ≤ 8 * C) (hm : m ∈ dyadic M) (hs : s ∈ dyadic S) :
    M / (S * C) / 16 ≤ (m : ℝ) / ((s : ℝ) * c) ∧ (m : ℝ) / ((s : ℝ) * c) ≤ 8 * (M / (S * C)) := by
  obtain ⟨m1, m2⟩ := mem_dyadic_real hM hm
  obtain ⟨s1, s2⟩ := mem_dyadic_real hS.le hs
  have hs0 : (0 : ℝ) < s := lt_trans hS s1
  have hc0 : (0 : ℝ) < c := by linarith
  have hSC : 0 < S * C := by positivity
  constructor
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (s : ℝ) * c ≤ 2 * S * (8 * C) := by
      have := mul_le_mul s2 hc2 hc0.le (by linarith); linarith
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have : S * C / 4 ≤ (s : ℝ) * c := by
      have := mul_le_mul s1.le hc1 (by positivity) hs0.le; linarith
    have h8 : 8 * (M / (S * C)) * (s * c) ≥ 8 * (M / (S * C)) * (S * C / 4) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    have : 8 * (M / (S * C)) * (S * C / 4) = 2 * M := by field_simp; ring
    linarith

end Thm102S

end Goldbach1745928.V7.Spectral
