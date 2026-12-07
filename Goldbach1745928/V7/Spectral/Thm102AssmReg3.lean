import Goldbach1745928.V7.Spectral.Thm102AssmReg2

/-!
# Thm 10.2 assembly, regular leaf: `rsSum` bounds and the final numeric inequality (owner: yuju)
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral
namespace Thm102S

lemma rsSum_nonneg {R S : ℝ} {f : ℕ → ℕ → ℝ} (hf : ∀ r ∈ dyadic R, ∀ s ∈ dyadic S, 0 ≤ f r s) :
    0 ≤ rsSum R S f := by
  unfold rsSum
  exact Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun s hs =>
    hf r hr s (Finset.mem_filter.mp hs).1

lemma rsSum_le_mul {R S c : ℝ} {f g : ℕ → ℕ → ℝ}
    (hf : ∀ r ∈ dyadic R, ∀ s ∈ dyadic S, f r s ≤ c * g r s) :
    rsSum R S f ≤ c * rsSum R S g := by
  unfold rsSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun s hs => hf r hr s (Finset.mem_filter.mp hs).1

lemma rsSum_le_const {R S B : ℝ} (hR : 1 / 2 ≤ R) (hS : 1 / 2 ≤ S) (hB : 0 ≤ B)
    {f : ℕ → ℕ → ℝ} (hf : ∀ r ∈ dyadic R, ∀ s ∈ dyadic S, f r s ≤ B) :
    rsSum R S f ≤ 9 * (R * S) * B := by
  unfold rsSum
  calc ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s), f r s
      ≤ ∑ r ∈ dyadic R, ∑ s ∈ dyadic S, B := by
        refine Finset.sum_le_sum fun r hr => ?_
        calc _ ≤ ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s), B :=
              Finset.sum_le_sum fun s hs => hf r hr s (Finset.mem_filter.mp hs).1
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => hB)
    _ = (dyadic R).card * (dyadic S).card * B := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (3 * R) * (3 * S) * B := by
        gcongr
        · exact card_dyadic_le3 hR
        · exact card_dyadic_le3 hS
    _ = _ := by ring

/-- Pointwise majorant of `regBd` on the dyadic box, uniform in `(r, s)`, and its sign. -/
lemma regBd_rs_le {a : ℤ} {C M N R S : ℝ} (ha : a ≠ 0) (hC : 0 < C) (hM : 0 < M) (hN : 0 < N)
    (hR : 0 < R) (hS : 0 < S) {Cb Cε e M' ℓ' : ℝ} (hCb : 0 ≤ Cb) (hCε : 0 ≤ Cε) (hℓ' : 0 ≤ ℓ')
    (hM' : 0 ≤ M') (ℓ : ℕ) {r s : ℕ} (hr : r ∈ dyadic R) (hs : s ∈ dyadic S) :
    0 ≤ regBd Cb (Z0 a C M N r s * 2 ^ ℓ) Cε (1 / ((r * s : ℕ) : ℝ)) e M' ℓ' ∧
    regBd Cb (Z0 a C M N r s * 2 ^ ℓ) Cε (1 / ((r * s : ℕ) : ℝ)) e M' ℓ' ≤
      64 * Cb * (3 + |Real.log (Zh a C M N R S ℓ)|) *
        ((R * S * (1 + Zh a C M N R S ℓ) ^ 2 + 3 * M' ^ (1 + e)) /
          (R * S * (1 + Zh a C M N R S ℓ))) * (Cε * ℓ') := by
  obtain ⟨r1, r2⟩ := mem_dyadic_bounds hR.le hr
  obtain ⟨s1, s2⟩ := mem_dyadic_bounds hS.le hs
  have hZh := Zh_nonneg a hC hM.le hN.le hR hS ℓ
  obtain ⟨z1, z2⟩ := Z_bounds hR hS hZh r1 r2 s1 s2
  have hr0 : (0 : ℝ) < r := by linarith
  have hs0 : (0 : ℝ) < s := by linarith
  have ha0 : 0 < |(a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ha)
  have hZ : 0 < Z0 a C M N r s * 2 ^ ℓ := by
    unfold Z0 Pk
    have : 0 < M * N / 2 := by positivity
    positivity
  have hμ0 : (0 : ℝ) ≤ 1 / ((r * s : ℕ) : ℝ) := by positivity
  have hμ : 1 / ((r * s : ℕ) : ℝ) ≤ 1 / (R * S) := by
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul r1.le s1.le hS.le hr0.le)
  refine ⟨?_, regBd_le hCb hCε hℓ' hM' hZ z1 z2 (by positivity) hμ0 hμ⟩
  unfold regBd
  have h1 : 0 ≤ 1 + |Real.log (Z0 a C M N r s * 2 ^ ℓ)| := by positivity
  have h2 : 0 ≤ 1 + Z0 a C M N r s * 2 ^ ℓ +
      1 / ((r * s : ℕ) : ℝ) * M' ^ (1 + e) / (1 + Z0 a C M N r s * 2 ^ ℓ) := by
    have := div_nonneg (mul_nonneg hμ0 (Real.rpow_nonneg hM' (1 + e)))
      (by linarith : (0 : ℝ) ≤ 1 + Z0 a C M N r s * 2 ^ ℓ)
    linarith
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) h1) h2) (mul_nonneg hCε hℓ')

lemma rpow_mul_nat_eq {Y e : ℝ} (hY : 0 ≤ Y) (k : ℕ) : Y ^ ((k : ℝ) * e) = (Y ^ e) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hY, mul_comm]

/-- Product of the two uniform majorants `≤ K Y^{10e} M/(S(1+W)) (N/n''+RS+A)(M+RS+A) T`. -/
lemma reg_rs_final {Cb Cε e Y R S Z M N' Nn T Lg A W : ℝ}
    (he : 0 < e) (hY1 : 1 ≤ Y) (hR : 0 < R) (hSp : 0 < S) (hZ0 : 0 ≤ Z) (hM : 0 ≤ M) (hN' : 0 ≤ N')
    (hT : 0 ≤ T) (hLg0 : 0 ≤ Lg) (hLg : Lg ≤ (163 + 1 / e) * Y ^ (3 * e))
    (hU : R * S * (1 + Z) ^ 2 ≤ 160 * (R * S + A)) (hInv : 1 / (1 + Z) ^ 2 ≤ 1 / (1 + W))
    (hMY : M ≤ Y * Y) (hNY : N' ≤ Y) (hA : 0 ≤ A) (hW : 0 ≤ W) (hNn : N' ≤ Nn) :
    2 * R * (9 * (R * S) * (64 * Cb * Lg * ((R * S * (1 + Z) ^ 2 + 3 * M ^ (1 + e)) /
      (R * S * (1 + Z))) * (Cε * (3 * M)))) *
      (64 * Cb * Lg * ((R * S * (1 + Z) ^ 2 + 3 * N' ^ (1 + e)) / (R * S * (1 + Z))) * Cε * T) ≤
    54 * (64 * Cb * Cε) ^ 2 * (163 + 1 / e) ^ 2 * 160 ^ 2 * Y ^ (10 * e) *
      (M / (S * (1 + W))) * ((Nn + R * S + A) * (M + R * S + A) * T) := by
  have hY0 : 0 < Y := by linarith
  have hu1 : 1 ≤ Y ^ e := Real.one_le_rpow hY1 he.le
  have h3 : Y ^ (3 * e) = (Y ^ e) ^ 3 := by exact_mod_cast rpow_mul_nat_eq hY0.le 3
  have h10 : Y ^ (10 * e) = (Y ^ e) ^ 10 := by exact_mod_cast rpow_mul_nat_eq hY0.le 10
  rw [h3] at hLg
  rw [h10]
  set u := Y ^ e
  have hRS : 0 < R * S := by positivity
  have hZ1 : (0 : ℝ) < 1 + Z := by linarith
  have hMe : M ^ (1 + e) = M * M ^ e := Real.rpow_one_add' hM (by linarith)
  have hMe' : M ^ e ≤ u * u :=
    (Real.rpow_le_rpow hM hMY he.le).trans_eq (Real.mul_rpow hY0.le hY0.le)
  have hNe : N' ^ (1 + e) = N' * N' ^ e := Real.rpow_one_add' hN' (by linarith)
  have hNe' : N' ^ e ≤ u := Real.rpow_le_rpow hN' hNY he.le
  have huu : 1 ≤ u * u := by nlinarith
  have hU1 : R * S * (1 + Z) ^ 2 + 3 * M ^ (1 + e) ≤ 160 * (u * u) * (M + R * S + A) := by
    rw [hMe]
    have a1 := mul_le_mul_of_nonneg_left hMe' hM
    have a2 := mul_le_mul_of_nonneg_right huu (by positivity : 0 ≤ R * S + A)
    have a3 : 0 ≤ u * u * M := by positivity
    nlinarith
  have hU2 : R * S * (1 + Z) ^ 2 + 3 * N' ^ (1 + e) ≤ 160 * u * (Nn + R * S + A) := by
    rw [hNe]
    have a1 := mul_le_mul hNn hNe' (Real.rpow_nonneg hN' e) (by linarith)
    have a2 := mul_le_mul_of_nonneg_right hu1 (by positivity : 0 ≤ R * S + A)
    have a3 : 0 ≤ u * Nn := by nlinarith
    nlinarith
  have hU1' : 0 ≤ R * S * (1 + Z) ^ 2 + 3 * M ^ (1 + e) := by positivity
  have hU2' : 0 ≤ R * S * (1 + Z) ^ 2 + 3 * N' ^ (1 + e) := by positivity
  calc _ = 54 * (64 * Cb * Cε) ^ 2 * Lg ^ 2 * M * (R * S * (1 + Z) ^ 2 + 3 * M ^ (1 + e)) *
        (R * S * (1 + Z) ^ 2 + 3 * N' ^ (1 + e)) * T * (1 / (1 + Z) ^ 2) / S := by
        field_simp
        ring
    _ ≤ 54 * (64 * Cb * Cε) ^ 2 * ((163 + 1 / e) * u ^ 3) ^ 2 * M *
        (160 * (u * u) * (M + R * S + A)) * (160 * u * (Nn + R * S + A)) * T *
        (1 / (1 + W)) / S := by
        have hNn0 : 0 ≤ Nn := hN'.trans hNn
        gcongr
    _ = 54 * (64 * Cb * Cε) ^ 2 * (163 + 1 / e) ^ 2 * 160 ^ 2 * u ^ 9 *
        (M / (S * (1 + W))) * ((Nn + R * S + A) * (M + R * S + A) * T) := by
        field_simp
    _ ≤ _ := by
        have hNn0 : 0 ≤ Nn := hN'.trans hNn
        gcongr
        norm_num

end Thm102S
end Goldbach1745928.V7.Spectral
