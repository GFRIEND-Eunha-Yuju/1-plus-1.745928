import Goldbach1745928.V7.Lichtman.DispersionL46Aux

/-!
# Lemma 4.6, step 7: the bound for one Fouvry cell

`‖E₃|_𝒩‖ ≤ 2·B·3(12π²T² + 14πT + 1)` with `T = ⌊H⌋Γ/S`, `Γ = M/(QEFR²S)·(|a|/(MN) + 3)`,
where `B` bounds every general Lemma 5.1 sum for `𝒩`; and `T ≤ 128x^{ε/1000}(c₀x^{ε/4} + 3)`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- `Γ = M/(QEFR²S)·(|a|/(MN) + 3)`. -/
def gam46 (a : ℤ) (N M Q E F S R : ℝ) : ℝ :=
  M / (Q * E * F * R * S * R) * (|(a : ℝ)| / (M * N) + 3)

theorem cell_bound {α : ℕ → ℝ} {c c' : ℕ → ℕ → ℝ} {a : ℤ} {e f : ℕ}
    {N M Q E F S R H Cl x B : ℝ} (𝒩 : Set (ℕ × ℕ))
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hQ : 1 / 2 ≤ Q) (hE : 1 / 2 ≤ E) (hF : 1 / 2 ≤ F)
    (hS : 1 / 2 ≤ S) (hR : 1 / 2 ≤ R) (he : e ∈ dyadic E) (hf : f ∈ dyadic F)
    (hα : ∀ n, |α n| ≤ 1) (hc : ∀ e s, |c e s| ≤ 1) (hc' : ∀ f r, |c' f r| ≤ 1)
    (hB : ∀ (w : O6 → ℂ) (l : ℕ → ℂ) (η : ℤ → ℂ),
      (∀ o, ‖w o‖ ≤ 1 / (((o.1 * o.2.1 * o.2.2.1 * o.2.2.2.1 : ℕ) : ℝ) * S)) →
      (∀ o, w o ≠ 0 → outerO a (e * f) N (4 * R * S) Cl x 𝒩 o) →
      (∀ s, ‖l s‖ ≤ 1) → (∀ h, ‖η h‖ ≤ 1) →
      ‖lemma51Outer w l η a (e * f) N Q (2 * Q) R S H‖ ≤ B) :
    ‖dispE3N α c c' a e f N M Q S R H Cl x 𝒩‖ ≤
      2 * (B * (3 * (12 * π ^ 2 * (⌊H⌋₊ * gam46 a N M Q E F S R / S) ^ 2 +
        14 * π * (⌊H⌋₊ * gam46 a N M Q E F S R / S) + 1))) := by
  have hE0 : 0 < E := by linarith
  have hF0 : 0 < F := by linarith
  have hS0 : 0 < S := by linarith
  have hR0 : 0 < R := by linarith
  have hQ0 : 0 < Q := by linarith
  have hN0 : 0 < N := by linarith
  have hM0 : 0 < M := by linarith
  have me := (mem_dyadic hE0.le).mp he
  have mf := (mem_dyadic hF0.le).mp hf
  have he0 : 0 < e := by exact_mod_cast hE0.trans me.1
  have hf0 : 0 < f := by exact_mod_cast hF0.trans mf.1
  rw [dispE3N_eq α c c' a 𝒩 he0 hf0 hQ0.le hS0 hR0.le hN0.le]
  refine outer_weight_bound (hS) (by unfold gam46; positivity) hB _ _
    (norm_w46_le a e f 𝒩 hα hc hc' hS0) (fun o h => w46_support o h)
    (norm_l46_le e hc hS0) (kap46 e f M) (bet46 a M) ?_ (W46 a e f M) ?_
  · intro o ho t ht
    unfold oBox at ho
    simp only [Finset.mem_product] at ho
    obtain ⟨hq, hr₁, hr₂, hs₂, hn₁, _⟩ := ho
    have hq' : Q ≤ (o.1 : ℝ) := by
      unfold qSet at hq
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      exact (Nat.le_ceil Q).trans (by exact_mod_cast this)
    have m1 := ((mem_dyadic hR0.le).mp hr₁).1
    have m2 := ((mem_dyadic hR0.le).mp hr₂).1
    have m3 := ((mem_dyadic hS0.le).mp hs₂).1
    have m4 := ((mem_dyadic hN0.le).mp hn₁).1
    have hD : Q * E * F * R * S * R ≤
        ((o.1 * (e * f) * o.2.1 * (o.2.2.2.1 * o.2.2.1) : ℕ) : ℝ) := by
      push_cast
      have h1 : Q * E ≤ (o.1 : ℝ) * e := mul_le_mul hq' me.1.le hE0.le (by positivity)
      have h2 : Q * E * F ≤ (o.1 : ℝ) * e * f := mul_le_mul h1 mf.1.le hF0.le (by positivity)
      have h3 : Q * E * F * R ≤ (o.1 : ℝ) * e * f * o.2.1 :=
        mul_le_mul h2 m1.le hR0.le (by positivity)
      have h4 : Q * E * F * R * S ≤ (o.1 : ℝ) * e * f * o.2.1 * o.2.2.2.1 :=
        mul_le_mul h3 m3.le hS0.le (by positivity)
      have h5 : Q * E * F * R * S * R ≤ (o.1 : ℝ) * e * f * o.2.1 * o.2.2.2.1 * o.2.2.1 :=
        mul_le_mul h4 m2.le hR0.le (by positivity)
      linarith [show (o.1 : ℝ) * (e * f) * o.2.1 * (o.2.2.2.1 * o.2.2.1) =
        (o.1 : ℝ) * e * f * o.2.1 * o.2.2.2.1 * o.2.2.1 by ring]
    have hD0 : 0 < Q * E * F * R * S * R := by positivity
    have hn0 : (0 : ℝ) < o.2.2.2.2.1 := hN0.trans m4
    unfold kap46 bet46 gam46
    rw [abs_mul, abs_div, abs_of_pos hM0, abs_of_pos (hD0.trans_le hD)]
    have hβ : |(a : ℝ) / (M * o.2.2.2.2.1) - t| ≤ |(a : ℝ)| / (M * N) + 3 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_pos (by positivity : 0 < M * o.2.2.2.2.1),
        abs_of_pos (by linarith [ht.1] : 0 < t)]
      have : |(a : ℝ)| / (M * o.2.2.2.2.1) ≤ |(a : ℝ)| / (M * N) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left m4.le hM0.le)
      linarith [ht.2]
    have hMD : M / ((o.1 * (e * f) * o.2.1 * (o.2.2.2.1 * o.2.2.1) : ℕ) : ℝ) ≤
        M / (Q * E * F * R * S * R) := div_le_div_of_nonneg_left hM0.le hD0 hD
    exact mul_le_mul hMD hβ (abs_nonneg _) (by positivity)
  · intro σ _ o _ s _ k
    exact W46_eq a e f hM0.ne' o s σ k

/-- `T ≤ 128x^{ε/1000}(c₀x^{ε/4} + 3)`. -/
theorem T46_le {a : ℤ} {ε c₀ x N M Q E F S R : ℝ} (hx : 0 < x) (hN : 0 < N) (hM : 0 < M)
    (hQ : 0 < Q) (hE : 0 < E) (hF : 0 < F) (hS : 0 < S) (hR : 0 < R)
    (hx₁ : x ≤ c₀ * (N * M)) (ha : |(a : ℝ)| < x ^ (1 + ε / 4)) :
    (⌊dispH2 ε x M Q E F S R⌋₊ : ℝ) * gam46 a N M Q E F S R / S ≤
      128 * x ^ (ε / 1000) * (c₀ * x ^ (ε / 4) + 3) := by
  have hH0 : 0 ≤ dispH2 ε x M Q E F S R := by unfold dispH2; positivity
  have hfl : (⌊dispH2 ε x M Q E F S R⌋₊ : ℝ) ≤ dispH2 ε x M Q E F S R := Nat.floor_le hH0
  have hg0 : 0 ≤ gam46 a N M Q E F S R := by unfold gam46; positivity
  have e1 : dispH2 ε x M Q E F S R * gam46 a N M Q E F S R / S =
      128 * x ^ (ε / 1000) * (|(a : ℝ)| / (M * N) + 3) := by
    unfold dispH2 gam46; field_simp
  have hc0 : 0 < c₀ := by
    by_contra h; push Not at h
    have : c₀ * (N * M) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
    linarith
  have e2 : |(a : ℝ)| / (M * N) ≤ c₀ * x ^ (ε / 4) := by
    rw [div_le_iff₀ (by positivity)]
    have : x ^ (1 + ε / 4) = x * x ^ (ε / 4) := by
      rw [Real.rpow_add hx, Real.rpow_one]
    calc |(a : ℝ)| ≤ x * x ^ (ε / 4) := this ▸ ha.le
      _ ≤ c₀ * (N * M) * x ^ (ε / 4) := by gcongr
      _ = _ := by ring
  calc (⌊dispH2 ε x M Q E F S R⌋₊ : ℝ) * gam46 a N M Q E F S R / S
      ≤ dispH2 ε x M Q E F S R * gam46 a N M Q E F S R / S := by gcongr
    _ = _ := e1
    _ ≤ _ := by gcongr

end

end Goldbach1745928.V7.Lichtman
