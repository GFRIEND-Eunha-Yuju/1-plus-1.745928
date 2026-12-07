import Goldbach1745928.V7.Weight.BuchstabS3Gain
import Goldbach1745928.V7.Weight.BuchstabTabF

/-!
# `S₃` gain: cell bounds and grid sums (eunha2)

On a closed cell `[x₀,x₁]×[y₀,y₁]`, `s3K x u ≥ s3cellB x₀ x₁ y₀ y₁` (rational, computed from
the `𝒻`-table at nodes `2 + k/100` below `s_new` and above `s_old`).
-/

namespace Goldbach1745928.V7.Weight

open MeasureTheory Set intervalIntegral

/-! ## Grid lemma -/

theorem grid_lower {f : ℝ → ℝ} {a δ : ℝ} (hδ : 0 ≤ δ) (c : ℕ → ℝ) : ∀ n : ℕ,
    IntervalIntegrable f volume a (a + n * δ) →
    (∀ j < n, ∀ x ∈ Icc (a + j * δ) (a + (j + 1) * δ), c j ≤ f x) →
    ∑ j ∈ Finset.range n, c j * δ ≤ ∫ x in a..(a + n * δ), f x
  | 0, _, _ => by simp
  | n + 1, hf, hc => by
    have hsub : ∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ a + (n + 1 : ℕ) * δ →
        IntervalIntegrable f volume p q := fun p q hp hpq hq =>
      hf.mono_set (by
        rw [uIcc_of_le hpq, uIcc_of_le (by linarith)]; exact Icc_subset_Icc hp hq)
    have hn : (0 : ℝ) ≤ n * δ := by positivity
    have e : a + ((n + 1 : ℕ) : ℝ) * δ = a + n * δ + δ := by push_cast; ring
    have ih := grid_lower hδ c n (hsub _ _ le_rfl (by linarith) (by rw [e]; linarith))
      (fun j hj => hc j (by omega))
    have h1 := hsub (a + n * δ) (a + (n + 1 : ℕ) * δ) (by linarith) (by rw [e]; linarith) le_rfl
    have hlast : c n * δ ≤ ∫ x in (a + n * δ)..(a + (n + 1 : ℕ) * δ), f x := by
      have := intervalIntegral.integral_mono_on (f := fun _ => c n) (by rw [e]; linarith)
        intervalIntegrable_const h1 (fun x hx => hc n (by omega) x ⟨hx.1, by
          have := hx.2; push_cast at this ⊢; linarith⟩)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      rw [e] at this ⊢; ring_nf at this ⊢; linarith
    rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (hsub _ _ le_rfl (by linarith) (by rw [e]; linarith)) h1]
    linarith

/-! ## Rational cell data -/

def s3Aw (y : ℚ) : ℚ := min (min ((66 - 34 * y) / 107) (153 / 256 - 3 * y / 8)) (1 - 2 * y)

def s3clo (x0 x1 y0 y1 : ℚ) : ℚ :=
  max (max (min (min ((1 + x0 + y0) / 2) ((32 - 34 * (x1 + y1)) / 39))
    (57 / 64 - 3 * (x1 + y1) / 2)) (if (1 + x1) / 2 ≤ s3Aw y1 then s3Aw y1 else 0))
    ((1 + x0) / 2)

def s3ku (x0 y0 : ℚ) : ℤ := max 0 ⌈((1 - x0) / (2 * y0) - 1 - 2) * 100⌉
def s3kl (x0 x1 y0 y1 : ℚ) : ℤ := min 400 ⌊((s3clo x0 x1 y0 y1 - x1) / y1 - 1 - 2) * 100⌋

def s3raw (x0 x1 y0 y1 : ℚ) : ℚ :=
  if s3ku x0 y0 ≤ 400 ∧ 0 ≤ s3kl x0 x1 y0 y1 ∧ x1 ≤ s3clo x0 x1 y0 y1 then
    max 0 (tabFLo (s3kl x0 x1 y0 y1).toNat - tabFUp (s3ku x0 y0).toNat) / (x1 * y1 ^ 2)
  else 0

def s3cellB (x0 x1 y0 y1 : ℚ) : ℚ := (⌊s3raw x0 x1 y0 y1 * 10 ^ 12⌋ : ℚ) / 10 ^ 12

theorem s3cellB_le_raw (x0 x1 y0 y1 : ℚ) : s3cellB x0 x1 y0 y1 ≤ s3raw x0 x1 y0 y1 := by
  unfold s3cellB
  rw [div_le_iff₀ (by norm_num)]
  exact Int.floor_le _

theorem s3clo_le {x0 x1 y0 y1 : ℚ} {x u : ℝ} (hx : x ∈ Icc (x0 : ℝ) x1)
    (hu : u ∈ Icc (y0 : ℝ) y1) (hx0 : 0 < x0) (hxd : x1 ≤ 25 / 128) :
    (s3clo x0 x1 y0 y1 : ℝ) ≤ s3C x u := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hu1, hu2⟩ := hu
  have hx0R : (0 : ℝ) < x0 := by exact_mod_cast hx0
  have hxdR : (x1 : ℝ) ≤ 25 / 128 := by
    have h := (Rat.cast_le (K := ℝ)).2 hxd; push_cast at h; exact h
  have hT : singleCap x = (1 + x) / 2 := singleCap_eq_s3 (by linarith) (by linarith)
  have hv : (min (min ((1 + (x0:ℝ) + y0) / 2) ((32 - 34 * ((x1:ℝ) + y1)) / 39))
      (57 / 64 - 3 * ((x1:ℝ) + y1) / 2)) ≤ capV1 (x + u) := by
    unfold capV1
    apply min_le_min (min_le_min (by linarith) (by linarith)) (by linarith)
  have hCv : capV1 (x + u) ≤ s3C x u := (le_max_left _ _).trans (le_max_right _ _)
  have hCw : capW x u u ≤ s3C x u := (le_max_right _ _).trans (le_max_right _ _)
  have hCT : singleCap x ≤ s3C x u := (le_max_left _ _).trans (le_max_left _ _)
  have hC0 : (0 : ℝ) ≤ s3C x u := by rw [hT] at hCT; linarith
  unfold s3clo
  by_cases hw : (1 + x1) / 2 ≤ s3Aw y1
  · rw [if_pos hw]
    have hwR : (1 + (x1:ℝ)) / 2 ≤ (s3Aw y1 : ℝ) := by exact_mod_cast hw
    have hAw : (s3Aw y1 : ℝ) ≤ min (min ((66 - 34 * u) / 107) (153 / 256 - 3 * u / 8)) (1 - 2 * u) := by
      unfold s3Aw; push_cast
      apply min_le_min (min_le_min (by linarith) (by linarith)) (by linarith)
    have hW : (s3Aw y1 : ℝ) ≤ capW x u u := by
      unfold capW psi
      rw [if_pos (by linarith)]; exact hAw
    push_cast
    refine max_le (max_le (hv.trans hCv) (hW.trans hCw)) ?_
    rw [hT] at hCT; linarith
  · rw [if_neg hw]
    push_cast
    refine max_le (max_le (hv.trans hCv) hC0) ?_
    rw [hT] at hCT; linarith

theorem s3cell_sound {x0 x1 y0 y1 : ℚ} {x u : ℝ} (hx0 : 9 / 100 ≤ x0) (hxd : x1 ≤ 25 / 128)
    (hy0 : 0 < y0) (hx : x ∈ Icc (x0 : ℝ) x1) (hu : u ∈ Icc (y0 : ℝ) y1) :
    (s3cellB x0 x1 y0 y1 : ℝ) ≤ s3K x u := by
  have hx0R : (9 / 100 : ℝ) ≤ x0 := by
    have h := (Rat.cast_le (K := ℝ)).2 hx0; push_cast at h; exact h
  have hy0R : (0 : ℝ) < y0 := by exact_mod_cast hy0
  have hxp : 0 < x := by linarith [hx.1]
  have hup : 0 < u := by linarith [hu.1]
  refine le_trans ((Rat.cast_le (K := ℝ)).2 (s3cellB_le_raw x0 x1 y0 y1)) ?_
  unfold s3raw
  split_ifs with hc
  · obtain ⟨hku, hkl, hxc⟩ := hc
    have hku0 : 0 ≤ s3ku x0 y0 := le_max_left _ _
    have hkl4 : s3kl x0 x1 y0 y1 ≤ 400 := min_le_left _ _
    have eku : ((s3ku x0 y0).toNat : ℤ) = s3ku x0 y0 := Int.toNat_of_nonneg hku0
    have ekl : ((s3kl x0 x1 y0 y1).toNat : ℤ) = s3kl x0 x1 y0 y1 := Int.toNat_of_nonneg hkl
    have hsuQ : (1 - x0) / (2 * y0) - 1 ≤ 2 + ((s3ku x0 y0).toNat : ℚ) / 100 := by
      have h1 : ((1 - x0) / (2 * y0) - 1 - 2) * 100 ≤ (s3ku x0 y0 : ℚ) := by
        have := (Int.le_ceil (((1 - x0) / (2 * y0) - 1 - 2) * 100)).trans
          (Int.cast_le.2 (le_max_right 0 _))
        simpa [s3ku] using this
      have : ((s3ku x0 y0).toNat : ℚ) = (s3ku x0 y0 : ℚ) := by exact_mod_cast eku
      rw [this]; linarith
    have hslQ : 2 + ((s3kl x0 x1 y0 y1).toNat : ℚ) / 100 ≤
        (s3clo x0 x1 y0 y1 - x1) / y1 - 1 := by
      have h1 : (s3kl x0 x1 y0 y1 : ℚ) ≤ ((s3clo x0 x1 y0 y1 - x1) / y1 - 1 - 2) * 100 := by
        have := (Int.cast_le (R := ℚ)).2 (min_le_right (400 : ℤ)
          ⌊((s3clo x0 x1 y0 y1 - x1) / y1 - 1 - 2) * 100⌋)
        exact this.trans (Int.floor_le _)
      have : ((s3kl x0 x1 y0 y1).toNat : ℚ) = (s3kl x0 x1 y0 y1 : ℚ) := by exact_mod_cast ekl
      rw [this]; linarith
    have hkuN : (s3ku x0 y0).toNat ≤ 400 := by omega
    have hklN : (s3kl x0 x1 y0 y1).toNat ≤ 400 := by omega
    have hsu : (1 - (x0:ℝ)) / (2 * y0) - 1 ≤ 2 + ((s3ku x0 y0).toNat : ℝ) / 100 := by
      have h := (Rat.cast_le (K := ℝ)).2 hsuQ; push_cast at h; exact h
    have hsl : 2 + ((s3kl x0 x1 y0 y1).toNat : ℝ) / 100 ≤
        ((s3clo x0 x1 y0 y1 : ℝ) - x1) / y1 - 1 := by
      have h := (Rat.cast_le (K := ℝ)).2 hslQ; push_cast at h; exact h
    have hxcR : (x1 : ℝ) ≤ s3clo x0 x1 y0 y1 := by exact_mod_cast hxc
    have hxdR : (x1 : ℝ) ≤ 25 / 128 := by
      have h := (Rat.cast_le (K := ℝ)).2 hxd; push_cast at h; exact h
    have hT : singleCap x = (1 + x) / 2 := singleCap_eq_s3 hxp (by linarith [hx.2])
    -- old residual
    have hso : (singleCap x - x - u) / u ≤ 2 + ((s3ku x0 y0).toNat : ℝ) / 100 := by
      rw [hT]
      have : ((1 + x) / 2 - x - u) / u = (1 - x) / (2 * u) - 1 := by field_simp; ring
      rw [this]
      have : (1 - x) / (2 * u) ≤ (1 - (x0:ℝ)) / (2 * y0) :=
        div_le_div₀ (by linarith [hx.1, hx.2]) (by linarith [hx.1]) (by linarith)
          (by linarith [hu.1])
      linarith
    -- new residual
    have hclo := s3clo_le hx hu (by linarith : (0:ℚ) < x0) hxd
    have hsn : 2 + ((s3kl x0 x1 y0 y1).toNat : ℝ) / 100 ≤ (s3C x u - x - u) / u := by
      have : (s3C x u - x - u) / u = (s3C x u - x) / u - 1 := by field_simp
      rw [this]
      have h1 : ((s3clo x0 x1 y0 y1 : ℝ) - x1) / y1 ≤ ((s3clo x0 x1 y0 y1 : ℝ) - x1) / u :=
        div_le_div_of_nonneg_left (by linarith) hup hu.2
      have h2 : ((s3clo x0 x1 y0 y1 : ℝ) - x1) / u ≤ (s3C x u - x) / u :=
        div_le_div_of_nonneg_right (by linarith [hx.2]) hup.le
      linarith
    have fl := (tabF_sound hklN).1
    have fu := (tabF_sound hkuN).2
    have p1 : profileLower (2 + ((s3kl x0 x1 y0 y1).toNat : ℝ) / 100) ≤
        pL ((s3C x u - x - u) / u) := by
      rw [← pL_eq (by have : (0:ℝ) ≤ ((s3kl x0 x1 y0 y1).toNat : ℝ) / 100 := by positivity
                      linarith)]
      exact pL_mono hsn
    have p2 : pL ((singleCap x - x - u) / u) ≤
        profileLower (2 + ((s3ku x0 y0).toNat : ℝ) / 100) := by
      rw [← pL_eq (by have : (0:ℝ) ≤ ((s3ku x0 y0).toNat : ℝ) / 100 := by positivity
                      linarith)]
      exact pL_mono hso
    have hden : 0 < u * (x * u) := by positivity
    have hden' : u * (x * u) ≤ (x1 : ℝ) * y1 ^ 2 := by
      have := hu.2; have := hx.2
      calc u * (x * u) = x * (u * u) := by ring
        _ ≤ x1 * (y1 * y1) := mul_le_mul hx.2 (mul_le_mul hu.2 hu.2 hup.le (by linarith))
            (by positivity) (by linarith)
        _ = x1 * y1 ^ 2 := by ring
    push_cast
    rcases le_total (tabFLo (s3kl x0 x1 y0 y1).toNat - tabFUp (s3ku x0 y0).toNat : ℝ) 0 with hg | hg
    · rw [max_eq_left hg, zero_div]
      exact s3K_nonneg hxp hup
    · rw [max_eq_right hg]
      unfold s3K
      calc ((tabFLo (s3kl x0 x1 y0 y1).toNat : ℝ) - tabFUp (s3ku x0 y0).toNat) / (x1 * y1 ^ 2)
          ≤ ((tabFLo (s3kl x0 x1 y0 y1).toNat : ℝ) - tabFUp (s3ku x0 y0).toNat) / (u * (x * u)) :=
            div_le_div_of_nonneg_left hg hden hden'
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hden.le
  · push_cast
    exact s3K_nonneg hxp hup

end Goldbach1745928.V7.Weight
