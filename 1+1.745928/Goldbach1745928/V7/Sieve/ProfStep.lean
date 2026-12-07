import Goldbach1745928.V7.Sieve.Profiles
import Goldbach1745928.V7.Sieve.Taylor

/-!
# One second-order step for the normalized profiles

With `P(s) = s 𝓕(s)` (`P' = 𝔣(s-1)`, `P'' = 𝔣'(s-1)`) and `Q(s) = s 𝔣(s)`
(`Q' = 𝓕(s-1)`, `Q'' = 𝓕'(s-1)`), a Taylor step of length `h` from `s` with the second
derivative bounded through the monotonicity of `vF`, `vf`.
-/

open Set

namespace Goldbach1745928.V7.Sieve

theorem hasDerivAt_vF {u : ℝ} (hu : 2 < u) :
    HasDerivAt vF ((vf (u - 1) - vF u) / u) u := by
  have h := (hasDerivAt_mul_vF hu).div (hasDerivAt_id u) (by simp; linarith)
  have hu0 : u ≠ 0 := by linarith
  have e : (fun x => x * vF x / id x) =ᶠ[nhds u] vF := by
    filter_upwards [eventually_ne_nhds hu0] with x hx
    simp [hx]
  refine (h.congr_of_eventuallyEq e.symm).congr_deriv ?_
  simp; field_simp

theorem hasDerivAt_vf {u : ℝ} (hu : 2 < u) :
    HasDerivAt vf ((vF (u - 1) - vf u) / u) u := by
  have h := (hasDerivAt_mul_vf hu).div (hasDerivAt_id u) (by simp; linarith)
  have hu0 : u ≠ 0 := by linarith
  have e : (fun x => x * vf x / id x) =ᶠ[nhds u] vf := by
    filter_upwards [eventually_ne_nhds hu0] with x hx
    simp [hx]
  refine (h.congr_of_eventuallyEq e.symm).congr_deriv ?_
  simp; field_simp

theorem hasDerivAt_vF_small {u : ℝ} (hu : 0 < u) (hu3 : u < 3) :
    HasDerivAt vF (-1 / u ^ 2) u := by
  have h := hasDerivAt_inv (ne_of_gt hu)
  have e : (fun x => x⁻¹) =ᶠ[nhds u] vF := by
    filter_upwards [eventually_lt_nhds hu3] with x hx
    rw [vF_eq_inv hx.le, one_div]
  exact (h.congr_of_eventuallyEq e.symm).congr_deriv (by ring)

theorem limit_le_vF' {s : ℝ} (hs : 1 ≤ s) : 1 / normConst ≤ vF s := limit_le_vF hs

theorem vf_le_vF_of {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) : vf v ≤ vF u :=
  (vf_le_limit hv).trans (limit_le_vF hu)

theorem hasDerivAt_vf_sub_one {t : ℝ} (ht : 3 < t) :
    HasDerivAt (fun u => vf (u - 1)) ((vF (t - 2) - vf (t - 1)) / (t - 1)) t := by
  have := (hasDerivAt_vf (u := t - 1) (by linarith)).comp_sub_const t 1
  rwa [show t - 1 - 1 = t - 2 by ring] at this

/-- `P = s 𝓕(s)` is continuous with derivative `𝔣(s-1)` beyond `2`. -/
theorem P_facts {a b : ℝ} (ha : 2 < a) :
    ContinuousOn (fun u => u * vF u) (Icc a b) ∧
      ∀ t ∈ Ioo a b, HasDerivAt (fun u => u * vF u) (vf (t - 1)) t :=
  ⟨fun t ht => (hasDerivAt_mul_vF (by linarith [ht.1])).continuousAt.continuousWithinAt,
    fun t ht => hasDerivAt_mul_vF (by linarith [ht.1])⟩

theorem Q_facts {a b : ℝ} (ha : 2 ≤ a) :
    ContinuousOn (fun u => u * vf u) (Icc a b) ∧
      ∀ t ∈ Ioo a b, HasDerivAt (fun u => u * vf u) (vF (t - 1)) t :=
  ⟨(continuous_id.mul continuous_vf).continuousOn,
    fun t ht => hasDerivAt_mul_vf (by linarith [ht.1])⟩

/-- Upper `P` step (`s ≥ 3`). -/
theorem P_step_upper {s h FUa fua N : ℝ} (hs : 3 ≤ s) (hh : 0 ≤ h)
    (hFa : vF s ≤ FUa) (hfa : vf (s - 1) ≤ fua) (hN : vF (s - 2) - vf (s - 1) ≤ N) :
    (s + h) * vF (s + h) ≤ s * FUa + h * fua + h ^ 2 / 2 * (N / (s - 1)) := by
  obtain ⟨hc, hd⟩ := P_facts (a := s) (b := s + h) (by linarith)
  have := taylor_upper (φ := fun u => u * vF u) (ψ := fun u => vf (u - 1))
    (ψ' := fun t => (vF (t - 2) - vf (t - 1)) / (t - 1)) (M := N / (s - 1))
    (by linarith) hc hd ((continuous_vf.comp (continuous_sub_right 1)).continuousOn)
    (fun t ht => hasDerivAt_vf_sub_one (by linarith [ht.1]))
    (fun t ht => by
      have h1 : vF (t - 2) ≤ vF (s - 2) :=
        antitoneOn_vF (show (0:ℝ) < s - 2 by linarith) (show (0:ℝ) < t - 2 by linarith [ht.1])
          (by linarith [ht.1])
      have h2 : vf (s - 1) ≤ vf (t - 1) :=
        monotoneOn_vf (show (0:ℝ) < s - 1 by linarith) (show (0:ℝ) < t - 1 by linarith [ht.1])
          (by linarith [ht.1])
      have h0 : 0 ≤ vF (t - 2) - vf (t - 1) := by
        have := vf_le_vF_of (u := t - 2) (v := t - 1) (by linarith [ht.1]) (by linarith [ht.1])
        linarith
      have hs1 : 0 < s - 1 := by linarith
      calc (vF (t - 2) - vf (t - 1)) / (t - 1) ≤ (vF (t - 2) - vf (t - 1)) / (s - 1) :=
            div_le_div_of_nonneg_left h0 hs1 (by linarith [ht.1])
        _ ≤ N / (s - 1) := div_le_div_of_nonneg_right (by linarith) hs1.le)
  simp only [add_sub_cancel_left] at this
  have h3 : s * vF s ≤ s * FUa := mul_le_mul_of_nonneg_left hFa (by linarith)
  have h4 : h * vf (s - 1) ≤ h * fua := mul_le_mul_of_nonneg_left hfa hh
  linarith

/-- Lower `P` step (`s ≥ 3`). -/
theorem P_step_lower {s h FLa fla N : ℝ} (hs : 3 ≤ s) (hh : 0 ≤ h)
    (hFa : FLa ≤ vF s) (hfa : fla ≤ vf (s - 1)) (hN0 : 0 ≤ N)
    (hN : N ≤ vF (s + h - 2) - vf (s + h - 1)) :
    s * FLa + h * fla + h ^ 2 / 2 * (N / (s + h - 1)) ≤ (s + h) * vF (s + h) := by
  obtain ⟨hc, hd⟩ := P_facts (a := s) (b := s + h) (by linarith)
  have := taylor_lower (φ := fun u => u * vF u) (ψ := fun u => vf (u - 1))
    (ψ' := fun t => (vF (t - 2) - vf (t - 1)) / (t - 1)) (m := N / (s + h - 1))
    (by linarith) hc hd ((continuous_vf.comp (continuous_sub_right 1)).continuousOn)
    (fun t ht => hasDerivAt_vf_sub_one (by linarith [ht.1]))
    (fun t ht => by
      have h1 : vF (s + h - 2) ≤ vF (t - 2) :=
        antitoneOn_vF (show (0:ℝ) < t - 2 by linarith [ht.1])
          (show (0:ℝ) < s + h - 2 by linarith [ht.1]) (by linarith [ht.2])
      have h2 : vf (t - 1) ≤ vf (s + h - 1) :=
        monotoneOn_vf (show (0:ℝ) < t - 1 by linarith [ht.1])
          (show (0:ℝ) < s + h - 1 by linarith [ht.1]) (by linarith [ht.2])
      have ht1 : 0 < t - 1 := by linarith [ht.1]
      calc N / (s + h - 1) ≤ N / (t - 1) :=
            div_le_div_of_nonneg_left hN0 ht1 (by linarith [ht.2])
        _ ≤ (vF (t - 2) - vf (t - 1)) / (t - 1) :=
            div_le_div_of_nonneg_right (by linarith) ht1.le)
  simp only [add_sub_cancel_left] at this
  have h3 : s * FLa ≤ s * vF s := mul_le_mul_of_nonneg_left hFa (by linarith)
  have h4 : h * fla ≤ h * vf (s - 1) := mul_le_mul_of_nonneg_left hfa hh
  linarith

theorem hasDerivAt_vF_sub_one {t : ℝ} (ht : 3 < t) :
    HasDerivAt (fun u => vF (u - 1)) ((vf (t - 2) - vF (t - 1)) / (t - 1)) t := by
  have := (hasDerivAt_vF (u := t - 1) (by linarith)).comp_sub_const t 1
  rwa [show t - 1 - 1 = t - 2 by ring] at this

theorem hasDerivAt_vF_sub_one_small {t : ℝ} (ht : 1 < t) (ht4 : t < 4) :
    HasDerivAt (fun u => vF (u - 1)) (-1 / (t - 1) ^ 2) t :=
  (hasDerivAt_vF_small (u := t - 1) (by linarith) (by linarith)).comp_sub_const t 1

theorem continuousOn_vF_sub_one {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun u => vF (u - 1)) (Icc a b) :=
  continuousOn_vF.comp (continuous_sub_right 1).continuousOn
    (fun t ht => show (0:ℝ) < t - 1 by linarith [ht.1])

theorem nonpos_div_le {c x y : ℝ} (hc : c ≤ 0) (hx : 0 < x) (hxy : x ≤ y) : c / x ≤ c / y := by
  rw [div_le_div_iff₀ hx (hx.trans_le hxy)]; nlinarith

/-- Upper `Q` step on `[2, 4]` (`𝓕' = -1/u²`). -/
theorem Q_step_upper_small {s h fua FUa : ℝ} (hs : 2 ≤ s) (hh : 0 ≤ h) (hs4 : s + h ≤ 4)
    (hfa : vf s ≤ fua) (hFa : vF (s - 1) ≤ FUa) :
    (s + h) * vf (s + h) ≤ s * fua + h * FUa + h ^ 2 / 2 * (-1 / (s + h - 1) ^ 2) := by
  obtain ⟨hc, hd⟩ := Q_facts (a := s) (b := s + h) hs
  have := taylor_upper (φ := fun u => u * vf u) (ψ := fun u => vF (u - 1))
    (ψ' := fun t => -1 / (t - 1) ^ 2) (M := -1 / (s + h - 1) ^ 2)
    (by linarith) hc hd (continuousOn_vF_sub_one (by linarith))
    (fun t ht => hasDerivAt_vF_sub_one_small (by linarith [ht.1]) (by linarith [ht.2]))
    (fun t ht => by
      have h1 : 0 < t - 1 := by linarith [ht.1]
      have h2 : (t - 1) ^ 2 ≤ (s + h - 1) ^ 2 := by nlinarith [ht.2]
      rw [div_le_div_iff₀ (pow_pos h1 2) (by nlinarith)]
      linarith)
  simp only [add_sub_cancel_left] at this
  have h3 : s * vf s ≤ s * fua := mul_le_mul_of_nonneg_left hfa (by linarith)
  have h4 : h * vF (s - 1) ≤ h * FUa := mul_le_mul_of_nonneg_left hFa hh
  linarith

/-- Lower `Q` step on `[2, 4]`. -/
theorem Q_step_lower_small {s h fla FLa : ℝ} (hs : 2 ≤ s) (hh : 0 ≤ h) (hs4 : s + h ≤ 4)
    (hfa : fla ≤ vf s) (hFa : FLa ≤ vF (s - 1)) :
    s * fla + h * FLa + h ^ 2 / 2 * (-1 / (s - 1) ^ 2) ≤ (s + h) * vf (s + h) := by
  obtain ⟨hc, hd⟩ := Q_facts (a := s) (b := s + h) hs
  have := taylor_lower (φ := fun u => u * vf u) (ψ := fun u => vF (u - 1))
    (ψ' := fun t => -1 / (t - 1) ^ 2) (m := -1 / (s - 1) ^ 2)
    (by linarith) hc hd (continuousOn_vF_sub_one (by linarith))
    (fun t ht => hasDerivAt_vF_sub_one_small (by linarith [ht.1]) (by linarith [ht.2]))
    (fun t ht => by
      have h1 : 0 < s - 1 := by linarith
      have h2 : (s - 1) ^ 2 ≤ (t - 1) ^ 2 := by nlinarith [ht.1]
      rw [div_le_div_iff₀ (pow_pos h1 2) (by nlinarith)]
      linarith)
  simp only [add_sub_cancel_left] at this
  have h3 : s * fla ≤ s * vf s := mul_le_mul_of_nonneg_left hfa (by linarith)
  have h4 : h * FLa ≤ h * vF (s - 1) := mul_le_mul_of_nonneg_left hFa hh
  linarith

/-- Upper `Q` step beyond `4` (`N` bounds `𝔣(s+h-2) - 𝓕(s+h-1)` from above). -/
theorem Q_step_upper_big {s h fua FUa N : ℝ} (hs : 4 ≤ s) (hh : 0 ≤ h)
    (hfa : vf s ≤ fua) (hFa : vF (s - 1) ≤ FUa) (hN : vf (s + h - 2) - vF (s + h - 1) ≤ N) :
    (s + h) * vf (s + h) ≤ s * fua + h * FUa + h ^ 2 / 2 * (min N 0 / (s + h - 1)) := by
  obtain ⟨hc, hd⟩ := Q_facts (a := s) (b := s + h) (by linarith)
  have := taylor_upper (φ := fun u => u * vf u) (ψ := fun u => vF (u - 1))
    (ψ' := fun t => (vf (t - 2) - vF (t - 1)) / (t - 1)) (M := min N 0 / (s + h - 1))
    (by linarith) hc hd (continuousOn_vF_sub_one (by linarith))
    (fun t ht => hasDerivAt_vF_sub_one (by linarith [ht.1]))
    (fun t ht => by
      have h1 : vf (t - 2) ≤ vf (s + h - 2) :=
        monotoneOn_vf (show (0:ℝ) < t - 2 by linarith [ht.1])
          (show (0:ℝ) < s + h - 2 by linarith [ht.1]) (by linarith [ht.2])
      have h2 : vF (s + h - 1) ≤ vF (t - 1) :=
        antitoneOn_vF (show (0:ℝ) < t - 1 by linarith [ht.1])
          (show (0:ℝ) < s + h - 1 by linarith [ht.1]) (by linarith [ht.2])
      have h0 : vf (t - 2) - vF (t - 1) ≤ 0 := by
        have := vf_le_vF_of (u := t - 1) (v := t - 2) (by linarith [ht.1]) (by linarith [ht.1])
        linarith
      have hm : vf (t - 2) - vF (t - 1) ≤ min N 0 := le_min (by linarith) h0
      have ht1 : 0 < t - 1 := by linarith [ht.1]
      calc (vf (t - 2) - vF (t - 1)) / (t - 1) ≤ min N 0 / (t - 1) :=
            div_le_div_of_nonneg_right hm ht1.le
        _ ≤ min N 0 / (s + h - 1) :=
            nonpos_div_le (min_le_right _ _) ht1 (by linarith [ht.2]))
  simp only [add_sub_cancel_left] at this
  have h3 : s * vf s ≤ s * fua := mul_le_mul_of_nonneg_left hfa (by linarith)
  have h4 : h * vF (s - 1) ≤ h * FUa := mul_le_mul_of_nonneg_left hFa hh
  linarith

/-- Lower `Q` step beyond `4` (`N ≤ 0` bounds `𝔣(s-2) - 𝓕(s-1)` from below). -/
theorem Q_step_lower_big {s h fla FLa N : ℝ} (hs : 4 ≤ s) (hh : 0 ≤ h)
    (hfa : fla ≤ vf s) (hFa : FLa ≤ vF (s - 1)) (hN0 : N ≤ 0)
    (hN : N ≤ vf (s - 2) - vF (s - 1)) :
    s * fla + h * FLa + h ^ 2 / 2 * (N / (s - 1)) ≤ (s + h) * vf (s + h) := by
  obtain ⟨hc, hd⟩ := Q_facts (a := s) (b := s + h) (by linarith)
  have := taylor_lower (φ := fun u => u * vf u) (ψ := fun u => vF (u - 1))
    (ψ' := fun t => (vf (t - 2) - vF (t - 1)) / (t - 1)) (m := N / (s - 1))
    (by linarith) hc hd (continuousOn_vF_sub_one (by linarith))
    (fun t ht => hasDerivAt_vF_sub_one (by linarith [ht.1]))
    (fun t ht => by
      have h1 : vf (s - 2) ≤ vf (t - 2) :=
        monotoneOn_vf (show (0:ℝ) < s - 2 by linarith) (show (0:ℝ) < t - 2 by linarith [ht.1])
          (by linarith [ht.1])
      have h2 : vF (t - 1) ≤ vF (s - 1) :=
        antitoneOn_vF (show (0:ℝ) < s - 1 by linarith) (show (0:ℝ) < t - 1 by linarith [ht.1])
          (by linarith [ht.1])
      have hs1 : 0 < s - 1 := by linarith
      calc N / (s - 1) ≤ N / (t - 1) :=
            nonpos_div_le hN0 hs1 (by linarith [ht.1])
        _ ≤ (vf (t - 2) - vF (t - 1)) / (t - 1) :=
            div_le_div_of_nonneg_right (by linarith) (by linarith [ht.1]))
  simp only [add_sub_cancel_left] at this
  have h3 : s * fla ≤ s * vf s := mul_le_mul_of_nonneg_left hfa (by linarith)
  have h4 : h * FLa ≤ h * vF (s - 1) := mul_le_mul_of_nonneg_left hFa hh
  linarith

end Goldbach1745928.V7.Sieve
