import Goldbach1745928.V7.Upper.BoxDefs

/-!
# V7 §4, limit of the four-mark density: profile facts

`Ft s = vF (max s 1)` is a continuous version of the upper profile, equal to
`F` on `[1, ∞)`.  Facts on `Ft`, `vf`, and measurability of the caps.
-/

open Finset MeasureTheory Set Filter Topology

namespace Goldbach1745928.V7.Upper

open Transfer Sieve

/-- Continuous version of the upper profile. -/
noncomputable def Ft (s : ℝ) : ℝ := vF (max s 1)

theorem continuous_Ft : Continuous Ft :=
  continuousOn_vF.comp_continuous (continuous_id.max continuous_const)
    (fun s => by simp only [Set.mem_Ioi]; exact lt_of_lt_of_le one_pos (le_max_right _ _))

theorem Ft_eq {s : ℝ} (hs : 1 ≤ s) : Ft s = vF s := by
  simp [Ft, max_eq_left hs]

theorem eqOn_Ft {F f : ℝ → ℝ} (hF : SieveProfiles F f) {s : ℝ} (hs : 1 ≤ s) : F s = Ft s := by
  rw [Ft_eq hs]; exact hF.eqOn_vF hs

theorem Ft_anti {a b : ℝ} (hab : a ≤ b) : Ft b ≤ Ft a :=
  antitoneOn_vF (lt_of_lt_of_le one_pos (le_max_right _ _) : (0:ℝ) < max a 1)
    (lt_of_lt_of_le one_pos (le_max_right _ _) : (0:ℝ) < max b 1) (max_le_max hab le_rfl)

theorem Ft_one : Ft 1 = 1 := by
  rw [Ft_eq le_rfl, vF_eq_inv (by norm_num)]; norm_num

theorem inv_normConst_le_one : 1 / normConst ≤ 1 := by
  have := limit_le_vF (s := 1) le_rfl
  rwa [vF_eq_inv (by norm_num), div_one] at this

theorem inv_normConst_pos : 0 < 1 / normConst := one_div_pos.2 normConst_pos

theorem Ft_le_one (s : ℝ) : Ft s ≤ 1 := by
  rcases le_total s 1 with h | h
  · simp [Ft, max_eq_right h, vF_eq_inv (by norm_num : (1:ℝ) ≤ 3)]
  · exact (Ft_anti h).trans Ft_one.le

theorem Ft_ge (s : ℝ) : 1 / normConst ≤ Ft s := limit_le_vF (le_max_right _ _)

theorem abs_Ft_le (s : ℝ) : |Ft s| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [Ft_le_one s, Ft_ge s, inv_normConst_pos]

theorem vf_nonneg' (s : ℝ) : 0 ≤ vf s := by
  rcases le_or_gt s 0 with h | h
  · rw [vf_eq_zero (by linarith)]
  · exact vf_nonneg h

theorem vf_le_one (s : ℝ) : vf s ≤ 1 := by
  rcases le_or_gt s 2 with h | h
  · rw [vf_eq_zero h]; norm_num
  · exact (vf_le_limit (by linarith)).trans inv_normConst_le_one

theorem abs_vf_le (s : ℝ) : |vf s| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [vf_nonneg' s, vf_le_one s]

theorem hasDerivAt_mul_Ft {s : ℝ} (hs : 1 < s) :
    HasDerivAt (fun u => u * Ft u) (vf (s - 1)) s := by
  rcases lt_or_ge s 3 with h3 | h3
  · rw [vf_eq_zero (by linarith)]
    apply (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs h3] with u hu
    rw [Ft_eq hu.1.le, vF_eq_inv hu.2.le]
    field_simp [(by linarith [hu.1] : u ≠ 0)]
  · apply (hasDerivAt_mul_vF (by linarith : (2:ℝ) < s)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (by linarith : (1:ℝ) < s)] with u hu
    rw [Ft_eq (le_of_lt hu)]

theorem hasDerivAt_mul_vf' {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun u => u * vf u) (Ft (s - 1)) s := by
  rw [Ft_eq (by linarith)]; exact hasDerivAt_mul_vf hs

theorem abs_Ft_sub_limit_le {a s : ℝ} (hs : 1 ≤ s) (ha : s ≤ a) :
    |Ft a - 1 / normConst| ≤ Real.exp 2 * Real.exp (-s) := by
  rw [Ft_eq (hs.trans ha)]
  refine (abs_vF_sub_limit_le (hs.trans ha)).trans ?_
  gcongr

theorem abs_vf_sub_limit_le' {a s : ℝ} (hs : 1 ≤ s) (ha : s ≤ a) :
    |vf a - 1 / normConst| ≤ Real.exp 2 * Real.exp (-s) := by
  refine (abs_vf_sub_limit_le (hs.trans ha)).trans ?_
  gcongr

theorem abs_Ft_sub_le {a b s : ℝ} (hs : 1 ≤ s) (ha : s ≤ a) (hb : s ≤ b) :
    |Ft a - Ft b| ≤ 2 * (Real.exp 2 * Real.exp (-s)) := by
  have h1 := abs_Ft_sub_limit_le hs ha
  have h2 := abs_Ft_sub_limit_le hs hb
  calc |Ft a - Ft b| = |(Ft a - 1 / normConst) - (Ft b - 1 / normConst)| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

theorem abs_vf_sub_le {a b s : ℝ} (hs : 1 ≤ s) (ha : s ≤ a) (hb : s ≤ b) :
    |vf a - vf b| ≤ 2 * (Real.exp 2 * Real.exp (-s)) := by
  have h1 := abs_vf_sub_limit_le' hs ha
  have h2 := abs_vf_sub_limit_le' hs hb
  calc |vf a - vf b| = |(vf a - 1 / normConst) - (vf b - 1 / normConst)| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

theorem exp_neg_le_pow {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 24 / x ^ 4 := by
  have h := Real.pow_div_factorial_le_exp x hx.le 4
  have h4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4] at h
  rw [Real.exp_neg, le_div_iff₀ (by positivity)]
  have he := Real.exp_pos x
  rw [inv_mul_eq_div, div_le_iff₀ he]
  linarith

end Goldbach1745928.V7.Upper
