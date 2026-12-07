import Goldbach1745928.V7.Transfer.Statement
import MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayAsymptotic

/-!
# V7 §2: the normalized linear sieve functions

The Jurkat–Richert pair `jr1965F`, `jr1965f` of goldbach-lean is constructed there
by the method of steps with initial constant `A = 2e^γ`, with proofs of monotonicity,
the common limit `1` and exponential convergence.  The V7 functions are the
normalizations `𝓕 = F/(2e^γ)`, `𝔣 = f/(2e^γ)` (`s𝓕(s) = 1` on `[1,3]`).

Main results:
* `sieveProfiles_vF_vf : SieveProfiles vF vf`, hence `sieveProfiles_exist`;
* `SieveProfiles.eqOn_vF`, `SieveProfiles.eq_vf`: `SieveProfiles` determines `F` on
  `[1,∞)` and `f` everywhere, so every member's `F, f` agree with `vF, vf` there;
* `vF` decreasing, `vf` increasing, `vf < vF`, both within `e^{2-s}` of `1/(2e^γ)`.
Note: with this normalization the common limit is `1/(2e^γ)`, not `1`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Goldbach1745928.V7.Sieve

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open Goldbach1745928.V7.Transfer

/-- The normalizing constant `2e^γ`. -/
abbrev normConst : ℝ := jr1965DelayConstant

theorem normConst_pos : 0 < normConst := by
  unfold normConst jr1965DelayConstant; positivity

/-- The normalized upper linear sieve function `𝓕 = F/(2e^γ)`. -/
def vF (s : ℝ) : ℝ := jr1965F s / normConst

/-- The normalized lower linear sieve function `𝔣 = f/(2e^γ)`. -/
def vf (s : ℝ) : ℝ := jr1965f s / normConst

theorem vF_eq_inv {s : ℝ} (hs : s ≤ 3) : vF s = 1 / s := by
  unfold vF
  rw [jr1965F_eq_of_le_three hs]
  have := normConst_pos
  unfold normConst jr1965DelayConstant at *
  field_simp

theorem vf_eq_zero {s : ℝ} (hs : s ≤ 2) : vf s = 0 := by
  simp [vf, jr1965f_initial hs]

theorem continuous_vf : Continuous vf := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_or_ge s 2 with hs | hs
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hs] with u hu
    exact vf_eq_zero hu.le
  · have hc : ContinuousOn vf (Ioi 0) :=
      continuousOn_jr1965f.div_const _
    exact hc.continuousAt (Ioi_mem_nhds (by linarith))

theorem continuousOn_vF : ContinuousOn vF (Ioi 0) :=
  continuousOn_jr1965F.div_const _

theorem hasDerivAt_mul_vF {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun u => u * vF u) (vf (s - 1)) s := by
  have h := (hasDerivAt_mul_jr1965F hs).div_const normConst
  simpa only [vF, vf, mul_div_assoc] using h

theorem hasDerivAt_mul_vf {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun u => u * vf u) (vF (s - 1)) s := by
  have h := (hasDerivAt_mul_jr1965f hs).div_const normConst
  simpa only [vF, vf, mul_div_assoc] using h

/-- The normalized pair satisfies V7 §2. -/
theorem sieveProfiles_vF_vf : SieveProfiles vF vf where
  upper_init s h1 h3 := by
    rw [vF_eq_inv h3]; field_simp
  lower_init _ hs := vf_eq_zero hs
  upper_cont := continuousOn_vF.mono fun x hs => by
    simp only [mem_Ioi, mem_Ici] at hs ⊢; linarith
  lower_cont := continuous_vf
  upper_deriv _ hs := hasDerivAt_mul_vF (by linarith)
  lower_deriv _ hs := hasDerivAt_mul_vf hs

theorem sieveProfiles_exist : ∃ F f : ℝ → ℝ, SieveProfiles F f :=
  ⟨vF, vf, sieveProfiles_vF_vf⟩

/-! ## Uniqueness -/

private theorem eq_of_hasDerivAt_zero {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn h (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt h 0 x) :
    h b = h a := by
  obtain ⟨c, -, he⟩ := exists_hasDerivAt_eq_slope h (fun _ => (0 : ℝ)) hab hc hd
  have hne : b - a ≠ 0 := sub_ne_zero.2 (ne_of_gt hab)
  rcases div_eq_zero_iff.1 he.symm with h0 | h0
  · linarith
  · exact absurd h0 hne

/-- Two solutions of `SieveProfiles` agree: the lower functions everywhere, the upper
ones on `[1,∞)`. -/
theorem _root_.Goldbach1745928.V7.Transfer.SieveProfiles.unique {F f G g : ℝ → ℝ} (h₁ : SieveProfiles F f)
    (h₂ : SieveProfiles G g) : EqOn F G (Ici 1) ∧ f = g := by
  have key : ∀ n : ℕ, (∀ s : ℝ, s ≤ n + 2 → f s = g s) ∧
      (∀ s : ℝ, 1 ≤ s → s ≤ n + 3 → F s = G s) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun s hs => ?_, fun s h1 h3 => ?_⟩
      · rw [h₁.lower_init s (by simpa using hs), h₂.lower_init s (by simpa using hs)]
      · have a := h₁.upper_init s h1 (by simpa using h3)
        have b := h₂.upper_init s h1 (by simpa using h3)
        exact mul_left_cancel₀ (by linarith : s ≠ 0) (a.trans b.symm)
    | succ n ih =>
      obtain ⟨ihf, ihF⟩ := ih
      have hf : ∀ s : ℝ, s ≤ (n + 1 : ℕ) + 2 → f s = g s := by
        intro s hs
        push_cast at hs
        rcases le_or_gt s 2 with h2 | h2
        · rw [h₁.lower_init s h2, h₂.lower_init s h2]
        have hc : ContinuousOn (fun u => u * f u - u * g u) (Icc 2 s) :=
          ((continuous_id.mul h₁.lower_cont).sub (continuous_id.mul h₂.lower_cont)).continuousOn
        have hd : ∀ x ∈ Ioo 2 s, HasDerivAt (fun u => u * f u - u * g u) 0 x := by
          intro x hx
          have e := (h₁.lower_deriv x hx.1).sub (h₂.lower_deriv x hx.1)
          rwa [ihF (x - 1) (by linarith [hx.1]) (by linarith [hx.2]), sub_self] at e
        have := eq_of_hasDerivAt_zero h2 hc hd
        simp only [h₁.lower_init 2 le_rfl, h₂.lower_init 2 le_rfl, mul_zero, sub_zero] at this
        exact mul_left_cancel₀ (by linarith : s ≠ 0) (sub_eq_zero.1 this)
      refine ⟨hf, fun s h1 hs => ?_⟩
      push_cast at hs
      rcases le_or_gt s 3 with h3 | h3
      · exact ihF s h1 (by linarith)
      have hsub : Icc 3 s ⊆ Ici 1 := fun u hu => by simp only [mem_Ici]; linarith [hu.1]
      have hc : ContinuousOn (fun u => u * F u - u * G u) (Icc 3 s) :=
        (continuousOn_id.mul (h₁.upper_cont.mono hsub)).sub
          (continuousOn_id.mul (h₂.upper_cont.mono hsub))
      have hd : ∀ x ∈ Ioo 3 s, HasDerivAt (fun u => u * F u - u * G u) 0 x := by
        intro x hx
        have e := (h₁.upper_deriv x hx.1).sub (h₂.upper_deriv x hx.1)
        rwa [hf (x - 1) (by push_cast; linarith [hx.2]), sub_self] at e
      have := eq_of_hasDerivAt_zero h3 hc hd
      have a := h₁.upper_init 3 (by norm_num) le_rfl
      have b := h₂.upper_init 3 (by norm_num) le_rfl
      have hs0 : s * F s = s * G s := by linarith
      exact mul_left_cancel₀ (by linarith : s ≠ 0) hs0
  refine ⟨fun s hs => (key ⌈s⌉₊).2 s hs (by linarith [Nat.le_ceil s]), ?_⟩
  funext s
  exact (key ⌈s⌉₊).1 s (by linarith [Nat.le_ceil s])

theorem _root_.Goldbach1745928.V7.Transfer.SieveProfiles.eqOn_vF {F f : ℝ → ℝ} (h : SieveProfiles F f) : EqOn F vF (Ici 1) :=
  (h.unique sieveProfiles_vF_vf).1

theorem _root_.Goldbach1745928.V7.Transfer.SieveProfiles.eq_vf {F f : ℝ → ℝ} (h : SieveProfiles F f) : f = vf :=
  (h.unique sieveProfiles_vF_vf).2

/-! ## Qualitative properties (from goldbach-lean) -/

theorem antitoneOn_vF : AntitoneOn vF (Ioi 0) := fun _x hx _y hy hxy =>
  div_le_div_of_nonneg_right (antitoneOn_jr1965F hx hy hxy) normConst_pos.le

theorem monotoneOn_vf : MonotoneOn vf (Ioi 0) := fun _x hx _y hy hxy =>
  div_le_div_of_nonneg_right (monotoneOn_jr1965f hx hy hxy) normConst_pos.le

theorem vf_lt_vF {s : ℝ} (hs : 0 < s) : vf s < vF s :=
  div_lt_div_of_pos_right (jr1965f_lt_jr1965F hs) normConst_pos

theorem vf_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ vf s :=
  div_nonneg (jr1965f_nonneg hs) normConst_pos.le

theorem vf_le_limit {s : ℝ} (hs : 1 ≤ s) : vf s ≤ 1 / normConst :=
  div_le_div_of_nonneg_right (jr1965f_le_one hs) normConst_pos.le

theorem limit_le_vF {s : ℝ} (hs : 1 ≤ s) : 1 / normConst ≤ vF s :=
  div_le_div_of_nonneg_right (one_le_jr1965F hs) normConst_pos.le

theorem abs_vF_sub_limit_le {s : ℝ} (hs : 1 ≤ s) :
    |vF s - 1 / normConst| ≤ Real.exp 2 * Real.exp (-s) := by
  have h := abs_jr1965F_sub_one_le_exp hs
  have hp := normConst_pos
  rw [vF, ← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  linarith

theorem abs_vf_sub_limit_le {s : ℝ} (hs : 1 ≤ s) :
    |vf s - 1 / normConst| ≤ Real.exp 2 * Real.exp (-s) := by
  have h := abs_jr1965f_sub_one_le_exp hs
  have hp := normConst_pos
  rw [vf, ← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  linarith

end Goldbach1745928.V7.Sieve
