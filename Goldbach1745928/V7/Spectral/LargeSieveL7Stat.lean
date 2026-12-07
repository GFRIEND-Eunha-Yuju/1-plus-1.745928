import Goldbach1745928.V7.Spectral.LargeSieveL7Cor
import Goldbach1745928.V7.Spectral.LargeSieveL7Twist
import Goldbach1745928.V7.Spectral.LargeSieveKSKernel

/-!
# L7h: the per-modulus bound in the language of `Statements` (spec1)

For `LichtmanCusp q σ μ`, `c ∈ qℕ`, `0 < c ≤ N`:
`‖∑_{m,n∼N} ā_m a_n S_{σσ}(m,n;c) h_K⁺(4π√|mn|/c)‖ ≤ (4/π²) C7 √(N/c) ‖a‖² √(p3Q)`.
-/

open Real MeasureTheory Set Finset

namespace Goldbach1745928.V7.Spectral.L7

open L6 P3

lemma plusTransform_ks_real {D : SpectralFamily} (hKz : KuznetsovHyp D) {K : ℝ} (hK : 1 ≤ K)
    {x : ℝ} (hx : 0 < x) :
    plusTransform (ksKernel K) x = ((4 / π ^ 2 : ℝ) : ℂ) *
      ((∫ u in Ioi (0 : ℝ), Real.cos (x * Real.cosh u) * ksHr K u : ℝ) : ℂ) := by
  have hms := hKz.mehlerSonine (ksKernel K) (ksKernel_test K hK) x hx
  rw [hms]
  congr 1
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  show (Real.cos (x * Real.cosh u) : ℂ) * ksH K u = _
  rw [ksH_eq_ksHr]; push_cast; ring

/-- The integer image of `dyadic N`. -/
noncomputable def dyZ (N : ℝ) : Finset ℤ := (dyadic N).image (fun m : ℕ => (m : ℤ))

lemma dyZ_bounds {N : ℝ} (hN : 0 ≤ N) : ∀ z ∈ dyZ N, N ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2 * N := by
  intro z hz
  simp only [dyZ, Finset.mem_image, dyadic, Finset.mem_Ioc] at hz
  obtain ⟨m, ⟨h1, h2⟩, rfl⟩ := hz
  push_cast
  constructor
  · have := Nat.lt_floor_add_one N
    have : ((⌊N⌋₊ : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast h1
    linarith
  · exact (Nat.cast_le.2 h2).trans (Nat.floor_le (by linarith))

lemma sum_dyZ {E : Type*} [AddCommMonoid E] (N : ℝ) (F : ℤ → E) :
    ∑ z ∈ dyZ N, F z = ∑ m ∈ dyadic N, F (m : ℤ) :=
  Finset.sum_image (fun _ _ _ _ h => by exact_mod_cast h)

lemma Lnorm_dyZ (N : ℝ) (a : ℕ → ℂ) (l : ℝ) (s : ℝ) (conjQ : Bool) :
    Lnorm (dyZ N) (fun z => (if conjQ then (starRingEnd ℂ) (a z.toNat) else a z.toNat) *
      eAdd (s * (z * l))) = Real.sqrt (l2sq N a) := by
  unfold Lnorm l2sq
  rw [sum_dyZ]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [norm_mul, Kl.norm_eAdd, mul_one]
  cases conjQ <;> simp

lemma sqrt_abs_mul_nat (m n : ℕ) :
    Real.sqrt |((m : ℤ) : ℝ) * ((n : ℤ) : ℝ)| = Real.sqrt ((m : ℤ) : ℝ) * Real.sqrt ((n : ℤ) : ℝ) := by
  push_cast
  rw [abs_of_nonneg (by positivity), Real.sqrt_mul (by positivity)]

/-- **L7h**: per-modulus bound, statement level. -/
theorem modulus_bound (A : ℕ) : ∃ Kp : ℝ, 0 < Kp ∧ ∀ {D : SpectralFamily}, KuznetsovHyp D →
    ∀ {q : ℕ} {σ : SL2R} {μ : ℝ}, LichtmanCusp q σ μ → ∀ {N : ℝ}, 20 * ((A : ℝ) + 2) ≤ N →
    80 ≤ N → ∀ {c : ℕ}, 0 < c → (c : ℝ) ≤ N → q ∣ c → ∀ {K : ℝ}, 1 ≤ K → ∀ a : ℕ → ℂ,
    ‖∑ m ∈ dyadic N, ∑ n ∈ dyadic N, (starRingEnd ℂ) (a m) * a n *
        (kloostermanSum q σ σ m n c *
          plusTransform (ksKernel K) (4 * π * Real.sqrt |(m : ℝ) * n| / c))‖ ≤
      4 / π ^ 2 * (C7 * Real.sqrt (N / c) *
        (l2sq N a * Real.sqrt (p3Q Kp N A c (dyZ N).card))) := by
  obtain ⟨Kp, hKp, hB⟩ := Bh_p3 A
  refine ⟨Kp, hKp, ?_⟩
  intro D hKz q σ μ hcusp N hNA hN80 c hc hcN hdvd K hK a
  have hN0 : 0 < N := by linarith
  obtain ⟨l, hl⟩ := kloostermanSum_twist hcusp hc hdvd
  set α : ℤ → ℂ := fun z => (if true then (starRingEnd ℂ) (a z.toNat) else a z.toNat) *
    eAdd (1 * (z * l))
  set β : ℤ → ℂ := fun z => (if false then (starRingEnd ℂ) (a z.toNat) else a z.toNat) *
    eAdd ((-1) * (z * l))
  have hLα : Lnorm (dyZ N) α = Real.sqrt (l2sq N a) := Lnorm_dyZ N a l 1 true
  have hLβ : Lnorm (dyZ N) β = Real.sqrt (l2sq N a) := Lnorm_dyZ N a l (-1) false
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have heq : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, (starRingEnd ℂ) (a m) * a n *
        (kloostermanSum q σ σ m n c *
          plusTransform (ksKernel K) (4 * π * Real.sqrt |(m : ℝ) * n| / c)) =
      ((4 / π ^ 2 : ℝ) : ℂ) * Bh K c (dyZ N) α β := by
    unfold Bh
    rw [sum_dyZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [sum_dyZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hm0 : (0 : ℝ) < m := by
      have := (dyZ_bounds hN0.le (m : ℤ) (Finset.mem_image_of_mem _ hm)).1; push_cast at this; linarith
    have hn0 : (0 : ℝ) < n := by
      have := (dyZ_bounds hN0.le (n : ℤ) (Finset.mem_image_of_mem _ hn)).1; push_cast at this; linarith
    have hx : 4 * π * Real.sqrt |(m : ℝ) * n| / c = xmn c m n := by
      have := sqrt_abs_mul_nat m n
      push_cast at this
      unfold xmn; push_cast; rw [this]; ring
    have hxp : 0 < xmn c m n := xmn_pos hc (by exact_mod_cast hm0) (by exact_mod_cast hn0)
    rw [hx, plusTransform_ks_real hKz hK hxp, hl]
    simp only [α, β, if_true, Bool.false_eq_true, if_false, Int.toNat_natCast]
    ring_nf
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ((hB hNA hN80 hc hcN (dyZ_bounds hN0.le) hK α β).trans
    (le_of_eq ?_)) (by positivity)
  rw [hLα, hLβ, ← Real.sqrt_mul (by unfold l2sq; positivity), Real.sqrt_mul_self (by unfold l2sq; positivity)]

end Goldbach1745928.V7.Spectral.L7
