import Goldbach1745928.V7.Spectral.LargeSieveHoloK1d
import Goldbach1745928.V7.Spectral.LargeSieveL7Small

/-!
# Holomorphic strong large sieve, K1e: one small modulus at the Lichtman cusps (owner: yuju)

Same glue as spec1's `modulus_bound` / `small_modulus_bound` (explicit twist
`kloostermanSum_twist`, `dyZ`, `p3Q_le`), for the kernel `holoKer (holoS n) (holoWt K)`:
`‖∑∑ ā_m a_n S_{σσ}(m,n;c) holoKer(4π√|mn|/c)‖ ≤ C N √τ(c) ‖a‖²` for `c ≤ N^{1-ε}`, `q ∣ c`.
-/

noncomputable section

open Real Finset

namespace Goldbach1745928.V7.Spectral.HK1

open L7 P3

theorem holo_small_modulus {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C N0 : ℝ, 0 < C ∧ ∀ {q : ℕ} {σ : SL2R} {μ : ℝ}, LichtmanCusp q σ μ → ∀ {N : ℝ}, N0 ≤ N →
    ∀ {c : ℕ}, 0 < c → (c : ℝ) ≤ N ^ (1 - ε) → q ∣ c → ∀ {K : ℝ}, 1 ≤ K → ∀ n : ℕ,
    (n : ℝ) * (Real.exp (-1 / K) ^ 2) ^ n ≤ 1 → ∀ a : ℕ → ℂ,
    ‖∑ m ∈ dyadic N, ∑ n' ∈ dyadic N, (starRingEnd ℂ) (a m) * a n' *
        (kloostermanSum q σ σ m n' c *
          holoKer (holoS n) (holoWt K) (4 * π * Real.sqrt |(m : ℝ) * n'| / c))‖ ≤
      C * N * Real.sqrt (c.divisors.card) * l2sq N a := by
  set A : ℕ := ⌈3 / ε⌉₊
  have hεA : 3 ≤ ε * (A + 1) := by
    have h : 3 / ε ≤ A := Nat.le_ceil _
    have : 3 ≤ ε * A := by rw [div_le_iff₀ hε] at h; linarith
    nlinarith
  obtain ⟨Kp, hKp, hB⟩ := Bk_bound A
  refine ⟨CK * Real.sqrt (Cq Kp A) + 1, max (20 * ((A : ℝ) + 2)) 80,
    add_pos_of_nonneg_of_pos (mul_nonneg CK_nonneg (Real.sqrt_nonneg _)) one_pos, ?_⟩
  intro q σ μ hcusp N hN c hc hcN hdvd K hK n hn a
  have hNA : 20 * ((A : ℝ) + 2) ≤ N := le_of_max_le_left hN
  have hN80 : 80 ≤ N := le_of_max_le_right hN
  have hN0 : 0 < N := by linarith
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hcN' : (c : ℝ) ≤ N := hcN.trans (by
    calc N ^ (1 - ε) ≤ N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = N := Real.rpow_one N)
  obtain ⟨l, hl⟩ := kloostermanSum_twist hcusp hc hdvd
  set α : ℤ → ℂ := fun z => (if true then (starRingEnd ℂ) (a z.toNat) else a z.toNat) *
    eAdd (1 * (z * l))
  set β : ℤ → ℂ := fun z => (if false then (starRingEnd ℂ) (a z.toNat) else a z.toNat) *
    eAdd ((-1) * (z * l))
  have hLα : Lnorm (dyZ N) α = Real.sqrt (l2sq N a) := Lnorm_dyZ N a l 1 true
  have hLβ : Lnorm (dyZ N) β = Real.sqrt (l2sq N a) := Lnorm_dyZ N a l (-1) false
  have heq : ∑ m ∈ dyadic N, ∑ n' ∈ dyadic N, (starRingEnd ℂ) (a m) * a n' *
        (kloostermanSum q σ σ m n' c *
          holoKer (holoS n) (holoWt K) (4 * π * Real.sqrt |(m : ℝ) * n'| / c)) =
      Bk n K c (dyZ N) α β := by
    unfold Bk
    rw [sum_dyZ]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [sum_dyZ]
    refine Finset.sum_congr rfl fun n' hn' => ?_
    have hx : 4 * π * Real.sqrt |(m : ℝ) * n'| / c = xmn c m n' := by
      have := sqrt_abs_mul_nat m n'
      push_cast at this
      unfold xmn; push_cast; rw [this]; ring
    rw [hx, hl]
    simp only [α, β, if_true, Bool.false_eq_true, if_false, Int.toNat_natCast]
    ring_nf
  rw [heq]
  have h := hB hNA hN80 hc hcN' (dyZ_bounds hN0.le) hK n hn α β
  rw [hLα, hLβ, ← Real.sqrt_mul (by unfold l2sq; positivity),
    Real.sqrt_mul_self (by unfold l2sq; positivity)] at h
  refine h.trans ?_
  clear h heq hLα hLβ hl
  clear_value α β
  have hQ := p3Q_le (L := (dyZ N).card) hKp hN0 hc
    (p3_small_cond (by linarith) hε1 hεA hcN (card_dyZ_le (by linarith)))
  have hl2 : 0 ≤ l2sq N a := Finset.sum_nonneg (fun _ _ => by positivity)
  have hτ : 0 ≤ (c.divisors.card : ℝ) := Nat.cast_nonneg _
  have hCq : 0 ≤ Cq Kp A := by unfold Cq; positivity
  have hs : Real.sqrt (N / c) * Real.sqrt (p3Q Kp N A c (dyZ N).card) ≤
      Real.sqrt (Cq Kp A) * (N * Real.sqrt (c.divisors.card)) := by
    rw [← Real.sqrt_mul (by positivity)]
    calc Real.sqrt (N / c * p3Q Kp N A c (dyZ N).card)
        ≤ Real.sqrt (N / c * (Cq Kp A * c * N * c.divisors.card)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hQ (by positivity))
      _ = Real.sqrt (Cq Kp A * (N ^ 2 * c.divisors.card)) := by
          congr 1; field_simp
      _ = _ := by
          rw [Real.sqrt_mul hCq, Real.sqrt_mul (by positivity), Real.sqrt_sq hN0.le]
  have hCK := CK_nonneg
  calc CK * Real.sqrt (N / c) * (l2sq N a * Real.sqrt (p3Q Kp N A c (dyZ N).card))
      = CK * l2sq N a * (Real.sqrt (N / c) * Real.sqrt (p3Q Kp N A c (dyZ N).card)) := by ring
    _ ≤ CK * l2sq N a * (Real.sqrt (Cq Kp A) * (N * Real.sqrt (c.divisors.card))) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ (CK * Real.sqrt (Cq Kp A) + 1) * N * Real.sqrt (c.divisors.card) * l2sq N a := by
        have : 0 ≤ N * Real.sqrt (c.divisors.card) * l2sq N a := by positivity
        nlinarith

end Goldbach1745928.V7.Spectral.HK1
