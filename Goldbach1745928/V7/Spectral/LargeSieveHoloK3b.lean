import Goldbach1745928.V7.Spectral.LargeSieveHoloK3
import Goldbach1745928.V7.Spectral.LargeSieveHoloG

/-!
# Holomorphic strong large sieve, K3b: the weighted kernel on large moduli (owner: yuju)

For `γ > 64πN`, `holoKer = ∑_k w_k (k-1) (-1)^{k/2} J_{k-1}`; the `k = 2` term splits as
`besselRem 1 + x/2` (spec1's `remBlock_le`, `linBlock_le`), and for `k ≥ 4` the decaying
`remBlockD_proved` gives `(1/2)^{k-3}`, so the `k`-sum costs `16e`, uniformly in `K`.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

/-- The block functional `∑_{γ∈F} ∑∑ ā_m a_n γ⁻¹ S(m,n;γ) f(4π√|mn|/γ)`. -/
def hBlk (q : ℕ) (σ : SL2R) (N : ℝ) (a : ℕ → ℂ) (F : Finset (modulusSet q σ σ)) (f : ℝ → ℂ) : ℂ :=
  ∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
    ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
      f (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ))

variable {q : ℕ} {σ : SL2R} {N : ℝ} {a : ℕ → ℂ} {F : Finset (modulusSet q σ σ)}

lemma hBlk_add (f g : ℝ → ℂ) :
    hBlk q σ N a F (fun x => f x + g x) = hBlk q σ N a F f + hBlk q σ N a F g := by
  unfold hBlk; simp only [mul_add, Finset.sum_add_distrib]

lemma hBlk_smul (c : ℂ) (f : ℝ → ℂ) :
    hBlk q σ N a F (fun x => c * f x) = c * hBlk q σ N a F f := by
  unfold hBlk; simp only [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma hBlk_zero : hBlk q σ N a F (fun _ => 0) = 0 := by simp [hBlk]

lemma hBlk_sum (S : Finset ℕ) (f : ℕ → ℝ → ℂ) :
    hBlk q σ N a F (fun x => ∑ k ∈ S, f k x) = ∑ k ∈ S, hBlk q σ N a F (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hBlk_zero
  | insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    rw [hBlk_add, ih]

lemma holoWt_le_e (K : ℝ) (hK : 0 < K) (k : ℕ) : holoWt K k ≤ Real.exp 1 := by
  unfold holoWt
  have h1 : Real.exp (-1 / K) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 < 1 / K := by positivity
    rw [neg_div]; linarith)
  have h2 : Real.exp (-1 / K) ^ (k - 1) ≤ 1 := pow_le_one₀ (by positivity) h1
  have := Real.exp_pos 1
  nlinarith

lemma geom_finset_k (S : Finset ℕ) (hS : ∀ k ∈ S, 2 ≤ k) :
    ∑ k ∈ S, ((k - 1 : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ (k - 2)) ≤ 16 := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hs : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have ht : ∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k = 2 := by
    rw [tsum_coe_mul_geometric_of_norm_lt_one hr]; norm_num
  calc ∑ k ∈ S, ((k - 1 : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ (k - 2))
      ≤ ∑ k ∈ S, 8 * ((k : ℝ) * (1 / 2 : ℝ) ^ k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk2 := hS k hk
        have e : (1 / 2 : ℝ) ^ (k - 2) = 4 * (1 / 2) ^ k := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
          rw [show j + 2 - 2 = j by omega, pow_add]; ring
        rw [e]
        have : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
        have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
        nlinarith
    _ = 8 * ∑ k ∈ S, (k : ℝ) * (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
    _ ≤ 8 * 2 := by
        have := hs.sum_le_tsum S fun k _ => by positivity
        rw [ht] at this; linarith
    _ = 16 := by norm_num

lemma holo_term_split (k : ℕ) (hk : 2 ≤ k) (x : ℝ) :
    (-1 : ℂ) ^ (k / 2) * besselJ ((k : ℂ) - 1) x =
      (-1 : ℂ) ^ (k / 2) * besselRem (k - 1) x +
        (-1 : ℂ) ^ (k / 2) * (if k - 1 = 1 then ((x / 2 : ℝ) : ℂ) else 0) := by
  have e : ((k : ℂ) - 1) = ((k - 1 : ℕ) : ℂ) := by rw [Nat.cast_sub (by omega)]; simp
  rw [e, ← mul_add]
  unfold besselRem; ring

/-- Per-weight block bound on large moduli, decaying in `k`. -/
lemma holo_k_block (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      ∀ F : Finset (modulusSet q σ σ), (∀ γ ∈ F, 64 * Real.pi * N < (γ : ℝ)) →
      ∀ k : ℕ, 2 ≤ k →
        ‖hBlk q σ N a F (fun x => (-1 : ℂ) ^ (k / 2) * besselJ ((k : ℂ) - 1) x)‖ ≤
          2 * (1 / 2 : ℝ) ^ (k - 2) * (C * (1 + μ * N ^ (1 + δ)) * l2sq N a) := by
  obtain ⟨C2, hC2, H2⟩ := remBlock_le δ hδ hδ1
  obtain ⟨CD, hCD, HD⟩ := remBlockD_proved δ hδ hδ1
  obtain ⟨C3, hC3, H3⟩ := linBlock_le δ hδ hδ1
  refine ⟨C2 + CD + C3, by positivity, fun q σ μ hc N hN a F hF k hk => ?_⟩
  have hμ0 : 0 ≤ μ := by rw [lichtmanCusp_mu hc]; positivity
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
  have hN0 : 0 < N := by linarith
  set B := (1 + μ * N ^ (1 + δ)) * l2sq N a with hB
  have hB0 : 0 ≤ B := by positivity
  have hsg : ‖(-1 : ℂ) ^ (k / 2)‖ = 1 := by simp
  simp_rw [holo_term_split k hk]
  rw [hBlk_add, hBlk_smul, hBlk_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hsg, one_mul, one_mul]
  by_cases h2 : k = 2
  · subst h2
    have hR : ‖hBlk q σ N a F (besselRem (2 - 1))‖ ≤ C2 * B := by
      have := H2 q σ μ hc N hN 1 le_rfl a F hF
      simpa [hBlk, hB, mul_assoc] using this
    have hL : ‖hBlk q σ N a F (fun x => if 2 - 1 = 1 then ((x / 2 : ℝ) : ℂ) else 0)‖ ≤ C3 * B := by
      have := H3 q σ μ hc N hN a F hF
      simpa [hBlk, hB, mul_assoc] using this
    calc _ ≤ C2 * B + C3 * B := add_le_add hR hL
      _ ≤ 2 * ((C2 + CD + C3) * B) := by nlinarith
      _ = _ := by rw [hB]; norm_num; ring
  · have hk4 : 2 ≤ k - 1 := by
      omega
    have hne : k - 1 ≠ 1 := by omega
    have hR : ‖hBlk q σ N a F (besselRem (k - 1))‖ ≤
        (1 / 2 : ℝ) ^ (k - 1 - 2) * (CD * B) := by
      have := HD q σ μ hc N hN (k - 1) hk4 a F hF
      simp only [remW, Int.cast_natCast] at this
      simpa [hBlk, besselRem, hB, mul_assoc] using this
    have hL : hBlk q σ N a F (fun x => if k - 1 = 1 then ((x / 2 : ℝ) : ℂ) else 0) = 0 := by
      simp only [hne, if_false]; exact hBlk_zero
    rw [hL, norm_zero, add_zero]
    have e : (1 / 2 : ℝ) ^ (k - 2) = 2 * (1 / 2) ^ (k - 1 - 2) * (1 / 4) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      rw [show j + 3 - 2 = j + 1 by omega, show j + 3 - 1 - 2 = j by omega, pow_succ]; ring
    have hp : (0 : ℝ) ≤ (1 / 2) ^ (k - 1 - 2) := by positivity
    calc _ ≤ (1 / 2 : ℝ) ^ (k - 1 - 2) * (CD * B) := hR
      _ ≤ (1 / 2 : ℝ) ^ (k - 1 - 2) * ((C2 + CD + C3) * B) := by gcongr; linarith
      _ = 2 * (1 / 2 : ℝ) ^ (k - 2) * ((C2 + CD + C3) * B) := by rw [e]; ring
      _ = _ := by rw [hB]; ring

/-- **K3**: the weighted holomorphic kernel on large moduli `γ > 64πN`, uniformly in `K`. -/
theorem holoKer_large (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      ∀ F : Finset (modulusSet q σ σ), (∀ γ ∈ F, 64 * Real.pi * N < (γ : ℝ)) →
      ∀ K : ℝ, 1 ≤ K → ∀ n : ℕ,
        ‖hBlk q σ N a F (holoKer (holoS n) (holoWt K))‖ ≤
          C * (1 + μ * N ^ (1 + δ)) * l2sq N a := by
  obtain ⟨C, hC0, H⟩ := holo_k_block δ hδ hδ1
  refine ⟨16 * Real.exp 1 * C, by positivity, fun q σ μ hc N hN a F hF K hK n => ?_⟩
  have hμ0 : 0 ≤ μ := by rw [lichtmanCusp_mu hc]; positivity
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
  have hN0 : 0 < N := by linarith
  set B := C * (1 + μ * N ^ (1 + δ)) * l2sq N a with hB
  have hB0 : 0 ≤ B := by positivity
  have hE : hBlk q σ N a F (holoKer (holoS n) (holoWt K)) = ∑ k ∈ holoS n,
      (((holoWt K k * ((k - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
        hBlk q σ N a F (fun x => (-1 : ℂ) ^ (k / 2) * besselJ ((k : ℂ) - 1) x) := by
    unfold holoKer
    rw [hBlk_sum]
    exact Finset.sum_congr rfl fun k _ => hBlk_smul _ _
  rw [hE]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ k ∈ holoS n, ‖(((holoWt K k * ((k - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
      hBlk q σ N a F (fun x => (-1 : ℂ) ^ (k / 2) * besselJ ((k : ℂ) - 1) x)‖ ≤
      Real.exp 1 * B * (((k - 1 : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ (k - 2))) := by
    intro k hk
    have hk2 := (holoS_spec n k hk).2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (holoWt_nonneg K k) (Nat.cast_nonneg _))]
    have h1 := H q σ μ hc N hN a F hF k hk2
    have h2 := holoWt_le_e K (by linarith) k
    have h3 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (k - 2) := by positivity
    calc holoWt K k * ((k - 1 : ℕ) : ℝ) * ‖hBlk q σ N a F _‖
        ≤ holoWt K k * ((k - 1 : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ (k - 2) * B) := by
          gcongr
          · exact mul_nonneg (holoWt_nonneg K k) h3
      _ ≤ Real.exp 1 * ((k - 1 : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ (k - 2) * B) := by
          gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum]
  have hg := geom_finset_k (holoS n) fun k hk => (holoS_spec n k hk).2
  calc Real.exp 1 * B * _ ≤ Real.exp 1 * B * 16 := by gcongr
    _ = _ := by rw [hB]; ring

end Goldbach1745928.V7.Spectral
