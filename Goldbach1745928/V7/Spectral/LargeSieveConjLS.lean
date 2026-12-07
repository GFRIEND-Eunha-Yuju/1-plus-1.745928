import Goldbach1745928.V7.Spectral.LargeSieveConj
import Goldbach1745928.V7.Spectral.LargeSieveFrac

/-!
# Large sieve for Kloosterman fractions at a general cusp (owner: spec1)

If all lower-left entries of `σ⁻¹Γ₀(q)σ` lie in `qℤ` (true for Lichtman's cusps `∞` and
`1/s`), then for any finite family `S` of representatives `(γ, (a, d))` with `γ ≤ G`, the
points `d/γ` (and `a/γ`) are `q/G²`-spaced mod 1 and pairwise distinct, so

`∑_{(γ,p) ∈ S} |∑_{M<n≤M+N} b_n e(n p.2/γ)|² ≤ Λ(N, q/G²) ‖b‖²`.
-/

noncomputable section

open Finset AnalyticNumberTheory.LargeSieve

namespace Goldbach1745928.V7.Spectral

/-- Lower-left entries of `σ⁻¹Γ₀(q)σ` lie in `qℤ`. -/
def LowerLeftDvd (q : ℕ) (σ : SL2R) : Prop :=
  ∀ X : SL2R, InGamma0 q X → ∃ z : ℤ, ent (σ⁻¹ * X * σ) 1 0 = q * z

/-- An admissible family of representatives up to `G`. -/
def RepFamily (q : ℕ) (σ : SL2R) (G : ℝ) (S : Finset (Σ _ : ℝ, ℝ × ℝ)) : Prop :=
  ∀ x ∈ S, x.1 ≤ G ∧ x.2 ∈ doubleCosetReps q σ σ x.1

lemma abs_ge_of_dvd {q : ℕ} {z : ℤ} (hz : z ≠ 0) : (q : ℝ) ≤ |(q : ℝ) * z| := by
  rw [abs_mul, Nat.abs_cast]
  have : (1 : ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
  nlinarith [Nat.cast_nonneg (α := ℝ) q]

/-- Generic spacing from a separation statement. -/
lemma spaced_of_sep {q : ℕ} {G γ γ' x x' : ℝ} (hγ : 0 < γ) (hγ' : 0 < γ')
    (hG : γ ≤ G) (hG' : γ' ≤ G)
    (hsep : ∀ k : ℤ, ∃ z : ℤ, γ * x' - x * γ' + k * γ * γ' = q * z ∧
      (γ * x' - x * γ' + k * γ * γ' = 0 → False)) :
    (q : ℝ) / G ^ 2 ≤ distToInt (x / γ - x' / γ') := by
  apply le_distToInt_of_forall
  intro k
  obtain ⟨z, hz, h0⟩ := hsep k
  have hz0 : z ≠ 0 := by
    rintro rfl; exact h0 (by rw [hz]; simp)
  have heq : x / γ - x' / γ' - k = -(γ * x' - x * γ' + k * γ * γ') / (γ * γ') := by
    field_simp; ring
  rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos hγ hγ'), hz]
  have hGG : γ * γ' ≤ G ^ 2 := by nlinarith
  calc (q : ℝ) / G ^ 2 ≤ |(q : ℝ) * z| / G ^ 2 := by
        gcongr; exact abs_ge_of_dvd hz0
    _ ≤ |(q : ℝ) * z| / (γ * γ') := by gcongr

/-- The point `d/γ` of a representative. -/
def ptR (x : Σ _ : ℝ, ℝ × ℝ) : ℝ := x.2.2 / x.1
/-- The point `a/γ` of a representative. -/
def ptL (x : Σ _ : ℝ, ℝ × ℝ) : ℝ := x.2.1 / x.1

lemma lsSigma_eq {x y : Σ _ : ℝ, ℝ × ℝ} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y; simp only at h1 h2; subst h1; subst h2; rfl

/-- **Large sieve for the points `d/γ`.** -/
theorem conjLargeSieveR {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) {G : ℝ} (S : Finset (Σ _ : ℝ, ℝ × ℝ)) (hS : RepFamily q σ G S)
    (M : ℤ) (N : ℕ) (b : ℤ → ℂ) :
    ∑ x ∈ S, ‖∑ n ∈ Finset.Icc (M + 1) (M + N), charReal ((n : ℝ) * ptR x) * b n‖ ^ 2 ≤
      largeSieveBound N ((q : ℝ) / G ^ 2) *
        ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖b n‖ ^ 2 := by
  rcases S.eq_empty_or_nonempty with hSe | ⟨x0, hx0⟩
  · rw [hSe, Finset.sum_empty]
    refine mul_nonneg ?_ (Finset.sum_nonneg fun _ _ => by positivity)
    unfold largeSieveBound
    rcases eq_or_ne G 0 with hG | hG
    · simp [hG]
    · have : (0 : ℝ) < q := by exact_mod_cast hq
      have : (0 : ℝ) < G ^ 2 := by positivity
      positivity
  have hpos : ∀ x ∈ S, 0 < x.1 := fun x hx => (exists_of_mem_reps (hS x hx).2).1
  have hGpos : 0 < G := lt_of_lt_of_le (hpos x0 hx0) (hS x0 hx0).1
  have hδ : (0 : ℝ) < (q : ℝ) / G ^ 2 := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have key : ∀ x ∈ S, ∀ y ∈ S, ∀ k : ℤ, ∃ z : ℤ,
      x.1 * y.2.2 - x.2.2 * y.1 + k * x.1 * y.1 = q * z ∧
      (x.1 * y.2.2 - x.2.2 * y.1 + k * x.1 * y.1 = 0 → x = y) := by
    intro x hx y hy k
    obtain ⟨⟨X, hX, hXe⟩, h0⟩ := reps_sep_right hσ (hS x hx).2 (hS y hy).2 k
    obtain ⟨z, hz⟩ := hll X hX
    exact ⟨z, hXe ▸ hz, fun h => by
      obtain ⟨e1, e2, -⟩ := h0 h; exact lsSigma_eq e1 e2⟩
  have hinj : Set.InjOn ptR (S : Set (Σ _ : ℝ, ℝ × ℝ)) := by
    intro x hx y hy h
    obtain ⟨z, -, h0⟩ := key x hx y hy 0
    apply h0
    unfold ptR at h
    have := hpos x hx; have := hpos y hy
    rw [div_eq_div_iff (by linarith) (by linarith)] at h
    push_cast; linarith
  rw [← Finset.sum_image (f := fun t : ℝ =>
      ‖∑ n ∈ Finset.Icc (M + 1) (M + N), charReal ((n : ℝ) * t) * b n‖ ^ 2)
    (fun x hx y hy h => hinj hx hy h)]
  refine largeSievePrimal_wellSpaced M N hδ _ ?_ b
  intro u hu v hv huv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
  refine spaced_of_sep (hpos x hx) (hpos y hy) (hS x hx).1 (hS y hy).1
    (x := x.2.2) (x' := y.2.2) ?_
  intro k
  obtain ⟨z, hz, h0⟩ := key x hx y hy k
  exact ⟨z, hz, fun h => huv (by rw [h0 h])⟩

/-- **Large sieve for the points `a/γ`.** -/
theorem conjLargeSieveL {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) {G : ℝ} (S : Finset (Σ _ : ℝ, ℝ × ℝ)) (hS : RepFamily q σ G S)
    (M : ℤ) (N : ℕ) (b : ℤ → ℂ) :
    ∑ x ∈ S, ‖∑ n ∈ Finset.Icc (M + 1) (M + N), charReal ((n : ℝ) * ptL x) * b n‖ ^ 2 ≤
      largeSieveBound N ((q : ℝ) / G ^ 2) *
        ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖b n‖ ^ 2 := by
  rcases S.eq_empty_or_nonempty with hSe | ⟨x0, hx0⟩
  · rw [hSe, Finset.sum_empty]
    refine mul_nonneg ?_ (Finset.sum_nonneg fun _ _ => by positivity)
    unfold largeSieveBound
    rcases eq_or_ne G 0 with hG | hG
    · simp [hG]
    · have : (0 : ℝ) < q := by exact_mod_cast hq
      have : (0 : ℝ) < G ^ 2 := by positivity
      positivity
  have hpos : ∀ x ∈ S, 0 < x.1 := fun x hx => (exists_of_mem_reps (hS x hx).2).1
  have hGpos : 0 < G := lt_of_lt_of_le (hpos x0 hx0) (hS x0 hx0).1
  have hδ : (0 : ℝ) < (q : ℝ) / G ^ 2 := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have key : ∀ x ∈ S, ∀ y ∈ S, ∀ k : ℤ, ∃ z : ℤ,
      x.1 * y.2.1 - x.2.1 * y.1 + k * x.1 * y.1 = q * z ∧
      (x.1 * y.2.1 - x.2.1 * y.1 + k * x.1 * y.1 = 0 → x = y) := by
    intro x hx y hy k
    obtain ⟨⟨X, hX, hXe⟩, h0⟩ := reps_sep_left hσ (hS x hx).2 (hS y hy).2 k
    obtain ⟨z, hz⟩ := hll X hX
    exact ⟨z, hXe ▸ hz, fun h => by
      obtain ⟨e1, e2, -⟩ := h0 h; exact lsSigma_eq e1 e2⟩
  have hinj : Set.InjOn ptL (S : Set (Σ _ : ℝ, ℝ × ℝ)) := by
    intro x hx y hy h
    obtain ⟨z, -, h0⟩ := key x hx y hy 0
    apply h0
    unfold ptL at h
    have := hpos x hx; have := hpos y hy
    rw [div_eq_div_iff (by linarith) (by linarith)] at h
    push_cast; linarith
  rw [← Finset.sum_image (f := fun t : ℝ =>
      ‖∑ n ∈ Finset.Icc (M + 1) (M + N), charReal ((n : ℝ) * t) * b n‖ ^ 2)
    (fun x hx y hy h => hinj hx hy h)]
  refine largeSievePrimal_wellSpaced M N hδ _ ?_ b
  intro u hu v hv huv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
  refine spaced_of_sep (hpos x hx) (hpos y hy) (hS x hx).1 (hS y hy).1
    (x := x.2.1) (x' := y.2.1) ?_
  intro k
  obtain ⟨z, hz, h0⟩ := key x hx y hy k
  exact ⟨z, hz, fun h => huv (by rw [h0 h])⟩

end Goldbach1745928.V7.Spectral
