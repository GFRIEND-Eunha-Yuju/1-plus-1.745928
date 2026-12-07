import Goldbach1745928.V7.Lichtman.DispersionCS

/-!
# Lichtman Lemma 4.7 (Maynard II Lemma 6.10): split

`dispE1` factorises over `(q, e, f)`:
`E₁ = ∑_{q,e,f} Out(q,e,f) · ∑_{n₁} α_{n₁} Inn(q,e,f,n₁)` with
`Out = ∑_{s₂,r₂,n₂} c c' α_{n₂} 1_{(n₂,k₂)=1}/φ(k₂)` and
`Inn = ∑_{s₁,r₁} c c' 1_{(n₁,k₁)=1}/k₁ ∑_h ψ̂₀(hM/k₁) e(ah\overline{n₁}/k₁)`, `kᵢ = q·ef·sᵢrᵢ`.
Leaves: `E1OuterBound` (`|Out| ≪ N(log x)^k/(QEF)`, elementary) and `E1InnerBound`
(`∑_{q,e,f,n₁} |Inn|² ≪ N x^{-3ε}/(QEF)`: expand the square, `ℓ = hρ₁' - h'ρ₁`, `ℓ = 0` by
divisor counting, `ℓ ≠ 0` by the Weil bound). `lemma47_of_parts` (Cauchy–Schwarz) is proved.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- `Out(q,e,f)`. -/
def e1Out (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (N S R : ℝ) (q e f : ℕ) : ℂ :=
  ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R, ∑ n₂ ∈ dyadic N,
    if n₂.Coprime (q * (e * f) * (s₂ * r₂)) then
      ((c e s₂ * c' f r₂ * α n₂ : ℝ) : ℂ) / ((q * (e * f) * (s₂ * r₂)).totient : ℂ)
    else 0

/-- `Inn(q,e,f,n₁)`. -/
def e1Inn (c c' : ℕ → ℕ → ℝ) (a : ℤ) (M S R H : ℝ) (q e f n₁ : ℕ) : ℂ :=
  ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R,
    if n₁.Coprime (q * (e * f) * (s₁ * r₁)) then
      ((c e s₁ * c' f r₁ : ℝ) : ℂ) / ((q * (e * f) * (s₁ * r₁) : ℕ) : ℂ) *
        ∑ h ∈ hRange H,
          psiHat ((h : ℝ) * M / ((q * (e * f) * (s₁ * r₁) : ℕ) : ℝ)) *
            eC ((a : ℝ) * h * (invMod n₁ (q * (e * f) * (s₁ * r₁)) : ℝ) /
              ((q * (e * f) * (s₁ * r₁) : ℕ) : ℝ))
    else 0

theorem dispE1_eq_factor (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R H : ℝ) :
    dispE1 α c c' a N M Q E F S R H =
      ∑ q ∈ (dyadic Q).filter (fun q => q.Coprime a.natAbs), ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
        e1Out α c c' N S R q e f *
          ∑ n₁ ∈ dyadic N, (α n₁ : ℂ) * e1Inn c c' a M S R H q e f n₁ := by
  unfold dispE1 e1Out e1Inn
  apply sum_congr rfl; intro q _; apply sum_congr rfl; intro e _
  apply sum_congr rfl; intro f _
  set k : ℕ → ℕ → ℕ := fun s r => q * (e * f) * (s * r) with hk
  set Hs : ℕ → ℕ → ℕ → ℂ := fun s r n => ∑ h ∈ hRange H,
      psiHat ((h : ℝ) * M / ((k s r : ℕ) : ℝ)) *
        eC ((a : ℝ) * h * (invMod n (k s r) : ℝ) / ((k s r : ℕ) : ℝ)) with hHs
  set Aa : ℕ → ℕ → ℕ → ℂ := fun s r n => if n.Coprime (k s r) then
      (α n : ℂ) * (((c e s * c' f r : ℝ) : ℂ) / ((k s r : ℕ) : ℂ) * Hs s r n) else 0 with hAa
  set Bb : ℕ → ℕ → ℕ → ℂ := fun s r n => if n.Coprime (k s r) then
      ((c e s * c' f r * α n : ℝ) : ℂ) / ((k s r).totient : ℂ) else 0 with hBb
  have step1 : ∀ s₁ r₁ s₂ r₂,
      ((c e s₁ * c' f r₁ * c e s₂ * c' f r₂ : ℝ) : ℂ) /
          (((k s₂ r₂).totient * k s₁ r₁ : ℕ) : ℂ) *
        ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
          (if n₁.Coprime (k s₁ r₁) ∧ n₂.Coprime (k s₂ r₂) then
            ((α n₁ * α n₂ : ℝ) : ℂ) * Hs s₁ r₁ n₁ else 0) =
        (∑ n₁ ∈ dyadic N, Aa s₁ r₁ n₁) * (∑ n₂ ∈ dyadic N, Bb s₂ r₂ n₂) := by
    intro s₁ r₁ s₂ r₂
    rw [sum_mul_sum, mul_sum]
    apply sum_congr rfl; intro n₁ _
    rw [mul_sum]; apply sum_congr rfl; intro n₂ _
    simp only [hAa, hBb]
    by_cases h1 : n₁.Coprime (k s₁ r₁) <;> by_cases h2 : n₂.Coprime (k s₂ r₂)
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]
      push_cast
      ring
    · rw [if_neg (fun h => h2 h.2), if_neg h2, mul_zero, mul_zero]
    · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul, mul_zero]
    · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul, mul_zero]
  calc _ = ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
        (∑ n₁ ∈ dyadic N, Aa s₁ r₁ n₁) * (∑ n₂ ∈ dyadic N, Bb s₂ r₂ n₂) :=
        sum_congr rfl fun s₁ _ => sum_congr rfl fun r₁ _ => sum_congr rfl fun s₂ _ =>
          sum_congr rfl fun r₂ _ => step1 s₁ r₁ s₂ r₂
    _ = (∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ n₁ ∈ dyadic N, Aa s₁ r₁ n₁) *
        (∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R, ∑ n₂ ∈ dyadic N, Bb s₂ r₂ n₂) := by
        rw [sum_mul]; apply sum_congr rfl; intro s₁ _
        rw [sum_mul]; apply sum_congr rfl; intro r₁ _
        rw [mul_sum]; apply sum_congr rfl; intro s₂ _
        rw [mul_sum]
    _ = _ := by
        rw [mul_comm]
        congr 1
        rw [show (∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ n₁ ∈ dyadic N, Aa s₁ r₁ n₁) =
            ∑ n₁ ∈ dyadic N, ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, Aa s₁ r₁ n₁ from
          (sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm]
        apply sum_congr rfl; intro n₁ _
        refine Eq.trans ?_ (mul_sum _ _ _).symm
        apply sum_congr rfl; intro s₁ _
        refine Eq.trans ?_ (mul_sum _ _ _).symm
        apply sum_congr rfl; intro r₁ _
        simp only [hAa, hHs, hk]
        split_ifs <;> simp [mul_assoc]

/-- Triple Cauchy–Schwarz. -/
theorem cs3 {ι₁ ι₂ ι₃ : Type*} (A : Finset ι₁) (B : Finset ι₂) (C : Finset ι₃)
    (u v : ι₁ → ι₂ → ι₃ → ℝ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, u a b c * v a b c) ^ 2 ≤
      (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, u a b c ^ 2) * ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, v a b c ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq (A ×ˢ (B ×ˢ C)) (fun p => u p.1 p.2.1 p.2.2)
    (fun p => v p.1 p.2.1 p.2.2)
  simpa only [Finset.sum_product] using this

/-- Lemma 4.7, outer factor: `∑_{q,e,f} |Out|² ≪ N² x^{ε/2}/(QEF)` (elementary). -/
def E1OuterBound : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∀ c₀ : ℝ, 1 ≤ c₀ →
  ∃ K X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
  ∀ (N M Q E F S R : ℝ) (a : ℤ), CoreScales ε c₀ x N M Q E F S R a →
  ∀ (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ), CoreCoeffs x a α β γ c c' →
    ∑ q ∈ (dyadic Q).filter (fun q => q.Coprime a.natAbs), ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
      ‖e1Out α c c' N S R q e f‖ ^ 2 ≤ K * N ^ 2 * x ^ (ε / 2) / (Q * E * F)

/-- Lemma 4.7, inner factor: `∑_{q,e,f} ∑_{n₁∼N} |Inn|² ≪ N/(QEF x^{3ε})`.
WARNING: not provable by the Weil bound in the needed range (off-diagonal needs
`(QD)^{5/2}(SR)^3 N ≤ x^2`, not implied by Lichtman (4.3)–(4.4)); kept only as a statement.
Lemma 4.7 must instead be proved with Weil over the `q`-sum (notes/sinb2.md). -/
def E1InnerBound : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∀ c₀ : ℝ, 1 ≤ c₀ →
  ∃ K X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
  ∀ (N M Q E F S R : ℝ) (a : ℤ), CoreScales ε c₀ x N M Q E F S R a →
  ∀ (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ), CoreCoeffs x a α β γ c c' →
    ∑ q ∈ (dyadic Q).filter (fun q => q.Coprime a.natAbs), ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
      ∑ n₁ ∈ dyadic N, ‖e1Inn c c' a M S R (dispH1 ε x M Q E F S R) q e f n₁‖ ^ 2 ≤
        K * N / (Q * E * F * x ^ (3 * ε))

/-- `|∑_{n∼N} α_n z_n|² ≤ 2N ∑ |z_n|²` for 1-bounded real `α`, `N ≥ 1`. -/
theorem norm_sum_dyadic_sq_le {N : ℝ} (hN : 1 ≤ N) (α : ℕ → ℝ) (hα : ∀ n, |α n| ≤ 1)
    (z : ℕ → ℂ) :
    ‖∑ n ∈ dyadic N, (α n : ℂ) * z n‖ ^ 2 ≤ 2 * N * ∑ n ∈ dyadic N, ‖z n‖ ^ 2 := by
  have h1 : ‖∑ n ∈ dyadic N, (α n : ℂ) * z n‖ ≤ ∑ n ∈ dyadic N, ‖z n‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hα n))
  have h2 := sq_sum_le_card_mul_sum_sq (s := dyadic N) (f := fun n => ‖z n‖)
  have hc : ((dyadic N).card : ℝ) ≤ 2 * N := by
    have := card_dyadic_le (show (0 : ℝ) ≤ N by linarith); linarith
  have h0 : 0 ≤ ∑ n ∈ dyadic N, ‖z n‖ := sum_nonneg fun _ _ => norm_nonneg _
  calc _ ≤ (∑ n ∈ dyadic N, ‖z n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ => sq_nonneg _)

/-- **Lemma 4.7 from its two factors** (Cauchy–Schwarz in `(q, e, f)`). -/
theorem lemma47_of_parts (hO : E1OuterBound) (hI : E1InnerBound) : Lemma47 := by
  obtain ⟨ε₁, hε₁, HO⟩ := hO
  obtain ⟨ε₂, hε₂, HI⟩ := hI
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro ε hε hεlt c₀ hc₀
  obtain ⟨K₁, X₁, h1⟩ := HO ε hε (lt_of_lt_of_le hεlt (min_le_left _ _)) c₀ hc₀
  obtain ⟨K₂, X₂, h2⟩ := HI ε hε (lt_of_lt_of_le hεlt (min_le_right _ _)) c₀ hc₀
  refine ⟨Real.sqrt (2 * max K₁ 0 * max K₂ 0), max (max X₁ X₂) 1, ?_⟩
  intro x hx N M Q E F S R a hs α β γ c c' hcf
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hO := h1 x (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx) N M Q E F S R a
    hs α β γ c c' hcf
  have hI := h2 x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx) N M Q E F S R a
    hs α β γ c c' hcf
  have hN := hs.hN
  have hP : 0 < Q * E * F := by
    have := hs.hQ; have := hs.hE; have := hs.hF; positivity
  have hx0 : 0 < x := by linarith
  set t := x ^ (ε / 2) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hx1 (by linarith)
  have e3 : x ^ (3 * ε) = t ^ 6 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num; ring_nf
  have e1 : x ^ ε = t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  rw [e3] at hI
  set Qf := (dyadic Q).filter (fun q => q.Coprime a.natAbs) with hQf
  set u : ℕ → ℕ → ℕ → ℝ := fun q e f => ‖e1Out α c c' N S R q e f‖ with hu
  set v : ℕ → ℕ → ℕ → ℝ := fun q e f =>
    ‖∑ n₁ ∈ dyadic N, (α n₁ : ℂ) * e1Inn c c' a M S R (dispH1 ε x M Q E F S R) q e f n₁‖
    with hv
  have htri : ‖dispE1 α c c' a N M Q E F S R (dispH1 ε x M Q E F S R)‖ ≤
      ∑ q ∈ Qf, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, u q e f * v q e f := by
    rw [dispE1_eq_factor]
    refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
    rw [norm_mul]
  have hcs := cs3 Qf (dyadic E) (dyadic F) u v
  have hvb : ∑ q ∈ Qf, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, v q e f ^ 2 ≤
      2 * N * ∑ q ∈ Qf, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
        ∑ n₁ ∈ dyadic N, ‖e1Inn c c' a M S R (dispH1 ε x M Q E F S R) q e f n₁‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun q _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun f _ => norm_sum_dyadic_sq_le hN α hcf.hα _
  set K₁' := max K₁ 0
  set K₂' := max K₂ 0
  have hA : ∑ q ∈ Qf, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, u q e f ^ 2 ≤
      K₁' * N ^ 2 * t / (Q * E * F) := by
    refine hO.trans ?_
    gcongr
    exact le_max_left _ _
  have hB : ∑ q ∈ Qf, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, v q e f ^ 2 ≤
      2 * N * (K₂' * N / (Q * E * F * t ^ 6)) := by
    refine hvb.trans ?_
    gcongr
    refine hI.trans ?_
    gcongr
    exact le_max_left _ _
  have hS0 : 0 ≤ ∑ q ∈ Qf, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, u q e f * v q e f :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hK1 : 0 ≤ K₁' := le_max_right _ _
  have hK2 : 0 ≤ K₂' := le_max_right _ _
  have hsq : ‖dispE1 α c c' a N M Q E F S R (dispH1 ε x M Q E F S R)‖ ^ 2 ≤
      (Real.sqrt (2 * K₁' * K₂') * N ^ 2 / (Q * E * F * x ^ ε)) ^ 2 := by
    rw [e1, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hB0 : 0 ≤ ∑ q ∈ Qf, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, v q e f ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    calc _ ≤ (∑ q ∈ Qf, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, u q e f * v q e f) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ _ := hcs
      _ ≤ (K₁' * N ^ 2 * t / (Q * E * F)) * (2 * N * (K₂' * N / (Q * E * F * t ^ 6))) :=
          mul_le_mul hA hB hB0 (by positivity)
      _ = 2 * K₁' * K₂' * (N ^ 2) ^ 2 / ((Q * E * F) ^ 2 * (t ^ 2) ^ 2) * (1 / t) := by
          field_simp
      _ ≤ 2 * K₁' * K₂' * (N ^ 2) ^ 2 / ((Q * E * F) ^ 2 * (t ^ 2) ^ 2) * 1 := by
          gcongr
          exact div_le_one_of_le₀ ht1 (by linarith)
      _ = _ := by ring
  have hR0 : 0 ≤ Real.sqrt (2 * K₁' * K₂') * N ^ 2 / (Q * E * F * x ^ ε) := by positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR0 two_ne_zero).mp hsq

end

end Goldbach1745928.V7.Lichtman
