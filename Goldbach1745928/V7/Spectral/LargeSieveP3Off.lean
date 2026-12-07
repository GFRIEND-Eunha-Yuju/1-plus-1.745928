import Goldbach1745928.V7.Spectral.LargeSieveP3Sqrt
import Goldbach1745928.V7.Spectral.LargeSieveNSPPhase

/-!
# P3 leaf: the phase `Ψ x = κ x + β √x` (spec1)

`sqrt_sym`: `√· ∈ SymOn (J+1) (Ioo (N/4) (4N)) (2√N (J+1)!) (4/N)`.
`alpha_deriv`: `α x = Ψ (x+1) - Ψ x` has `‖α^{(i)}‖ ≤ |β| (8 (J+1)!/√N) (4/N)^i` on
`Ioo (N/4) (4N-1)`, `1 ≤ i ≤ J`.
-/

namespace Goldbach1745928.V7.Spectral.P3

open Nat NSP

theorem SymOn.shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : ℕ} {lo hi S D : ℝ} {f : ℝ → F} (h : SymOn J (Set.Ioo lo hi) S D f) :
    SymOn J (Set.Ioo (lo - 1) (hi - 1)) S D (fun x => f (x + 1)) := by
  have hmaps : Set.MapsTo (fun x : ℝ => x + 1) (Set.Ioo (lo - 1) (hi - 1)) (Set.Ioo lo hi) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨h.1.comp (contDiff_id.add contDiff_const).contDiffOn hmaps, fun x hx j hj => ?_⟩
  rw [iteratedDerivWithin_of_isOpen_eq_iterate isOpen_Ioo hx]
  have e : (fun x => f (x + 1)) = fun x => f (x - (-1)) := by funext y; ring_nf
  rw [e, iterate_deriv_comp_sub_const]
  have := h.2 (x - -1) (by simpa [sub_neg_eq_add] using hmaps hx) j hj
  rwa [iteratedDerivWithin_of_isOpen_eq_iterate isOpen_Ioo
    (by simpa [sub_neg_eq_add] using hmaps hx)] at this

theorem sqrt_sym {N : ℝ} (hN : 0 < N) (J : ℕ) :
    SymOn (J + 1) (Set.Ioo (N / 4) (4 * N)) (2 * Real.sqrt N * (J + 1)!) (4 / N)
      (fun x => Real.sqrt x) := by
  refine ⟨fun x hx => ?_, fun x hx j hj => ?_⟩
  · have : x ≠ 0 := by have := hx.1; have : 0 < N / 4 := by positivity
                       exact (by linarith : 0 < x).ne'
    exact (Real.contDiffAt_sqrt this).contDiffWithinAt
  refine (sqrt_deriv_bound hN j hx).trans ?_
  gcongr

/-- The phase `κ x + β √x`. -/
noncomputable def psi (κ β : ℝ) (x : ℝ) : ℝ := κ * x + β * Real.sqrt x

lemma psi_alpha (κ β : ℝ) :
    (fun x => psi κ β (x + 1) - psi κ β x) =
      fun x => κ + β * (Real.sqrt (x + 1) - Real.sqrt (x + 1 - 1)) := by
  funext x; simp only [psi, add_sub_cancel_right]; ring

theorem sqrtDiff_sym {N : ℝ} (hN : 0 < N) (J : ℕ) :
    SymOn J (Set.Ioo (N / 4) (4 * N - 1)) (2 * Real.sqrt N * (J + 1)! * (4 / N)) (4 / N)
      (fun x => Real.sqrt (x + 1) - Real.sqrt (x + 1 - 1)) := by
  have h := P3.SymOn.shift (SymOn.diff (sqrt_sym hN J))
  simpa using h

theorem alpha_deriv {N : ℝ} (hN : 0 < N) (J : ℕ) (κ β : ℝ) :
    ContDiffOn ℝ J (fun x => psi κ β (x + 1) - psi κ β x) (Set.Ioo (N / 4) (4 * N - 1)) ∧
    ∀ x ∈ Set.Ioo (N / 4) (4 * N - 1), ∀ i, 1 ≤ i → i ≤ J →
      ‖iteratedDerivWithin i (fun x => psi κ β (x + 1) - psi κ β x)
          (Set.Ioo (N / 4) (4 * N - 1)) x‖ ≤
        (|β| * (2 * Real.sqrt N * (J + 1)! * (4 / N))) * (4 / N) ^ i := by
  have hd := sqrtDiff_sym hN J
  rw [psi_alpha]
  refine ⟨contDiffOn_const.add (contDiffOn_const.mul hd.1), fun x hx i hi1 hiJ => ?_⟩
  rw [iteratedDerivWithin_const_add (by omega), iteratedDerivWithin_const_mul_field,
    norm_mul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd.2 x hx i hiJ) (abs_nonneg _)

lemma sqrt_succ_sub_le {N x : ℝ} (hN : 0 < N) (hx : N / 4 < x) :
    0 ≤ Real.sqrt (x + 1) - Real.sqrt x ∧ Real.sqrt (x + 1) - Real.sqrt x ≤ 1 / Real.sqrt N := by
  have hx0 : 0 < x := by linarith [(by positivity : 0 < N / 4)]
  have h1 : Real.sqrt x < Real.sqrt (x + 1) := Real.sqrt_lt_sqrt hx0.le (by linarith)
  have hprod : (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt (x + 1) + Real.sqrt x) = 1 := by
    have := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ x + 1)
    have := Real.sq_sqrt hx0.le
    nlinarith
  have hsN : Real.sqrt N < 2 * Real.sqrt x := by
    have : Real.sqrt N = 2 * Real.sqrt (N / 4) := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; ring
    rw [this]; have := Real.sqrt_lt_sqrt (by positivity) hx; linarith
  have hsN0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  refine ⟨by linarith, ?_⟩
  rw [le_div_iff₀ hsN0]
  nlinarith [Real.sqrt_nonneg x]

lemma iteratedDerivWithin_open_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) {f : ℝ → F} {x : ℝ} (hxU : x ∈ U)
    (hxV : x ∈ V) (i : ℕ) : iteratedDerivWithin i f U x = iteratedDerivWithin i f V x := by
  rw [iteratedDerivWithin_of_isOpen_eq_iterate hU hxU,
    iteratedDerivWithin_of_isOpen_eq_iterate hV hxV]

/-- **Non-stationary phase for `η(m) e(κ m + β √m)`**, general gap form: the Abel frequency
`α x = κ + β(√(x+1) - √x)` stays in `[j+δ, j+1-δ]` on the domain. -/
theorem psi_nsp' {N : ℝ} (hN : 0 < N) {J A : ℕ} (hA : A ≤ J) {lo hi Sη : ℝ}
    (hlo : N / 4 ≤ lo) (hhi : hi ≤ 4 * N - 1) {η : ℝ → ℂ}
    (hη : SymOn J (Set.Ioo lo hi) Sη (4 / N) η) (hSη : 0 ≤ Sη) {a b : ℤ} (hab : a ≤ b)
    (hla : lo + A ≤ a) (hbh : (b : ℝ) + A ≤ hi) (hηs : ∀ x, x ∉ Set.Ioo (a : ℝ) b → η x = 0)
    {κ β δ T : ℝ} {j : ℤ} (hδ : 0 < δ) (hT : 0 < T)
    (hβT : |β| * (2 * Real.sqrt N * (J + 1)! * (4 / N)) ≤ T)
    (hgap : ∀ x ∈ Set.Ioo lo hi, j + δ ≤ κ + β * (Real.sqrt (x + 1) - Real.sqrt x) ∧
      κ + β * (Real.sqrt (x + 1) - Real.sqrt x) ≤ j + 1 - δ) :
    ‖∑ m ∈ Finset.Icc a (b + A), η m * ePhase (psi κ β) m‖ ≤
      ((b : ℝ) + A - a + 1) * (Sη * ((J ! * (J ! * 2 ^ (J + 1)) / (4 * δ)) *
        (2 ^ A * (max 1 (J ! * ((T + T ^ J) * (2 * Real.pi) ^ J) / (4 * δ)) * (4 / N)))) ^ A) := by
  have hsub : Set.Ioo lo hi ⊆ Set.Ioo (N / 4) (4 * N - 1) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hαc, hαd⟩ := alpha_deriv hN J κ β
  have hD : (0 : ℝ) ≤ 4 / N := by positivity
  have hrm : ∀ x ∈ Set.Ioo lo hi, 4 * δ ≤ ‖rDen (psi κ β) x‖ := by
    intro x hx
    have hy : psi κ β (x + 1) - psi κ β x = κ + β * (Real.sqrt (x + 1) - Real.sqrt x) := by
      simp only [psi]; ring
    have := norm_cexp_sub_one_ge (y := psi κ β (x + 1) - psi κ β x) (k := j) hδ.le
      (by rw [hy]; exact (hgap x hx).1) (by rw [hy]; exact (hgap x hx).2)
    simpa [rDen] using this
  have hr := rDen_inv_sym isOpen_Ioo hD hT (by positivity : 0 < 4 * δ) (Ψ := psi κ β)
    (hαc.mono hsub) (fun x hx i hi1 hiJ => by
      rw [iteratedDerivWithin_open_congr isOpen_Ioo isOpen_Ioo hx (hsub hx)]
      exact (hαd x (hsub hx) i hi1 hiJ).trans
        (mul_le_mul_of_nonneg_right hβT (pow_nonneg hD i))) hrm
  have hη' := hη.mono hD le_rfl (le_mul_of_one_le_left hD
    (le_max_left 1 (J ! * ((T + T ^ J) * (2 * Real.pi) ^ J) / (4 * δ))))
  refine nsp_bound hA (by positivity) hSη (by positivity) hab hla hbh hη' hηs hr
    (fun x hx h => ?_)
  have := hrm x hx; rw [h, norm_zero] at this; linarith

/-- **Non-stationary phase for `η(m) e(κ m + β √m)`** when `κ` stays `δ + ρ` away from the
integers, `ρ ≥ |β|(√(x+1) - √x)` on the domain. -/
theorem psi_nsp {N : ℝ} (hN : 0 < N) {J A : ℕ} (hA : A ≤ J) {lo hi Sη : ℝ}
    (hlo : N / 4 ≤ lo) (hhi : hi ≤ 4 * N - 1) {η : ℝ → ℂ}
    (hη : SymOn J (Set.Ioo lo hi) Sη (4 / N) η) (hSη : 0 ≤ Sη) {a b : ℤ} (hab : a ≤ b)
    (hla : lo + A ≤ a) (hbh : (b : ℝ) + A ≤ hi) (hηs : ∀ x, x ∉ Set.Ioo (a : ℝ) b → η x = 0)
    {κ β δ T ρ : ℝ} {j : ℤ} (hδ : 0 < δ) (hT : 0 < T)
    (hβT : |β| * (2 * Real.sqrt N * (J + 1)! * (4 / N)) ≤ T)
    (hρ : ∀ x ∈ Set.Ioo lo hi, |β| * (Real.sqrt (x + 1) - Real.sqrt x) ≤ ρ)
    (hκ1 : j + δ + ρ ≤ κ) (hκ2 : κ ≤ j + 1 - δ - ρ) :
    ‖∑ m ∈ Finset.Icc a (b + A), η m * ePhase (psi κ β) m‖ ≤
      ((b : ℝ) + A - a + 1) * (Sη * ((J ! * (J ! * 2 ^ (J + 1)) / (4 * δ)) *
        (2 ^ A * (max 1 (J ! * ((T + T ^ J) * (2 * Real.pi) ^ J) / (4 * δ)) * (4 / N)))) ^ A) := by
  refine psi_nsp' (j := j) hN hA hlo hhi hη hSη hab hla hbh hηs hδ hT hβT (fun x hx => ?_)
  obtain ⟨h0, -⟩ := sqrt_succ_sub_le hN (by linarith [hx.1] : N / 4 < x)
  have hb : |β * (Real.sqrt (x + 1) - Real.sqrt x)| ≤ ρ := by
    rw [abs_mul, abs_of_nonneg h0]; exact hρ x hx
  constructor
  · linarith [neg_abs_le (β * (Real.sqrt (x + 1) - Real.sqrt x))]
  · linarith [le_abs_self (β * (Real.sqrt (x + 1) - Real.sqrt x))]

set_option linter.unusedVariables false in
/-- `psi_nsp'` with the constants collected: if `T ≤ K₀ δ`, `δ ≤ 1`, the bound is
`(b + A - a + 1) Sη (K/(δN))^A`. -/
theorem psi_nsp_K {J A : ℕ} (hJ : 1 ≤ J) (hA : A ≤ J) {K0 : ℝ} (hK0 : 1 ≤ K0) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℝ} (hN : 0 < N) {lo hi Sη : ℝ}
    (hlo : N / 4 ≤ lo) (hhi : hi ≤ 4 * N - 1) {η : ℝ → ℂ}
    (hη : SymOn J (Set.Ioo lo hi) Sη (4 / N) η) (hSη : 0 ≤ Sη) {a b : ℤ} (hab : a ≤ b)
    (hla : lo + A ≤ a) (hbh : (b : ℝ) + A ≤ hi) (hηs : ∀ x, x ∉ Set.Ioo (a : ℝ) b → η x = 0)
    {κ β δ : ℝ} {j : ℤ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hβT : |β| * (2 * Real.sqrt N * (J + 1)! * (4 / N)) ≤ K0 * δ)
    (hgap : ∀ x ∈ Set.Ioo lo hi, j + δ ≤ κ + β * (Real.sqrt (x + 1) - Real.sqrt x) ∧
      κ + β * (Real.sqrt (x + 1) - Real.sqrt x) ≤ j + 1 - δ),
    ‖∑ m ∈ Finset.Icc a (b + A), η m * ePhase (psi κ β) m‖ ≤
      ((b : ℝ) + A - a + 1) * (Sη * (K / (δ * N)) ^ A) := by
  set L := max 1 (J ! * ((K0 + K0 ^ J) * (2 * Real.pi) ^ J) / 4)
  refine ⟨J ! * (J ! * 2 ^ (J + 1)) * 2 ^ A * L, by positivity, ?_⟩
  intro N hN lo hi Sη hlo hhi η hη hSη a b hab hla hbh hηs κ β δ j hδ hδ1 hβT hgap
  have hT : 0 < K0 * δ := by positivity
  refine (psi_nsp' hN hA hlo hhi hη hSη hab hla hbh hηs hδ hT hβT hgap).trans ?_
  have hba : (0 : ℝ) ≤ (b : ℝ) + A - a + 1 := by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith [(A.cast_nonneg : (0 : ℝ) ≤ A)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ?_ A) hSη) hba
  have hTJ : (K0 * δ) + (K0 * δ) ^ J ≤ (K0 + K0 ^ J) * δ := by
    have : (K0 * δ) ^ J ≤ K0 ^ J * δ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hδ.le hδ1 (by omega)) (by positivity)
    nlinarith
  have hmax : max 1 (J ! * ((K0 * δ + (K0 * δ) ^ J) * (2 * Real.pi) ^ J) / (4 * δ)) ≤ L := by
    refine max_le_max le_rfl ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left hTJ
      (by positivity : (0 : ℝ) ≤ J ! * (2 * Real.pi) ^ J)
    nlinarith [Real.pi_pos]
  calc J ! * (J ! * 2 ^ (J + 1)) / (4 * δ) *
        (2 ^ A * (max 1 (J ! * ((K0 * δ + (K0 * δ) ^ J) * (2 * Real.pi) ^ J) / (4 * δ)) *
          (4 / N)))
      ≤ J ! * (J ! * 2 ^ (J + 1)) / (4 * δ) * (2 ^ A * (L * (4 / N))) := by gcongr
    _ = _ := by field_simp

end Goldbach1745928.V7.Spectral.P3
