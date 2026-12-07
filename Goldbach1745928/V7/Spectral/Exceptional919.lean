import Goldbach1745928.V7.Spectral.ExceptionalLower
import Goldbach1745928.V7.Spectral.ExceptionalTq

/-!
# Lichtman (9.19) (owner: spec2)

`level_919`: one level `q` of (9.18), with `φ = w(·Y)`:
`∑_j Y^{2t_j}|∑ b_n ρ_{j∞}(n)|² ≤ (‖G_q‖ + (C_r(1+log Y) + 34C_v)(C_M+4C_H+C_E)(1+N^{1+ε}/q)‖b‖²)/c`.
-/

noncomputable section

open Complex Finset ComplexConjugate MeasureTheory
open scoped ENNReal Classical

namespace Goldbach1745928.V7.Spectral

set_option maxHeartbeats 1000000 in
theorem level_919 {D : SpectralFamily} (hKS : KimSarnakHyp D) {T : BesselTransforms}
    (hKI : KuznetsovIdentity D T) {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) {c sgn Y0 : ℝ} (hc : 0 < c)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hlow : ∀ Y : ℝ, 0 < Y → Y ≤ Y0 → ∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
        (T.hat (fun x => w (x / Y)) (t * I)).im = 0 ∧
        c * Y ^ (-2 * t) ≤ sgn * (T.hat (fun x => w (x / Y)) (t * I)).re)
    {B Cr Cv : ℝ} (hB : ∀ Y : ℝ, 0 < Y → BesselBumpClass B Y (fun x => w (x / Y)))
    (hCr : ∀ X : ℝ, 0 < X → ∀ f, BesselBumpClass B X f →
      (∀ r : ℝ, ‖T.hat f r‖ ≤ Cr * (1 + |Real.log X|) / (1 + X) ∧
        ‖T.check f r‖ ≤ Cr * (1 + |Real.log X|) / (1 + X)) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ‖T.tilde f ℓ‖ ≤ Cr * (1 + |Real.log X|) / (1 + X)))
    (hCv : ∀ X : ℝ, 0 < X → ∀ f, BesselBumpClass B X f →
      (∀ r : ℝ, max (2 * X) 1 ≤ |r| →
        ‖T.hat f r‖ ≤ Cv * (|r| ^ (-(5 / 2 : ℝ)) + X / |r| ^ 3) ∧
        ‖T.check f r‖ ≤ Cv * (|r| ^ (-(5 / 2 : ℝ)) + X / |r| ^ 3)) ∧
      (∀ ℓ : ℕ, max (2 * X) 1 ≤ (ℓ : ℝ) →
        ‖T.tilde f ℓ‖ ≤ Cv * ((ℓ : ℝ) ^ (-(5 / 2 : ℝ)) + X / (ℓ : ℝ) ^ 3)))
    (hCr0 : 0 ≤ Cr) (hCv0 : 0 ≤ Cv) {CM CH CE ε : ℝ} (hCM0 : 0 ≤ CM) (hCH0 : 0 ≤ CH)
    (hCE0 : 0 ≤ CE)
    (hCM : ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
        ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
            ‖∑ n ∈ dyadic N, a n * (D q).ρ j σ n‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ ≤
          CM * K ^ 2 * (1 + μ * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2)
    (hCH : ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      ∀ G : Finset (Σ k : ℕ, Fin ((D q).holoDim k)),
        ∑ p ∈ G.filter (fun p => Even p.1 ∧ 2 ≤ p.1 ∧ (p.1 : ℝ) ≤ K),
            ((p.1 - 1).factorial : ℝ) / (4 * Real.pi) ^ (p.1 - 1) *
              ‖∑ n ∈ dyadic N, a n * holoCoef (D q) σ p n‖ ^ 2 ≤
          CH * K ^ 2 * (1 + μ * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2)
    (hCE : ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
        ∑ c, ∫⁻ r in Set.Icc (-K) K,
            ENNReal.ofReal (‖∑ n ∈ dyadic N, a n * (D q).eis c σ n r‖ ^ 2) ≤
          ENNReal.ofReal (CE * K ^ 2 * (1 + μ * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2))
    {q : ℕ} (hq : 1 ≤ q) {Y : ℝ} (hY2 : 2 ≤ Y) (hYY0 : 1 / Y ≤ Y0) {N : ℝ} (hN : 1 ≤ N)
    (b : ℕ → ℂ) (hsum : Summable (excTerm (D q) Y N b)) :
    ∑' j, excTerm (D q) Y N b j ≤
      (sgn * (∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
          conj (b m) * b n * kloostermanSide q 1 1 m n (fun x => w (x * Y))).re +
        (Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE) *
          (1 + 1 / q * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖b n‖ ^ 2) / c := by
  set Y' := 1 / Y with hY'def
  have hY0 : 0 < Y := by linarith
  have hY' : 0 < Y' := by positivity
  have hY'h : Y' ≤ 1 / 2 := by
    rw [hY'def]; exact one_div_le_one_div_of_le (by norm_num) hY2
  have hφ : (fun x => w (x / Y')) = fun x => w (x * Y) := by
    funext x; rw [hY'def]; congr 1; field_simp
  have hcusp := LichtmanCusp.infty q hq
  have hσ : IsScalingMatrix q 1 := (lichtmanCusp_facts hcusp).2.2
  have hkuz := kuznetsov_bilinear hKI hq hσ (kuzTest_scale hw hsupp hY') N b
  rw [hφ] at hkuz
  obtain ⟨sH, sM, iE, hid⟩ := hkuz
  set l2 := ∑ n ∈ dyadic N, ‖b n‖ ^ 2
  have hl2 : 0 ≤ l2 := by positivity
  set V := 1 / (q : ℝ) * N ^ (1 + ε)
  have hV : 0 ≤ V := by positivity
  have hbump := hB Y' hY'
  rw [hφ] at hbump
  have hlogY : |Real.log Y'| = Real.log Y := by
    rw [hY'def, one_div, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
  have h1 : ∀ r : ℝ, ‖T.hat (fun x => w (x * Y)) r‖ ≤ Cr * (1 + Real.log Y) := by
    intro r
    have := ((hCr Y' hY' _ hbump).1 r).1
    rw [hlogY] at this
    have hx : (1 + Real.log Y) / (1 + Y') ≤ 1 + Real.log Y := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Y)]
    calc _ ≤ Cr * (1 + Real.log Y) / (1 + Y') := this
      _ = Cr * ((1 + Real.log Y) / (1 + Y')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx hCr0
  have hmax2 : ∀ x : ℝ, 1 ≤ x → max (2 * Y') 1 ≤ x := fun x hx => max_le (by linarith) hx
  have h2 : ∀ r : ℝ, 1 ≤ |r| → ‖T.hat (fun x => w (x * Y)) r‖ ≤
      2 * Cv / (|r| ^ 2 * Real.sqrt |r|) := fun r hr =>
    ((hCv Y' hY' _ hbump).1 r (hmax2 _ hr)).1.trans
      (bessel_tail hCv0 hY'.le (by linarith) hr)
  have h3 : ∀ ℓ : ℕ, 1 ≤ ℓ → ‖T.tilde (fun x => w (x * Y)) ℓ‖ ≤
      2 * Cv / ((ℓ : ℝ) ^ 2 * Real.sqrt ℓ) := by
    intro ℓ hℓ
    have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    exact ((hCv Y' hY' _ hbump).2 ℓ (hmax2 _ hℓ')).trans
      (bessel_tail hCv0 hY'.le (by linarith) hℓ')
  have hA0 : 0 ≤ Cr * (1 + Real.log Y) :=
    mul_nonneg hCr0 (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Y)])
  obtain ⟨hreg, hrest⟩ := spec_rest (D q) T 1 b (fun x => w (x * Y)) hA0
    (by positivity : 0 ≤ 2 * Cv) hCM0 hCH0 hCE0 hV h1 h2 h3
    (fun K hK F => by
      have := hCM q 1 (1 / q) hcusp K hK N (by linarith) b F
      calc _ ≤ CM * K ^ 2 * (1 + 1 / q * N ^ (1 + ε)) * l2 := this
        _ = _ := by ring)
    (fun K hK G => by
      have := hCH q 1 (1 / q) hcusp K hK N (by linarith) b G
      calc _ ≤ CH * K ^ 2 * (1 + 1 / q * N ^ (1 + ε)) * l2 := this
        _ = _ := by ring)
    (fun K hK => by
      have := hCE q 1 (1 / q) hcusp K hK N (by linarith) b
      calc _ ≤ ENNReal.ofReal (CE * K ^ 2 * (1 + 1 / q * N ^ (1 + ε)) * l2) := this
        _ = _ := by congr 1; ring)
    sH iE
  have hlow' : ∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
      (T.hat (fun x => w (x * Y)) (t * I)).im = 0 ∧
      c * Y ^ (2 * t) ≤ sgn * (T.hat (fun x => w (x * Y)) (t * I)).re := by
    intro t ht0 ht
    have := hlow Y' hY' hYY0 t ht0 ht
    rw [hφ] at this
    refine ⟨this.1, le_of_eq_of_le ?_ this.2⟩
    rw [hY'def, one_div, Real.inv_rpow hY0.le, show -2 * t = -(2 * t) by ring,
      Real.rpow_neg hY0.le, inv_inv]
  have hid' : ((1 / (2 * Real.pi) : ℂ) * ∑' p, holoB (D q) T 1 N b (fun x => w (x * Y)) p
      + (1 / Real.pi : ℂ) * ∑ c, ∫ r, eisB (D q) T 1 N b (fun x => w (x * Y)) c r)
      + ∑' j, maassB (D q) T 1 N b (fun x => w (x * Y)) j =
        ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
          conj (b m) * b n * kloostermanSide q 1 1 m n (fun x => w (x * Y)) := by
    rw [← hid]; ring
  have hL := level_lower (D q) (hKS.exceptional_bound q hq) T b _ hY0 hc hsgn hlow' sM hsum
    hreg hrest hid'
  refine hL.trans ?_
  apply div_le_div_of_nonneg_right _ hc.le
  have hS : 0 ≤ CM + 4 * CH + CE := by positivity
  have hRR : (2 * Cv + 16 * (2 * Cv)) * (4 * (CH * l2)) * (1 + V) +
      (Cr * (1 + Real.log Y) + 16 * (2 * Cv)) * (CE * l2) * (1 + V) +
      (Cr * (1 + Real.log Y) + 16 * (2 * Cv)) * (CM * l2) * (1 + V) ≤
      (Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE) * (1 + V) * l2 := by
    have h1V : 0 ≤ (1 + V) * l2 := by positivity
    have e : (2 * Cv + 16 * (2 * Cv)) * (4 * (CH * l2)) * (1 + V) +
        (Cr * (1 + Real.log Y) + 16 * (2 * Cv)) * (CE * l2) * (1 + V) +
        (Cr * (1 + Real.log Y) + 16 * (2 * Cv)) * (CM * l2) * (1 + V) =
        ((34 * Cv) * (4 * CH) + (Cr * (1 + Real.log Y) + 32 * Cv) * CE +
          (Cr * (1 + Real.log Y) + 32 * Cv) * CM) * ((1 + V) * l2) := by ring
    rw [e, show (Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE) * (1 + V) * l2 =
      ((Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE)) * ((1 + V) * l2) by ring]
    apply mul_le_mul_of_nonneg_right _ h1V
    nlinarith [mul_nonneg hA0 hCH0, mul_nonneg hCv0 hCE0, mul_nonneg hCv0 hCM0]
  linarith

lemma bilin_indC {N : ℝ} {N1 : ℕ} (h2 : N1 ≤ ⌊2 * N⌋₊) (f : ℕ → ℕ → ℂ) :
    ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (indC ⌊N⌋₊ N1 m) * indC ⌊N⌋₊ N1 n * f m n =
      ∑ m ∈ Ioc ⌊N⌋₊ N1, ∑ n ∈ Ioc ⌊N⌋₊ N1, f m n := by
  have hsub : Ioc ⌊N⌋₊ N1 ⊆ dyadic N := Finset.Ioc_subset_Ioc_right h2
  have hz : ∀ k ∈ dyadic N, k ∉ Ioc ⌊N⌋₊ N1 → indC ⌊N⌋₊ N1 k = 0 := fun k _ hk => by
    unfold indC; rw [if_neg (by rwa [Finset.mem_Ioc] at hk)]
  have ho : ∀ k ∈ Ioc ⌊N⌋₊ N1, indC ⌊N⌋₊ N1 k = 1 := fun k hk => by
    unfold indC; rw [if_pos (Finset.mem_Ioc.mp hk)]
  rw [← Finset.sum_subset hsub fun m _ hm => Finset.sum_eq_zero fun n _ => by
    rw [hz m (by assumption) hm]; simp]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.sum_subset hsub fun n hn hn' => by rw [hz n hn hn']; simp]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [ho m hm, ho n hn]; simp

lemma l2_indC {N : ℝ} (hN : 1 ≤ N) {N1 : ℕ} (h2 : N1 ≤ ⌊2 * N⌋₊) :
    ∑ n ∈ dyadic N, ‖indC ⌊N⌋₊ N1 n‖ ^ 2 ≤ 2 * N := by
  have hsub : Ioc ⌊N⌋₊ N1 ⊆ dyadic N := Finset.Ioc_subset_Ioc_right h2
  rw [← Finset.sum_subset hsub fun k _ hk => by
    unfold indC; rw [if_neg (by rwa [Finset.mem_Ioc] at hk)]; simp]
  rw [Finset.sum_congr rfl fun k hk => by
    unfold indC; rw [if_pos (Finset.mem_Ioc.mp hk)]]
  simp only [norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
  have hfl : N < ⌊N⌋₊ + 1 := Nat.lt_floor_add_one N
  have hfl2 : (N1 : ℝ) ≤ 2 * N :=
    (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))
  rcases Nat.lt_or_ge N1 ⌊N⌋₊ with h | h
  · rw [Nat.sub_eq_zero_of_le h.le]; push_cast; linarith
  · rw [Nat.cast_sub h]; linarith

set_option maxHeartbeats 2000000 in
/-- **Lichtman (9.19)**: `S(Q,Y,N,1_{(N,N₁]}) ≪_ε (QNY)^ε (Q + N + Y) N`. -/
theorem excS_919 {D : SpectralFamily} (hK : KuznetsovHyp D) (hKS : KimSarnakHyp D)
    (hM : MaassLS D) (hH : HoloLS D) (hE : EisLS D) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ Q N Y : ℝ, 1 ≤ Q → 1 ≤ N → 1 ≤ Y →
      ∀ N1 : ℕ, ⌊N⌋₊ < N1 → N1 ≤ ⌊2 * N⌋₊ →
        excS D Q Y N (indC ⌊N⌋₊ N1) ≤ C * (Q * N * Y) ^ ε * (Q + N + Y) * N := by
  intro ε hε
  set δ := ε / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨CM0, hCM⟩ := hM δ hδ
  obtain ⟨CH0, hCH⟩ := hH δ hδ
  obtain ⟨CE0, hCE⟩ := hE δ hδ
  obtain ⟨T, hBB, hKI⟩ := hK.kuznetsov
  obtain ⟨w, hw, hwsupp, -, Y0, hY0, c, hc, sgn, hsgn, hlow⟩ := hBB.exceptionalLower
  obtain ⟨B, hB⟩ := besselBump_scale hw hwsupp
  obtain ⟨Cr0, hCr⟩ := hBB.real B
  obtain ⟨Cv0, hCv⟩ := hBB.veryLarge B
  obtain ⟨CT, hCT, hTl⟩ := T_levels hw hwsupp δ hδ
  obtain ⟨CL, hCL⟩ := excS_LS hKS hM ε hε
  set CM := max CM0 0
  set CH := max CH0 0
  set CE := max CE0 0
  set Cr := max Cr0 0
  set Cv := max Cv0 0
  have hCM0 : 0 ≤ CM := le_max_right _ _
  have hCH0 : 0 ≤ CH := le_max_right _ _
  have hCE0 : 0 ≤ CE := le_max_right _ _
  have hCr0 : 0 ≤ Cr := le_max_right _ _
  have hCv0 : 0 ≤ Cv := le_max_right _ _
  have hmax : ∀ {C0 : ℝ} {x : ℝ}, 0 ≤ x → C0 * x ≤ max C0 0 * x := fun hx =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  set Yt := max 2 (1 / Y0)
  have hYt : 1 ≤ Yt := le_trans (by norm_num) (le_max_left _ _)
  set K1 := (Cr * (1 + 1 / δ) + 34 * Cv) * (CM + 4 * CH + CE)
  have hK1 : 0 ≤ K1 := by positivity
  refine ⟨CT / c + 32 * K1 / c + 2 * max CL 0 * Yt, ?_⟩
  intro Q N Y hQ hN hY N1 h1 h2
  have hQ0 : 0 < Q := by linarith
  have hN0 : 0 < N := by linarith
  have hY0' : 0 < Y := by linarith
  set P := (Q * N * Y) ^ ε
  have hP1 : 1 ≤ P := Real.one_le_rpow (by nlinarith [mul_le_mul hQ hN zero_le_one (by linarith)])
    hε.le
  have hNY1 : 1 ≤ N * Y := by nlinarith
  have hPNY : (N * Y) ^ δ ≤ P := by
    calc (N * Y) ^ δ ≤ (N * Y) ^ ε := Real.rpow_le_rpow_of_exponent_le hNY1 (by simp [δ]; linarith)
      _ ≤ P := by
        apply Real.rpow_le_rpow (by positivity) _ hε.le
        rw [mul_assoc]; nlinarith
  set b := indC ⌊N⌋₊ N1
  have hl2 := l2_indC hN h2
  have hl20 : 0 ≤ ∑ n ∈ dyadic N, ‖b n‖ ^ 2 := by positivity
  have hRHS0 : 0 ≤ (Q + N + Y) * N := by positivity
  by_cases hcase : Yt ≤ Y
  · have hY2 : 2 ≤ Y := (le_max_left _ _).trans hcase
    have hYY0 : 1 / Y ≤ Y0 := by
      rw [div_le_iff₀ hY0']
      have := (le_max_right 2 (1 / Y0)).trans hcase
      rw [div_le_iff₀ hY0] at this; linarith
    have hper : ∀ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊, ∑' j, excTerm (D q) Y N b j ≤
        (‖∑ m ∈ Ioc ⌊N⌋₊ N1, ∑ n ∈ Ioc ⌊N⌋₊ N1,
            kloostermanSide q 1 1 (m : ℤ) (n : ℤ) (fun x => w (x * Y))‖ +
          (Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE) *
            (1 + N ^ (1 + δ) / Q) * (2 * N)) / c := by
      intro q hq
      obtain ⟨hq1, hqQ⟩ := mem_levels hQ0.le hq
      have hL := level_919 hKS hKI hw hwsupp hc hsgn hlow hB (fun X hX f hf => by
          obtain ⟨ha, hb⟩ := hCr X hX f hf
          refine ⟨fun r => ⟨(ha r).1.trans ?_, (ha r).2.trans ?_⟩, fun ℓ hℓ => (hb ℓ hℓ).trans ?_⟩ <;>
          · rw [mul_div_assoc, mul_div_assoc]; exact hmax (by positivity))
        (fun X hX f hf => by
          obtain ⟨ha, hb⟩ := hCv X hX f hf
          refine ⟨fun r hr => ⟨(ha r hr).1.trans (hmax (by positivity)),
            (ha r hr).2.trans (hmax (by positivity))⟩,
            fun ℓ hℓ => (hb ℓ hℓ).trans (hmax (by positivity))⟩)
        hCr0 hCv0 hCM0 hCH0 hCE0
        (fun q σ μ hc K hK N hN a F => (hCM q σ μ hc K hK N hN a F).trans (weak_max_le
          (by have := (lichtmanCusp_facts hc).2.1; rw [this]; positivity) (by positivity)))
        (fun q σ μ hc K hK N hN a G => (hCH q σ μ hc K hK N hN a G).trans (weak_max_le
          (by have := (lichtmanCusp_facts hc).2.1; rw [this]; positivity) (by positivity)))
        (fun q σ μ hc K hK N hN a => (hCE q σ μ hc K hK N hN a).trans
          (ENNReal.ofReal_le_ofReal (weak_max_le
            (by have := (lichtmanCusp_facts hc).2.1; rw [this]; positivity) (by positivity))))
        hq1 hY2 hYY0 hN b (excTerm_summable hKS hM hq1 hY N (by linarith) b)
      refine hL.trans (div_le_div_of_nonneg_right ?_ hc.le)
      rw [bilin_indC h2]
      refine add_le_add ((le_abs_self _).trans (abs_sgn_re_le hsgn _)) ?_
      have hlog : 0 ≤ Real.log Y := Real.log_nonneg hY
      have hV : 1 / (q : ℝ) * N ^ (1 + δ) ≤ N ^ (1 + δ) / Q := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (by positivity) hQ0 hqQ.le
      gcongr
    have hT := hTl (Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊) N Y hN hY N1 h1 h2
    set R := (Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE) *
      (1 + N ^ (1 + δ) / Q) * (2 * N)
    unfold excS
    refine (Finset.sum_le_sum hper).trans ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard := card_levels (Q := Q) hQ0.le
    have hR0 : 0 ≤ R := by
      have : 0 ≤ Real.log Y := Real.log_nonneg hY
      positivity
    have hYd : 1 ≤ Y ^ δ := Real.one_le_rpow hY hδ.le
    have hNd : 1 ≤ N ^ δ := Real.one_le_rpow hN hδ.le
    have hlogY : 1 + Real.log Y ≤ (1 + 1 / δ) * Y ^ δ := by
      have := Real.log_le_rpow_div hY0'.le hδ
      rw [add_mul, one_mul, one_div_mul_eq_div]; linarith
    have hA : Cr * (1 + Real.log Y) + 34 * Cv ≤ (Cr * (1 + 1 / δ) + 34 * Cv) * Y ^ δ := by
      have := mul_le_mul_of_nonneg_left hlogY hCr0
      nlinarith [mul_le_mul_of_nonneg_left hYd hCv0]
    have hQN : Q * (1 + N ^ (1 + δ) / Q) ≤ N ^ δ * (Q + N) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hQ0.ne', Real.rpow_add hN0, Real.rpow_one]
      nlinarith
    have hcR : ((Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊).card : ℝ) * R ≤ 32 * K1 * (P * ((Q + N + Y) * N)) := by
      calc ((Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊).card : ℝ) * R ≤ 16 * Q * R :=
            mul_le_mul_of_nonneg_right hcard hR0
        _ = 32 * (Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE) *
              (Q * (1 + N ^ (1 + δ) / Q)) * N := by simp only [R]; ring
        _ ≤ 32 * ((Cr * (1 + 1 / δ) + 34 * Cv) * Y ^ δ) * (CM + 4 * CH + CE) *
              (N ^ δ * (Q + N)) * N := by gcongr
        _ = 32 * K1 * ((N * Y) ^ δ * ((Q + N) * N)) := by
              rw [Real.mul_rpow hN0.le hY0'.le]; simp only [K1]; ring
        _ ≤ 32 * K1 * (P * ((Q + N + Y) * N)) := by
              have : (Q + N) * N ≤ (Q + N + Y) * N := by nlinarith
              have := mul_le_mul hPNY this (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left this (by positivity)
    have hTT : ∑ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊, ‖∑ m ∈ Ioc ⌊N⌋₊ N1, ∑ n ∈ Ioc ⌊N⌋₊ N1,
        kloostermanSide q 1 1 (m : ℤ) (n : ℤ) (fun x => w (x * Y))‖ ≤ CT * (P * ((Q + N + Y) * N)) := by
      refine hT.trans ?_
      rw [mul_assoc]
      gcongr
      nlinarith
    rw [div_le_iff₀ hc]
    have h3 : 0 ≤ 2 * max CL 0 * Yt * P * (Q + N + Y) * N * c := by
      have := le_max_right CL 0; positivity
    calc _ ≤ CT * (P * ((Q + N + Y) * N)) + 32 * K1 * (P * ((Q + N + Y) * N)) := add_le_add hTT hcR
      _ = (CT / c + 32 * K1 / c) * P * (Q + N + Y) * N * c := by field_simp
      _ ≤ _ := by nlinarith
  · push Not at hcase
    have hL := hCL Q N Y hQ (by linarith) hY b
    have hY7 : Y ^ (7 / 32 : ℝ) ≤ Yt := by
      calc Y ^ (7 / 32 : ℝ) ≤ Y := by
            have := Real.rpow_le_rpow_of_exponent_le hY (by norm_num : (7 / 32 : ℝ) ≤ 1)
            rwa [Real.rpow_one] at this
        _ ≤ Yt := hcase.le
    have hNe : N ^ ε ≤ P := by
      apply Real.rpow_le_rpow hN0.le _ hε.le
      nlinarith [mul_le_mul hQ hY zero_le_one (by linarith)]
    have hNe1 : 1 ≤ N ^ ε := Real.one_le_rpow hN hε.le
    have hQN : Q + N ^ (1 + ε) ≤ P * (Q + N + Y) := by
      rw [Real.rpow_add hN0, Real.rpow_one]
      nlinarith
    have hCL0 := le_max_right CL 0
    calc excS D Q Y N b ≤ CL * Y ^ (7 / 32 : ℝ) * (Q + N ^ (1 + ε)) * l2sq N b := hL
      _ ≤ max CL 0 * Y ^ (7 / 32 : ℝ) * (Q + N ^ (1 + ε)) * l2sq N b := by
          have : 0 ≤ Y ^ (7 / 32 : ℝ) * (Q + N ^ (1 + ε)) * l2sq N b := by
            unfold l2sq; positivity
          nlinarith [le_max_left CL 0]
      _ ≤ max CL 0 * Yt * (P * (Q + N + Y)) * (2 * N) := by
          unfold l2sq; gcongr
      _ = 2 * max CL 0 * Yt * P * (Q + N + Y) * N := by ring
      _ ≤ _ := by
          have : 0 ≤ (CT / c + 32 * K1 / c) * P * (Q + N + Y) * N := by positivity
          nlinarith

end Goldbach1745928.V7.Spectral
