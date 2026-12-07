import Goldbach1745928.V7.Spectral.ExceptionalCases

/-!
# Lichtman Theorem 9.1 (DI Theorem 5): exceptional spectrum at fixed level (owner: spec2)

`exceptional_fixedLevel_proved`: from `KuznetsovHyp`, `KimSarnakHyp` and the spectral large
sieve (DI Theorem 2 = Lichtman Theorem 8.2) in its three parts `MaassLS`, `HoloLS`,
`EisLS`, for the cusps of `LichtmanCusp`:
`∑_{λ_j<1/4} X^{2t_j} |∑_{n∼N} a_n ρ_{j𝔞}(n)|² ≪_ε (1 + log q)
  (1 + (μNX)^θ)(1 + (μN^{1+ε})^{1-θ}) ‖a_N‖²`, `θ = 7/32`.

The factor `1 + log q` is not in Lichtman's statement: for the regular spectrum with
`|r| < 1` only (8.8) is available, `|φ̂(r)| ≪ 1 + |log Y|` with `Y = 8πN/q` (see
`notes/spec2.md`, math issue 1).
-/

noncomputable section

open Complex Finset ComplexConjugate MeasureTheory
open scoped ENNReal Classical

namespace Goldbach1745928.V7.Spectral

/-- Lichtman Theorem 8.2 (DI Theorem 2), Maass part: the statement of
`spectralLargeSieve_maass` (`maassLin`, `l2sq` unfolded), in the weak form
`Cε K² (1 + μN^{1+ε})` proved by spec1 (DI have `K² + μN^{1+ε}`). -/
def MaassLS (D : SpectralFamily) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
    ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
      ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
          ‖∑ n ∈ dyadic N, a n * (D q).ρ j σ n‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ ≤
        Cε * K ^ 2 * (1 + μ * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2

/-- Lichtman Theorem 8.2 (DI Theorem 2), holomorphic part:
`∑_{k ≤ K even} Γ(k)/(4π)^{k-1} ∑_j |∑_{n∼N} a_n n^{-(k-1)/2} ψ_{jk}(𝔞,n)|²
  ≪_ε K² (1 + μN^{1+ε}) ‖a_N‖²` (weak form). -/
def HoloLS (D : SpectralFamily) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
    ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
    ∀ G : Finset (Σ k : ℕ, Fin ((D q).holoDim k)),
      ∑ p ∈ G.filter (fun p => Even p.1 ∧ 2 ≤ p.1 ∧ (p.1 : ℝ) ≤ K),
          ((p.1 - 1).factorial : ℝ) / (4 * Real.pi) ^ (p.1 - 1) *
            ‖∑ n ∈ dyadic N, a n * holoCoef (D q) σ p n‖ ^ 2 ≤
        Cε * K ^ 2 * (1 + μ * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2

/-- Lichtman Theorem 8.2 (DI Theorem 2), Eisenstein part:
`∑_𝔠 ∫_{-K}^{K} |∑_{n∼N} a_n n^{ir} φ_{𝔠𝔞n}(1/2+ir)|² dr ≪_ε K² (1 + μN^{1+ε}) ‖a_N‖²`
(lower Lebesgue integral: no measurability of the abstract `eis` is assumed). -/
def EisLS (D : SpectralFamily) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
    ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      ∑ c, ∫⁻ r in Set.Icc (-K) K,
          ENNReal.ofReal (‖∑ n ∈ dyadic N, a n * (D q).eis c σ n r‖ ^ 2) ≤
        ENNReal.ofReal (Cε * K ^ 2 * (1 + μ * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2)

/-- Replacing a constant by `max C 0` in a weak large-sieve bound. -/
lemma weak_max_le {C K V L : ℝ} (hV : 0 ≤ V) (hL : 0 ≤ L) :
    C * K ^ 2 * (1 + V) * L ≤ max C 0 * K ^ 2 * (1 + V) * L := by
  have : 0 ≤ K ^ 2 * (1 + V) * L := by positivity
  have h := mul_le_mul_of_nonneg_right (le_max_left C 0) this
  calc C * K ^ 2 * (1 + V) * L = C * (K ^ 2 * (1 + V) * L) := by ring
    _ ≤ max C 0 * (K ^ 2 * (1 + V) * L) := h
    _ = _ := by ring

lemma kloostermanSide_zero {q : ℕ} {σ : SL2R} {μ : ℝ} (hc : LichtmanCusp q σ μ)
    {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hsupp : Function.support w ⊆ Set.Icc 1 2)
    {N : ℝ} (hN : 0 < N) (m n : ℕ) (hm : m ∈ dyadic N) (hn : n ∈ dyadic N) :
    kloostermanSide q σ σ m n (fun x => w (x / (8 * Real.pi * μ * N))) = 0 := by
  obtain ⟨hq, hμ, _⟩ := lichtmanCusp_facts hc
  have hμ0 : 0 < μ := by rw [hμ]; have : (0 : ℝ) < q := by exact_mod_cast hq
                         positivity
  unfold kloostermanSide
  refine (tsum_congr fun γ => ?_).trans tsum_zero
  have hγ := modulus_ge_inv_mu hc γ.2
  have hγ0 : 0 < (γ : ℝ) := lt_of_lt_of_le (by positivity) hγ
  have hm2 : (m : ℝ) ≤ 2 * N := by
    have := (Finset.mem_Ioc.mp hm).2
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
  have hn2 : (n : ℝ) ≤ 2 * N := by
    have := (Finset.mem_Ioc.mp hn).2
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
  have hsq : Real.sqrt (|((m : ℤ) : ℝ) * ((n : ℤ) : ℝ)|) ≤ 2 * N := by
    rw [Real.sqrt_le_left (by positivity)]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  have hx : 4 * Real.pi * Real.sqrt (|((m : ℤ) : ℝ) * ((n : ℤ) : ℝ)|) / γ ≤
      8 * Real.pi * μ * N := by
    rw [div_le_iff₀ hγ0]
    have h1 : 1 ≤ μ * γ := by
      have := (div_le_iff₀ hμ0).mp hγ; linarith
    have h8 : 0 ≤ 8 * Real.pi * N := by positivity
    calc 4 * Real.pi * Real.sqrt (|((m : ℤ) : ℝ) * ((n : ℤ) : ℝ)|)
        ≤ 4 * Real.pi * (2 * N) := by gcongr
      _ = 8 * Real.pi * N * 1 := by ring
      _ ≤ 8 * Real.pi * N * (μ * γ) := mul_le_mul_of_nonneg_left h1 h8
      _ = _ := by ring
  dsimp only
  rw [scale_eq_zero_of_le hw hsupp (by positivity) hx, mul_zero]

lemma abs_log_le_log_q {q : ℕ} (hq : 1 ≤ q) {N : ℝ} (hN : 1 ≤ N)
    (hY : 8 * Real.pi * (1 / q) * N ≤ 1 / 2) :
    |Real.log (8 * Real.pi * (1 / q) * N)| ≤ Real.log q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hY0 : 0 < 8 * Real.pi * (1 / q) * N := by positivity
  rw [abs_of_neg (Real.log_neg hY0 (by linarith)), ← Real.log_inv]
  apply Real.log_le_log (by positivity)
  rw [inv_le_comm₀ hY0 hq0]
  have : (1 : ℝ) / q ≤ 8 * Real.pi * (1 / q) * N := by
    have h8 : (1 : ℝ) ≤ 8 * Real.pi * N := by nlinarith [Real.pi_gt_three]
    calc (1 : ℝ) / q = 1 * (1 / q) := by ring
      _ ≤ 8 * Real.pi * N * (1 / q) := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = _ := by ring
  simpa using this

set_option maxHeartbeats 1000000 in
/-- **Lichtman Theorem 9.1** (DI Theorem 5), `θ = 7/32`, with an extra factor `1 + log q`
(math issue 1 in `notes/spec2.md`). -/
theorem exceptional_fixedLevel_proved {D : SpectralFamily} (hK : KuznetsovHyp D)
    (hKS : KimSarnakHyp D) (hM : MaassLS D) (hH : HoloLS D) (hE : EisLS D) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ N X : ℝ, 1 ≤ N → 1 ≤ X → ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
        ∑ j ∈ F.filter (fun j => (D q).IsExceptional j),
            X ^ (2 * ((D q).κ j).im) * ‖∑ n ∈ dyadic N, a n * (D q).ρ j σ n‖ ^ 2 ≤
          Cε * (1 + Real.log q) * (1 + (μ * N * X) ^ (7 / 32 : ℝ)) *
            (1 + (μ * N ^ (1 + ε)) ^ (1 - 7 / 32 : ℝ)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2 := by
  intro ε hε
  have hε' : 0 < ε * (1 - 7 / 32) := by positivity
  obtain ⟨CM0, hCM⟩ := hM _ hε'
  obtain ⟨CH0, hCH⟩ := hH _ hε'
  obtain ⟨CE0, hCE⟩ := hE _ hε'
  obtain ⟨T, hBB, hKI⟩ := hK.kuznetsov
  obtain ⟨w, hw, hwsupp, -, Y0, hY0, c, hc, sgn, hsgn, hlow⟩ := hBB.exceptionalLower
  obtain ⟨B, hB⟩ := besselBump_scale hw hwsupp
  obtain ⟨Cr0, hCr⟩ := hBB.real B
  obtain ⟨Cv0, hCv⟩ := hBB.veryLarge B
  set CM := max CM0 0
  set CH := max CH0 0
  set CE := max CE0 0
  set Cr := max Cr0 0
  set Cv := max Cv0 0
  set Y1 := min Y0 (1 / 2)
  have hY1 : 0 < Y1 := lt_min hY0 (by norm_num)
  have hY1' : Y1 ≤ 1 := (min_le_right _ _).trans (by norm_num)
  set KA := CM * (8 * Real.pi / Y1 + 1)
  set KB := 8 * Real.pi / c * ((Cr + 34 * Cv) * (CM + 4 * CH + CE))
  refine ⟨KA + KB, ?_⟩
  intro q σ μ hcusp N X hN hX a F
  obtain ⟨hq, hμ, hσ⟩ := lichtmanCusp_facts hcusp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hN0 : 0 < N := by linarith
  have hX0 : 0 < X := by linarith
  have hKSq : ∀ j, ((D q).κ j).im ≤ 7 / 64 := hKS.exceptional_bound q hq
  set l2 := ∑ n ∈ dyadic N, ‖a n‖ ^ 2
  have hl2 : 0 ≤ l2 := by positivity
  set V := μ * N ^ (1 + ε * (1 - 7 / 32))
  have hV : 0 ≤ V := by positivity
  set P := (μ * N * X) ^ (7 / 32 : ℝ)
  set Q := (μ * N ^ (1 + ε)) ^ (1 - 7 / 32 : ℝ)
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hCM0 : 0 ≤ CM := le_max_right _ _
  have hCH0 : 0 ≤ CH := le_max_right _ _
  have hCE0 : 0 ≤ CE := le_max_right _ _
  have hCr0 : 0 ≤ Cr := le_max_right _ _
  have hCv0 : 0 ≤ Cv := le_max_right _ _
  have hKA : 0 ≤ KA := by positivity
  have hKB : 0 ≤ KB := by positivity
  have hRHS0 : 0 ≤ (1 + P) * (1 + Q) * l2 := by positivity
  have hmax : ∀ {C0 : ℝ} {x : ℝ}, 0 ≤ x → C0 * x ≤ max C0 0 * x := fun hx =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  have hMmax : ∀ K : ℝ, 1 ≤ K → ∀ F : Finset (D q).MaassIdx,
      ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
        ‖∑ n ∈ dyadic N, a n * (D q).ρ j σ n‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ ≤
          CM * (K ^ 2 * (1 + V)) * l2 := by
    intro K hK F
    refine (hCM q σ μ hcusp K hK N (by linarith) a F).trans ?_
    calc CM0 * K ^ 2 * (1 + μ * N ^ (1 + ε * (1 - 7 / 32))) * l2
        = CM0 * (K ^ 2 * (1 + V) * l2) := by ring
      _ ≤ CM * (K ^ 2 * (1 + V) * l2) := hmax (by positivity)
      _ = _ := by ring
  by_cases hcase : 8 * Real.pi * μ * N ≤ Y1
  · -- case B
    set Y := 8 * Real.pi * μ * N with hYdef
    have hY : 0 < Y := by positivity
    have hYhalf : Y ≤ 1 / 2 := hcase.trans (min_le_right _ _)
    have hbump := hB Y hY
    have hkuz := kuznetsov_bilinear_zero hKI hq hσ (kuzTest_scale hw hwsupp hY) N a
      (fun m hm n hn => kloostermanSide_zero hcusp hw hwsupp hN0 m n hm hn)
    have hlowY := hlow Y hY (hcase.trans (min_le_left _ _))
    have hlogY : |Real.log Y| ≤ Real.log q := by
      have := abs_log_le_log_q hq hN (by rw [← hμ]; exact hYhalf)
      rwa [← hμ] at this
    have h1 : ∀ r : ℝ, ‖T.hat (fun x => w (x / Y)) r‖ ≤ Cr * (1 + Real.log q) := by
      intro r
      have := ((hCr Y hY _ hbump).1 r).1
      have hx : (1 + |Real.log Y|) / (1 + Y) ≤ 1 + Real.log q := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [abs_nonneg (Real.log Y)]
      calc _ ≤ Cr0 * (1 + |Real.log Y|) / (1 + Y) := this
        _ = Cr0 * ((1 + |Real.log Y|) / (1 + Y)) := by ring
        _ ≤ Cr * ((1 + |Real.log Y|) / (1 + Y)) := hmax (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hx hCr0
    have hmax2 : ∀ x : ℝ, 1 ≤ x → max (2 * Y) 1 ≤ x := fun x hx =>
      max_le (by linarith) hx
    have h2 : ∀ r : ℝ, 1 ≤ |r| → ‖T.hat (fun x => w (x / Y)) r‖ ≤
        2 * Cv / (|r| ^ 2 * Real.sqrt |r|) := by
      intro r hr
      have := ((hCv Y hY _ hbump).1 r (hmax2 _ hr)).1
      refine this.trans ((hmax (by positivity)).trans ?_)
      exact bessel_tail hCv0 hY.le (by linarith) hr
    have h3 : ∀ ℓ : ℕ, 1 ≤ ℓ → ‖T.tilde (fun x => w (x / Y)) ℓ‖ ≤
        2 * Cv / ((ℓ : ℝ) ^ 2 * Real.sqrt ℓ) := by
      intro ℓ hℓ
      have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      have := (hCv Y hY _ hbump).2 ℓ (hmax2 _ hℓ')
      refine this.trans ((hmax (by positivity)).trans ?_)
      exact bessel_tail hCv0 hY.le (by linarith) hℓ'
    have hB' := exc_caseB (D q) hKSq T σ a F (fun x => w (x / Y)) hY hX hc hsgn
      (by positivity : 0 ≤ Cr * (1 + Real.log q)) (by positivity : 0 ≤ 2 * Cv)
      hCM0 hCH0 hCE0 hV hlowY h1 h2 h3
      (fun K hK F => by
        have := hMmax K hK F
        calc _ ≤ CM * (K ^ 2 * (1 + V)) * l2 := this
          _ = _ := by ring)
      (fun K hK G => by
        refine (hCH q σ μ hcusp K hK N (by linarith) a G).trans ?_
        calc CH0 * K ^ 2 * (1 + μ * N ^ (1 + ε * (1 - 7 / 32))) * l2
            = CH0 * ((K ^ 2 * (1 + V)) * l2) := by ring
          _ ≤ CH * ((K ^ 2 * (1 + V)) * l2) := hmax (by positivity)
          _ = _ := by ring)
      (fun K hK => by
        refine (hCE q σ μ hcusp K hK N (by linarith) a).trans (ENNReal.ofReal_le_ofReal ?_)
        calc CE0 * K ^ 2 * (1 + μ * N ^ (1 + ε * (1 - 7 / 32))) * l2
            = CE0 * ((K ^ 2 * (1 + V)) * l2) := by ring
          _ ≤ CE * ((K ^ 2 * (1 + V)) * l2) := hmax (by positivity)
          _ = _ := by ring)
      hkuz
    refine hB'.trans ?_
    have h8 : (1 : ℝ) ≤ 8 * Real.pi := by nlinarith [Real.pi_gt_three]
    have hZ : 1 + (X * Y) ^ (7 / 32 : ℝ) ≤ 8 * Real.pi * (1 + P) := by
      have e : X * Y = 8 * Real.pi * (μ * N * X) := by rw [hYdef]; ring
      rw [e, Real.mul_rpow (by positivity) (by positivity)]
      have : (8 * Real.pi) ^ (7 / 32 : ℝ) ≤ 8 * Real.pi := by
        have := Real.rpow_le_rpow_of_exponent_le h8 (by norm_num : (7 / 32 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at this
      linarith only [mul_le_mul_of_nonneg_right this hP, h8]
    have hA0' : Cr * (1 + Real.log q) + 17 * (2 * Cv) ≤ (Cr + 34 * Cv) * (1 + Real.log q) := by
      have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlogq : (1 : ℝ) ≤ 1 + Real.log q)
        (by positivity : (0 : ℝ) ≤ 34 * Cv)
      linarith only [this]
    have hV1 : 1 + V ≤ 1 + Q := by
      have hs := rpow_split (θ := 7 / 32) (ε := ε) hμ0 hN0 (one_pos)
      rw [Real.one_rpow, one_mul, mul_one] at hs
      have hmN : μ * N ≤ 1 := by
        have h' : 8 * Real.pi * (μ * N) ≤ 1 / 2 := by rw [← mul_assoc]; exact hYhalf
        have := mul_le_mul_of_nonneg_right h8 (mul_pos hμ0 hN0).le
        linarith only [this, h']
      have : (μ * N) ^ (7 / 32 : ℝ) ≤ 1 :=
        Real.rpow_le_one (by positivity) hmN (by norm_num)
      have : V ≤ Q := by
        show μ * N ^ (1 + ε * (1 - 7 / 32)) ≤ Q
        rw [hs]
        have := mul_le_mul_of_nonneg_right this hQ
        exact this.trans_eq (one_mul Q)
      linarith
    have hc' : 0 < c := hc
    have hS : 0 ≤ CM + 4 * CH + CE := by positivity
    calc (1 + (X * Y) ^ (7 / 32 : ℝ)) / c *
          ((Cr * (1 + Real.log q) + 17 * (2 * Cv)) * (CM + 4 * CH + CE) * (1 + V) * l2)
        ≤ (8 * Real.pi * (1 + P)) / c *
          (((Cr + 34 * Cv) * (1 + Real.log q)) * (CM + 4 * CH + CE) * (1 + Q) * l2) := by
          gcongr
      _ = KB * (1 + Real.log q) * (1 + P) * (1 + Q) * l2 := by ring
      _ ≤ (KA + KB) * (1 + Real.log q) * (1 + P) * (1 + Q) * l2 := by
          gcongr; linarith
  · -- case A
    push Not at hcase
    have hA := exc_caseA (D q) hKSq σ hμ0 hN hX a F hCM0 hY1 hY1' ((hMmax 1 le_rfl F).trans_eq (by ring)) hcase
    refine hA.trans ?_
    have : KA * (1 + P) * (1 + Q) * l2 ≤ (KA + KB) * (1 + Real.log q) * (1 + P) * (1 + Q) * l2 := by
      have : KA ≤ (KA + KB) * (1 + Real.log q) := by nlinarith
      have := mul_le_mul_of_nonneg_right this hRHS0
      linarith [this]
    exact this

end Goldbach1745928.V7.Spectral
