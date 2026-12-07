import Goldbach1745928.V7.Spectral.Thm102Eis
import Goldbach1745928.V7.Spectral.Thm102Holo
import Goldbach1745928.V7.Spectral.Thm102Kuz
import Goldbach1745928.V7.Spectral.Thm102Levels
import Goldbach1745928.V7.Spectral.Thm102Exc91
import Goldbach1745928.V7.Spectral.Thm102BlkParts
import Goldbach1745928.V7.Spectral.Thm102BlkLS

/-!
# Spectral layer, Theorem 10.2: bound for one block (owner: yuju)

Plan step (d6a).  Kuznetsov (`blk_kuz_pos` / `blk_kuz_neg`) splits a block into holomorphic,
Maass (regular + exceptional) and Eisenstein parts; `holo_block`, `reg_block`, `exc_block`
(with Theorem 9.1 `exceptional_fixedLevel_half` on the `n`-side) and `eis_block` bound them.
The result keeps the `n''`-structure needed for the Cauchy–Schwarz over `(r, s)`.
-/

noncomputable section

open Finset ComplexConjugate Complex MeasureTheory
open scoped Classical

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- Theorem 9.1 bound for the ABL piece (`n`-side of the exceptional part). -/
def w91 (Cε ε : ℝ) (r s : ℕ) (X0 N' ℓ : ℝ) : ℝ :=
  Cε * (1 + Real.log (r * s : ℕ)) * (1 + (1 / (r * s : ℕ) * N' * X0) ^ (7 / 32 : ℝ)) *
    (1 + (1 / (r * s : ℕ) * N' ^ (1 + ε)) ^ (1 - 7 / 32 : ℝ)) * ℓ


lemma norm_cpi_mul (X : ℂ) : ‖(1 / Real.pi : ℂ) * X‖ ≤ ‖X‖ := by
  have e : (1 / Real.pi : ℂ) = ((1 / Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]

lemma norm_c2pi_mul (X : ℂ) : ‖(1 / (2 * Real.pi) : ℂ) * X‖ ≤ ‖X‖ := by
  have e : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]

lemma abl_wk {Q : Prop} {L C1 C2 X : ℝ} (h : Q ∧ L ≤ C1 * X) (hC : C1 ≤ C2) (hX : 0 ≤ X) :
    Q ∧ L ≤ C2 * X := ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hC hX)⟩

lemma bd_wk1 {x C0 C U V : ℝ} (hx : x ≤ C0 * U / V) (hC : C0 ≤ C) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    x ≤ C * U / V := hx.trans (by gcongr)

lemma bd_wk2 {x C0 C U : ℝ} (hx : x ≤ C0 * U) (hC : C0 ≤ C) (hU : 0 ≤ U) :
    x ≤ C * U := hx.trans (mul_le_mul_of_nonneg_right hC hU)

/-- **Bound for one block.**  `m`-coefficients `A m = eT τ (√m)` (as `phaseM`), arbitrary
`n`-coefficients `B`, test function `ψ` in the Bessel class at scale `Z`; `Y ≥ 1/Z` and
`X₀ ≥ 1` are the free parameters of the exceptional split. -/
theorem blk_bound {D : SpectralFamily} (hK : KuznetsovHyp D) (hKS : KimSarnakHyp D)
    (hABL : ABLFactorizationHyp D) (hLS : SpectralLargeSieve D) (Bc : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ Cb Cε CA0 : ℝ, 0 ≤ Cb ∧ 0 ≤ Cε ∧ 0 ≤ CA0 ∧
    ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → Nat.Coprime r s → ∀ a' : ℤ, a' ≠ 0 →
    Int.gcd a' ((r : ℤ) * s) = 1 →
    ∀ M N : ℝ, 1 / 2 ≤ M → 1 ≤ N → ∀ τ : ℝ, ∀ B : ℕ → ℂ,
    ∀ Z : ℝ, 0 < Z → ∀ ψ : ℝ → ℂ, BesselBumpClass Bc Z ψ → KuzTest ψ →
    ∀ Y : ℝ, Z⁻¹ ≤ Y → ∀ X0 : ℕ → ℝ, (∀ n, 1 ≤ X0 n) →
    (∀ n'' ∈ smoothDivisors a' (2 * (N / 2)), Summable (fun j =>
      if (D (r * s)).IsExceptional j then
        (1 + Y / Real.sqrt (X0 n'')) ^ (4 * ((D (r * s)).κ j).im) *
          ‖maassLin (D (r * s)) j 1 M (fun m => conj (eT τ (Real.sqrt m)))‖ ^ 2 else 0)) →
    ‖blk r s a' M N (fun m => eT τ (Real.sqrt m)) B ψ‖ ≤
      CA0 * (|(a' : ℝ)| * (N / 2) * r * s) ^ ε *
        ∑ n'' ∈ smoothDivisors a' (2 * (N / 2)), (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
          (3 * (Real.sqrt (regBd Cb Z Cε (1 / (r * s : ℕ)) ε M
                (l2sq M (fun m => conj (eT τ (Real.sqrt m))))) *
              Real.sqrt (regBd Cb Z Cε (1 / (r * s : ℕ)) ε (N / 2 / n'')
                (l2sq (N / 2 / n'') (pieceCoef a' B n'')))) +
            Real.sqrt (4 * Cb * (1 + |Real.log Z|) / (1 + Z) *
                excMq D (r * s) (1 + Y / Real.sqrt (X0 n'')) M τ) *
              Real.sqrt (4 * Cb * (1 + |Real.log Z|) / (1 + Z) *
                w91 Cε ε r s (X0 n'') (N / 2 / n'') (l2sq (N / 2 / n'') (pieceCoef a' B n'')))) := by
  intro ε hε
  obtain ⟨T, hBB, hKI⟩ := hK.kuznetsov
  obtain ⟨Cr0, hCr⟩ := hBB.real Bc
  obtain ⟨Cv0, hCv⟩ := hBB.veryLarge Bc
  obtain ⟨Ce0, hCe⟩ := hBB.exceptional Bc
  set Cb := max (max Cr0 Cv0) (max Ce0 0) with hCbdef
  have hCb0 : 0 ≤ Cb := le_trans (le_max_right _ _) (le_max_right _ _)
  have lCr : Cr0 ≤ Cb := le_trans (le_max_left _ _) (le_max_left _ _)
  have lCv : Cv0 ≤ Cb := le_trans (le_max_right _ _) (le_max_left _ _)
  have lCe : Ce0 ≤ Cb := le_trans (le_max_left _ _) (le_max_right _ _)
  obtain ⟨CM, hCM0, hCM⟩ := maass_strong hLS hε
  obtain ⟨CH, hCH0, hCH⟩ := holo_strong hLS hε
  obtain ⟨CE, hCE0, hCE⟩ := eis_strong hLS hε
  obtain ⟨C91, h91c⟩ := exceptional_fixedLevel_half hK hKS (maassLS_of hLS) (holoLS_of hLS)
    (eisLS_of hLS) ε hε
  set Cm := max (max CM CH) (max CE (max C91 0)) with hCmdef
  set Cε := 4 * Cm with hCεdef
  have hCm0 : 0 ≤ Cm := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hCMle : CM ≤ Cε := by
    have : CM ≤ Cm := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have hCHle : CH ≤ Cε / 4 := by
    have : CH ≤ Cm := le_trans (le_max_right _ _) (le_max_left _ _)
    simp only [hCεdef]; linarith
  have hCEle : CE ≤ Cε := by
    have : CE ≤ Cm := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hC91le : C91 ≤ Cε := by
    have : C91 ≤ Cm := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith
  have hCε0 : 0 ≤ Cε := by positivity
  obtain ⟨CAm, hAm⟩ := abl_maass_ind hABL hε
  obtain ⟨CAh, hAh⟩ := abl_holo_ind hABL hε
  obtain ⟨CAe, hAe⟩ := hABL.eis ε hε
  set CA0 := max (max CAm CAh) (max CAe 0) with hCA0def
  have hCA00 : 0 ≤ CA0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCAm : CAm ≤ CA0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCAh : CAh ≤ CA0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCAe : CAe ≤ CA0 := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨Cb, Cε, CA0, hCb0, hCε0, hCA00, ?_⟩
  intro r s hr hs hrs a' ha' hgcd M N hM hN τ B Z hZ ψ hψB hψK Y hY X0 hX0 hsum
  have hq : 1 ≤ r * s := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  set σ := sigmaCusp r s
  set μ : ℝ := 1 / ((r * s : ℕ) : ℝ) with hμdef
  have hμ : 0 ≤ μ := by positivity
  have hN2 : 1 / 2 ≤ N / 2 := by linarith
  set P : ℝ := (|(a' : ℝ)| * (N / 2) * r * s) ^ ε with hPdef
  have hP : 0 ≤ P := by positivity
  set CA := CA0 * P with hCAdef
  have hCA : 0 ≤ CA := mul_nonneg hCA00 hP
  set A : ℕ → ℂ := fun m => eT τ (Real.sqrt m) with hAdef
  set S := smoothDivisors a' (2 * (N / 2))
  have hY0 : 0 < Y := lt_of_lt_of_le (inv_pos.mpr hZ) hY
  have hLZ : 0 ≤ 1 + |Real.log Z| := by positivity
  have hZ1 : 0 ≤ 1 + Z := by linarith
  -- Bessel bounds with the common constant `Cb`
  obtain ⟨hR1, hR2⟩ := hCr Z hZ ψ hψB
  obtain ⟨hV1, hV2⟩ := hCv Z hZ ψ hψB
  have hgr : ∀ g : ℂ → ℂ, (g = T.hat ψ ∨ g = T.check ψ) →
      (∀ r : ℝ, ‖g r‖ ≤ Cb * (1 + |Real.log Z|) / (1 + Z)) ∧
      (∀ r : ℝ, max (2 * Z) 1 ≤ |r| → ‖g r‖ ≤ Cb * (|r| ^ (-(5 / 2 : ℝ)) + Z / |r| ^ 3)) ∧
      (∀ t : ℝ, 0 < t → t < 1 / 2 →
        ‖g (t * I)‖ ≤ Cb * (1 + Z ^ (-2 * t)) * (1 + |Real.log Z|) / (1 + Z)) := by
    have hpos : ∀ r : ℝ, 0 ≤ |r| ^ (-(5 / 2 : ℝ)) + Z / |r| ^ 3 := fun r => by
      have := Real.rpow_nonneg (abs_nonneg r) (-(5 / 2 : ℝ)); positivity
    have hpos2 : ∀ t : ℝ, 0 ≤ 1 + Z ^ (-2 * t) := fun t => by
      have := Real.rpow_nonneg hZ.le (-2 * t); positivity
    have hpos3 : ∀ t : ℝ, 0 ≤ (1 + Z ^ (-2 * t)) * (1 + |Real.log Z|) := fun t =>
      mul_nonneg (hpos2 t) hLZ
    have bw : ∀ {x : ℝ} (t : ℝ), x ≤ Ce0 * (1 + Z ^ (-2 * t)) * (1 + |Real.log Z|) / (1 + Z) →
        x ≤ Cb * (1 + Z ^ (-2 * t)) * (1 + |Real.log Z|) / (1 + Z) := fun t hx => by
      rw [mul_assoc] at hx ⊢; exact bd_wk1 hx lCe (hpos3 t) hZ1
    rintro g (rfl | rfl)
    · exact ⟨fun r => bd_wk1 (hR1 r).1 lCr hLZ hZ1,
        fun r hr => bd_wk2 (hV1 r hr).1 lCv (hpos r),
        fun t ht0 ht => bw t (hCe Z hZ ψ hψB t ht0 ht).1⟩
    · exact ⟨fun r => bd_wk1 (hR1 r).2 lCr hLZ hZ1,
        fun r hr => bd_wk2 (hV1 r hr).2 lCv (hpos r),
        fun t ht0 ht => bw t (hCe Z hZ ψ hψB t ht0 ht).2⟩
  -- large sieves at the two cusps
  have hl2 : ∀ M' (c : ℕ → ℂ), 0 ≤ l2sq M' c := fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hKV : ∀ K M' : ℝ, 0 ≤ M' → 0 ≤ K ^ 2 + μ * M' ^ (1 + ε) := fun K M' hM' => by positivity
  have hLSm : ∀ τ' : SL2R, (τ' = 1 ∨ τ' = σ) → ∀ K : ℝ, 1 ≤ K → ∀ M' : ℝ, 1 / 2 ≤ M' →
      ∀ a : ℕ → ℂ, ∀ F : Finset (D (r * s)).MaassIdx,
      ∑ j ∈ F.filter (fun j => ‖(D (r * s)).κ j‖ ≤ K),
          ‖maassLin (D (r * s)) j τ' M' a‖ ^ 2 / ‖Complex.cosh (Real.pi * (D (r * s)).κ j)‖ ≤
        Cε * (K ^ 2 + μ * M' ^ (1 + ε)) * l2sq M' a := fun τ' hτ' K hK M' hM' a F =>
    ls_mono hCMle (hKV K M' (by linarith)) (hl2 M' a)
      (hCM _ τ' μ (blk_cusp hr hs hrs τ' hτ') K hK M' hM' a F)
  have hLSh : ∀ τ' : SL2R, (τ' = 1 ∨ τ' = σ) → ∀ K : ℝ, 1 ≤ K → ∀ M' : ℝ, 1 / 2 ≤ M' →
      ∀ a : ℕ → ℂ, ∀ G : Finset (Σ k : ℕ, Fin ((D (r * s)).holoDim k)),
      ∑ p ∈ G.filter (fun p => Even p.1 ∧ 2 ≤ p.1 ∧ (p.1 : ℝ) ≤ K),
          ((p.1 - 1).factorial : ℝ) / (4 * Real.pi) ^ (p.1 - 1) *
            ‖holoS (D (r * s)) τ' p M' a‖ ^ 2 ≤
        (Cε / 4) * (K ^ 2 + μ * M' ^ (1 + ε)) * l2sq M' a := fun τ' hτ' K hK M' hM' a G =>
    ls_mono hCHle (hKV K M' (by linarith)) (hl2 M' a)
      (hCH _ τ' μ (blk_cusp hr hs hrs τ' hτ') K hK M' hM' a G)
  have hLSe : ∀ τ' : SL2R, (τ' = 1 ∨ τ' = σ) → ∀ K : ℝ, 1 ≤ K → ∀ M' : ℝ, 1 / 2 ≤ M' →
      ∀ a : ℕ → ℂ,
      (∀ c, IntegrableOn (fun t => ‖eisLin (D (r * s)) c τ' M' a t‖ ^ 2) (Set.Icc (-K) K)) ∧
      ∑ c, ∫ t in (-K)..K, ‖eisLin (D (r * s)) c τ' M' a t‖ ^ 2 ≤
        Cε * (K ^ 2 + μ * M' ^ (1 + ε)) * l2sq M' a := fun τ' hτ' K hK M' hM' a => by
    obtain ⟨i1, i2⟩ := hCE _ τ' μ (blk_cusp hr hs hrs τ' hτ') K hK M' hM' a
    exact ⟨i1, ls_mono hCEle (hKV K M' (by linarith)) (hl2 M' a) i2⟩
  have hmeas : ∀ τ' : SL2R, (τ' = 1 ∨ τ' = σ) → ∀ M' : ℝ, ∀ a : ℕ → ℂ, ∀ c,
      AEStronglyMeasurable (fun t : ℝ => ‖eisLin (D (r * s)) c τ' M' a t‖ ^ 2) := by
    rintro τ' (rfl | rfl) M' a c
    · exact eisLin_sq_aesm hK.secondKind hq (isScalingMatrix_one (r * s)) c M' a
    · exact eisLin_sq_aesm hK.secondKind hq (isScalingMatrix_sigmaCusp r s hr hrs) c M' a
  -- ABL with the common constant `CA`
  have hSX : ∀ (f : ℕ → ℝ), (∀ n, 0 ≤ f n) →
      0 ≤ ∑ n'' ∈ S, (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) * Real.sqrt (f n'') :=
    fun f _ => Finset.sum_nonneg fun n _ => by positivity
  obtain ⟨um, hum, hAm⟩ := hAm r s hr hs hrs a' ha' hgcd (N / 2) hN2 B
  obtain ⟨uh, huh, hAh⟩ := hAh r s hr hs hrs a' ha' hgcd (N / 2) hN2 B
  obtain ⟨ue, hue, hAe⟩ := hAe r s hr hs hrs a' ha' hgcd (N / 2) hN2 B
  have hABLm := fun x hsx => abl_wk (hAm x hsx)
    (mul_le_mul_of_nonneg_right hCAm hP) (hSX _ fun _ => tsum_nonneg fun _ =>
      mul_nonneg (ind_nonneg _ _ _) (sq_nonneg _))
  have hABLh := fun x hsx => abl_wk (hAh x hsx)
    (mul_le_mul_of_nonneg_right hCAh hP) (hSX _ fun _ => tsum_nonneg fun _ =>
      mul_nonneg (ind_nonneg _ _ _) (sq_nonneg _))
  have hABLe : ∀ t : ℝ,
      Real.sqrt (∑ c, ‖ablLeft a' (N / 2) B (fun n => (D (r * s)).eis c σ n t)‖ ^ 2) ≤
        CA * ∑ n'' ∈ S, (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
          Real.sqrt (∑ c, ‖ablPieceTw a' (N / 2) B (fun n => (D (r * s)).eis c σ n t)
            (ue n'') n''‖ ^ 2) := by
    intro t
    have h := (hAe t (fun _ _ => Summable.of_finite)).2
    simp only [tsum_fintype, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCAe hP)
      (hSX _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- Theorem 9.1 on the `n`-side and the exceptional `m`-side
  have h91 : ∀ n'' ∈ S, ∀ G : Finset (D (r * s)).MaassIdx,
      ∑ j ∈ G.filter (fun j => (D (r * s)).IsExceptional j), X0 n'' ^ (2 * ((D (r * s)).κ j).im) *
        ‖maassLin (D (r * s)) j σ (N / 2 / n'') (pieceCoefTw a' B (um n'') n'')‖ ^ 2 ≤
      w91 Cε ε r s (X0 n'') (N / 2 / n'') (l2sq (N / 2 / n'') (pieceCoef a' B n'')) := by
    intro n'' hn G
    refine (h91c _ σ μ (blk_cusp hr hs hrs σ (Or.inr rfl)) _ _ (half_le_of_smooth hn) (hX0 n'')
      (pieceCoefTw a' B (um n'') n'') G).trans ?_
    have htw := l2sq_pieceCoefTw_le a' B (fun n => hum n'' n) n'' (N / 2 / n'')
    have hmono : w91 Cε ε r s (X0 n'') (N / 2 / n'') (l2sq (N / 2 / n'') (pieceCoefTw a' B (um n'') n'')) ≤
        w91 Cε ε r s (X0 n'') (N / 2 / n'') (l2sq (N / 2 / n'') (pieceCoef a' B n'')) := by
      unfold w91
      refine mul_le_mul_of_nonneg_left htw ?_
      have := Real.log_nonneg (show (1 : ℝ) ≤ ((r * s : ℕ) : ℝ) by exact_mod_cast hq)
      have := hX0 n''
      have : 0 ≤ N / 2 / n'' := by positivity
      have : 0 ≤ 1 + Real.log ((r * s : ℕ) : ℝ) := by linarith
      positivity
    refine le_trans ?_ hmono
    have hlog : 0 ≤ 1 + Real.log ((r * s : ℕ) : ℝ) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ ((r * s : ℕ) : ℝ) by exact_mod_cast hq); linarith
    have hN' : 0 ≤ N / 2 / n'' := by positivity
    have hX : 0 ≤ (1 + Real.log ((r * s : ℕ) : ℝ)) *
        (1 + (μ * (N / 2 / n'') * X0 n'') ^ (7 / 32 : ℝ)) *
        (1 + (μ * (N / 2 / n'') ^ (1 + ε)) ^ (1 - 7 / 32 : ℝ)) *
        l2sq (N / 2 / n'') (pieceCoefTw a' B (um n'') n'') := by
      have := hX0 n''
      have := hl2 (N / 2 / n'') (pieceCoefTw a' B (um n'') n'')
      positivity
    have := mul_le_mul_of_nonneg_right hC91le hX
    unfold w91
    simp only [← hμdef]
    unfold l2sq at this ⊢
    linarith [this]
  have hEx : ∀ n'' ∈ S, ∀ F : Finset (D (r * s)).MaassIdx,
      ∑ j ∈ F.filter (fun j => (D (r * s)).IsExceptional j),
        (1 + Y / Real.sqrt (X0 n'')) ^ (4 * ((D (r * s)).κ j).im) *
          ‖maassLin (D (r * s)) j 1 M (fun m => conj (A m))‖ ^ 2 ≤
        excMq D (r * s) (1 + Y / Real.sqrt (X0 n'')) M τ := by
    intro n'' hn F
    rw [Finset.sum_filter]
    unfold excMq
    refine (hsum n'' hn).sum_le_tsum F (fun j _ => ?_)
    split_ifs
    · have : 0 ≤ 1 + Y / Real.sqrt (X0 n'') := by
        have := Real.sqrt_nonneg (X0 n''); positivity
      exact mul_nonneg (Real.rpow_nonneg this _) (sq_nonneg _)
    · exact le_rfl
  -- the three parts
  set R := CA * ∑ n'' ∈ S, (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
      (Real.sqrt (regBd Cb Z Cε μ ε M (l2sq M (fun m => conj (A m)))) *
        Real.sqrt (regBd Cb Z Cε μ ε (N / 2 / n'') (l2sq (N / 2 / n'') (pieceCoef a' B n''))))
    with hRdef
  set E := CA * ∑ n'' ∈ S, (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
      (Real.sqrt (4 * Cb * (1 + |Real.log Z|) / (1 + Z) *
          excMq D (r * s) (1 + Y / Real.sqrt (X0 n'')) M τ) *
        Real.sqrt (4 * Cb * (1 + |Real.log Z|) / (1 + Z) *
          w91 Cε ε r s (X0 n'') (N / 2 / n'') (l2sq (N / 2 / n'') (pieceCoef a' B n''))))
    with hEdef
  have hR0 : 0 ≤ R := mul_nonneg hCA (Finset.sum_nonneg fun n _ => by positivity)
  have hE0 : 0 ≤ E := mul_nonneg hCA (Finset.sum_nonneg fun n _ => by positivity)
  have hMaass : ∀ g : ℂ → ℂ, (g = T.hat ψ ∨ g = T.check ψ) → ∀ z : (D (r * s)).MaassIdx → ℂ,
      (∀ j, z j = g ((D (r * s)).κ j) / Complex.cosh (Real.pi * (D (r * s)).κ j) *
        conj (maassLin (D (r * s)) j 1 M (fun m => conj (A m))) *
          ablLeft a' (N / 2) B ((D (r * s)).ρ j σ)) → ‖∑' j, z j‖ ≤ R + E := by
    intro g hg z hz
    obtain ⟨g1, g2, g3⟩ := hgr g hg
    exact maass_part (D (r * s)) σ g hCb0 hZ hCε0 hμ g1 g2 hLSm (hKS.exceptional_bound _ hq) g3
      a' M N hM A B hCA um hum hABLm Y hY X0 hX0 _ h91 _ hEx z hz
  have hEis : ∀ g : ℂ → ℂ, (g = T.hat ψ ∨ g = T.check ψ) →
      ∀ f : (D (r * s)).CuspIdx → ℝ → ℂ,
      (∀ c t, f c t = g t * conj (eisLin (D (r * s)) c 1 M (fun m => conj (A m)) t) *
        ablLeft a' (N / 2) B (fun n => (D (r * s)).eis c σ n t)) →
      ‖∑ c, ∫ t, f c t‖ ≤ R := by
    intro g hg f hf
    obtain ⟨g1, g2, -⟩ := hgr g hg
    refine norm_sum_integral_le f _ (fun t => le_of_eq ?_)
      (eis_block (D (r * s)) σ (fun t : ℝ => g t) hCb0 hZ hCε0 hμ (fun t => g1 t)
        (fun t ht => g2 t ht) hmeas hLSe a' M N hM A B hCA ue hue hABLe) hR0
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hf, norm_mul, norm_mul]
  have hHolo : 0 < a' → ‖∑' p, blkHolo (D (r * s)) T r s a' M N A B ψ p‖ ≤ R := by
    intro hpos
    refine norm_tsum_le_of_finite _ _ fun F => ?_
    have e : ∀ p, ‖blkHolo (D (r * s)) T r s a' M N A B ψ p‖ =
        ‖blkHoloCoef T ψ p.1‖ * ‖conj (holoLin (D (r * s)) p.1 p.2 1 M (fun m => conj (A m)))‖ *
          ‖ablLeft a' (N / 2) B (holoF (D (r * s)) σ p)‖ := fun p => by
      rw [blkHolo_eq (D (r * s)) T r s hpos M N A B ψ p, norm_mul, norm_mul]
    simp_rw [e]
    have hpos5 : ∀ ℓ : ℝ, 0 ≤ ℓ → 0 ≤ ℓ ^ (-(5 / 2 : ℝ)) + Z / ℓ ^ 3 := fun ℓ hℓ => by
      have := Real.rpow_nonneg hℓ (-(5 / 2 : ℝ)); positivity
    have key := holo_block (D (r * s)) σ T ψ hCb0 hZ (Cε := Cε / 4) (by positivity) hμ
      (fun ℓ hℓ => bd_wk1 (hR2 ℓ hℓ) lCr hLZ hZ1)
      (fun ℓ hℓ => bd_wk2 (hV2 ℓ hℓ) lCv (hpos5 ℓ (Nat.cast_nonneg ℓ)))
      hLSh a' M N hM A B hCA uh huh hABLh F
    have e4 : 4 * (Cε / 4) = Cε := by ring
    rw [e4] at key
    exact key
  have hsplit : ∀ u v w : ℕ → ℝ, CA * ∑ n ∈ S, u n * (3 * v n + w n) =
      3 * (CA * ∑ n ∈ S, u n * v n) + CA * ∑ n ∈ S, u n * w n := by
    intro u v w
    have : ∑ n ∈ S, u n * (3 * v n + w n) = 3 * ∑ n ∈ S, u n * v n + ∑ n ∈ S, u n * w n := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [this]; ring
  refine le_trans ?_ (le_of_eq (hsplit _ _ _).symm)
  rcases lt_or_gt_of_ne ha' with hneg | hpos
  · obtain ⟨-, -, heq⟩ := blk_kuz_neg hKI hr hs hrs hneg M N A B hψK
    rw [heq]
    have h1 := hMaass (T.check ψ) (Or.inr rfl) _
      (fun j => blkMaassM_eq (D (r * s)) T r s hneg M N A B ψ j)
    have h2 := hEis (T.check ψ) (Or.inr rfl) _
      (fun c t => blkEisM_eq (D (r * s)) T r s hneg M N A B ψ c t)
    have := (norm_add_le _ _).trans (add_le_add h1 ((norm_cpi_mul _).trans h2))
    linarith
  · obtain ⟨-, -, -, heq⟩ := blk_kuz_pos hKI hr hs hrs hpos M N A B hψK
    rw [heq]
    have h0 := (norm_c2pi_mul _).trans (hHolo hpos)
    have h1 := hMaass (T.hat ψ) (Or.inl rfl) _
      (fun j => blkMaassP_eq (D (r * s)) T r s hpos M N A B ψ j)
    have h2 := hEis (T.hat ψ) (Or.inl rfl) _
      (fun c t => blkEisP_eq (D (r * s)) T r s hpos M N A B ψ c t)
    have := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h0 h1))
      ((norm_cpi_mul _).trans h2))
    linarith

end Thm102S

end Goldbach1745928.V7.Spectral
