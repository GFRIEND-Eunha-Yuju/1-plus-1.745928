import Goldbach1745928.V7.Spectral.Thm102Tw
import Goldbach1745928.V7.Spectral.ExceptionalLS

/-!
# Spectral layer, Theorem 10.2: holomorphic part of a block (owner: yuju)

Plan step (d5c): as `reg_block`, with labels `k` (the weight), spectral weight
`|i^k (k-1)! (4π)^{1-k} φ̃(k-1)|`, and the holomorphic large sieve in spec2's `HoloLS`
shape (coefficients `holoCoef q σ p n = (√n)^{1-k} ψ_{jk}(σ, n)`).
-/

noncomputable section

open Finset ComplexConjugate
open scoped Classical

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- `(k-1)!/(4π)^{k-1} |φ̃(k-1)|` for even `k ≥ 2`, else `0`. -/
def holoW (T : BesselTransforms) (ψ : ℝ → ℂ) (k : ℕ) : ℝ :=
  if Even k ∧ 2 ≤ k then ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
    ‖T.tilde ψ (k - 1)‖ else 0

lemma holoW_nonneg (T : BesselTransforms) (ψ : ℝ → ℂ) (k : ℕ) : 0 ≤ holoW T ψ k := by
  unfold holoW; split_ifs <;> positivity

lemma norm_blkHoloCoef (T : BesselTransforms) (ψ : ℝ → ℂ) (k : ℕ) :
    ‖blkHoloCoef T ψ k‖ = holoW T ψ k := by
  unfold blkHoloCoef holoW
  split_ifs
  · rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [show ‖((k - 1).factorial : ℂ)‖ = ((k - 1).factorial : ℝ) from by
      rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]]
    ring
  · simp

/-- spec2's holomorphic linear form `∑_{n∼M} a_n (√n)^{1-k} ψ_{jk}(τ, n)`. -/
def holoS {q : ℕ} (Dq : SpectralData q) (τ : SL2R) (p : Σ k : ℕ, Fin (Dq.holoDim k)) (M : ℝ)
    (a : ℕ → ℂ) : ℂ :=
  ∑ n ∈ dyadic M, a n * holoCoef Dq τ p n

lemma holoLin_eq_holoS {q : ℕ} (Dq : SpectralData q) (τ : SL2R) (p : Σ k : ℕ, Fin (Dq.holoDim k))
    (hk : 1 ≤ p.1) (M : ℝ) (a : ℕ → ℂ) :
    holoLin Dq p.1 p.2 τ M a = holoS Dq τ p M a := by
  unfold holoLin holoS holoCoef
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [rpow_half_eq (pos_of_mem_dyadic hn) hk]
  ring

lemma ablPiece_holo {q : ℕ} (Dq : SpectralData q) (σ : SL2R) (p : Σ k : ℕ, Fin (Dq.holoDim k))
    (hk : 1 ≤ p.1) (a : ℤ) (N : ℝ) (b : ℕ → ℂ) (n'' : ℕ) :
    ablPiece a N b (holoF Dq σ p) n'' = holoS Dq σ p (N / n'') (pieceCoef a b n'') := by
  unfold ablPiece holoS dyadicCoprime pieceCoef holoF holoCoef
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 := pos_of_mem_dyadic hn
  have hnot : ¬ ((n : ℤ) ≤ 0) := by omega
  rw [if_neg hnot]
  have e : ((n : ℤ) : ℂ) ^ (-(((p.1 : ℂ) - 1) / 2)) = (((Real.sqrt n ^ (p.1 - 1))⁻¹ : ℝ) : ℂ) := by
    rw [← rpow_half_eq hn0 hk, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast; congr 1; ring
  rw [e]
  split_ifs <;> simp

lemma ablPieceTw_holo {q : ℕ} (Dq : SpectralData q) (σ : SL2R) (p : Σ k : ℕ, Fin (Dq.holoDim k))
    (hk : 1 ≤ p.1) (a : ℤ) (N : ℝ) (b : ℕ → ℂ) (u : ℕ → ℂ) (n'' : ℕ) :
    ablPieceTw a N b (holoF Dq σ p) u n'' = holoS Dq σ p (N / n'') (pieceCoefTwS a b u n'') := by
  rw [ablPieceTw_eq_sumS]
  unfold holoS holoF holoCoef
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 := pos_of_mem_dyadic hn
  have hnot : ¬ ((n : ℤ) ≤ 0) := by omega
  rw [if_neg hnot]
  have e : ((n : ℤ) : ℂ) ^ (-(((p.1 : ℂ) - 1) / 2)) = (((Real.sqrt n ^ (p.1 - 1))⁻¹ : ℝ) : ℂ) := by
    rw [← rpow_half_eq hn0 hk, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast; congr 1; ring
  rw [e]

/-- Holomorphic spectrum against `φ̃` at scale `Z`, from the holomorphic large sieve. -/
theorem holo_weighted {q : ℕ} (Dq : SpectralData q) (τ : SL2R) (T : BesselTransforms)
    (ψ : ℝ → ℂ) {Cb Z Cε μ e M : ℝ} (hCb : 0 ≤ Cb) (hZ : 0 < Z) (hCε : 0 ≤ Cε) (hμ : 0 ≤ μ)
    (hM : 0 ≤ M) (a : ℕ → ℂ)
    (h1 : ∀ ℓ : ℕ, 1 ≤ ℓ → ‖T.tilde ψ ℓ‖ ≤ Cb * (1 + |Real.log Z|) / (1 + Z))
    (h2 : ∀ ℓ : ℕ, max (2 * Z) 1 ≤ (ℓ : ℝ) →
      ‖T.tilde ψ ℓ‖ ≤ Cb * ((ℓ : ℝ) ^ (-(5 / 2 : ℝ)) + Z / (ℓ : ℝ) ^ 3))
    (hLS : ∀ K : ℝ, 1 ≤ K → ∀ G : Finset (Σ k : ℕ, Fin (Dq.holoDim k)),
      ∑ p ∈ G.filter (fun p => Even p.1 ∧ 2 ≤ p.1 ∧ (p.1 : ℝ) ≤ K),
          ((p.1 - 1).factorial : ℝ) / (4 * Real.pi) ^ (p.1 - 1) * ‖holoS Dq τ p M a‖ ^ 2 ≤
        Cε * (K ^ 2 + μ * M ^ (1 + e)) * l2sq M a)
    (G : Finset (Σ k : ℕ, Fin (Dq.holoDim k))) :
    ∑ p ∈ G, holoW T ψ p.1 * ‖holoS Dq τ p M a‖ ^ 2 ≤
      regBd Cb Z (4 * Cε) μ e M (l2sq M a) := by
  have hl2 : 0 ≤ l2sq M a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set G' := G.filter (fun p => Even p.1 ∧ 2 ≤ p.1)
  have e1 : ∑ p ∈ G, holoW T ψ p.1 * ‖holoS Dq τ p M a‖ ^ 2 =
      ∑ p ∈ G', ((p.1 - 1).factorial : ℝ) / (4 * Real.pi) ^ (p.1 - 1) *
        ‖holoS Dq τ p M a‖ ^ 2 * ‖T.tilde ψ (p.1 - 1)‖ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold holoW; split_ifs <;> ring
  rw [e1]
  have key := shell_combine G' (fun p => ((p.1 - 1 : ℕ) : ℝ))
    (fun p => ((p.1 - 1).factorial : ℝ) / (4 * Real.pi) ^ (p.1 - 1) * ‖holoS Dq τ p M a‖ ^ 2)
    (fun p => ‖T.tilde ψ (p.1 - 1)‖) (fun p _ => by positivity) hCb hZ
    (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * Cε) hl2) (by positivity : 0 ≤ μ * M ^ (1 + e))
    (fun p hp => by
      have := (Finset.mem_filter.mp hp).2.2
      exact h1 _ (by omega))
    (fun p _ hK => h2 _ hK)
    (fun K hK => by
      refine le_trans ?_ ((hLS (K + 1) (by linarith) G).trans ?_)
      · rw [Finset.filter_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
        intro p hp
        simp only [Finset.mem_filter] at hp ⊢
        obtain ⟨hpG, ⟨hev, h2k⟩, h3⟩ := hp
        refine ⟨hpG, hev, h2k, ?_⟩
        have : ((p.1 - 1 : ℕ) : ℝ) = (p.1 : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [this] at h3; linarith
      · have hK2 : (K + 1) ^ 2 ≤ 4 * K ^ 2 := by nlinarith
        have : 0 ≤ μ * M ^ (1 + e) := by positivity
        calc Cε * ((K + 1) ^ 2 + μ * M ^ (1 + e)) * l2sq M a
            ≤ Cε * (4 * K ^ 2 + 4 * (μ * M ^ (1 + e))) * l2sq M a :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCε) hl2
          _ = 4 * Cε * l2sq M a * (K ^ 2 + μ * M ^ (1 + e)) := by ring)
  refine key.trans (le_of_eq ?_)
  unfold regBd; ring

lemma holoW_mul_congr (T : BesselTransforms) (ψ : ℝ → ℂ) (k : ℕ) {x y : ℂ}
    (h : 1 ≤ k → x = y) : holoW T ψ k * ‖x‖ ^ 2 = holoW T ψ k * ‖y‖ ^ 2 := by
  unfold holoW
  split_ifs with hk
  · rw [h (by omega)]
  · simp

/-- (d5c) **Holomorphic part of a block**. -/
theorem holo_block {q : ℕ} (Dq : SpectralData q) (σ : SL2R) (T : BesselTransforms) (ψ : ℝ → ℂ)
    {Cb Z Cε μ e : ℝ} (hCb : 0 ≤ Cb) (hZ : 0 < Z) (hCε : 0 ≤ Cε) (hμ : 0 ≤ μ)
    (h1 : ∀ ℓ : ℕ, 1 ≤ ℓ → ‖T.tilde ψ ℓ‖ ≤ Cb * (1 + |Real.log Z|) / (1 + Z))
    (h2 : ∀ ℓ : ℕ, max (2 * Z) 1 ≤ (ℓ : ℝ) →
      ‖T.tilde ψ ℓ‖ ≤ Cb * ((ℓ : ℝ) ^ (-(5 / 2 : ℝ)) + Z / (ℓ : ℝ) ^ 3))
    (hLS : ∀ τ : SL2R, (τ = 1 ∨ τ = σ) → ∀ K : ℝ, 1 ≤ K → ∀ M' : ℝ, 1 / 2 ≤ M' →
      ∀ a : ℕ → ℂ, ∀ G : Finset (Σ k : ℕ, Fin (Dq.holoDim k)),
      ∑ p ∈ G.filter (fun p => Even p.1 ∧ 2 ≤ p.1 ∧ (p.1 : ℝ) ≤ K),
          ((p.1 - 1).factorial : ℝ) / (4 * Real.pi) ^ (p.1 - 1) * ‖holoS Dq τ p M' a‖ ^ 2 ≤
        Cε * (K ^ 2 + μ * M' ^ (1 + e)) * l2sq M' a)
    (a' : ℤ) (M N : ℝ) (hM : 1 / 2 ≤ M) (A B : ℕ → ℂ) {CA : ℝ} (hCA : 0 ≤ CA)
    (u : ℕ → ℕ → ℂ) (hu : TwistBounded u)
    (hABL : ∀ x : ℕ, (∀ n'' ∈ smoothDivisors a' (2 * (N / 2)),
        Summable (fun i => ind (fun p : (Σ k : ℕ, Fin (Dq.holoDim k)) => p.1) x i *
          ‖ablPieceTw a' (N / 2) B (holoF Dq σ i) (u n'') n''‖ ^ 2)) →
      Summable (fun i => ind (fun p : (Σ k : ℕ, Fin (Dq.holoDim k)) => p.1) x i *
        ‖ablLeft a' (N / 2) B (holoF Dq σ i)‖ ^ 2) ∧
      Real.sqrt (∑' i, ind (fun p : (Σ k : ℕ, Fin (Dq.holoDim k)) => p.1) x i *
        ‖ablLeft a' (N / 2) B (holoF Dq σ i)‖ ^ 2) ≤
        CA * ∑ n'' ∈ smoothDivisors a' (2 * (N / 2)), (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
          Real.sqrt (∑' i, ind (fun p : (Σ k : ℕ, Fin (Dq.holoDim k)) => p.1) x i *
            ‖ablPieceTw a' (N / 2) B (holoF Dq σ i) (u n'') n''‖ ^ 2))
    (F : Finset (Σ k : ℕ, Fin (Dq.holoDim k))) :
    ∑ p ∈ F, ‖blkHoloCoef T ψ p.1‖ *
          ‖conj (holoLin Dq p.1 p.2 1 M (fun m => conj (A m)))‖ *
          ‖ablLeft a' (N / 2) B (holoF Dq σ p)‖ ≤
      CA * ∑ n'' ∈ smoothDivisors a' (2 * (N / 2)), (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
        (Real.sqrt (regBd Cb Z (4 * Cε) μ e M (l2sq M (fun m => conj (A m)))) *
          Real.sqrt (regBd Cb Z (4 * Cε) μ e (N / 2 / n'')
            (l2sq (N / 2 / n'') (pieceCoef a' B n'')))) := by
  set S := smoothDivisors a' (2 * (N / 2))
  have hS : ∀ n'' ∈ S, 1 / 2 ≤ N / 2 / n'' := by
    intro n'' hn
    simp only [S, smoothDivisors, Finset.mem_filter, Finset.mem_Icc] at hn
    have h1n : (1 : ℝ) ≤ n'' := by exact_mod_cast hn.1.1
    have hnN : (n'' : ℝ) ≤ N := by
      have h2 : (n'' : ℝ) ≤ ⌊2 * (N / 2)⌋₊ := by exact_mod_cast hn.1.2
      have h3 : (⌊2 * (N / 2)⌋₊ : ℝ) ≤ 2 * (N / 2) := Nat.floor_le (by
        by_contra hneg; push Not at hneg
        have : ⌊2 * (N / 2)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        have := hn.1.2; omega)
      linarith
    rw [le_div_iff₀ (by linarith)]; linarith
  have hW : ∀ τ : SL2R, (τ = 1 ∨ τ = σ) → ∀ M' : ℝ, 1 / 2 ≤ M' → ∀ c : ℕ → ℂ,
      ∀ G : Finset (Σ k : ℕ, Fin (Dq.holoDim k)),
      ∑ p ∈ G, holoW T ψ p.1 * ‖holoS Dq τ p M' c‖ ^ 2 ≤
        regBd Cb Z (4 * Cε) μ e M' (l2sq M' c) := fun τ hτ M' hM' c G =>
    holo_weighted Dq τ T ψ hCb hZ hCε hμ (by linarith) c h1 h2
      (fun K hK G => hLS τ hτ K hK M' hM' c G) G
  have hsq : ∀ k, Real.sqrt (holoW T ψ k) ^ 2 = holoW T ψ k :=
    fun k => Real.sq_sqrt (holoW_nonneg T ψ k)
  have hP : ∀ n'' ∈ S, Summable (fun i : (Σ k : ℕ, Fin (Dq.holoDim k)) =>
        Real.sqrt (holoW T ψ i.1) ^ 2 * ‖ablPieceTw a' (N / 2) B (holoF Dq σ i) (u n'') n''‖ ^ 2) ∧
      ∑' i : (Σ k : ℕ, Fin (Dq.holoDim k)),
          Real.sqrt (holoW T ψ i.1) ^ 2 * ‖ablPieceTw a' (N / 2) B (holoF Dq σ i) (u n'') n''‖ ^ 2 ≤
        regBd Cb Z (4 * Cε) μ e (N / 2 / n'') (l2sq (N / 2 / n'') (pieceCoef a' B n'')) := by
    intro n'' hn
    have hmono := regBd_mono (Cb := Cb) (Z := Z) (Cε := 4 * Cε) (μ := μ) (e := e) (M := N / 2 / n'') hCb hZ
      (by positivity) hμ (by linarith [hS n'' hn])
      (l2sq_pieceCoefTwS_le (N / 2 / n'') a' B (hu n'') n'')
    refine tsum_bound _ (fun i => by positivity) _ fun G => ?_
    simp_rw [hsq]
    refine le_trans (le_of_eq ?_)
      ((hW σ (Or.inr rfl) _ (hS n'' hn) (pieceCoefTwS a' B (u n'') n'') G).trans hmono)
    exact Finset.sum_congr rfl fun p _ =>
      holoW_mul_congr T ψ p.1 (fun hk => ablPieceTw_holo Dq σ p hk a' (N / 2) B (u n'') n'')
  have key := abl_cs (fun p : (Σ k : ℕ, Fin (Dq.holoDim k)) => p.1) S
    (fun n'' => (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2))
    (fun n'' => by positivity) CA hCA (fun p => ablLeft a' (N / 2) B (holoF Dq σ p))
    (fun n'' p => ablPieceTw a' (N / 2) B (holoF Dq σ p) (u n'') n'')
    (fun p => conj (holoLin Dq p.1 p.2 1 M (fun m => conj (A m))))
    (fun p => blkHoloCoef T ψ p.1) (holoW T ψ)
    (fun _ k => Real.sqrt (holoW T ψ k)) (fun _ k => Real.sqrt (holoW T ψ k))
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    (fun p => le_of_eq (norm_blkHoloCoef T ψ p.1))
    (fun _ _ k => le_of_eq (Real.mul_self_sqrt (holoW_nonneg T ψ k)).symm)
    (fun n'' hn => (hP n'' hn).1) hABL F
  refine key.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n'' hn => ?_) hCA)
  refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_le_sqrt (hP n'' hn).2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
  simp_rw [hsq, Complex.norm_conj]
  refine le_trans (le_of_eq ?_) (hW 1 (Or.inl rfl) M hM (fun m => conj (A m)) F)
  exact Finset.sum_congr rfl fun p _ =>
    holoW_mul_congr T ψ p.1 (fun hk => holoLin_eq_holoS Dq 1 p hk M _)

end Thm102S

end Goldbach1745928.V7.Spectral
