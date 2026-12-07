import Goldbach1745928.V7.Spectral.Thm102Core
import Goldbach1745928.V7.Spectral.LargeSieveCusp

/-!
# Spectral layer, Theorem 10.2: Kuznetsov applied to a block (owner: yuju)

Plan step (d2), notes/yuju.md wave 11.  For a Kuznetsov test function `ψ`, coprime `r, s`
and `a' ≠ 0`, the block `blk r s a' M N A B ψ = ∑_{m∼M} ∑_{n∼N/2} A_m B_n
KS_{∞,1/s}(m, a'n; ψ)` equals the spectral side of the Kuznetsov formula of the first kind
(`S(m,n)` formula for `a' > 0` with `n ↦ a'n`, `S(m,-n)` formula for `a' < 0` with
`n ↦ |a'|n`), with the finite `(m,n)`-sums moved inside the spectral sums/integrals.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- Finite linear combinations of Kuznetsov-type spectral expansions. -/
lemma fin_spec {ι P J Cu : Type} [Fintype Cu] (s : Finset ι) (w : ι → ℂ) (K : ι → ℂ)
    (H : ι → P → ℂ) (Mt : ι → J → ℂ) (E : ι → Cu → ℝ → ℂ) (cH cE : ℂ)
    (hH : ∀ i ∈ s, Summable (H i)) (hM : ∀ i ∈ s, Summable (Mt i))
    (hE : ∀ i ∈ s, ∀ c, MeasureTheory.Integrable (E i c))
    (hK : ∀ i ∈ s, K i = cH * ∑' p, H i p + ∑' j, Mt i j + cE * ∑ c, ∫ r, E i c r) :
    Summable (fun p => ∑ i ∈ s, w i * H i p) ∧
    Summable (fun j => ∑ i ∈ s, w i * Mt i j) ∧
    (∀ c, MeasureTheory.Integrable (fun r => ∑ i ∈ s, w i * E i c r)) ∧
    ∑ i ∈ s, w i * K i = cH * ∑' p, ∑ i ∈ s, w i * H i p + ∑' j, ∑ i ∈ s, w i * Mt i j
      + cE * ∑ c, ∫ r, ∑ i ∈ s, w i * E i c r := by
  have sH : ∀ i ∈ s, Summable (fun p => w i * H i p) := fun i hi => (hH i hi).mul_left _
  have sM : ∀ i ∈ s, Summable (fun j => w i * Mt i j) := fun i hi => (hM i hi).mul_left _
  have iE : ∀ c, ∀ i ∈ s, MeasureTheory.Integrable (fun r => w i * E i c r) :=
    fun c i hi => (hE i hi c).const_mul _
  refine ⟨summable_sum sH, summable_sum sM,
    fun c => MeasureTheory.integrable_finsetSum s (iE c), ?_⟩
  rw [Summable.tsum_finsetSum sH, Summable.tsum_finsetSum sM]
  simp_rw [MeasureTheory.integral_finsetSum s (iE _)]
  rw [Finset.sum_comm (s := Finset.univ)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hK i hi, Summable.tsum_mul_left _ (hH i hi), Summable.tsum_mul_left _ (hM i hi)]
  simp only [MeasureTheory.integral_const_mul, ← Finset.mul_sum]
  ring


/-- Holomorphic summand of a block (`a' > 0`). -/
def blkHolo (Dq : SpectralData q) (T : BesselTransforms) (r s : ℕ) (a' : ℤ) (M N : ℝ)
    (A B : ℕ → ℂ) (ψ : ℝ → ℂ) (p : Σ k : ℕ, Fin (Dq.holoDim k)) : ℂ :=
  ∑ m ∈ dyadic M, A m * ∑ n ∈ dyadic (N / 2), B n *
    holoTerm Dq T 1 (sigmaCusp r s) m (a'.natAbs * n) ψ p

/-- Maass summand of a block, `S(m,n)` formula. -/
def blkMaassP (Dq : SpectralData q) (T : BesselTransforms) (r s : ℕ) (a' : ℤ) (M N : ℝ)
    (A B : ℕ → ℂ) (ψ : ℝ → ℂ) (j : Dq.MaassIdx) : ℂ :=
  ∑ m ∈ dyadic M, A m * ∑ n ∈ dyadic (N / 2), B n *
    maassTermPlus Dq T 1 (sigmaCusp r s) m (a'.natAbs * n) ψ j

/-- Eisenstein integrand of a block, `S(m,n)` formula. -/
def blkEisP (Dq : SpectralData q) (T : BesselTransforms) (r s : ℕ) (a' : ℤ) (M N : ℝ)
    (A B : ℕ → ℂ) (ψ : ℝ → ℂ) (c : Dq.CuspIdx) (t : ℝ) : ℂ :=
  ∑ m ∈ dyadic M, A m * ∑ n ∈ dyadic (N / 2), B n *
    eisTermPlus Dq T 1 (sigmaCusp r s) m (a'.natAbs * n) ψ c t

/-- Maass summand of a block, `S(m,-n)` formula. -/
def blkMaassM (Dq : SpectralData q) (T : BesselTransforms) (r s : ℕ) (a' : ℤ) (M N : ℝ)
    (A B : ℕ → ℂ) (ψ : ℝ → ℂ) (j : Dq.MaassIdx) : ℂ :=
  ∑ m ∈ dyadic M, A m * ∑ n ∈ dyadic (N / 2), B n *
    maassTermMinus Dq T 1 (sigmaCusp r s) m (a'.natAbs * n) ψ j

/-- Eisenstein integrand of a block, `S(m,-n)` formula. -/
def blkEisM (Dq : SpectralData q) (T : BesselTransforms) (r s : ℕ) (a' : ℤ) (M N : ℝ)
    (A B : ℕ → ℂ) (ψ : ℝ → ℂ) (c : Dq.CuspIdx) (t : ℝ) : ℂ :=
  ∑ m ∈ dyadic M, A m * ∑ n ∈ dyadic (N / 2), B n *
    eisTermMinus Dq T 1 (sigmaCusp r s) m (a'.natAbs * n) ψ c t

/-- **Kuznetsov for a block, `a' > 0`.** -/
theorem blk_kuz_pos {D : SpectralFamily} {T : BesselTransforms} (hKI : KuznetsovIdentity D T)
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : Nat.Coprime r s) {a' : ℤ} (ha : 0 < a')
    (M N : ℝ) (A B : ℕ → ℂ) {ψ : ℝ → ℂ} (hψ : KuzTest ψ) :
    Summable (blkHolo (D (r * s)) T r s a' M N A B ψ) ∧
    Summable (blkMaassP (D (r * s)) T r s a' M N A B ψ) ∧
    (∀ c, MeasureTheory.Integrable (blkEisP (D (r * s)) T r s a' M N A B ψ c)) ∧
    blk r s a' M N A B ψ =
      (1 / (2 * Real.pi) : ℂ) * ∑' p, blkHolo (D (r * s)) T r s a' M N A B ψ p
      + ∑' j, blkMaassP (D (r * s)) T r s a' M N A B ψ j
      + (1 / Real.pi : ℂ) * ∑ c, ∫ t, blkEisP (D (r * s)) T r s a' M N A B ψ c t := by
  have hq : 1 ≤ r * s := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hσ := isScalingMatrix_sigmaCusp r s hr hrs
  have hσ1 := isScalingMatrix_one (r * s)
  have hcast : ∀ n : ℕ, ((a'.natAbs * n : ℕ) : ℤ) = a' * n := by
    intro n; push_cast; rw [abs_of_pos ha]
  have inner : ∀ m ∈ dyadic M, _ := fun m hm =>
    fin_spec (dyadic (N / 2)) B
      (fun n => kloostermanSide (r * s) 1 (sigmaCusp r s) m (a' * n) ψ)
      (fun n => holoTerm (D (r * s)) T 1 (sigmaCusp r s) m (a'.natAbs * n) ψ)
      (fun n => maassTermPlus (D (r * s)) T 1 (sigmaCusp r s) m (a'.natAbs * n) ψ)
      (fun n => eisTermPlus (D (r * s)) T 1 (sigmaCusp r s) m (a'.natAbs * n) ψ)
      (1 / (2 * Real.pi) : ℂ) (1 / Real.pi : ℂ)
      (fun n hn => (hKI _ hq _ _ hσ1 hσ m _ (pos_of_mem_dyadic hm)
        (Nat.mul_pos (Int.natAbs_pos.mpr ha.ne') (pos_of_mem_dyadic hn)) ψ hψ).1.1)
      (fun n hn => (hKI _ hq _ _ hσ1 hσ m _ (pos_of_mem_dyadic hm)
        (Nat.mul_pos (Int.natAbs_pos.mpr ha.ne') (pos_of_mem_dyadic hn)) ψ hψ).1.2.1)
      (fun n hn => (hKI _ hq _ _ hσ1 hσ m _ (pos_of_mem_dyadic hm)
        (Nat.mul_pos (Int.natAbs_pos.mpr ha.ne') (pos_of_mem_dyadic hn)) ψ hψ).1.2.2.1)
      (fun n hn => by
        have := (hKI _ hq _ _ hσ1 hσ m _ (pos_of_mem_dyadic hm)
          (Nat.mul_pos (Int.natAbs_pos.mpr ha.ne') (pos_of_mem_dyadic hn)) ψ hψ).1.2.2.2
        rw [hcast] at this; exact this)
  have outer := fin_spec (dyadic M) A
    (fun m => ∑ n ∈ dyadic (N / 2), B n * kloostermanSide (r * s) 1 (sigmaCusp r s) m (a' * n) ψ)
    (fun m p => ∑ n ∈ dyadic (N / 2), B n *
      holoTerm (D (r * s)) T 1 (sigmaCusp r s) m (a'.natAbs * n) ψ p)
    (fun m j => ∑ n ∈ dyadic (N / 2), B n *
      maassTermPlus (D (r * s)) T 1 (sigmaCusp r s) m (a'.natAbs * n) ψ j)
    (fun m c t => ∑ n ∈ dyadic (N / 2), B n *
      eisTermPlus (D (r * s)) T 1 (sigmaCusp r s) m (a'.natAbs * n) ψ c t)
    (1 / (2 * Real.pi) : ℂ) (1 / Real.pi : ℂ)
    (fun m hm => (inner m hm).1) (fun m hm => (inner m hm).2.1)
    (fun m hm => (inner m hm).2.2.1) (fun m hm => (inner m hm).2.2.2)
  refine ⟨outer.1, outer.2.1, outer.2.2.1, ?_⟩
  unfold blkHolo blkMaassP blkEisP
  rw [← outer.2.2.2]
  unfold blk
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring


/-- Finite linear combinations of Kuznetsov expansions without holomorphic part. -/
lemma fin_spec0 {ι J Cu : Type} [Fintype Cu] (s : Finset ι) (w : ι → ℂ) (K : ι → ℂ)
    (Mt : ι → J → ℂ) (E : ι → Cu → ℝ → ℂ) (cE : ℂ)
    (hM : ∀ i ∈ s, Summable (Mt i))
    (hE : ∀ i ∈ s, ∀ c, MeasureTheory.Integrable (E i c))
    (hK : ∀ i ∈ s, K i = ∑' j, Mt i j + cE * ∑ c, ∫ r, E i c r) :
    Summable (fun j => ∑ i ∈ s, w i * Mt i j) ∧
    (∀ c, MeasureTheory.Integrable (fun r => ∑ i ∈ s, w i * E i c r)) ∧
    ∑ i ∈ s, w i * K i = ∑' j, ∑ i ∈ s, w i * Mt i j
      + cE * ∑ c, ∫ r, ∑ i ∈ s, w i * E i c r := by
  have h := fin_spec (P := Empty) s w K (fun _ _ => 0) Mt E 0 cE
    (fun _ _ => summable_zero) hM hE (fun i hi => by simpa using hK i hi)
  refine ⟨h.2.1, h.2.2.1, ?_⟩
  simpa using h.2.2.2

/-- **Kuznetsov for a block, `a' < 0`** (`S(m,-n)` formula, no holomorphic term). -/
theorem blk_kuz_neg {D : SpectralFamily} {T : BesselTransforms} (hKI : KuznetsovIdentity D T)
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : Nat.Coprime r s) {a' : ℤ} (ha : a' < 0)
    (M N : ℝ) (A B : ℕ → ℂ) {ψ : ℝ → ℂ} (hψ : KuzTest ψ) :
    Summable (blkMaassM (D (r * s)) T r s a' M N A B ψ) ∧
    (∀ c, MeasureTheory.Integrable (blkEisM (D (r * s)) T r s a' M N A B ψ c)) ∧
    blk r s a' M N A B ψ =
      ∑' j, blkMaassM (D (r * s)) T r s a' M N A B ψ j
      + (1 / Real.pi : ℂ) * ∑ c, ∫ t, blkEisM (D (r * s)) T r s a' M N A B ψ c t := by
  have hq : 1 ≤ r * s := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hσ := isScalingMatrix_sigmaCusp r s hr hrs
  have hσ1 := isScalingMatrix_one (r * s)
  have hcast : ∀ n : ℕ, -((a'.natAbs * n : ℕ) : ℤ) = a' * n := by
    intro n; push_cast; rw [abs_of_neg ha]; ring
  have inner : ∀ m ∈ dyadic M, _ := fun m hm =>
    fin_spec0 (dyadic (N / 2)) B
      (fun n => kloostermanSide (r * s) 1 (sigmaCusp r s) m (a' * n) ψ)
      (fun n => maassTermMinus (D (r * s)) T 1 (sigmaCusp r s) m (a'.natAbs * n) ψ)
      (fun n => eisTermMinus (D (r * s)) T 1 (sigmaCusp r s) m (a'.natAbs * n) ψ)
      (1 / Real.pi : ℂ)
      (fun n hn => (hKI _ hq _ _ hσ1 hσ m _ (pos_of_mem_dyadic hm)
        (Nat.mul_pos (Int.natAbs_pos.mpr ha.ne) (pos_of_mem_dyadic hn)) ψ hψ).2.1)
      (fun n hn => (hKI _ hq _ _ hσ1 hσ m _ (pos_of_mem_dyadic hm)
        (Nat.mul_pos (Int.natAbs_pos.mpr ha.ne) (pos_of_mem_dyadic hn)) ψ hψ).2.2.1)
      (fun n hn => by
        have := (hKI _ hq _ _ hσ1 hσ m _ (pos_of_mem_dyadic hm)
          (Nat.mul_pos (Int.natAbs_pos.mpr ha.ne) (pos_of_mem_dyadic hn)) ψ hψ).2.2.2
        rw [hcast] at this; exact this)
  have outer := fin_spec0 (dyadic M) A
    (fun m => ∑ n ∈ dyadic (N / 2), B n * kloostermanSide (r * s) 1 (sigmaCusp r s) m (a' * n) ψ)
    (fun m j => ∑ n ∈ dyadic (N / 2), B n *
      maassTermMinus (D (r * s)) T 1 (sigmaCusp r s) m (a'.natAbs * n) ψ j)
    (fun m c t => ∑ n ∈ dyadic (N / 2), B n *
      eisTermMinus (D (r * s)) T 1 (sigmaCusp r s) m (a'.natAbs * n) ψ c t)
    (1 / Real.pi : ℂ)
    (fun m hm => (inner m hm).1) (fun m hm => (inner m hm).2.1) (fun m hm => (inner m hm).2.2)
  refine ⟨outer.1, outer.2.1, ?_⟩
  unfold blkMaassM blkEisM
  rw [← outer.2.2]
  unfold blk
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring


/-! ### Factorization of the Maass and Eisenstein summands -/

lemma cast_natAbs_pos {a' : ℤ} (ha : 0 < a') (n : ℕ) : ((a'.natAbs * n : ℕ) : ℤ) = a' * n := by
  push_cast; rw [abs_of_pos ha]

lemma cast_natAbs_neg {a' : ℤ} (ha : a' < 0) (n : ℕ) :
    -((a'.natAbs * n : ℕ) : ℤ) = a' * n := by
  push_cast; rw [abs_of_neg ha]; ring

lemma conj_maassLin {q : ℕ} (Dq : SpectralData q) (j : Dq.MaassIdx) (M : ℝ) (A : ℕ → ℂ) :
    (starRingEnd ℂ) (maassLin Dq j 1 M (fun m => (starRingEnd ℂ) (A m))) =
      ∑ m ∈ dyadic M, A m * (starRingEnd ℂ) (Dq.ρ j 1 m) := by
  simp [maassLin, map_sum]

lemma blkMaassP_eq {q : ℕ} (Dq : SpectralData q) (T : BesselTransforms) (r s : ℕ) {a' : ℤ}
    (ha : 0 < a') (M N : ℝ) (A B : ℕ → ℂ) (ψ : ℝ → ℂ) (j : Dq.MaassIdx) :
    blkMaassP Dq T r s a' M N A B ψ j =
      T.hat ψ (Dq.κ j) / Complex.cosh (Real.pi * Dq.κ j) *
        (starRingEnd ℂ) (maassLin Dq j 1 M (fun m => (starRingEnd ℂ) (A m))) *
        ablLeft a' (N / 2) B (Dq.ρ j (sigmaCusp r s)) := by
  rw [conj_maassLin]
  unfold blkMaassP ablLeft maassTermPlus
  simp only [Finset.mul_sum, Finset.sum_mul, cast_natAbs_pos ha]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  ring

lemma blkMaassM_eq {q : ℕ} (Dq : SpectralData q) (T : BesselTransforms) (r s : ℕ) {a' : ℤ}
    (ha : a' < 0) (M N : ℝ) (A B : ℕ → ℂ) (ψ : ℝ → ℂ) (j : Dq.MaassIdx) :
    blkMaassM Dq T r s a' M N A B ψ j =
      T.check ψ (Dq.κ j) / Complex.cosh (Real.pi * Dq.κ j) *
        (starRingEnd ℂ) (maassLin Dq j 1 M (fun m => (starRingEnd ℂ) (A m))) *
        ablLeft a' (N / 2) B (Dq.ρ j (sigmaCusp r s)) := by
  rw [conj_maassLin]
  unfold blkMaassM ablLeft maassTermMinus
  simp only [Finset.mul_sum, Finset.sum_mul, cast_natAbs_neg ha]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  ring

lemma conj_eisLin {q : ℕ} (Dq : SpectralData q) (c : Dq.CuspIdx) (M : ℝ) (A : ℕ → ℂ) (t : ℝ) :
    (starRingEnd ℂ) (eisLin Dq c 1 M (fun m => (starRingEnd ℂ) (A m)) t) =
      ∑ m ∈ dyadic M, A m * (starRingEnd ℂ) (Dq.eis c 1 m t) := by
  simp [eisLin, map_sum]

lemma blkEisP_eq {q : ℕ} (Dq : SpectralData q) (T : BesselTransforms) (r s : ℕ) {a' : ℤ}
    (ha : 0 < a') (M N : ℝ) (A B : ℕ → ℂ) (ψ : ℝ → ℂ) (c : Dq.CuspIdx) (t : ℝ) :
    blkEisP Dq T r s a' M N A B ψ c t =
      T.hat ψ t * (starRingEnd ℂ) (eisLin Dq c 1 M (fun m => (starRingEnd ℂ) (A m)) t) *
        ablLeft a' (N / 2) B (fun n => Dq.eis c (sigmaCusp r s) n t) := by
  rw [conj_eisLin]
  unfold blkEisP ablLeft eisTermPlus
  simp only [Finset.mul_sum, Finset.sum_mul, cast_natAbs_pos ha]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  ring

lemma blkEisM_eq {q : ℕ} (Dq : SpectralData q) (T : BesselTransforms) (r s : ℕ) {a' : ℤ}
    (ha : a' < 0) (M N : ℝ) (A B : ℕ → ℂ) (ψ : ℝ → ℂ) (c : Dq.CuspIdx) (t : ℝ) :
    blkEisM Dq T r s a' M N A B ψ c t =
      T.check ψ t * (starRingEnd ℂ) (eisLin Dq c 1 M (fun m => (starRingEnd ℂ) (A m)) t) *
        ablLeft a' (N / 2) B (fun n => Dq.eis c (sigmaCusp r s) n t) := by
  rw [conj_eisLin]
  unfold blkEisM ablLeft eisTermMinus
  simp only [Finset.mul_sum, Finset.sum_mul, cast_natAbs_neg ha]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  ring


/-! ### Factorization of the holomorphic summand -/

lemma sqrt_pow_inv (m n k : ℕ) (hk : 1 ≤ k) :
    ((((4 * Real.pi * Real.sqrt ((m : ℝ) * n) : ℝ) : ℂ)) ^ (k - 1))⁻¹ =
      (((4 * Real.pi) ^ (k - 1) : ℝ) : ℂ)⁻¹ * (((m : ℝ) ^ (-((k : ℝ) - 1) / 2) : ℝ) : ℂ) *
        ((n : ℂ) ^ (-(((k : ℂ) - 1) / 2))) := by
  have hn : ((n : ℂ) ^ (-(((k : ℂ) - 1) / 2))) = (((n : ℝ) ^ (-((k : ℝ) - 1) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
    congr 1; push_cast; ring
  rw [hn, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1
  have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
  have e : ∀ x : ℝ, 0 ≤ x → Real.sqrt x ^ (k - 1) = x ^ (((k : ℝ) - 1) / 2) := by
    intro x hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx, hk']; ring_nf
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Real.sqrt_mul hm0, mul_pow (4 * Real.pi), mul_pow (Real.sqrt _), e _ hm0, e _ hn0,
    neg_div, Real.rpow_neg hm0, Real.rpow_neg hn0, mul_inv, mul_inv, mul_assoc]

/-- Spectral weight of the weight-`k` holomorphic term:
`i^k (k-1)! (4π)^{1-k} φ̃(k-1)` for even `k ≥ 2`, else `0`. -/
def blkHoloCoef (T : BesselTransforms) (ψ : ℝ → ℂ) (k : ℕ) : ℂ :=
  if Even k ∧ 2 ≤ k then
    Complex.I ^ k * ((k - 1).factorial : ℂ) * (((4 * Real.pi) ^ (k - 1) : ℝ) : ℂ)⁻¹ *
      T.tilde ψ (k - 1)
  else 0

/-- The holomorphic coefficient function used by `ABLFactorizationHyp.holo`. -/
def holoF {q : ℕ} (Dq : SpectralData q) (σ : SL2R) (p : Σ k : ℕ, Fin (Dq.holoDim k))
    (n : ℤ) : ℂ :=
  if n ≤ 0 then 0 else ((n : ℂ) ^ (-(((p.1 : ℂ) - 1) / 2)) * Dq.ψ p.1 p.2 σ n)

lemma blkHolo_eq {q : ℕ} (Dq : SpectralData q) (T : BesselTransforms) (r s : ℕ) {a' : ℤ}
    (ha : 0 < a') (M N : ℝ) (A B : ℕ → ℂ) (ψ : ℝ → ℂ) (p : Σ k : ℕ, Fin (Dq.holoDim k)) :
    blkHolo Dq T r s a' M N A B ψ p =
      blkHoloCoef T ψ p.1 *
        (starRingEnd ℂ) (holoLin Dq p.1 p.2 1 M (fun m => (starRingEnd ℂ) (A m))) *
        ablLeft a' (N / 2) B (holoF Dq (sigmaCusp r s) p) := by
  unfold blkHolo holoLin ablLeft blkHoloCoef holoTerm
  simp only [map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  split_ifs with hk
  · simp only [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n hn => ?_
    have hn0 : 0 < n := pos_of_mem_dyadic hn
    have hpos : ¬ (a' * n ≤ 0) := by
      have : (0 : ℤ) < a' * n := mul_pos ha (by exact_mod_cast hn0)
      omega
    unfold holoF
    rw [if_neg hpos, div_eq_mul_inv, sqrt_pow_inv _ _ _ (by omega), cast_natAbs_pos ha]
    have hab : ((a'.natAbs : ℕ) : ℂ) = (a' : ℂ) := by
      have h1 : ((a'.natAbs : ℕ) : ℤ) = a' := Int.natAbs_of_nonneg ha.le
      rw [← Int.cast_natCast, h1]
    push_cast
    rw [hab, mul_comm (a' : ℂ) (n : ℂ)]
    ring
  · simp

end Thm102S

end Goldbach1745928.V7.Spectral
