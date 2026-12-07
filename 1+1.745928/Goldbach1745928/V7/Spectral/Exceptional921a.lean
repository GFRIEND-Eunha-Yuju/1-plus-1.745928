import Goldbach1745928.V7.Spectral.Exceptional92

/-!
# (9.21) preparations: the twisted bound over the switched levels (owner: spec2)

The switched levels `c ∈ (P, 4096P]` are covered by three blocks `(16^iP, 16^{i+1}P]`; partial
summation (9.23) (`excS_partial`) then bounds the twisted sums by untwisted ones.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

lemma twc_eq_cpow (N : ℝ) (N1 : ℕ) (τ : ℝ) :
    twc N N1 τ = fun k => if ⌊N⌋₊ < k ∧ k ≤ N1 then ((k : ℕ) : ℂ) ^ ((τ : ℂ) * I) else 0 := by
  funext k
  unfold twc indC
  split_ifs with h
  · rw [one_mul]
    have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [Complex.cpow_def_of_ne_zero hk, phase, ← Complex.natCast_log]
    congr 1; ring
  · rw [zero_mul]

lemma sum_blocks {P : ℝ} (hP : 0 ≤ P) (S : Finset ℕ)
    (hS : ∀ c ∈ S, P < c ∧ (c : ℝ) ≤ 4096 * P) (f : ℕ → ℝ) (hf : ∀ c, 0 ≤ f c) :
    ∑ c ∈ S, f c ≤ ∑ c ∈ Ioc ⌊P⌋₊ ⌊16 * P⌋₊, f c + ∑ c ∈ Ioc ⌊16 * P⌋₊ ⌊16 * (16 * P)⌋₊, f c +
      ∑ c ∈ Ioc ⌊256 * P⌋₊ ⌊16 * (256 * P)⌋₊, f c := by
  have hsub : S ⊆ Ioc ⌊P⌋₊ ⌊4096 * P⌋₊ := fun c hc => by
    obtain ⟨h1, h2⟩ := hS c hc
    exact Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hP).mpr h1, Nat.le_floor h2⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => hf c).trans (le_of_eq ?_)
  rw [show (16 : ℝ) * (16 * P) = 256 * P by ring, show (16 : ℝ) * (256 * P) = 4096 * P by ring]
  have m1 : ⌊P⌋₊ ≤ ⌊16 * P⌋₊ := Nat.floor_le_floor (by linarith)
  have m2 : ⌊16 * P⌋₊ ≤ ⌊256 * P⌋₊ := Nat.floor_le_floor (by linarith)
  have m3 : ⌊256 * P⌋₊ ≤ ⌊4096 * P⌋₊ := Nat.floor_le_floor (by linarith)
  rw [Finset.sum_Ioc_consecutive _ m1 m2, Finset.sum_Ioc_consecutive _ (m1.trans m2) m3]

/-- The hypothesis of `excS_lemma92` from bounds on three untwisted blocks. -/
theorem bnd_from_blocks {D : SpectralFamily} (hKS : KimSarnakHyp D) (hM : MaassLS D)
    {P Y N : ℝ} (hP : 0 ≤ P) (hY : 1 ≤ Y) (hN : 1 ≤ N) {N1 : ℕ} (h1 : ⌊N⌋₊ < N1)
    (h2 : N1 ≤ ⌊2 * N⌋₊) (S : Finset ℕ) (hS : ∀ c ∈ S, P < c ∧ (c : ℝ) ≤ 4096 * P)
    {B0 B1 B2 : ℝ}
    (hB0 : ∀ n : ℕ, ⌊N⌋₊ < n → n ≤ N1 → excS D P Y N (indC ⌊N⌋₊ n) ≤ B0)
    (hB1 : ∀ n : ℕ, ⌊N⌋₊ < n → n ≤ N1 → excS D (16 * P) Y N (indC ⌊N⌋₊ n) ≤ B1)
    (hB2 : ∀ n : ℕ, ⌊N⌋₊ < n → n ≤ N1 → excS D (256 * P) Y N (indC ⌊N⌋₊ n) ≤ B2) :
    ∀ τ : ℝ, ∑ c ∈ S, ∑' j, excTerm (D c) Y N (twc N N1 τ) j ≤
      (1 + τ ^ 2) * (8 * (B0 + B1 + B2)) := by
  intro τ
  have hb := sum_blocks hP S hS (fun c => ∑' j, excTerm (D c) Y N (twc N N1 τ) j)
    (fun c => tsum_nonneg fun j => excTerm_nonneg _ (by linarith) N _ j)
  have e : ∀ Q' : ℝ, ∑ c ∈ Ioc ⌊Q'⌋₊ ⌊16 * Q'⌋₊, ∑' j, excTerm (D c) Y N (twc N N1 τ) j =
      excS D Q' Y N (twc N N1 τ) := fun Q' => rfl
  rw [e, e, show (16 : ℝ) * (256 * P) = 16 * (256 * P) from rfl, e] at hb
  rw [twc_eq_cpow] at hb
  have p0 := excS_partial hKS hM hP hY hN τ h1 h2 hB0
  have p1 := excS_partial hKS hM (by linarith) hY hN τ h1 h2 hB1
  have p2 := excS_partial hKS hM (by linarith) hY hN τ h1 h2 hB2
  have n0 := (excS_nonneg D P (by linarith) N _).trans (hB0 N1 h1 le_rfl)
  have n1 := (excS_nonneg D (16 * P) (by linarith) N _).trans (hB1 N1 h1 le_rfl)
  have n2 := (excS_nonneg D (256 * P) (by linarith) N _).trans (hB2 N1 h1 le_rfl)
  rw [twc_eq_cpow]
  have ht : 0 ≤ τ ^ 2 := sq_nonneg τ
  nlinarith

end Goldbach1745928.V7.Spectral
