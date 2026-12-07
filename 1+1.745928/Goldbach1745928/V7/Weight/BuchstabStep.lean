import Goldbach1745928.V7.Weight.Terms

/-!
# One exact Buchstab step for marked counts (member eunha2)

`markedCount N r D h = markedCount N r D z + markedCount N (r+1) (extendDomain D z h) lastCut`:
sifting the marked remainders to the small cutoff `N^h` splits into those surviving the
larger cutoff `N^{z(t)}` and those whose least sieve prime `q ∈ [N^h, N^{z(t)})` becomes a
new (smallest) mark, sifted to `q` itself. This is the exact identity behind the Buchstab
trees of `S₁, S₂, S₃, S₈, S₉` (V7 §5).
-/

namespace Goldbach1745928.V7.Weight

open Finset MeasureTheory
open scoped Classical

/-- Append a new smallest mark `t_r ∈ [h, z(t))`. -/
def extendDomain {r : ℕ} (D : Set (Fin r → ℝ)) (z : (Fin r → ℝ) → ℝ) (h : ℝ) :
    Set (Fin (r + 1) → ℝ) :=
  {t | Fin.init t ∈ D ∧ h ≤ t (Fin.last r) ∧ t (Fin.last r) < z (Fin.init t)}

/-- Cutoff at the last (smallest) mark: `S(𝒜_{ℓ}, ℓ_r)`. -/
def lastCut {r : ℕ} : (Fin (r + 1) → ℝ) → ℝ := fun t => t (Fin.last r)

theorem rpow_log_div {N q : ℕ} (hN : 2 ≤ N) (hq : 0 < q) :
    (N : ℝ) ^ (Real.log q / Real.log N) = q := by
  have h1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hl : 0 < Real.log N := Real.log_pos h1
  rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hl.ne',
    Real.exp_log (by exact_mod_cast hq)]

theorem expo_snoc {r : ℕ} (N : ℕ) (ℓ : Fin r → ℕ) (q : ℕ) :
    expo N (Fin.snoc ℓ q : Fin (r + 1) → ℕ) =
      Fin.snoc (expo N ℓ) (Real.log q / Real.log N) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [expo]
  · simp [expo]

theorem expo_init {r : ℕ} (N : ℕ) (ℓ : Fin (r + 1) → ℕ) :
    Fin.init (expo N ℓ) = expo N (Fin.init ℓ) := rfl

theorem strictAnti_snoc {r : ℕ} {f : Fin r → ℕ} {x : ℕ} (hf : StrictAnti f)
    (hx : ∀ i, x < f i) : StrictAnti (Fin.snoc f x : Fin (r + 1) → ℕ) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => exact absurd hij (lt_irrefl _)
    | cast i => simpa using hx i
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact hf (Fin.castSucc_lt_castSucc_iff.mp hij)

theorem strictAnti_init {r : ℕ} {f : Fin (r + 1) → ℕ} (hf : StrictAnti f) :
    StrictAnti (Fin.init f) := fun _ _ hij => hf (Fin.castSucc_lt_castSucc_iff.mpr hij)

/-- The new-mark tuples of one remainder `n` are the pairs (old tuple, least sieve prime). -/
theorem card_extend_eq {N r : ℕ} (hN : 2 ≤ N) (D : Set (Fin r → ℝ)) (z : (Fin r → ℝ) → ℝ)
    (h : ℝ) (hz_le : ∀ t ∈ D, ∀ i, z t ≤ t i) (n : ℕ) :
    (((markTuples N r D).filter fun ℓ => (∏ i, ℓ i) ∣ n).sigma fun ℓ =>
        (Buchstab.interval (allowedPrimes N) ((N : ℝ) ^ h) ((N : ℝ) ^ z (expo N ℓ))).filter
          fun q => q ∣ n ∧ Buchstab.survives (allowedPrimes N) (q : ℝ) n).card =
      ((markTuples N (r + 1) (extendDomain D z h)).filter fun ℓ =>
        (∏ i, ℓ i) ∣ n ∧
          Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ lastCut (expo N ℓ)) n).card := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hprime : ∀ q ∈ allowedPrimes N, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2.1
  refine Finset.card_bij' (fun x _ => (Fin.snoc x.1 x.2 : Fin (r + 1) → ℕ))
    (fun ℓ _ => ⟨Fin.init ℓ, ℓ (Fin.last r)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨ℓ, q⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, markTuples, Fintype.mem_piFinset,
      Buchstab.interval] at hx
    obtain ⟨⟨⟨hall, hanti, hD⟩, hdvd⟩, ⟨hqP, hqh, hqz⟩, hqn, hsurv⟩ := hx
    have hqp := hprime q hqP
    have hlt : ∀ i, q < ℓ i := by
      intro i
      have h1 : (q : ℝ) < (N : ℝ) ^ (expo N ℓ i) :=
        hqz.trans_le (Real.rpow_le_rpow_of_exponent_le hN1 (hz_le _ hD i))
      rw [expo, rpow_log_div hN (hprime _ (hall i)).pos] at h1
      exact_mod_cast h1
    have hcop : Nat.Coprime (∏ i, ℓ i) q := by
      rw [Nat.coprime_prod_left_iff]
      intro i _
      exact (Nat.coprime_primes (hprime _ (hall i)) hqp).mpr (hlt i).ne'
    simp only [Finset.mem_filter, markTuples, Fintype.mem_piFinset]
    refine ⟨⟨fun i => ?_, strictAnti_snoc hanti hlt, ?_⟩, ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa using hqP
      | cast i => simpa using hall i
    · rw [expo_snoc]
      refine ⟨by simpa using hD, ?_, ?_⟩
      · simp only [Fin.snoc_last]
        exact (rpow_le_natCast_iff hN hqp.pos h).mp hqh
      · simp only [Fin.snoc_last, Fin.init_snoc]
        exact (natCast_lt_rpow_iff hN hqp.pos _).mp hqz
    · rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact hcop.mul_dvd_of_dvd_of_dvd hdvd hqn
    · rw [expo_snoc]
      simp only [lastCut, Fin.snoc_last]
      rwa [rpow_log_div hN hqp.pos]
  · intro ℓ hℓ
    simp only [Finset.mem_filter, markTuples, Fintype.mem_piFinset] at hℓ
    obtain ⟨⟨hall, hanti, hD⟩, hdvd, hsurv⟩ := hℓ
    obtain ⟨hD0, hh, hzl⟩ := hD
    have hqP := hall (Fin.last r)
    have hqp := hprime _ hqP
    rw [Fin.prod_univ_castSucc] at hdvd
    simp only [Finset.mem_sigma, Finset.mem_filter, markTuples, Fintype.mem_piFinset,
      Buchstab.interval]
    refine ⟨⟨⟨fun i => hall _, strictAnti_init hanti, hD0⟩, dvd_trans (dvd_mul_right _ _) hdvd⟩,
      ⟨hqP, (rpow_le_natCast_iff hN hqp.pos h).mpr hh, ?_⟩, dvd_trans (dvd_mul_left _ _) hdvd, ?_⟩
    · exact (natCast_lt_rpow_iff hN hqp.pos _).mpr hzl
    · simp only [lastCut, expo] at hsurv
      rwa [rpow_log_div hN hqp.pos] at hsurv
  · rintro ⟨ℓ, q⟩ _
    simp
  · intro ℓ _
    simp

/-- Exact Buchstab step for one remainder `n`. -/
theorem card_buchstab_step {N r : ℕ} (hN : 2 ≤ N) (D : Set (Fin r → ℝ))
    (z : (Fin r → ℝ) → ℝ) (h : ℝ) (hz_ge : ∀ t ∈ D, h ≤ z t)
    (hz_le : ∀ t ∈ D, ∀ i, z t ≤ t i) (n : ℕ) :
    ((markTuples N r D).filter fun ℓ => (∏ i, ℓ i) ∣ n ∧
        Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ (constCut h : (Fin r → ℝ) → ℝ) (expo N ℓ)) n).card =
      ((markTuples N r D).filter fun ℓ => (∏ i, ℓ i) ∣ n ∧
        Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ z (expo N ℓ)) n).card +
      ((markTuples N (r + 1) (extendDomain D z h)).filter fun ℓ => (∏ i, ℓ i) ∣ n ∧
        Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ lastCut (expo N ℓ)) n).card := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  rw [← card_extend_eq hN D z h hz_le n, Finset.card_sigma]
  simp only [← Finset.filter_filter, Finset.card_filter (p := fun ℓ => Buchstab.survives _ _ n)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hD : expo N ℓ ∈ D := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).2.2
  have hw : (N : ℝ) ^ h ≤ (N : ℝ) ^ z (expo N ℓ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (hz_ge _ hD)
  have key := Buchstab.pointwise (primes := allowedPrimes N) hw n
  have hs : ∀ w : ℝ, (if Buchstab.survives (allowedPrimes N) w n then 1 else 0) =
      Buchstab.sifted (allowedPrimes N) w n := by
    intro w
    unfold Buchstab.sifted
    split_ifs <;> rfl
  simp only [constCut, hs]
  calc _ = Buchstab.sifted (allowedPrimes N) ((N : ℝ) ^ h) n := by
        unfold Buchstab.sifted; split_ifs <;> simp_all
    _ = _ := by rw [key, Finset.sum_filter]; rfl

theorem markedCount_buchstab {N r : ℕ} (hN : 2 ≤ N) (D : Set (Fin r → ℝ))
    (z : (Fin r → ℝ) → ℝ) (h : ℝ) (hz_ge : ∀ t ∈ D, h ≤ z t)
    (hz_le : ∀ t ∈ D, ∀ i, z t ≤ t i) :
    markedCount N r D (constCut h) =
      markedCount N r D z + markedCount N (r + 1) (extendDomain D z h) lastCut := by
  unfold markedCount
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => card_buchstab_step hN D z h hz_ge hz_le (N - p)

/-- Exact Buchstab step in units of `H_N`. -/
theorem markedNormalized_buchstab {N r : ℕ} (hN : 2 ≤ N) (D : Set (Fin r → ℝ))
    (z : (Fin r → ℝ) → ℝ) (h : ℝ) (hz_ge : ∀ t ∈ D, h ≤ z t)
    (hz_le : ∀ t ∈ D, ∀ i, z t ≤ t i) :
    markedNormalized r D (constCut h) N =
      markedNormalized r D z N + markedNormalized (r + 1) (extendDomain D z h) lastCut N := by
  unfold markedNormalized
  rw [markedCount_buchstab hN D z h hz_ge hz_le, Nat.cast_add, add_div]

theorem markTuples_inter (N r : ℕ) (D S : Set (Fin r → ℝ)) :
    markTuples N r (D ∩ S) = (markTuples N r D).filter fun ℓ => expo N ℓ ∈ S := by
  ext ℓ
  simp [markTuples, and_assoc]

theorem markTuples_diff (N r : ℕ) (D S : Set (Fin r → ℝ)) :
    markTuples N r (D \ S) = (markTuples N r D).filter fun ℓ => expo N ℓ ∉ S := by
  ext ℓ
  simp [markTuples, and_assoc]

/-- Splitting a marked domain along a measurable piece. -/
theorem markedNormalized_split (N r : ℕ) (D S : Set (Fin r → ℝ)) (z : (Fin r → ℝ) → ℝ) :
    markedNormalized r D z N =
      markedNormalized r (D ∩ S) z N + markedNormalized r (D \ S) z N := by
  unfold markedNormalized markedCount
  rw [← add_div, ← Nat.cast_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [markTuples_inter, markTuples_diff, Finset.filter_filter, Finset.filter_filter]
  rw [← Finset.card_filter_add_card_filter_not (s := (markTuples N r D).filter _)
    (p := fun ℓ => expo N ℓ ∈ S), Finset.filter_filter, Finset.filter_filter]
  congr 2 <;> ext ℓ <;> simp only [Finset.mem_filter] <;> tauto

end Goldbach1745928.V7.Weight
