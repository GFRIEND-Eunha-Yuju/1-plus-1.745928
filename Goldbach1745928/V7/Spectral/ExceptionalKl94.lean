import Goldbach1745928.V7.Spectral.ExceptionalAbel
import Goldbach1745928.V7.Spectral.LargeSieveInfty

/-!
# Theorem 9.4 on shifted boxes (owner: spec2)

`∑_{k≤K} ‖∑_{a<m≤M'} ∑_{a<n≤N'} S(m,n;k)‖ ≤ 4 C_ε (K M₁²)^ε (K² + K M₁²)` for
`1 ≤ a, M', N' ≤ M₁`, by inclusion–exclusion from `kloosterman_sum_sum`.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

lemma Ioc_eq_sdiff_Icc {a M : ℕ} (_h : a ≤ M) : Ioc a M = Icc 1 M \ Icc 1 a := by
  ext x; simp only [mem_Ioc, mem_sdiff, mem_Icc]; omega

lemma sum_Ioc_eq_sub {a M : ℕ} (h : a ≤ M) (f : ℕ → ℂ) :
    ∑ m ∈ Ioc a M, f m = ∑ m ∈ Icc 1 M, f m - ∑ m ∈ Icc 1 a, f m := by
  rw [Ioc_eq_sdiff_Icc h, Finset.sum_sdiff_eq_sub (Icc_subset_Icc_right h)]

/-- `F(M,N) = ∑_{m≤M} ∑_{n≤N} S(m,n;k)`. -/
def klBox (k M N : ℕ) : ℂ :=
  ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, kloosterman m n k

lemma box_incl_excl (k a M N : ℕ) (hM : a ≤ M) (hN : a ≤ N) :
    ∑ m ∈ Ioc a M, ∑ n ∈ Ioc a N, kloosterman m n k =
      klBox k M N - klBox k a N - klBox k M a + klBox k a a := by
  unfold klBox
  rw [sum_Ioc_eq_sub hM]
  simp_rw [sum_Ioc_eq_sub hN]
  simp only [Finset.sum_sub_distrib]
  ring

theorem kl_box_bound :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ K a M' N' M1 : ℕ, 1 ≤ K → 1 ≤ a → a ≤ M' → a ≤ N' →
      M' ≤ M1 → N' ≤ M1 →
      ∑ k ∈ Icc 1 K, ‖∑ m ∈ Ioc a M', ∑ n ∈ Ioc a N', kloosterman m n k‖ ≤
        4 * C * ((K : ℝ) * M1 * M1) ^ ε * ((K : ℝ) ^ 2 + K * M1 * M1) := by
  intro ε hε
  obtain ⟨C0, hC0⟩ := kloosterman_sum_sum ε hε
  refine ⟨max C0 0, le_max_right _ _, fun K a M' N' M1 hK ha hM hN hM1 hN1 => ?_⟩
  set C := max C0 0
  have hb : ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → M ≤ M1 → N ≤ M1 →
      ∑ k ∈ Icc 1 K, ‖klBox k M N‖ ≤
        C * ((K : ℝ) * M1 * M1) ^ ε * ((K : ℝ) ^ 2 + K * M1 * M1) := by
    intro M N h1 h2 h3 h4
    refine (hC0 K M N hK h1 h2).trans ?_
    have hK0 : (0 : ℝ) ≤ K := by positivity
    have h3' : (M : ℝ) ≤ M1 := by exact_mod_cast h3
    have h4' : (N : ℝ) ≤ M1 := by exact_mod_cast h4
    have hM0 : (0 : ℝ) ≤ M := by positivity
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hp : ((K : ℝ) * M * N) ^ ε ≤ ((K : ℝ) * M1 * M1) ^ ε :=
      Real.rpow_le_rpow (by positivity) (by gcongr) hε.le
    have hq : (K : ℝ) ^ 2 + K * M * N ≤ (K : ℝ) ^ 2 + K * M1 * M1 := by gcongr
    calc C0 * ((K : ℝ) * M * N) ^ ε * ((K : ℝ) ^ 2 + K * M * N)
        ≤ C * ((K : ℝ) * M * N) ^ ε * ((K : ℝ) ^ 2 + K * M * N) := by
          gcongr; exact le_max_left _ _
      _ ≤ _ := by gcongr
  have hMa : 1 ≤ M' := le_trans ha hM
  have hNa : 1 ≤ N' := le_trans ha hN
  have haM1 : a ≤ M1 := le_trans hM hM1
  have e := fun k => box_incl_excl k a M' N' hM hN
  simp_rw [e]
  have key : ∀ k ∈ Icc 1 K, ‖klBox k M' N' - klBox k a N' - klBox k M' a + klBox k a a‖ ≤
      ‖klBox k M' N'‖ + ‖klBox k a N'‖ + ‖klBox k M' a‖ + ‖klBox k a a‖ := by
    intro k _
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
  refine (Finset.sum_le_sum key).trans ?_
  simp only [Finset.sum_add_distrib]
  have := hb M' N' hMa hNa hM1 hN1
  have := hb a N' ha hNa haM1 hN1
  have := hb M' a hMa ha hM1 haM1
  have := hb a a ha ha haM1 haM1
  linarith

end Goldbach1745928.V7.Spectral

namespace Goldbach1745928.V7.Spectral

/-- The Kloosterman side at the cusp `∞` of `Γ₀(q)` as a finite sum, when `φ(4π√(mn)/k) = 0`
for `k > K`. -/
theorem kloostermanSide_infty {q : ℕ} (m n : ℤ) (φ : ℝ → ℂ) (K : ℕ)
    (hφ : ∀ k : ℕ, K < k → φ (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / k) = 0) :
    kloostermanSide q 1 1 m n φ =
      ∑ k ∈ (Icc 1 K).filter (fun k => q ∣ k),
        (((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * kloosterman m n k *
          φ (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / k) := by
  set f : ℝ → ℂ := fun γ => (((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q 1 1 m n γ *
      φ (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ)
  unfold kloostermanSide
  change ∑' γ : modulusSet q 1 1, f γ = _
  rw [tsum_subtype (modulusSet q 1 1) f]
  set s := (Icc 1 K).filter (fun k => q ∣ k)
  rw [tsum_eq_sum (s := s.image (fun k : ℕ => (k : ℝ)))]
  · rw [Finset.sum_image (fun x _ y _ h => by exact_mod_cast h)]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hqk⟩ := Finset.mem_filter.mp hk
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk1).1
    rw [Set.indicator_of_mem (mem_modulusSet_one.mpr ⟨k, hk0, hqk, rfl⟩)]
    simp only [f]
    rw [kloostermanSum_one_eq hk0 hqk]
  · intro γ hγ
    by_cases hm : γ ∈ modulusSet q 1 1
    · rw [Set.indicator_of_mem hm]
      obtain ⟨k, hk0, hqk, rfl⟩ := mem_modulusSet_one.mp hm
      have hK : K < k := by
        by_contra hle
        apply hγ
        exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hk0, by omega⟩, hqk⟩, rfl⟩
      simp only [f]
      rw [hφ k hK, mul_zero]
    · exact Set.indicator_of_notMem hm _

end Goldbach1745928.V7.Spectral
