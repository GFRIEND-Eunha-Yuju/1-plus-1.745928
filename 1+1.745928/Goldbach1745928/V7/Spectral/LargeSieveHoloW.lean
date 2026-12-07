import Goldbach1745928.V7.Spectral.LargeSieveHoloRed

/-!
# Holomorphic strong large sieve: weighted Petersson reduction (owner: yuju)

`holo_identity`: the exact Petersson identity for one even weight `k ≥ 2`;
`holo_weighted`: for a finite set of even weights and nonnegative weights `w k`,
`∑ w_k c_k ∑_j |holoLin|² ≤ α (∑ w_k (k-1)) ‖a‖² + 2π|β| ‖B(W)‖`, where
`W = ∑_k w_k (k-1) (-1)^{k/2} J_{k-1}` and `B = kloostermanBilin`.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

theorem holo_identity {D : SpectralFamily} (hK : KuznetsovHyp D) :
    ∃ α β : ℝ, 0 < α ∧ β ≠ 0 ∧ ∀ q : ℕ, 1 ≤ q → ∀ σ : SL2R, IsScalingMatrix q σ →
      ∀ k : ℕ, Even k → 2 ≤ k → ∀ N : ℝ, ∀ a : ℕ → ℂ,
        ((((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
            ∑ j : Fin ((D q).holoDim k), ‖holoLin (D q) k j σ N a‖ ^ 2 : ℝ) : ℂ) =
          ((k - 1 : ℕ) : ℂ) * ((α : ℂ) * (l2sq N a : ℂ) + (β : ℂ) * (2 * Real.pi * (-1 : ℂ) ^ (k / 2))
            * kloostermanBilin q σ N a (besselJ ((k : ℂ) - 1))) := by
  obtain ⟨α, β, hα, hβ, H⟩ := hK.petersson
  refine ⟨α, β, hα, hβ, fun q hq σ hσ k hke hk N a => ?_⟩
  set c : ℝ := ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) with hc
  set P : ℕ → ℕ → ℂ := fun m n => (((k - 2).factorial : ℝ) : ℂ) /
      ((4 * Real.pi * Real.sqrt ((m : ℝ) * n) : ℝ) : ℂ) ^ (k - 1) with hP
  have hPw : ∀ m n : ℕ, ((c * (hw k m * hw k n) : ℝ) : ℂ) = ((k - 1 : ℕ) : ℂ) * P m n := by
    intro m n
    rw [hc, hw, hw, holo_weight m n k hk, hP]; push_cast; ring
  have E : ((c * ∑ j : Fin ((D q).holoDim k), ‖holoLin (D q) k j σ N a‖ ^ 2 : ℝ) : ℂ) =
      ((k - 1 : ℕ) : ℂ) * ((α : ℂ) * (l2sq N a : ℂ) + (β : ℂ) * (2 * Real.pi * (-1 : ℂ) ^ (k / 2))
        * kloostermanBilin q σ N a (besselJ ((k : ℂ) - 1))) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    simp_rw [holoLin_sq]
    rw [Finset.sum_comm]
    have : ∀ m ∈ dyadic N, ∑ j : Fin ((D q).holoDim k), ∑ n ∈ dyadic N, conj (a m) * a n *
        (((hw k m * hw k n : ℝ) : ℂ) * (conj ((D q).ψ k j σ m) * (D q).ψ k j σ n)) =
        ∑ n ∈ dyadic N, conj (a m) * a n * (((hw k m * hw k n : ℝ) : ℂ) *
          ∑ j : Fin ((D q).holoDim k), conj ((D q).ψ k j σ m) * (D q).ψ k j σ n) := by
      intro m _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl this, Finset.mul_sum]
    have h2 : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N, (c : ℂ) * (conj (a m) * a n *
        (((hw k m * hw k n : ℝ) : ℂ) *
          ∑ j : Fin ((D q).holoDim k), conj ((D q).ψ k j σ m) * (D q).ψ k j σ n)) =
        ((k - 1 : ℕ) : ℂ) * (conj (a m) * a n * ((if m = n then (α : ℂ) else 0) +
          (β : ℂ) * (2 * Real.pi * (-1 : ℂ) ^ (k / 2)) *
            kloostermanSide q σ σ m n (besselJ ((k : ℂ) - 1)))) := by
      intro m hm n hn
      rw [← (H q hq σ hσ k hke hk m n (mem_dyadic_pos hm) (mem_dyadic_pos hn)).2]
      have := hPw m n
      rw [Complex.ofReal_mul] at this
      calc (c : ℂ) * (conj (a m) * a n * (((hw k m * hw k n : ℝ) : ℂ) *
            ∑ j : Fin ((D q).holoDim k), conj ((D q).ψ k j σ m) * (D q).ψ k j σ n))
          = ((c : ℂ) * ((hw k m * hw k n : ℝ) : ℂ)) * (conj (a m) * a n *
            ∑ j : Fin ((D q).holoDim k), conj ((D q).ψ k j σ m) * (D q).ψ k j σ n) := by ring
        _ = _ := by rw [this, hP]; ring
    rw [Finset.sum_congr rfl fun m hm => (Finset.mul_sum _ _ _).trans
      (Finset.sum_congr rfl fun n hn => h2 m hm n hn)]
    simp_rw [← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [diag_bilin]
    unfold kloostermanBilin
    simp_rw [Finset.mul_sum]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  exact E

/-- `kloostermanSide` is linear in the kernel over finite sums (given summability). -/
lemma kloostermanSide_finsetSum (q : ℕ) (σ : SL2R) (m n : ℤ) (S : Finset ℕ) (c : ℕ → ℂ)
    (φ : ℕ → ℝ → ℂ)
    (hs : ∀ k ∈ S, Summable (fun γ : modulusSet q σ σ =>
      (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
        φ k (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ))) :
    kloostermanSide q σ σ m n (fun x => ∑ k ∈ S, c k * φ k x) =
      ∑ k ∈ S, c k * kloostermanSide q σ σ m n (φ k) := by
  unfold kloostermanSide
  have e : ∀ γ : modulusSet q σ σ, (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
      (∑ k ∈ S, c k * φ k (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ)) =
      ∑ k ∈ S, c k * ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
        φ k (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ)) := fun γ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [tsum_congr e, Summable.tsum_finsetSum fun k hk => (hs k hk).mul_left (c k)]
  exact Finset.sum_congr rfl fun k _ => tsum_mul_left

lemma kloostermanBilin_finsetSum (q : ℕ) (σ : SL2R) (N : ℝ) (a : ℕ → ℂ) (S : Finset ℕ)
    (c : ℕ → ℂ) (φ : ℕ → ℝ → ℂ)
    (hs : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N, ∀ k ∈ S, Summable (fun γ : modulusSet q σ σ =>
      (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
        φ k (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ))) :
    kloostermanBilin q σ N a (fun x => ∑ k ∈ S, c k * φ k x) =
      ∑ k ∈ S, c k * kloostermanBilin q σ N a (φ k) := by
  unfold kloostermanBilin
  have : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N, kloostermanSide q σ σ m n (fun x => ∑ k ∈ S, c k * φ k x)
      = ∑ k ∈ S, c k * kloostermanSide q σ σ m n (φ k) := fun m hm n hn =>
    kloostermanSide_finsetSum q σ m n S c φ (by
      intro k hk; have := hs m hm n hn k hk; simpa using this)
  calc ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        kloostermanSide q σ σ m n (fun x => ∑ k ∈ S, c k * φ k x)
      = ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, ∑ k ∈ S, c k * (conj (a m) * a n *
          kloostermanSide q σ σ m n (φ k)) := by
        refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
        rw [this m hm n hn, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ m ∈ dyadic N, ∑ k ∈ S, ∑ n ∈ dyadic N, c k * (conj (a m) * a n *
          kloostermanSide q σ σ m n (φ k)) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]

/-- The holomorphic kernel attached to weights `w` on a finite set `S` of weights. -/
def holoKer (S : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑ k ∈ S, (((w k * ((k - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (k / 2) * besselJ ((k : ℂ) - 1) x)

/-- **Weighted Petersson reduction.** -/
theorem holo_weighted {D : SpectralFamily} (hK : KuznetsovHyp D) :
    ∃ α β : ℝ, 0 < α ∧ ∀ q : ℕ, 1 ≤ q → ∀ σ : SL2R, IsScalingMatrix q σ →
      ∀ S : Finset ℕ, (∀ k ∈ S, Even k ∧ 2 ≤ k) → ∀ w : ℕ → ℝ, (∀ k, 0 ≤ w k) →
      ∀ N : ℝ, ∀ a : ℕ → ℂ,
        ∑ k ∈ S, w k * (((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
            ∑ j : Fin ((D q).holoDim k), ‖holoLin (D q) k j σ N a‖ ^ 2) ≤
          α * (∑ k ∈ S, w k * ((k - 1 : ℕ) : ℝ)) * l2sq N a +
            2 * Real.pi * |β| * ‖kloostermanBilin q σ N a (holoKer S w)‖ := by
  obtain ⟨α, β, hα, -, H⟩ := holo_identity hK
  obtain ⟨α0, β0, -, -, HP⟩ := hK.petersson
  refine ⟨α, β, hα, fun q hq σ hσ S hS w hw N a => ?_⟩
  set L := ∑ k ∈ S, w k * (((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
      ∑ j : Fin ((D q).holoDim k), ‖holoLin (D q) k j σ N a‖ ^ 2) with hL
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
  have hKB : kloostermanBilin q σ N a (holoKer S w) = ∑ k ∈ S,
      (((w k * ((k - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
        kloostermanBilin q σ N a (fun x => (-1 : ℂ) ^ (k / 2) * besselJ ((k : ℂ) - 1) x) := by
    unfold holoKer
    refine kloostermanBilin_finsetSum q σ N a S _ _ fun m hm n hn k hk => ?_
    have := (HP q hq σ hσ k (hS k hk).1 (hS k hk).2 m n (mem_dyadic_pos hm)
      (mem_dyadic_pos hn)).1
    refine (this.mul_left ((-1 : ℂ) ^ (k / 2))).congr fun γ => ?_
    ring
  have hpull : ∀ k ∈ S, kloostermanBilin q σ N a
      (fun x => (-1 : ℂ) ^ (k / 2) * besselJ ((k : ℂ) - 1) x) =
      (-1 : ℂ) ^ (k / 2) * kloostermanBilin q σ N a (besselJ ((k : ℂ) - 1)) := by
    intro k hk
    have := kloostermanBilin_finsetSum q σ N a {k} (fun _ => (-1 : ℂ) ^ (k / 2))
      (fun _ => besselJ ((k : ℂ) - 1)) (fun m hm n hn k' _ => by
        exact (HP q hq σ hσ k (hS k hk).1 (hS k hk).2 m n (mem_dyadic_pos hm)
          (mem_dyadic_pos hn)).1)
    simpa using this
  have E1 : (L : ℂ) = ∑ k ∈ S, (w k : ℂ) * (((k - 1 : ℕ) : ℂ) * ((α : ℂ) * (l2sq N a : ℂ) +
      (β : ℂ) * (2 * Real.pi * (-1 : ℂ) ^ (k / 2)) *
        kloostermanBilin q σ N a (besselJ ((k : ℂ) - 1)))) := by
    rw [hL, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Complex.ofReal_mul, H q hq σ hσ k (hS k hk).1 (hS k hk).2 N a]
  have E : (L : ℂ) = ((α * (∑ k ∈ S, w k * ((k - 1 : ℕ) : ℝ)) * l2sq N a : ℝ) : ℂ) +
      (β : ℂ) * (2 * Real.pi) * kloostermanBilin q σ N a (holoKer S w) := by
    have hKB' := hKB.trans (Finset.sum_congr rfl fun k hk => by rw [hpull k hk])
    rw [E1, hKB']
    push_cast
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hpi := Real.pi_pos
  have hA : 0 ≤ α * (∑ k ∈ S, w k * ((k - 1 : ℕ) : ℝ)) * l2sq N a := by
    have : 0 ≤ ∑ k ∈ S, w k * ((k - 1 : ℕ) : ℝ) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (Nat.cast_nonneg _)
    positivity
  calc L ≤ ‖(L : ℂ)‖ := by rw [Complex.norm_real]; exact Real.le_norm_self _
    _ ≤ _ := by
      rw [E]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg hA, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hpi.le]
      ring

end Goldbach1745928.V7.Spectral
