import Goldbach1745928.V7.Transfer.LowerFLBox
import Goldbach1745928.LocalDensity

/-!
# Fundamental-lemma certificate: the mean density of one piece

`piece_mean`: for an FL piece of a box `(a, b]` (`ξ ≤ a`, `b ≤ 1`, strictly decreasing
points) whose products `∏ℓ · e` lie below `Q`,
`∑_{d ≤ Q} (γ * λ)(d)/φ(d) = ∏_i (∑_{N^{a_i} < p ≤ N^{b_i}} ν_N(p)) · ∑_{e ∣ P} λ(e)/φ(e)`.
-/

open Finset
open scoped Classical
open Goldbach1745928.PrimeReciprocalMass

namespace Goldbach1745928.V7.Transfer

/-- Reindexing sums over `cellTuples` of the box cells as sums over the box tuples. -/
theorem sum_cellTuples_eq {r : ℕ} {N : ℕ} (hN : 1 < N) (B : EBox r) (G : (Fin r → ℕ) → ℝ) :
    ∑ ℓ ∈ cellTuples N (B.cells N), G (fun i => ℓ (Fin.cast List.length_ofFn.symm i)) =
      ∑ ℓ ∈ B.tuples N, G ℓ := by
  have hlen : (B.cells N).length = r := List.length_ofFn
  refine Finset.sum_bij (fun ℓ _ => fun i => ℓ (Fin.cast hlen.symm i)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ℓ hm
    simp only [cellTuples, Fintype.mem_piFinset, Finset.mem_filter] at hm
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => (hm _).2, fun i => ?_⟩
    have h := (hm (Fin.cast hlen.symm i)).1
    rw [EBox.cells_get N B hlen] at h
    have hp1 : 1 ≤ ℓ (Fin.cast hlen.symm i) :=
      ((Finset.mem_filter.mp (hm _).2).2.1).one_lt.le
    exact (mem_expCell_iff hN hp1).mp h
  · intro ℓ₁ _ ℓ₂ _ h
    funext v
    have := congrFun h (Fin.cast hlen v)
    simpa using this
  · intro ℓ hm
    refine ⟨fun v => ℓ (Fin.cast hlen v), ?_, by funext i; simp⟩
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
    simp only [cellTuples, Fintype.mem_piFinset, Finset.mem_filter]
    intro v
    refine ⟨?_, Fintype.mem_piFinset.mp hm1 _⟩
    rw [EBox.cells_get N B hlen]
    have hp1 : 1 ≤ ℓ (Fin.cast hlen v) :=
      ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hm1 _)).2.1).one_lt.le
    exact (mem_expCell_iff hN hp1).mpr (hm2 _)

/-- The piece coefficient as a sum over cell tuples. -/
theorem flPiece_coeff_eq {r : ℕ} (N : ℕ) (ξ : ℝ) (D : ℕ) (eps : ℝ) (B : EBox r) {d : ℕ}
    (hd : d ≠ 0) :
    (flPiece N ξ D eps B).coeff N d = ∑ ℓ ∈ cellTuples N (B.cells N),
      if (∏ v, ℓ v) ∣ d then flSmall N ξ D (d / ∏ v, ℓ v) else 0 := by
  unfold Piece.coeff
  simp only [flPiece, one_mul]
  have hγ : ∀ q, cellCount N (B.cells N) q =
      ∑ ℓ ∈ cellTuples N (B.cells N), if (∏ v, ℓ v) = q then (1 : ℝ) else 0 := by
    intro q; unfold cellCount; rw [Finset.sum_boole]
  simp_rw [hγ, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b => (if (∏ v, ℓ v) = a then (1 : ℝ) else 0) *
    flSmall N ξ D b)]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Nat.mem_divisors, hd, and_true, ne_eq, not_false_eq_true]

theorem totient_prod_primes {ι : Type*} (s : Finset ι) (ℓ : ι → ℕ) (hp : ∀ i ∈ s, (ℓ i).Prime)
    (hinj : Set.InjOn ℓ s) : ((∏ i ∈ s, ℓ i).totient : ℝ) = ∏ i ∈ s, ((ℓ i : ℝ) - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hpj := hp j (Finset.mem_insert_self _ _)
    have hcop : (ℓ j).Coprime (∏ i ∈ s, ℓ i) := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      refine (Nat.coprime_primes hpj (hp i (Finset.mem_insert_of_mem hi))).mpr fun h => ?_
      exact hj (hinj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hi) h ▸ hi)
    rw [Nat.totient_mul hcop, Nat.cast_mul, Nat.totient_prime hpj,
      Nat.cast_sub hpj.one_lt.le, Nat.cast_one,
      ih (fun i hi => hp i (Finset.mem_insert_of_mem hi)) (hinj.mono (by simp))]

/-- `∑_{N^a < p ≤ N^b, p ∈ 𝒫_N} 1/(p-1) = ∑_{p ∈ exponentPrimes} ν_N(p)` for `b ≤ 1`. -/
theorem cellSum_eq {N : ℕ} (hN : 1 < N) {a b : ℝ} (hb : b ≤ 1) :
    ∑ p ∈ (allowedPrimes N).filter (fun p : ℕ => a < Real.log p / Real.log N ∧
        Real.log p / Real.log N ≤ b), 1 / ((p : ℝ) - 1) =
      ∑ p ∈ exponentPrimes N a b, localDensity N p := by
  unfold localDensity
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, allowedPrimes, Finset.mem_range, exponentPrimes,
    Finset.mem_sdiff, AnalyticNumberTheory.Mertens.mem_primesUpTo]
  constructor
  · rintro ⟨⟨_, hp, h2, hN'⟩, hab⟩
    have := (mem_expCell_iff hN hp.one_lt.le).mpr hab
    simp only [expCell, Finset.mem_Ico] at this
    exact ⟨⟨⟨hp, by omega⟩, fun h => by omega⟩, hp, h2, hN'⟩
  · rintro ⟨⟨⟨hp, hpb⟩, hpa⟩, _, h2, hN'⟩
    have hmem : p ∈ Finset.Ico (expCell N a b).lo (expCell N a b).hi := by
      simp only [expCell, Finset.mem_Ico]
      exact ⟨by by_contra h; exact hpa ⟨hp, by omega⟩, by omega⟩
    refine ⟨⟨?_, hp, h2, hN'⟩, (mem_expCell_iff hN hp.one_lt.le).mp hmem⟩
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
    have : (p : ℝ) ≤ N := by
      calc (p : ℝ) ≤ ⌊(N : ℝ) ^ b⌋₊ := by exact_mod_cast hpb
        _ ≤ (N : ℝ) ^ b := Nat.floor_le (by positivity)
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hb
        _ = N := Real.rpow_one _
    have : p ≤ N := by exact_mod_cast this
    omega

/-- The box tuples as a product of coordinate cells. -/
theorem EBox.tuples_eq_pi {r : ℕ} (N : ℕ) (B : EBox r) :
    B.tuples N = Fintype.piFinset fun i => (allowedPrimes N).filter (fun p : ℕ =>
      B.a i < Real.log p / Real.log N ∧ Real.log p / Real.log N ≤ B.b i) := by
  ext ℓ
  simp only [EBox.tuples, EBox.set, expVec, Finset.mem_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq, forall_and]

/-- `∑_{ℓ ∈ box} 1/φ(∏ℓ) = ∏_i ∑_{p ∈ exponentPrimes} ν_N(p)`. -/
theorem box_totient_sum {r : ℕ} {N : ℕ} (hN : 1 < N) (B : EBox r)
    (hanti : ∀ t ∈ B.set, StrictAnti t) (hb : ∀ i, B.b i ≤ 1) :
    ∑ ℓ ∈ B.tuples N, 1 / ((∏ i, ℓ i).totient : ℝ) =
      ∏ i, ∑ p ∈ exponentPrimes N (B.a i) (B.b i), localDensity N p := by
  have h1 : ∀ ℓ ∈ B.tuples N, 1 / ((∏ i, ℓ i).totient : ℝ) = ∏ i, 1 / ((ℓ i : ℝ) - 1) := by
    intro ℓ hℓ
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hℓ
    have hp : ∀ i ∈ (Finset.univ : Finset (Fin r)), (ℓ i).Prime := fun i _ =>
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hm1 i)).2.1
    have hinj : Set.InjOn ℓ (Finset.univ : Finset (Fin r)) := fun i _ j _ h =>
      (strictAnti_of_expVec hN (hanti _ hm2)).injective h
    rw [totient_prod_primes _ ℓ hp hinj, Finset.prod_div_distrib, Finset.prod_const_one]
  rw [Finset.sum_congr rfl h1]
  simp_rw [← cellSum_eq hN (hb _)]
  rw [Finset.prod_univ_sum, EBox.tuples_eq_pi]

theorem cellCount_prod_ne_zero {N : ℕ} {cs : List Cell} {ℓ : Fin cs.length → ℕ}
    (hℓ : ℓ ∈ cellTuples N cs) : cellCount N cs (∏ v, ℓ v) ≠ 0 := by
  unfold cellCount
  have : ((cellTuples N cs).filter fun ℓ' => ∏ v, ℓ' v = ∏ v, ℓ v).Nonempty :=
    ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, rfl⟩⟩
  exact_mod_cast this.card_pos.ne'

/-- One cell product against the small weight: `∑_{d ≤ Q, q ∣ d} λ(d/q)/φ(d) =
φ(q)⁻¹ ∑_{e ∣ P} λ(e)/φ(e)`. -/
theorem fiber_mean {N : ℕ} {ξ : ℝ} {D Q q : ℕ} (hq : 0 < q) (hqP : q.Coprime (flP N ξ))
    (hQ : ∀ e, flSmall N ξ D e ≠ 0 → q * e ≤ Q) :
    ∑ d ∈ Icc 1 Q, (if q ∣ d then flSmall N ξ D (d / q) else 0) / (d.totient : ℝ) =
      1 / (q.totient : ℝ) * ∑ e ∈ (flP N ξ).divisors, flSmall N ξ D e / (e.totient : ℝ) := by
  have hP0 : flP N ξ ≠ 0 := MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachS1ProdPrimes_ne_zero _ _
  rw [Finset.mul_sum]
  have hterm : ∀ e ∈ (flP N ξ).divisors, 1 / (q.totient : ℝ) * (flSmall N ξ D e / e.totient) =
      flSmall N ξ D e / ((q * e).totient : ℝ) := by
    intro e he
    have hcop : q.Coprime e := hqP.coprime_dvd_right (Nat.dvd_of_mem_divisors he)
    rw [Nat.totient_mul hcop, Nat.cast_mul]; ring
  rw [Finset.sum_congr rfl hterm]
  symm
  refine Finset.sum_bij_ne_zero (fun e _ _ => q * e) ?_ ?_ ?_ ?_
  · intro e he hne
    have hl : flSmall N ξ D e ≠ 0 := fun h0 => hne (by rw [h0, zero_div])
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hq he0).ne', hQ e hl⟩
  · intro e₁ _ _ e₂ _ _ h
    exact Nat.eq_of_mul_eq_mul_left hq h
  · intro d hd hne
    have hd1 := (Finset.mem_Icc.mp hd).1
    by_cases hqd : q ∣ d
    · rw [if_pos hqd] at hne
      have hl : flSmall N ξ D (d / q) ≠ 0 := fun h0 => hne (by rw [h0, zero_div])
      have he : d / q ∈ (flP N ξ).divisors := Nat.mem_divisors.mpr ⟨(flSmall_supp hl).1, hP0⟩
      have hqe : q * (d / q) = d := Nat.mul_div_cancel' hqd
      refine ⟨d / q, he, ?_, hqe⟩
      rw [hqe]
      exact div_ne_zero hl (by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne')
    · rw [if_neg hqd, zero_div] at hne; exact absurd rfl hne
  · intro e he _
    rw [if_pos (Dvd.intro e rfl), Nat.mul_div_cancel_left _ hq]

/-- **Mean density of one FL piece.** -/
theorem piece_mean {r : ℕ} {N : ℕ} (hN : 1 < N) {ξ : ℝ} {D : ℕ} {eps : ℝ} (B : EBox r)
    (hanti : ∀ t ∈ B.set, StrictAnti t) (hb : ∀ i, B.b i ≤ 1) (ha : ∀ i, ξ ≤ B.a i) {Q : ℕ}
    (hQ : ∀ ℓ ∈ cellTuples N (B.cells N), ∀ e, flSmall N ξ D e ≠ 0 → (∏ v, ℓ v) * e ≤ Q) :
    ∑ d ∈ Icc 1 Q, (flPiece N ξ D eps B).coeff N d / (d.totient : ℝ) =
      (∏ i, ∑ p ∈ exponentPrimes N (B.a i) (B.b i), localDensity N p) *
        ∑ e ∈ (flP N ξ).divisors, flSmall N ξ D e / (e.totient : ℝ) := by
  have h1 : ∀ d ∈ Icc 1 Q, (flPiece N ξ D eps B).coeff N d / (d.totient : ℝ) =
      ∑ ℓ ∈ cellTuples N (B.cells N), (if (∏ v, ℓ v) ∣ d then flSmall N ξ D (d / ∏ v, ℓ v)
        else 0) / (d.totient : ℝ) := by
    intro d hd
    rw [flPiece_coeff_eq N ξ D eps B (by have := (Finset.mem_Icc.mp hd).1; omega),
      Finset.sum_div]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ ℓ ∈ cellTuples N (B.cells N),
      ∑ d ∈ Icc 1 Q, (if (∏ v, ℓ v) ∣ d then flSmall N ξ D (d / ∏ v, ℓ v) else 0) /
        (d.totient : ℝ) = 1 / ((∏ v, ℓ v).totient : ℝ) *
          ∑ e ∈ (flP N ξ).divisors, flSmall N ξ D e / (e.totient : ℝ) := by
    intro ℓ hℓ
    have hq0 : 0 < ∏ v, ℓ v :=
      Finset.prod_pos fun v _ => (cellTuples_mem hℓ v).2.2.pos
    exact fiber_mean hq0 (cellCount_coprime_flP hN ha (cellCount_prod_ne_zero hℓ)) (hQ ℓ hℓ)
  rw [Finset.sum_congr rfl h2, ← Finset.sum_mul]
  congr 1
  rw [← box_totient_sum hN B hanti hb]
  rw [← sum_cellTuples_eq hN B (fun ℓ => 1 / ((∏ i, ℓ i).totient : ℝ))]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [show (∏ i, ℓ (Fin.cast List.length_ofFn.symm i)) = ∏ v, ℓ v from
    Fintype.prod_equiv (finCongr List.length_ofFn.symm) _ _ fun _ => rfl]

end Goldbach1745928.V7.Transfer
