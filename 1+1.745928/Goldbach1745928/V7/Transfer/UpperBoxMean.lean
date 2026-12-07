import Goldbach1745928.V7.Transfer.UpperFLV
import Goldbach1745928.V7.Transfer.UpperResDens

/-!
# Upper certificate (A): mean density of one mark box (E2)

`markBox_mean_le`: with `V` the sieve product at `w = N^ξ` and FL bounds
`M⁺ ≤ (1+θ)V`, `(1-θ)V ≤ M⁻`,
`meanDensity (markBoxRho) ≤ rc(Bm) · V · (∑_j ± ∑ rc_B + θ ∑_j ∑_{Sp_j} rc_B)`,
`rc_B = ∑_{ℓ ∈ B} ∏ ν(ℓ_i)`, `ν(p) = 1/(p-1)`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open AnalyticNumberTheory.Sieve

theorem sum_append_tuples {r j : ℕ} (N : ℕ) (Bm : EBox r) (By : EBox j)
    (F : (Fin (r + j) → ℕ) → ℝ) :
    ∑ τ ∈ (Bm.append By).tuples N, F τ =
      ∑ p ∈ Bm.tuples N ×ˢ By.tuples N, F (Fin.append p.1 p.2) := by
  refine Finset.sum_nbij' (fun τ => (fun i => τ (Fin.castAdd j i), fun i => τ (Fin.natAdd r i)))
    (fun p => Fin.append p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro τ hτ
    have hτ' : Fin.append (fun i => τ (Fin.castAdd j i)) (fun i => τ (Fin.natAdd r i)) ∈
        (Bm.append By).tuples N := by rwa [Fin.append_castAdd_natAdd]
    exact Finset.mem_product.mpr ((mem_append_tuples N Bm By _ _).mp hτ')
  · rintro ⟨ℓ, y⟩ hp
    exact (mem_append_tuples N Bm By ℓ y).mpr (Finset.mem_product.mp hp)
  · intro τ _
    exact Fin.append_castAdd_natAdd
  · rintro ⟨ℓ, y⟩ _
    simp
  · intro τ _
    simp only [Fin.append_castAdd_natAdd]

theorem nu_prime {p : ℕ} (hp : p.Prime) : (goldbachNu : ℕ → ℝ) p = 1 / ((p : ℝ) - 1) :=
  goldbachNu_apply_prime hp

theorem inv_totient_le_prod {m : ℕ} (τ : Fin m → ℕ) (hp : ∀ i, (τ i).Prime) :
    1 / ((∏ i, τ i).totient : ℝ) ≤ ∏ i, (goldbachNu : ℕ → ℝ) (τ i) := by
  have hpos : 0 < ∏ i, ((τ i : ℝ) - 1) := Finset.prod_pos fun i _ => by
    have : (1 : ℝ) < τ i := by exact_mod_cast (hp i).one_lt
    linarith
  simp_rw [nu_prime (hp _)]
  rw [Finset.prod_div_distrib, Finset.prod_const_one]
  exact one_div_le_one_div_of_le hpos (totient_prod_ge _ τ fun i _ => hp i)

theorem totient_prod_distinct {ι : Type*} (s : Finset ι) (ℓ : ι → ℕ)
    (hp : ∀ i ∈ s, (ℓ i).Prime) (hinj : Set.InjOn ℓ s) :
    (∏ i ∈ s, ℓ i).totient = ∏ i ∈ s, (ℓ i - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hpj := hp j (Finset.mem_insert_self _ _)
    have hnd : ¬ ℓ j ∣ ∏ i ∈ s, ℓ i := by
      intro hd
      obtain ⟨i, hi, hdi⟩ := (Prime.dvd_finsetProd_iff hpj.prime _).mp hd
      have heq := (Nat.prime_dvd_prime_iff_eq hpj (hp i (Finset.mem_insert_of_mem hi))).mp hdi
      have := hinj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hi) heq
      exact hj (this ▸ hi)
    rw [Nat.totient_mul_of_prime_of_not_dvd hpj hnd,
      ih (fun i hi => hp i (Finset.mem_insert_of_mem hi)) (hinj.mono (by simp))]

theorem inv_totient_eq_prod {m : ℕ} (τ : Fin m → ℕ) (hp : ∀ i, (τ i).Prime)
    (hinj : Function.Injective τ) :
    1 / ((∏ i, τ i).totient : ℝ) = ∏ i, (goldbachNu : ℕ → ℝ) (τ i) := by
  simp_rw [nu_prime (hp _)]
  rw [Finset.prod_div_distrib, Finset.prod_const_one,
    totient_prod_distinct _ τ (fun i _ => hp i) (hinj.injOn)]
  rw [Nat.cast_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [Nat.cast_sub (hp i).one_lt.le, Nat.cast_one]

theorem prod_nu_append {r j : ℕ} (ℓ : Fin r → ℕ) (y : Fin j → ℕ) :
    ∏ i, (goldbachNu : ℕ → ℝ) (Fin.append ℓ y i) =
      (∏ i, (goldbachNu : ℕ → ℝ) (ℓ i)) * ∏ i, (goldbachNu : ℕ → ℝ) (y i) := by
  rw [Fin.prod_univ_add]; simp

theorem tuple_prime {r N : ℕ} {B : EBox r} {ℓ : Fin r → ℕ} (h : ℓ ∈ B.tuples N) (i : Fin r) :
    (ℓ i).Prime :=
  prime_of_allowed (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h).1 i)

theorem nu_nonneg_tuple {r N : ℕ} {B : EBox r} {ℓ : Fin r → ℕ} (h : ℓ ∈ B.tuples N) :
    0 ≤ ∏ i, (goldbachNu : ℕ → ℝ) (ℓ i) := Finset.prod_nonneg fun i _ => by
  rw [nu_prime (tuple_prime h i)]
  have : (1 : ℝ) < ℓ i := by exact_mod_cast (tuple_prime h i).one_lt
  exact (one_div_pos.mpr (by linarith)).le

theorem resW_nonneg {j N : ℕ} (B : EBox j) : 0 ≤ resW N (goldbachNu : ℕ → ℝ) B :=
  Finset.sum_nonneg fun _ h => nu_nonneg_tuple h

/-- `X(Bm × B) ≤ rc(Bm) rc(B)`. -/
theorem joint_X_le {r j N : ℕ} (Bm : EBox r) (B : EBox j) :
    ∑ τ ∈ (Bm.append B).tuples N, 1 / ((∏ i, τ i).totient : ℝ) ≤
      resW N (goldbachNu : ℕ → ℝ) Bm * resW N (goldbachNu : ℕ → ℝ) B := by
  rw [sum_append_tuples, resW, resW, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
  rw [← prod_nu_append]
  refine inv_totient_le_prod _ fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa using tuple_prime h1 i
  · simpa using tuple_prime h2 i

theorem joint_X_eq {r j N : ℕ} (Bm : EBox r) (B : EBox j)
    (hinj : ∀ τ ∈ (Bm.append B).tuples N, Function.Injective τ) :
    ∑ τ ∈ (Bm.append B).tuples N, 1 / ((∏ i, τ i).totient : ℝ) =
      resW N (goldbachNu : ℕ → ℝ) Bm * resW N (goldbachNu : ℕ → ℝ) B := by
  rw [Finset.sum_congr rfl fun τ hτ => inv_totient_eq_prod τ (tuple_prime hτ) (hinj τ hτ),
    sum_append_tuples, resW, resW, Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_congr rfl fun p _ => prod_nu_append _ _

theorem joint_X_nonneg {r j N : ℕ} (Bm : EBox r) (B : EBox j) :
    0 ≤ ∑ τ ∈ (Bm.append B).tuples N, 1 / ((∏ i, τ i).totient : ℝ) :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem pieceL_coeff_neg {r j : ℕ} (N : ℕ) (ξ : ℝ) (Dfl : ℕ) (eps : ℝ) (Bm : EBox r)
    (B : EBox j) (d : ℕ) :
    (pieceL N ξ Dfl eps Bm B).coeff N d =
      -(⟨(Bm.append B).cells N, 1, flSmall N ξ Dfl, eps⟩ : Piece).coeff N d := by
  simp [pieceL, Piece.coeff]

/-- Per joint box: the mean of a piece. -/
theorem joint_mean {r j N : ℕ} (hN : 1 < N) {ξ : ℝ} {sm : ℕ → ℝ} {Dfl : ℕ}
    (hsupp : ∀ e, sm e ≠ 0 → e ∣ flP N ξ ∧ e < Dfl) (eps : ℝ) (Bm : EBox r) (B : EBox j)
    (ha : ∀ i, ξ ≤ (Bm.append B).a i) {Q : ℕ}
    (hQ : ∀ ℓ ∈ cellTuples N ((Bm.append B).cells N), ∀ e < Dfl, (∏ v, ℓ v) * e ≤ Q) :
    ∑ d ∈ Icc 1 Q, (⟨(Bm.append B).cells N, 1, sm, eps⟩ : Piece).coeff N d / (d.totient : ℝ) =
      (∑ τ ∈ (Bm.append B).tuples N, 1 / ((∏ i, τ i).totient : ℝ)) * smallMass N ξ sm :=
  piece_mean_gen hN (fun e he => (hsupp e he).1) eps (Bm.append B) ha
    (fun ℓ hℓ e he => hQ ℓ hℓ e (hsupp e he).2)

/-- **Mean density of one mark box** (E2). -/
theorem markBox_mean_le {r N : ℕ} (hN : 1 < N) {ξ θ V : ℝ} {Dfl : ℕ} (eps : ℝ)
    (Bm : EBox r) (J : ℕ) (Sp Sm : (j : ℕ) → Finset (EBox j)) (hθ : 0 ≤ θ) (hV : 0 ≤ V)
    (hMU : smallMass N ξ (flSmallU N ξ Dfl) ≤ (1 + θ) * V)
    (hML : (1 - θ) * V ≤ smallMass N ξ (flSmall N ξ Dfl))
    (ha : ∀ j, ∀ B ∈ Sp j, ∀ i, ξ ≤ (Bm.append B).a i)
    (hSmSp : ∀ j, Sm j ⊆ Sp j) {Q : ℕ}
    (hQ : ∀ j, ∀ B ∈ Sp j, ∀ ℓ ∈ cellTuples N ((Bm.append B).cells N), ∀ e < Dfl,
      (∏ v, ℓ v) * e ≤ Q)
    (hinj : ∀ j, ¬ Even j → ∀ B ∈ Sm j, ∀ τ ∈ (Bm.append B).tuples N, Function.Injective τ) :
    meanDensity Q (markBoxRho N ξ Dfl eps Bm J Sp Sm) ≤
      resW N (goldbachNu : ℕ → ℝ) Bm * V *
        (∑ j ∈ range (J + 1), (if Even j then ∑ B ∈ Sp j, resW N (goldbachNu : ℕ → ℝ) B
            else -∑ B ∈ Sm j, resW N (goldbachNu : ℕ → ℝ) B) +
          θ * ∑ j ∈ range (J + 1), ∑ B ∈ Sp j, resW N (goldbachNu : ℕ → ℝ) B) := by
  set g : ℕ → ℝ := (goldbachNu : ℕ → ℝ)
  set Xm := resW N g Bm
  have hXm : 0 ≤ Xm := resW_nonneg Bm
  unfold meanDensity markBoxRho
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsp : ∀ B ∈ Sp j, 0 ≤ resW N g B := fun B _ => resW_nonneg B
  split_ifs with hj
  · simp_rw [Finset.sum_div]
    rw [Finset.sum_comm]
    have hterm : ∀ B ∈ Sp j, ∑ d ∈ Icc 1 Q, (pieceU N ξ Dfl eps Bm B).coeff N d /
        (d.totient : ℝ) ≤ Xm * V * resW N g B + Xm * V * (θ * resW N g B) := by
      intro B hB
      rw [show (pieceU N ξ Dfl eps Bm B) = ⟨(Bm.append B).cells N, 1, flSmallU N ξ Dfl, eps⟩
        from rfl, joint_mean hN (fun e he => flSmallU_supp he) eps Bm B (ha j B hB)
        (hQ j B hB)]
      have hX := joint_X_le (N := N) Bm B
      have hX0 := joint_X_nonneg (N := N) Bm B
      have hW := resW_nonneg (N := N) B
      set X := ∑ τ ∈ (Bm.append B).tuples N, 1 / ((∏ i, τ i).totient : ℝ)
      set M := smallMass N ξ (flSmallU N ξ Dfl)
      have h1 : X * M ≤ Xm * resW N g B * ((1 + θ) * V) := by
        rcases le_or_gt 0 M with hM | hM
        · exact mul_le_mul hX (hMU) hM (by positivity)
        · have : X * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hX0 hM.le
          exact this.trans (by positivity)
      have : Xm * resW N g B * ((1 + θ) * V) =
          Xm * V * resW N g B + Xm * V * (θ * resW N g B) := by ring
      linarith
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  · simp_rw [Finset.sum_div]
    rw [Finset.sum_comm]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (hSmSp j)
      (fun B hB _ => hsp B hB) (f := fun B => resW N g B)
    have hterm : ∀ B ∈ Sm j, ∑ d ∈ Icc 1 Q, (pieceL N ξ Dfl eps Bm B).coeff N d /
        (d.totient : ℝ) ≤ -(Xm * V * resW N g B) + Xm * V * (θ * resW N g B) := by
      intro B hB
      simp_rw [pieceL_coeff_neg, neg_div, Finset.sum_neg_distrib]
      rw [joint_mean hN (fun e he => flSmall_supp he) eps Bm B
        (ha j B (hSmSp j hB)) (hQ j B (hSmSp j hB)), joint_X_eq Bm B (hinj j hj B hB)]
      have hW := resW_nonneg (N := N) B
      have : Xm * resW N g B * ((1 - θ) * V) ≤
          Xm * resW N g B * smallMass N ξ (flSmall N ξ Dfl) :=
        mul_le_mul_of_nonneg_left hML (by positivity)
      nlinarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have h2 : Xm * V * (θ * ∑ B ∈ Sm j, resW N g B) ≤ Xm * V * (θ * ∑ B ∈ Sp j, resW N g B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub hθ) (by positivity)
    have h3 : Xm * V * -∑ B ∈ Sm j, resW N g B = -(Xm * V * ∑ B ∈ Sm j, resW N g B) := by ring
    linarith

end Goldbach1745928.V7.Transfer
