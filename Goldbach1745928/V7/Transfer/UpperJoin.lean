import Goldbach1745928.V7.Transfer.UpperBox
import Goldbach1745928.V7.Transfer.UpperPoint

/-!
# Upper certificate (A): joining a mark box with a residual box

`EBox.append Bm By : EBox (r + j)`; its tuples are pairs of tuples
(`card_append_dvd`: when every residual prime is below every mark prime, the count of joint
tuples with `∏ ∣ n` is `#{ℓ ∈ Bm : ∏ℓ ∣ n} · #{y ∈ By : ∏y ∣ n}`).
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

/-- The product box `Bm × By`. -/
def EBox.append {r j : ℕ} (Bm : EBox r) (By : EBox j) : EBox (r + j) :=
  ⟨Fin.append Bm.a By.a, Fin.append Bm.b By.b⟩

theorem EBox.cells_append {r j : ℕ} (N : ℕ) (Bm : EBox r) (By : EBox j) :
    (Bm.append By).cells N = Bm.cells N ++ By.cells N := by
  simp only [EBox.cells, EBox.append]
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem expVec_append {r j : ℕ} (N : ℕ) (ℓ : Fin r → ℕ) (y : Fin j → ℕ) :
    expVec N (Fin.append ℓ y) = Fin.append (expVec N ℓ) (expVec N y) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [expVec]

theorem mem_append_set {r j : ℕ} (Bm : EBox r) (By : EBox j) (u : Fin r → ℝ) (v : Fin j → ℝ) :
    Fin.append u v ∈ (Bm.append By).set ↔ u ∈ Bm.set ∧ v ∈ By.set := by
  simp only [EBox.set, EBox.append, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd j i), fun i => by simpa using h (Fin.natAdd r i)⟩
  · rintro ⟨h1, h2⟩ i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using h1 i
    · simpa using h2 i

theorem mem_append_tuples {r j : ℕ} (N : ℕ) (Bm : EBox r) (By : EBox j) (ℓ : Fin r → ℕ)
    (y : Fin j → ℕ) :
    Fin.append ℓ y ∈ (Bm.append By).tuples N ↔ ℓ ∈ Bm.tuples N ∧ y ∈ By.tuples N := by
  simp only [EBox.tuples, Finset.mem_filter, Fintype.mem_piFinset, expVec_append, mem_append_set]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun i => by simpa using h1 (Fin.castAdd j i), h2⟩,
      ⟨fun i => by simpa using h1 (Fin.natAdd r i), h3⟩⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i, h2, h4⟩
    · simpa using h1 i
    · simpa using h3 i

theorem prod_append_fin {r j : ℕ} (ℓ : Fin r → ℕ) (y : Fin j → ℕ) :
    ∏ i, Fin.append ℓ y i = (∏ i, ℓ i) * ∏ i, y i := by
  rw [Fin.prod_univ_add]; simp

/-- **Joint count.** -/
theorem card_append_dvd {r j : ℕ} (N n : ℕ) (Bm : EBox r) (By : EBox j)
    (hsep : ∀ ℓ ∈ Bm.tuples N, ∀ y ∈ By.tuples N, Nat.Coprime (∏ i, ℓ i) (∏ i, y i)) :
    (((Bm.append By).tuples N).filter fun τ => (∏ i, τ i) ∣ n).card =
      (((Bm.tuples N).filter fun ℓ => (∏ i, ℓ i) ∣ n) ×ˢ
        ((By.tuples N).filter fun y => (∏ i, y i) ∣ n)).card := by
  refine Finset.card_nbij' (fun τ => (fun i => τ (Fin.castAdd j i), fun i => τ (Fin.natAdd r i)))
    (fun p => Fin.append p.1 p.2) ?_ ?_ ?_ ?_
  · intro τ hτ
    obtain ⟨hτt, hτd⟩ := Finset.mem_filter.mp hτ
    have he : τ = Fin.append (fun i => τ (Fin.castAdd j i)) (fun i => τ (Fin.natAdd r i)) :=
      (Fin.append_castAdd_natAdd).symm
    rw [he] at hτt hτd
    obtain ⟨h1, h2⟩ := (mem_append_tuples N Bm By _ _).mp hτt
    rw [prod_append_fin] at hτd
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter]
    exact ⟨⟨h1, (Dvd.intro _ rfl).trans hτd⟩, ⟨h2, (Dvd.intro_left _ rfl).trans hτd⟩⟩
  · rintro ⟨ℓ, y⟩ hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    simp only [Finset.mem_coe, Finset.mem_filter]
    refine ⟨(mem_append_tuples N Bm By ℓ y).mpr ⟨h1, h3⟩, ?_⟩
    rw [prod_append_fin]
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (hsep ℓ h1 y h3) h2 h4
  · intro τ _
    exact Fin.append_castAdd_natAdd
  · rintro ⟨ℓ, y⟩ _
    simp

/-- Upper piece of a joint box: coefficient `+1`, FL upper small weight. -/
noncomputable def pieceU {r j : ℕ} (N : ℕ) (ξ : ℝ) (Dfl : ℕ) (eps : ℝ) (Bm : EBox r)
    (B : EBox j) : Piece :=
  ⟨(Bm.append B).cells N, 1, flSmallU N ξ Dfl, eps⟩

/-- Lower piece of a joint box: coefficient `-1`, FL lower small weight. -/
noncomputable def pieceL {r j : ℕ} (N : ℕ) (ξ : ℝ) (Dfl : ℕ) (eps : ℝ) (Bm : EBox r)
    (B : EBox j) : Piece :=
  ⟨(Bm.append B).cells N, -1, flSmall N ξ Dfl, eps⟩

/-- The coefficient attached to one mark box. -/
noncomputable def markBoxRho {r : ℕ} (N : ℕ) (ξ : ℝ) (Dfl : ℕ) (eps : ℝ) (Bm : EBox r) (J : ℕ)
    (Sp Sm : (j : ℕ) → Finset (EBox j)) (d : ℕ) : ℝ :=
  ∑ j ∈ range (J + 1), if Even j then ∑ B ∈ Sp j, (pieceU N ξ Dfl eps Bm B).coeff N d
    else ∑ B ∈ Sm j, (pieceL N ξ Dfl eps Bm B).coeff N d

theorem divSum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (n : ℕ) :
    divSum (fun d => ∑ x ∈ s, f x d) n = ∑ x ∈ s, divSum (f x) n := by
  unfold divSum; exact Finset.sum_comm

theorem divSum_ite (c : Prop) [Decidable c] (f g : ℕ → ℝ) (n : ℕ) :
    divSum (fun d => if c then f d else g d) n = if c then divSum f n else divSum g n := by
  split_ifs <;> rfl

theorem pieceL_coeff {r j : ℕ} (N : ℕ) (ξ : ℝ) (Dfl : ℕ) (eps : ℝ) (Bm : EBox r) (B : EBox j)
    (d : ℕ) : (pieceL N ξ Dfl eps Bm B).coeff N d =
      -(⟨(Bm.append B).cells N, 1, flSmall N ξ Dfl, eps⟩ : Piece).coeff N d := by
  simp [pieceL, Piece.coeff]

/-- **Pointwise inequality for one mark box.** -/
theorem markBox_pointwise {r : ℕ} {N : ℕ} (hN : 1 < N) {ξ : ℝ} {Dfl : ℕ} (hD1 : 1 < Dfl)
    (hD : ∀ p ∈ (flP N ξ).primeFactors, p < Dfl) (eps : ℝ) (Bm : EBox r) (capD : ℝ)
    {L : List ℕ} (hL : L.Nodup) (hLp : ∀ p ∈ L, p ∈ allowedPrimes N) (J : ℕ)
    (hJ : ∀ s ∈ L.sublists', AllPref (Projection.cubicAccept capD 1) [] s → s.length ≤ J)
    (Sp Sm : (j : ℕ) → Finset (EBox j))
    (hplus : ∀ j, Even j → ∀ s ∈ L.sublists', s.length = j →
      AllPref (Projection.cubicAccept capD 1) [] s → ∃ B ∈ Sp j, expVec N (tup j s) ∈ B.set)
    (hminus : ∀ j, ¬ Even j → ∀ B ∈ Sm j, ∀ ℓ ∈ B.tuples N,
      List.ofFn ℓ ∈ L.sublists' ∧ AllPref (Projection.cubicAccept capD 1) [] (List.ofFn ℓ))
    (hdisj : ∀ j, ((Sm j : Set (EBox j))).PairwiseDisjoint EBox.set)
    (hξa : ∀ i, ξ ≤ Bm.a i)
    (hξy : ∀ j, ∀ B ∈ Sp j ∪ Sm j, ∀ i, ξ ≤ B.a i)
    (hsep : ∀ j, ∀ B ∈ Sp j ∪ Sm j, ∀ ℓ ∈ Bm.tuples N, ∀ y ∈ B.tuples N,
      Nat.Coprime (∏ i, ℓ i) (∏ i, y i))
    {n : ℕ} (hn : n ≠ 0) :
    (if n.Coprime (flP N ξ) then 1 else 0) * (if ∃ p ∈ L, p ∣ n then 0 else 1 : ℝ) *
        (((Bm.tuples N).filter fun ℓ => (∏ i, ℓ i) ∣ n).card : ℝ) ≤
      divSum (markBoxRho N ξ Dfl eps Bm J Sp Sm) n := by
  set u : ℝ := if n.Coprime (flP N ξ) then 1 else 0
  set A := ((Bm.tuples N).filter fun ℓ => (∏ i, ℓ i) ∣ n)
  have hu : 0 ≤ u := by simp only [u]; split_ifs <;> norm_num
  have hc : 0 ≤ u * (A.card : ℝ) := mul_nonneg hu (Nat.cast_nonneg _)
  have hres := residual_box_pointwise capD hL hLp n J hJ Sp Sm hplus hminus hdisj
  -- the joint count of one residual box
  have hjoint : ∀ j (B : EBox j), B ∈ Sp j ∪ Sm j → u * A.card * resCount N n B =
      u * (((cellTuples N ((Bm.append B).cells N)).filter fun ℓ => (∏ v, ℓ v) ∣ n).card : ℝ) := by
    intro j B hB
    rw [card_cellTuples_dvd hN, card_append_dvd N n Bm B (hsep j B hB), Finset.card_product,
      resCount]
    push_cast; ring
  have hcopB : ∀ j (B : EBox j), B ∈ Sp j ∪ Sm j → ∀ q,
      cellCount N ((Bm.append B).cells N) q ≠ 0 → q.Coprime (flP N ξ) := by
    intro j B hB q hq
    refine cellCount_coprime_flP hN (B := Bm.append B) (fun i => ?_) hq
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [EBox.append] using hξa i
    · simpa [EBox.append] using hξy j B hB i
  calc u * (if ∃ p ∈ L, p ∣ n then 0 else 1 : ℝ) * (A.card : ℝ)
      = u * A.card * (if ∃ p ∈ L, p ∣ n then 0 else 1 : ℝ) := by ring
    _ ≤ u * A.card * ∑ j ∈ range (J + 1), (if Even j then ∑ B ∈ Sp j, (resCount N n B : ℝ)
          else -∑ B ∈ Sm j, (resCount N n B : ℝ)) := mul_le_mul_of_nonneg_left hres hc
    _ = ∑ j ∈ range (J + 1), (if Even j then ∑ B ∈ Sp j, u * A.card * (resCount N n B : ℝ)
          else -∑ B ∈ Sm j, u * A.card * (resCount N n B : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp [Finset.mul_sum]
    _ ≤ divSum (markBoxRho N ξ Dfl eps Bm J Sp Sm) n := by
        unfold markBoxRho
        rw [divSum_finset_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [divSum_ite]
        split_ifs with hj
        · rw [divSum_finset_sum]
          refine Finset.sum_le_sum fun B hB => ?_
          have hB' : B ∈ Sp j ∪ Sm j := Finset.mem_union_left _ hB
          rw [hjoint j B hB']
          exact divSum_piece_ge (Pc := pieceU N ξ Dfl eps Bm B) rfl (flSmallU_cert hD1 hD)
            (fun e he => (flSmallU_supp he).1) (hcopB j B hB') hn
        · rw [divSum_finset_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun B hB => ?_
          have hB' : B ∈ Sp j ∪ Sm j := Finset.mem_union_right _ hB
          rw [hjoint j B hB']
          have e : divSum ((pieceL N ξ Dfl eps Bm B).coeff N) n =
              -divSum ((⟨(Bm.append B).cells N, 1, flSmall N ξ Dfl, eps⟩ : Piece).coeff N) n := by
            unfold divSum
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun d _ => pieceL_coeff N ξ Dfl eps Bm B d
          rw [e, neg_le_neg_iff]
          exact divSum_piece_le (Pc := ⟨(Bm.append B).cells N, 1, flSmall N ξ Dfl, eps⟩) rfl
            (flSmall_cert hD) (fun e he => (flSmall_supp he).1) (hcopB j B hB') hn

end Goldbach1745928.V7.Transfer
