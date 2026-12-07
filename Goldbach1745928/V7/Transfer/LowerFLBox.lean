import Goldbach1745928.V7.Transfer.LowerFLPoint
import MathlibNt.SieveTheory.LiLiuGoldbachS1Carrier

/-!
# Fundamental-lemma certificate: exponent boxes and the pointwise inequality

An exponent box `(a, b] = ∏ (a_i, b_i]` gives the prime cells `(N^{a_i}, N^{b_i}]`
(`expCell`).  The FL piece of a box is (cells, coef 1, λ⁻ = lower Rosser weight on
`P = ∏_{p < N^ξ, p ∤ N} p` at level `D`, eps).  `fl_pointwise`: for pairwise disjoint
boxes whose prime tuples are mark tuples of `K` and whose lower corners are `≥ ξ`,
`∑_{d ∣ n} ρ(d) ≤ markCount N K ξ n`.
-/

open Finset
open scoped Classical
open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace Goldbach1745928.V7.Transfer

/-- The prime cell `(N^a, N^b]`. -/
noncomputable def expCell (N : ℕ) (a b : ℝ) : Cell :=
  ⟨⌊(N : ℝ) ^ a⌋₊ + 1, ⌊(N : ℝ) ^ b⌋₊ + 1⟩

/-- An exponent box `∏ (a_i, b_i]`. -/
structure EBox (r : ℕ) where
  a : Fin r → ℝ
  b : Fin r → ℝ

/-- The point set of an exponent box. -/
def EBox.set {r : ℕ} (B : EBox r) : Set (Fin r → ℝ) := {t | ∀ i, B.a i < t i ∧ t i ≤ B.b i}

/-- The prime cells of a box. -/
noncomputable def EBox.cells {r : ℕ} (N : ℕ) (B : EBox r) : List Cell :=
  List.ofFn fun i => expCell N (B.a i) (B.b i)

/-- The prime tuples of a box. -/
noncomputable def EBox.tuples {r : ℕ} (N : ℕ) (B : EBox r) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => allowedPrimes N).filter fun ℓ => expVec N ℓ ∈ B.set

/-- The sieving-prime product `P = ∏_{p < N^ξ, p ∤ N} p`. -/
noncomputable def flP (N : ℕ) (ξ : ℝ) : ℕ := goldbachS1ProdPrimes N ((N : ℝ) ^ ξ)

/-- The FL small weight: the lower Rosser weight of `flP` at level `D`. -/
noncomputable def flSmall (N : ℕ) (ξ : ℝ) (D : ℕ) : ℕ → ℝ :=
  MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight (flP N ξ) D

/-- The FL piece of a box. -/
noncomputable def flPiece {r : ℕ} (N : ℕ) (ξ : ℝ) (D : ℕ) (eps : ℝ) (B : EBox r) : Piece :=
  ⟨B.cells N, 1, flSmall N ξ D, eps⟩

theorem mem_expCell_iff {N : ℕ} (hN : 1 < N) {a b : ℝ} {p : ℕ} (hp : 1 ≤ p) :
    p ∈ Ico (expCell N a b).lo (expCell N a b).hi ↔
      a < Real.log p / Real.log N ∧ Real.log p / Real.log N ≤ b := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hl : 0 < Real.log N := Real.log_pos hN1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have key : ∀ c : ℝ, (N : ℝ) ^ c = Real.exp (c * Real.log N) := fun c => by
    rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  simp only [expCell, Finset.mem_Ico]
  rw [Nat.add_one_le_iff, Nat.lt_add_one_iff, Nat.floor_lt (by positivity),
    Nat.le_floor_iff (by positivity), lt_div_iff₀ hl, div_le_iff₀ hl, key, key,
    ← Real.exp_log hp0, Real.exp_lt_exp, Real.exp_le_exp, Real.exp_log hp0]

theorem EBox.cells_get {r : ℕ} (N : ℕ) (B : EBox r) (hlen : (B.cells N).length = r)
    (v : Fin (B.cells N).length) :
    (B.cells N).get v = expCell N (B.a (Fin.cast hlen v)) (B.b (Fin.cast hlen v)) := by
  obtain ⟨k, hk⟩ := v
  simp [EBox.cells]; rfl

/-- `cellTuples` of the box cells correspond to the box tuples (reindexing). -/
theorem card_cellTuples_dvd {r : ℕ} {N : ℕ} (hN : 1 < N) (B : EBox r) (n : ℕ) :
    (((cellTuples N (B.cells N)).filter fun ℓ => (∏ v, ℓ v) ∣ n).card) =
      ((B.tuples N).filter fun ℓ => (∏ i, ℓ i) ∣ n).card := by
  have hlen : (B.cells N).length = r := List.length_ofFn
  refine Finset.card_bij (fun ℓ _ => fun i => ℓ (Fin.cast hlen.symm i)) ?_ ?_ ?_
  · intro ℓ hℓ
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hℓ
    simp only [cellTuples, Fintype.mem_piFinset, Finset.mem_filter] at hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, fun i => ?_⟩, ?_⟩
    · exact Fintype.mem_piFinset.mpr fun i => (hm _).2
    · have h := (hm (Fin.cast hlen.symm i)).1
      have hget : (B.cells N).get (Fin.cast hlen.symm i) = expCell N (B.a i) (B.b i) := by
        rw [EBox.cells_get N B hlen]; rfl
      rw [hget] at h
      have hp1 : 1 ≤ ℓ (Fin.cast hlen.symm i) :=
        ((Finset.mem_filter.mp (hm _).2).2.1).one_lt.le
      exact (mem_expCell_iff hN hp1).mp h
    · rw [show (∏ i, ℓ (Fin.cast hlen.symm i)) = ∏ v, ℓ v from
        Fintype.prod_equiv (finCongr hlen.symm) _ _ fun _ => rfl]
      exact hd
  · intro ℓ₁ _ ℓ₂ _ h
    funext v
    have := congrFun h (Fin.cast hlen v)
    simpa using this
  · intro ℓ hℓ
    refine ⟨fun v => ℓ (Fin.cast hlen v), ?_, by funext i; simp⟩
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · simp only [cellTuples, Fintype.mem_piFinset, Finset.mem_filter]
      intro v
      refine ⟨?_, Fintype.mem_piFinset.mp hm1 _⟩
      have hget : (B.cells N).get v = expCell N (B.a (Fin.cast hlen v)) (B.b (Fin.cast hlen v)) :=
        EBox.cells_get N B hlen v
      rw [hget]
      have hp1 : 1 ≤ ℓ (Fin.cast hlen v) :=
        ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hm1 _)).2.1).one_lt.le
      exact (mem_expCell_iff hN hp1).mpr (hm2 _)
    · rw [show (∏ v, ℓ (Fin.cast hlen v)) = ∏ i, ℓ i from
        Fintype.prod_equiv (finCongr hlen) _ _ fun _ => rfl]
      exact hd

theorem flSmall_supp {N : ℕ} {ξ : ℝ} {D e : ℕ} (h : flSmall N ξ D e ≠ 0) :
    e ∣ flP N ξ ∧ e < D := by
  unfold flSmall MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight at h
  split_ifs at h with hc
  · exact ⟨Nat.dvd_of_mem_divisors hc.1, hc.2.1⟩
  · exact ⟨Nat.dvd_of_mem_divisors hc.1, hc.2.1⟩
  · exact absurd rfl h

theorem flSmall_cert {N : ℕ} {ξ : ℝ} {D : ℕ} (hD : ∀ p ∈ (flP N ξ).primeFactors, p < D) :
    MathlibNt.SieveTheory.LinearSieve.IsLowerMoebiusOn (flP N ξ) (flSmall N ξ D) :=
  MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight_certificate
    (goldbachS1ProdPrimes_squarefree _ _) (goldbachS1ProdPrimes_ne_zero _ _) hD

theorem prime_dvd_flP {N : ℕ} {ξ : ℝ} {p : ℕ} (hp : p.Prime) :
    p ∣ flP N ξ ↔ (p : ℝ) < (N : ℝ) ^ ξ ∧ ¬ p ∣ N :=
  prime_dvd_goldbachS1ProdPrimes_iff hp

/-- Cell products of a box above `ξ` are coprime to `flP N ξ`. -/
theorem cellCount_coprime_flP {r : ℕ} {N : ℕ} (hN : 1 < N) {ξ : ℝ} {B : EBox r}
    (ha : ∀ i, ξ ≤ B.a i) {q : ℕ} (hq : cellCount N (B.cells N) q ≠ 0) :
    q.Coprime (flP N ξ) := by
  have hlen : (B.cells N).length = r := List.length_ofFn
  unfold cellCount at hq
  obtain ⟨ℓ, hℓ⟩ := Finset.card_ne_zero.mp (by exact_mod_cast hq)
  obtain ⟨hm, rfl⟩ := Finset.mem_filter.mp hℓ
  refine Nat.Coprime.prod_left fun v _ => ?_
  obtain ⟨h1, _, hp⟩ := cellTuples_mem hm v
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hdvd => ?_
  have hlt := ((prime_dvd_flP hp).mp hdvd).1
  rw [EBox.cells_get N B hlen] at h1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have e1 : (N : ℝ) ^ ξ ≤ (N : ℝ) ^ (B.a (Fin.cast hlen v)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (ha _)
  have e2 : (N : ℝ) ^ (B.a (Fin.cast hlen v)) < (ℓ v : ℝ) := by
    have := (Nat.floor_lt (by positivity)).mp (Nat.lt_of_add_one_le h1)
    exact this
  linarith

theorem survives_of_coprime_flP {N : ℕ} {ξ : ℝ} {n : ℕ} (h : n.Coprime (flP N ξ)) :
    Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ ξ) n := by
  intro p hp hlt hpn
  obtain ⟨_, hpp, _, hpN⟩ := Finset.mem_filter.mp hp
  have hpP := (prime_dvd_flP hpp).mpr ⟨hlt, hpN⟩
  exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h hpn hpP)

theorem strictAnti_of_expVec {r N : ℕ} (hN : 1 < N) {ℓ : Fin r → ℕ}
    (h : StrictAnti (expVec N ℓ)) : StrictAnti ℓ := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  intro i j hij
  have := h hij
  unfold expVec at this
  rw [div_lt_div_iff_of_pos_right hl] at this
  by_contra hle
  push Not at hle
  rcases Nat.eq_zero_or_pos (ℓ i) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero] at this
    have : 0 ≤ Real.log (ℓ j) := by
      rcases Nat.eq_zero_or_pos (ℓ j) with h1 | h1
      · rw [h1]; simp
      · exact Real.log_nonneg (by exact_mod_cast h1)
    linarith
  · have := Real.log_le_log (by exact_mod_cast h0) (show (ℓ i : ℝ) ≤ ℓ j by exact_mod_cast hle)
    linarith

/-- **FL pointwise inequality**: `∑_{d ∣ n} ρ(d) ≤ markCount N K ξ n`. -/
theorem fl_pointwise {r : ℕ} {N : ℕ} (hN : 1 < N) {ξ : ℝ} {D : ℕ}
    (hD : ∀ p ∈ (flP N ξ).primeFactors, p < D) (eps : ℝ) {K : Set (Fin r → ℝ)}
    (hanti : ∀ t ∈ K, StrictAnti t) {ι : Type*} (s : Finset ι) (g : ι → EBox r)
    (hdisj : (s : Set ι).PairwiseDisjoint fun j => (g j).set)
    (hsub : ∀ j ∈ s, (g j).set ⊆ K) (ha : ∀ j ∈ s, ∀ i, ξ ≤ (g j).a i) {n : ℕ} (hn : n ≠ 0) :
    divSum (fun d => (s.toList.map fun j => (flPiece N ξ D eps (g j)).coeff N d).sum) n ≤
      markCount N K (fun _ => ξ) n := by
  set u : ℝ := if n.Coprime (flP N ξ) then 1 else 0
  set A : ι → Finset (Fin r → ℕ) := fun j => ((g j).tuples N).filter fun ℓ => (∏ i, ℓ i) ∣ n
  have h1 : divSum (fun d => (s.toList.map fun j => (flPiece N ξ D eps (g j)).coeff N d).sum) n
      = ∑ j ∈ s, divSum ((flPiece N ξ D eps (g j)).coeff N) n := by
    unfold divSum; simp only [Finset.sum_map_toList]; exact Finset.sum_comm
  have h2 : ∀ j ∈ s, divSum ((flPiece N ξ D eps (g j)).coeff N) n ≤ u * (A j).card := by
    intro j hj
    have := divSum_piece_le (N := N) (P := flP N ξ) (Pc := flPiece N ξ D eps (g j)) rfl
      (flSmall_cert hD) (fun e he => (flSmall_supp he).1)
      (fun q hq => cellCount_coprime_flP hN (ha j hj) hq) hn
    rwa [show (flPiece N ξ D eps (g j)).cells = (g j).cells N from rfl,
      card_cellTuples_dvd hN] at this
  have hdA : (s : Set ι).PairwiseDisjoint A := by
    intro j hj j' hj' hne
    refine Finset.disjoint_left.mpr fun ℓ h h' => ?_
    have m1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    have m2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h').1).2
    exact Set.disjoint_left.mp (hdisj hj hj' hne) m1 m2
  have hmc : markCount N K (fun _ => ξ) n = (((markTuples N K).filter fun ℓ =>
      (∏ i, ℓ i) ∣ n ∧ Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ ξ) n).card : ℝ) := by
    unfold markCount; rw [Finset.sum_boole]
  have hmc0 : 0 ≤ markCount N K (fun _ => ξ) n := by rw [hmc]; positivity
  rw [h1]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  by_cases hu : n.Coprime (flP N ξ)
  · have hu1 : u = 1 := if_pos hu
    rw [hu1, one_mul, hmc]
    have : ∑ j ∈ s, ((A j).card : ℝ) = ((s.biUnion A).card : ℝ) := by
      rw [Finset.card_biUnion hdA]; push_cast; rfl
    rw [this]
    norm_cast
    refine Finset.card_le_card fun ℓ hℓ => ?_
    obtain ⟨j, hj, hℓj⟩ := Finset.mem_biUnion.mp hℓ
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hℓj
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
    have hK := hsub j hj hm2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm1, ?_, hK⟩, hd,
      survives_of_coprime_flP hu⟩
    exact strictAnti_of_expVec hN (hanti _ hK)
  · have hu0 : u = 0 := if_neg hu
    rw [hu0, zero_mul]; exact hmc0

end Goldbach1745928.V7.Transfer
