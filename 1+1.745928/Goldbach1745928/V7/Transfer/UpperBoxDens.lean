import Goldbach1745928.V7.Transfer.UpperBoxMean
import Goldbach1745928.V7.Transfer.UpperTot
import Goldbach1745928.V7.Transfer.UpperProj

/-!
# Upper certificate (A): density of one mark box with the concrete residual grid

`markBox_density`: with `ξ = m₀/n`, `V = V(N^ξ)`, FL bounds, injective mark tuples,
`meanDensity (markBoxRho) ≤ rc(Bm)·(V·M⁺ + (1+θ)V·Bd + θ·V·∏_{resL}(1+ν))`,
`M⁺ = admittedMass (cubicAccept N^cap) ν [] resL`, `Bd = ∑_j ∑_{Sp_j \ Sm_j} rc_B`.
`V_prod_le`: `V(N^ξ) · ∏_{resL}(1+ν) · V(N^Z) ≤ V(N^ξ)²`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open AnalyticNumberTheory.Sieve Goldbach1745928.Projection
open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

theorem SmG_tuple_inj {r j N n m₀ : ℕ} (hn : 0 < n) {Z cap : ℝ} {Bm : EBox r}
    (hZ : ∀ i, Z + 1 / n ≤ Bm.a i) (hinjm : ∀ ℓ ∈ Bm.tuples N, Function.Injective ℓ)
    {B : EBox j} (hB : B ∈ SmG n m₀ Z cap j) {τ : Fin (r + j) → ℕ}
    (hτ : τ ∈ (Bm.append B).tuples N) : Function.Injective τ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Fin.append_castAdd_natAdd (f := τ)] at hτ ⊢
  obtain ⟨hℓ, hy⟩ := (mem_append_tuples N Bm B _ _).mp hτ
  set ℓ : Fin r → ℕ := fun i => τ (Fin.castAdd j i)
  set y : Fin j → ℕ := fun i => τ (Fin.natAdd r i)
  have hsep := grid_sep hZ (Finset.mem_union_right _ hB) hℓ hy
  have hyinj : Function.Injective y := by
    obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨-, -, hanti, -, -⟩ := Finset.mem_filter.mp hidx
    obtain ⟨-, hys⟩ := Finset.mem_filter.mp hy
    intro i i' heq
    by_contra hne
    have key : ∀ a b : Fin j, a < b → y a ≠ y b := by
      intro a b hab he
      have h1 : idx b + 1 ≤ idx a := hanti hab
      have h2 : ((idx b : ℝ) + 1) / n ≤ (idx a : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast h1) hn'.le
      have ha := (hys a).1
      have hb := (hys b).2
      simp only [expVec, gridBox] at ha hb
      rw [show y a = y b from he] at ha
      linarith
    rcases lt_or_gt_of_ne hne with h | h
    · exact key _ _ h heq
    · exact key _ _ h heq.symm
  intro a b hab
  revert hab
  refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;> intro hab <;>
    simp only [Fin.append_left, Fin.append_right] at hab
  all_goals first
    | exact congrArg _ (hinjm _ hℓ hab)
    | exact congrArg _ (hyinj hab)
    | skip
  · exfalso
    have hc : Nat.Coprime (ℓ a) (y b) :=
      Nat.Coprime.coprime_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ a))
        (Nat.Coprime.coprime_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ b)) hsep)
    rw [hab, Nat.coprime_self] at hc
    exact (tuple_prime hy b).one_lt.ne' hc
  · exfalso
    have hc : Nat.Coprime (ℓ b) (y a) :=
      Nat.Coprime.coprime_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ b))
        (Nat.Coprime.coprime_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ a)) hsep)
    rw [← hab, Nat.coprime_self] at hc
    exact (tuple_prime hy a).one_lt.ne' hc

/-- Boundary residual mass. -/
noncomputable def bdMass (N n m₀ : ℕ) (Z cap : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), ∑ B ∈ SpG n m₀ Z cap j \ SmG n m₀ Z cap j, resW N (goldbachNu : ℕ → ℝ) B

theorem bdMass_nonneg (N n m₀ : ℕ) (Z cap : ℝ) : 0 ≤ bdMass N n m₀ Z cap :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun B _ => resW_nonneg B

/-- **Density of one mark box.** -/
theorem markBox_density {r N n m₀ : ℕ} (hN : 1 < N) (hn : 0 < n) (hm₀ : 1 ≤ m₀) {θ V : ℝ}
    {Dfl : ℕ} (eps : ℝ) (Bm : EBox r) {Z cap : ℝ} (hcap : cap ≤ 1)
    (_hZ : ∀ i, Z + 1 / n ≤ Bm.a i) (hξa : ∀ i, (m₀ : ℝ) / n ≤ Bm.a i) (hθ : 0 ≤ θ)
    (hV : 0 ≤ V)
    (hMU : smallMass N ((m₀ : ℝ) / n) (flSmallU N ((m₀ : ℝ) / n) Dfl) ≤ (1 + θ) * V)
    (hML : (1 - θ) * V ≤ smallMass N ((m₀ : ℝ) / n) (flSmall N ((m₀ : ℝ) / n) Dfl)) {Q : ℕ}
    (hQ : ∀ j, ∀ B ∈ SpG n m₀ Z cap j, ∀ ℓ ∈ cellTuples N ((Bm.append B).cells N), ∀ e < Dfl,
      (∏ v, ℓ v) * e ≤ Q)
    (hinj : ∀ j, ¬ Even j → ∀ B ∈ SmG n m₀ Z cap j, ∀ τ ∈ (Bm.append B).tuples N,
      Function.Injective τ) :
    meanDensity Q (markBoxRho N ((m₀ : ℝ) / n) Dfl eps Bm n (SpG n m₀ Z cap) (SmG n m₀ Z cap)) ≤
      resW N (goldbachNu : ℕ → ℝ) Bm *
        (V * admittedMass (cubicAccept ((N : ℝ) ^ cap) 1) goldbachNu []
            (resL N ((m₀ : ℝ) / n) Z) +
          (1 + θ) * V * bdMass N n m₀ Z cap +
          θ * V * ((resL N ((m₀ : ℝ) / n) Z).map fun p => 1 + (goldbachNu : ℕ → ℝ) p).prod) := by
  set g : ℕ → ℝ := (goldbachNu : ℕ → ℝ)
  have hg : ∀ p, 0 ≤ g p := fun p => (goldbachNu_bounds p).1
  have ha : ∀ j, ∀ B ∈ SpG n m₀ Z cap j, ∀ i, (m₀ : ℝ) / n ≤ (Bm.append B).a i := by
    intro j B hB i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [EBox.append] using hξa i
    · simpa [EBox.append] using grid_xi_le (Finset.mem_union_left _ hB) i
  have h1 := markBox_mean_le hN eps Bm n (SpG n m₀ Z cap) (SmG n m₀ Z cap) hθ hV hMU hML ha
    (SmG_sub_SpG n m₀ Z cap) hQ hinj
  have h2 := residual_box_density_grid hN hn hm₀ hcap hg (Z := Z)
  have h3 : ∑ j ∈ range (n + 1), ∑ B ∈ SpG n m₀ Z cap j, resW N g B =
      ∑ j ∈ range (n + 1), ∑ B ∈ SmG n m₀ Z cap j, resW N g B + bdMass N n m₀ Z cap := by
    unfold bdMass
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm, Finset.sum_sdiff (SmG_sub_SpG n m₀ Z cap j)]
  have h4 := sum_SmG_le (N := N) (resL_nodup N ((m₀ : ℝ) / n) Z) hg n (SmG n m₀ Z cap)
    (fun j B hB ℓ hℓ => (grid_minus hN hn hB hℓ).1) (fun j => SmG_disj hn Z cap j)
  have hXm := resW_nonneg (N := N) Bm
  have hbd := bdMass_nonneg N n m₀ Z cap
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hXm
  rw [h3]
  have h5 : V * (θ * (∑ j ∈ range (n + 1), ∑ B ∈ SmG n m₀ Z cap j, resW N g B)) ≤
      V * (θ * ((resL N ((m₀ : ℝ) / n) Z).map fun p => 1 + g p).prod) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hθ) hV
  have h6 := mul_le_mul_of_nonneg_left h2 hV
  unfold bdMass at h6 ⊢
  nlinarith

/-- `V(N^ξ) · ∏_{resL}(1+ν) · V(N^Z) ≤ V(N^ξ)²`. -/
theorem V_prod_le {N n m₀ : ℕ} (hN : 1 < N) (hEven : Even N) (hn : 0 < n) {Z : ℝ}
    (hZ1 : Z ≤ 1) (hξZ : (m₀ : ℝ) / n ≤ Z) :
    Vw N hEven ((m₀ : ℝ) / n) *
        ((resL N ((m₀ : ℝ) / n) Z).map fun p => 1 + (goldbachNu : ℕ → ℝ) p).prod *
        Vw N hEven Z ≤ Vw N hEven ((m₀ : ℝ) / n) ^ 2 := by
  have hVZ : Vw N hEven Z = fullMass goldbachNu (resL N ((m₀ : ℝ) / n) Z) *
      Vw N hEven ((m₀ : ℝ) / n) := by
    unfold Vw
    rw [← fullMass_flP N hEven Z, ← fullMass_flP N hEven ((m₀ : ℝ) / n)]
    rw [show flP N Z = goldbachS1ProdPrimes N ((N : ℝ) ^ Z) from rfl, sort_S1_eq hN hEven hn hZ1 hξZ]
    unfold fullMass
    rw [List.map_append, List.prod_append]
  have hP := prod_one_add_mul_fullMass_le goldbachNu_bounds (resL N ((m₀ : ℝ) / n) Z)
  have hV := Vw_nonneg N hEven ((m₀ : ℝ) / n)
  rw [hVZ]
  have : Vw N hEven ((m₀ : ℝ) / n) *
      ((resL N ((m₀ : ℝ) / n) Z).map fun p => 1 + (goldbachNu : ℕ → ℝ) p).prod *
      (fullMass goldbachNu (resL N ((m₀ : ℝ) / n) Z) * Vw N hEven ((m₀ : ℝ) / n)) =
      Vw N hEven ((m₀ : ℝ) / n) ^ 2 *
        (((resL N ((m₀ : ℝ) / n) Z).map fun p => 1 + (goldbachNu : ℕ → ℝ) p).prod *
          fullMass goldbachNu (resL N ((m₀ : ℝ) / n) Z)) := by ring
  rw [this]
  exact mul_le_of_le_one_right (by positivity) hP

end Goldbach1745928.V7.Transfer
