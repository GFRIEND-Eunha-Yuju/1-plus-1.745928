import Goldbach1745928.V7.Spectral.Thm102ExcM

/-!
# Spectral layer, Theorem 10.2: from blocks `(r, s)` to levels `q = rs` (owner: yuju)

* `sum_tsum_le_of_finite`: `∑_{q∈Qs} ∑'_j f q j ≤ B` from bounds over all finite families.
* `sum_rs_le_levels`: `∑_{r∼R} ∑_{s∼S, (r,s)=1} G(rs) ≤ (max multiplicity) ∑_{Q<q≤16Q} G(q)`,
  `Q = max(RS, 1)`, multiplicity `≤ τ(q)`.
-/

noncomputable section

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- Bounds for all finite families give the bound for the sum of the `tsum`s (`f ≥ 0`). -/
theorem sum_tsum_le_of_finite {J : ℕ → Type} (Qs : Finset ℕ) (f : (q : ℕ) → J q → ℝ)
    (hf : ∀ q j, 0 ≤ f q j) {B : ℝ}
    (hB : ∀ F : (q : ℕ) → Finset (J q), ∑ q ∈ Qs, ∑ j ∈ F q, f q j ≤ B) :
    (∀ q ∈ Qs, Summable (f q)) ∧ ∑ q ∈ Qs, ∑' j, f q j ≤ B := by
  have hB0 : 0 ≤ B := by
    have := hB (fun _ => ∅); simpa using this
  have hsum : ∀ q ∈ Qs, Summable (f q) := by
    intro q hq
    refine summable_of_sum_le (fun j => hf q j) (c := B) fun G => ?_
    have := hB (fun q' => if h : q' = q then h ▸ G else ∅)
    refine le_trans (le_of_eq ?_) this
    rw [Finset.sum_eq_single_of_mem q hq]
    · simp
    · intro q' _ hq'; simp [hq']
  refine ⟨hsum, ?_⟩
  -- each tsum is a limit of finite sums; take the limit of the finite bound
  have ht : Filter.Tendsto (fun F : (q : ℕ) → Finset (J q) => ∑ q ∈ Qs, ∑ j ∈ F q, f q j)
      Filter.atTop (nhds (∑ q ∈ Qs, ∑' j, f q j)) := by
    refine tendsto_finsetSum _ fun q hq => ?_
    have h1 := (hsum q hq).hasSum
    exact h1.comp (Filter.tendsto_atTop_atTop_of_monotone (fun F G h => h q)
      fun G => ⟨fun q' => if h : q' = q then h ▸ G else ∅, by simp⟩)
  exact le_of_tendsto' ht hB

/-- Multiplicity of a level: `#{(r, s) ∈ P : rs = q} ≤ τ(q)`. -/
lemma card_fiber_le (P : Finset (ℕ × ℕ)) (q : ℕ) (hq : 0 < q) :
    (P.filter (fun p => p.1 * p.2 = q)).card ≤ q.divisors.card := by
  refine Finset.card_le_card_of_injOn (fun p => p.1) (fun p hp => ?_) ?_
  · have h := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨⟨p.2, h.symm⟩, hq.ne'⟩
  · intro p hp p' hp' he
    have h := (Finset.mem_filter.mp hp).2
    have h' := (Finset.mem_filter.mp hp').2
    simp only at he
    have h1 : 0 < p.1 := by
      rcases Nat.eq_zero_or_pos p.1 with h0 | h0
      · rw [h0, zero_mul] at h; omega
      · exact h0
    have : p.2 = p'.2 := by
      rw [← he] at h'
      exact Nat.eq_of_mul_eq_mul_left h1 (h.trans h'.symm)
    exact Prod.ext he this

/-- Range of `r ∈ dyadic R`: `R < r ≤ 2R`. -/
lemma mem_dyadic_bounds {R : ℝ} (hR : 0 ≤ R) {r : ℕ} (hr : r ∈ dyadic R) :
    R < r ∧ (r : ℝ) ≤ 2 * R := by
  simp only [dyadic, Finset.mem_Ioc] at hr
  constructor
  · have h1 : ⌊R⌋₊ + 1 ≤ r := hr.1
    have h2 := Nat.lt_floor_add_one R
    have : ((⌊R⌋₊ + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast h1
    push_cast at this; linarith
  · have : (r : ℝ) ≤ ⌊2 * R⌋₊ := by exact_mod_cast hr.2
    linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * R)]

/-- **Blocks to levels.** -/
theorem sum_rs_le_levels (G : ℕ → ℝ) (hG : ∀ q, 0 ≤ G q) {R S : ℝ} (hR : 1 ≤ R)
    (hS : 1 / 2 ≤ S) {Cd ε : ℝ} (hε : 0 ≤ ε)
    (hdiv : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ Cd * (n : ℝ) ^ ε) :
    ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s), G (r * s) ≤
      Cd * (4 * R * S) ^ ε *
        ∑ q ∈ Ioc ⌊max (R * S) 1⌋₊ ⌊16 * max (R * S) 1⌋₊, G q := by
  set Q := max (R * S) 1
  set T := Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊
  set P := (dyadic R ×ˢ dyadic S).filter (fun p : ℕ × ℕ => Nat.Coprime p.1 p.2)
  have hCd : 1 ≤ Cd := by have := hdiv 1 one_pos; simpa using this
  have e1 : ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s), G (r * s) =
      ∑ p ∈ P, G (p.1 * p.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_filter]
  have hmap : ∀ p ∈ P, p.1 * p.2 ∈ T ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ 4 * R * S := by
    intro p hp
    obtain ⟨hp1, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr, hs⟩ := Finset.mem_product.mp hp1
    obtain ⟨r1, r2⟩ := mem_dyadic_bounds (by linarith) hr
    obtain ⟨s1, s2⟩ := mem_dyadic_bounds (by linarith) hs
    have hr2 : (2 : ℝ) ≤ p.1 := by
      have : 1 < p.1 := by exact_mod_cast (show (1 : ℝ) < p.1 by linarith)
      exact_mod_cast this
    have hs1 : (1 : ℝ) ≤ p.2 := by
      have : 0 < p.2 := by exact_mod_cast (show (0 : ℝ) < p.2 by linarith)
      exact_mod_cast this
    have hup : ((p.1 * p.2 : ℕ) : ℝ) ≤ 4 * R * S := by
      push_cast; nlinarith
    refine ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hup⟩
    · have hlow : Q < ((p.1 * p.2 : ℕ) : ℝ) := by
        push_cast
        refine max_lt (by nlinarith) (by nlinarith)
      exact (Nat.floor_lt (by positivity)).mpr hlow
    · apply Nat.le_floor
      have : 4 * R * S ≤ 16 * Q := by have := le_max_left (R * S) 1; nlinarith
      linarith
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (t := T) (g := fun p : ℕ × ℕ => p.1 * p.2)
    (fun p hp => (hmap p hp).1), Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have e2 : ∑ p ∈ P with p.1 * p.2 = q, G (p.1 * p.2) =
      ((P.filter (fun p => p.1 * p.2 = q)).card : ℝ) * G q := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  rw [e2]
  refine mul_le_mul_of_nonneg_right ?_ (hG q)
  rcases (P.filter (fun p => p.1 * p.2 = q)).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · rw [he]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · obtain ⟨hpP, hpq⟩ := Finset.mem_filter.mp hp
    have hq0 : 0 < q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have hqle : (q : ℝ) ≤ 4 * R * S := by rw [← hpq]; exact (hmap p hpP).2
    calc ((P.filter (fun p => p.1 * p.2 = q)).card : ℝ) ≤ q.divisors.card := by
          exact_mod_cast card_fiber_le P q hq0
      _ ≤ Cd * (q : ℝ) ^ ε := hdiv q hq0
      _ ≤ Cd * (4 * R * S) ^ ε := by gcongr

/-- Exceptional `m`-side at level `q`: `∑'_{j exc} X^{4t_j} ‖∑_{m∼M} m^{-iτ/2} ρ_j(m)‖²`. -/
def excMq (D : SpectralFamily) (q : ℕ) (X M τ : ℝ) : ℝ :=
  ∑' j, if (D q).IsExceptional j then X ^ (4 * ((D q).κ j).im) *
    ‖maassLin (D q) j 1 M (fun m => (starRingEnd ℂ) (eT τ (Real.sqrt m)))‖ ^ 2 else 0

lemma excMq_nonneg (D : SpectralFamily) (q : ℕ) {X : ℝ} (hX : 0 ≤ X) (M τ : ℝ) :
    0 ≤ excMq D q X M τ :=
  tsum_nonneg fun j => by
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg hX _) (sq_nonneg _)
    · exact le_rfl

/-- **Exceptional `m`-side over levels** (`M ≥ 1`), from Theorem 9.5-type interval bounds:
summability at each level and `∑_{q∈Qs} excMq ≤ (1 + |τ/2| H)² B`. -/
theorem excM_levels {D : SpectralFamily} (Qs : Finset ℕ) {M X : ℝ} (hM : 1 ≤ M) (hX : 0 ≤ X)
    (τ : ℝ) {B : ℝ}
    (h95 : ∀ F : (q : ℕ) → Finset (D q).MaassIdx, ∀ N₁ : ℝ, M < N₁ → N₁ ≤ 2 * M →
      ∑ q ∈ Qs, ∑ j ∈ (F q).filter (fun j => (D q).IsExceptional j),
        X ^ (4 * ((D q).κ j).im) * ‖∑ n ∈ Ioc ⌊M⌋₊ ⌊N₁⌋₊, (D q).ρ j 1 n‖ ^ 2 ≤ B) :
    (∀ q ∈ Qs, Summable (fun j => if (D q).IsExceptional j then X ^ (4 * ((D q).κ j).im) *
      ‖maassLin (D q) j 1 M (fun m => (starRingEnd ℂ) (eT τ (Real.sqrt m)))‖ ^ 2 else 0)) ∧
    ∑ q ∈ Qs, excMq D q X M τ ≤
      (1 + |-τ / 2| * ∑ i ∈ Ioc ⌊M⌋₊ (⌊2 * M⌋₊ - 1), (1 / (i : ℝ))) ^ 2 * B := by
  refine sum_tsum_le_of_finite (J := fun q => (D q).MaassIdx) Qs _ (fun q j => by
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg hX _) (sq_nonneg _)
    · exact le_rfl) fun F => ?_
  have := excM_twist Qs F hM hX τ (fun N₁ h1 h2 => h95 F N₁ h1 h2)
  refine le_trans (le_of_eq ?_) this
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_filter]

end Thm102S

end Goldbach1745928.V7.Spectral
