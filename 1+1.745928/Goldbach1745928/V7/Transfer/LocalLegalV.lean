import Goldbach1745928.V7.Transfer.LocalLegal

/-!
# V7 §3.2: the remaining branches of the three-variable cap `V` as `LegalNear`

For `yerin` (rank `r ≥ 3` marks, rank-one boxes, strict margins `μ`):
* `legalNear_psi13` — Lichtman Prop 6.5 (ii), branch `ψ(v(t₁+t₃), t₁+2t₂+t₃)`;
* `legalNear_psi23` — Lichtman Prop 6.5 (iii), branch `ψ(v(t₂+t₃), 2t₁+t₂+t₃)`;
* `legalNear_threeW_swap` — branch `w(t₁,t₃,t₂)` (with the square test
  `t₁ + 2t₂ + t₃ < T`, see the math issue log).
Indices are `0,1,2` for `t₁,t₂,t₃`.
-/

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.ModulusFactorization

theorem ofFn_three {n : ℕ} (t : Fin (n + 3) → ℝ) :
    List.ofFn t = t 0 :: t 1 :: t 2 :: List.ofFn (fun i : Fin n => t i.succ.succ.succ) := by
  simp only [List.ofFn_succ]
  rfl

/-- Common perturbation step for the `ψ` branches: from strict data at `t`, for every
small `λ` produce `δ`, a ball, and the perturbed square tests / pair sums. -/
theorem psi_perturb {n : ℕ} {T₀ μ : ℝ} {t : Fin (n + 3) → ℝ}
    (a b c : Fin (n + 3)) (_hμ : 0 < μ)
    (hsq : SquareTests id (T₀ - μ) (List.ofFn t))
    {lam : ℝ} (hlam : 0 < lam) (hlamμ : lam ≤ μ / 4) :
    ∃ δ > 0, δ ≤ 1 / 100000 ∧ δ ≤ lam / 8 ∧ ∃ O ∈ nhds t, ∀ t' ∈ O,
      SquareTests id (T₀ - lam) (List.ofFn t') ∧
      |(t' a + t' c) - (t a + t c)| ≤ lam / 10 ∧
      t' a + 2 * t' b + t' c ≤ t a + 2 * t b + t c + μ / 2 := by
  have hr2 : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) + 2 := by positivity
  have hr5 : (5 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) + 2 := by push_cast; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  set η : ℝ := lam / (8 * (((n + 3 : ℕ) : ℝ) + 2)) with hηdef
  have hηpos : 0 < η := by positivity
  have hrη : (((n + 3 : ℕ) : ℝ) + 2) * η = lam / 8 := by
    rw [hηdef, mul_div_assoc', div_eq_div_iff (by positivity) (by norm_num)]; ring
  have hη40 : 20 * η ≤ lam / 2 := by nlinarith
  set δ : ℝ := min (lam / 8) (1 / 100000) with hδdef
  refine ⟨δ, lt_min (by linarith) (by norm_num), min_le_right _ _, min_le_left _ _,
    Metric.ball t η, Metric.ball_mem_nhds t hηpos, fun t' ht' => ?_⟩
  have hc : ∀ i, |t' i - t i| ≤ η := fun i => (coord_lt_of_mem_ball hηpos ht' i).le
  refine ⟨squareTests_mono id (by linarith) (squareTests_ofFn_perturb hηpos.le hc hsq), ?_, ?_⟩
  · have ha := abs_le.mp (hc a); have hc' := abs_le.mp (hc c)
    rw [abs_le]; constructor <;> linarith
  · have ha := abs_le.mp (hc a); have hb := abs_le.mp (hc b); have hc' := abs_le.mp (hc c)
    linarith

/-- Lichtman Prop 6.5 (ii): `T₀ < 3/5`, `T₀ ≤ v(t₁+t₃)`, strict `t₁+2t₂+t₃ < T₀`
(margin `μ`) and strict mark squares; rank-one boxes. -/
theorem legalNear_psi13 {n : ℕ} {upper : Bool}
    {z : (Fin (n + 3) → ℝ) → ℝ} {T₀ μ : ℝ} {t : Fin (n + 3) → ℝ}
    (hT : T₀ < 3 / 5) (hμ : 0 < μ)
    (hcap : T₀ ≤ oneCap 1 (t 0 + t 2)) (hψ : t 0 + 2 * t 1 + t 2 ≤ T₀ - μ)
    (hsq : SquareTests id (T₀ - μ) (List.ofFn t)) :
    LegalNear 1 upper z T₀ t := by
  refine legalNear_of_small (μ / 4) (by linarith) fun lam hlam hlamμ => ?_
  by_cases hb : T₀ - lam < 1 / 2
  · exact ⟨1 / 2 - (T₀ - lam), by linarith, Set.univ, Filter.univ_mem,
      fun _ _ h _ _ => legalLevel_belowHalf (by linarith)⟩
  push Not at hb
  obtain ⟨δ₀, hδ₀, hδ2', hδ1', O, hO, hl⟩ := psi_perturb 0 1 2 hμ hsq hlam hlamμ
  refine ⟨δ₀, hδ₀, O, hO, fun δ hδ hδle t' ht' => ?_⟩
  have hδ2 := hδle.trans hδ2'
  have hδ1 := hδle.trans hδ1'
  obtain ⟨hsqL, hs, hψ'⟩ := hl t' ht'
  have hcp := oneCap_perturb (s := t 0 + t 2) (s' := t' 0 + t' 2) hδ.le
  rw [ofFn_three] at hsqL ⊢
  exact legalLevel_of_psi13 hδ hδ2 (by linarith) (by linarith) (by linarith) (by linarith) hsqL

/-- Lichtman Prop 6.5 (iii): `T₀ < 3/5`, `T₀ ≤ v(t₂+t₃)`, strict `2t₁+t₂+t₃ < T₀`
(margin `μ`) and strict mark squares; rank-one boxes. -/
theorem legalNear_psi23 {n : ℕ} {upper : Bool}
    {z : (Fin (n + 3) → ℝ) → ℝ} {T₀ μ : ℝ} {t : Fin (n + 3) → ℝ}
    (hT : T₀ < 3 / 5) (hμ : 0 < μ)
    (hcap : T₀ ≤ oneCap 1 (t 1 + t 2)) (hψ : 2 * t 0 + t 1 + t 2 ≤ T₀ - μ)
    (hsq : SquareTests id (T₀ - μ) (List.ofFn t)) :
    LegalNear 1 upper z T₀ t := by
  refine legalNear_of_small (μ / 4) (by linarith) fun lam hlam hlamμ => ?_
  by_cases hb : T₀ - lam < 1 / 2
  · exact ⟨1 / 2 - (T₀ - lam), by linarith, Set.univ, Filter.univ_mem,
      fun _ _ h _ _ => legalLevel_belowHalf (by linarith)⟩
  push Not at hb
  obtain ⟨δ₀, hδ₀, hδ2', hδ1', O, hO, hl⟩ := psi_perturb 1 0 2 hμ hsq hlam hlamμ
  refine ⟨δ₀, hδ₀, O, hO, fun δ hδ hδle t' ht' => ?_⟩
  have hδ2 := hδle.trans hδ2'
  have hδ1 := hδle.trans hδ1'
  obtain ⟨hsqL, hs, hψ'⟩ := hl t' ht'
  have hcp := oneCap_perturb (s := t 1 + t 2) (s' := t' 1 + t' 2) hδ.le
  rw [ofFn_three] at hsqL ⊢
  exact legalLevel_of_psi23 hδ hδ2 (by linarith) (by linarith) (by linarith) (by linarith) hsqL

/-- Branch `w(t₁,t₃,t₂)` of `V`: `t₁ < 25/128`, `T₀ < 3/5`, `T₀ ≤ w(t₁,t₃,t₂)`, strict
`t₁+2t₂+t₃ < T₀` and strict mark squares (margin `μ`); rank-one boxes, regular term,
base point `t ∈ D` (marks strictly decreasing, `z ≤ t_r`). -/
theorem legalNear_threeW_swap {n : ℕ} {m : MarkedTerm (n + 3)} {h : ℝ} (hreg : m.Regular h)
    {upper : Bool} {t : Fin (n + 3) → ℝ} (ht : t ∈ m.D) {μ : ℝ}
    (hμ0 : t 0 < 25 / 128) (hT : m.T t < 3 / 5)
    (hw : m.T t ≤ threeW 1 (t 0) (t 2) (t 1)) (hμ : 0 < μ)
    (hψ : t 0 + 2 * t 1 + t 2 ≤ m.T t - μ)
    (hsq : SquareTests id (m.T t - μ) (List.ofFn t)) :
    LegalNear 1 upper m.z (m.T t) t := by
  set T₀ := m.T t
  obtain ⟨hanti, hrange⟩ := hreg.mem t ht
  obtain ⟨_, hzle⟩ := hreg.cutoff t ht
  have hpos := hreg.h_pos
  refine legalNear_of_small (μ / 4) (by linarith) fun lam hlam hlamμ => ?_
  by_cases hb : T₀ - lam < 1 / 2
  · exact ⟨1 / 2 - (T₀ - lam), by linarith, Set.univ, Filter.univ_mem,
      fun _ _ h _ _ => legalLevel_belowHalf (by linarith)⟩
  push Not at hb
  have hcap : T₀ ≤ min ((66 - 34 * t 1) / 107)
      (min ((5 - 1 * theta - 3 * t 1) / 8) (1 - 2 * t 2)) := by
    unfold threeW activation at hw
    split_ifs at hw
    · exact hw
    · linarith
  simp only [le_min_iff] at hcap
  obtain ⟨hA1, hA2, hA3⟩ := hcap
  have hθ : theta = 7 / 32 := rfl
  rw [hθ] at hA2
  set g : ℝ := 1 - 7 / 32 - 4 * t 0 with hg
  have hgpos : 0 < g := by linarith
  set d : ℝ := min (min (lam / 16) (1 / 100000)) (g / 16) with hddef
  have hdpos : 0 < d := lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
  have hd1 : d ≤ lam / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have hd2 : d ≤ 1 / 100000 := (min_le_left _ _).trans (min_le_right _ _)
  have hd3 : d ≤ g / 16 := min_le_right _ _
  have hr2 : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) + 2 := by positivity
  have hr5 : (5 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) + 2 := by
    push_cast; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  have ht0 : 0 < t 0 := hpos.trans_le (hrange 0).1
  set η : ℝ := min (min (lam / (8 * (((n + 3 : ℕ) : ℝ) + 2))) (g / 64)) (min d (t 0 / 2))
    with hηdef
  have hη₀pos : 0 < lam / (8 * (((n + 3 : ℕ) : ℝ) + 2)) := by positivity
  have hηpos : 0 < η := lt_min (lt_min hη₀pos (by linarith)) (lt_min hdpos (by linarith))
  have hη1 : η ≤ lam / (8 * (((n + 3 : ℕ) : ℝ) + 2)) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hη3 : η ≤ g / 64 := (min_le_left _ _).trans (min_le_right _ _)
  have hη4 : η ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hη5 : η ≤ t 0 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hrη : (((n + 3 : ℕ) : ℝ) + 2) * η ≤ lam / 8 := by
    calc (((n + 3 : ℕ) : ℝ) + 2) * η ≤ (((n + 3 : ℕ) : ℝ) + 2) *
          (lam / (8 * (((n + 3 : ℕ) : ℝ) + 2))) := mul_le_mul_of_nonneg_left hη1 hr2.le
      _ = lam / 8 := by field_simp
  have hη40 : 5 * η ≤ lam / 8 := by nlinarith
  refine ⟨d, hdpos, Metric.ball t η, Metric.ball_mem_nhds t hηpos,
    fun δ hδpos hδle t' ht' => ?_⟩
  have hδ1 : δ ≤ lam / 16 := hδle.trans hd1
  have hδ2 : δ ≤ 1 / 100000 := hδle.trans hd2
  have hδ3 : δ ≤ g / 16 := hδle.trans hd3
  have hc : ∀ i, |t' i - t i| ≤ η := fun i => (coord_lt_of_mem_ball hηpos ht' i).le
  have e0 := abs_le.mp (hc 0); have e1 := abs_le.mp (hc 1); have e2 := abs_le.mp (hc 2)
  have hsqL : SquareTests id (T₀ - lam) (List.ofFn t') :=
    squareTests_mono id (by linarith) (squareTests_ofFn_perturb hηpos.le hc hsq)
  rw [ofFn_three] at hsqL ⊢
  refine legalLevel_of_threeW_swap (z₃ := t 1 + d) hδpos hδ2 (by linarith) (by linarith)
    (by linarith) ?_ ?_ (by linarith [(hrange 1).1]) ?_ ?_ (by linarith) ?_
    (by linarith [hzle 1]) (by linarith) hsqL
  · rw [hθ]; linarith
  · linarith
  · linarith
  · rw [hθ]; linarith
  · intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    have hle : t i.succ.succ.succ ≤ t 1 := hanti.antitone (by simp [Fin.le_def])
    have ei := abs_le.mp (hc i.succ.succ.succ)
    linarith

end Goldbach1745928.V7.Transfer
