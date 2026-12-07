import Goldbach1745928.V7.Spectral.LargeSieveHoloExpBlock

/-!
# Holomorphic part, small moduli `γ ≤ 64πN`: the exponential kernel (owner: spec1) — OPEN

For `0 ≤ θ ≤ 1`, `|s| ≤ 1`, every finite set of moduli `γ ≤ 64πN`:
`‖∑_γ ∑_{m,n} ā_m a_n γ⁻¹ S(m,n;γ) e^{isθ·4π√(mn)/γ}‖ ≤ C μ N^{1+δ} ‖a‖²`.
Proof: fibre by `k = log₂(γ/q)` as in `sigma_bound_gen`; per block `cellsBound` with
`ℓ ≈ G/(16πθ)` (one cell if `16πθN ≤ G`), giving `(2/G)e⁶(3N + (1 + X/G) λ(G) G²/q)`,
`X = 16πθN ≤ 16πN`; sum over `q ≤ G ≲ 128πN`: `N/q + λ(128πN)·N/q ≪ N^{1+δ}/q`.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

/-- Geometric sum dominated by its top term. -/
lemma geom_top_le (r A B : ℝ) (hr : 1 < r) (hA : 0 ≤ A) (hB : 0 ≤ B) (S : Finset ℕ)
    (hS : ∀ k ∈ S, A * r ^ (k + 1) ≤ B) : ∑ k ∈ S, A * r ^ (k + 1) ≤ r / (r - 1) * B := by
  have hr1 : 0 < r - 1 := by linarith
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty]; positivity
  set K := S.max' hne
  have hsub : S ⊆ Finset.range (K + 1) := fun k hk =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (S.le_max' k hk))
  have hrK : 0 ≤ r ^ (K + 1) := by positivity
  calc ∑ k ∈ S, A * r ^ (k + 1) ≤ ∑ k ∈ Finset.range (K + 1), A * r ^ (k + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = A * r * ∑ k ∈ Finset.range (K + 1), r ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = A * r * ((r ^ (K + 1) - 1) / (r - 1)) := by rw [geom_sum_eq hr.ne']
    _ ≤ A * r * (r ^ (K + 1) / (r - 1)) := by
        have : 0 ≤ A * r := by positivity
        gcongr; linarith
    _ = r / (r - 1) * (A * r ^ (K + 1)) := by field_simp
    _ ≤ r / (r - 1) * B := by
        have : 0 ≤ r / (r - 1) := by positivity
        gcongr; exact hS K (S.max'_mem hne)

lemma dyadic_rpow_sum_le (η : ℝ) (hη : 0 < η) (q : ℕ) (T : ℝ) (hT : 0 ≤ T) (S : Finset ℕ)
    (hS : ∀ k ∈ S, (q : ℝ) * 2 ^ (k + 1) ≤ T) :
    ∑ k ∈ S, ((q : ℝ) * 2 ^ (k + 1)) ^ η ≤ (2 : ℝ) ^ η / ((2 : ℝ) ^ η - 1) * T ^ η := by
  have hpow : ∀ k : ℕ, ((q : ℝ) * 2 ^ (k + 1)) ^ η = (q : ℝ) ^ η * ((2 : ℝ) ^ η) ^ (k + 1) := by
    intro k
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_comm η]
  simp_rw [hpow]
  refine geom_top_le _ _ _ (Real.one_lt_rpow (by norm_num) hη) (by positivity) (by positivity)
    S fun k hk => ?_
  rw [← hpow]
  exact Real.rpow_le_rpow (by positivity) (hS k hk) hη.le

lemma modulus_dyadic {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hll : LowerLeftDvd q σ) {γ : ℝ}
    (hγ : γ ∈ modulusSet q σ σ) :
    (q : ℝ) * 2 ^ (Nat.log 2 ⌊γ / q⌋₊) ≤ γ ∧ γ ≤ (q : ℝ) * 2 ^ (Nat.log 2 ⌊γ / q⌋₊ + 1) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨z, hz1, hz⟩ := modulus_eq_mul hll hγ
  subst hz
  have hfl : ⌊(q : ℝ) * z / q⌋₊ = z := by
    rw [mul_div_cancel_left₀ _ hq0.ne', Nat.floor_natCast]
  rw [hfl]
  have h1 : 2 ^ Nat.log 2 z ≤ z := Nat.pow_log_le_self 2 (by omega)
  have h2 : z < 2 ^ (Nat.log 2 z + 1) := Nat.lt_pow_succ_log_self (by norm_num) z
  have h1r : (2 : ℝ) ^ Nat.log 2 z ≤ z := by exact_mod_cast h1
  have h2r : (z : ℝ) ≤ 2 ^ (Nat.log 2 z + 1) := by exact_mod_cast h2.le
  constructor
  · exact mul_le_mul_of_nonneg_left h1r hq0.le
  · exact mul_le_mul_of_nonneg_left h2r hq0.le

lemma expMaj_term_le (δ : ℝ) (hδ : 0 < δ) (q : ℕ) (hq : 1 ≤ q) (N θ : ℝ) (hN : 1 / 2 ≤ N)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (G : ℝ) (hqG : (q : ℝ) ≤ G) (hGT : G ≤ 128 * Real.pi * N) :
    expMaj q N θ G ≤ 2 * Real.exp 6 * (3 * N + 1 + 2 * (16 * Real.pi * N)) * (1 / G) +
      2 * Real.exp 6 * (4 / ((δ / 2) * Real.log 2) + 14) * (128 * Real.pi * N) ^ (δ / 2) / q * G +
      4 * Real.exp 6 * (4 / ((δ / 2) * Real.log 2) + 14) * (128 * Real.pi * N) / q *
        G ^ (δ / 2) := by
  set c : ℝ := 4 / ((δ / 2) * Real.log 2) + 14 with hc
  set T : ℝ := 128 * Real.pi * N with hT
  set X : ℝ := 16 * Real.pi * θ * N with hX
  have hpi := Real.pi_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hG1 : 1 ≤ G := le_trans hq' hqG
  have hG0 : 0 < G := by linarith
  have hN0 : 0 < N := by linarith
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hXN : X ≤ 16 * Real.pi * N := by
    rw [hX]; have : 16 * Real.pi * θ * N ≤ 16 * Real.pi * 1 * N := by gcongr
    linarith
  have hXT : X ≤ T := by rw [hT]; nlinarith
  have hL := lsLam_le_rpow δ hδ q hq G hqG
  rw [← hc] at hL
  have hlam0 : 0 ≤ lsLam q G := by unfold lsLam; positivity
  have e : expMaj q N θ G = 2 * Real.exp 6 * (3 * N + 1) * (1 / G) +
      4 * Real.exp 6 * (X / G) * (1 / G) + 2 * Real.exp 6 * lsLam q G * (G + 2 * X) / q := by
    unfold expMaj; rw [← hX]; field_simp; ring
  rw [e]
  have hXG : X / G ≤ X := div_le_self hX0 hG1
  have hb1 : 4 * Real.exp 6 * (X / G) * (1 / G) ≤ 4 * Real.exp 6 * (16 * Real.pi * N) * (1 / G) := by
    have : X / G ≤ 16 * Real.pi * N := hXG.trans hXN
    gcongr
  have hGη0 : 0 ≤ G ^ (δ / 2) := by positivity
  have hGηT : G ^ (δ / 2) ≤ T ^ (δ / 2) := Real.rpow_le_rpow hG0.le hGT (by linarith)
  have hb2 : lsLam q G * (G + 2 * X) ≤ c * T ^ (δ / 2) * G + 2 * c * T * G ^ (δ / 2) := by
    calc lsLam q G * (G + 2 * X) ≤ c * G ^ (δ / 2) * (G + 2 * X) := by gcongr
      _ = c * G ^ (δ / 2) * G + 2 * c * X * G ^ (δ / 2) := by ring
      _ ≤ c * T ^ (δ / 2) * G + 2 * c * T * G ^ (δ / 2) := by gcongr
  have hb3 : 2 * Real.exp 6 * lsLam q G * (G + 2 * X) / q ≤
      2 * Real.exp 6 * (c * T ^ (δ / 2) * G + 2 * c * T * G ^ (δ / 2)) / q := by
    rw [mul_assoc (2 * Real.exp 6)]; gcongr
  have e2 : 2 * Real.exp 6 * (c * T ^ (δ / 2) * G + 2 * c * T * G ^ (δ / 2)) / q =
      2 * Real.exp 6 * c * T ^ (δ / 2) / q * G + 4 * Real.exp 6 * c * T / q * G ^ (δ / 2) := by
    ring
  have e3 : 2 * Real.exp 6 * (3 * N + 1 + 2 * (16 * Real.pi * N)) * (1 / G) =
      2 * Real.exp 6 * (3 * N + 1) * (1 / G) + 4 * Real.exp 6 * (16 * Real.pi * N) * (1 / G) := by
    ring
  linarith

lemma expMaj_sum_le (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → ∀ N θ : ℝ, 1 / 2 ≤ N → 0 ≤ θ → θ ≤ 1 →
      ∀ S : Finset ℕ, (∀ k ∈ S, (q : ℝ) * 2 ^ (k + 1) ≤ 128 * Real.pi * N) →
        ∑ k ∈ S, expMaj q N θ ((q : ℝ) * 2 ^ (k + 1)) ≤ C * N ^ (1 + δ) / q := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi := Real.pi_pos
  set c : ℝ := 4 / ((δ / 2) * Real.log 2) + 14 with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  set ρ : ℝ := (2 : ℝ) ^ (δ / 2) / ((2 : ℝ) ^ (δ / 2) - 1) with hρ
  have h2η : 1 < (2 : ℝ) ^ (δ / 2) := Real.one_lt_rpow (by norm_num) (by linarith)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; apply div_nonneg (by linarith) (by linarith)
  set K : ℝ := 128 * Real.pi * (128 * Real.pi) ^ (δ / 2) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨8 * Real.exp 6 * (5 + 32 * Real.pi) + 8 * Real.exp 6 * c * (1 + ρ) * K,
    by positivity, ?_⟩
  intro q hq N θ hN hθ hθ1 S hS
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hN0 : 0 < N := by linarith
  set T : ℝ := 128 * Real.pi * N with hT
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  -- powers of N
  have hNδ : 1 ≤ 2 * N ^ δ := by
    have h1 : ((1 : ℝ) / 2) ^ (1 : ℝ) ≤ (1 / 2) ^ δ :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hδ1
    have h2 : ((1 : ℝ) / 2) ^ δ ≤ N ^ δ := Real.rpow_le_rpow (by norm_num) hN hδ.le
    rw [Real.rpow_one] at h1
    linarith
  have hN1 : N ^ (1 + δ) = N * N ^ δ := by rw [Real.rpow_add hN0, Real.rpow_one]
  have hNle : N ≤ 2 * N ^ (1 + δ) := by rw [hN1]; nlinarith
  have hNhalf : N ^ (δ / 2) ≤ 2 * N ^ δ := by
    set x := N ^ (δ / 2) with hx
    have hxx : N ^ δ = x * x := by rw [hx, ← Real.rpow_add hN0]; ring_nf
    have h1 : ((1 : ℝ) / 2) ^ (1 : ℝ) ≤ (1 / 2) ^ (δ / 2) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have h2 : ((1 : ℝ) / 2) ^ (δ / 2) ≤ x := Real.rpow_le_rpow (by norm_num) hN (by linarith)
    rw [Real.rpow_one] at h1
    rw [hxx]; nlinarith
  have hTT : T * T ^ (δ / 2) ≤ 2 * K * N ^ (1 + δ) := by
    rw [hT, Real.mul_rpow (by positivity) hN0.le, hN1, hK]
    have : 0 ≤ (128 * Real.pi) ^ (δ / 2) := by positivity
    have h := mul_le_mul_of_nonneg_left hNhalf (by positivity :
      (0 : ℝ) ≤ 128 * Real.pi * N * (128 * Real.pi) ^ (δ / 2))
    nlinarith
  have hA : 3 * N + 1 + 2 * (16 * Real.pi * N) ≤ (5 + 32 * Real.pi) * (2 * N ^ (1 + δ)) := by
    have : 3 * N + 1 + 2 * (16 * Real.pi * N) ≤ (5 + 32 * Real.pi) * N := by nlinarith
    exact this.trans (by gcongr)
  -- geometric sums
  have hinv : ∀ k : ℕ, 1 / ((q : ℝ) * 2 ^ (k + 1)) ≤ 1 / q * (1 / 2) ^ k := by
    intro k
    rw [one_div_pow, ← one_div_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hg2 : ∑ k ∈ S, ((1 : ℝ) / 2) ^ k ≤ 2 := by
    have := geom_finset_le (1 / 2) (by norm_num) (by norm_num) S
    norm_num at this ⊢; linarith
  have hg1 : ∑ k ∈ S, (q : ℝ) * 2 ^ (k + 1) ≤ 2 * T := by
    have := dyadic_rpow_sum_le 1 one_pos q T hT0 S hS
    simp only [Real.rpow_one] at this
    norm_num at this; linarith
  have hgη : ∑ k ∈ S, ((q : ℝ) * 2 ^ (k + 1)) ^ (δ / 2) ≤ ρ * T ^ (δ / 2) :=
    dyadic_rpow_sum_le (δ / 2) (by linarith) q T hT0 S hS
  set α : ℝ := 2 * Real.exp 6 * (3 * N + 1 + 2 * (16 * Real.pi * N)) with hα
  set β : ℝ := 2 * Real.exp 6 * c * T ^ (δ / 2) / q with hβ
  set γ : ℝ := 4 * Real.exp 6 * c * T / q with hγ
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  calc ∑ k ∈ S, expMaj q N θ ((q : ℝ) * 2 ^ (k + 1))
      ≤ ∑ k ∈ S, (α / q * (1 / 2) ^ k + β * ((q : ℝ) * 2 ^ (k + 1)) +
          γ * ((q : ℝ) * 2 ^ (k + 1)) ^ (δ / 2)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hqG : (q : ℝ) ≤ (q : ℝ) * 2 ^ (k + 1) := by
          have : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
          nlinarith
        have h := expMaj_term_le δ hδ q hq N θ hN hθ hθ1 _ hqG (hS k hk)
        have h' : α * (1 / ((q : ℝ) * 2 ^ (k + 1))) ≤ α * (1 / q * (1 / 2) ^ k) :=
          mul_le_mul_of_nonneg_left (hinv k) hα0
        have e : α / q * (1 / 2) ^ k = α * (1 / q * (1 / 2) ^ k) := by ring
        rw [e]
        simp only [hα, hβ, hγ, hc, hT] at h h' ⊢
        linarith
    _ = α / q * ∑ k ∈ S, ((1 : ℝ) / 2) ^ k + β * ∑ k ∈ S, (q : ℝ) * 2 ^ (k + 1) +
          γ * ∑ k ∈ S, ((q : ℝ) * 2 ^ (k + 1)) ^ (δ / 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
    _ ≤ α / q * 2 + β * (2 * T) + γ * (ρ * T ^ (δ / 2)) := by
        have : 0 ≤ α / q := by positivity
        gcongr
    _ = (2 * α + 4 * Real.exp 6 * c * (1 + ρ) * (T * T ^ (δ / 2))) / q := by
        rw [hβ, hγ]; field_simp; ring
    _ ≤ (8 * Real.exp 6 * (5 + 32 * Real.pi) + 8 * Real.exp 6 * c * (1 + ρ) * K) *
          N ^ (1 + δ) / q := by
        apply div_le_div_of_nonneg_right _ hq0.le
        have h1 : 2 * α ≤ 8 * Real.exp 6 * (5 + 32 * Real.pi) * N ^ (1 + δ) := by
          rw [hα]
          have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 4 * Real.exp 6)
          linarith
        have h2 := mul_le_mul_of_nonneg_left hTT
          (by positivity : (0 : ℝ) ≤ 4 * Real.exp 6 * c * (1 + ρ))
        nlinarith

theorem expBlock_le (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 / 2 ≤ N →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ s : ℝ, |s| ≤ 1 → ∀ a : ℕ → ℂ,
      ∀ F : Finset (modulusSet q σ σ), (∀ γ ∈ F, (γ : ℝ) ≤ 64 * Real.pi * N) →
        ‖∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
            ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
              expW s θ m n γ)‖ ≤
          C * μ * N ^ (1 + δ) * l2sq N a := by
  obtain ⟨C, hC0, hC⟩ := expMaj_sum_le δ hδ hδ1
  refine ⟨C, hC0, fun q σ μ hc N hN θ hθ hθ1 s hs a F hF => ?_⟩
  obtain ⟨hq, hσ, hll, hdi⟩ := lichtmanCusp_props hc
  rw [lichtmanCusp_mu hc]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  classical
  set g : ℝ → ℂ := fun γ => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
    ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * expW s θ m n γ) with hg
  set F' : Finset ℝ := F.map (Function.Embedding.subtype _)
  have e1 : ∑ γ ∈ F, g γ = ∑ γ ∈ F', g γ := by rw [Finset.sum_map]; rfl
  have hF' : ∀ γ ∈ F', γ ∈ modulusSet q σ σ ∧ γ ≤ 64 * Real.pi * N := by
    intro γ hγ
    obtain ⟨γ', hγ'F, rfl⟩ := Finset.mem_map.mp hγ
    exact ⟨γ'.2, hF γ' hγ'F⟩
  set kf : ℝ → ℕ := fun γ => Nat.log 2 ⌊γ / q⌋₊
  change ‖∑ γ ∈ F, g γ‖ ≤ _
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (t := F'.image kf)
    (fun γ hγ => Finset.mem_image_of_mem kf hγ)]
  refine (norm_sum_le _ _).trans ?_
  have hblk : ∀ k ∈ F'.image kf, ‖∑ γ ∈ F' with kf γ = k, g γ‖ ≤
      expMaj q N θ ((q : ℝ) * 2 ^ (k + 1)) * l2sq N a := by
    intro k _
    refine expBlock1 hq hσ hll hdi _ (by positivity) ?_ N θ s hN hθ hs a
    intro γ hγ
    rw [Finset.mem_filter] at hγ
    obtain ⟨hγF, hk⟩ := hγ
    have hd := modulus_dyadic hq hll (hF' γ hγF).1
    simp only [kf] at hk
    rw [hk] at hd
    constructor
    · rw [pow_succ]; linarith
    · exact hd.2
  have hS : ∀ k ∈ F'.image kf, (q : ℝ) * 2 ^ (k + 1) ≤ 128 * Real.pi * N := by
    intro k hk
    obtain ⟨γ, hγF, rfl⟩ := Finset.mem_image.mp hk
    have hd := modulus_dyadic hq hll (hF' γ hγF).1
    have := (hF' γ hγF).2
    rw [pow_succ]; linarith [hd.1]
  refine (Finset.sum_le_sum hblk).trans ?_
  rw [← Finset.sum_mul]
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun _ _ => by positivity
  refine (mul_le_mul_of_nonneg_right (hC q hq N θ hN hθ hθ1 _ hS) hl).trans (le_of_eq ?_)
  ring

end Goldbach1745928.V7.Spectral
