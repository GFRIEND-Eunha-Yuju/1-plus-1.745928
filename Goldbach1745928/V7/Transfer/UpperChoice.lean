import Goldbach1745928.V7.Transfer.UpperProof
import Goldbach1745928.V7.Transfer.UpperBadE3
import Goldbach1745928.V7.Transfer.UpperKProof
import Goldbach1745928.V7.Transfer.UpperValProof
import Goldbach1745928.V7.Transfer.UpperParams

/-!
# Upper certificate (A): parameter choice `exists_upperCertified_proved`

Chooses all parameters of `upper_of_params` (sowon2, Transfer/UpperProof.lean) in the order
`c, Tfb → I = ∫_D 1/∏t → η₁, ρ → δ₁ → μ → q → θ → m₀ → η₂ → K → δ₀, ρL, δu → τ → M → κ`
(notes/sowon2.md, MAIN THEOREM PLAN).
-/

open MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

namespace Goldbach1745928.V7.Transfer

section Geometry
variable {r : ℕ} {M : ℕ} {b : Fin r → ℕ}

theorem tbase_mem_of_gridSel {K : Set (Fin r → ℝ)} (hM : 0 < M) (hb : b ∈ gridSel M K) :
    tbase M b ∈ K := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine (Finset.mem_filter.mp hb).2 _ fun i => ⟨?_, le_rfl⟩
  simp only [tbase]
  exact div_le_div_of_nonneg_right (by linarith) hM'.le

theorem gridBox_sub_of_gridSel {K : Set (Fin r → ℝ)} (hM : 0 < M) (hb : b ∈ gridSel M K)
    {t : Fin r → ℝ} (ht : t ∈ (gridBox M b).set) : t ∈ K := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine (Finset.mem_filter.mp hb).2 _ fun i => ?_
  obtain ⟨h1, h2⟩ := ht i
  simp only [gridBox] at h1 h2
  refine ⟨h1.le, h2.trans ?_⟩
  exact div_le_div_of_nonneg_right (by linarith) hM'.le

theorem dist_tbase_lt (hM : 0 < M) {t : Fin r → ℝ} (ht : t ∈ (gridBox M b).set) {δ : ℝ}
    (hδ : 0 < δ) (h2 : 2 / (M : ℝ) < δ) : dist t (tbase M b) < δ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine (dist_pi_lt_iff hδ).mpr fun i => ?_
  obtain ⟨h1, h3⟩ := ht i
  simp only [gridBox] at h1 h3
  rw [Real.dist_eq, abs_sub_lt_iff]
  simp only [tbase]
  have e1 : ((b i : ℝ) + 2) / M = (b i : ℝ) / M + 2 / M := by ring
  have e2 : ((b i : ℝ) + 1) / M = (b i : ℝ) / M + 1 / M := by ring
  have e3 : (2 : ℝ) / M = 2 * (1 / M) := by ring
  have : (0 : ℝ) < 1 / M := by positivity
  constructor <;> linarith

theorem dist_corner_tbase_lt (hM : 0 < M) {τ ρ : ℝ} (hτ : 0 < τ) (hτρ : τ < ρ)
    (hMρ : 1 / (M : ℝ) < ρ) :
    dist (fun i => (gridBox M b).b i + τ) (tbase M b) < ρ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine (dist_pi_lt_iff (hτ.trans hτρ)).mpr fun i => ?_
  rw [Real.dist_eq, abs_sub_lt_iff]
  simp only [tbase, gridBox]
  have e1 : ((b i : ℝ) + 2) / M = ((b i : ℝ) + 1) / M + 1 / M := by ring
  have : (0 : ℝ) < 1 / M := by positivity
  constructor <;> linarith

theorem dist_corner_lt (hM : 0 < M) {x : Fin r → ℝ} (hx : x ∈ (gridBox M b).set) {τ c : ℝ}
    (hτ : 0 < τ) (hc : 1 / (M : ℝ) + τ < c) :
    dist (fun i => (gridBox M b).b i + τ) x < c := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hc0 : 0 < c := by have : (0 : ℝ) < 1 / M := by positivity
                         linarith
  refine (dist_pi_lt_iff hc0).mpr fun i => ?_
  obtain ⟨h1, h3⟩ := hx i
  simp only [gridBox] at h1 h3 ⊢
  rw [Real.dist_eq, abs_sub_lt_iff]
  have e2 : ((b i : ℝ) + 1) / M = (b i : ℝ) / M + 1 / M := by ring
  constructor <;> linarith

theorem badSel_a_ge {D K : Set (Fin r → ℝ)} {h : ℝ} (hD : ∀ t ∈ D, ∀ i, h ≤ t i ∧ t i ≤ 1)
    (hMh : 1 / (M : ℝ) ≤ h / 2) (hb : b ∈ badSel M D K) (i : Fin r) :
    h / 2 ≤ (gridBox M b).a i := by
  obtain ⟨x, hxB, hxD⟩ := (Finset.mem_filter.mp hb).2.1
  have h1 := (hD x hxD i).1
  have h2 := (hxB i).2
  simp only [gridBox] at h2 ⊢
  have e2 : ((b i : ℝ) + 1) / M = (b i : ℝ) / M + 1 / M := by ring
  linarith

end Geometry

theorem exists_M_large {x : ℝ} (hx : 0 < x) (M₀ : ℕ) :
    ∃ M : ℕ, M₀ ≤ M ∧ 0 < M ∧ 1 / (M : ℝ) < x := by
  refine ⟨max M₀ (⌈1 / x⌉₊ + 1), le_max_left _ _, by omega, ?_⟩
  have h1 : 1 / x < ((max M₀ (⌈1 / x⌉₊ + 1) : ℕ) : ℝ) := by
    calc 1 / x ≤ (⌈1 / x⌉₊ : ℝ) := Nat.le_ceil _
      _ < ((⌈1 / x⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ _ := by exact_mod_cast le_max_right _ _
  have hM : (0 : ℝ) < ((max M₀ (⌈1 / x⌉₊ + 1) : ℕ) : ℝ) := (by positivity : (0:ℝ) < 1 / x).trans h1
  exact (one_div_lt hM hx).mpr h1

set_option maxHeartbeats 1600000 in
/-- **Sieve side, upper** (Cert.lean `exists_upperCertified`), proved from `upper_of_params`. -/
theorem exists_upperCertified_proved {F f : ℝ → ℝ} (hFf : SieveProfiles F f)
    {h : ℝ} {k r : ℕ} {m : MarkedTerm r} (hreg : m.Regular h) (hup : m.UpperHyp k)
    {η : ℝ} (hη : 0 < η) (δmax : ℝ) (hδmax : 0 < δmax) :
    ∃ δ > 0, δ ≤ δmax ∧ ∃ ε₀ > 0, ∃ M : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ S : UpperSieveData N m F η, Certificate δ ε₀ M k N S.Q S.ρ := by
  have hh := hreg.h_pos
  have hnc := Sieve.normConst_pos
  obtain ⟨c, hc, hparam⟩ := hup.param
  obtain ⟨Tfb, cf, hcf, hfb⟩ := hup.fallback
  have hparam' : ∀ t ∈ m.D, (1 + min c cf) * m.z t ≤ m.T t - ∑ i, t i := fun t ht =>
    (mul_le_mul_of_nonneg_right (by linarith [min_le_left c cf])
      (hh.trans_le (hreg.cutoff t ht).1).le).trans (hparam t ht)
  have hfb1 : ∀ t ∈ m.D, (1 + min c cf) * m.z t ≤ Tfb t - ∑ i, t i := fun t ht =>
    (mul_le_mul_of_nonneg_right (by linarith [min_le_right c cf])
      (hh.trans_le (hreg.cutoff t ht).1).le).trans (hfb t ht).1
  have hc' : 0 < min c cf := lt_min hc hcf
  -- the integral `I`
  set I := ∫ t in m.D, (1 / ∏ i, t i) with hIdef
  have hI : 0 ≤ I := setIntegral_nonneg hreg.measurable fun t ht =>
    (one_div_pos.mpr (Finset.prod_pos fun i _ => hh.trans_le ((hreg.mem t ht).2 i).1)).le
  set e := η * Sieve.normConst / (40 * (I + 1)) with hedef
  have he : 0 < e := by positivity
  set η₁ := e / 2
  have hη₁ : 0 < η₁ := by positivity
  set ρ := e * h / 4
  have hρ : 0 < ρ := by positivity
  obtain ⟨δ₁, hδ₁, hBV⟩ := boxValueClose_proved (min c cf) h η₁ hc' hh hη₁
  set μ := min (δ₁ / 5) (h / 40)
  have hμ : 0 < μ := lt_min (by positivity) (by positivity)
  have hμh : μ ≤ h / 40 := min_le_right _ _
  have hδ₁μ : 5 * μ ≤ δ₁ := by have := min_le_left (δ₁ / 5) (h / 40); linarith
  -- q and θ
  set C₀ := min (1 / 2) (min (e * h / (2 * Sieve.normConst)) (e / 5)) /
    (4 * Sieve.normConst * Real.exp 2)
  have hC₀ : 0 < C₀ := by positivity
  obtain ⟨q, hqQ, hq, hqexp⟩ := exists_q (a := μ / 8) (by positivity) hC₀ ⌈16 / μ⌉₊
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq16 : 16 / μ ≤ q := (Nat.le_ceil _).trans (by exact_mod_cast hqQ)
  have hqμ : 1 / (q : ℝ) ≤ μ / 16 := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hμ).mp hq16
    linarith
  set θ := 4 * Sieve.normConst * Real.exp 2 * Real.exp (-(μ / 8 * q))
  have hθ : 0 < θ := by positivity
  have hθq : θ * (q : ℝ) ^ 2 ≤ min (1 / 2) (min (e * h / (2 * Sieve.normConst)) (e / 5)) := by
    have h4 : 0 < 4 * Sieve.normConst * Real.exp 2 := by positivity
    have := mul_le_mul_of_nonneg_left hqexp h4.le
    rw [mul_div_cancel₀ _ h4.ne'] at this
    calc θ * (q : ℝ) ^ 2 = 4 * Sieve.normConst * Real.exp 2 *
        ((q : ℝ) ^ 2 * Real.exp (-(μ / 8 * q))) := by ring
      _ ≤ _ := this
  have hθle : θ ≤ θ * (q : ℝ) ^ 2 := le_mul_of_one_le_right hθ.le (one_le_pow₀ hqr)
  have hθ2 : θ ≤ 1 / 2 := hθle.trans (hθq.trans (min_le_left _ _))
  have hθh : θ ≤ e * h / (2 * Sieve.normConst) :=
    hθle.trans (hθq.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hθ5 : θ * (q : ℝ) ^ 2 ≤ e / 5 := hθq.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- m₀, n, η₂
  have hq0 : (0 : ℝ) < q := by linarith
  set b₀ := min 1 (e / (4 * q))
  have hb₀ : 0 < b₀ := lt_min one_pos (by positivity)
  set m₀ := ⌈max (12 / μ) (12 * (q : ℝ) ^ 3 * (q : ℝ) ^ q / b₀)⌉₊ + 1
  have hm₀ : 1 ≤ m₀ := by omega
  have hm₀big : max (12 / μ) (12 * (q : ℝ) ^ 3 * (q : ℝ) ^ q / b₀) < m₀ := by
    have := Nat.le_ceil (max (12 / μ) (12 * (q : ℝ) ^ 3 * (q : ℝ) ^ q / b₀))
    simp only [m₀]; push_cast; linarith
  have hm₀r : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  have hm₀μ : 2 / (m₀ : ℝ) ≤ μ / 6 := by
    have h1 : 12 / μ < m₀ := (le_max_left _ _).trans_lt hm₀big
    rw [div_lt_iff₀ hμ] at h1
    rw [div_le_iff₀ hm₀r]; nlinarith
  have hm₀b : 6 * (q : ℝ) ^ 3 * ((q : ℝ) ^ q / m₀) ≤ b₀ / 2 := by
    have h1 : 12 * (q : ℝ) ^ 3 * (q : ℝ) ^ q / b₀ < m₀ := (le_max_right _ _).trans_lt hm₀big
    rw [div_lt_iff₀ hb₀] at h1
    rw [mul_div_assoc', div_le_iff₀ hm₀r]; nlinarith
  set n := q * m₀ with hn
  have hξ : (m₀ : ℝ) / n = 1 / q := by
    simp only [n]; push_cast; field_simp
  set η₂ := b₀ / (2 * (6 * (q : ℝ) ^ 3 * ((n : ℕ) : ℝ) ^ q + 1))
  have hη₂ : 0 < η₂ := by positivity
  have hη₂b : 6 * (q : ℝ) ^ 3 * (((n : ℕ) : ℝ) ^ q * η₂) ≤ b₀ / 2 := by
    have hX : 0 ≤ 6 * (q : ℝ) ^ 3 * ((n : ℕ) : ℝ) ^ q := by positivity
    have : 6 * (q : ℝ) ^ 3 * (((n : ℕ) : ℝ) ^ q * η₂) =
        b₀ / 2 * (6 * (q : ℝ) ^ 3 * ((n : ℕ) : ℝ) ^ q /
          (6 * (q : ℝ) ^ 3 * ((n : ℕ) : ℝ) ^ q + 1)) := by
      simp only [η₂]; field_simp
    rw [this]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]; linarith
  have hbd : bdBudget n m₀ η₂ ≤ b₀ := by
    have := bdBudget_le hq hm₀ hη₂.le (η₂ := η₂)
    calc bdBudget n m₀ η₂ ≤ _ := this
      _ = 6 * (q : ℝ) ^ 3 * ((q : ℝ) ^ q / m₀) +
          6 * (q : ℝ) ^ 3 * (((q * m₀ : ℕ) : ℝ) ^ q * η₂) := by ring
      _ ≤ b₀ / 2 + b₀ / 2 := add_le_add hm₀b hη₂b
      _ = b₀ := by ring
  have hβ : bdBudget n m₀ η₂ ≤ 1 := hbd.trans (min_le_left _ _)
  have hT4 : 4 * (q : ℝ) * bdBudget n m₀ η₂ ≤ e := by
    have := hbd.trans (min_le_right _ _)
    calc 4 * (q : ℝ) * bdBudget n m₀ η₂ ≤ 4 * q * (e / (4 * q)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = e := by field_simp
  have hξε : 4 * ((m₀ : ℝ) / n) ≤ μ / 4 := by
    rw [hξ]; nlinarith
  have hκFL : Real.exp 2 * Real.exp (-(μ / 4 / (2 * ((m₀ : ℝ) / n)))) ≤
      θ / (4 * Sieve.normConst) := by
    rw [hξ]
    have : -(μ / 4 / (2 * (1 / (q : ℝ)))) = -(μ / 8 * q) := by field_simp; ring
    rw [this]
    apply le_of_eq
    simp only [θ]; field_simp
  -- the compact `K`, uniform legality and continuity
  set εb := η * Sieve.normConst / 16 / (5 * q * (1 / (h / 2)) ^ r)
  have hεb : 0 < εb := by positivity
  obtain ⟨K, hKc, hKf, hKDW, hKv⟩ := upperInnerK_proved r m h hreg εb hεb
  have hKD : K ⊆ m.D := fun t ht => (hKDW ht).1
  have hTK : ContinuousOn m.T K := hreg.T_cont.mono hKDW
  have hzK : ContinuousOn m.z K := hreg.z_cont.mono hKDW
  obtain ⟨δ₀, hδ₀, ρL, hρL, hleg⟩ :=
    uniformUpperLegal_proved r k m hup K hKc hKDW hTK hzK μ hμ
  obtain ⟨δz, hδz, hUz⟩ :=
    Metric.uniformContinuousOn_iff.mp (hKc.uniformContinuousOn_of_continuous hzK) μ hμ
  obtain ⟨δT, hδT, hUT⟩ :=
    Metric.uniformContinuousOn_iff.mp (hKc.uniformContinuousOn_of_continuous hTK) μ hμ
  have hDmem : ∀ t ∈ m.D, ∀ i, h ≤ t i ∧ t i ≤ 1 := fun t ht => (hreg.mem t ht).2
  obtain ⟨M₀, hM₀⟩ := bad_boxes_small_proved r m.D K h hh hDmem hreg.frontier_null hKc hKf hKD
    (ENNReal.ofReal εb) hKv
  -- τ and M
  set τ := min (μ / (6 * ((q : ℝ) + 2 + r))) (min (ρL / 2) (cf / 2))
  have hτ : 0 < τ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hτμ : ((q : ℝ) + 2 + r) * τ ≤ μ / 6 := by
    have h1 : τ ≤ μ / (6 * ((q : ℝ) + 2 + r)) := min_le_left _ _
    have h2 : (0 : ℝ) < (q : ℝ) + 2 + r := by positivity
    calc ((q : ℝ) + 2 + r) * τ ≤ ((q : ℝ) + 2 + r) * (μ / (6 * ((q : ℝ) + 2 + r))) :=
          mul_le_mul_of_nonneg_left h1 h2.le
      _ = μ / 6 := by field_simp
  have hτρ : τ ≤ ρL / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτc : τ ≤ cf / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set x := min (μ / (2 * (r + 1))) (min (h / 4) (min ρL (min (cf / 2) (min δz δT / 2))))
  have hx : 0 < x := by
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min hρL (lt_min (by positivity) ?_)))
    exact half_pos (lt_min hδz hδT)
  obtain ⟨M, hMM₀, hM, hMx⟩ := exists_M_large hx M₀
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hx1 : x ≤ μ / (2 * (r + 1)) := min_le_left _ _
  have hx2 : x ≤ h / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hx3 : x ≤ ρL := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx4 : x ≤ cf / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hx5 : x ≤ min δz δT / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hMμ : 2 * (r + 1) / (M : ℝ) ≤ μ := by
    have h1 : 1 / (M : ℝ) < μ / (2 * (r + 1)) := hMx.trans_le hx1
    have h2 : (0 : ℝ) < 2 * (r + 1) := by positivity
    have : 2 * (r + 1) / (M : ℝ) = 2 * (r + 1) * (1 / M) := by ring
    rw [this]
    calc 2 * (r + 1) * (1 / (M : ℝ)) ≤ 2 * (r + 1) * (μ / (2 * (r + 1))) :=
          mul_le_mul_of_nonneg_left h1.le h2.le
      _ = μ := by field_simp
  have hMh : 1 / (M : ℝ) ≤ h / 4 := (hMx.trans_le hx2).le
  have hMu : 2 / (M : ℝ) < min δz δT := by
    have : 2 / (M : ℝ) = 2 * (1 / M) := by ring
    have := hMx.trans_le hx5
    linarith
  -- δ
  set δ := min δ₀ (min cf δmax)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hcf hδmax)
  -- box hypotheses
  have hunif : ∀ b ∈ gridSel M K, ∀ t ∈ (gridBox M b).set,
      |m.z t - m.z (tbase M b)| ≤ μ ∧ |m.T t - m.T (tbase M b)| ≤ μ := by
    intro b hb t ht
    have htK := gridBox_sub_of_gridSel hM hb ht
    have hbK := tbase_mem_of_gridSel hM hb
    have hd := dist_tbase_lt hM ht (lt_min hδz hδT) hMu
    have h1 := hUz t htK _ hbK (hd.trans_le (min_le_left _ _))
    have h2 := hUT t htK _ hbK (hd.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at h1 h2
    exact ⟨h1.le, h2.le⟩
  have hlegG : ∀ b ∈ gridSel M K, LegalLevel δ k true (m.T (tbase M b) - μ)
      (List.ofFn fun i => (gridBox M b).b i + τ) (m.z (tbase M b) - μ) := fun b hb =>
    hleg δ hδ (min_le_left _ _) _ (tbase_mem_of_gridSel hM hb) _
      (dist_corner_tbase_lt hM hτ (by linarith) (hMx.trans_le hx3))
  have hlegB : ∀ b ∈ badSel M m.D K,
      LegalLevel δ k true (Tfb (xbad M m.D K b)) (List.ofFn fun i => (gridBox M b).b i + τ)
        (m.z (xbad M m.D K b) / 2) ∧
      (1 + min c cf) * m.z (xbad M m.D K b) ≤ Tfb (xbad M m.D K b) - ∑ i, xbad M m.D K b i := by
    intro b hb
    obtain ⟨hxB, hxD⟩ := xbad_mem hb
    have hMc := hMx.trans_le hx4
    refine ⟨(hfb _ hxD).2 _ (dist_corner_lt hM hxB hτ (by linarith)) δ hδ
      ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    exact hfb1 _ hxD
  -- error budget
  have hT2 : θ * Sieve.normConst / h * 2 ≤ e := by
    calc θ * Sieve.normConst / h * 2 = θ * (2 * Sieve.normConst / h) := by ring
      _ ≤ e * h / (2 * Sieve.normConst) * (2 * Sieve.normConst / h) :=
          mul_le_mul_of_nonneg_right hθh (by positivity)
      _ = e := by field_simp
  have hT3 : 4 * ρ / h = e := by simp only [ρ]; field_simp
  have hE : (2 * η₁ + θ * Sieve.normConst / h * 2 + 4 * ρ / h +
      4 * q * bdBudget n m₀ η₂ + 5 * θ * q ^ 2) * (∫ t in m.D, (1 / ∏ i, t i)) ≤
        η * Sieve.normConst / 8 := by
    rw [← hIdef]
    have hsum : 2 * η₁ + θ * Sieve.normConst / h * 2 + 4 * ρ / h +
        4 * q * bdBudget n m₀ η₂ + 5 * θ * q ^ 2 ≤ 5 * e := by
      have : 2 * η₁ = e := by simp only [η₁]; ring
      linarith
    have hfrac : I / (I + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hpos : (0 : ℝ) ≤ η * Sieve.normConst / 8 := by positivity
    have h5 : 5 * e * I = η * Sieve.normConst / 8 * (I / (I + 1)) := by
      simp only [e]; field_simp; ring
    calc _ ≤ 5 * e * I := mul_le_mul_of_nonneg_right hsum hI
      _ = η * Sieve.normConst / 8 * (I / (I + 1)) := h5
      _ ≤ η * Sieve.normConst / 8 * 1 := mul_le_mul_of_nonneg_left hfrac hpos
      _ = _ := mul_one _
  set Φmax := |3 * (Sieve.normConst + 1) / h * 2 + 2 * η₁ + θ * Sieve.normConst / h * 2 +
        4 * ρ / h + 4 * q * bdBudget n m₀ η₂ + 5 * θ * q ^ 2|
  have hΦmax : 3 * (Sieve.normConst + 1) / h * 2 + 2 * η₁ + θ * Sieve.normConst / h * 2 +
        4 * ρ / h + 4 * q * bdBudget n m₀ η₂ + 5 * θ * q ^ 2 ≤ Φmax := le_abs_self _
  set S₂ := ∑ b ∈ badSel M m.D K, ∏ i, Real.log ((gridBox M b).b i / (gridBox M b).a i)
  set X := (gridSel M K).card * Φmax + (badSel M m.D K).card * (5 * (q : ℝ))
  have hX : 0 ≤ X := by positivity
  set κ := η * Sieve.normConst / 16 / (X + 1)
  have hκ : 0 < κ := by positivity
  have hbad : 5 * q * S₂ + κ * X ≤ η * Sieve.normConst / 8 := by
    have hS : S₂ ≤ (1 / (h / 2)) ^ r *
        (volume (⋃ j ∈ badSel M m.D K, (gridBox M j).set)).toReal :=
      badXlimLe_proved r M (badSel M m.D K) (h / 2) hM (half_pos hh)
        fun j hj i => badSel_a_ge hDmem (by linarith) hj i
    have hv := ENNReal.toReal_lt_of_lt_ofReal (hM₀ M hMM₀)
    have h1 : 5 * (q : ℝ) * S₂ ≤ η * Sieve.normConst / 16 := by
      calc 5 * (q : ℝ) * S₂ ≤ 5 * q * ((1 / (h / 2)) ^ r * εb) := by
            refine mul_le_mul_of_nonneg_left (hS.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left hv.le (by positivity)
        _ = η * Sieve.normConst / 16 := by simp only [εb]; field_simp
    have h2 : κ * X ≤ η * Sieve.normConst / 16 := by
      have hfrac : X / (X + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hpos : (0 : ℝ) ≤ η * Sieve.normConst / 16 := by positivity
      have h5 : κ * X = η * Sieve.normConst / 16 * (X / (X + 1)) := by simp only [κ]; ring
      calc κ * X = η * Sieve.normConst / 16 * (X / (X + 1)) := h5
        _ ≤ η * Sieve.normConst / 16 * 1 := mul_le_mul_of_nonneg_left hfrac hpos
        _ = _ := mul_one _
    linarith
  obtain ⟨Cst, N₀, hN⟩ := upper_of_params (Tfb := Tfb) (q := q) (m₀ := m₀) (n := n)
    (M := M) (κ := κ) hFf hreg hη hc' hparam' hKD hKc hq hm₀ rfl hM hμ hθ hθ2 hρ hη₂ hτ hδ hη₁
    hκ hξε hκFL hμh hqμ hm₀μ hτμ hMμ hMh hδ₁μ hBV hunif hlegG hlegB hE hβ hΦmax le_rfl hbad
  exact ⟨δ, hδ, (min_le_right _ _).trans (min_le_right _ _), μ / 4, by positivity, Cst, N₀, hN⟩

end Goldbach1745928.V7.Transfer
