import Goldbach1745928.V7.Transfer.LowerFLMertens

/-!
# Upper Mertens bound for the S1 sieve product

`sieveProduct_S1_upper`: uniformly for `z ≥ h₀ > 0`, for large even `N`,
`V_N(N^z) · z log N ≤ 2e^{-γ}(1+η) C(N)`.
-/

open Filter

namespace Goldbach1745928.V7.Transfer

open MathlibNt.SieveTheory MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

theorem sieveProduct_S1_upper {h₀ : ℝ} (hh₀ : 0 < h₀) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ hEven : Even N, ∀ ε z : ℝ, h₀ ≤ z →
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
          (goldbachS1BoundingSieve N hEven ε ((N : ℝ) ^ z)) * (z * Real.log N) ≤
        2 * Real.exp (-Real.eulerMascheroniConstant) * (1 + η) *
          Goldbach1745928.singularFactor N := by
  set δ := η / 4 with hδdef
  have hδ : 0 < δ := by positivity
  set g := Real.exp (-Real.eulerMascheroniConstant)
  have hg : 0 < g := Real.exp_pos _
  obtain ⟨C, hC⟩ := GoldbachLiuProductBridge.exists_log_bounds
  obtain ⟨Z₁, hZ₁⟩ := eventually_atTop.mp
    (SingularSeries.eventually_liuSingularSeriesTruncated_le δ hδ)
  -- thresholds on `Z - 1`
  set Rerr : ℝ := Real.exp (|C| / (δ * g))
  have hlogN : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ h₀) atTop atTop :=
    (tendsto_rpow_atTop hh₀).comp tendsto_natCast_atTop_atTop
  have ev := ((hpow.eventually_ge_atTop (max (Rerr + 2) ((Z₁ : ℝ) + 2))).and
    (hlogN.eventually_ge_atTop ((1 + δ) / δ * (Real.log 2 / h₀) + 1))).and
    (eventually_ge_atTop 4)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN hEven ε z hz => ?_⟩
  obtain ⟨⟨hNp, hNl⟩, hN4⟩ := hN₀ N hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hl : 0 < Real.log N := Real.log_pos hN1
  set x := (N : ℝ) ^ z
  have hxge : (N : ℝ) ^ h₀ ≤ x := Real.rpow_le_rpow_of_exponent_le hN1.le hz
  set Z := Nat.ceil x
  have hZx : x ≤ Z := Nat.le_ceil x
  have hZlt : (Z : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hx2 : max (Rerr + 2) ((Z₁ : ℝ) + 2) ≤ x := hNp.trans hxge
  have hZ3 : 3 ≤ Z := by
    have : (3 : ℝ) ≤ Z := by
      have : (2 : ℝ) + 1 ≤ Rerr + 2 := by
        have : 1 ≤ Rerr := Real.one_le_exp (by positivity)
        linarith
      linarith [le_max_left (Rerr + 2) ((Z₁ : ℝ) + 2)]
    exact_mod_cast this
  have hcast : ((Z - 1 : ℕ) : ℝ) = (Z : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hZ1x : x - 1 ≤ ((Z - 1 : ℕ) : ℝ) := by rw [hcast]; linarith
  have hZ1pos : (1 : ℝ) < ((Z - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ x - 1 := by
      linarith [le_max_left (Rerr + 2) ((Z₁ : ℝ) + 2), Real.one_le_exp (show 0 ≤ |C| / (δ * g) by positivity)]
    linarith
  have hL : 0 < Real.log ((Z - 1 : ℕ) : ℝ) := Real.log_pos hZ1pos
  -- (1) the Mertens error is at most δ g
  have herr : |C| / Real.log ((Z - 1 : ℕ) : ℝ) ≤ δ * g := by
    rw [div_le_iff₀ hL]
    have h1 : Rerr ≤ ((Z - 1 : ℕ) : ℝ) := by
      linarith [le_max_left (Rerr + 2) ((Z₁ : ℝ) + 2)]
    have h2 : |C| / (δ * g) ≤ Real.log ((Z - 1 : ℕ) : ℝ) := by
      rw [← Real.log_exp (|C| / (δ * g))]
      exact Real.log_le_log (Real.exp_pos _) h1
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  -- (2) truncation
  have htr := hZ₁ (Z - 1) (by
    have : (Z₁ : ℝ) ≤ ((Z - 1 : ℕ) : ℝ) := by
      linarith [le_max_right (Rerr + 2) ((Z₁ : ℝ) + 2)]
    exact_mod_cast this) N (by omega)
  -- (3) `z log N ≤ (1 + δ) log (Z - 1)`
  have hlogx : Real.log x = z * Real.log N := Real.log_rpow (by linarith) _
  have hz0 : 0 < z := hh₀.trans_le hz
  have hlog2 : z * Real.log N ≤ (1 + δ) * Real.log ((Z - 1 : ℕ) : ℝ) := by
    have hx_half : x / 2 ≤ ((Z - 1 : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ x := by
        linarith [le_max_left (Rerr + 2) ((Z₁ : ℝ) + 2), Real.one_le_exp (show 0 ≤ |C| / (δ * g) by positivity)]
      linarith
    have h1 : Real.log x - Real.log 2 ≤ Real.log ((Z - 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      exact Real.log_le_log (by positivity) hx_half
    -- `log 2 ≤ δ/(1+δ) · z log N`
    have h2 : Real.log 2 ≤ δ / (1 + δ) * (z * Real.log N) := by
      have hh : (1 + δ) / δ * (Real.log 2 / h₀) ≤ Real.log N := by linarith
      have e1 : Real.log 2 ≤ δ / (1 + δ) * (h₀ * Real.log N) := by
        rw [div_mul_div_comm, div_le_iff₀ (by positivity)] at hh
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      have : δ / (1 + δ) * (h₀ * Real.log N) ≤ δ / (1 + δ) * (z * Real.log N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz hl.le) (by positivity)
      linarith
    rw [hlogx] at h1
    have e : δ / (1 + δ) * (z * Real.log N) * (1 + δ) = δ * (z * Real.log N) := by
      field_simp
    nlinarith
  have hS := (hC N Z hZ3 hEven hN4).2
  have hV : 0 ≤ MertensTheorem.goldbachSieveProduct N Z :=
    GoldbachLiuProductBridge.product_nonneg hEven
  have hT := SingularSeries.liuSingularSeriesTruncated_pos N (Z - 1)
  have hCs := SingularSeries.liuSingularSeries_pos N
  rw [FLMertens.sieveProduct_S1_eq N hEven ε, ← FLMertens.liuSingularSeries_eq_singularFactor]
  calc MertensTheorem.goldbachSieveProduct N Z * (z * Real.log N)
      ≤ MertensTheorem.goldbachSieveProduct N Z * ((1 + δ) * Real.log ((Z - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog2 hV
    _ = (1 + δ) * (MertensTheorem.goldbachSieveProduct N Z * Real.log ((Z - 1 : ℕ) : ℝ)) := by ring
    _ ≤ (1 + δ) * (2 * SingularSeries.liuSingularSeriesTruncated N (Z - 1) *
          (g + |C| / Real.log ((Z - 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ (1 + δ) * (2 * ((1 + δ) * SingularSeries.liuSingularSeries N) * (g + δ * g)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul (mul_le_mul_of_nonneg_left htr (by norm_num)) (by linarith)
          (by positivity) (by positivity)
    _ = 2 * g * (1 + δ) ^ 3 * SingularSeries.liuSingularSeries N := by ring
    _ ≤ 2 * g * (1 + η) * SingularSeries.liuSingularSeries N := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hCs.le
        have : δ ≤ 1 / 4 := by rw [hδdef]; linarith
        nlinarith [sq_nonneg δ]

end Goldbach1745928.V7.Transfer
