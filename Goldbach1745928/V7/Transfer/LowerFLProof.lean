import Goldbach1745928.V7.Transfer.LowerFLAnalytic
import Goldbach1745928.V7.Transfer.LowerFLSieve
import Goldbach1745928.V7.Transfer.LowerDefs
import Goldbach1745928.V7.Transfer.LocalLegal

/-!
# The fundamental-lemma lower certificate (`exists_flCertified_proved`)

On a good lower piece `K`: grid boxes `(j/n, (j+1)/n] ⊂ K` give mark cells; the small
coefficient is the lower Rosser weight of `P = ∏_{p < N^ξ, p ∤ N} p` at level `N^ε/2`,
`ε = h/2`, `ξ ≪ ε`.  Pointwise: `fl_pointwise`; density: `piece_mean`,
`fl_mainSum_lower`, `tendsto_grid_density`, `integral_le_grid`, `markedDensity_fl_le`;
certificate: `fl_certificate` (factorable boxes from uniform lower legality at the
enlarged corner, BV boxes otherwise).
-/

open MeasureTheory Filter Finset
open scoped Topology Classical

namespace Goldbach1745928.V7.Transfer

/-- The final real inequality of the FL density bound. -/
theorem fl_density_arith {A I X Y Msum θ η η₃ J : ℝ} (hA : 0 < A) (_hI : 0 ≤ I) (hX : 0 ≤ X)
    (hY : 0 < Y) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hη₃ : 0 ≤ η₃) (hθI : A * θ * I ≤ η / 4)
    (h3 : A * η₃ = η / 4) (hIJ : I ≤ J + η₃) (hXJ : J - η₃ ≤ X)
    (hM : A * (1 - θ) * Y ≤ Msum) {md : ℝ} (hmd : md ≤ A * I) :
    (md - η) * Y ≤ X * Msum := by
  have hXI : I - 2 * η₃ ≤ X := by linarith
  have h1 : A * I - η ≤ A * (1 - θ) * X := by
    have : A * (1 - θ) * (I - 2 * η₃) ≤ A * (1 - θ) * X :=
      mul_le_mul_of_nonneg_left hXI (by nlinarith)
    nlinarith [mul_nonneg (mul_nonneg hA.le hθ0) hη₃]
  calc (md - η) * Y ≤ (A * I - η) * Y := mul_le_mul_of_nonneg_right (by linarith) hY.le
    _ ≤ (A * (1 - θ) * X) * Y := mul_le_mul_of_nonneg_right h1 hY.le
    _ = X * (A * (1 - θ) * Y) := by ring
    _ ≤ X * Msum := mul_le_mul_of_nonneg_left hM hX

/-- **Legality of one grid box**, from uniform lower legality at the enlarged corner
`b + 1/n ∈ K`. -/
theorem fl_box_case {f : ℝ → ℝ} {h : ℝ} {r k : ℕ} {m : MarkedTerm r} (hreg : m.Regular h)
    {η' c : ℝ} {K : Set (Fin r → ℝ)} (P : GoodLowerPiece f m k η' K c) {δ : ℝ} (hδ : 0 < δ)
    (hleg : ∀ t ∈ K, LegalLevel δ k false (m.T t - c * h / 2) (List.ofFn t) (m.z t))
    {n : ℕ} (hn : 0 < n) {j : Fin r → ℕ} (hj : j ∈ gridSel n K) {N : ℕ} (hN : 1 < N)
    (hτ : 2 ≤ (N : ℝ) ^ (1 / (n : ℝ))) (ξ : ℝ) (D : ℕ) :
    (∑ i, (gridBox n j).b i + h / 2 ≤ 3 / 5) ∧
      (Factorable δ ((flPiece N ξ D (h / 2) (gridBox n j)).exps N) ∨
        (k = 1 ∧ ∑ i, (gridBox n j).b i + h / 2 ≤ 1 / 2 - δ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh := hreg.h_pos
  have hc := P.c_pos
  set ts : Fin r → ℝ := fun i => ((j i : ℝ) + 2) / n
  have hts : ts ∈ K := gridSel_sub hj fun i =>
    ⟨div_le_div_of_nonneg_right (by linarith) hn'.le, le_rfl⟩
  have hbt : ∀ i, (gridBox n j).b i + 1 / n = ts i := fun i => by
    simp only [gridBox, ts]; field_simp; ring
  have hD := P.sub hts
  have hz : h ≤ m.z ts := (hreg.cutoff ts hD).1
  have hsep := P.sep ts hts
  have hsum : ∑ i, (gridBox n j).b i ≤ ∑ i, ts i :=
    Finset.sum_le_sum fun i _ => by rw [← hbt i]; linarith [one_div_pos.mpr hn']
  have hkey : ∑ i, (gridBox n j).b i + h / 2 ≤ m.T ts - c * h / 2 := by nlinarith
  obtain ⟨hL, hcase⟩ := hleg ts hts
  refine ⟨by linarith, ?_⟩
  rcases hcase with hbv | hall
  · exact Or.inr ⟨hbv.1, by linarith [hbv.2]⟩
  · left
    have hF := hall [h / 2] (List.pairwise_singleton _ _)
      (fun y hy => by
        rw [List.mem_singleton] at hy; subst hy; exact ⟨by linarith, by linarith⟩)
      (by
        unfold ResidualSupport
        simp only [Bool.false_eq_true, ↓reduceIte, ModulusFactorization.CubeTests, List.cons.injEq]
        refine ⟨⟨fun h => absurd h (by decide), trivial⟩, ?_⟩
        rintro y tl ⟨rfl, rfl⟩
        rw [List.sum_ofFn]
        nlinarith)
    refine factorable_mono ?_ hF
    have := flPiece_exps_le (ξ := ξ) (ε := h / 2) (D := D) hN (gridBox n j) hτ
      (fun i => by simp only [gridBox]; positivity)
    rwa [show (fun i => (gridBox n j).b i + 1 / (n : ℝ)) = ts from funext hbt] at this

theorem singularFactor_pos' (N : ℕ) : 0 < singularFactor N :=
  mul_pos universalFactor_pos (by
    unfold divisorFactor
    exact Finset.prod_pos fun p hp => by
      have : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_pos (by linarith) (by linarith))

theorem localDensity_nonneg (N p : ℕ) : 0 ≤ PrimeReciprocalMass.localDensity N p := by
  unfold PrimeReciprocalMass.localDensity
  split_ifs with hp
  · have : (2 : ℝ) < p := by exact_mod_cast hp.2.1
    exact le_of_lt (one_div_pos.mpr (by linarith))
  · exact le_rfl

/-- Facts about selected grid boxes of a good lower piece. -/
theorem gridBox_facts {r n : ℕ} (hn : 0 < n) {K : Set (Fin r → ℝ)} {h : ℝ}
    (hKh : ∀ t ∈ K, ∀ i, h ≤ t i ∧ t i ≤ 1) {j : Fin r → ℕ} (hj : j ∈ gridSel n K) (i : Fin r) :
    h ≤ (gridBox n j).a i ∧ (gridBox n j).a i ≤ (gridBox n j).b i ∧ (gridBox n j).b i ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (fun i => (j i : ℝ) / n) ∈ K := gridSel_sub hj fun i =>
    ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hn'.le⟩
  refine ⟨(hKh _ ha i).1, div_le_div_of_nonneg_right (by linarith) hn'.le, ?_⟩
  show ((j i : ℝ) + 1) / n ≤ 1
  rw [div_le_one hn']
  have := gridSel_lt hj i
  have : ((j i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
  push_cast at this; linarith

/-- **The FL sieve data and certificate at one large `N`.** -/
theorem fl_data_at {F f : ℝ → ℝ} (hFf : SieveProfiles F f) {h : ℝ} {r k : ℕ} {m : MarkedTerm r}
    (hreg : m.Regular h) {η' c : ℝ} {K : Set (Fin r → ℝ)} (P : GoodLowerPiece f m k η' K c)
    {δ : ℝ} (hδ : 0 < δ)
    (hleg : ∀ t ∈ K, LegalLevel δ k false (m.T t - c * h / 2) (List.ofFn t) (m.z t))
    {ξ : ℝ} (hξ : 0 < ξ) (hξh : 4 * ξ ≤ h / 2) {n : ℕ} (hn : 0 < n) {θ η η₃ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hη₃ : 0 ≤ η₃)
    (hθI : 4 * (1 / Sieve.normConst / ξ) * θ * (∫ t in K, (1 / ∏ i, t i)) ≤ η / 4)
    (h3 : 4 * (1 / Sieve.normConst / ξ) * η₃ = η / 4)
    (hIJ : (∫ t in K, (1 / ∏ i, t i)) ≤
      (∑ j ∈ gridSel n K, ∏ i, Real.log ((gridBox n j).b i / (gridBox n j).a i)) + η₃)
    {N : ℕ} (hN : 2 ≤ N) (hτ : 2 ≤ (N : ℝ) ^ (1 / (n : ℝ)))
    (hDN : 2 * (N : ℝ) ^ ξ ≤ (N : ℝ) ^ (h / 2))
    (hX : (∑ j ∈ gridSel n K, ∏ i, Real.log ((gridBox n j).b i / (gridBox n j).a i)) - η₃ ≤
      ∑ j ∈ gridSel n K, ∏ i, ∑ p ∈ PrimeReciprocalMass.exponentPrimes N ((gridBox n j).a i)
        ((gridBox n j).b i), PrimeReciprocalMass.localDensity N p)
    (hM : 4 / Sieve.normConst * (1 - θ) * singularFactor N / (ξ * Real.log N) ≤
      ∑ e ∈ (flP N ξ).divisors, flSmall N ξ (flLevel N (h / 2)) e / (e.totient : ℝ)) :
    ∃ S : LowerSieveData N (flTerm K ξ m.T) f η,
      Certificate δ (h / 2) (((gridSel n K).card : ℝ) * r.factorial + r + (gridSel n K).card + 1)
        k N S.Q S.ρ := by
  have hh := hreg.h_pos
  have hN1 : 1 < N := by omega
  have hN1' : (1 : ℝ) < N := by exact_mod_cast hN1
  have hl : 0 < Real.log N := Real.log_pos hN1'
  have hKh : ∀ t ∈ K, ∀ i, h ≤ t i ∧ t i ≤ 1 := fun t ht => (hreg.mem t (P.sub ht)).2
  have hanti : ∀ t ∈ K, StrictAnti t := fun t ht => (hreg.mem t (P.sub ht)).1
  set s := gridSel n K
  set g := gridBox (r := r) n
  set D := flLevel N (h / 2)
  have hDε : ∀ e : ℕ, e < D → (e : ℝ) ≤ (N : ℝ) ^ (h / 2) := by
    intro e he
    have h1 : e ≤ ⌊(N : ℝ) ^ (h / 2) / 2⌋₊ := Nat.lt_add_one_iff.mp he
    have h2 := (Nat.le_floor_iff (by positivity)).mp h1
    have : (0 : ℝ) ≤ (N : ℝ) ^ (h / 2) := by positivity
    linarith
  have hD : ∀ p ∈ (flP N ξ).primeFactors, p < D := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hlt := ((prime_dvd_flP hpp).mp (Nat.dvd_of_mem_primeFactors hp)).1
    have : (p : ℝ) < ⌊(N : ℝ) ^ (h / 2) / 2⌋₊ + 1 := by
      have := Nat.lt_floor_add_one ((N : ℝ) ^ (h / 2) / 2)
      linarith
    exact_mod_cast this
  have hfacts := fun j (hj : j ∈ s) i => gridBox_facts hn hKh hj i
  have hεa : ∀ j ∈ s, ∀ i, h / 2 < (g j).a i := fun j hj i => by linarith [(hfacts j hj i).1]
  have hξa : ∀ j ∈ s, ∀ i, ξ ≤ (g j).a i := fun j hj i => by linarith [(hfacts j hj i).1]
  have hcases := fun j (hj : j ∈ s) => fl_box_case hreg P hδ hleg hn hj hN1 hτ ξ D
  have hQ : ∀ j ∈ s, ∀ ℓ ∈ cellTuples N ((g j).cells N), ∀ e, flSmall N ξ D e ≠ 0 →
      (∏ v, ℓ v) * e ≤ ⌊(N : ℝ) ^ (3 / 5 : ℝ)⌋₊ := by
    intro j hj ℓ hℓ e he
    refine Nat.le_floor ?_
    have hN0 : (0 : ℝ) < N := by linarith
    rw [Nat.cast_mul]
    calc ((∏ v, ℓ v : ℕ) : ℝ) * e ≤ (N : ℝ) ^ (∑ i, (g j).b i) * (N : ℝ) ^ (h / 2) :=
          mul_le_mul (prod_cell_le hN1 (g j) hℓ) (hDε e (flSmall_supp he).2) (Nat.cast_nonneg _)
            (by positivity)
      _ = (N : ℝ) ^ (∑ i, (g j).b i + h / 2) := (Real.rpow_add hN0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1'.le (hcases j hj).1
  refine ⟨⟨⌊(N : ℝ) ^ (3 / 5 : ℝ)⌋₊, flRho N ξ D (h / 2) s g, fun x hx1 hxN => ?_, ?_⟩,
    fl_certificate hN1 (by linarith) hDε s g hεa (fun j hj => (hcases j hj).1)
      (fun j hj => (hcases j hj).2)⟩
  · exact fl_pointwise hN1 hD (h / 2) hanti s g (fun j _ j' _ hne => gridBox_disjoint hn hne)
      (fun j hj => gridBox_set_sub hn hj) hξa (by omega)
  · -- density
    show (markedDensity f K (fun _ => ξ) m.T - η) * singularFactor N / Real.log N ≤
      meanDensity ⌊(N : ℝ) ^ (3 / 5 : ℝ)⌋₊ (flRho N ξ D (h / 2) s g)
    have hmean : meanDensity ⌊(N : ℝ) ^ (3 / 5 : ℝ)⌋₊ (flRho N ξ D (h / 2) s g) =
        (∑ j ∈ s, ∏ i, ∑ p ∈ PrimeReciprocalMass.exponentPrimes N ((g j).a i) ((g j).b i),
          PrimeReciprocalMass.localDensity N p) *
        ∑ e ∈ (flP N ξ).divisors, flSmall N ξ D e / (e.totient : ℝ) := by
      unfold meanDensity
      simp_rw [flRho_eq, Finset.sum_div]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact piece_mean hN1 (g j) (fun t ht => hanti t (gridBox_set_sub hn hj ht))
        (fun i => (hfacts j hj i).2.2) (hξa j hj) (hQ j hj)
    rw [hmean, mul_div_assoc]
    have hXnn : 0 ≤ ∑ j ∈ s, ∏ i, ∑ p ∈ PrimeReciprocalMass.exponentPrimes N ((g j).a i)
        ((g j).b i), PrimeReciprocalMass.localDensity N p :=
      Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun i _ =>
        Finset.sum_nonneg fun p _ => localDensity_nonneg N p
    have hY : 0 < singularFactor N / Real.log N := div_pos (singularFactor_pos' N) hl
    have hA : 0 < 4 * (1 / Sieve.normConst / ξ) := by have := Sieve.normConst_pos; positivity
    have hI : 0 ≤ ∫ t in K, (1 / ∏ i, t i) := setIntegral_nonneg P.compact.isClosed.measurableSet
      fun t ht => (inv_prod_le hh fun i => (hKh t ht i).1).1.le
    have hM' : 4 * (1 / Sieve.normConst / ξ) * (1 - θ) * (singularFactor N / Real.log N) ≤
        ∑ e ∈ (flP N ξ).divisors, flSmall N ξ D e / (e.totient : ℝ) := by
      refine le_trans (le_of_eq ?_) hM
      field_simp
    exact fl_density_arith hA hI hXnn hY hθ0 hθ1 hη₃ hθI h3 hIJ hX hM'
      (markedDensity_fl_le hFf P.compact hh (fun t ht i => (hKh t ht i).1) P.T_cont hξ)

/-- **Fundamental-lemma lower certificate** (statement of `exists_flCertified`). -/
theorem exists_flCertified_proved {F f : ℝ → ℝ} (hFf : SieveProfiles F f) {h : ℝ} {k r : ℕ}
    {m : MarkedTerm r} (hreg : m.Regular h) {η' : ℝ} {K : Set (Fin r → ℝ)} {c : ℝ}
    (P : GoodLowerPiece f m k η' K c) {η : ℝ} (hη : 0 < η) :
    ∃ ξ > 0, ξ ≤ h ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ ε₀ > 0, ∃ M : ℝ, ∃ N₀ : ℕ,
      ∀ N ≥ N₀, Even N →
        ∃ S : LowerSieveData N (flTerm K ξ m.T) f η, Certificate δ ε₀ M k N S.Q S.ρ := by
  have hh := hreg.h_pos
  have hc := P.c_pos
  have hnc := Sieve.normConst_pos
  have hKh : ∀ t ∈ K, ∀ i, h ≤ t i ∧ t i ≤ 1 := fun t ht => (hreg.mem t (P.sub ht)).2
  set I := ∫ t in K, (1 / ∏ i, t i)
  have hI : 0 ≤ I := setIntegral_nonneg P.compact.isClosed.measurableSet
    fun t ht => (inv_prod_le hh fun i => (hKh t ht i).1).1.le
  set cc := η / (16 * (1 / Sieve.normConst) * (I + 1))
  have hcc : 0 < cc := by positivity
  have he2 := Real.exp_pos 2
  obtain ⟨ξ, hξ, hξle, hx1, hx2⟩ := exists_xi (a := h / 4)
    (c₁ := 1 / 2 / (4 * Sieve.normConst) / Real.exp 2)
    (c₂ := cc / (4 * Sieve.normConst) / Real.exp 2) (ξ₀ := h / 8) (by positivity) (by positivity)
    (by positivity) (by positivity)
  set θ := min (1 / 2 : ℝ) (cc * ξ)
  have hθpos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hexp : Real.exp (-(h / 2 / (2 * ξ))) = Real.exp (-(h / 4 / ξ)) := by
    congr 2; field_simp; ring
  have hκ : Real.exp 2 * Real.exp (-(h / 2 / (2 * ξ))) ≤ θ / (4 * Sieve.normConst) := by
    rw [hexp]
    rcases min_cases (1 / 2 : ℝ) (cc * ξ) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [show θ = 1 / 2 from heq]
      have := mul_le_mul_of_nonneg_left hx1 he2.le
      rwa [mul_div_cancel₀ _ he2.ne'] at this
    · rw [show θ = cc * ξ from heq]
      have := mul_le_mul_of_nonneg_left hx2 he2.le
      calc _ ≤ Real.exp 2 * (cc / (4 * Sieve.normConst) / Real.exp 2 * ξ) := this
        _ = cc * ξ / (4 * Sieve.normConst) := by field_simp
  set A := 4 * (1 / Sieve.normConst / ξ)
  have hA : 0 < A := by positivity
  have hθI : A * θ * I ≤ η / 4 := by
    have h1 : A * θ * I ≤ A * (cc * ξ) * I :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le) hI
    have h2 : A * (cc * ξ) * I = η / 4 * (I / (I + 1)) := by
      simp only [A, cc]; field_simp; ring
    have h3 : I / (I + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  refine ⟨ξ, hξ, by linarith, ?_⟩
  obtain ⟨δ₀, hδ₀, ρU, hρU, hlegU⟩ := P.legal (c * h / 2) (by positivity)
  refine ⟨δ₀, hδ₀, fun δ hδ hδle => ?_⟩
  have hleg : ∀ t ∈ K, LegalLevel δ k false (m.T t - c * h / 2) (List.ofFn t) (m.z t) :=
    fun t ht => LegalLevel.anti_cutoff (by linarith : m.z t ≤ m.z t + ρU)
      (hlegU δ hδ hδle t ht t (by rw [dist_self]; exact hρU))
  set η₃ := η / 4 / A
  have hη₃ : 0 < η₃ := by positivity
  have h3 : A * η₃ = η / 4 := by simp only [η₃]; field_simp
  obtain ⟨n, hn, hIJ⟩ := integral_le_grid P.compact P.frontier_null hh hKh hη₃
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨N₁, hN₁⟩ := fl_mainSum_lower hξ (by linarith) hθpos hθ1 hκ
  have hdens := tendsto_grid_density (gridSel n K) (gridBox n) fun j hj i =>
    let hf := gridBox_facts hn hKh hj i; ⟨hh.trans_le hf.1, hf.2.1⟩
  have hNτ : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / (n : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hNd : Tendsto (fun N : ℕ => (N : ℝ) ^ (h / 2 - ξ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((((hdens.eventually (lt_mem_nhds (sub_lt_self _ hη₃))).and
      (hNτ.eventually_ge_atTop 2)).and (hNd.eventually_ge_atTop 2)).and
      (eventually_ge_atTop (max N₁ 2)))
  refine ⟨h / 2, by positivity,
    ((gridSel n K).card : ℝ) * r.factorial + r + (gridSel n K).card + 1, N₀, fun N hN hEven => ?_⟩
  obtain ⟨⟨⟨hX, hτ⟩, hd⟩, hNm⟩ := hN₀ N hN
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hNm
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hDN : 2 * (N : ℝ) ^ ξ ≤ (N : ℝ) ^ (h / 2) := by
    rw [show h / 2 = (h / 2 - ξ) + ξ by ring, Real.rpow_add hN0]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  exact fl_data_at hFf hreg P hδ hleg hξ (by linarith) hn hθpos.le hθ1.le hη₃.le hθI h3 hIJ hN2
    hτ hDN hX.le (hN₁ N ((le_max_left _ _).trans hNm) hEven)

end Goldbach1745928.V7.Transfer
