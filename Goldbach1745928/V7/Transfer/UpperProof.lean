import Goldbach1745928.V7.Transfer.UpperFinD

/-!
# Upper certificate (A): `exists_upperCertified_proved`

Parameter choice (see notes/sowon2.md, MAIN THEOREM PLAN) and assembly via `upper_data_of`.
-/

open MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

namespace Goldbach1745928.V7.Transfer

open AnalyticNumberTheory.Sieve
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

/-- **The upper construction at fixed parameters.** -/
theorem upper_of_params {F f : ℝ → ℝ} (hFf : SieveProfiles F f) {h : ℝ} {k r : ℕ}
    {m : MarkedTerm r} (hreg : m.Regular h) {η : ℝ} (_hη : 0 < η)
    {c : ℝ} (hc : 0 < c) (hparam : ∀ t ∈ m.D, (1 + c) * m.z t ≤ m.T t - ∑ i, t i)
    {Tfb : (Fin r → ℝ) → ℝ} {K : Set (Fin r → ℝ)} (hKD : K ⊆ m.D) (hKc : IsCompact K)
    {q m₀ n M : ℕ} (hq : 1 ≤ q) (hm₀ : 1 ≤ m₀) (hn : n = q * m₀) (hM : 0 < M)
    {μ θ ρ η₂ τ δ δ₁ η₁ Φmax S₂ κ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hρ : 0 < ρ) (hη₂ : 0 < η₂) (hτ : 0 < τ) (hδ : 0 < δ) (hη₁ : 0 < η₁) (hκ : 0 < κ)
    -- FL
    (hξε : 4 * ((m₀ : ℝ) / n) ≤ μ / 4)
    (hκFL : Real.exp 2 * Real.exp (-(μ / 4 / (2 * ((m₀ : ℝ) / n)))) ≤ θ / (4 * Sieve.normConst))
    -- sizes
    (hμh : μ ≤ h / 40) (hqμ : 1 / (q : ℝ) ≤ μ / 16) (hm₀μ : 2 / (m₀ : ℝ) ≤ μ / 6)
    (hτμ : ((q : ℝ) + 2 + r) * τ ≤ μ / 6) (hMμ : 2 * (r + 1) / (M : ℝ) ≤ μ)
    (hMh : 1 / (M : ℝ) ≤ h / 4) (hδ₁ : 5 * μ ≤ δ₁)
    -- box values
    (hBV : ∀ x y x' y' : ℝ, h ≤ y' → y' ≤ 1 → (1 + c) * y' ≤ x' → x' ≤ 1 → |x - x'| ≤ δ₁ →
      |y - y'| ≤ δ₁ →
        Sieve.normConst * Sieve.vF (x / y) / y ≤ Sieve.normConst * Sieve.vF (x' / y') / y' + η₁)
    (hunif : ∀ b ∈ gridSel M K, ∀ t ∈ (gridBox M b).set,
      |m.z t - m.z (tbase M b)| ≤ μ ∧ |m.T t - m.T (tbase M b)| ≤ μ)
    -- legality
    (hlegG : ∀ b ∈ gridSel M K, LegalLevel δ k true (m.T (tbase M b) - μ)
      (List.ofFn fun i => (gridBox M b).b i + τ) (m.z (tbase M b) - μ))
    (hlegB : ∀ b ∈ badSel M m.D K,
      LegalLevel δ k true (Tfb (xbad M m.D K b)) (List.ofFn fun i => (gridBox M b).b i + τ)
        (m.z (xbad M m.D K b) / 2) ∧
      (1 + c) * m.z (xbad M m.D K b) ≤ Tfb (xbad M m.D K b) - ∑ i, xbad M m.D K b i)
    -- error budget
    (hE : (2 * η₁ + θ * Sieve.normConst / h * 2 + 4 * ρ / h +
        4 * q * bdBudget n m₀ η₂ + 5 * θ * q ^ 2) * (∫ t in m.D, (1 / ∏ i, t i)) ≤
          η * Sieve.normConst / 8)
    (hβ : bdBudget n m₀ η₂ ≤ 1)
    (hΦmax : 3 * (Sieve.normConst + 1) / h * 2 + 2 * η₁ + θ * Sieve.normConst / h * 2 +
        4 * ρ / h + 4 * q * bdBudget n m₀ η₂ + 5 * θ * q ^ 2 ≤ Φmax)
    (hS₂ : ∑ b ∈ badSel M m.D K, ∏ i, Real.log ((gridBox M b).b i / (gridBox M b).a i) ≤ S₂)
    (hbad : 5 * q * S₂ + κ * ((gridSel M K).card * Φmax + (badSel M m.D K).card * (5 * q)) ≤
      η * Sieve.normConst / 8) :
    ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ S : UpperSieveData N m F η, Certificate δ (μ / 4) Cst k N S.Q S.ρ := by
  have hh := hreg.h_pos
  have hn0 : 0 < n := by subst hn; exact Nat.mul_pos hq hm₀
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hξq : (m₀ : ℝ) / n = 1 / q := xi_eq hm₀ hn
  set ξ : ℝ := (m₀ : ℝ) / n with hξdef
  have hξ0 : 0 < ξ := by rw [hξq]; positivity
  have hξμ : ξ ≤ μ / 16 := by rw [hξq]; exact hqμ
  have hξ1 : ξ ≤ 1 := by rw [hξq]; exact (div_le_one (by linarith)).mpr hq'
  have hθ1 : θ < 1 := by linarith
  have hβ0 : 0 ≤ bdBudget n m₀ η₂ := by
    simp only [bdBudget]; exact Finset.sum_nonneg fun j _ => by positivity
  have hnc := Sieve.normConst_pos
  set G := gridSel M K with hGdef
  set Bd := badSel M m.D K with hBddef
  -- good boxes, eventually in N
  have hgood : ∀ b ∈ G, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ _ : Even N, ∀ Q : ℕ,
      (∀ j, ∀ B ∈ SpG n m₀ (m.z (tbase M b) - 3 * μ) (capN N (m.T (tbase M b) - ∑ i, (gridBox M b).b i - 3 * μ)) j,
        ∀ ℓ ∈ cellTuples N (((gridBox M b).append B).cells N),
        ∀ e < flLevel N (μ / 4), (∏ v, ℓ v) * e ≤ Q) →
      (∀ j, ¬ Even j → ∀ B ∈ SmG n m₀ (m.z (tbase M b) - 3 * μ) (capN N (m.T (tbase M b) - ∑ i, (gridBox M b).b i - 3 * μ)) j,
        ∀ τ ∈ ((gridBox M b).append B).tuples N, Function.Injective τ) →
      meanDensity Q (markBoxRho N ξ (flLevel N (μ / 4)) (μ / 4) (gridBox M b) n
          (SpG n m₀ (m.z (tbase M b) - 3 * μ) (capN N (m.T (tbase M b) - ∑ i, (gridBox M b).b i - 3 * μ))) (SmG n m₀ (m.z (tbase M b) - 3 * μ) (capN N (m.T (tbase M b) - ∑ i, (gridBox M b).b i - 3 * μ)))) ≤
        resW N (goldbachNu : ℕ → ℝ) (gridBox M b) *
          (4 / Sieve.normConst * singularFactor N / Real.log N) *
          goodPhi (m.T (tbase M b) - ∑ i, (gridBox M b).b i - 3 * μ) (m.z (tbase M b) - 3 * μ) ρ θ (bdBudget n m₀ η₂) (1 / q) := by
    intro b hb
    obtain ⟨-, hy1, hξZ, hs1, -, hc35, hZa, hξa, -, -⟩ :=
      good_vals hreg hc hparam hKD hM hb hq hm₀ hn hμ hμh hqμ hm₀μ hMμ
    obtain ⟨N₀, hN₀⟩ := good_box_eventually (r := r) hn0 hm₀ (ε := μ / 4) hξε hθ hθ1 hκFL hρ hη₂
      hy1 hξZ hs1 le_rfl (by linarith) (gridBox M b) hZa hξa
    refine ⟨N₀, fun N hN hE Q hQ hI => ?_⟩
    have := hN₀ N hN hE Q hQ hI
    rw [← hξq]
    exact this
  -- bad boxes, eventually in N
  have hbadE : ∀ b ∈ Bd, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ _ : Even N, ∀ Q : ℕ,
      (∀ j, ∀ B ∈ SpG n m₀ ξ (capN N 0) j,
        ∀ ℓ ∈ cellTuples N (((gridBox M b).append B).cells N),
        ∀ e < flLevel N (μ / 4), (∏ v, ℓ v) * e ≤ Q) →
      meanDensity Q (markBoxRho N ξ (flLevel N (μ / 4)) (μ / 4) (gridBox M b) n
          (SpG n m₀ ξ (capN N 0)) (SmG n m₀ ξ (capN N 0))) ≤
        resW N (goldbachNu : ℕ → ℝ) (gridBox M b) *
          (4 / Sieve.normConst * singularFactor N / Real.log N) * (5 * q) := by
    intro b hb
    obtain ⟨hZa, hξa, -⟩ := bad_vals hreg hM (xbad_mem hb) hq hm₀ hn hμ hμh hqμ hm₀μ hMh
    obtain ⟨N₀, hN₀⟩ := bad_box_eventually (r := r) hn0 hm₀ (ε := μ / 4) hξε hθ hθ1 hκFL hη₂
      (fun N => capN N 0) capN_zero_le_one (gridBox M b) hZa hξa
    refine ⟨N₀, fun N hN hE Q hQ => (hN₀ N hN hE Q hQ).trans ?_⟩
    have := bad_md_le (q := q) (A := 4 / Sieve.normConst * singularFactor N / Real.log N) (resW_nonneg (N := N) (gridBox M b))
      (div_nonneg (mul_nonneg (by positivity) (singularFactor_pos' N).le) (Real.log_natCast_nonneg N))
      hθ hθ2 hβ0 hβ
    rw [← hξq] at this
    exact this
  -- residual weights converge
  have hXev : ∀ b ∈ G ∪ Bd, ∃ N₀ : ℕ, ∀ N ≥ N₀, resW N (goldbachNu : ℕ → ℝ) (gridBox M b) ≤
      (∏ i, Real.log ((gridBox M b).b i / (gridBox M b).a i)) + κ := by
    intro b hb
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hlt : ∀ i, b i < M := by
      intro i
      rcases Finset.mem_union.mp hb with h | h <;>
      · have := Fintype.mem_piFinset.mp (Finset.mem_filter.mp h).1 i
        simpa using this
    have ha : ∀ i, 0 < (gridBox M b).a i := by
      rcases Finset.mem_union.mp hb with h | h
      · obtain ⟨-, -, -, -, -, -, hZa, -, -, -⟩ :=
          good_vals hreg hc hparam hKD hM h hq hm₀ hn hμ hμh hqμ hm₀μ hMμ
        obtain ⟨hy, -⟩ := good_vals hreg hc hparam hKD hM h hq hm₀ hn hμ hμh hqμ hm₀μ hMμ
        intro i; have := hZa i; have : (0 : ℝ) < 1 / n := by positivity
        linarith
      · obtain ⟨-, -, ha⟩ := bad_vals hreg hM (xbad_mem h) hq hm₀ hn hμ hμh hqμ hm₀μ hMh
        intro i; linarith [ha i]
    have hb1 : ∀ i, (gridBox M b).b i ≤ 1 := fun i => by
      simp only [gridBox]
      rw [div_le_one hM']
      have : (b i : ℝ) + 1 ≤ M := by exact_mod_cast hlt i
      exact this
    have hab : ∀ i, 0 < (gridBox M b).a i ∧ (gridBox M b).a i ≤ (gridBox M b).b i := fun i =>
      ⟨ha i, by simp only [gridBox]; exact div_le_div_of_nonneg_right (by linarith) hM'.le⟩
    have T := tendsto_resW (gridBox M b) hb1 hab
    have hev := (tendsto_order.1 T).2 _ (lt_add_of_pos_right _ hκ)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    exact ⟨N₀, fun N hN => (hN₀ N hN).le⟩
  -- eventual facts in N
  have hμξ : 0 < μ / 4 - ξ := by linarith
  have h4 : ∀ᶠ N : ℕ in atTop, 1 < N ∧ 2 ≤ (N : ℝ) ^ τ ∧ Real.log 2 / Real.log N ≤ μ / 2 ∧
      2 ≤ (N : ℝ) ^ (μ / 4 - ξ) ∧ 2 ≤ (N : ℝ) ^ (μ / 4) :=
    (eventually_gt_atTop 1).and ((eventually_two_le_rpow hτ).and ((eventually_log_ratio hμ).and
      ((eventually_two_le_rpow hμξ).and (eventually_two_le_rpow (by linarith)))))
  obtain ⟨N4, hN4⟩ := Filter.eventually_atTop.mp h4
  choose! NG hNG using hgood
  choose! NB hNB using hbadE
  choose! NX hNX using hXev
  set Lmax : ℕ := (G ∪ Bd).card * ((n + 1) * n ^ n)
  refine ⟨((Lmax : ℕ) : ℝ) * ((r + n).factorial : ℕ) + ((r + n : ℕ) : ℝ) + (Lmax : ℕ) + 1,
    max (max (G.sup NG) (Bd.sup NB)) (max ((G ∪ Bd).sup NX) N4), fun N hN hEven => ?_⟩
  have hNG' : ∀ b ∈ G, NG b ≤ N := fun b hb =>
    (Finset.le_sup hb).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hNB' : ∀ b ∈ Bd, NB b ≤ N := fun b hb =>
    (Finset.le_sup hb).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hNX' : ∀ b ∈ G ∪ Bd, NX b ≤ N := fun b hb =>
    (Finset.le_sup hb).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  obtain ⟨hN1, hτN, hlogN, hξN, hεN⟩ :=
    hN4 N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hok := fun b (hb : b ∈ G) =>
    good_box_ok (k := k) (N := N) hreg hc hparam hKD hM hb hq hm₀ hn hμ hμh hqμ hm₀μ hMμ hτ hτμ
      hδ.le hN1 hτN hlogN (hlegG b hb)
  have hbok := fun b (hb : b ∈ Bd) =>
    bad_box_ok (k := k) (N := N) hreg hc hM (xbad_mem hb) (hlegB b hb).2 hq hm₀ hn hμ hμh hqμ
      hm₀μ hMμ hτ hτμ hδ.le hN1 hτN hlogN (hlegB b hb).1
  have hmemBd : ∀ b ∈ G ∪ Bd, b ∉ G → b ∈ Bd := fun b hb hbG =>
    (Finset.mem_union.mp hb).resolve_left hbG
  set Zf : (Fin r → ℕ) → ℝ := fun b => if b ∈ G then m.z (tbase M b) - 3 * μ else ξ with hZf
  set capf : (Fin r → ℕ) → ℝ := fun b => if b ∈ G then capN N (m.T (tbase M b) - ∑ i, (gridBox M b).b i - 3 * μ) else capN N 0 with hcapf
  have hcap : ∀ b ∈ G ∪ Bd, capf b ≤ 1 := by
    intro b hb
    by_cases hbG : b ∈ G
    · simp only [capf, if_pos hbG]; exact (hok b hbG).1
    · simp only [capf, if_neg hbG]; exact capN_zero_le_one N
  have hZ : ∀ b ∈ G ∪ Bd, ∀ i, Zf b + 1 / n ≤ (gridBox M b).a i := by
    intro b hb
    by_cases hbG : b ∈ G
    · simp only [Zf, if_pos hbG]
      obtain ⟨-, -, -, -, -, -, hZa, -, -, -⟩ :=
        good_vals hreg hc hparam hKD hM hbG hq hm₀ hn hμ hμh hqμ hm₀μ hMμ
      exact hZa
    · simp only [Zf, if_neg hbG]
      exact (bad_vals hreg hM (xbad_mem (hmemBd b hb hbG)) hq hm₀ hn hμ hμh hqμ hm₀μ hMh).1
  have hξa : ∀ b ∈ G ∪ Bd, ∀ i, ξ ≤ (gridBox M b).a i := by
    intro b hb
    by_cases hbG : b ∈ G
    · obtain ⟨-, -, -, -, -, -, -, hξa, -, -⟩ :=
        good_vals hreg hc hparam hKD hM hbG hq hm₀ hn hμ hμh hqμ hm₀μ hMμ
      exact hξa
    · exact (bad_vals hreg hM (xbad_mem (hmemBd b hb hbG)) hq hm₀ hn hμ hμh hqμ hm₀μ hMh).2.1
  have hξz : ∀ t ∈ m.D, ξ ≤ m.z t := fun t ht => by
    have := (hreg.cutoff t ht).1; linarith
  have hzZ : ∀ b ∈ G ∪ Bd, ∀ t ∈ m.D, t ∈ (gridBox M b).set → Zf b ≤ m.z t := by
    intro b hb t ht htb
    by_cases hbG : b ∈ G
    · simp only [Zf, if_pos hbG]
      have := (hunif b hbG t htb).1
      rw [abs_le] at this; linarith
    · simp only [Zf, if_neg hbG]; exact hξz t ht
  have hcover := gridCover_proved r m.D K M hM fun t ht i =>
    ⟨hh.trans_le ((hreg.mem t ht).2 i).1, ((hreg.mem t ht).2 i).2⟩
  have hL : (famPieces N ξ (flLevel N (μ / 4)) (G ∪ Bd) (gridBox M) n
      (fun b => SpG n m₀ (Zf b) (capf b)) (fun b => SmG n m₀ (Zf b) (capf b))).length ≤ Lmax :=
    length_famPieces_le N ξ _ (G ∪ Bd) (gridBox M) n _ _ (n ^ n) fun b _ j hj =>
      ⟨card_SpG_le n m₀ _ _ hj hn0, card_SmG_le n m₀ _ _ hj hn0⟩
  have hpieces : ∀ p ∈ famPieces N ξ (flLevel N (μ / 4)) (G ∪ Bd) (gridBox M) n
      (fun b => SpG n m₀ (Zf b) (capf b)) (fun b => SmG n m₀ (Zf b) (capf b)),
      (∀ i, ξ ≤ p.B.a i) ∧ ∑ i, p.B.b i + μ / 4 ≤ 3 / 5 ∧
        (Factorable δ ((p.toPiece N (μ / 4)).exps N) ∨
          (k = 1 ∧ ∑ i, p.B.b i + μ / 4 ≤ 1 / 2 - δ)) := by
    intro p hp
    obtain ⟨b, hb, j, -, B, hB, rfl⟩ := mem_famPieces hp
    have hB2 : B ∈ SpG n m₀ (Zf b) (capf b) j ∨ B ∈ SmG n m₀ (Zf b) (capf b) j := by
      rcases hB with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h
    refine ⟨append_a_ge hn0 hB2 (hξa b hb), ?_⟩
    have hB' : B ∈ SpG n m₀ (Zf b) (capf b) j ∪ SmG n m₀ (Zf b) (capf b) j := by
      rcases hB2 with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    by_cases hbG : b ∈ G
    · simp only [Zf, capf, if_pos hbG] at hB'
      exact (hok b hbG).2.1 j B hB' _ _
    · simp only [Zf, capf, if_neg hbG] at hB'
      exact ((hbok b (hmemBd b hb hbG)).1 j B hB' _ _)
  have hdens : ∑ b ∈ G ∪ Bd, meanDensity ⌊(N : ℝ) ^ (3 / 5 : ℝ)⌋₊
      (markBoxRho N ξ (flLevel N (μ / 4)) (μ / 4) (gridBox M b) n
        (SpG n m₀ (Zf b) (capf b)) (SmG n m₀ (Zf b) (capf b))) ≤
      (markedDensity F m.D m.z m.T + η) * singularFactor N / Real.log N := by
    refine upper_dens_fixedN hFf hreg hc hparam hKD hKc hq hm₀ hn hM hμ hθ hθ2 hρ hη₂ hη₁ hκ hμh
      hqμ hm₀μ hMμ hδ₁ hBV hunif hE hβ hΦmax hS₂ hbad hN1
      (fun b => meanDensity ⌊(N : ℝ) ^ (3 / 5 : ℝ)⌋₊
        (markBoxRho N ξ (flLevel N (μ / 4)) (μ / 4) (gridBox M b) n
          (SpG n m₀ (Zf b) (capf b)) (SmG n m₀ (Zf b) (capf b))))
      (fun b => resW N (goldbachNu : ℕ → ℝ) (gridBox M b))
      (fun b hb => hNX b hb N (hNX' b hb)) (fun b hb => ?_) (fun b hb => ?_)
    · have hbG : b ∈ G := hb
      simp only [Zf, capf, if_pos hbG]
      obtain ⟨-, -, -, -, -, -, hZa, -, -, -⟩ :=
        good_vals hreg hc hparam hKD hM hb hq hm₀ hn hμ hμh hqμ hm₀μ hMμ
      exact hNG b hb N (hNG' b hb) hEven _ (hok b hb).2.2 fun j _ B hB τ hτ =>
        append_inj hN1 hn0 (S := m.D) (fun t ht => (hreg.mem t ht).1)
          ((good_geom hM hb).2.1.trans hKD) hZa hB hτ
    · have hbG : b ∉ G := Finset.disjoint_right.mp
        (Finset.disjoint_right.mpr fun b hb => (Finset.mem_filter.mp hb).2.2) hb
      have hbB : b ∈ Bd := hb
      simp only [Zf, capf, if_neg hbG]
      exact hNB b hbB N (hNB' b hbB) hEven _ (hbok b hbB).2
  obtain ⟨S, hS⟩ := upper_data_of (k := k) (M := M) (m := m) (F := F) (η := η) hN1 hEven hn0 hm₀
    hξ1 (ε := μ / 4) (δ := δ) (ε₀ := μ / 4) (by positivity) le_rfl (one_lt_flLevel hεN)
    (flP_lt_flLevel hN1 (two_rpow_le hN1 hξN)) (fun e he => flLevel_le hN1 he) (G ∪ Bd) Zf capf
    hcap hZ hξa hcover hzZ hξz hdens (r + n) le_rfl Lmax hL hpieces
  exact ⟨S, hS⟩

-- PLACEHOLDER_U2

end Goldbach1745928.V7.Transfer
