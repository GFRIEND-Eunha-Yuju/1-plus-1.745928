import Goldbach1745928.V7.Transfer.UpperBoxDens
import Goldbach1745928.V7.Transfer.UpperBoxArith
import Goldbach1745928.V7.Transfer.UpperRI
import Goldbach1745928.V7.Transfer.UpperLevel
import Goldbach1745928.V7.Transfer.UpperBdProof
import Goldbach1745928.V7.Transfer.LowerFLMertens
import Goldbach1745928.V7.Transfer.LowerFLProof

/-!
# Upper certificate (A): eventual density bound for one good mark box

`good_box_eventually`: for fixed `(Z, cap)` with `1 < cap/Z ≤ s₁`, `cap < 1`, eventually in
even `N`, with `A_N = (4/nc) C(N)/log N` and the integer level `capN N cap`,
`meanDensity(markBoxRho) ≤ rc(Bm)·A_N·((jrF(cap/Z)+ρ)(1+θ)/Z + (1+θ)²β/ξ + θ(1+θ)²Z/((1-θ)ξ²))`.
-/

open Filter Finset
open scoped Topology Classical

namespace Goldbach1745928.V7.Transfer

open AnalyticNumberTheory.Sieve Goldbach1745928.Projection
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

/-- The boundary budget of `BdSmall`. -/
noncomputable def bdBudget (n m₀ : ℕ) (η₂ : ℝ) : ℝ :=
  ∑ j ∈ (range (n + 1)).filter (fun j => (j + 1) * m₀ < n),
    ((2 * j ^ 2 + 4 * j) * n ^ (j - 1) : ℕ) * ((1 / (m₀ : ℝ)) ^ j + η₂)

theorem good_box_eventually {r n m₀ : ℕ} (hn : 0 < n) (hm₀ : 1 ≤ m₀) {ε θ ρ s₁ η₂ : ℝ}
    (hξε : 4 * ((m₀ : ℝ) / n) ≤ ε) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hκ : Real.exp 2 * Real.exp (-(ε / (2 * ((m₀ : ℝ) / n)))) ≤ θ / (4 * Sieve.normConst))
    (hρ : 0 < ρ) (hη₂ : 0 < η₂) {Z cap : ℝ} (hZ1 : Z ≤ 1) (hξZ : (m₀ : ℝ) / n ≤ Z)
    (hs1 : 1 < cap / Z) (hs2 : cap / Z ≤ s₁) (hcap1 : cap < 1) (Bm : EBox r)
    (hZa : ∀ i, Z + 1 / n ≤ Bm.a i) (hξa : ∀ i, (m₀ : ℝ) / n ≤ Bm.a i) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ _hEven : Even N, ∀ Q : ℕ,
      (∀ j, ∀ B ∈ SpG n m₀ Z (capN N cap) j, ∀ ℓ ∈ cellTuples N ((Bm.append B).cells N),
        ∀ e < flLevel N ε, (∏ v, ℓ v) * e ≤ Q) →
      (∀ j, ¬ Even j → ∀ B ∈ SmG n m₀ Z (capN N cap) j, ∀ τ ∈ (Bm.append B).tuples N,
        Function.Injective τ) →
      meanDensity Q (markBoxRho N ((m₀ : ℝ) / n) (flLevel N ε) ε Bm n
          (SpG n m₀ Z (capN N cap)) (SmG n m₀ Z (capN N cap))) ≤
        resW N (goldbachNu : ℕ → ℝ) Bm * (4 / Sieve.normConst * singularFactor N / Real.log N) *
          ((jr1965F (cap / Z) + ρ) * (1 + θ) / Z + (1 + θ) ^ 2 * bdBudget n m₀ η₂ / ((m₀ : ℝ) / n) +
            θ * (1 + θ) ^ 2 * Z / ((1 - θ) * ((m₀ : ℝ) / n) ^ 2)) := by
  set ξ : ℝ := (m₀ : ℝ) / n
  have hξ : 0 < ξ := by positivity
  have hZ0 : 0 < Z := hξ.trans_le hξZ
  have hnc := Sieve.normConst_pos
  obtain ⟨N₁, hN₁⟩ := resid_mass_upper (m₀ := m₀) hn (h₀ := Z) (s₁ := s₁) hZ0 hρ hθ hθ1.le
  obtain ⟨N₂, hN₂⟩ := fl_V_bounds hξ hξε hθ hθ1 hκ
  obtain ⟨N₃, hN₃⟩ := sieveProduct_S1_upper hξ hθ hθ1.le
  obtain ⟨N₄, hN₄⟩ := FLMertens.sieveProduct_S1_lower hZ0 hθ hθ1
  obtain ⟨N₅, hN₅⟩ := bdSmall_proved n m₀ hn hm₀ η₂ hη₂
  have hlogN : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgap : 0 < 1 - cap := by linarith
  obtain ⟨N₆, hN₆⟩ := eventually_atTop.mp
    ((hlogN.eventually_ge_atTop (Real.log 2 / (1 - cap) + 1)).and (eventually_ge_atTop 2))
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ N₆), fun N hN hEven Q hQ hinj => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hN
  obtain ⟨hlog, hN2⟩ := hN₆ N h6
  have hN1 : 1 < N := by omega
  have hN1' : (1 : ℝ) < N := by exact_mod_cast hN1
  have hl : 0 < Real.log N := Real.log_pos hN1'
  have hcap0 : 0 ≤ cap := by have := (lt_div_iff₀ hZ0).mp hs1; linarith
  have hcN1 : capN N cap ≤ 1 := by
    have := capN_le hN1 hcap0
    have h2 : Real.log 2 / Real.log N ≤ 1 - cap := by
      rw [div_le_iff₀ hl]
      have := (div_le_iff₀ hgap).mp (show Real.log 2 / (1 - cap) ≤ Real.log N by linarith)
      linarith
    linarith
  set A := 4 / Sieve.normConst * singularFactor N / Real.log N
  have hC := singularFactor_pos' N
  have hA : 0 < A := by positivity
  obtain ⟨hMU, hML⟩ := hN₂ N h2 hEven
  have hden := markBox_density (eps := ε) hN1 hn hm₀ (Bm := Bm) hcN1 hZa hξa hθ.le
    (Vw_nonneg N hEven ξ) hMU hML hQ hinj
  rw [rpow_capN hN1] at hden
  have hadm := hN₁ N h1 hEven Z cap le_rfl hZ1 hξZ hs1 hs2
  have hVb : Vw N hEven ξ ≤ (1 + θ) * A / ξ := by
    have := hN₃ N h3 hEven 0 ξ le_rfl
    rw [two_exp_neg_gamma] at this
    rw [show (1 + θ) * A / ξ = 4 / Sieve.normConst * (1 + θ) * singularFactor N / (ξ * Real.log N)
      by simp only [A]; field_simp, le_div_iff₀ (by positivity)]
    exact this
  have hVZ : (1 - θ) * A / Z ≤ Vw N hEven Z := by
    have := hN₄ N h4 hEven 0
    rw [two_exp_neg_gamma] at this
    rw [show (1 - θ) * A / Z = 4 / Sieve.normConst * (1 - θ) * singularFactor N / (Z * Real.log N)
      by simp only [A]; field_simp, div_le_iff₀ (by positivity)]
    exact this
  have hVZ0 : 0 < Vw N hEven Z := lt_of_lt_of_le (by
    have : 0 < 1 - θ := by linarith
    positivity) hVZ
  have hP := V_prod_le hN1 hEven hn hZ1 hξZ
  have hBd := hN₅ N h5 Z (capN N cap) hcN1
  refine good_box_arith (resW_nonneg Bm) (Vw_nonneg N hEven ξ) hVZ0 hA hθ.le hθ1 hξ hZ0
    (bdMass_nonneg N n m₀ Z (capN N cap))
    (List.prod_nonneg fun x hx => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
      linarith [(goldbachNu_bounds p).1])
    ?_ hVb hVZ hP hBd hden
  have e : (jr1965F (cap / Z) + ρ) * ((1 + θ) * A / Z) =
      (jr1965F (cap / Z) + ρ) * (4 / Sieve.normConst * (1 + θ) * singularFactor N /
        (Z * Real.log N)) := by
    simp only [A]; field_simp
  rw [e]
  exact hadm

end Goldbach1745928.V7.Transfer
