import Goldbach1745928.V7.Spectral.LargeSieveFrac
import Goldbach1745928.V7.Spectral.LargeSieveInfty

/-!
# Bilinear forms with Kloosterman sums at `∞` of `Γ₀(q)` (owner: spec1)

`|∑_{c ≤ G, q ∣ c} w_c ∑_{m,n} α_m β_n S(m,n;c)| ≤ W · Λ(N, q/G²) ‖α‖ ‖β‖`, `|w_c| ≤ W`,
`Λ = largeSieveBound` (`N + O(log)·G²/q`).  Open `S`, Cauchy–Schwarz over the pairs
`(c, x)`, use that `x ↦ x̄` permutes the units mod `c`, and `fracLargeSieve_infty`.
This is the basic estimate applied to each separated piece of the Kloosterman side.
-/

noncomputable section

open Finset AnalyticNumberTheory.LargeSieve

namespace Goldbach1745928.V7.Spectral

/-- `∑_{M<n≤M+N} α_n e(nx)`. -/
def expSum (M : ℤ) (N : ℕ) (α : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + N), charReal ((n : ℝ) * x) * α n

lemma charReal_eq_eAdd (x : ℝ) : charReal x = eAdd x := by
  unfold charReal eAdd; congr 1; ring

lemma kl_expand {c : ℕ} (M : ℤ) (N : ℕ) (α β : ℤ → ℂ) :
    ∑ m ∈ Finset.Icc (M + 1) (M + N), ∑ n ∈ Finset.Icc (M + 1) (M + N),
        α m * β n * kloosterman m n c =
      ∑ x ∈ Kl.U c, expSum M N α ((x : ℝ) / c) * expSum M N β ((invMod x c : ℝ) / c) := by
  unfold kloosterman expSum
  calc _ = ∑ m ∈ Finset.Icc (M + 1) (M + N), ∑ n ∈ Finset.Icc (M + 1) (M + N),
        ∑ x ∈ Kl.U c, α m * β n *
          eAdd (((m : ℝ) * x + (n : ℝ) * (invMod x c : ℝ)) / c) := by
        simp_rw [Finset.mul_sum]; rfl
    _ = ∑ m ∈ Finset.Icc (M + 1) (M + N), ∑ x ∈ Kl.U c,
        ∑ n ∈ Finset.Icc (M + 1) (M + N), α m * β n *
          eAdd (((m : ℝ) * x + (n : ℝ) * (invMod x c : ℝ)) / c) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      rw [charReal_eq_eAdd, charReal_eq_eAdd]
      have : eAdd (((m : ℝ) * x + (n : ℝ) * (invMod x c : ℝ)) / c) =
          eAdd ((m : ℝ) * ((x : ℝ) / c)) * eAdd ((n : ℝ) * ((invMod x c : ℝ) / c)) := by
        rw [← Kl.eAdd_add]; congr 1; ring
      rw [this]; ring

lemma invMod_mem_U {c x : ℕ} (hc : 0 < c) (hx : x ∈ Kl.U c) : invMod x c ∈ Kl.U c := by
  have : NeZero c := ⟨hc.ne'⟩
  simp only [Kl.U, Finset.mem_filter, Finset.mem_range] at hx ⊢
  refine ⟨Kl.invMod_lt c x hc, ?_⟩
  rw [← ZMod.isUnit_iff_coprime]
  exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (Kl.inv_mul c x hc hx.2))

lemma invMod_invMod {c x : ℕ} (hc : 0 < c) (hx : x ∈ Kl.U c) :
    invMod (invMod x c) c = x := by
  have : NeZero c := ⟨hc.ne'⟩
  simp only [Kl.U, Finset.mem_filter, Finset.mem_range] at hx
  unfold invMod
  rw [ZMod.natCast_zmod_val, ZMod.inv_eq_of_mul_eq_one c _ (x : ZMod c)
    (by rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one x hx.2), ZMod.val_natCast,
    Nat.mod_eq_of_lt hx.1]

lemma sum_U_invMod {c : ℕ} (hc : 0 < c) (f : ℕ → ℝ) :
    ∑ x ∈ Kl.U c, f (invMod x c) = ∑ x ∈ Kl.U c, f x :=
  Finset.sum_nbij' (fun x => invMod x c) (fun x => invMod x c)
    (fun _ hx => invMod_mem_U hc hx) (fun _ hx => invMod_mem_U hc hx)
    (fun _ hx => invMod_invMod hc hx) (fun _ hx => invMod_invMod hc hx) (fun _ _ => rfl)

lemma sum_fracPairs (q G : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ p ∈ fracPairs q G, F p.1 p.2 =
      ∑ c ∈ (Finset.Icc 1 G).filter (q ∣ ·), ∑ x ∈ Kl.U c, F c x := by
  rw [Finset.sum_finset_product (fracPairs q G) ((Finset.Icc 1 G).filter (q ∣ ·)) Kl.U]
  intro p
  rw [mem_fracPairs]
  simp only [Kl.U, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  tauto

/-- `∑_{c ≤ G, q ∣ c} ∑_{x ∈ (ℤ/c)^×} |∑ α_n e(nx/c)|² ≤ Λ ‖α‖²`. -/
lemma sum_expSum_sq_le (q G : ℕ) (hq : 1 ≤ q) (M : ℤ) (N : ℕ) (α : ℤ → ℂ) :
    ∑ c ∈ (Finset.Icc 1 G).filter (q ∣ ·), ∑ x ∈ Kl.U c, ‖expSum M N α ((x : ℝ) / c)‖ ^ 2 ≤
      largeSieveBound N ((q : ℝ) / (G : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖α n‖ ^ 2 := by
  rw [← sum_fracPairs q G (fun c x => ‖expSum M N α ((x : ℝ) / c)‖ ^ 2)]
  exact fracLargeSieve_infty q G hq M N α

/-- **Bilinear Kloosterman large sieve at `∞`.** -/
theorem bilinKl_infty (q G : ℕ) (hq : 1 ≤ q) (M : ℤ) (N : ℕ) (α β : ℤ → ℂ) (w : ℕ → ℂ)
    (W : ℝ) (hw : ∀ c, ‖w c‖ ≤ W) :
    ‖∑ c ∈ (Finset.Icc 1 G).filter (q ∣ ·), w c *
        ∑ m ∈ Finset.Icc (M + 1) (M + N), ∑ n ∈ Finset.Icc (M + 1) (M + N),
          α m * β n * kloosterman m n c‖ ≤
      W * largeSieveBound N ((q : ℝ) / (G : ℝ) ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖α n‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖β n‖ ^ 2) := by
  set C := (Finset.Icc 1 G).filter (q ∣ ·)
  set Λ := largeSieveBound N ((q : ℝ) / (G : ℝ) ^ 2)
  have hW : 0 ≤ W := (norm_nonneg _).trans (hw 0)
  have hΛ : 0 ≤ Λ := by
    rcases Nat.eq_zero_or_pos G with hG | hG
    · simp only [Λ, largeSieveBound, hG]; simp
    · exact largeSieveBound_nonneg N (by
        have : (0 : ℝ) < q := by exact_mod_cast hq
        have : (0 : ℝ) < G := by exact_mod_cast hG
        positivity)
  set A : ℕ → ℕ → ℝ := fun c x => ‖expSum M N α ((x : ℝ) / c)‖
  set B : ℕ → ℕ → ℝ := fun c x => ‖expSum M N β ((x : ℝ) / c)‖
  have step1 : ‖∑ c ∈ C, w c *
        ∑ m ∈ Finset.Icc (M + 1) (M + N), ∑ n ∈ Finset.Icc (M + 1) (M + N),
          α m * β n * kloosterman m n c‖ ≤
      W * ∑ p ∈ fracPairs q G, A p.1 p.2 * B p.1 (invMod p.2 p.1) := by
    rw [sum_fracPairs q G (fun c x => A c x * B c (invMod x c)), Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [norm_mul, kl_expand]
    refine mul_le_mul (hw c) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_))
      (norm_nonneg _) hW
    rw [norm_mul]
  have step2 := Real.sum_mul_le_sqrt_mul_sqrt (fracPairs q G) (fun p => A p.1 p.2)
    (fun p => B p.1 (invMod p.2 p.1))
  have hA : ∑ p ∈ fracPairs q G, A p.1 p.2 ^ 2 ≤
      Λ * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖α n‖ ^ 2 := by
    rw [sum_fracPairs q G (fun c x => A c x ^ 2)]; exact sum_expSum_sq_le q G hq M N α
  have hB : ∑ p ∈ fracPairs q G, B p.1 (invMod p.2 p.1) ^ 2 ≤
      Λ * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖β n‖ ^ 2 := by
    rw [sum_fracPairs q G (fun c x => B c (invMod x c) ^ 2)]
    have : ∀ c ∈ C, ∑ x ∈ Kl.U c, B c (invMod x c) ^ 2 = ∑ x ∈ Kl.U c, B c x ^ 2 := by
      intro c hc
      have hc0 : 0 < c := by
        simp only [C, Finset.mem_filter, Finset.mem_Icc] at hc; omega
      exact sum_U_invMod hc0 (fun x => B c x ^ 2)
    rw [Finset.sum_congr rfl this]; exact sum_expSum_sq_le q G hq M N β
  refine step1.trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (step2.trans ?_) hW
  have e : Λ * (Real.sqrt (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖α n‖ ^ 2) *
      Real.sqrt (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖β n‖ ^ 2)) =
      Real.sqrt (Λ * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖α n‖ ^ 2) *
        Real.sqrt (Λ * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖β n‖ ^ 2) := by
    rw [Real.sqrt_mul hΛ, Real.sqrt_mul hΛ]
    rw [show Λ = Real.sqrt Λ * Real.sqrt Λ from (Real.mul_self_sqrt hΛ).symm]
    rw [Real.sqrt_mul_self (Real.sqrt_nonneg _)]; ring
  rw [e]
  exact mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

end Goldbach1745928.V7.Spectral
