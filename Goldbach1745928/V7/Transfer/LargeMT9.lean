import Goldbach1745928.V7.Transfer.LargeMT8

/-!
# V7 §3.8: `medium_term` from `medium_cell`

`MediumCellStmt B δ ε₀ M A` is the conclusion of `medium_cell` (LargeCoreStmt);
`medium_term_of_cell` proves the conclusion of `medium_term` from it at all accuracies.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Filter

/-- The statement of `medium_cell` (after its hypotheses). -/
def MediumCellStmt (B δ ε₀ M A : ℝ) : Prop :=
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (Q : ℕ) (P : Piece),
      (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) → (P.cells.length : ℝ) ≤ M → |P.coef| ≤ M →
      P.Legal δ ε₀ N Q → ∀ (f : SlotKind × ℕ) (Y lo hi : ℕ), IsMed N δ f →
      ∀ β : ArithmeticFunction ℝ, (∀ m, |β m| ≤ 1) →
      (∀ a m, cutAF lo hi (facAF (Lichtman.z0 N) Y f) a ≠ 0 → β m ≠ 0 →
        (N : ℝ) / Real.log N ^ B ≤ (a * m : ℕ) ∧ a * m < N) →
      |wErr N Q (P.coeff N) (cutAF lo hi (facAF (Lichtman.z0 N) Y f) * β)| ≤
        (N : ℝ) / Real.log N ^ A

/-- Eventually `max 2 K ≤ log N` and `(log N)^X ≤ N^{3δ}`. -/
theorem mt_eventually (K : ℝ) (X : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, max 2 K ≤ Real.log N ∧ Real.log N ^ X ≤ (N : ℝ) ^ (3 * δ) := by
  have h1 : ∀ᶠ N : ℕ in atTop, max 2 K ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have h2 : ∀ᶠ N : ℕ in atTop, ‖Real.log N ^ (X : ℝ)‖ ≤ 1 * ‖(N : ℝ) ^ (3 * δ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop (X : ℝ) (by positivity : 0 < 3 * δ)).bound one_pos)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h1.and h2)
  refine ⟨N₀, fun N hN => ⟨(hN₀ N hN).1, ?_⟩⟩
  have := (hN₀ N hN).2
  rw [one_mul, Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at this
  exact (le_abs_self _).trans this

/-- The final accuracy conversion. -/
theorem mt_final {K ℓ N A : ℝ} (hℓ1 : 1 ≤ ℓ) (hKℓ : K ≤ ℓ) (hN : 0 ≤ N) :
    K * N / ℓ ^ (⌈A⌉₊ + 1) ≤ N / ℓ ^ A := by
  have hℓ0 : 0 < ℓ := by linarith
  rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hℓ0 A)]
  have h1 : ℓ ^ A ≤ ℓ ^ (⌈A⌉₊ : ℕ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hℓ1 (Nat.le_ceil A)
  have h2 : K * ℓ ^ A ≤ ℓ ^ (⌈A⌉₊ + 1) := by
    rw [pow_succ']
    exact mul_le_mul hKℓ h1 (Real.rpow_nonneg hℓ0.le _) hℓ0.le
  calc K * N * ℓ ^ A = N * (K * ℓ ^ A) := by ring
    _ ≤ N * ℓ ^ (⌈A⌉₊ + 1) := mul_le_mul_of_nonneg_left h2 hN

/-- **`medium_term` from `medium_cell`.** -/
theorem medium_term_of_cell {B δ ε₀ M A : ℝ} (hδ : 0 < δ)
    (hcell : ∀ A' : ℝ, MediumCellStmt B δ ε₀ M A') :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (Q : ℕ) (P : Piece),
      (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) → (P.cells.length : ℝ) ≤ M → |P.coef| ≤ M →
      P.Legal δ ε₀ N Q → ∀ (f : SlotKind × ℕ) (l : List (SlotKind × ℕ)) (Y lo t lo₂ t₂ : ℕ)
      (G : ArithmeticFunction ℝ), IsMed N δ f → l.length ≤ 5 →
      (∀ m, |G m| ≤ Real.log N ^ 6 * (fouvryTau 6 m : ℝ)) →
      (∀ m, G m ≠ 0 → lo₂ ≤ m ∧ m < t₂) →
      (N : ℝ) ^ (1 / 3 + δ / 8) < lo → lo ≤ t → t ≤ 2 * lo + 1 → 1 ≤ lo₂ →
      (N : ℝ) / Real.log N ^ B ≤ (lo : ℝ) * lo₂ → (t - 1) * (t₂ - 1) < N →
      |wErr N Q (P.coeff N)
          (cutAF lo t (facAF (Lichtman.z0 N) Y f * prodFac (Lichtman.z0 N) Y l) * G)| ≤
        (N : ℝ) / Real.log N ^ A := by
  set Cc : ℝ := |M| * ((⌊M⌋₊).factorial : ℝ)
  set a := ⌈A⌉₊ + 1
  set X := mtE + 2 * (a + 12)
  set A' := 11 + (11 + (mtE + 2 * (X + a + 12))) + X + a
  obtain ⟨N₁, hN₁⟩ := hcell (A' : ℝ)
  obtain ⟨N₂, hN₂⟩ := mt_eventually (mtK Cc) X hδ
  refine ⟨max N₁ N₂, fun N hN hEv Q P hQ hlen hcoef hP f l Y lo t lo₂ t₂ G hmed hl hG hGs
    hlo hlot _ hlo₂ hB hNt => ?_⟩
  obtain ⟨hℓK, hℓX⟩ := hN₂ N (le_of_max_le_right hN)
  have hℓ2 : 2 ≤ Real.log N := le_of_max_le_left hℓK
  obtain ⟨hN3, -, -⟩ := mt_log_facts hℓ2
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hQN : Q ≤ N := by
    have : (N : ℝ) ^ (3 / 5 : ℝ) ≤ N := by
      calc (N : ℝ) ^ (3 / 5 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = N := Real.rpow_one _
    exact_mod_cast hQ.trans this
  have hc : ∀ d, |P.coeff N d| ≤ Cc := fun d =>
    (Piece.coeff_abs_le hP d).trans (mul_le_mul (hcoef.trans (le_abs_self M))
      (by exact_mod_cast Nat.factorial_le (Nat.le_floor hlen)) (by positivity) (abs_nonneg _))
  have hδN : (1 : ℝ) ≤ (N : ℝ) ^ (3 * δ) := Real.one_le_rpow hN1 (by positivity)
  have hr : 1 ≤ f.2 := by
    by_contra h0
    have : f.2 = 0 := by omega
    have := hmed.1; rw [‹f.2 = 0›] at this; norm_num at this; linarith
  have h2u : 2 * (2 ^ f.2 / 2) = 2 ^ f.2 := Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
  have huX : Real.log N ^ X ≤ ((2 ^ f.2 / 2 : ℕ) : ℝ) := by
    have e : ((2 ^ f.2 / 2 : ℕ) : ℝ) = (2 : ℝ) ^ f.2 / 2 := by
      have : ((2 * (2 ^ f.2 / 2) : ℕ) : ℝ) = ((2 ^ f.2 : ℕ) : ℝ) := by rw [h2u]
      push_cast at this; linarith
    rw [e]; exact hℓX.trans hmed.1
  have hlo2 : 2 ≤ lo := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 + δ / 8) := Real.one_le_rpow hN1 (by positivity)
    have : (1 : ℝ) < lo := h1.trans_lt hlo
    exact_mod_cast this
  have hcore := mt_core (c := P.coeff N) hℓ2 hQN hc (Lichtman.z0 N) Y f hl hG hGs hNt
    (by omega) hlo₂ a hr huX (lo := lo) (fun lo' hi' β h1 h2 => by
      have := hN₁ N (le_of_max_le_left hN) hEv Q P hQ hlen hcoef hP f Y lo' hi' hmed β h1
        (fun a' m ha hm => by
          obtain ⟨g1, g2⟩ := h2 a' m ha hm
          refine ⟨hB.trans ?_, g2⟩
          exact_mod_cast g1)
      rwa [Real.rpow_natCast] at this)
  refine hcore.trans (mt_final (by linarith) (le_of_max_le_right hℓK) (Nat.cast_nonneg _))

end Goldbach1745928.V7.Transfer
