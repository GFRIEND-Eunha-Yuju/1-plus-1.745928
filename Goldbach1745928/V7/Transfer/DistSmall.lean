import Goldbach1745928.V7.Transfer.DistSmallExpand

/-!
# V7 §3.6: boxes with a small slot — Lichtman Proposition 5.2

If some box slot has `hi_i ≤ 2N^{1/3+δ/8} + 1` (always true for rank `≥ 3`), take
`α = 1_{primes in slot i}`, `β = #` of the other slots' tuples with a given product,
`a = N`, and the three modulus groups from `Factorable δ (P.exps N)` at the first scale
`u = log P_i / log N ∈ [κ, 1/3+δ/8]`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.V7.Lichtman Filter

theorem trueDisc_smallSlot (h52 : Lichtman.LichtmanProp52) {κ B δ ε₀ M A : ℝ} {k : ℕ}
    (hκ : 0 < κ) (hB : 0 < B) (hδ : 0 < δ) (hδmax : δ ≤ deltaMax κ) (_hε₀ : 0 < ε₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (Q : ℕ) (P : Piece),
      (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) → (P.cells.length : ℝ) ≤ M → |P.coef| ≤ M →
      P.Legal δ ε₀ N Q → ∀ b : Box k, b.Admissible κ B N →
        (∃ i, (b.hi i : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 3 + δ / 8) + 1) →
        |trueDisc N Q b (P.coeff N)| ≤ (N : ℝ) / Real.log N ^ A := by
  obtain ⟨ε₁, hε₁, H⟩ := h52
  have hδκ : δ ≤ κ / 4 := hδmax.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 / 1000 := hδmax.trans (min_le_right _ _)
  set ε : ℝ := min (δ / 100) (ε₁ / 2) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεδ : ε ≤ δ / 100 := min_le_left _ _
  have hεε : ε < ε₁ := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨K, hK⟩ := slotAlpha_SW
  set A' : ℝ := |A| + 5 with hA'
  have hA'0 : 0 < A' := by positivity
  obtain ⟨C, X₀, hC⟩ := H ε hε hεε 1 le_rfl 1 K A' hA'0
  have hH : Prop52Spec ε A' C X₀ K := fun x hx => hC x hx
  set G : ℝ := ((⌊M⌋₊).factorial : ℝ) with hG
  set K₀ : ℝ := 81 * |M| * G ^ 3 * ((11).factorial : ℝ) * (|C| * 2 ^ A') with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_small_facts hκ hB hδ hδκ hδ1 hε hεδ X₀ K₀)
  refine ⟨N₀, fun N hN _ Q P hQ hl hc hP b hb ⟨i, hi⟩ => ?_⟩
  obtain ⟨h2N, hKlog, hlog2, f3δ, f13, fLBN, fLB, fX, fz⟩ := hN₀ N hN
  obtain ⟨hk1, hk11, Pv, hPv, hprod, hlt⟩ := hb
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogpos : 0 < Real.log N := Real.log_pos hN1
  by_cases hs : (b.slot i).Nonempty
  swap
  · have hemp : b.slot i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have : trueDisc N Q b (P.coeff N) = 0 := by
      unfold trueDisc
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [boxTerm_eq b hlt d, Box.sum_split b i, hemp, Finset.sum_empty, mul_zero]
    rw [this, abs_zero]; positivity
  obtain ⟨n₀, hn₀⟩ := hs
  have hn₀s : b.lo i ≤ n₀ ∧ n₀ < b.hi i ∧ n₀.Prime := by
    simpa [Box.slot, Finset.mem_filter, Finset.mem_Ico, and_assoc] using hn₀
  have hlo : (N : ℝ) ^ κ ≤ b.lo i := (hPv i).1.trans (hPv i).2.1
  have h3δ0 : 0 ≤ (N : ℝ) ^ (3 * δ) := by positivity
  have hlo2 : 2 ≤ b.lo i := by
    have : (2 : ℝ) ≤ b.lo i := by linarith
    exact_mod_cast this
  have hU3 : (N : ℝ) ^ (3 * δ) ≤ (b.lo i : ℝ) - 1 / 2 := by linarith
  have hhi' : (b.hi i : ℝ) ≤ (N : ℝ) ^ (1 / 3 + δ / 4) := hi.trans f13
  set U : ℝ := (b.lo i : ℝ) - 1 / 2 with hU
  have hUpos : 0 < U := lt_of_lt_of_le (by positivity) hU3
  have hUhi : U ≤ (N : ℝ) ^ (1 / 3 + δ / 4) := by
    have : (b.lo i : ℝ) < b.hi i := by exact_mod_cast hn₀s.1.trans_lt hn₀s.2.1
    linarith
  have hu1 : 3 * δ ≤ Real.log U / Real.log N := by
    rw [le_div_iff₀ hlogpos, ← Real.log_rpow hN0]
    exact Real.log_le_log (by positivity) hU3
  have hu2 : Real.log U / Real.log N ≤ 1 / 3 + δ / 4 := by
    rw [div_le_iff₀ hlogpos, ← Real.log_rpow hN0]
    exact Real.log_le_log hUpos hUhi
  obtain ⟨la, lb, lc, hperm, hfb, hcoeff⟩ := P.regroup hP hu1 hu2
  -- supports of the three groups lie in `[1, N]`
  have hsum0 : ∀ l : List (Option Cell), 0 ≤ (l.map (itemExp N P)).sum := fun l =>
    List.sum_nonneg fun e he => by
      obtain ⟨o, _, rfl⟩ := List.mem_map.mp he
      exact itemExp_nonneg N hP.eps_pos o
  have hfa := hfb.first
  have hfs := hfb.second
  have hsa : (la.map (itemExp N P)).sum ≤ 1 := by linarith
  have hsb : (lb.map (itemExp N P)).sum ≤ 1 := by linarith [hsum0 lc]
  have hsc : (lc.map (itemExp N P)).sum ≤ 1 := by linarith [hsum0 lb]
  have hgN : ∀ l : List (Option Cell), (l.map (itemExp N P)).sum ≤ 1 →
      ∀ q, grp N P l q ≠ 0 → 1 ≤ q ∧ q ≤ N := by
    intro l hl1 q hq
    obtain ⟨h1, h2, _⟩ := grp_supp h2N hP l hq
    refine ⟨h1, ?_⟩
    have : (q : ℝ) ≤ N := h2.trans
      ((Real.rpow_le_rpow_of_exponent_le hN1.le hl1).trans (by rw [Real.rpow_one]))
    exact_mod_cast this
  set L := Nat.log 2 N + 1 with hL
  have hNL : N ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by norm_num) N).le
  have hQN : Q ≤ (2 ^ L) ^ 3 := by
    have : (Q : ℝ) ≤ N := hQ.trans
      ((Real.rpow_le_rpow_of_exponent_le hN1.le (show (3 / 5 : ℝ) ≤ 1 by norm_num)).trans
        (by rw [Real.rpow_one]))
    have hQN' : Q ≤ N := by exact_mod_cast this
    exact hQN'.trans (hNL.trans (Nat.le_self_pow (by norm_num) _))
  rw [trueDisc_expand b i hlt hn₀ hcoeff hP.supp hNL hQN (hgN la hsa) (hgN lb hsb)
    (hgN lc hsc), abs_mul]
  have hpiece := fun r₁ r₂ r₃ r₄ => dpiece_le (by linarith : 0 < δ) (by linarith) hε hεδ hA'0
    hK hH h2N fLB fLBN fX fz b i Pv hPv hprod hlt hhi' hlo2 hU3 hn₀ hP hperm hfb r₁ r₂ r₃ r₄
  have hsum := abs_sum4_le (s := range (L + 1)) (fun a b' c d => hpiece a b' c d)
  rw [Finset.card_range] at hsum
  -- constants
  have hGle : (P.cells.length.factorial : ℝ) ≤ G := by
    have : P.cells.length ≤ ⌊M⌋₊ := Nat.le_floor hl
    rw [hG]; exact_mod_cast Nat.factorial_le this
  have hkle : (k.factorial : ℝ) ≤ ((11).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hk11
  have hLlog : ((L + 1 : ℕ) : ℝ) ≤ 3 * Real.log N := natLog_add_two_le hlog2
  have hbase : 0 ≤ |C| * 2 ^ A' * ((N : ℝ) / Real.log N ^ A') := by positivity
  have hLlog1 : 1 ≤ Real.log N := by linarith
  calc |P.coef| * |∑ r₁ ∈ range (L + 1), ∑ r₂ ∈ range (L + 1), ∑ r₃ ∈ range (L + 1),
        ∑ r₄ ∈ range (L + 1), dpiece N b i (grp N P la) (grp N P lb) (grp N P lc) r₁ r₂ r₃ r₄|
      ≤ |M| * (((L + 1 : ℕ) : ℝ) ^ 4 * ((P.cells.length.factorial : ℝ) ^ 3 *
          (k.factorial : ℝ) * (|C| * 2 ^ A' * ((N : ℝ) / Real.log N ^ A')))) :=
        mul_le_mul (hc.trans (le_abs_self M)) hsum (abs_nonneg _) (abs_nonneg _)
    _ ≤ |M| * ((3 * Real.log N) ^ 4 * (G ^ 3 * ((11).factorial : ℝ) *
          (|C| * 2 ^ A' * ((N : ℝ) / Real.log N ^ A')))) := by
        gcongr
    _ = K₀ * Real.log N ^ 4 * ((N : ℝ) / Real.log N ^ (|A| + 5)) := by
        rw [hK₀, hA']; ring
    _ ≤ (N : ℝ) / Real.log N ^ A := final_absorb hLlog1 hN0.le hKlog hK₀0

end Goldbach1745928.V7.Transfer
