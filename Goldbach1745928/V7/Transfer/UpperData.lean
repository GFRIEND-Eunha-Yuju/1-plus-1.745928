import Goldbach1745928.V7.Transfer.UpperPieces
import Goldbach1745928.V7.Transfer.UpperPointAll
import Goldbach1745928.V7.Transfer.LowerFLSieve

/-!
# Upper certificate (A): sieve data and certificate at one `N`

`upper_data_of`: from a family `s` of mark grid boxes (mesh `1/M`) with residual data
`(Z b, cap b)`, the pointwise hypotheses of `upper_pointwise_all`, a per-family density bound
and per-piece legality, build `UpperSieveData` and a `Certificate`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem Certificate.mono_M {δ ε₀ M M' : ℝ} {k N Q : ℕ} {ρ : ℕ → ℝ}
    (h : Certificate δ ε₀ M k N Q ρ) (hM : M ≤ M') : Certificate δ ε₀ M' k N Q ρ := by
  obtain ⟨hl, ⟨ρbv, ps, h1, h2, h3, h4, h5⟩, hs⟩ := h
  exact ⟨hl, ⟨ρbv, ps, h1, fun d => (h2 d).trans hM, h3, h4.trans hM,
    fun P hP => ⟨(h5 P hP).1.trans hM, (h5 P hP).2.1.trans hM, (h5 P hP).2.2⟩⟩, hs⟩

theorem meanDensity_finset_sum {ι : Type*} (Q : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    meanDensity Q (fun d => ∑ b ∈ s, f b d) = ∑ b ∈ s, meanDensity Q (f b) := by
  unfold meanDensity
  simp_rw [Finset.sum_div]
  exact Finset.sum_comm

/-- **Upper sieve data and certificate at one `N`.** -/
theorem upper_data_of {r k N n m₀ M : ℕ} {m : MarkedTerm r} {F : ℝ → ℝ} {η : ℝ} (hN : 1 < N)
    (hEven : Even N) (hn : 0 < n) (hm₀ : 1 ≤ m₀) (hξ1 : (m₀ : ℝ) / n ≤ 1) {ε δ ε₀ : ℝ}
    (hε : 0 < ε) (hεε : ε ≤ ε₀) {Dfl : ℕ} (hD1 : 1 < Dfl)
    (hD : ∀ p ∈ (flP N ((m₀ : ℝ) / n)).primeFactors, p < Dfl)
    (hDε : ∀ e : ℕ, e < Dfl → (e : ℝ) ≤ (N : ℝ) ^ ε) (s : Finset (Fin r → ℕ))
    (Z cap : (Fin r → ℕ) → ℝ) (hcap : ∀ b ∈ s, cap b ≤ 1)
    (hZ : ∀ b ∈ s, ∀ i, Z b + 1 / n ≤ (gridBox M b).a i)
    (hξa : ∀ b ∈ s, ∀ i, (m₀ : ℝ) / n ≤ (gridBox M b).a i)
    (hcover : ∀ t ∈ m.D, ∃ b ∈ s, t ∈ (gridBox M b).set)
    (hzZ : ∀ b ∈ s, ∀ t ∈ m.D, t ∈ (gridBox M b).set → Z b ≤ m.z t)
    (hξz : ∀ t ∈ m.D, (m₀ : ℝ) / n ≤ m.z t)
    (hdens : ∑ b ∈ s, meanDensity ⌊(N : ℝ) ^ (3 / 5 : ℝ)⌋₊
        (markBoxRho N ((m₀ : ℝ) / n) Dfl ε (gridBox M b) n (SpG n m₀ (Z b) (cap b))
          (SmG n m₀ (Z b) (cap b))) ≤
      (markedDensity F m.D m.z m.T + η) * singularFactor N / Real.log N)
    (R : ℕ) (hR : r + n ≤ R) (Lmax : ℕ)
    (hL : (famPieces N ((m₀ : ℝ) / n) Dfl s (gridBox M) n (fun b => SpG n m₀ (Z b) (cap b))
      (fun b => SmG n m₀ (Z b) (cap b))).length ≤ Lmax)
    (hpieces : ∀ p ∈ famPieces N ((m₀ : ℝ) / n) Dfl s (gridBox M) n
        (fun b => SpG n m₀ (Z b) (cap b)) (fun b => SmG n m₀ (Z b) (cap b)),
      (∀ i, (m₀ : ℝ) / n ≤ p.B.a i) ∧ ∑ i, p.B.b i + ε ≤ 3 / 5 ∧
        (Factorable δ ((p.toPiece N ε).exps N) ∨ (k = 1 ∧ ∑ i, p.B.b i + ε ≤ 1 / 2 - δ))) :
    ∃ S : UpperSieveData N m F η,
      Certificate δ ε₀ ((Lmax : ℝ) * R.factorial + R + Lmax + 1) k N S.Q S.ρ := by
  set ξ : ℝ := (m₀ : ℝ) / n
  set ps := famPieces N ξ Dfl s (gridBox M) n (fun b => SpG n m₀ (Z b) (cap b))
    (fun b => SmG n m₀ (Z b) (cap b))
  set ρ : ℕ → ℝ := fun d => (ps.map fun p => (p.toPiece N ε).coeff N d).sum
  have hρ : ∀ d, ρ d = ∑ b ∈ s, markBoxRho N ξ Dfl ε (gridBox M b) n (SpG n m₀ (Z b) (cap b))
      (SmG n m₀ (Z b) (cap b)) d := fun d => sum_famPieces N ξ Dfl ε s (gridBox M) n _ _ d
  have hcert := cert_of_pieces (k := k) (ξ := ξ) (δ := δ) hN hε hεε hDε ps R
    (fun p hp => by
      obtain ⟨b, -, j, -, B, -, rfl⟩ := mem_famPieces hp
      split_ifs
      · exact goodSmall_flSmallU N ξ Dfl
      · exact goodSmall_flSmall N ξ Dfl)
    (fun p hp => by
      obtain ⟨b, -, j, -, B, -, rfl⟩ := mem_famPieces hp
      split_ifs <;> simp)
    (fun p hp => by
      obtain ⟨b, -, j, hj, B, -, rfl⟩ := mem_famPieces hp
      show r + j ≤ R; omega)
    (fun p hp => (hpieces p hp).1) (fun p hp => (hpieces p hp).2.1)
    (fun p hp => (hpieces p hp).2.2)
  refine ⟨⟨⌊(N : ℝ) ^ (3 / 5 : ℝ)⌋₊, ρ, fun x hx1 _ => ?_, ?_⟩, hcert.mono_M ?_⟩
  · rw [show ρ = fun d => ∑ b ∈ s, markBoxRho N ξ Dfl ε (gridBox M b) n
        (SpG n m₀ (Z b) (cap b)) (SmG n m₀ (Z b) (cap b)) d from funext hρ]
    refine (upper_pointwise_all hN hEven hn hm₀ hξ1 hD1 hD ε s (gridBox M) Z cap hcap hZ hξa
      hcover hzZ hξz (by omega)).trans (le_of_eq ?_)
    unfold divSum
    exact Finset.sum_comm.symm
  · show meanDensity _ ρ ≤ _
    rw [show ρ = fun d => ∑ b ∈ s, markBoxRho N ξ Dfl ε (gridBox M b) n
        (SpG n m₀ (Z b) (cap b)) (SmG n m₀ (Z b) (cap b)) d from funext hρ,
      meanDensity_finset_sum]
    exact hdens
  · have : (ps.length : ℝ) ≤ Lmax := by exact_mod_cast hL
    have hf : (0 : ℝ) ≤ R.factorial := by positivity
    nlinarith

end Goldbach1745928.V7.Transfer
