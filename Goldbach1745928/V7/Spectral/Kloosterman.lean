import Goldbach1745928.V7.Spectral.Statements
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryTauPointwise

/-!
# Spectral layer: sums of Kloosterman sums (owner: yuju)

Lichtman, arXiv:2309.08522v1, Theorem 9.4 (= Deshouillers–Iwaniec Theorem 14):
`∑_{c≤C} |∑_{m≤M} ∑_{n≤N} S(m,n;c)| ≪_ε (CMN)^ε (C² + CMN)`.

Proof (elementary).  Opening `S(m,n;c)` gives `∑_{x ∈ (ℤ/c)^×} G_M(x) G_N(x̄)` with
`G_M(x) = ∑_{m≤M} e(mx/c)`, and `|G_M(x)| ≤ min(M, c/(2a))`, `a = min(x, c-x)`.  With
`b = min(x̄, c-x̄)` one has `ab ≡ ±1 (mod c)`, so `ab ∈ {kc-1, kc+1}` with
`k = ⌊(ab+1)/c⌋ ≤ c`; given `k`, `a` is a divisor of `kc ± 1` and `x ∈ {a, c-a}`, so
at most `2(τ(kc-1) + τ(kc+1))` residues `x` have this `k`.  The `k = 0` residues
contribute `≤ MN` each, the others `≤ c²/(4ab) ≤ c/k`; the divisor bound and
`∑_{k≤c} 1/k ≤ 1 + log c` give `|∑_m∑_n S(m,n;c)| ≪_ε c^ε (MN + c)`.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

/-- Classical Kloosterman sum `S(m,n;c) = ∑_{x mod c, (x,c)=1} e((mx + n x̄)/c)`. -/
def kloosterman (m n : ℤ) (c : ℕ) : ℂ :=
  ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c),
    eAdd (((m : ℝ) * (x : ℝ) + (n : ℝ) * (invMod x c : ℝ)) / c)

namespace Kl

lemma eAdd_add (u v : ℝ) : eAdd (u + v) = eAdd u * eAdd v := by
  unfold eAdd; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eAdd_eq (u : ℝ) : eAdd u = Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * I) := by
  unfold eAdd; congr 1; push_cast; ring

lemma norm_eAdd (u : ℝ) : ‖eAdd u‖ = 1 := by
  rw [eAdd_eq]; exact Complex.norm_exp_ofReal_mul_I _

lemma eAdd_nat_mul (m : ℕ) (u : ℝ) : eAdd (m * u) = eAdd u ^ m := by
  unfold eAdd; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- `G_M(θ) = ∑_{1≤m≤M} e(mθ)`. -/
def G (M : ℕ) (θ : ℝ) : ℂ := ∑ m ∈ Icc 1 M, eAdd (m * θ)

lemma norm_G_le (M : ℕ) (θ : ℝ) : ‖G M θ‖ ≤ M := by
  unfold G
  calc ‖∑ m ∈ Icc 1 M, eAdd (m * θ)‖ ≤ ∑ m ∈ Icc 1 M, ‖eAdd (m * θ)‖ := norm_sum_le _ _
    _ = M := by simp [norm_eAdd]

lemma geom_Icc (z : ℂ) (M : ℕ) : (z - 1) * ∑ m ∈ Icc 1 M, z ^ m = z ^ (M + 1) - z := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring

lemma norm_G_le_inv (M : ℕ) (θ : ℝ) (h : eAdd θ ≠ 1) :
    ‖G M θ‖ ≤ 2 / ‖eAdd θ - 1‖ := by
  have hz : ‖eAdd θ‖ = 1 := norm_eAdd θ
  have hne : eAdd θ - 1 ≠ 0 := sub_ne_zero.mpr h
  have hpos : 0 < ‖eAdd θ - 1‖ := norm_pos_iff.mpr hne
  have hG : G M θ = ∑ m ∈ Icc 1 M, eAdd θ ^ m := by
    unfold G; exact Finset.sum_congr rfl (fun m _ => eAdd_nat_mul m θ)
  have key : ‖eAdd θ - 1‖ * ‖G M θ‖ = ‖eAdd θ ^ (M + 1) - eAdd θ‖ := by
    rw [← norm_mul, hG, geom_Icc]
  have hb : ‖eAdd θ ^ (M + 1) - eAdd θ‖ ≤ 2 := by
    calc _ ≤ ‖eAdd θ ^ (M + 1)‖ + ‖eAdd θ‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz]; norm_num
  rw [le_div_iff₀ hpos, mul_comm]; linarith

lemma norm_eAdd_sub_one (θ : ℝ) : ‖eAdd θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have : eAdd θ = Complex.exp (I * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
    rw [eAdd_eq, mul_comm]
  rw [this, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs]
  rw [show 2 * Real.pi * θ / 2 = Real.pi * θ by ring, abs_two]

/-- Jordan: for `0 < x < c`, `|sin(πx/c)| ≥ 2 min(x, c-x)/c`. -/
lemma sin_ge (x c : ℕ) (_hx : 0 < x) (hxc : x < c) :
    2 * (min x (c - x) : ℕ) / (c : ℝ) ≤ |Real.sin (Real.pi * (x / c))| := by
  have hc : (0 : ℝ) < c := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hxc)
  set a := min x (c - x) with ha
  have h2a : 2 * a ≤ c := by omega
  have hsin : Real.sin (Real.pi * (x / c)) = Real.sin (Real.pi * (a / c)) := by
    rcases Nat.le_total x (c - x) with h | h
    · rw [ha, min_eq_left h]
    · rw [ha, min_eq_right h, Nat.cast_sub hxc.le, ← Real.sin_pi_sub]
      congr 1; field_simp
  have h0 : 0 ≤ Real.pi * (a / c) := by positivity
  have h1 : Real.pi * (a / c) ≤ Real.pi / 2 := by
    have : (a : ℝ) / c ≤ 1 / 2 := by
      rw [div_le_iff₀ hc]; have : (2 * a : ℝ) ≤ c := by exact_mod_cast h2a
      linarith
    nlinarith [Real.pi_pos]
  have := Real.mul_le_sin h0 h1
  rw [hsin, abs_of_nonneg (by linarith [show 0 ≤ 2 / Real.pi * (Real.pi * (a / c)) by positivity])]
  calc 2 * (a : ℝ) / c = 2 / Real.pi * (Real.pi * (a / c)) := by
        field_simp
    _ ≤ _ := this

/-- `|G_M(x/c)| ≤ c / (2 min(x, c-x))` for `0 < x < c`. -/
lemma norm_G_le_dist (M x c : ℕ) (hx : 0 < x) (hxc : x < c) :
    ‖G M ((x : ℝ) / c)‖ ≤ (c : ℝ) / (2 * (min x (c - x) : ℕ)) := by
  have hc : (0 : ℝ) < c := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hxc)
  have ha : (0 : ℝ) < (min x (c - x) : ℕ) := by
    have : 0 < min x (c - x) := by omega
    exact_mod_cast this
  have hs := sin_ge x c hx hxc
  have hn : 4 * (min x (c - x) : ℕ) / (c : ℝ) ≤ ‖eAdd ((x : ℝ) / c) - 1‖ := by
    rw [norm_eAdd_sub_one]
    have : 4 * ((min x (c - x) : ℕ) : ℝ) / c = 2 * (2 * (min x (c - x) : ℕ) / (c : ℝ)) := by
      ring
    rw [this]; linarith
  have hpos : 0 < 4 * ((min x (c - x) : ℕ) : ℝ) / c := by positivity
  have hne : eAdd ((x : ℝ) / c) ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hn; linarith
  calc ‖G M ((x : ℝ) / c)‖ ≤ 2 / ‖eAdd ((x : ℝ) / c) - 1‖ := norm_G_le_inv M _ hne
    _ ≤ 2 / (4 * ((min x (c - x) : ℕ) : ℝ) / c) := by
        apply div_le_div_of_nonneg_left (by norm_num) hpos hn
    _ = (c : ℝ) / (2 * (min x (c - x) : ℕ)) := by field_simp; ring

/-! ### Arithmetic of `x ↦ (min(x,c-x), min(x̄,c-x̄))` -/

/-- distance of `x ∈ [0,c]` to `{0, c}` -/
def dist (c x : ℕ) : ℕ := min x (c - x)

/-- the units mod `c`, as residues in `[0,c)` -/
def U (c : ℕ) : Finset ℕ := (Finset.range c).filter (fun x => Nat.Coprime x c)

lemma dist_cast (c x : ℕ) (hx : x ≤ c) :
    ((dist c x : ℕ) : ZMod c) = x ∨ ((dist c x : ℕ) : ZMod c) = -x := by
  unfold dist
  rcases Nat.le_total x (c - x) with h | h
  · left; rw [min_eq_left h]
  · right; rw [min_eq_right h, Nat.cast_sub hx, ZMod.natCast_self, zero_sub]

lemma inv_mul (c x : ℕ) (hc : 0 < c) (h : Nat.Coprime x c) :
    (x : ZMod c) * ((invMod x c : ℕ) : ZMod c) = 1 := by
  have : NeZero c := ⟨hc.ne'⟩
  unfold invMod; rw [ZMod.natCast_zmod_val]; exact ZMod.coe_mul_inv_eq_one x h

lemma invMod_lt (c x : ℕ) (hc : 0 < c) : invMod x c < c := by
  have : NeZero c := ⟨hc.ne'⟩
  exact ZMod.val_lt _

lemma invMod_pos (c x : ℕ) (hc : 2 ≤ c) (h : Nat.Coprime x c) : 0 < invMod x c := by
  rcases Nat.eq_zero_or_pos (invMod x c) with h0 | h0
  · have := inv_mul c x (by omega) h
    rw [h0, Nat.cast_zero, mul_zero] at this
    have hf : Fact (1 < c) := ⟨hc⟩
    exact absurd this.symm one_ne_zero
  · exact h0

lemma pos_of_mem_U (c x : ℕ) (hc : 2 ≤ c) (hx : x ∈ U c) : 0 < x := by
  simp only [U, Finset.mem_filter, Finset.mem_range] at hx
  rcases Nat.eq_zero_or_pos x with rfl | h
  · rw [Nat.coprime_zero_left] at hx; omega
  · exact h

/-- `t(x) = min(x,c-x) · min(x̄,c-x̄)` -/
def tt (c x : ℕ) : ℕ := dist c x * dist c (invMod x c)

lemma tt_cast (c x : ℕ) (hc : 0 < c) (hx : x ∈ U c) :
    ((tt c x : ℕ) : ZMod c) = 1 ∨ ((tt c x : ℕ) : ZMod c) = -1 := by
  simp only [U, Finset.mem_filter, Finset.mem_range] at hx
  have h1 := inv_mul c x hc hx.2
  unfold tt; push_cast
  rcases dist_cast c x hx.1.le with ha | ha <;>
    rcases dist_cast c (invMod x c) (invMod_lt c x hc).le with hb | hb <;>
    rw [ha, hb]
  · left; exact h1
  · right; rw [mul_neg, h1]
  · right; rw [neg_mul, h1]
  · left; rw [neg_mul_neg, h1]

/-- `k(x) = ⌊(t(x)+1)/c⌋` -/
def kk (c x : ℕ) : ℕ := (tt c x + 1) / c

lemma tt_form (c t : ℕ) (hc : 2 ≤ c) (h : (t : ZMod c) = 1 ∨ (t : ZMod c) = -1) :
    t = c * ((t + 1) / c) - 1 ∨ t = c * ((t + 1) / c) + 1 := by
  have hc0 : 0 < c := by omega
  rcases h with h | h
  · have hm : t % c = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' t 1 c).mp (by simpa using h)
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have ht := Nat.div_add_mod t c
    rw [hm] at ht
    rcases Nat.lt_or_ge 2 c with h3 | h3
    · right
      have : (t + 1) / c = t / c := by
        rw [show t + 1 = c * (t / c) + 2 by omega, Nat.mul_add_div hc0,
          Nat.div_eq_of_lt h3, Nat.add_zero]
      rw [this]; omega
    · left
      have hc2 : c = 2 := by omega
      subst hc2; omega
  · have hd : c ∣ t + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [h]; ring
    obtain ⟨q, hq⟩ := hd
    left
    rw [hq, Nat.mul_div_cancel_left _ hc0]; omega

lemma dist_pos (c x : ℕ) (hx : 0 < x) (hxc : x < c) : 0 < dist c x := by
  unfold dist; omega

lemma two_dist_le (c x : ℕ) : 2 * dist c x ≤ c := by unfold dist; omega

lemma kk_le (c x : ℕ) (hc : 2 ≤ c) : kk c x ≤ c := by
  unfold kk tt
  apply Nat.div_le_of_le_mul
  have h1 := two_dist_le c x
  have h2 := two_dist_le c (invMod x c)
  have h4 : (2 * dist c x) * (2 * dist c (invMod x c)) ≤ c * c := Nat.mul_le_mul h1 h2
  have h5 : 2 * 2 ≤ c * c := Nat.mul_le_mul hc hc
  nlinarith

/-- Fibre count: at most `2 (τ(kc-1) + τ(kc+1))` units have `k(x) = k`. -/
lemma card_fiber_le (c k : ℕ) (hc : 2 ≤ c) :
    ((U c).filter (fun x => kk c x = k)).card ≤
      2 * ((c * k - 1).divisors.card + (c * k + 1).divisors.card) := by
  have hc0 : 0 < c := by omega
  set S := (c * k - 1).divisors ∪ (c * k + 1).divisors
  have hmaps : ∀ x ∈ (U c).filter (fun x => kk c x = k), dist c x ∈ S := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hxU := hx.1
    have hxpos := pos_of_mem_U c x hc hxU
    have hxlt : x < c := by
      simp only [U, Finset.mem_filter, Finset.mem_range] at hxU; exact hxU.1
    have hip := invMod_pos c x hc (by
      simp only [U, Finset.mem_filter, Finset.mem_range] at hxU; exact hxU.2)
    have hil := invMod_lt c x hc0
    have hform := tt_form c (tt c x) hc (tt_cast c x hc0 hxU)
    have hk : (tt c x + 1) / c = k := hx.2
    rw [hk] at hform
    have hdvd : dist c x ∣ tt c x := Dvd.intro _ rfl
    have htpos : 0 < tt c x := Nat.mul_pos (dist_pos c x hxpos hxlt)
      (dist_pos c _ hip hil)
    rw [Finset.mem_union, Nat.mem_divisors, Nat.mem_divisors]
    rcases hform with h | h
    · left; rw [← h]; exact ⟨hdvd, htpos.ne'⟩
    · right; rw [← h]; exact ⟨hdvd, htpos.ne'⟩
  have hfib : ∀ a ∈ S, (((U c).filter (fun x => kk c x = k)).filter
      (fun x => dist c x = a)).card ≤ 2 := by
    intro a _
    calc _ ≤ ({a, c - a} : Finset ℕ).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, U, Finset.mem_range] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton]
          unfold dist at hx; omega
      _ ≤ 2 := Finset.card_le_two
  calc _ ≤ 2 * S.card := Finset.card_le_mul_card_image_of_maps_to hmaps 2 hfib
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_union_le _ _)

/-! ### Opening the Kloosterman sums -/

lemma expand (c M N : ℕ) :
    ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, kloosterman m n c =
      ∑ x ∈ U c, G M ((x : ℝ) / c) * G N ((invMod x c : ℝ) / c) := by
  have hx : ∀ m n x : ℕ, eAdd (((m : ℝ) * (x : ℝ) + (n : ℝ) * (invMod x c : ℝ)) / c) =
      eAdd (m * ((x : ℝ) / c)) * eAdd (n * ((invMod x c : ℝ) / c)) := by
    intro m n x; rw [← eAdd_add]; congr 1; ring
  calc ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, kloosterman m n c
      = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, ∑ x ∈ U c,
          eAdd (m * ((x : ℝ) / c)) * eAdd (n * ((invMod x c : ℝ) / c)) := by
        refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
        unfold kloosterman U
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← hx]; simp only [Int.cast_natCast]
    _ = ∑ m ∈ Icc 1 M, ∑ x ∈ U c, ∑ n ∈ Icc 1 N,
          eAdd (m * ((x : ℝ) / c)) * eAdd (n * ((invMod x c : ℝ) / c)) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ x ∈ U c, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
          eAdd (m * ((x : ℝ) / c)) * eAdd (n * ((invMod x c : ℝ) / c)) := Finset.sum_comm
    _ = _ := by simp only [G, Finset.sum_mul_sum]

/-- Pointwise bound: `≤ MN` if `k(x) = 0`, `≤ c/k(x)` otherwise. -/
def bnd (c M N k : ℕ) : ℝ := if k = 0 then (M : ℝ) * N else (c : ℝ) / k

lemma bnd_nonneg (c M N k : ℕ) : 0 ≤ bnd c M N k := by
  unfold bnd; split_ifs <;> positivity

lemma per_x (c M N x : ℕ) (hc : 2 ≤ c) (hx : x ∈ U c) :
    ‖G M ((x : ℝ) / c) * G N ((invMod x c : ℝ) / c)‖ ≤ bnd c M N (kk c x) := by
  have hc0 : 0 < c := by omega
  rw [norm_mul]; unfold bnd
  split_ifs with hk
  · exact mul_le_mul (norm_G_le _ _) (norm_G_le _ _) (norm_nonneg _) (Nat.cast_nonneg _)
  · have hxpos := pos_of_mem_U c x hc hx
    have hxlt : x < c := by
      simp only [U, Finset.mem_filter, Finset.mem_range] at hx; exact hx.1
    have hip := invMod_pos c x hc (by
      simp only [U, Finset.mem_filter, Finset.mem_range] at hx; exact hx.2)
    have hil := invMod_lt c x hc0
    have h1 := norm_G_le_dist M x c hxpos hxlt
    have h2 := norm_G_le_dist N (invMod x c) c hip hil
    have hapos := dist_pos c x hxpos hxlt
    have hbpos := dist_pos c (invMod x c) hip hil
    have hkc : kk c x * c ≤ 2 * tt c x := by
      have h := Nat.div_mul_le_self (tt c x + 1) c
      have htpos : 1 ≤ tt c x := Nat.mul_pos hapos hbpos
      unfold kk; omega
    have hkcR : (kk c x : ℝ) * c ≤ 2 * ((dist c x : ℝ) * (dist c (invMod x c) : ℝ)) := by
      have : ((kk c x * c : ℕ) : ℝ) ≤ ((2 * tt c x : ℕ) : ℝ) := by exact_mod_cast hkc
      unfold tt at this; push_cast at this; exact this
    have ha : (0 : ℝ) < (dist c x : ℝ) := by exact_mod_cast hapos
    have hb : (0 : ℝ) < (dist c (invMod x c) : ℝ) := by exact_mod_cast hbpos
    have hk0 : (0 : ℝ) < kk c x := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
    calc ‖G M ((x : ℝ) / c)‖ * ‖G N ((invMod x c : ℝ) / c)‖
        ≤ ((c : ℝ) / (2 * (dist c x : ℝ))) * ((c : ℝ) / (2 * (dist c (invMod x c) : ℝ))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ (c : ℝ) / kk c x := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hk0]
          nlinarith [mul_le_mul_of_nonneg_left hkcR hcR.le]

/-- `|∑_m∑_n S(m,n;c)| ≤ ∑_{k≤c} 2(τ(kc-1)+τ(kc+1)) b(k)` for `c ≥ 2`. -/
lemma per_c (c M N : ℕ) (hc : 2 ≤ c) :
    ‖∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, kloosterman m n c‖ ≤
      ∑ k ∈ range (c + 1), (2 * ((c * k - 1).divisors.card + (c * k + 1).divisors.card) : ℝ) *
        bnd c M N k := by
  rw [expand]
  calc ‖∑ x ∈ U c, G M ((x : ℝ) / c) * G N ((invMod x c : ℝ) / c)‖
      ≤ ∑ x ∈ U c, ‖G M ((x : ℝ) / c) * G N ((invMod x c : ℝ) / c)‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ U c, bnd c M N (kk c x) := Finset.sum_le_sum (fun x hx => per_x c M N x hc hx)
    _ = ∑ k ∈ range (c + 1), ∑ x ∈ (U c).filter (fun x => kk c x = k), bnd c M N (kk c x) :=
        (Finset.sum_fiberwise_of_maps_to
          (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (kk_le c x hc))) _).symm
    _ = ∑ k ∈ range (c + 1), (((U c).filter (fun x => kk c x = k)).card : ℝ) * bnd c M N k := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right ?_ (bnd_nonneg _ _ _ _))
        exact_mod_cast card_fiber_le c k hc

/-! ### Divisor bound, harmonic sum, assembly -/

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry in
/-- `τ(n) ≤ K_δ n^δ` (from goldbach-lean's `fouvryTau_le_const_rpow`). -/
lemma tau_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ K * (n : ℝ) ^ δ := by
  obtain ⟨K, hK, h⟩ := fouvryTau_le_const_rpow (k := 2) (by norm_num) hδ
  refine ⟨K, hK, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow hδ.ne']
  · have e : fouvryTau 2 n = n.divisors.card := by
      rw [fouvryTau, pow_two, ArithmeticFunction.zeta_mul_apply, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      exact ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hi).ne'
    have := h n hn
    rw [e] at this
    exact this

lemma harm (c : ℕ) : ∑ i ∈ range c, (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 + Real.log c := by
  have := harmonic_le_one_add_log c
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
  push_cast at this
  simpa [one_div] using this

lemma sum_bnd (c M N : ℕ) :
    ∑ k ∈ range (c + 1), bnd c M N k ≤ (M : ℝ) * N + c * (1 + Real.log c) := by
  rw [Finset.sum_range_succ']
  have h0 : bnd c M N 0 = (M : ℝ) * N := if_pos rfl
  have hs : ∀ i : ℕ, bnd c M N (i + 1) = (c : ℝ) * (1 / ((i : ℝ) + 1)) := by
    intro i; unfold bnd; rw [if_neg (Nat.succ_ne_zero i)]; push_cast; ring
  rw [h0, Finset.sum_congr rfl (fun i _ => hs i), ← Finset.mul_sum]
  have := harm c
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  nlinarith [mul_le_mul_of_nonneg_left this hc]

lemma kl_triv (m n : ℤ) (c : ℕ) : ‖kloosterman m n c‖ ≤ c := by
  unfold kloosterman
  calc _ ≤ ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c),
        ‖eAdd (((m : ℝ) * (x : ℝ) + (n : ℝ) * (invMod x c : ℝ)) / c)‖ := norm_sum_le _ _
    _ = (((Finset.range c).filter (fun x => Nat.Coprime x c)).card : ℝ) := by
        simp [norm_eAdd]
    _ ≤ c := by
        have := Finset.card_filter_le (Finset.range c) (fun x => Nat.Coprime x c)
        rw [Finset.card_range] at this
        exact_mod_cast this

lemma triv (c M N : ℕ) :
    ‖∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, kloosterman m n c‖ ≤ (M : ℝ) * N * c := by
  calc _ ≤ ∑ m ∈ Icc 1 M, ‖∑ n ∈ Icc 1 N, kloosterman m n c‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, ‖kloosterman m n c‖ :=
        Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, (c : ℝ) :=
        Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => kl_triv _ _ _))
    _ = (M : ℝ) * N * c := by simp; ring

/-- Per-modulus bound: `|∑_{m≤M}∑_{n≤N} S(m,n;c)| ≤ K_ε c^ε (MN + c)`. -/
lemma per_c_final {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c M N : ℕ, 1 ≤ c →
      ‖∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, kloosterman m n c‖ ≤
        K * (c : ℝ) ^ ε * ((M : ℝ) * N + c) := by
  set δ := ε / 4 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨Kτ, hKτ, hτ⟩ := tau_bound hδ
  refine ⟨4 * Kτ * (1 + 1 / δ) + 1, by positivity, fun c M N hc1 => ?_⟩
  have hMN : (0 : ℝ) ≤ (M : ℝ) * N := by positivity
  rcases Nat.lt_or_ge c 2 with hc | hc
  · have hc1' : c = 1 := by omega
    subst hc1'
    have := triv 1 M N
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at this ⊢
    have h4 : 0 ≤ 4 * Kτ * (1 + 1 / δ) := by positivity
    nlinarith
  · have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
    have hc0 : (0 : ℝ) < c := by linarith
    have hW : ∀ k ∈ range (c + 1),
        (2 * ((c * k - 1).divisors.card + (c * k + 1).divisors.card) : ℝ) ≤
          4 * Kτ * (c : ℝ) ^ (3 * δ) := by
      intro k hk
      have hk' : k ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hn : ∀ n : ℕ, n ≤ c * k + 1 → (n.divisors.card : ℝ) ≤ Kτ * (c : ℝ) ^ (3 * δ) := by
        intro n hn
        have hnc : n ≤ c ^ 3 := by
          have h1 : c * k ≤ c * c := Nat.mul_le_mul_left c hk'
          have h2 : 2 * (c * c) ≤ c * (c * c) := Nat.mul_le_mul_right _ hc
          have h3 : 4 ≤ c * c := Nat.mul_le_mul hc hc
          rw [show c ^ 3 = c * (c * c) by ring]; omega
        have hncR : (n : ℝ) ≤ (c : ℝ) ^ (3 : ℕ) := by exact_mod_cast hnc
        calc (n.divisors.card : ℝ) ≤ Kτ * (n : ℝ) ^ δ := hτ n
          _ ≤ Kτ * ((c : ℝ) ^ (3 : ℕ)) ^ δ :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hncR hδ.le)
                hKτ.le
          _ = Kτ * (c : ℝ) ^ (3 * δ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have := hn (c * k - 1) (by omega)
      have := hn (c * k + 1) le_rfl
      linarith
    have hS := sum_bnd c M N
    have h2 : 1 ≤ (c : ℝ) ^ δ := Real.one_le_rpow (by linarith) hδ.le
    have hlog : 1 + Real.log c ≤ (1 + 1 / δ) * (c : ℝ) ^ δ := by
      have h1 := Real.log_le_rpow_div (Nat.cast_nonneg c) hδ
      calc 1 + Real.log c ≤ (c : ℝ) ^ δ + (c : ℝ) ^ δ / δ := by linarith
        _ = (1 + 1 / δ) * (c : ℝ) ^ δ := by ring
    have hA : 1 ≤ (1 + 1 / δ) * (c : ℝ) ^ δ := by
      have : 0 ≤ 1 / δ * (c : ℝ) ^ δ := by positivity
      nlinarith
    have hpow : (c : ℝ) ^ (3 * δ) * (c : ℝ) ^ δ = (c : ℝ) ^ ε := by
      rw [← Real.rpow_add hc0]; congr 1; rw [hδdef]; ring
    have hP : 0 ≤ (c : ℝ) ^ (3 * δ) := by positivity
    have hPe : 0 ≤ (c : ℝ) ^ ε := by positivity
    calc ‖∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, kloosterman m n c‖
        ≤ ∑ k ∈ range (c + 1),
            (2 * ((c * k - 1).divisors.card + (c * k + 1).divisors.card) : ℝ) *
              bnd c M N k := per_c c M N hc
      _ ≤ ∑ k ∈ range (c + 1), (4 * Kτ * (c : ℝ) ^ (3 * δ)) * bnd c M N k :=
          Finset.sum_le_sum (fun k hk =>
            mul_le_mul_of_nonneg_right (hW k hk) (bnd_nonneg _ _ _ _))
      _ = (4 * Kτ * (c : ℝ) ^ (3 * δ)) * ∑ k ∈ range (c + 1), bnd c M N k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * Kτ * (c : ℝ) ^ (3 * δ)) * ((M : ℝ) * N + c * (1 + Real.log c)) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ ≤ (4 * Kτ * (c : ℝ) ^ (3 * δ)) * ((1 + 1 / δ) * (c : ℝ) ^ δ * ((M : ℝ) * N + c)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hlog hc0.le, mul_le_mul_of_nonneg_left hA hMN]
      _ = (4 * Kτ * (1 + 1 / δ)) * ((c : ℝ) ^ (3 * δ) * (c : ℝ) ^ δ) * ((M : ℝ) * N + c) := by
          ring
      _ = (4 * Kτ * (1 + 1 / δ)) * (c : ℝ) ^ ε * ((M : ℝ) * N + c) := by rw [hpow]
      _ ≤ (4 * Kτ * (1 + 1 / δ) + 1) * (c : ℝ) ^ ε * ((M : ℝ) * N + c) := by
          have : 0 ≤ (c : ℝ) ^ ε * ((M : ℝ) * N + c) := by positivity
          nlinarith

end Kl

open Kl in
/-- **Lichtman Theorem 9.4** (DI Theorem 14):
`∑_{c≤C} |∑_{m≤M} ∑_{n≤N} S(m,n;c)| ≪_ε (CMN)^ε (C² + CMN)`.  Elementary. -/
theorem kloosterman_sum_sum :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ C M N : ℕ, 1 ≤ C → 1 ≤ M → 1 ≤ N →
      ∑ c ∈ Finset.Icc 1 C,
          ‖∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, kloosterman m n c‖ ≤
        Cε * ((C : ℝ) * M * N) ^ ε * ((C : ℝ) ^ 2 + C * M * N) := by
  intro ε hε
  obtain ⟨K, hK, h⟩ := per_c_final hε
  refine ⟨K, fun C M N hC hM hN => ?_⟩
  have hCR : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hCMN : (C : ℝ) ≤ C * M * N := by
    have : (1 : ℝ) ≤ M * N := by nlinarith
    nlinarith
  calc ∑ c ∈ Finset.Icc 1 C,
        ‖∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, kloosterman m n c‖
      ≤ ∑ c ∈ Finset.Icc 1 C, K * (C : ℝ) ^ ε * ((M : ℝ) * N + C) := by
        refine Finset.sum_le_sum (fun c hc => (h c M N (Finset.mem_Icc.mp hc).1).trans ?_)
        have hcC : (c : ℝ) ≤ C := by exact_mod_cast (Finset.mem_Icc.mp hc).2
        have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
        have h1 : (c : ℝ) ^ ε ≤ (C : ℝ) ^ ε := Real.rpow_le_rpow hc0 hcC hε.le
        have h2 : 0 ≤ (c : ℝ) ^ ε := by positivity
        have hMN : (0 : ℝ) ≤ (M : ℝ) * N := by positivity
        have := mul_le_mul h1 (by linarith : (M : ℝ) * N + c ≤ (M : ℝ) * N + C)
          (by positivity) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left this hK]
    _ = K * (C : ℝ) ^ ε * ((C : ℝ) ^ 2 + C * M * N) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
    _ ≤ K * ((C : ℝ) * M * N) ^ ε * ((C : ℝ) ^ 2 + C * M * N) := by
        have h1 : (C : ℝ) ^ ε ≤ ((C : ℝ) * M * N) ^ ε :=
          Real.rpow_le_rpow (by positivity) hCMN hε.le
        have h3 : (0 : ℝ) ≤ (C : ℝ) ^ 2 + C * M * N := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hK) h3

end Goldbach1745928.V7.Spectral
