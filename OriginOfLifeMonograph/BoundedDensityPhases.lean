module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic

/-!
# Bounded-density phases (Theorem 3)

Proofs of the Section 4 statements of `Challenge.lean`: sublinear growth and
contraction, the contrast multiplier, the triangular return, the bulk-exchange
size threshold, the share potential, and marginal invisibility.
-/

@[expose] public section

namespace OriginOfLifeMonograph

open Finset

/-- For `θ > 0` and `u₀ > 0`, the explicit trajectory `u(t) = (u₀^θ + θ λ t)^(1/θ)` has first
derivative `du/dt = λ u(t)^(1−θ)` wherever `u₀^θ + θ λ t > 0`. -/
theorem sublinear_growth_law (θ lam u₀ t : ℝ) (hθ : 0 < θ) (hu : 0 < u₀)
    (hpos : 0 < u₀ ^ θ + θ * lam * t) :
    HasDerivAt (fun s => (u₀ ^ θ + θ * lam * s) ^ (1 / θ))
      (lam * ((u₀ ^ θ + θ * lam * t) ^ (1 / θ)) ^ (1 - θ)) t := by
  have _ := hu
  have h1 : HasDerivAt (fun s : ℝ => u₀ ^ θ + θ * lam * s) (θ * lam) t := by
    simpa using ((hasDerivAt_id t).const_mul (θ * lam)).const_add (u₀ ^ θ)
  have h2 := h1.rpow_const (p := 1 / θ) (Or.inl hpos.ne')
  convert h2 using 1
  rw [← Real.rpow_mul hpos.le]
  have e : 1 / θ * (1 - θ) = 1 / θ - 1 := by field_simp
  rw [e]
  field_simp

/-- One growth-and-division cycle of a slot of relative size `u₀`, in a
compartment whose mean slot doubles from one to two. -/
noncomputable def doublingMap (θ u₀ : ℝ) : ℝ := (u₀ ^ θ + (2 : ℝ) ^ θ - 1) ^ (1 / θ) / 2

/-- For `θ > 0`, the doubling map fixes the balanced size `1`. Its derivative there is
`2^(−θ)`, strictly between zero and one. This is the multiplier for the linearized return
at balance. -/
theorem sublinear_share_contraction (θ : ℝ) (hθ : 0 < θ) :
    doublingMap θ 1 = 1 ∧ HasDerivAt (doublingMap θ) ((2 : ℝ) ^ (-θ)) 1 ∧
      0 < (2 : ℝ) ^ (-θ) ∧ (2 : ℝ) ^ (-θ) < 1 := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hpos : (0 : ℝ) < 2 ^ θ := Real.rpow_pos_of_pos h2 θ
  have hfix : ((2 : ℝ) ^ θ) ^ (1 / θ) = 2 := by
    rw [← Real.rpow_mul h2.le, mul_one_div_cancel hθ.ne', Real.rpow_one]
  have hb : (1 : ℝ) ^ θ + 2 ^ θ - 1 = 2 ^ θ := by rw [Real.one_rpow]; ring
  refine ⟨?_, ?_, Real.rpow_pos_of_pos h2 _,
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)⟩
  · unfold doublingMap
    rw [hb, hfix]
    norm_num
  · have h1 : HasDerivAt (fun u : ℝ => u ^ θ + (2 : ℝ) ^ θ - 1) (θ * 1 ^ (θ - 1)) 1 :=
      ((Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).add_const _).sub_const _
    have h3 := (h1.rpow_const (p := 1 / θ) (Or.inl (by rw [hb]; exact hpos.ne'))).div_const 2
    show HasDerivAt (fun u : ℝ => (u ^ θ + (2 : ℝ) ^ θ - 1) ^ (1 / θ) / 2) _ 1
    convert h3 using 1
    rw [hb, Real.one_rpow, ← Real.rpow_mul h2.le, Real.rpow_neg h2.le]
    have e : θ * (1 / θ - 1) = 1 - θ := by field_simp
    rw [e, Real.rpow_sub h2, Real.rpow_one]
    field_simp

/-- For `a > 0` and `λ > 0`, the per-cycle contrast multiplier on the polarized ray is
`exp(−2a log(2)/λ) = 2^(−2a/λ) < 1`. -/
theorem contrast_multiplier (a lam : ℝ) (ha : 0 < a) (hl : 0 < lam) :
    Real.exp (-2 * a * (Real.log 2 / lam)) = (2 : ℝ) ^ (-2 * a / lam) ∧
      (2 : ℝ) ^ (-2 * a / lam) < 1 := by
  refine ⟨?_, Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_⟩
  · rw [Real.rpow_def_of_pos two_pos]
    congr 1
    ring
  · have h : 0 < 2 * a / lam := by positivity
    have e : -2 * a / lam = -(2 * a / lam) := by ring
    linarith

/-- If `0 ≤ μ < 1` and `0 ≤ ν < 1`, the map `(c,s) ↦ (μc, βc+νs)` is a strict contraction for
every real coupling `β` in a suitable weighted maximum norm. There exist `W > 0` and `0 ≤ κ
< 1` such that the output norm is at most `κ` times the input norm, with norm `max(W|c|,
|s|)`. -/
theorem triangular_return_contraction (μ ν β : ℝ) (hμ0 : 0 ≤ μ) (hμ : μ < 1)
    (hν0 : 0 ≤ ν) (hν : ν < 1) :
    ∃ W κ : ℝ, 0 < W ∧ 0 ≤ κ ∧ κ < 1 ∧
      ∀ c s : ℝ, max (W * |μ * c|) (|β * c + ν * s|) ≤ κ * max (W * |c|) (|s|) := by
  have h1ν : 0 < 1 - ν := by linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 2 * |β| / (1 - ν) + 1 := ⟨_, rfl⟩
  have hWpos : 0 < W := by rw [hW]; positivity
  have hβW : (1 - ν) * W = 2 * |β| + (1 - ν) := by rw [hW]; field_simp
  refine ⟨W, max μ ((1 + ν) / 2), hWpos, le_max_of_le_left hμ0,
    max_lt hμ (by linarith), ?_⟩
  intro c s
  have hκ1 : μ ≤ max μ ((1 + ν) / 2) := le_max_left _ _
  have hκ2 : (1 + ν) / 2 ≤ max μ ((1 + ν) / 2) := le_max_right _ _
  generalize max μ ((1 + ν) / 2) = κ at hκ1 hκ2 ⊢
  have hc : W * |c| ≤ max (W * |c|) |s| := le_max_left _ _
  have hs : |s| ≤ max (W * |c|) |s| := le_max_right _ _
  have hM0 : 0 ≤ max (W * |c|) |s| := le_max_of_le_right (abs_nonneg s)
  generalize max (W * |c|) |s| = Mx at hc hs hM0 ⊢
  apply max_le
  · rw [abs_mul, abs_of_nonneg hμ0]
    calc W * (μ * |c|) = μ * (W * |c|) := by ring
      _ ≤ μ * Mx := mul_le_mul_of_nonneg_left hc hμ0
      _ ≤ κ * Mx := mul_le_mul_of_nonneg_right hκ1 hM0
  · have h1 : |β * c + ν * s| ≤ |β| * |c| + ν * |s| := by
      calc |β * c + ν * s| ≤ |β * c| + |ν * s| := abs_add_le _ _
        _ = |β| * |c| + ν * |s| := by rw [abs_mul, abs_mul, abs_of_nonneg hν0]
    have h2 : (1 - ν) * (W * |c|) ≤ (1 - ν) * Mx := mul_le_mul_of_nonneg_left hc h1ν.le
    have h2' : (1 - ν) * W * |c| = (2 * |β| + (1 - ν)) * |c| := by rw [hβW]
    have h3 : ν * |s| ≤ ν * Mx := mul_le_mul_of_nonneg_left hs hν0
    have h4 : (1 + ν) / 2 * Mx ≤ κ * Mx := mul_le_mul_of_nonneg_right hκ2 hM0
    have h5 : 0 ≤ (1 - ν) * |c| := mul_nonneg h1ν.le (abs_nonneg c)
    nlinarith

/-- For `θ > 0`, `ℓ > 0` and `M > 0`, integrating `A − 2ℓ m^θ` against `d log m` from `M` to
`2M` gives `A log 2 − 2ℓ M^θ (2^θ − 1)/θ`. This logarithmic gain is positive exactly when
`M^θ < A θ log 2 / (2ℓ (2^θ − 1))`. -/
theorem bulk_mirror_threshold (A ℓ θ M : ℝ) (hθ : 0 < θ) (hℓ : 0 < ℓ) (hM : 0 < M) :
    (∫ m in M..(2 * M), (A * m⁻¹ - 2 * ℓ * m ^ (θ - 1))) =
        A * Real.log 2 - 2 * ℓ * M ^ θ * ((2 : ℝ) ^ θ - 1) / θ ∧
    (0 < A * Real.log 2 - 2 * ℓ * M ^ θ * ((2 : ℝ) ^ θ - 1) / θ ↔
      M ^ θ < A * θ * Real.log 2 / (2 * ℓ * ((2 : ℝ) ^ θ - 1))) := by
  have h2M : 0 < 2 * M := by positivity
  have hne : (0 : ℝ) ∉ Set.uIcc M (2 * M) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro h
    exact absurd h.1 (not_le.mpr hM)
  have hi1 : IntervalIntegrable (fun m : ℝ => A * m⁻¹) MeasureTheory.volume M (2 * M) :=
    (intervalIntegral.intervalIntegrable_inv (f := fun x => x)
      (fun x hx => ne_of_mem_of_not_mem hx hne) continuousOn_id).const_mul A
  have hi2 : IntervalIntegrable (fun m : ℝ => 2 * ℓ * m ^ (θ - 1)) MeasureTheory.volume
      M (2 * M) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (2 * ℓ)
  have hc : 0 < (2 : ℝ) ^ θ - 1 := by linarith [Real.one_lt_rpow one_lt_two hθ]
  constructor
  · rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hM h2M,
      integral_rpow (Or.inl (by linarith))]
    have e : 2 * M / M = 2 := by field_simp
    rw [e, sub_add_cancel, Real.mul_rpow two_pos.le hM.le]
    ring
  · rw [lt_div_iff₀ (mul_pos (mul_pos two_pos hℓ) hc), sub_pos, div_lt_iff₀ hθ]
    constructor <;> intro h <;> linarith

/-- Share potential `U(w) = ∑ w_i / (1 + k w_i)`. -/
noncomputable def sharePotential {k : ℕ} (w : Fin k → ℝ) : ℝ :=
  ∑ i, w i / (1 + (k : ℝ) * w i)

/-- The denominator `1 + k x` of the share potential is positive for `x ≥ 0`. -/
private lemma share_denom_pos (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + (k : ℝ) * x := by
  positivity

/-- If `|z_i| ≤ w_i` for every slot, the complementary cut produces two nonnegative share
vectors `w+z` and `w−z`. The parent potential minus the mean of the daughter potentials
equals the displayed sum of nonnegative terms proportional to `z_i²`. -/
theorem share_cut_loss {k : ℕ} (w z : Fin k → ℝ) (hw : ∀ i, |z i| ≤ w i) :
    sharePotential w -
        (sharePotential (fun i => w i + z i) + sharePotential (fun i => w i - z i)) / 2 =
      ∑ i, (k : ℝ) * (z i) ^ 2 /
        ((1 + (k : ℝ) * w i) * (1 + (k : ℝ) * (w i + z i)) * (1 + (k : ℝ) * (w i - z i))) ∧
    0 ≤ ∑ i, (k : ℝ) * (z i) ^ 2 /
        ((1 + (k : ℝ) * w i) * (1 + (k : ℝ) * (w i + z i)) * (1 + (k : ℝ) * (w i - z i))) := by
  have hpos : ∀ i, 0 < 1 + (k : ℝ) * w i ∧ 0 < 1 + (k : ℝ) * (w i + z i) ∧
      0 < 1 + (k : ℝ) * (w i - z i) := by
    intro i
    obtain ⟨h1, h2⟩ := abs_le.mp (hw i)
    have hw0 : 0 ≤ w i := le_trans (abs_nonneg _) (hw i)
    exact ⟨share_denom_pos k hw0, share_denom_pos k (by linarith),
      share_denom_pos k (by linarith)⟩
  constructor
  · simp only [sharePotential]
    rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    obtain ⟨ha, hb, hc⟩ := hpos i
    have ha' := ha.ne'
    have hb' := hb.ne'
    have hc' := hc.ne'
    rw [div_add_div _ _ hb' hc', div_div, div_sub_div _ _ ha'
      (mul_ne_zero (mul_ne_zero hb' hc') two_ne_zero),
      div_eq_div_iff (mul_ne_zero ha' (mul_ne_zero (mul_ne_zero hb' hc') two_ne_zero))
        (mul_ne_zero (mul_ne_zero ha' hb') hc')]
    ring
  · refine Finset.sum_nonneg (fun i _ => ?_)
    obtain ⟨ha, hb, hc⟩ := hpos i
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _))
      (mul_pos (mul_pos ha hb) hc).le

/-- For nonnegative share vectors `x` and `y`, the increase
`sharePotential(y) − sharePotential(x)` is at most `Σ_i max(y_i − x_i, 0)`. -/
theorem share_restoration_bound {k : ℕ} (x y : Fin k → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    sharePotential y - sharePotential x ≤ ∑ i, max (y i - x i) 0 := by
  simp only [sharePotential]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha : 1 ≤ 1 + (k : ℝ) * x i := by linarith [mul_nonneg hk (hx i)]
  have hb : 1 ≤ 1 + (k : ℝ) * y i := by linarith [mul_nonneg hk (hy i)]
  have ha' : 1 + (k : ℝ) * x i ≠ 0 := by linarith
  have hb' : 1 + (k : ℝ) * y i ≠ 0 := by linarith
  have e : y i / (1 + (k : ℝ) * y i) - x i / (1 + (k : ℝ) * x i) =
      (y i - x i) / ((1 + (k : ℝ) * y i) * (1 + (k : ℝ) * x i)) := by
    rw [div_sub_div _ _ hb' ha', div_eq_div_iff (mul_ne_zero hb' ha') (mul_ne_zero hb' ha')]
    ring
  rw [e]
  have hprod : 1 ≤ (1 + (k : ℝ) * y i) * (1 + (k : ℝ) * x i) :=
    one_le_mul_of_one_le_of_one_le hb ha
  rcases le_total (y i) (x i) with h | h
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      (le_max_right _ _)
  · exact le_trans (div_le_self (by linarith) hprod) (le_max_left _ _)

/-- An allotment of `m` ordinary material sites and two large sites `A`, `B`
to the two daughters; `true` sends a site to the first daughter. -/
abbrev Allocation (m : ℕ) := (Fin m → Bool) × Bool × Bool

/-- Number of ordinary sites received by the first daughter. -/
def ordinaryIn {m : ℕ} (ω : Allocation m) : ℕ :=
  (Finset.univ.filter (fun i => ω.1 i = true)).card

/-- Indicator of a coin as a natural number. -/
def coin (c : Bool) : ℕ := if c then 1 else 0

/-- Molecule count (equal to the volume) received by the first daughter.
Ordinary sites carry 4, site `A` carries `8m` and site `B` carries `4m`. -/
def countFirst {m : ℕ} (ω : Allocation m) : ℕ :=
  4 * ordinaryIn ω + 8 * m * coin ω.2.1 + 4 * m * coin ω.2.2

/-- Molecule count received by the second daughter. -/
def countSecond {m : ℕ} (ω : Allocation m) : ℕ :=
  4 * (m - ordinaryIn ω) + 8 * m * coin (!ω.2.1) + 4 * m * coin (!ω.2.2)

/-- Signed excess received by the first daughter. Ordinary sites carry 2. In
the first pairing (`swap = false`) the large sites carry `(4m, 2m)`; in the
second (`swap = true`) they carry `(2m, 4m)`. -/
def excessFirst {m : ℕ} (swap : Bool) (ω : Allocation m) : ℕ :=
  2 * ordinaryIn ω + (if swap then 2 * m else 4 * m) * coin ω.2.1 +
    (if swap then 4 * m else 2 * m) * coin ω.2.2

/-- Signed excess received by the second daughter. -/
def excessSecond {m : ℕ} (swap : Bool) (ω : Allocation m) : ℕ :=
  2 * (m - ordinaryIn ω) + (if swap then 2 * m else 4 * m) * coin (!ω.2.1) +
    (if swap then 4 * m else 2 * m) * coin (!ω.2.2)

/-- A daughter is ready when it is nonempty and its fractional contrast (signed excess divided
by count) is at least `2/5`. -/
abbrev ready (count excess : ℕ) : Prop := 0 < count ∧ 2 * count ≤ 5 * excess

/-- The division fails unless both daughters are ready. -/
abbrev jointFailure {m : ℕ} (swap : Bool) (ω : Allocation m) : Prop :=
  ¬(ready (countFirst ω) (excessFirst swap ω) ∧
    ready (countSecond ω) (excessSecond swap ω))

/-- The involution of allotments that exchanges the two large-site coins. -/
private def swapCoins (m : ℕ) : Allocation m ≃ Allocation m where
  toFun ω := (ω.1, ω.2.2, ω.2.1)
  invFun ω := (ω.1, ω.2.2, ω.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exchanging the large-site coins exchanges the two pairings (first daughter). -/
private lemma excessFirst_swapCoins {m : ℕ} (ω : Allocation m) :
    excessFirst true (swapCoins m ω) = excessFirst false ω := by
  simp only [excessFirst, swapCoins, Equiv.coe_fn_mk, ordinaryIn, ↓reduceIte,
    Bool.false_eq_true]
  ring_nf
  ac_rfl

/-- Exchanging the large-site coins exchanges the two pairings (second daughter). -/
private lemma excessSecond_swapCoins {m : ℕ} (ω : Allocation m) :
    excessSecond true (swapCoins m ω) = excessSecond false ω := by
  simp only [excessSecond, swapCoins, Equiv.coe_fn_mk, ordinaryIn, ↓reduceIte,
    Bool.false_eq_true]
  ring_nf
  ac_rfl

/-- At most `m` ordinary sites go to the first daughter. -/
private lemma ordinaryIn_le {m : ℕ} (ω : Allocation m) : ordinaryIn ω ≤ m :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

/-- No ordinary site goes to the first daughter exactly when every ordinary coin is `false`. -/
private lemma ordinaryIn_eq_zero {m : ℕ} (ω : Allocation m) :
    ordinaryIn ω = 0 ↔ ω.1 = fun _ => false := by
  unfold ordinaryIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    simpa using h (Finset.mem_univ i)
  · intro h i _
    simp [h]

/-- Every ordinary site goes to the first daughter exactly when every ordinary coin is `true`. -/
private lemma ordinaryIn_eq_all {m : ℕ} (ω : Allocation m) :
    ordinaryIn ω = m ↔ ω.1 = fun _ => true := by
  unfold ordinaryIn
  constructor
  · intro h
    have h' : (Finset.univ.filter (fun i => ω.1 i = true)) = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, h, Fintype.card_fin]
    funext i
    have hi : i ∈ Finset.univ.filter (fun i => ω.1 i = true) := by
      rw [h']
      exact Finset.mem_univ i
    simpa using hi
  · intro h
    simp [h]

/-- Arithmetic description of the failing allotments in either pairing. -/
private lemma jointFailure_iff_count {m : ℕ} (hm : 1 ≤ m) (swap : Bool) (ω : Allocation m) :
    jointFailure swap ω ↔
      (swap = true ∧ ω.2.1 ≠ ω.2.2) ∨ (ordinaryIn ω = 0 ∧ ω.2.1 = false ∧ ω.2.2 = false) ∨
        (ordinaryIn ω = m ∧ ω.2.1 = true ∧ ω.2.2 = true) := by
  obtain ⟨f, a, b⟩ := ω
  have hj : ordinaryIn (f, a, b) ≤ m := ordinaryIn_le _
  simp only [jointFailure, ready, countFirst, countSecond, excessFirst, excessSecond]
  generalize ordinaryIn (f, a, b) = j at hj ⊢
  cases swap <;> cases a <;> cases b <;> simp [coin] <;> omega

/-- Explicit description of the failing allotments in either pairing. -/
private lemma jointFailure_iff {m : ℕ} (hm : 1 ≤ m) (swap : Bool) (ω : Allocation m) :
    jointFailure swap ω ↔
      (swap = true ∧ ω.2.1 ≠ ω.2.2) ∨ ω = (fun _ => false, false, false) ∨
        ω = (fun _ => true, true, true) := by
  rw [jointFailure_iff_count hm, ordinaryIn_eq_zero, ordinaryIn_eq_all]
  obtain ⟨f, a, b⟩ := ω
  simp

/-- For `m ≥ 1`, the two site pairings give both daughters the same counts and volumes on each
allotment. The ordered pair of daughters' signed excesses also has the same distribution
under either pairing. Among `2^(m+2)` equally likely allotments, the first pairing fails in
exactly two cases and the swapped pairing in `2^(m+1) + 2` cases. -/
theorem marginal_invisibility (m : ℕ) (hm : 1 ≤ m) :
    (∀ v : ℕ × ℕ,
      (Finset.univ.filter (fun ω : Allocation m =>
        (excessFirst false ω, excessSecond false ω) = v)).card =
      (Finset.univ.filter (fun ω : Allocation m =>
        (excessFirst true ω, excessSecond true ω) = v)).card) ∧
    (Finset.univ.filter (fun ω : Allocation m => jointFailure false ω)).card = 2 ∧
    (Finset.univ.filter (fun ω : Allocation m => jointFailure true ω)).card =
      2 ^ (m + 1) + 2 ∧
    Fintype.card (Allocation m) = 2 ^ (m + 2) := by
  have hne : ((fun _ => false, false, false) : Allocation m) ≠ (fun _ => true, true, true) := by
    simp
  refine ⟨fun v => ?_, ?_, ?_, ?_⟩
  · refine Finset.card_equiv (swapCoins m) (fun ω => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [excessFirst_swapCoins, excessSecond_swapCoins]
  · have hF : (Finset.univ.filter (fun ω : Allocation m => jointFailure false ω)) =
        {((fun _ => false, false, false) : Allocation m), (fun _ => true, true, true)} := by
      ext ω
      rw [Finset.mem_filter, jointFailure_iff hm]
      simp
    rw [hF, Finset.card_pair hne]
  · have hT : (Finset.univ.filter (fun ω : Allocation m => jointFailure true ω)) =
        (Finset.univ ×ˢ (Finset.univ.filter (fun p : Bool × Bool => p.1 ≠ p.2))) ∪
          {((fun _ => false, false, false) : Allocation m), (fun _ => true, true, true)} := by
      ext ω
      rw [Finset.mem_filter, jointFailure_iff hm]
      simp
      tauto
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin m → Bool)) ×ˢ
          (Finset.univ.filter (fun p : Bool × Bool => p.1 ≠ p.2)))
        {((fun _ => false, false, false) : Allocation m), (fun _ => true, true, true)} := by
      rw [Finset.disjoint_left]
      rintro ⟨f, a, b⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      rcases h2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> exact h1 rfl
    have hB : (Finset.univ.filter (fun p : Bool × Bool => p.1 ≠ p.2)).card = 2 := by decide
    rw [hT, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_pair hne, hB,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ]
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    ring

/-- For `m ≥ 1`, the probabilities that at least one daughter fails are `2^(−(m+1))` and `1/2 +
2^(−(m+1))`. The pairing changes how signed excess depends on count. A nonempty daughter
receiving only site A has fractional contrast (excess/count) `1/2` in the first pairing and
`1/4` in the swapped pairing. -/
theorem marginal_invisibility_gap (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.univ.filter (fun ω : Allocation m => jointFailure false ω)).card : ℚ) /
        (Fintype.card (Allocation m) : ℚ) = 1 / 2 ^ (m + 1) ∧
    ((Finset.univ.filter (fun ω : Allocation m => jointFailure true ω)).card : ℚ) /
        (Fintype.card (Allocation m) : ℚ) = 1 / 2 + 1 / 2 ^ (m + 1) := by
  obtain ⟨-, h1, h2, h3⟩ := marginal_invisibility m hm
  rw [h1, h2, h3]
  have hp : (2 : ℚ) ^ m ≠ 0 := by positivity
  have e1 : (2 : ℚ) ^ (m + 1) = 2 * 2 ^ m := by ring
  have e2 : (2 : ℚ) ^ (m + 2) = 4 * 2 ^ m := by ring
  push_cast
  rw [e1, e2]
  constructor
  · field_simp
    norm_num
  · field_simp
    ring

end OriginOfLifeMonograph
