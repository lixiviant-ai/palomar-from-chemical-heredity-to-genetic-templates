module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic

/-!
# Encounter ranks and the uniform-phase invasion series

Proofs of the rank-weight bounds and of the summability, strict monotonicity,
continuity, exact values and threshold of the invasion series of Section 5.
-/

@[expose] public section

namespace OriginOfLifeMonograph

open Finset

/-- With ranks numbered from zero, the prospective division at rank `j` decides the encounter
with probability `2^(−(j+1))`. The sum of these weights over the ranks marked by `I` is the
favourable type's encounter weight. -/
noncomputable def rankWeight (I : ℕ → Bool) : ℝ :=
  ∑' j : ℕ, if I j then (1 / 2 : ℝ) ^ (j + 1) else 0

/-- Expected weight of a newborn event at time `x` (in resident periods)
against a resident of uniform residual age. -/
noncomputable def phaseWeight (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ ⌊x⌋₊ * (1 - (x - (⌊x⌋₊ : ℝ)) / 2)

/-- Probability that a newborn of period ratio `ρ = τ_f / τ_s` replaces a
resident sampled at uniform phase. -/
noncomputable def invasionProbability (ρ : ℝ) : ℝ :=
  ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * phaseWeight (((m : ℝ) + 1) * ρ)

/-! ### Geometric series -/

/-- The shifted geometric series `∑ r^(m+1)` has sum `r / (1 - r)`. -/
private theorem hasSum_geometric_succ {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun m : ℕ => r ^ (m + 1)) (r / (1 - r)) := by
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_left r
  simpa only [pow_succ', div_eq_mul_inv] using h

/-- The shifted geometric series of ratio one half is summable. -/
private theorem summable_half_succ : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) :=
  (hasSum_geometric_succ (by norm_num) (by norm_num)).summable

/-- The shifted geometric series of ratio one half has sum one. -/
private theorem tsum_half_succ : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) = 1 := by
  rw [(hasSum_geometric_succ (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).tsum_eq]
  norm_num

/-! ### Rank weights -/

/-- Each rank-weight term is nonnegative. -/
private theorem rankTerm_nonneg (I : ℕ → Bool) (j : ℕ) :
    0 ≤ (if I j then (1 / 2 : ℝ) ^ (j + 1) else 0) := by
  split_ifs
  · positivity
  · exact le_rfl

/-- The rank-weight series is summable. -/
private theorem rankTerm_summable (I : ℕ → Bool) :
    Summable (fun j : ℕ => if I j then (1 / 2 : ℝ) ^ (j + 1) else 0) := by
  refine Summable.of_nonneg_of_le (rankTerm_nonneg I) (fun j => ?_) summable_half_succ
  split_ifs
  · exact le_rfl
  · positivity

/-- Suppose the newborn owns the first prospective division and at least one of the next two.
With zero-based ranks this means `I(0)` and either `I(1)` or `I(2)` are true. Then
`rankWeight(I) ≥ 5/8`. Applying the bound to synchronized newborns requires a separate
timing argument to establish that order. -/
theorem synchronized_newborn_advantage (I : ℕ → Bool) (h0 : I 0 = true)
    (h12 : I 1 = true ∨ I 2 = true) : 5 / 8 ≤ rankWeight I := by
  have h := (rankTerm_summable I).sum_le_tsum (Finset.range 3)
    (fun j _ => rankTerm_nonneg I j)
  have e0 : (if I 0 then (1 / 2 : ℝ) ^ (0 + 1) else 0) = 1 / 2 := by
    rw [ite_eq_left h0]; norm_num
  have n1 := rankTerm_nonneg I 1
  have n2 := rankTerm_nonneg I 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, e0] at h
  unfold rankWeight
  rcases h12 with h1 | h2
  · have e1 : (if I 1 then (1 / 2 : ℝ) ^ (1 + 1) else 0) = 1 / 4 := by
      rw [ite_eq_left h1]; norm_num
    linarith
  · have e2 : (if I 2 then (1 / 2 : ℝ) ^ (2 + 1) else 0) = 1 / 8 := by
      rw [ite_eq_left h2]; norm_num
    linarith

/-- If the resident owns the first and third prospective divisions, then the newborn's
encounter weight is at most `3/8`. In zero-based indexing the hypotheses are `I(0) = I(2) =
false`. -/
theorem aged_resident_reversal (I : ℕ → Bool) (h0 : I 0 = false)
    (h2 : I 2 = false) : rankWeight I ≤ 3 / 8 := by
  have hc := synchronized_newborn_advantage (fun j => !I j) (by simp [h0])
    (Or.inr (by simp [h2]))
  have hadd : rankWeight I + rankWeight (fun j => !I j) = 1 := by
    unfold rankWeight
    rw [← (rankTerm_summable I).tsum_add (rankTerm_summable fun j => !I j)]
    have ht : ∀ j : ℕ, ((if I j then (1 / 2 : ℝ) ^ (j + 1) else 0) +
        if (!I j) = true then (1 / 2 : ℝ) ^ (j + 1) else 0) = (1 / 2 : ℝ) ^ (j + 1) := by
      intro j
      cases I j <;> simp
    rw [tsum_congr ht]
    exact tsum_half_succ
  linarith

/-! ### The phase weight -/

/-- For nonpositive arguments the phase weight is `1 - x / 2`. -/
private theorem phaseWeight_of_nonpos {x : ℝ} (hx : x ≤ 0) : phaseWeight x = 1 - x / 2 := by
  unfold phaseWeight
  rw [Nat.floor_of_nonpos hx]
  simp

/-- Affine representation of the phase weight on the closed interval `[n, n + 1]`. -/
private theorem phaseWeight_affine (n : ℕ) {x : ℝ} (h1 : (n : ℝ) ≤ x) (h2 : x ≤ n + 1) :
    phaseWeight x = (1 / 2 : ℝ) ^ n * (1 - (x - n) / 2) := by
  have hx : 0 ≤ x := le_trans (Nat.cast_nonneg n) h1
  rcases lt_or_eq_of_le h2 with h | h
  · have hf : ⌊x⌋₊ = n := (Nat.floor_eq_iff hx).mpr ⟨h1, h⟩
    unfold phaseWeight
    rw [hf]
  · have hf : ⌊x⌋₊ = n + 1 := by
      rw [h]
      exact_mod_cast Nat.floor_natCast (R := ℝ) (n + 1)
    unfold phaseWeight
    rw [hf, h]
    push_cast
    ring

/-- Two-sided bound of the phase weight by powers of one half. -/
private theorem phaseWeight_bounds {x : ℝ} (hx : 0 ≤ x) :
    (1 / 2 : ℝ) ^ (⌊x⌋₊ + 1) < phaseWeight x ∧ phaseWeight x ≤ (1 / 2 : ℝ) ^ ⌊x⌋₊ := by
  have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have h2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ ⌊x⌋₊ := by positivity
  unfold phaseWeight
  constructor
  · rw [pow_succ]
    exact mul_lt_mul_of_pos_left (by linarith) hp
  · exact mul_le_of_le_one_right hp.le (by linarith)

/-- The phase weight is positive on the nonnegative half-line. -/
private theorem phaseWeight_pos {x : ℝ} (hx : 0 ≤ x) : 0 < phaseWeight x :=
  lt_trans (by positivity) (phaseWeight_bounds hx).1

/-- The phase weight is at most one on the nonnegative half-line. -/
private theorem phaseWeight_le_one {x : ℝ} (hx : 0 ≤ x) : phaseWeight x ≤ 1 :=
  le_trans (phaseWeight_bounds hx).2 (pow_le_one₀ (by norm_num) (by norm_num))

/-- The phase weight is strictly decreasing on the nonnegative half-line. -/
private theorem phaseWeight_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    phaseWeight y < phaseWeight x := by
  have hy : 0 ≤ y := hx.trans hxy.le
  have hfl : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy.le
  rcases Nat.eq_or_lt_of_le hfl with he | hl
  · have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ ⌊x⌋₊ := by positivity
    unfold phaseWeight
    rw [← he]
    exact mul_lt_mul_of_pos_left (by linarith) hp
  · calc phaseWeight y ≤ (1 / 2 : ℝ) ^ ⌊y⌋₊ := (phaseWeight_bounds hy).2
      _ ≤ (1 / 2 : ℝ) ^ (⌊x⌋₊ + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
      _ < phaseWeight x := (phaseWeight_bounds hx).1

/-- The affine pieces of the phase weight are continuous. -/
private theorem affinePiece_continuous (n : ℕ) :
    Continuous (fun x : ℝ => (1 / 2 : ℝ) ^ n * (1 - (x - n) / 2)) := by
  fun_prop

/-- The phase weight is continuous. -/
private theorem phaseWeight_continuous : Continuous phaseWeight := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · -- left continuity
    rcases le_or_gt a 0 with ha | ha
    · have hc : Continuous (fun x : ℝ => 1 - x / 2) := by fun_prop
      exact hc.continuousWithinAt.congr
        (fun y hy => phaseWeight_of_nonpos (le_trans hy ha)) (phaseWeight_of_nonpos ha)
    · obtain ⟨n, hn⟩ : ∃ n, ⌈a⌉₊ = n + 1 :=
        Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr ha).ne'
      have h1 : (n : ℝ) < a := Nat.lt_ceil.mp (by omega)
      have h2 : a ≤ n + 1 := by
        have := Nat.le_ceil a
        rw [hn] at this
        exact_mod_cast this
      refine (affinePiece_continuous n).continuousWithinAt.congr_of_eventuallyEq ?_
        (phaseWeight_affine n h1.le h2)
      filter_upwards [Icc_mem_nhdsLE h1] with y hy
      exact phaseWeight_affine n hy.1 (hy.2.trans h2)
  · -- right continuity
    rcases lt_or_ge a 0 with ha | ha
    · have hc : Continuous (fun x : ℝ => 1 - x / 2) := by fun_prop
      refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (phaseWeight_of_nonpos ha.le)
      filter_upwards [Icc_mem_nhdsGE ha] with y hy
      exact phaseWeight_of_nonpos hy.2
    · have h1 : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha
      have h2 : a < ⌊a⌋₊ + 1 := Nat.lt_floor_add_one a
      refine (affinePiece_continuous ⌊a⌋₊).continuousWithinAt.congr_of_eventuallyEq ?_
        (phaseWeight_affine ⌊a⌋₊ h1 h2.le)
      filter_upwards [Icc_mem_nhdsGE h2] with y hy
      exact phaseWeight_affine ⌊a⌋₊ (h1.trans hy.1) hy.2

/-- Shifting the argument by a natural number multiplies the phase weight by
the corresponding power of one half. -/
private theorem phaseWeight_add_nat {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    phaseWeight (x + k) = (1 / 2 : ℝ) ^ k * phaseWeight x := by
  unfold phaseWeight
  rw [Nat.floor_add_natCast hx]
  push_cast
  ring

/-! ### The invasion series -/

/-- Each term of the invasion series is nonnegative. -/
private theorem invasionTerm_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) :
    0 ≤ (1 / 2 : ℝ) ^ (m + 1) * phaseWeight (((m : ℝ) + 1) * ρ) :=
  mul_nonneg (by positivity) (phaseWeight_pos (by positivity)).le

/-- Each term of the invasion series is bounded by the geometric term. -/
private theorem invasionTerm_le {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) :
    (1 / 2 : ℝ) ^ (m + 1) * phaseWeight (((m : ℝ) + 1) * ρ) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
  mul_le_of_le_one_right (by positivity) (phaseWeight_le_one (by positivity))

/-- The series defining the invasion probability is summable at every nonnegative period
ratio. -/
theorem invasion_series_summable (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1) * phaseWeight (((m : ℝ) + 1) * ρ)) :=
  Summable.of_nonneg_of_le (invasionTerm_nonneg hρ) (invasionTerm_le hρ) summable_half_succ

/-- The invasion probability is strictly decreasing on the interval of nonnegative period
ratios. -/
theorem invasion_strictAnti : StrictAntiOn invasionProbability (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) ≤ a := ha
  have hb' : (0 : ℝ) ≤ b := hb
  unfold invasionProbability
  refine Summable.tsum_lt_tsum (i := 0) (fun m => ?_) ?_
    (invasion_series_summable b hb') (invasion_series_summable a ha')
  · have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    exact mul_le_mul_of_nonneg_left
      (phaseWeight_lt (by positivity) (mul_lt_mul_of_pos_left hab hm)).le (by positivity)
  · have hm : (0 : ℝ) < ((0 : ℕ) : ℝ) + 1 := by norm_num
    exact mul_lt_mul_of_pos_left
      (phaseWeight_lt (mul_nonneg hm.le ha') (mul_lt_mul_of_pos_left hab hm)) (by positivity)

/-- The invasion probability is continuous on the interval of nonnegative period ratios. -/
theorem invasion_continuous : ContinuousOn invasionProbability (Set.Ici 0) := by
  unfold invasionProbability
  refine continuousOn_tsum (u := fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) (fun m => ?_)
    summable_half_succ (fun m ρ hρ => ?_)
  · have hc : Continuous
        (fun ρ : ℝ => (1 / 2 : ℝ) ^ (m + 1) * phaseWeight (((m : ℝ) + 1) * ρ)) :=
      continuous_const.mul (phaseWeight_continuous.comp (continuous_const.mul continuous_id))
    exact hc.continuousOn
  · have hρ' : (0 : ℝ) ≤ ρ := hρ
    rw [Real.norm_eq_abs, abs_of_nonneg (invasionTerm_nonneg hρ' m)]
    exact invasionTerm_le hρ' m

/-- A summable sequence that reproduces itself up to a factor `c` after `p`
steps has sum determined by its first `p` terms. -/
private theorem periodic_tsum {f : ℕ → ℝ} (p : ℕ) (c : ℝ) (hf : Summable f)
    (hper : ∀ m, f (m + p) = c * f m) :
    (1 - c) * ∑' m, f m = ∑ i ∈ Finset.range p, f i := by
  have h := hf.sum_add_tsum_nat_add p
  simp_rw [hper] at h
  rw [tsum_mul_left] at h
  linarith

/-- Value of the invasion probability at period ratio zero. -/
private theorem invasion_value_zero : invasionProbability 0 = 1 := by
  unfold invasionProbability
  have h0 : phaseWeight 0 = 1 := by
    rw [phaseWeight_of_nonpos le_rfl]; norm_num
  simp only [mul_zero, h0, mul_one]
  exact tsum_half_succ

/-- Value of the invasion probability at period ratio one. -/
private theorem invasion_value_one : invasionProbability 1 = 1 / 3 := by
  unfold invasionProbability
  have ht : ∀ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * phaseWeight (((m : ℝ) + 1) * 1) =
      (1 / 4 : ℝ) ^ (m + 1) := by
    intro m
    rw [mul_one, phaseWeight_affine m (by linarith) le_rfl]
    have : (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
    rw [this, mul_pow]
    ring
  simp_rw [ht]
  rw [(hasSum_geometric_succ (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).tsum_eq]
  norm_num

/-- Value of the invasion probability at period ratio `3/5`. -/
private theorem invasion_value_three_fifths : invasionProbability (3 / 5) = 661 / 1275 := by
  unfold invasionProbability
  have hper : ∀ m : ℕ,
      (1 / 2 : ℝ) ^ (m + 5 + 1) * phaseWeight ((((m + 5 : ℕ) : ℝ) + 1) * (3 / 5)) =
        (1 / 2 : ℝ) ^ 8 * ((1 / 2 : ℝ) ^ (m + 1) * phaseWeight (((m : ℝ) + 1) * (3 / 5))) := by
    intro m
    have e : (((m + 5 : ℕ) : ℝ) + 1) * (3 / 5) = ((m : ℝ) + 1) * (3 / 5) + ((3 : ℕ) : ℝ) := by
      push_cast; ring
    rw [e, phaseWeight_add_nat (by positivity)]
    ring
  have h := periodic_tsum 5 ((1 / 2 : ℝ) ^ 8)
    (invasion_series_summable (3 / 5) (by norm_num)) hper
  have v0 : phaseWeight ((((0 : ℕ) : ℝ) + 1) * (3 / 5)) = 7 / 10 := by
    rw [phaseWeight_affine 0 (by norm_num) (by norm_num)]; norm_num
  have v1 : phaseWeight ((((1 : ℕ) : ℝ) + 1) * (3 / 5)) = 9 / 20 := by
    rw [phaseWeight_affine 1 (by norm_num) (by norm_num)]; norm_num
  have v2 : phaseWeight ((((2 : ℕ) : ℝ) + 1) * (3 / 5)) = 3 / 10 := by
    rw [phaseWeight_affine 1 (by norm_num) (by norm_num)]; norm_num
  have v3 : phaseWeight ((((3 : ℕ) : ℝ) + 1) * (3 / 5)) = 1 / 5 := by
    rw [phaseWeight_affine 2 (by norm_num) (by norm_num)]; norm_num
  have v4 : phaseWeight ((((4 : ℕ) : ℝ) + 1) * (3 / 5)) = 1 / 8 := by
    rw [phaseWeight_affine 2 (by norm_num) (by norm_num)]; norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    v0, v1, v2, v3, v4] at h
  norm_num at h
  linarith

/-- Value of the invasion probability at period ratio `2/3`. -/
private theorem invasion_value_two_thirds : invasionProbability (2 / 3) = 15 / 31 := by
  unfold invasionProbability
  have hper : ∀ m : ℕ,
      (1 / 2 : ℝ) ^ (m + 3 + 1) * phaseWeight ((((m + 3 : ℕ) : ℝ) + 1) * (2 / 3)) =
        (1 / 2 : ℝ) ^ 5 * ((1 / 2 : ℝ) ^ (m + 1) * phaseWeight (((m : ℝ) + 1) * (2 / 3))) := by
    intro m
    have e : (((m + 3 : ℕ) : ℝ) + 1) * (2 / 3) = ((m : ℝ) + 1) * (2 / 3) + ((2 : ℕ) : ℝ) := by
      push_cast; ring
    rw [e, phaseWeight_add_nat (by positivity)]
    ring
  have h := periodic_tsum 3 ((1 / 2 : ℝ) ^ 5)
    (invasion_series_summable (2 / 3) (by norm_num)) hper
  have v0 : phaseWeight ((((0 : ℕ) : ℝ) + 1) * (2 / 3)) = 2 / 3 := by
    rw [phaseWeight_affine 0 (by norm_num) (by norm_num)]; norm_num
  have v1 : phaseWeight ((((1 : ℕ) : ℝ) + 1) * (2 / 3)) = 5 / 12 := by
    rw [phaseWeight_affine 1 (by norm_num) (by norm_num)]; norm_num
  have v2 : phaseWeight ((((2 : ℕ) : ℝ) + 1) * (2 / 3)) = 1 / 4 := by
    rw [phaseWeight_affine 1 (by norm_num) (by norm_num)]; norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, v0, v1, v2] at h
  norm_num at h
  linarith

/-- Exact values. At equal periods a newborn wins one encounter in three. -/
theorem invasion_values :
    invasionProbability 0 = 1 ∧ invasionProbability (3 / 5) = 661 / 1275 ∧
      invasionProbability (2 / 3) = 15 / 31 ∧ invasionProbability 1 = 1 / 3 :=
  ⟨invasion_value_zero, invasion_value_three_fifths, invasion_value_two_thirds,
    invasion_value_one⟩

/-- There is a threshold `ρ_*` strictly between `3/5` and `2/3` at which the invasion
probability equals one half. For every period ratio `ρ ≥ 0`, the invasion probability exceeds
one half exactly when `ρ < ρ_*`. -/
theorem invasion_threshold :
    ∃ ρs : ℝ, 3 / 5 < ρs ∧ ρs < 2 / 3 ∧ invasionProbability ρs = 1 / 2 ∧
      ∀ ρ : ℝ, 0 ≤ ρ → (1 / 2 < invasionProbability ρ ↔ ρ < ρs) := by
  have hcont : ContinuousOn invasionProbability (Set.Icc (3 / 5 : ℝ) (2 / 3)) :=
    invasion_continuous.mono (fun x hx => le_trans (by norm_num) hx.1)
  have hmem : (1 / 2 : ℝ) ∈
      Set.Icc (invasionProbability (2 / 3)) (invasionProbability (3 / 5)) := by
    rw [invasion_value_two_thirds, invasion_value_three_fifths]
    constructor <;> norm_num
  obtain ⟨ρs, hρs, hval⟩ := intermediate_value_Icc' (by norm_num) hcont hmem
  have hpos : (0 : ℝ) ≤ ρs := le_trans (by norm_num) hρs.1
  have hne1 : (3 / 5 : ℝ) ≠ ρs := by
    intro h
    rw [← h, invasion_value_three_fifths] at hval
    norm_num at hval
  have hne2 : ρs ≠ (2 / 3 : ℝ) := by
    intro h
    rw [h, invasion_value_two_thirds] at hval
    norm_num at hval
  refine ⟨ρs, lt_of_le_of_ne hρs.1 hne1, lt_of_le_of_ne hρs.2 hne2, hval, fun ρ hρ => ?_⟩
  constructor
  · intro h
    by_contra hcon
    have hle : invasionProbability ρ ≤ invasionProbability ρs :=
      invasion_strictAnti.antitoneOn hpos hρ (not_lt.mp hcon)
    linarith
  · intro h
    have := invasion_strictAnti hρ hpos h
    linarith

end OriginOfLifeMonograph
