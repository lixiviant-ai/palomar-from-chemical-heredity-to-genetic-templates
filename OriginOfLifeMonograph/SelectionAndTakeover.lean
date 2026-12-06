module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic
public import OriginOfLifeMonograph.InvasionSeries
public import OriginOfLifeMonograph.ThroughputLaw

/-!
# Selection and template takeover

Growth on a perturbed ray, the first-order and finite gain of a single flip,
and the neutral control. The encounter-rank and invasion-series statements are
proved in `InvasionSeries`, the shared-stock and throughput statements in
`ThroughputLaw`; both are imported here so that this module carries the whole
of Section 5.
-/

@[expose] public section

namespace OriginOfLifeMonograph

open Finset

/-- Let `k > 0` be the number of slots and let every signed density satisfy `S_i ≠ 0`. If the
mean of the `P_i` is `p` and each slot satisfies `(b − 2ℓ − P_i − g) S_i + e_i f_i = 0`, then
the growth rate on this perturbed ray is `g = b − 2ℓ − p + (1/k) Σ_i (e_i f_i / S_i)`. -/
theorem perturbed_ray_growth {k : ℕ} (hk : 0 < k) (b ℓ p g : ℝ)
    (P S e f : Fin k → ℝ) (hS : ∀ i, S i ≠ 0)
    (hmean : ∑ i, P i = (k : ℝ) * p)
    (ray : ∀ i, (b - 2 * ℓ - P i - g) * S i + e i * f i = 0) :
    g = (b - 2 * ℓ - p) + (∑ i, e i * f i / S i) / (k : ℝ) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have slot : ∀ i, e i * f i / S i = g - (b - 2 * ℓ) + P i := by
    intro i
    rw [div_eq_iff (hS i)]
    linear_combination ray i
  have total : ∑ i, e i * f i / S i = (k : ℝ) * (g - (b - 2 * ℓ)) + (k : ℝ) * p := by
    rw [Finset.sum_congr rfl (fun i _ => slot i), Finset.sum_add_distrib, hmean,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [total]
  field_simp
  ring

/-- For an integer slot count `k > 0` and parameters `0 < s < p < b`, put `x = (p+s)/2` and
`y = (p−s)/2`. The displayed first-order flip coefficient `[x(b−x) + y(b−y)]/(k s)` is
strictly positive. -/
theorem flip_coefficient_pos (k : ℕ) (hk : 0 < k) (b p s : ℝ)
    (hs : 0 < s) (hsp : s < p) (hpb : p < b) :
    0 < ((p + s) / 2 * (b - (p + s) / 2) + (p - s) / 2 * (b - (p - s) / 2)) /
      ((k : ℝ) * s) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  apply div_pos _ (mul_pos hk' hs)
  have h1 : 0 < (p + s) / 2 * (b - (p + s) / 2) :=
    mul_pos (by linarith) (by linarith)
  have h2 : 0 < (p - s) / 2 * (b - (p - s) / 2) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- Let `e > 0` and `gap(0) = 0`. If the growth-rate gap is continuous on `[0,e]`,
differentiable on `(0,e)`, and its derivative is at least `c/2` throughout `(0,e)`, then
`gap(e) ≥ c e / 2`. -/
theorem flip_gain (gap : ℝ → ℝ) {e c : ℝ} (he : 0 < e) (zero : gap 0 = 0)
    (hc : ContinuousOn gap (Set.Icc 0 e))
    (hd : DifferentiableOn ℝ gap (Set.Ioo 0 e))
    (bound : ∀ t ∈ Set.Ioo 0 e, c / 2 ≤ deriv gap t) :
    c * e / 2 ≤ gap e := by
  obtain ⟨t, ht, hmv⟩ := exists_deriv_eq_slope gap he hc hd
  have hb := bound t ht
  rw [hmv, zero, sub_zero, sub_zero, le_div_iff₀ he] at hb
  linarith

/-- Expectation of a score on binary words under independent bits with
success probabilities `ps`. -/
def cubeExpected : List ℝ → (List Bool → ℝ) → ℝ
  | [], f => f []
  | p :: ps, f =>
      (1 - p) * cubeExpected ps (fun w => f (false :: w)) +
        p * cubeExpected ps (fun w => f (true :: w))

/-- Consider two independent-bit laws with `0 ≤ p_i ≤ q_i ≤ 1` at every coordinate. If `f(u) ≤
g(v)` whenever `u ≤ v` coordinatewise, then the mean of `f` under `p` is at most the mean
of `g` under `q`. For a neutral lineage this comparison applies when the descendant bit
probabilities satisfy that ordering and the scores satisfy the stated inequality, as with
the same increasing score in both generations. -/
theorem cube_expected_order {ps qs : List ℝ}
    (params : List.Forall₂ (fun a b : ℝ => 0 ≤ a ∧ a ≤ b ∧ b ≤ 1) ps qs)
    (f g : List Bool → ℝ)
    (scores : ∀ u v, List.Forall₂ (fun x y : Bool => x ≤ y) u v → f u ≤ g v) :
    cubeExpected ps f ≤ cubeExpected qs g := by
  induction params generalizing f g with
  | nil => exact scores [] [] .nil
  | @cons a b as bs head _ ih =>
    let F (x : Bool) := cubeExpected as (fun w => f (x :: w))
    let G (x : Bool) := cubeExpected bs (fun w => g (x :: w))
    have couple (x y : Bool) (hxy : x ≤ y) : F x ≤ G y :=
      ih _ _ (fun u v huv => scores _ _ (.cons hxy huv))
    have h00 := sub_nonneg.mpr (couple false false le_rfl)
    have h01 := sub_nonneg.mpr (couple false true (by decide))
    have h11 := sub_nonneg.mpr (couple true true le_rfl)
    change (1 - a) * F false + a * F true ≤ (1 - b) * G false + b * G true
    nlinarith only [mul_nonneg (sub_nonneg.mpr head.2.2) h00,
      mul_nonneg (sub_nonneg.mpr head.2.1) h01, mul_nonneg head.1 h11]

end OriginOfLifeMonograph
