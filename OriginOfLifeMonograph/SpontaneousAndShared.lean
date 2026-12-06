module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic

/-!
# Section 3. Emergence and shared-volume heredity

The geometric-mean energy identity, uniform word selection, the linear return
in a shared volume, and conditional sufficient and necessary copy bounds.
-/

@[expose] public section

namespace OriginOfLifeMonograph

open Finset

/-- Resident production of a slot in normalized shared-volume variables:
`F = b P + 2h - H P² + J S²`. -/
noncomputable def slotFlux (b h P S : ℝ) : ℝ :=
  b * P + 2 * h - (h + 1) / 2 * P ^ 2 + (h - 1) / 2 * S ^ 2

/-- Instantaneous growth rate of total mass, `g = mean(F) / p`. -/
noncomputable def growthRate {k : ℕ} (b h p : ℝ) (P S : Fin k → ℝ) : ℝ :=
  (∑ i, slotFlux b h (P i) (S i)) / ((k : ℝ) * p)

/-- Geometric mean `ζ = (∏ S_i)^(1/k)` of positive signed densities. -/
noncomputable def geomMean {k : ℕ} (S : Fin k → ℝ) : ℝ :=
  Real.exp ((∑ i, Real.log (S i)) / (k : ℝ))

/-- The normalized energy `½ mean(A²) + (J/2) mean(V²)` with
`A_i = (P_i - p)/ζ` and `V_i = S_i/ζ`. -/
noncomputable def normalizedEnergy {k : ℕ} (h p : ℝ) (P S : Fin k → ℝ) : ℝ :=
  (∑ i, (((P i - p) / geomMean S) ^ 2 / 2 + (h - 1) / 4 * (S i / geomMean S) ^ 2)) /
    (k : ℝ)

/-- Take `k ≥ 1`, `mean(P_i) = p > 0` and positive signed densities `S_i` at the time of
evaluation. With `F_i` the slot production and `g = mean(F_i)/p`, suppose `dP_i/dt = F_i −
gP_i` and `dS_i/dt = (b−2ℓ−P_i−g)S_i`. Set `H = (h+1)/2`, `J = (h−1)/2` and `A_i =
(P_i−p)/(geometric mean of S)`. The shared-volume energy has first derivative `dE/dt =
−mean((H P_i + J p − 2ℓ) A_i²)`. This gives `dE/dt ≤ 0` if all the displayed coefficients
are nonnegative. -/
theorem geometric_mean_dissipation {k : ℕ} (hk : 0 < k) (b h ℓ p : ℝ) (hp : 0 < p)
    (P S : Fin k → ℝ → ℝ) (t : ℝ)
    (hS : ∀ i, 0 < S i t) (hmean : ∑ i, P i t = (k : ℝ) * p)
    (hP' : ∀ i, HasDerivAt (P i)
      (slotFlux b h (P i t) (S i t) -
        growthRate b h p (fun j => P j t) (fun j => S j t) * P i t) t)
    (hS' : ∀ i, HasDerivAt (S i)
      ((b - 2 * ℓ - P i t - growthRate b h p (fun j => P j t) (fun j => S j t)) *
        S i t) t) :
    HasDerivAt (fun s => normalizedEnergy h p (fun j => P j s) (fun j => S j s))
      (-(∑ i, ((h + 1) / 2 * P i t + (h - 1) / 2 * p - 2 * ℓ) *
          ((P i t - p) / geomMean (fun j => S j t)) ^ 2) / (k : ℝ)) t := by
  have _ := hp
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  set g := growthRate b h p (fun j => P j t) (fun j => S j t) with hg
  set Z := geomMean (fun j => S j t) with hZdef
  have hZ : 0 < Z := Real.exp_pos _
  -- derivative of the geometric mean
  have hζ : HasDerivAt (fun s => geomMean (fun j => S j s)) (Z * (b - 2 * ℓ - p - g)) t := by
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        HasDerivAt (fun s => Real.log (S i s)) (b - 2 * ℓ - P i t - g) t := by
      intro i _
      refine ((hS' i).log (hS i).ne').congr_deriv ?_
      exact mul_div_cancel_right₀ _ (hS i).ne'
    have hs : ∑ i, (b - 2 * ℓ - P i t - g) = (k : ℝ) * (b - 2 * ℓ - p - g) := by
      have e : ∑ i : Fin k, (b - 2 * ℓ - P i t - g) = ∑ i : Fin k, ((b - 2 * ℓ - g) - P i t) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      rw [e, Finset.sum_sub_distrib, hmean, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    have h3 := ((HasDerivAt.fun_sum h1).div_const (k : ℝ)).exp
    refine h3.congr_deriv ?_
    rw [hs, mul_div_cancel_left₀ _ hk0]
    rfl
  -- per-slot derivative in closed form
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      HasDerivAt (fun s => ((P i s - p) / geomMean (fun j => S j s)) ^ 2 / 2 +
          (h - 1) / 4 * (S i s / geomMean (fun j => S j s)) ^ 2)
        (-(((h + 1) / 2 * P i t + (h - 1) / 2 * p - 2 * ℓ) * ((P i t - p) / Z) ^ 2) +
          (P i t - p) *
            ((2 * h + b * p - p ^ 2 - g * p - (h - 1) / 2 * p ^ 2) / Z ^ 2)) t := by
    intro i _
    have hA : HasDerivAt (fun s => (P i s - p) / geomMean (fun j => S j s))
        (((slotFlux b h (P i t) (S i t) - g * P i t) * Z -
          (P i t - p) * (Z * (b - 2 * ℓ - p - g))) / Z ^ 2) t :=
      ((hP' i).sub_const p).div hζ hZ.ne'
    have hV : HasDerivAt (fun s => S i s / geomMean (fun j => S j s))
        (((b - 2 * ℓ - P i t - g) * S i t * Z -
          S i t * (Z * (b - 2 * ℓ - p - g))) / Z ^ 2) t :=
      (hS' i).div hζ hZ.ne'
    have hA2 : HasDerivAt (fun s => ((P i s - p) / geomMean (fun j => S j s)) ^ 2)
        (((P i t - p) / Z) * (((slotFlux b h (P i t) (S i t) - g * P i t) * Z -
          (P i t - p) * (Z * (b - 2 * ℓ - p - g))) / Z ^ 2) +
         (((slotFlux b h (P i t) (S i t) - g * P i t) * Z -
          (P i t - p) * (Z * (b - 2 * ℓ - p - g))) / Z ^ 2) * ((P i t - p) / Z)) t := by
      have := hA.mul hA
      simp only [← pow_two] at this
      refine this.congr_deriv ?_
      ring
    have hV2 : HasDerivAt (fun s => (S i s / geomMean (fun j => S j s)) ^ 2)
        ((S i t / Z) * (((b - 2 * ℓ - P i t - g) * S i t * Z -
          S i t * (Z * (b - 2 * ℓ - p - g))) / Z ^ 2) +
         (((b - 2 * ℓ - P i t - g) * S i t * Z -
          S i t * (Z * (b - 2 * ℓ - p - g))) / Z ^ 2) * (S i t / Z)) t := by
      have := hV.mul hV
      simp only [← pow_two] at this
      refine this.congr_deriv ?_
      ring
    refine ((hA2.div_const 2).add (hV2.const_mul ((h - 1) / 4))).congr_deriv ?_
    unfold slotFlux
    field_simp
    ring
  have hsum := (HasDerivAt.fun_sum hf).div_const (k : ℝ)
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hmean,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self, zero_mul,
    add_zero, Finset.sum_neg_distrib]

/-- **Uniform word selection.** A mass on sign words that is invariant under
the group of sign reflections gives every word exactly the fraction `2^(-k)`
of the total. -/
theorem reflection_invariant_uniform (k : ℕ) (mass : (Fin k → Bool) → ℝ)
    (inv : ∀ u w : Fin k → Bool, mass (fun i => xor (u i) (w i)) = mass w)
    (w : Fin k → Bool) :
    mass w = (∑ v, mass v) / (2 : ℝ) ^ k := by
  have hall : ∀ v : Fin k → Bool, mass v = mass w := by
    intro v
    have h1 := inv (fun i => xor (v i) (w i)) w
    have e : (fun i => xor (xor (v i) (w i)) (w i)) = v := by
      funext i
      cases v i <;> cases w i <;> rfl
    rw [e] at h1
    exact h1
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [eq_div_iff h2.ne', Finset.sum_congr rfl (fun v _ => hall v), Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Take the centered-mode linearization `A = [[−L, 2q], [−q, 0]]` as input, with `L > 0` and
`q ≠ 0`. For `Q = [[3q², −Lq], [−Lq, 6q²+L²]]`, the calculation gives `AᵀQ + QA = −4Lq² I`.
The quadratic form of `Q` is positive on every nonzero vector and the coefficient `4Lq²` is
positive. Thus along this linear system the quadratic energy decreases for every nonzero
mode. -/
theorem centered_mode_lyapunov (L q : ℝ) (hL : 0 < L) (hq : q ≠ 0) :
    (!![-L, 2 * q; -q, 0] : Matrix (Fin 2) (Fin 2) ℝ).transpose *
          !![3 * q ^ 2, -(L * q); -(L * q), 6 * q ^ 2 + L ^ 2] +
        !![3 * q ^ 2, -(L * q); -(L * q), 6 * q ^ 2 + L ^ 2] *
          !![-L, 2 * q; -q, 0] =
      (-(4 * L * q ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (∀ U V : ℝ, (U, V) ≠ (0, 0) →
      0 < 3 * q ^ 2 * U ^ 2 - 2 * L * q * U * V + (6 * q ^ 2 + L ^ 2) * V ^ 2) ∧
    0 < 4 * L * q ^ 2 := by
  have hq2 : 0 < q ^ 2 := lt_of_le_of_ne (sq_nonneg q) (pow_ne_zero 2 hq).symm
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro U V hUV
    by_cases hV : V = 0
    · subst hV
      have hU : U ≠ 0 := by
        rintro rfl
        exact hUV rfl
      have hU2 : 0 < U ^ 2 := lt_of_le_of_ne (sq_nonneg U) (pow_ne_zero 2 hU).symm
      nlinarith [mul_pos hq2 hU2]
    · have hV2 : 0 < V ^ 2 := lt_of_le_of_ne (sq_nonneg V) (pow_ne_zero 2 hV).symm
      nlinarith [mul_pos hq2 hV2, sq_nonneg (q * U - L * V),
        mul_nonneg hq2.le (sq_nonneg U)]
  · nlinarith [mul_pos hL hq2]

/-- Let `k, T` be positive integers, `C, δ > 0`, and `c, M` real. Suppose `fail(0) = 0` and
`fail(n+1) ≤ fail(n) + C k exp(−cM)` for every `n`. If `log(C k T/δ) ≤ cM`, then `fail(T) ≤
δ`. Applying this to cumulative mission failure requires the per-division bound. -/
theorem mission_copy_budget (fail : ℕ → ℝ) (C c M δ : ℝ) (k T : ℕ)
    (hC : 0 < C) (hk : 0 < k) (hT : 0 < T) (hδ : 0 < δ)
    (zero : fail 0 = 0)
    (step : ∀ n, fail (n + 1) ≤ fail n + C * k * Real.exp (-c * M))
    (budget : Real.log (C * k * T / δ) ≤ c * M) :
    fail T ≤ δ := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hind : ∀ n : ℕ, fail n ≤ n * (C * k * Real.exp (-c * M)) := by
    intro n
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      have := step n
      push_cast
      linarith
  have hpos : 0 < C * k * T / δ := by positivity
  have h1 : Real.exp (-c * M) ≤ δ / (C * k * T) := by
    have hle : -c * M ≤ -Real.log (C * k * T / δ) := by linarith
    calc Real.exp (-c * M) ≤ Real.exp (-Real.log (C * k * T / δ)) :=
          Real.exp_le_exp.mpr hle
      _ = δ / (C * k * T) := by rw [Real.exp_neg, Real.exp_log hpos, inv_div]
  have h2 := hind T
  have h3 : (T : ℝ) * (C * k * (δ / (C * k * T))) = δ := by
    field_simp
  have hCk : 0 < C * k := by positivity
  have h4 : (T : ℝ) * (C * k * Real.exp (-c * M)) ≤ T * (C * k * (δ / (C * k * T))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCk.le) hT'.le
  linarith

/-- A fair allotment of `n` molecules leaves a given daughter empty in exactly
one of the `2^n` cases. -/
theorem nonempty_allocations (n : ℕ) :
    ((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.Nonempty)).card =
      2 ^ n - 1 := by
  have e : (Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.Nonempty) =
      (Finset.univ : Finset (Finset (Fin n))).erase ∅ := by
    ext a
    simp [Finset.nonempty_iff_ne_empty]
  rw [e, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

/-- `(1/2)^n` as an exponential. -/
private theorem half_pow_eq_exp (n : ℕ) :
    (1 / 2 : ℝ) ^ n = Real.exp (-(Real.log 2 * (n : ℝ))) := by
  rw [show -(Real.log 2 * (n : ℝ)) = (n : ℝ) * (-Real.log 2) by ring, Real.exp_nat_mul,
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

/-- For `k > 0` slots with natural counts `n_i` totaling at most `2kM + 1`, where `M` is a
natural number, the product `∏_i (1 − 2^(−n_i))` is at most `exp(−k 2^(−(2M+1/k)))`. Under
independent fair allocation of molecules, the product is the probability that a given
daughter receives at least one molecule from each slot. -/
theorem slot_survival_bound {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ) (M : ℕ)
    (hn : ∑ i, n i ≤ 2 * k * M + 1) :
    ∏ i, (1 - (1 / 2 : ℝ) ^ (n i)) ≤
      Real.exp (-(k : ℝ) * (2 : ℝ) ^ (-(2 * (M : ℝ) + 1 / (k : ℝ)))) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : (∑ i, (n i : ℝ)) ≤ 2 * k * M + 1 := by exact_mod_cast hn
  have hJ := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Fin k => (1 : ℝ) / k)
    (p := fun i => -(Real.log 2 * (n i : ℝ))) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div, div_self hk'.ne'])
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  have hsum : ∑ i, -(Real.log 2 * (n i : ℝ)) = -(Real.log 2 * ∑ i, (n i : ℝ)) := by
    rw [Finset.sum_neg_distrib, Finset.mul_sum]
  have hexp : Real.exp (Real.log 2 * (-(2 * (M : ℝ) + 1 / (k : ℝ)))) ≤
      Real.exp (1 / (k : ℝ) * ∑ i, -(Real.log 2 * (n i : ℝ))) := by
    apply Real.exp_le_exp.mpr
    rw [hsum]
    have hc : (2 * (M : ℝ) + 1 / (k : ℝ)) * k = 2 * k * M + 1 := by
      rw [add_mul, one_div, inv_mul_cancel₀ hk'.ne']
      ring
    have hdiv : (∑ i, (n i : ℝ)) / k ≤ 2 * (M : ℝ) + 1 / (k : ℝ) := by
      rw [div_le_iff₀ hk', hc]
      exact hN
    have e : 1 / (k : ℝ) * -(Real.log 2 * ∑ i, (n i : ℝ)) =
        -(Real.log 2 * ((∑ i, (n i : ℝ)) / k)) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hdiv hl.le]
  calc ∏ i, (1 - (1 / 2 : ℝ) ^ (n i))
      ≤ ∏ i, Real.exp (-(1 / 2 : ℝ) ^ (n i)) := by
        apply Finset.prod_le_prod₀
        · intro i _
          have : (1 / 2 : ℝ) ^ (n i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        · intro i _
          have := Real.add_one_le_exp (-(1 / 2 : ℝ) ^ (n i))
          linarith
    _ = Real.exp (∑ i, -(1 / 2 : ℝ) ^ (n i)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (-(k : ℝ) * (2 : ℝ) ^ (-(2 * (M : ℝ) + 1 / (k : ℝ)))) := by
        apply Real.exp_le_exp.mpr
        rw [Finset.sum_neg_distrib, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h5 : ∑ i, (1 / 2 : ℝ) ^ (n i) = ∑ i, Real.exp (-(Real.log 2 * (n i : ℝ))) :=
          Finset.sum_congr rfl (fun i _ => half_pow_eq_exp (n i))
        rw [h5]
        have h6 := hexp.trans hJ
        have h7 : (k : ℝ) * (1 / (k : ℝ) * ∑ i, Real.exp (-(Real.log 2 * (n i : ℝ)))) =
            ∑ i, Real.exp (-(Real.log 2 * (n i : ℝ))) := by
          rw [← mul_assoc, mul_one_div, div_self hk'.ne', one_mul]
        have h8 := mul_le_mul_of_nonneg_left h6 hk'.le
        rw [h7] at h8
        linarith

/-- For positive integers `k, T`, a natural copy count `M` and `0 < δ < 1`, assume `1−δ ≤
[exp(−k 2^(−(2M+1/k)))]^T`. Then `2M ≥ log₂(kT/[−log(1−δ)]) − 1/k`. For a mission
satisfying both this success bound and the failure recurrence in `mission_copy_budget`, the
bounds give matching logarithmic order as `kT/δ` grows with fixed positive `C, c`
independent of `k, T, δ` and `0 < δ ≤ 1/2`. In this range `δ ≤ −log(1−δ) ≤ 2δ`. -/
theorem copy_lower_bound (k T M : ℕ) (hk : 0 < k) (hT : 0 < T) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (mission : 1 - δ ≤
      (Real.exp (-(k : ℝ) * (2 : ℝ) ^ (-(2 * (M : ℝ) + 1 / (k : ℝ))))) ^ T) :
    Real.logb 2 ((k : ℝ) * T / (-Real.log (1 - δ))) - 1 / (k : ℝ) ≤ 2 * (M : ℝ) := by
  have _ := hδ
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hkT : (0 : ℝ) < k * T := mul_pos hk' hT'
  have hx : 0 < (2 : ℝ) ^ (-(2 * (M : ℝ) + 1 / (k : ℝ))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have h1 : Real.log (1 - δ) ≤
      (T : ℝ) * (-(k : ℝ) * (2 : ℝ) ^ (-(2 * (M : ℝ) + 1 / (k : ℝ)))) := by
    rw [Real.log_le_iff_le_exp (by linarith), Real.exp_nat_mul]
    exact mission
  have hD : (k : ℝ) * T * (2 : ℝ) ^ (-(2 * (M : ℝ) + 1 / (k : ℝ))) ≤ -Real.log (1 - δ) := by
    linarith
  have hD0 : 0 < -Real.log (1 - δ) := lt_of_lt_of_le (mul_pos hkT hx) hD
  have h2 : (2 : ℝ) ^ (-(2 * (M : ℝ) + 1 / (k : ℝ))) ≤ -Real.log (1 - δ) / ((k : ℝ) * T) := by
    rw [le_div_iff₀ hkT]
    linarith
  have h3 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hx h2
  have h4 : Real.logb 2 ((2 : ℝ) ^ (-(2 * (M : ℝ) + 1 / (k : ℝ)))) =
      -(2 * (M : ℝ) + 1 / (k : ℝ)) := Real.logb_rpow (by norm_num) (by norm_num)
  have h5 : Real.logb 2 (-Real.log (1 - δ) / ((k : ℝ) * T)) =
      -Real.logb 2 ((k : ℝ) * T / (-Real.log (1 - δ))) := by
    rw [← Real.logb_inv, inv_div]
  rw [h4, h5] at h3
  linarith

end OriginOfLifeMonograph
