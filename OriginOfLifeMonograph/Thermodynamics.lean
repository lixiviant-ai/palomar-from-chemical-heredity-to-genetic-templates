module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

/-!
# Section 1. Thermodynamic balance

Stoichiometry of the four reversible reactions, the cycle affinity, and
weighted edge balance at unit fuel activity for every number of slots in a
shared volume, and in independent local phases with interfacial mobility and
a rate perturbation.
-/

@[expose] public section

namespace OriginOfLifeMonograph

open Finset

/-- Net change of the counts of `(F, W, X, Y)` in one slot. -/
def netChange (a b c d : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (-a - b, 2 * c, a - c - d, b - c + d)

theorem unit_mass_conservation (a b c d : ℤ) :
    (netChange a b c d).1 + (netChange a b c d).2.1 +
      (netChange a b c d).2.2.1 + (netChange a b c d).2.2.2 = 0 := by
  simp only [netChange]
  ring

theorem internal_cycles (a b c d : ℤ) :
    (netChange a b c d).2.2 = (0, 0) ↔ a = c + d ∧ b = c - d := by
  simp only [netChange, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> omega
  · rintro ⟨h₁, h₂⟩
    constructor <;> omega

theorem cycle_affinity_law (b x y : ℝ) (c d : ℤ) :
    ((c : ℝ) + d) * (Real.log b - Real.log x) +
      ((c : ℝ) - d) * (Real.log b - Real.log y) +
      (c : ℝ) * (Real.log x + Real.log y) +
      (d : ℝ) * (Real.log x - Real.log y) = 2 * (c : ℝ) * Real.log b := by
  ring

/-- Total resident count of a `k`-slot state. -/
def total {k : ℕ} (x y : Fin k → ℕ) : ℕ := ∑ i, (x i + y i)

/-- The state with one more molecule in slot `i`. -/
def bump {k : ℕ} (x : Fin k → ℕ) (i : Fin k) : Fin k → ℕ :=
  Function.update x i (x i + 1)

/-- Unnormalized weight of the shared-pressure ensemble. -/
noncomputable def sharedWeight {k : ℕ} (D : ℝ) (x y : Fin k → ℕ) : ℝ :=
  ((total x y).factorial : ℝ) /
    (D ^ total x y * ∏ i, (((x i).factorial : ℝ) * ((y i).factorial : ℝ)))

/-- Pointwise description of a bumped state. -/
theorem bump_apply {k : ℕ} (x : Fin k → ℕ) (i j : Fin k) :
    bump x i j = x j + if j = i then 1 else 0 := by
  unfold bump
  rw [Function.update_apply]
  split_ifs with hji
  · rw [hji]
  · simp

theorem bump_self {k : ℕ} (x : Fin k → ℕ) (i : Fin k) : bump x i i = x i + 1 := by
  simp [bump]

theorem bump_ne {k : ℕ} (x : Fin k → ℕ) {i j : Fin k} (hji : j ≠ i) :
    bump x i j = x j := by
  simp [bump, hji]

/-- Adding one `X` molecule raises the total by one. -/
theorem total_bump_left {k : ℕ} (x y : Fin k → ℕ) (i : Fin k) :
    total (bump x i) y = total x y + 1 := by
  unfold total
  have hpt : ∀ j, bump x i j + y j = (x j + y j) + if j = i then 1 else 0 := by
    intro j
    rw [bump_apply]
    ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Adding one `Y` molecule raises the total by one. -/
theorem total_bump_right {k : ℕ} (x y : Fin k → ℕ) (i : Fin k) :
    total x (bump y i) = total x y + 1 := by
  unfold total
  have hpt : ∀ j, x j + bump y i j = (x j + y j) + if j = i then 1 else 0 := by
    intro j
    rw [bump_apply]
    ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The product of factorials gains the factor `x_i + 1`. -/
theorem prod_factorial_bump {k : ℕ} (x : Fin k → ℕ) (i : Fin k) :
    ∏ j, ((bump x i j).factorial : ℝ) =
      ((x i : ℝ) + 1) * ∏ j, ((x j).factorial : ℝ) := by
  have hpt : ∀ j, ((bump x i j).factorial : ℝ) =
      ((x j).factorial : ℝ) * (if j = i then ((x i : ℝ) + 1) else 1) := by
    intro j
    by_cases hji : j = i
    · subst hji
      rw [bump_self, Nat.factorial_succ]
      push_cast
      simp
      ring
    · rw [bump_ne x hji]
      simp [hji]
  simp only [hpt, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem prod_factorial_pos {k : ℕ} (x : Fin k → ℕ) :
    0 < ∏ j, ((x j).factorial : ℝ) :=
  Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem sharedWeight_eq {k : ℕ} (D : ℝ) (x y : Fin k → ℕ) :
    sharedWeight D x y = ((total x y).factorial : ℝ) /
      (D ^ total x y * ((∏ j, ((x j).factorial : ℝ)) * ∏ j, ((y j).factorial : ℝ))) := by
  unfold sharedWeight
  rw [Finset.prod_mul_distrib]

theorem shared_detailed_balance {k : ℕ} (D h ℓ : ℝ) (hD : 0 < D)
    (x y : Fin k → ℕ) (i : Fin k) :
    sharedWeight D x y * (x i : ℝ) =
      sharedWeight D (bump x i) y *
        (D * ((x i : ℝ) + 1) * (x i : ℝ) / ((total x y : ℝ) + 1)) ∧
    sharedWeight D x y * (y i : ℝ) =
      sharedWeight D x (bump y i) *
        (D * ((y i : ℝ) + 1) * (y i : ℝ) / ((total x y : ℝ) + 1)) ∧
    sharedWeight D x y * (h * ((total x y : ℝ) + 1) / D) =
      sharedWeight D (bump x i) (bump y i) *
        (h * D * ((x i : ℝ) + 1) * ((y i : ℝ) + 1) / ((total x y : ℝ) + 2)) ∧
    sharedWeight D (bump x i) y * (ℓ * ((x i : ℝ) + 1)) =
      sharedWeight D x (bump y i) * (ℓ * ((y i : ℝ) + 1)) := by
  have hFx := prod_factorial_pos x
  have hFy := prod_factorial_pos y
  have hn : (0 : ℝ) < ((total x y).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hDn : (0 : ℝ) < D ^ total x y := pow_pos hD _
  have hx1 : (0 : ℝ) < (x i : ℝ) + 1 := by positivity
  have hy1 : (0 : ℝ) < (y i : ℝ) + 1 := by positivity
  have ht1 : (0 : ℝ) < (total x y : ℝ) + 1 := by positivity
  have ht2 : (0 : ℝ) < (total x y : ℝ) + 2 := by positivity
  have w0 := sharedWeight_eq D x y
  have wx : sharedWeight D (bump x i) y =
      (((total x y : ℝ) + 1) * ((total x y).factorial : ℝ)) /
        (D ^ total x y * D * ((((x i : ℝ) + 1) * ∏ j, ((x j).factorial : ℝ)) *
          ∏ j, ((y j).factorial : ℝ))) := by
    rw [sharedWeight_eq, total_bump_left, prod_factorial_bump, Nat.factorial_succ, pow_succ]
    push_cast
    ring
  have wy : sharedWeight D x (bump y i) =
      (((total x y : ℝ) + 1) * ((total x y).factorial : ℝ)) /
        (D ^ total x y * D * ((∏ j, ((x j).factorial : ℝ)) *
          (((y i : ℝ) + 1) * ∏ j, ((y j).factorial : ℝ)))) := by
    rw [sharedWeight_eq, total_bump_right, prod_factorial_bump, Nat.factorial_succ, pow_succ]
    push_cast
    ring
  have wxy : sharedWeight D (bump x i) (bump y i) =
      (((total x y : ℝ) + 2) * (((total x y : ℝ) + 1) * ((total x y).factorial : ℝ))) /
        (D ^ total x y * D * D * ((((x i : ℝ) + 1) * ∏ j, ((x j).factorial : ℝ)) *
          (((y i : ℝ) + 1) * ∏ j, ((y j).factorial : ℝ)))) := by
    rw [sharedWeight_eq, total_bump_right, total_bump_left, prod_factorial_bump,
      prod_factorial_bump, Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [w0, wx]
    field_simp
  · rw [w0, wy]
    field_simp
  · rw [w0, wxy]
    field_simp
  · rw [wx, wy]
    field_simp

/-- Unnormalized weight of one local phase at internal pressure `p`. -/
noncomputable def slotWeight (p : ℝ) (x y : ℕ) : ℝ :=
  ((x + y).factorial : ℝ) / (p ^ (x + y) * ((x.factorial : ℝ) * (y.factorial : ℝ)))

/-- Product of the unnormalized weights of the `k` local phases. -/
noncomputable def localWeight {k : ℕ} (p : ℝ) (x y : Fin k → ℕ) : ℝ :=
  ∏ i, slotWeight p (x i) (y i)

/-- Interfacial mobility of a reaction joining slot totals `n` and `n'`. -/
noncomputable def mobility (θ : ℝ) (n n' : ℕ) : ℝ := ((max n n' : ℕ) : ℝ) ^ (-θ)

/-- One more `X` molecule in a single local phase. -/
theorem slotWeight_succ_left (p : ℝ) (hp : 0 < p) (x y : ℕ) :
    slotWeight p (x + 1) y =
      slotWeight p x y * (((x : ℝ) + (y : ℝ) + 1) / (p * ((x : ℝ) + 1))) := by
  unfold slotWeight
  have e : x + 1 + y = (x + y) + 1 := by ring
  rw [e, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
  have h1 : (0 : ℝ) < ((x + y).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (0 : ℝ) < (x.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : (0 : ℝ) < (y.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h4 : (0 : ℝ) < p ^ (x + y) := pow_pos hp _
  have h5 : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  push_cast
  field_simp

/-- One more `Y` molecule in a single local phase. -/
theorem slotWeight_succ_right (p : ℝ) (hp : 0 < p) (x y : ℕ) :
    slotWeight p x (y + 1) =
      slotWeight p x y * (((x : ℝ) + (y : ℝ) + 1) / (p * ((y : ℝ) + 1))) := by
  unfold slotWeight
  have e : x + (y + 1) = (x + y) + 1 := by ring
  rw [e, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
  have h1 : (0 : ℝ) < ((x + y).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (0 : ℝ) < (x.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : (0 : ℝ) < (y.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h4 : (0 : ℝ) < p ^ (x + y) := pow_pos hp _
  have h5 : (0 : ℝ) < (y : ℝ) + 1 := by positivity
  push_cast
  field_simp

/-- The local weight factors into slot `i` and the remaining slots. -/
theorem localWeight_split {k : ℕ} (p : ℝ) (x y : Fin k → ℕ) (i : Fin k) :
    localWeight p x y =
      slotWeight p (x i) (y i) * ∏ j ∈ univ.erase i, slotWeight p (x j) (y j) := by
  unfold localWeight
  exact (Finset.mul_prod_erase univ (fun j => slotWeight p (x j) (y j)) (mem_univ i)).symm

theorem localWeight_bump_left {k : ℕ} (p : ℝ) (x y : Fin k → ℕ) (i : Fin k) :
    localWeight p (bump x i) y =
      slotWeight p (x i + 1) (y i) * ∏ j ∈ univ.erase i, slotWeight p (x j) (y j) := by
  rw [localWeight_split p (bump x i) y i, bump_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [bump_ne x (Finset.ne_of_mem_erase hj)]

theorem localWeight_bump_right {k : ℕ} (p : ℝ) (x y : Fin k → ℕ) (i : Fin k) :
    localWeight p x (bump y i) =
      slotWeight p (x i) (y i + 1) * ∏ j ∈ univ.erase i, slotWeight p (x j) (y j) := by
  rw [localWeight_split p x (bump y i) i, bump_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [bump_ne y (Finset.ne_of_mem_erase hj)]

theorem localWeight_bump_both {k : ℕ} (p : ℝ) (x y : Fin k → ℕ) (i : Fin k) :
    localWeight p (bump x i) (bump y i) =
      slotWeight p (x i + 1) (y i + 1) * ∏ j ∈ univ.erase i, slotWeight p (x j) (y j) := by
  rw [localWeight_split p (bump x i) (bump y i) i, bump_self, bump_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [bump_ne x (Finset.ne_of_mem_erase hj), bump_ne y (Finset.ne_of_mem_erase hj)]

theorem local_detailed_balance {k : ℕ} (p h ℓ θ : ℝ) (hp : 0 < p)
    (e : Fin k → ℝ) (x y : Fin k → ℕ) (i : Fin k) :
    localWeight p x y *
        ((1 + e i) * mobility θ (x i + y i) (x i + y i + 1) * (x i : ℝ)) =
      localWeight p (bump x i) y *
        ((1 + e i) * mobility θ (x i + y i) (x i + y i + 1) *
          (p * ((x i : ℝ) + 1) * (x i : ℝ) / ((x i : ℝ) + (y i : ℝ) + 1))) ∧
    localWeight p x y * (mobility θ (x i + y i) (x i + y i + 1) * (y i : ℝ)) =
      localWeight p x (bump y i) *
        (mobility θ (x i + y i) (x i + y i + 1) *
          (p * ((y i : ℝ) + 1) * (y i : ℝ) / ((x i : ℝ) + (y i : ℝ) + 1))) ∧
    localWeight p x y *
        (mobility θ (x i + y i) (x i + y i + 2) *
          (h * ((x i : ℝ) + (y i : ℝ) + 1) / p)) =
      localWeight p (bump x i) (bump y i) *
        (mobility θ (x i + y i) (x i + y i + 2) *
          (h * p * ((x i : ℝ) + 1) * ((y i : ℝ) + 1) / ((x i : ℝ) + (y i : ℝ) + 2))) ∧
    localWeight p (bump x i) y *
        (mobility θ (x i + y i + 1) (x i + y i + 1) * (ℓ * ((x i : ℝ) + 1))) =
      localWeight p x (bump y i) *
        (mobility θ (x i + y i + 1) (x i + y i + 1) * (ℓ * ((y i : ℝ) + 1))) := by
  have hx1 : (0 : ℝ) < (x i : ℝ) + 1 := by positivity
  have hy1 : (0 : ℝ) < (y i : ℝ) + 1 := by positivity
  have hn1 : (0 : ℝ) < (x i : ℝ) + (y i : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (x i : ℝ) + (y i : ℝ) + 2 := by positivity
  have sx := slotWeight_succ_left p hp (x i) (y i)
  have sy := slotWeight_succ_right p hp (x i) (y i)
  have sxy : slotWeight p (x i + 1) (y i + 1) =
      slotWeight p (x i) (y i) *
        ((((x i : ℝ) + (y i : ℝ) + 1) / (p * ((x i : ℝ) + 1))) *
          (((x i : ℝ) + (y i : ℝ) + 2) / (p * ((y i : ℝ) + 1)))) := by
    rw [slotWeight_succ_right p hp (x i + 1) (y i), sx]
    push_cast
    ring
  rw [localWeight_split p x y i, localWeight_bump_left, localWeight_bump_right,
    localWeight_bump_both, sx, sy, sxy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · field_simp
  · field_simp

theorem fixed_volume_cycle_defect (b x y V₀ V₁ V₂ : ℝ)
    (hx : 0 < x) (hy : 0 < y) (h₀ : 0 < V₀) (h₁ : 0 < V₁) (h₂ : 0 < V₂) :
    ((b * x) * (b * y) * ((x + 1) * (y + 1) / V₂)) /
        (V₀ * ((y + 1) * y / V₂) * ((x + 1) * x / V₁)) = b ^ 2 * (V₁ / V₀) ∧
    (b = 1 →
      (((b * x) * (b * y) * ((x + 1) * (y + 1) / V₂)) /
        (V₀ * ((y + 1) * y / V₂) * ((x + 1) * x / V₁)) = 1 ↔ V₁ = V₀)) := by
  have hx' : x + 1 ≠ 0 := by positivity
  have hy' : y + 1 ≠ 0 := by positivity
  have key : ((b * x) * (b * y) * ((x + 1) * (y + 1) / V₂)) /
      (V₀ * ((y + 1) * y / V₂) * ((x + 1) * x / V₁)) = b ^ 2 * (V₁ / V₀) := by
    field_simp
  refine ⟨key, ?_⟩
  intro hb
  rw [key, hb]
  constructor
  · intro hV
    have : V₁ / V₀ = 1 := by linarith [hV]
    exact (div_eq_one_iff_eq h₀.ne').mp this
  · intro hV
    rw [hV, div_self h₀.ne']
    norm_num

end OriginOfLifeMonograph
