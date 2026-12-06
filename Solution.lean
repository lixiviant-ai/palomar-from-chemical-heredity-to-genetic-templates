module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Floor.Semiring

public import OriginOfLifeMonograph.Thermodynamics
public import OriginOfLifeMonograph.ConcentrationCapacity
public import OriginOfLifeMonograph.SpontaneousAndShared
public import OriginOfLifeMonograph.BoundedDensityPhases
public import OriginOfLifeMonograph.SelectionAndTakeover

/-!
# From Chemical Heredity to Genetic Templates

This file is the statement-only specification that accompanies the monograph
*From Chemical Heredity to Genetic Templates*. This is the solution file: the definitions and statements are those of
`Challenge.lean`, character for character, and every theorem is proved.
The proofs live in the library `OriginOfLifeMonograph`.

The model. Each of `k` slots holds two resident species `X_i`, `Y_i`. A
maintained bath supplies fuel `F` at activity `b` and waste `W` at activity
one. The reversible reactions are

    F + X_i ⇌ 2 X_i,   F + Y_i ⇌ 2 Y_i,   X_i + Y_i ⇌ 2 W,   X_i ⇌ Y_i,

with relative coefficients `1, 1, h, ℓ` (`h > 1`, `ℓ > 0`). A compartment
divides when its resident count first reaches `2kM`, and every molecule is
allotted to one of two daughters by an independent fair coin.

The five sections follow Theorems 1 to 5 of the paper.

* Section 1, *thermodynamic balance*: stoichiometry, log cycle affinity,
  weighted edge balance at unit fuel activity, and a three-edge circuit test.
* Section 2, *concentration capacity*: the concentration needed to hold a
  contrast, shared and local stationary capacities, washout time, and the
  single-slot Lyapunov derivative and its damping on the polarized branch.
* Section 3, *emergence and shared-volume heredity*: the shared energy
  derivative, uniform word selection, the linearized return, and conditional
  upper and lower bounds on the copy budget for repeated divisions.
* Section 4, *bounded-density phases*: the linearized return at balance, the
  bulk-exchange threshold, the share potential, and site pairings with the
  same count and volume data and the same separate signed-excess law whose
  joint failure probabilities differ by one half.
* Section 5, *selection and template takeover*: growth on a perturbed ray,
  ordered independent-bit laws, conditional encounter ranks, the invasion
  threshold, monomer conservation, finite-support fixation, throughput and
  critical fidelity.

What is *not* stated here. The paper's stochastic theorems concern a
continuous-time jump Markov process with a random division time. Their
concentration, stopping-time and central-limit steps are proved by
conventional analysis in the paper's technical appendix. This file states
the exact algebraic, combinatorial, differential and series identities on
which those arguments rest; it does not define the Markov process.
-/

@[expose] public section

namespace OriginOfLife

open Finset

/-! ## Section 1. Thermodynamic balance (Theorem 1, first half) -/

/-- Net change of the counts of `(F, W, X, Y)` in one slot after `a` firings
of `F + X → 2X`, `b` of `F + Y → 2Y`, `c` of `X + Y → 2W` and `d` of `X → Y`.
Negative entries count reverse firings. -/
def netChange (a b c d : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (-a - b, 2 * c, a - c - d, b - c + d)

/-- Every reaction conserves the number of unit masses. -/
theorem unit_mass_conservation (a b c d : ℤ) :
    (netChange a b c d).1 + (netChange a b c d).2.1 +
      (netChange a b c d).2.2.1 + (netChange a b c d).2.2.2 = 0 := by
  exact OriginOfLifeMonograph.unit_mass_conservation (a := a) (b := b) (c := c) (d := d)

/-- The cycles that restore both residents are exactly `(c + d, c - d, c, d)`.
Such a cycle converts `2c` units of fuel into waste. -/
theorem internal_cycles (a b c d : ℤ) :
    (netChange a b c d).2.2 = (0, 0) ↔ a = c + d ∧ b = c - d := by
  exact OriginOfLifeMonograph.internal_cycles (a := a) (b := b) (c := c) (d := d)

/-- The log terms for the internal cycle `(c + d, c − d, c, d)` sum to `2c log b` for all real
`b, x, y` and integer `c, d`. With positive fuel and resident activities `b, x, y` and unit
waste activity, exponentiation gives the product of the forward-to-reverse flux ratios,
`b^(2c)`. For `c ≠ 0` this ratio is one exactly when `b = 1`. For `c = 0` it is one for
every positive `b`, including cycles with `d ≠ 0`. -/
theorem cycle_affinity_law (b x y : ℝ) (c d : ℤ) :
    ((c : ℝ) + d) * (Real.log b - Real.log x) +
      ((c : ℝ) - d) * (Real.log b - Real.log y) +
      (c : ℝ) * (Real.log x + Real.log y) +
      (d : ℝ) * (Real.log x - Real.log y) = 2 * (c : ℝ) * Real.log b := by
  exact OriginOfLifeMonograph.cycle_affinity_law (b := b) (x := x) (y := y) (c := c) (d := d)

/-- Total resident count of a `k`-slot state. -/
def total {k : ℕ} (x y : Fin k → ℕ) : ℕ := ∑ i, (x i + y i)

/-- The state with one more molecule in slot `i`. -/
def bump {k : ℕ} (x : Fin k → ℕ) (i : Fin k) : Fin k → ℕ :=
  Function.update x i (x i + 1)

/-- Unnormalized weight of the shared-pressure ensemble. -/
noncomputable def sharedWeight {k : ℕ} (D : ℝ) (x y : Fin k → ℕ) : ℝ :=
  ((total x y).factorial : ℝ) /
    (D ^ total x y * ∏ i, (((x i).factorial : ℝ) * ((y i).factorial : ℝ)))

/-- At unit fuel activity and `D > 0`, each of the four reaction edges at any slot satisfies
the same identity. The shared weight at one endpoint times its forward rate expression
equals the weight at the other endpoint times its reverse rate expression. These identities
hold for real `h, ℓ`. To interpret them as equal probability fluxes, the rates must be
nonnegative (as when `h, ℓ ≥ 0`) and the weights on the chosen state space must have a
finite, positive sum by which they are divided. -/
theorem shared_detailed_balance {k : ℕ} (D h ℓ : ℝ) (hD : 0 < D)
    (x y : Fin k → ℕ) (i : Fin k) :
    -- F + X_i ⇌ 2 X_i
    sharedWeight D x y * (x i : ℝ) =
      sharedWeight D (bump x i) y *
        (D * ((x i : ℝ) + 1) * (x i : ℝ) / ((total x y : ℝ) + 1)) ∧
    -- F + Y_i ⇌ 2 Y_i
    sharedWeight D x y * (y i : ℝ) =
      sharedWeight D x (bump y i) *
        (D * ((y i : ℝ) + 1) * (y i : ℝ) / ((total x y : ℝ) + 1)) ∧
    -- 2 W ⇌ X_i + Y_i
    sharedWeight D x y * (h * ((total x y : ℝ) + 1) / D) =
      sharedWeight D (bump x i) (bump y i) *
        (h * D * ((x i : ℝ) + 1) * ((y i : ℝ) + 1) / ((total x y : ℝ) + 2)) ∧
    -- X_i ⇌ Y_i
    sharedWeight D (bump x i) y * (ℓ * ((x i : ℝ) + 1)) =
      sharedWeight D x (bump y i) * (ℓ * ((y i : ℝ) + 1)) := by
  exact OriginOfLifeMonograph.shared_detailed_balance (k := k) (D := D) (h := h) (ℓ := ℓ) (hD := hD) (x := x) (y := y) (i := i)

/-- Unnormalized weight of one local phase at internal pressure `p`. -/
noncomputable def slotWeight (p : ℝ) (x y : ℕ) : ℝ :=
  ((x + y).factorial : ℝ) / (p ^ (x + y) * ((x.factorial : ℝ) * (y.factorial : ℝ)))

/-- Product of the unnormalized weights of the `k` local phases. -/
noncomputable def localWeight {k : ℕ} (p : ℝ) (x y : Fin k → ℕ) : ℝ :=
  ∏ i, slotWeight p (x i) (y i)

/-- Interfacial mobility of a reaction joining slot totals `n` and `n'`. It
is symmetric in its two arguments, and `θ = 0` gives volume-proportional
kinetics. -/
noncomputable def mobility (θ : ℝ) (n n' : ℕ) : ℝ := ((max n n' : ℕ) : ℝ) ^ (-θ)

/-- At unit fuel activity and `p > 0`, the product of local slot weights satisfies four
weighted edge-balance identities for real `h, ℓ, θ` and perturbations `e_i`. The same
mobility multiplies the two directions on each edge. Only the X birth and loss edge has the
additional factor `1 + e_i` in both directions. Equal probability fluxes require weights
normalized by their finite, positive sum and nonnegative rates, as when `h, ℓ ≥ 0` and
every `e_i ≥ −1`. -/
theorem local_detailed_balance {k : ℕ} (p h ℓ θ : ℝ) (hp : 0 < p)
    (e : Fin k → ℝ) (x y : Fin k → ℕ) (i : Fin k) :
    -- F + X_i ⇌ 2 X_i, perturbed by 1 + e_i
    localWeight p x y *
        ((1 + e i) * mobility θ (x i + y i) (x i + y i + 1) * (x i : ℝ)) =
      localWeight p (bump x i) y *
        ((1 + e i) * mobility θ (x i + y i) (x i + y i + 1) *
          (p * ((x i : ℝ) + 1) * (x i : ℝ) / ((x i : ℝ) + (y i : ℝ) + 1))) ∧
    -- F + Y_i ⇌ 2 Y_i
    localWeight p x y * (mobility θ (x i + y i) (x i + y i + 1) * (y i : ℝ)) =
      localWeight p x (bump y i) *
        (mobility θ (x i + y i) (x i + y i + 1) *
          (p * ((y i : ℝ) + 1) * (y i : ℝ) / ((x i : ℝ) + (y i : ℝ) + 1))) ∧
    -- 2 W ⇌ X_i + Y_i
    localWeight p x y *
        (mobility θ (x i + y i) (x i + y i + 2) *
          (h * ((x i : ℝ) + (y i : ℝ) + 1) / p)) =
      localWeight p (bump x i) (bump y i) *
        (mobility θ (x i + y i) (x i + y i + 2) *
          (h * p * ((x i : ℝ) + 1) * ((y i : ℝ) + 1) / ((x i : ℝ) + (y i : ℝ) + 2))) ∧
    -- X_i ⇌ Y_i
    localWeight p (bump x i) y *
        (mobility θ (x i + y i + 1) (x i + y i + 1) * (ℓ * ((x i : ℝ) + 1))) =
      localWeight p x (bump y i) *
        (mobility θ (x i + y i + 1) (x i + y i + 1) * (ℓ * ((y i : ℝ) + 1))) := by
  exact OriginOfLifeMonograph.local_detailed_balance (k := k) (p := p) (h := h) (ℓ := ℓ) (θ := θ) (hp := hp) (e := e) (x := x) (y := y) (i := i)

/-- For positive `x, y, V₀, V₁, V₂`, the circuit consisting of an X birth, a Y birth and a pair
loss has forward-to-reverse product ratio `b² V₁/V₀`. Here the volumes correspond to
successive counts `n, n+1, n+2`. At `b = 1` this circuit balances exactly when `V₁ = V₀`,
for every positive `V₂`. The paper uses this sensitivity to the first volume change to
motivate its pressure ensemble. -/
theorem fixed_volume_cycle_defect (b x y V₀ V₁ V₂ : ℝ)
    (hx : 0 < x) (hy : 0 < y) (h₀ : 0 < V₀) (h₁ : 0 < V₁) (h₂ : 0 < V₂) :
    ((b * x) * (b * y) * ((x + 1) * (y + 1) / V₂)) /
        (V₀ * ((y + 1) * y / V₂) * ((x + 1) * x / V₁)) = b ^ 2 * (V₁ / V₀) ∧
    (b = 1 →
      (((b * x) * (b * y) * ((x + 1) * (y + 1) / V₂)) /
        (V₀ * ((y + 1) * y / V₂) * ((x + 1) * x / V₁)) = 1 ↔ V₁ = V₀)) := by
  exact OriginOfLifeMonograph.fixed_volume_cycle_defect (b := b) (x := x) (y := y) (V₀ := V₀) (V₁ := V₁) (V₂ := V₂) (hx := hx) (hy := hy) (h₀ := h₀) (h₁ := h₁) (h₂ := h₂)

/-! ## Section 2. Concentration capacity (Theorem 1, second half) -/

/-- Logarithmic growth rate of the fractional contrast `|r|` of a slot held
at resident concentration `p`: `G = -2ℓ - 2h/p + J p (1 - r²)`, `J = (h-1)/2`.
The term `-2h/p` is the reverse pair input. -/
noncomputable def G (h ℓ p r : ℝ) : ℝ :=
  -2 * ℓ - 2 * h / p + (h - 1) / 2 * p * (1 - r ^ 2)

/-- The concentration `p_ρ` at which a contrast `ρ` is exactly maintained. -/
noncomputable def pCrit (h ℓ ρ : ℝ) : ℝ :=
  2 * (ℓ + Real.sqrt (ℓ ^ 2 + h * (h - 1) * (1 - ρ ^ 2))) / ((h - 1) * (1 - ρ ^ 2))

/-- Drift of the signed concentration `d = p r` of one slot at feed `b`. -/
noncomputable def signedDrift (b ℓ p r : ℝ) : ℝ := p * r * (b - 2 * ℓ - p)

/-- Drift of the resident concentration `p` of one slot at feed `b`. -/
noncomputable def concentrationDrift (b h p r : ℝ) : ℝ :=
  b * p - (h + 1) / 2 * p ^ 2 + (h - 1) / 2 * (p * r) ^ 2 + 2 * h

/-- For nonzero `p, q`, let `L(p)` be the tangent at `q` to the concentration curve `G(·, ρ)`,
with slope `2h/q² + (h−1)(1−ρ²)/2`. The exact gap is `L(p) − G(p, r) = 2h(p−q)²/(p q²) +
(h−1)p(r²−ρ²)/2`. In the paper's regime `h > 1` with `p, q > 0`, fixing `r = ρ` makes the
gap nonnegative, giving concavity in concentration. The same upper bound applies across
contrasts when `r² ≥ ρ²`. -/
theorem tangent_concavity (h ℓ p q r ρ : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    G h ℓ q ρ + (2 * h / q ^ 2 + (h - 1) / 2 * (1 - ρ ^ 2)) * (p - q) - G h ℓ p r =
      2 * h * (p - q) ^ 2 / (p * q ^ 2) + (h - 1) / 2 * p * (r ^ 2 - ρ ^ 2) := by
  exact OriginOfLifeMonograph.tangent_concavity (h := h) (ℓ := ℓ) (p := p) (q := q) (r := r) (ρ := ρ) (hp := hp) (hq := hq)

/-- For `h > 1`, `ℓ ≥ 0` and `0 < ρ < 1`, the threshold `p_ρ` is positive and
`G(p_ρ, ρ) = 0`. At any positive concentration `q`, the contrast growth rate `G(q, ρ)` is
nonnegative exactly when `q ≥ p_ρ`. -/
theorem threshold_concentration (h ℓ ρ : ℝ) (hh : 1 < h) (hℓ : 0 ≤ ℓ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 < pCrit h ℓ ρ ∧ G h ℓ (pCrit h ℓ ρ) ρ = 0 ∧
      ∀ q : ℝ, 0 < q → (0 ≤ G h ℓ q ρ ↔ pCrit h ℓ ρ ≤ q) := by
  exact OriginOfLifeMonograph.threshold_concentration (h := h) (ℓ := ℓ) (ρ := ρ) (hh := hh) (hℓ := hℓ) (hρ := hρ) (hρ1 := hρ1)

/-- Fix a sign word on `k > 0` slots, with `h > 1`, `ℓ ≥ 0` and `0 < ρ < 1`. A stationary
state at a common feed, with positive slot concentrations totaling at most `D` and
founder-aligned contrasts in `[ρ,1)`, exists exactly when `D ≥ k p_ρ`. -/
theorem shared_capacity {k : ℕ} (hk : 0 < k) (word : Fin k → Bool)
    (h ℓ ρ D : ℝ) (hh : 1 < h) (hℓ : 0 ≤ ℓ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    (∃ (b : ℝ) (p r : Fin k → ℝ), (∀ i, 0 < p i) ∧ (∑ i, p i ≤ D) ∧
        (∀ i, ρ ≤ (if word i then r i else -r i)) ∧ (∀ i, (r i) ^ 2 < 1) ∧
        (∀ i, signedDrift b ℓ (p i) (r i) = 0) ∧
        (∀ i, concentrationDrift b h (p i) (r i) = 0)) ↔
      (k : ℝ) * pCrit h ℓ ρ ≤ D := by
  exact OriginOfLifeMonograph.shared_capacity (k := k) (hk := hk) (word := word) (h := h) (ℓ := ℓ) (ρ := ρ) (D := D) (hh := hh) (hℓ := hℓ) (hρ := hρ) (hρ1 := hρ1)

/-- Fix a sign word on `k > 0` slots, with `h > 1`, `ℓ ≥ 0` and `0 < ρ < 1`. With separate
local volumes, a stationary state at a common feed, with every slot concentration positive
and at most `q` and founder-aligned contrasts in `[ρ,1)`, exists exactly when `q ≥ p_ρ`. -/
theorem local_capacity {k : ℕ} (hk : 0 < k) (word : Fin k → Bool)
    (h ℓ ρ q : ℝ) (hh : 1 < h) (hℓ : 0 ≤ ℓ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    (∃ (b : ℝ) (p r : Fin k → ℝ), (∀ i, 0 < p i) ∧ (∀ i, p i ≤ q) ∧
        (∀ i, ρ ≤ (if word i then r i else -r i)) ∧ (∀ i, (r i) ^ 2 < 1) ∧
        (∀ i, signedDrift b ℓ (p i) (r i) = 0) ∧
        (∀ i, concentrationDrift b h (p i) (r i) = 0)) ↔
      pCrit h ℓ ρ ≤ q := by
  exact OriginOfLifeMonograph.local_capacity (k := k) (hk := hk) (word := word) (h := h) (ℓ := ℓ) (ρ := ρ) (q := q) (hh := hh) (hℓ := hℓ) (hρ := hρ) (hρ1 := hρ1)

/-- Take `k ≥ 1`, `h > 1`, `ℓ ≥ 0`, `0 < ρ < 1` and a concentration budget `0 < D < k p_ρ`. For
`T ≥ 0`, suppose that throughout `[0,T]` the concentrations `p_i` are positive with sum at
most `D`, the contrasts stay in `[ρ,1]`, and the log contrasts satisfy `d(log r_i)/dt =
G(p_i, r_i)` within the interval. Then `T ≤ log(1/ρ) / (−G(D/k, ρ))`. -/
theorem washout_time_bound {k : ℕ} (hk : 0 < k) (h ℓ ρ D T : ℝ)
    (hh : 1 < h) (hℓ : 0 ≤ ℓ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hD : 0 < D) (hlow : D < (k : ℝ) * pCrit h ℓ ρ) (hT : 0 ≤ T)
    (p r : Fin k → ℝ → ℝ)
    (hp : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < p i t)
    (budget : ∀ t ∈ Set.Icc (0 : ℝ) T, ∑ i, p i t ≤ D)
    (margin : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T, ρ ≤ r i t ∧ r i t ≤ 1)
    (dyn : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s => Real.log (r i s)) (G h ℓ (p i t) (r i t))
        (Set.Icc (0 : ℝ) T) t) :
    G h ℓ (D / k) ρ < 0 ∧ T ≤ Real.log (1 / ρ) / (-(G h ℓ (D / k) ρ)) := by
  exact OriginOfLifeMonograph.washout_time_bound (k := k) (hk := hk) (h := h) (ℓ := ℓ) (ρ := ρ) (D := D) (T := T) (hh := hh) (hℓ := hℓ) (hρ := hρ) (hρ1 := hρ1) (hD := hD) (hlow := hlow) (hT := hT) (p := p) (r := r) (hp := hp) (budget := budget) (margin := margin) (dyn := dyn)

/-- Set `H = (h+1)/2`, `J = (h−1)/2` and `B = b−2ℓ`. At a time with `u > 0`, suppose `dp/dt = b
p − H p² + J u + 2h` and `du/dt = 2u(B−p)`. If `Z > 0` satisfies `bB − H B² + JZ + 2h = 0`,
the energy `V = (p−B)²/2 + (J/2)(u−Z−Z log(u/Z))` has first derivative `dV/dt =
−(H(p+B)−b)(p−B)²`. -/
theorem single_slot_lyapunov (b h ℓ Z : ℝ) (p u : ℝ → ℝ) (t p' u' : ℝ)
    (hpd : HasDerivAt p p' t) (hud : HasDerivAt u u' t)
    (hp' : p' = b * p t - (h + 1) / 2 * (p t) ^ 2 + (h - 1) / 2 * u t + 2 * h)
    (hu' : u' = 2 * u t * (b - 2 * ℓ - p t))
    (hu : 0 < u t) (hZ : 0 < Z)
    (heq : b * (b - 2 * ℓ) - (h + 1) / 2 * (b - 2 * ℓ) ^ 2 + (h - 1) / 2 * Z + 2 * h = 0) :
    HasDerivAt
      (fun s => (p s - (b - 2 * ℓ)) ^ 2 / 2 +
        (h - 1) / 4 * (u s - Z - Z * Real.log (u s / Z)))
      (-((h + 1) / 2 * (p t + (b - 2 * ℓ)) - b) * (p t - (b - 2 * ℓ)) ^ 2) t := by
  exact OriginOfLifeMonograph.single_slot_lyapunov (b := b) (h := h) (ℓ := ℓ) (Z := Z) (p := p) (u := u) (t := t) (p' := p') (u' := u') (hpd := hpd) (hud := hud) (hp' := hp') (hu' := hu') (hu := hu) (hZ := hZ) (heq := heq)

/-- For the single slot, let `H = (h+1)/2`, `J = (h−1)/2` and `b = B+2ℓ`. If `p ≥ 0`, `h > 1`
and `JB > 2ℓ`, then the damping coefficient `H(p+B)−b` is positive. Under these branch
conditions the single-slot Lyapunov derivative is nonpositive. -/
theorem lyapunov_damping_positive (h ℓ B p : ℝ) (hp : 0 ≤ p) (hh : 1 < h)
    (branch : 4 * ℓ < (h - 1) * B) :
    0 < (h + 1) / 2 * (p + B) - (B + 2 * ℓ) := by
  exact OriginOfLifeMonograph.lyapunov_damping_positive (h := h) (ℓ := ℓ) (B := B) (p := p) (hp := hp) (hh := hh) (branch := branch)

/-! ## Section 3. Emergence and shared-volume heredity (Theorem 2) -/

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
  exact OriginOfLifeMonograph.geometric_mean_dissipation (k := k) (hk := hk) (b := b) (h := h) (ℓ := ℓ) (p := p) (hp := hp) (P := P) (S := S) (t := t) (hS := hS) (hmean := hmean) (hP' := hP') (hS' := hS')

/-- **Uniform word selection.** A mass on sign words that is invariant under
the group of sign reflections gives every word exactly the fraction `2^(-k)`
of the total. -/
theorem reflection_invariant_uniform (k : ℕ) (mass : (Fin k → Bool) → ℝ)
    (inv : ∀ u w : Fin k → Bool, mass (fun i => xor (u i) (w i)) = mass w)
    (w : Fin k → Bool) :
    mass w = (∑ v, mass v) / (2 : ℝ) ^ k := by
  exact OriginOfLifeMonograph.reflection_invariant_uniform (k := k) (mass := mass) (inv := inv) (w := w)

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
  exact OriginOfLifeMonograph.centered_mode_lyapunov (L := L) (q := q) (hL := hL) (hq := hq)

/-- Let `k, T` be positive integers, `C, δ > 0`, and `c, M` real. Suppose `fail(0) = 0` and
`fail(n+1) ≤ fail(n) + C k exp(−cM)` for every `n`. If `log(C k T/δ) ≤ cM`, then `fail(T) ≤
δ`. Applying this to cumulative mission failure requires the per-division bound. -/
theorem mission_copy_budget (fail : ℕ → ℝ) (C c M δ : ℝ) (k T : ℕ)
    (hC : 0 < C) (hk : 0 < k) (hT : 0 < T) (hδ : 0 < δ)
    (zero : fail 0 = 0)
    (step : ∀ n, fail (n + 1) ≤ fail n + C * k * Real.exp (-c * M))
    (budget : Real.log (C * k * T / δ) ≤ c * M) :
    fail T ≤ δ := by
  exact OriginOfLifeMonograph.mission_copy_budget (fail := fail) (C := C) (c := c) (M := M) (δ := δ) (k := k) (T := T) (hC := hC) (hk := hk) (hT := hT) (hδ := hδ) (zero := zero) (step := step) (budget := budget)

/-- A fair allotment of `n` molecules leaves a given daughter empty in exactly
one of the `2^n` cases. -/
theorem nonempty_allocations (n : ℕ) :
    ((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.Nonempty)).card =
      2 ^ n - 1 := by
  exact OriginOfLifeMonograph.nonempty_allocations (n := n)

/-- For `k > 0` slots with natural counts `n_i` totaling at most `2kM + 1`, where `M` is a
natural number, the product `∏_i (1 − 2^(−n_i))` is at most `exp(−k 2^(−(2M+1/k)))`. Under
independent fair allocation of molecules, the product is the probability that a given
daughter receives at least one molecule from each slot. -/
theorem slot_survival_bound {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ) (M : ℕ)
    (hn : ∑ i, n i ≤ 2 * k * M + 1) :
    ∏ i, (1 - (1 / 2 : ℝ) ^ (n i)) ≤
      Real.exp (-(k : ℝ) * (2 : ℝ) ^ (-(2 * (M : ℝ) + 1 / (k : ℝ)))) := by
  exact OriginOfLifeMonograph.slot_survival_bound (k := k) (hk := hk) (n := n) (M := M) (hn := hn)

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
  exact OriginOfLifeMonograph.copy_lower_bound (k := k) (T := T) (M := M) (hk := hk) (hT := hT) (δ := δ) (hδ := hδ) (hδ1 := hδ1) (mission := mission)

/-! ## Section 4. Bounded-density phases (Theorem 3) -/

/-- For `θ > 0` and `u₀ > 0`, the explicit trajectory `u(t) = (u₀^θ + θ λ t)^(1/θ)` has first
derivative `du/dt = λ u(t)^(1−θ)` wherever `u₀^θ + θ λ t > 0`. -/
theorem sublinear_growth_law (θ lam u₀ t : ℝ) (hθ : 0 < θ) (hu : 0 < u₀)
    (hpos : 0 < u₀ ^ θ + θ * lam * t) :
    HasDerivAt (fun s => (u₀ ^ θ + θ * lam * s) ^ (1 / θ))
      (lam * ((u₀ ^ θ + θ * lam * t) ^ (1 / θ)) ^ (1 - θ)) t := by
  exact OriginOfLifeMonograph.sublinear_growth_law (θ := θ) (lam := lam) (u₀ := u₀) (t := t) (hθ := hθ) (hu := hu) (hpos := hpos)

/-- One growth-and-division cycle of a slot of relative size `u₀`, in a
compartment whose mean slot doubles from one to two. -/
noncomputable def doublingMap (θ u₀ : ℝ) : ℝ := (u₀ ^ θ + (2 : ℝ) ^ θ - 1) ^ (1 / θ) / 2

/-- For `θ > 0`, the doubling map fixes the balanced size `1`. Its derivative there is
`2^(−θ)`, strictly between zero and one. This is the multiplier for the linearized return
at balance. -/
theorem sublinear_share_contraction (θ : ℝ) (hθ : 0 < θ) :
    doublingMap θ 1 = 1 ∧ HasDerivAt (doublingMap θ) ((2 : ℝ) ^ (-θ)) 1 ∧
      0 < (2 : ℝ) ^ (-θ) ∧ (2 : ℝ) ^ (-θ) < 1 := by
  exact OriginOfLifeMonograph.sublinear_share_contraction (θ := θ) (hθ := hθ)

/-- For `a > 0` and `λ > 0`, the per-cycle contrast multiplier on the polarized ray is
`exp(−2a log(2)/λ) = 2^(−2a/λ) < 1`. -/
theorem contrast_multiplier (a lam : ℝ) (ha : 0 < a) (hl : 0 < lam) :
    Real.exp (-2 * a * (Real.log 2 / lam)) = (2 : ℝ) ^ (-2 * a / lam) ∧
      (2 : ℝ) ^ (-2 * a / lam) < 1 := by
  exact OriginOfLifeMonograph.contrast_multiplier (a := a) (lam := lam) (ha := ha) (hl := hl)

/-- If `0 ≤ μ < 1` and `0 ≤ ν < 1`, the map `(c,s) ↦ (μc, βc+νs)` is a strict contraction for
every real coupling `β` in a suitable weighted maximum norm. There exist `W > 0` and `0 ≤ κ
< 1` such that the output norm is at most `κ` times the input norm, with norm `max(W|c|,
|s|)`. -/
theorem triangular_return_contraction (μ ν β : ℝ) (hμ0 : 0 ≤ μ) (hμ : μ < 1)
    (hν0 : 0 ≤ ν) (hν : ν < 1) :
    ∃ W κ : ℝ, 0 < W ∧ 0 ≤ κ ∧ κ < 1 ∧
      ∀ c s : ℝ, max (W * |μ * c|) (|β * c + ν * s|) ≤ κ * max (W * |c|) (|s|) := by
  exact OriginOfLifeMonograph.triangular_return_contraction (μ := μ) (ν := ν) (β := β) (hμ0 := hμ0) (hμ := hμ) (hν0 := hν0) (hν := hν)

/-- For `θ > 0`, `ℓ > 0` and `M > 0`, integrating `A − 2ℓ m^θ` against `d log m` from `M` to
`2M` gives `A log 2 − 2ℓ M^θ (2^θ − 1)/θ`. This logarithmic gain is positive exactly when
`M^θ < A θ log 2 / (2ℓ (2^θ − 1))`. -/
theorem bulk_mirror_threshold (A ℓ θ M : ℝ) (hθ : 0 < θ) (hℓ : 0 < ℓ) (hM : 0 < M) :
    (∫ m in M..(2 * M), (A * m⁻¹ - 2 * ℓ * m ^ (θ - 1))) =
        A * Real.log 2 - 2 * ℓ * M ^ θ * ((2 : ℝ) ^ θ - 1) / θ ∧
    (0 < A * Real.log 2 - 2 * ℓ * M ^ θ * ((2 : ℝ) ^ θ - 1) / θ ↔
      M ^ θ < A * θ * Real.log 2 / (2 * ℓ * ((2 : ℝ) ^ θ - 1))) := by
  exact OriginOfLifeMonograph.bulk_mirror_threshold (A := A) (ℓ := ℓ) (θ := θ) (M := M) (hθ := hθ) (hℓ := hℓ) (hM := hM)

/-- Share potential `U(w) = ∑ w_i / (1 + k w_i)`. -/
noncomputable def sharePotential {k : ℕ} (w : Fin k → ℝ) : ℝ :=
  ∑ i, w i / (1 + (k : ℝ) * w i)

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
  exact OriginOfLifeMonograph.share_cut_loss (k := k) (w := w) (z := z) (hw := hw)

/-- For nonnegative share vectors `x` and `y`, the increase
`sharePotential(y) − sharePotential(x)` is at most `Σ_i max(y_i − x_i, 0)`. -/
theorem share_restoration_bound {k : ℕ} (x y : Fin k → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    sharePotential y - sharePotential x ≤ ∑ i, max (y i - x i) 0 := by
  exact OriginOfLifeMonograph.share_restoration_bound (k := k) (x := x) (y := y) (hx := hx) (hy := hy)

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
  exact OriginOfLifeMonograph.marginal_invisibility (m := m) (hm := hm)

/-- For `m ≥ 1`, the probabilities that at least one daughter fails are `2^(−(m+1))` and `1/2 +
2^(−(m+1))`. The pairing changes how signed excess depends on count. A nonempty daughter
receiving only site A has fractional contrast (excess/count) `1/2` in the first pairing and
`1/4` in the swapped pairing. -/
theorem marginal_invisibility_gap (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.univ.filter (fun ω : Allocation m => jointFailure false ω)).card : ℚ) /
        (Fintype.card (Allocation m) : ℚ) = 1 / 2 ^ (m + 1) ∧
    ((Finset.univ.filter (fun ω : Allocation m => jointFailure true ω)).card : ℚ) /
        (Fintype.card (Allocation m) : ℚ) = 1 / 2 + 1 / 2 ^ (m + 1) := by
  exact OriginOfLifeMonograph.marginal_invisibility_gap (m := m) (hm := hm)

/-! ## Section 5. Selection and template takeover (Theorems 4 and 5) -/

/-- Let `k > 0` be the number of slots and let every signed density satisfy `S_i ≠ 0`. If the
mean of the `P_i` is `p` and each slot satisfies `(b − 2ℓ − P_i − g) S_i + e_i f_i = 0`, then
the growth rate on this perturbed ray is `g = b − 2ℓ − p + (1/k) Σ_i (e_i f_i / S_i)`. -/
theorem perturbed_ray_growth {k : ℕ} (hk : 0 < k) (b ℓ p g : ℝ)
    (P S e f : Fin k → ℝ) (hS : ∀ i, S i ≠ 0)
    (hmean : ∑ i, P i = (k : ℝ) * p)
    (ray : ∀ i, (b - 2 * ℓ - P i - g) * S i + e i * f i = 0) :
    g = (b - 2 * ℓ - p) + (∑ i, e i * f i / S i) / (k : ℝ) := by
  exact OriginOfLifeMonograph.perturbed_ray_growth (k := k) (hk := hk) (b := b) (ℓ := ℓ) (p := p) (g := g) (P := P) (S := S) (e := e) (f := f) (hS := hS) (hmean := hmean) (ray := ray)

/-- For an integer slot count `k > 0` and parameters `0 < s < p < b`, put `x = (p+s)/2` and
`y = (p−s)/2`. The displayed first-order flip coefficient `[x(b−x) + y(b−y)]/(k s)` is
strictly positive. -/
theorem flip_coefficient_pos (k : ℕ) (hk : 0 < k) (b p s : ℝ)
    (hs : 0 < s) (hsp : s < p) (hpb : p < b) :
    0 < ((p + s) / 2 * (b - (p + s) / 2) + (p - s) / 2 * (b - (p - s) / 2)) /
      ((k : ℝ) * s) := by
  exact OriginOfLifeMonograph.flip_coefficient_pos (k := k) (hk := hk) (b := b) (p := p) (s := s) (hs := hs) (hsp := hsp) (hpb := hpb)

/-- Let `e > 0` and `gap(0) = 0`. If the growth-rate gap is continuous on `[0,e]`,
differentiable on `(0,e)`, and its derivative is at least `c/2` throughout `(0,e)`, then
`gap(e) ≥ c e / 2`. -/
theorem flip_gain (gap : ℝ → ℝ) {e c : ℝ} (he : 0 < e) (zero : gap 0 = 0)
    (hc : ContinuousOn gap (Set.Icc 0 e))
    (hd : DifferentiableOn ℝ gap (Set.Ioo 0 e))
    (bound : ∀ t ∈ Set.Ioo 0 e, c / 2 ≤ deriv gap t) :
    c * e / 2 ≤ gap e := by
  exact OriginOfLifeMonograph.flip_gain (gap := gap) (e := e) (c := c) (he := he) (zero := zero) (hc := hc) (hd := hd) (bound := bound)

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

/-- With ranks numbered from zero, the prospective division at rank `j` decides the encounter
with probability `2^(−(j+1))`. The sum of these weights over the ranks marked by `I` is the
favourable type's encounter weight. -/
noncomputable def rankWeight (I : ℕ → Bool) : ℝ :=
  ∑' j : ℕ, if I j then (1 / 2 : ℝ) ^ (j + 1) else 0

/-- Suppose the newborn owns the first prospective division and at least one of the next two.
With zero-based ranks this means `I(0)` and either `I(1)` or `I(2)` are true. Then
`rankWeight(I) ≥ 5/8`. Applying the bound to synchronized newborns requires a separate
timing argument to establish that order. -/
theorem synchronized_newborn_advantage (I : ℕ → Bool) (h0 : I 0 = true)
    (h12 : I 1 = true ∨ I 2 = true) : 5 / 8 ≤ rankWeight I := by
  exact OriginOfLifeMonograph.synchronized_newborn_advantage (I := I) (h0 := h0) (h12 := h12)

/-- If the resident owns the first and third prospective divisions, then the newborn's
encounter weight is at most `3/8`. In zero-based indexing the hypotheses are `I(0) = I(2) =
false`. -/
theorem aged_resident_reversal (I : ℕ → Bool) (h0 : I 0 = false)
    (h2 : I 2 = false) : rankWeight I ≤ 3 / 8 := by
  exact OriginOfLifeMonograph.aged_resident_reversal (I := I) (h0 := h0) (h2 := h2)

/-- Expected weight of a newborn event at time `x` (in resident periods)
against a resident of uniform residual age. -/
noncomputable def phaseWeight (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ ⌊x⌋₊ * (1 - (x - (⌊x⌋₊ : ℝ)) / 2)

/-- Probability that a newborn of period ratio `ρ = τ_f / τ_s` replaces a
resident sampled at uniform phase. -/
noncomputable def invasionProbability (ρ : ℝ) : ℝ :=
  ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * phaseWeight (((m : ℝ) + 1) * ρ)

/-- The series defining the invasion probability is summable at every nonnegative period
ratio. -/
theorem invasion_series_summable (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1) * phaseWeight (((m : ℝ) + 1) * ρ)) := by
  exact OriginOfLifeMonograph.invasion_series_summable (ρ := ρ) (hρ := hρ)

/-- The invasion probability is strictly decreasing on the interval of nonnegative period
ratios. -/
theorem invasion_strictAnti : StrictAntiOn invasionProbability (Set.Ici 0) := by
  exact OriginOfLifeMonograph.invasion_strictAnti

/-- The invasion probability is continuous on the interval of nonnegative period ratios. -/
theorem invasion_continuous : ContinuousOn invasionProbability (Set.Ici 0) := by
  exact OriginOfLifeMonograph.invasion_continuous

/-- Exact values. At equal periods a newborn wins one encounter in three. -/
theorem invasion_values :
    invasionProbability 0 = 1 ∧ invasionProbability (3 / 5) = 661 / 1275 ∧
      invasionProbability (2 / 3) = 15 / 31 ∧ invasionProbability 1 = 1 / 3 := by
  exact OriginOfLifeMonograph.invasion_values

/-- There is a threshold `ρ_*` strictly between `3/5` and `2/3` at which the invasion
probability equals one half. For every period ratio `ρ ≥ 0`, the invasion probability exceeds
one half exactly when `ρ < ρ_*`. -/
theorem invasion_threshold :
    ∃ ρs : ℝ, 3 / 5 < ρs ∧ ρs < 2 / 3 ∧ invasionProbability ρs = 1 / 2 ∧
      ∀ ρ : ℝ, 0 ≤ ρ → (1 / 2 < invasionProbability ρ ↔ ρ < ρs) := by
  exact OriginOfLifeMonograph.invasion_threshold

/-- Holdings of the shared stock: free monomer, compositional residents and
template symbols (masters and unfinished copies). -/
structure Inventory where
  free : ℤ
  compositional : ℤ
  template : ℤ

/-- Total stock. -/
def Inventory.total (s : Inventory) : ℤ := s.free + s.compositional + s.template

/-- The events of the shared-stock competition. -/
inductive StockEvent
  /-- a resident reaction adds `n` units (`n < 0` for its reverse) -/
  | resident (n : ℤ)
  /-- a template copy incorporates one unit -/
  | incorporate
  /-- a failed copy or a surplus genome of `n` symbols is recycled -/
  | recycleTemplate (n : ℤ)
  /-- a displaced compositional cell or discarded sister of `n` units is recycled -/
  | recycleCompositional (n : ℤ)

/-- Effect of one event on the holdings. -/
def stockStep (s : Inventory) : StockEvent → Inventory
  | .resident n => ⟨s.free - n, s.compositional + n, s.template⟩
  | .incorporate => ⟨s.free - 1, s.compositional, s.template + 1⟩
  | .recycleTemplate n => ⟨s.free + n, s.compositional, s.template - n⟩
  | .recycleCompositional n => ⟨s.free + n, s.compositional - n, s.template⟩

/-- **Mass conservation.** Every finite history of events leaves the total
stock unchanged. -/
theorem monomer_conservation (s : Inventory) (events : List StockEvent) :
    (events.foldl stockStep s).total = s.total := by
  induction events generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    cases e <;> simp only [stockStep, Inventory.total] <;> ring

/-- Fix a finite cutoff `N` and nonnegative weights `w_m` independent of fidelity `q`, with
`w_m > 0` for some `1 ≤ m < N`. Then `1 − Σ_{m=0}^{N−1} w_m (1−q/2)^m` strictly increases
as `q` runs from zero to one. For the fixation-probability interpretation, the
attempt-count law is supported on `0,…,N−1` and its weights sum to one. -/
theorem fixation_strict_mono (N : ℕ) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hm₀N : m₀ < N) (hpos : 0 < w m₀)
    {q₁ q₂ : ℝ} (h0 : 0 ≤ q₁) (h12 : q₁ < q₂) (h2 : q₂ ≤ 1) :
    1 - ∑ m ∈ Finset.range N, w m * (1 - q₁ / 2) ^ m <
      1 - ∑ m ∈ Finset.range N, w m * (1 - q₂ / 2) ^ m := by
  exact OriginOfLifeMonograph.fixation_strict_mono (N := N) (w := w) (hw := hw) (m₀ := m₀) (hm₀ := hm₀) (hm₀N := hm₀N) (hpos := hpos) (q₁ := q₁) (q₂ := q₂) (h0 := h0) (h12 := h12) (h2 := h2)

/-- Let `k ≥ 1` be an integer template length, `s ≥ 0` the per-site specificity, and
`0 < q_* < 1` the target master fidelity. Then `(s/(1+s))^k > q_*` exactly when
`s > q_*^(1/k) / (1 − q_*^(1/k))`. -/
theorem critical_specificity (k : ℕ) (hk : k ≠ 0) (qs s : ℝ)
    (hq0 : 0 < qs) (hq1 : qs < 1) (hs : 0 ≤ s) :
    qs < (s / (1 + s)) ^ k ↔
      qs ^ (1 / (k : ℝ)) / (1 - qs ^ (1 / (k : ℝ))) < s := by
  exact OriginOfLifeMonograph.critical_specificity (k := k) (hk := hk) (qs := qs) (s := s) (hq0 := hq0) (hq1 := hq1) (hs := hs)

/-- Long-template survival factor after `x` raw genome equivalents of
throughput: `z^⌊x⌋` between block boundaries, and the average of the two
adjacent values at an exact boundary, where Poisson fluctuations split
evenly. -/
noncomputable def blockWeight (z x : ℝ) : ℝ :=
  if (⌊x⌋₊ : ℝ) = x then (z ^ (⌊x⌋₊ - 1) + z ^ ⌊x⌋₊) / 2 else z ^ ⌊x⌋₊

/-- Limiting probability that the compositional founder is not displaced, at
throughput `ν` genome equivalents per compositional doubling and
`z = 1 - q/2`. The competing division occurs at the `g`-th doubling with
probability `2^(-g)`. -/
noncomputable def compositionalWin (ν z : ℝ) : ℝ :=
  ∑' g : ℕ, (1 / 2 : ℝ) ^ (g + 1) * blockWeight z (ν * ((g : ℝ) + 1))

/-- For integer throughput `n ≥ 1` and `0 ≤ z ≤ 1`, the compositional win probability equals
`z^(n−1) (1+z) / (2 (2−z^n))`. -/
theorem integer_throughput_law (n : ℕ) (hn : 1 ≤ n) (z : ℝ) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) :
    compositionalWin (n : ℝ) z = z ^ (n - 1) * (1 + z) / (2 * (2 - z ^ n)) := by
  exact OriginOfLifeMonograph.integer_throughput_law (n := n) (hn := hn) (z := z) (hz0 := hz0) (hz1 := hz1)

/-- For integer throughput `n ≥ 1` and `0 ≤ z ≤ 1`, the compositional win probability equals
one half exactly when `2 z^n + z^(n−1) = 2`. -/
theorem throughput_tie_polynomial (n : ℕ) (hn : 1 ≤ n) (z : ℝ) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) :
    compositionalWin (n : ℝ) z = 1 / 2 ↔ 2 * z ^ n + z ^ (n - 1) = 2 := by
  exact OriginOfLifeMonograph.throughput_tie_polynomial (n := n) (hn := hn) (z := z) (hz0 := hz0) (hz1 := hz1)

/-- With perfect copying (`z = 1/2`) and positive throughput `ν`, the compositional win
probability is at least `2/3` for `0 < ν < 1`, exactly `1/2` at `ν = 1`, and at most `1/3`
for `ν > 1`. The corresponding digital win probabilities are the complements. -/
theorem throughput_one_cliff (ν : ℝ) (hν : 0 < ν) :
    (ν < 1 → 2 / 3 ≤ compositionalWin ν (1 / 2)) ∧
    (ν = 1 → compositionalWin ν (1 / 2) = 1 / 2) ∧
    (1 < ν → compositionalWin ν (1 / 2) ≤ 1 / 3) := by
  exact OriginOfLifeMonograph.throughput_one_cliff (ν := ν) (hν := hν)

/-- At throughput one and `1/2 < z ≤ 1`, the compositional win probability exceeds one half.
With `z = 1 − q/2`, this covers master fidelities `0 ≤ q < 1`. -/
theorem unit_throughput_no_advantage (z : ℝ) (hz : 1 / 2 < z) (hz1 : z ≤ 1) :
    1 / 2 < compositionalWin 1 z := by
  exact OriginOfLifeMonograph.unit_throughput_no_advantage (z := z) (hz := hz) (hz1 := hz1)

/-- **Critical fidelity.** For every integer throughput `n ≥ 2` the tie
polynomial has exactly one root `z_*` in `(1/2, 1)`; the critical master
fidelity is `q_∞ = 2 (1 - z_*)`. -/
theorem critical_fidelity_root (n : ℕ) (hn : 2 ≤ n) :
    ∃! z : ℝ, 1 / 2 < z ∧ z < 1 ∧ 2 * z ^ n + z ^ (n - 1) = 2 := by
  exact OriginOfLifeMonograph.critical_fidelity_root (n := n) (hn := hn)

/-- At throughput two the root is `(√17 - 1)/4`. -/
theorem throughput_two_root :
    2 * ((Real.sqrt 17 - 1) / 4) ^ 2 + ((Real.sqrt 17 - 1) / 4) ^ (2 - 1) = 2 ∧
      1 / 2 < (Real.sqrt 17 - 1) / 4 ∧ (Real.sqrt 17 - 1) / 4 < 1 := by
  exact OriginOfLifeMonograph.throughput_two_root

end OriginOfLife
