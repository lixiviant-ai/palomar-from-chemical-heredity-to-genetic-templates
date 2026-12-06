module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic

/-!
# Shared-stock conservation, fixation monotonicity and the throughput law

Proofs of the Section 5 statements of `Challenge.lean` from `Inventory` to the
end of the file: mass conservation of the shared stock, strict monotonicity of
the digital fixation probability, the critical specificity, the closed form of
the compositional win probability at integer throughput, the throughput-one
cliff and the critical fidelity root.
-/

@[expose] public section

namespace OriginOfLifeMonograph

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

/-- A single event leaves the total stock unchanged. -/
private theorem stockStep_total (s : Inventory) (e : StockEvent) :
    (stockStep s e).total = s.total := by
  cases e <;> simp only [stockStep, Inventory.total] <;> ring

/-- **Mass conservation.** Every finite history of events leaves the total
stock unchanged. -/
theorem monomer_conservation (s : Inventory) (events : List StockEvent) :
    (events.foldl stockStep s).total = s.total := by
  induction events generalizing s with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons, ih, stockStep_total]

/-- Fix a finite cutoff `N` and nonnegative weights `w_m` independent of fidelity `q`, with
`w_m > 0` for some `1 ≤ m < N`. Then `1 − Σ_{m=0}^{N−1} w_m (1−q/2)^m` strictly increases
as `q` runs from zero to one. For the fixation-probability interpretation, the
attempt-count law is supported on `0,…,N−1` and its weights sum to one. -/
theorem fixation_strict_mono (N : ℕ) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hm₀N : m₀ < N) (hpos : 0 < w m₀)
    {q₁ q₂ : ℝ} (h0 : 0 ≤ q₁) (h12 : q₁ < q₂) (h2 : q₂ ≤ 1) :
    1 - ∑ m ∈ Finset.range N, w m * (1 - q₁ / 2) ^ m <
      1 - ∑ m ∈ Finset.range N, w m * (1 - q₂ / 2) ^ m := by
  have hq₂ : 0 < q₂ := lt_of_le_of_lt h0 h12
  have hb : 0 ≤ 1 - q₂ / 2 := by linarith [hq₂]
  have hab : 1 - q₂ / 2 < 1 - q₁ / 2 := by linarith
  have hsum : ∑ m ∈ Finset.range N, w m * (1 - q₂ / 2) ^ m <
      ∑ m ∈ Finset.range N, w m * (1 - q₁ / 2) ^ m := by
    apply Finset.sum_lt_sum
    · intro m _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hab.le m) (hw m)
    · exact ⟨m₀, Finset.mem_range.mpr hm₀N,
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab hb (by omega)) hpos⟩
  linarith

/-- Let `k ≥ 1` be an integer template length, `s ≥ 0` the per-site specificity, and
`0 < q_* < 1` the target master fidelity. Then `(s/(1+s))^k > q_*` exactly when
`s > q_*^(1/k) / (1 − q_*^(1/k))`. -/
theorem critical_specificity (k : ℕ) (hk : k ≠ 0) (qs s : ℝ)
    (hq0 : 0 < qs) (hq1 : qs < 1) (hs : 0 ≤ s) :
    qs < (s / (1 + s)) ^ k ↔
      qs ^ (1 / (k : ℝ)) / (1 - qs ^ (1 / (k : ℝ))) < s := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hc0 : 0 < qs ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hq0 _
  have hc1 : qs ^ (1 / (k : ℝ)) < 1 := Real.rpow_lt_one hq0.le hq1 (by positivity)
  have hck : (qs ^ (1 / (k : ℝ))) ^ k = qs := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, one_div, inv_mul_cancel₀ hkR.ne',
      Real.rpow_one]
  generalize qs ^ (1 / (k : ℝ)) = c at hc0 hc1 hck ⊢
  have hs1 : 0 < 1 + s := by linarith
  have ht0 : 0 ≤ s / (1 + s) := by positivity
  have h1 : qs < (s / (1 + s)) ^ k ↔ c < s / (1 + s) := by
    rw [← hck]
    constructor
    · intro h
      by_contra hcon
      exact absurd h (not_lt.mpr (pow_le_pow_left₀ ht0 (not_lt.mp hcon) k))
    · intro h
      exact pow_lt_pow_left₀ h hc0.le hk
  rw [h1, lt_div_iff₀ hs1, div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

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

/-- At a natural-number argument the block weight is the boundary average. -/
private theorem blockWeight_natCast (z : ℝ) (m : ℕ) :
    blockWeight z (m : ℝ) = (z ^ (m - 1) + z ^ m) / 2 := by
  simp [blockWeight]

/-- The integer-throughput law for throughput `m + 1`. -/
private theorem integer_throughput_succ (m : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    compositionalWin ((m + 1 : ℕ) : ℝ) z =
      z ^ m * (1 + z) / (2 * (2 - z ^ (m + 1))) := by
  have hzn0 : 0 ≤ z ^ (m + 1) := pow_nonneg hz0 _
  have hzn1 : z ^ (m + 1) ≤ 1 := pow_le_one₀ hz0 hz1
  have hterm : ∀ g : ℕ,
      (1 / 2 : ℝ) ^ (g + 1) * blockWeight z (((m + 1 : ℕ) : ℝ) * ((g : ℝ) + 1)) =
        (z ^ m * (1 + z) / 4) * (z ^ (m + 1) / 2) ^ g := by
    intro g
    have hx : ((m + 1 : ℕ) : ℝ) * ((g : ℝ) + 1) = (((m + 1) * (g + 1) : ℕ) : ℝ) := by
      push_cast; ring
    have e1 : (m + 1) * (g + 1) - 1 = m + (m + 1) * g := by
      have : (m + 1) * (g + 1) = m + (m + 1) * g + 1 := by ring
      omega
    have e2 : (m + 1) * (g + 1) = m + 1 + (m + 1) * g := by ring
    rw [hx, blockWeight_natCast, e1, e2]
    ring
  unfold compositionalWin
  simp only [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
  have h1 : (1 : ℝ) - z ^ (m + 1) / 2 ≠ 0 := by
    have : (0 : ℝ) < 1 - z ^ (m + 1) / 2 := by linarith
    exact this.ne'
  have h2 : (2 : ℝ) - z ^ (m + 1) ≠ 0 := by
    have : (0 : ℝ) < 2 - z ^ (m + 1) := by linarith
    exact this.ne'
  field_simp
  ring

/-- For integer throughput `n ≥ 1` and `0 ≤ z ≤ 1`, the compositional win probability equals
`z^(n−1) (1+z) / (2 (2−z^n))`. -/
theorem integer_throughput_law (n : ℕ) (hn : 1 ≤ n) (z : ℝ) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) :
    compositionalWin (n : ℝ) z = z ^ (n - 1) * (1 + z) / (2 * (2 - z ^ n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact integer_throughput_succ m z hz0 hz1

/-- For integer throughput `n ≥ 1` and `0 ≤ z ≤ 1`, the compositional win probability equals
one half exactly when `2 z^n + z^(n−1) = 2`. -/
theorem throughput_tie_polynomial (n : ℕ) (hn : 1 ≤ n) (z : ℝ) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) :
    compositionalWin (n : ℝ) z = 1 / 2 ↔ 2 * z ^ n + z ^ (n - 1) = 2 := by
  rw [integer_throughput_law n hn z hz0 hz1]
  have hzn1 : z ^ n ≤ 1 := pow_le_one₀ hz0 hz1
  have hpos : (0 : ℝ) < 2 * (2 - z ^ n) := by linarith
  have hsplit : z ^ n = z ^ (n - 1) * z := by
    rw [← pow_succ]
    congr 1
    omega
  rw [div_eq_iff hpos.ne']
  constructor <;> intro h <;> linarith

/-- With `z = 1/2` every block weight is nonnegative. -/
private theorem blockWeight_half_nonneg (x : ℝ) : 0 ≤ blockWeight (1 / 2) x := by
  unfold blockWeight
  split_ifs <;> positivity

/-- With `z = 1/2` every block weight is at most one. -/
private theorem blockWeight_half_le_one (x : ℝ) : blockWeight (1 / 2) x ≤ 1 := by
  unfold blockWeight
  have h : ∀ k : ℕ, ((1 : ℝ) / 2) ^ k ≤ 1 := fun k =>
    pow_le_one₀ (by norm_num) (by norm_num)
  split_ifs
  · linarith [h (⌊x⌋₊ - 1), h ⌊x⌋₊]
  · exact h _

/-- Below the `(g+1)`-st boundary the weight at `z = 1/2` is at least `2^(-g)`. -/
private theorem blockWeight_half_ge (x : ℝ) (g : ℕ) (hx : x < (g : ℝ) + 1) :
    ((1 : ℝ) / 2) ^ g ≤ blockWeight (1 / 2) x := by
  have hfl : ⌊x⌋₊ ≤ g := by
    have : ⌊x⌋₊ < g + 1 := by
      rw [Nat.floor_lt' (by omega)]
      push_cast
      exact hx
    omega
  have hmono : ((1 : ℝ) / 2) ^ g ≤ (1 / 2) ^ ⌊x⌋₊ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hfl
  unfold blockWeight
  split_ifs
  · have : ((1 : ℝ) / 2) ^ ⌊x⌋₊ ≤ (1 / 2) ^ (⌊x⌋₊ - 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le _ _)
    linarith
  · exact hmono

/-- Above the `(g+1)`-st boundary the weight at `z = 1/2` is at most `2^(-(g+1))`. -/
private theorem blockWeight_half_le (x : ℝ) (g : ℕ) (hx : (g : ℝ) + 1 < x) :
    blockWeight (1 / 2) x ≤ ((1 : ℝ) / 2) ^ (g + 1) := by
  have hfl : g + 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; exact hx.le)
  unfold blockWeight
  split_ifs with h
  · have h2 : g + 2 ≤ ⌊x⌋₊ := by
      have h3 : ((g + 1 : ℕ) : ℝ) < ((⌊x⌋₊ : ℕ) : ℝ) := by
        rw [h]
        push_cast
        exact hx
      have h4 : g + 1 < ⌊x⌋₊ := Nat.cast_lt.mp h3
      omega
    have a : ((1 : ℝ) / 2) ^ (⌊x⌋₊ - 1) ≤ (1 / 2) ^ (g + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have b : ((1 : ℝ) / 2) ^ ⌊x⌋₊ ≤ (1 / 2) ^ (g + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hfl
    linarith
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hfl

/-- The series defining `compositionalWin ν (1/2)` is summable. -/
private theorem summable_compositionalWin_half (ν : ℝ) :
    Summable fun g : ℕ => (1 / 2 : ℝ) ^ (g + 1) * blockWeight (1 / 2) (ν * ((g : ℝ) + 1)) := by
  refine Summable.of_nonneg_of_le (fun g => ?_) (fun g => ?_)
    ((summable_nat_add_iff 1).mpr summable_geometric_two)
  · exact mul_nonneg (by positivity) (blockWeight_half_nonneg _)
  · have hp : (0 : ℝ) ≤ (1 / 2) ^ (g + 1) := by positivity
    nlinarith [blockWeight_half_le_one (ν * ((g : ℝ) + 1))]

/-- With perfect copying (`z = 1/2`) and positive throughput `ν`, the compositional win
probability is at least `2/3` for `0 < ν < 1`, exactly `1/2` at `ν = 1`, and at most `1/3`
for `ν > 1`. The corresponding digital win probabilities are the complements. -/
theorem throughput_one_cliff (ν : ℝ) (hν : 0 < ν) :
    (ν < 1 → 2 / 3 ≤ compositionalWin ν (1 / 2)) ∧
    (ν = 1 → compositionalWin ν (1 / 2) = 1 / 2) ∧
    (1 < ν → compositionalWin ν (1 / 2) ≤ 1 / 3) := by
  have hgeom := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hs : HasSum (fun g : ℕ => (1 / 2 : ℝ) ^ (g + 1) * (1 / 2) ^ g) (2 / 3) := by
      have h' := hgeom.mul_left (1 / 2)
      convert h' using 1
      · funext g
        rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, mul_pow]
        ring
      · norm_num
    have hle : ∀ g : ℕ, (1 / 2 : ℝ) ^ (g + 1) * (1 / 2) ^ g ≤
        (1 / 2 : ℝ) ^ (g + 1) * blockWeight (1 / 2) (ν * ((g : ℝ) + 1)) := by
      intro g
      have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
      exact mul_le_mul_of_nonneg_left (blockWeight_half_ge _ g (by nlinarith)) (by positivity)
    unfold compositionalWin
    exact hasSum_le hle hs (summable_compositionalWin_half ν).hasSum
  · subst h
    have h' := integer_throughput_law 1 le_rfl (1 / 2) (by norm_num) (by norm_num)
    rw [Nat.cast_one] at h'
    rw [h']
    norm_num
  · have hs : HasSum (fun g : ℕ => (1 / 2 : ℝ) ^ (g + 1) * (1 / 2) ^ (g + 1)) (1 / 3) := by
      have h' := hgeom.mul_left (1 / 4)
      convert h' using 1
      · funext g
        rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, mul_pow]
        ring
      · norm_num
    have hle : ∀ g : ℕ, (1 / 2 : ℝ) ^ (g + 1) * blockWeight (1 / 2) (ν * ((g : ℝ) + 1)) ≤
        (1 / 2 : ℝ) ^ (g + 1) * (1 / 2) ^ (g + 1) := by
      intro g
      have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
      exact mul_le_mul_of_nonneg_left (blockWeight_half_le _ g (by nlinarith)) (by positivity)
    unfold compositionalWin
    exact hasSum_le hle (summable_compositionalWin_half ν).hasSum hs

/-- At throughput one and `1/2 < z ≤ 1`, the compositional win probability exceeds one half.
With `z = 1 − q/2`, this covers master fidelities `0 ≤ q < 1`. -/
theorem unit_throughput_no_advantage (z : ℝ) (hz : 1 / 2 < z) (hz1 : z ≤ 1) :
    1 / 2 < compositionalWin 1 z := by
  have h := integer_throughput_law 1 le_rfl z (by linarith) hz1
  rw [Nat.cast_one] at h
  rw [h, Nat.sub_self, pow_zero, pow_one, one_mul, lt_div_iff₀ (by linarith)]
  linarith

/-- **Critical fidelity.** For every integer throughput `n ≥ 2` the tie
polynomial has exactly one root `z_*` in `(1/2, 1)`; the critical master
fidelity is `q_∞ = 2 (1 - z_*)`. -/
theorem critical_fidelity_root (n : ℕ) (hn : 2 ≤ n) :
    ∃! z : ℝ, 1 / 2 < z ∧ z < 1 ∧ 2 * z ^ n + z ^ (n - 1) = 2 := by
  have hmono : ∀ a b : ℝ, 0 ≤ a → a < b →
      2 * a ^ n + a ^ (n - 1) < 2 * b ^ n + b ^ (n - 1) := by
    intro a b ha hab
    have h1 : a ^ n < b ^ n := pow_lt_pow_left₀ hab ha (by omega)
    have h2 : a ^ (n - 1) < b ^ (n - 1) := pow_lt_pow_left₀ hab ha (by omega)
    linarith
  have hcont : ContinuousOn (fun z : ℝ => 2 * z ^ n + z ^ (n - 1)) (Set.Icc (1 / 2) 1) := by
    apply Continuous.continuousOn
    fun_prop
  have hhalf : 2 * ((1 : ℝ) / 2) ^ n + (1 / 2) ^ (n - 1) < 2 := by
    have h1 : ((1 : ℝ) / 2) ^ n ≤ (1 / 2) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : ((1 : ℝ) / 2) ^ (n - 1) ≤ (1 / 2) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_one] at h1 h2
    linarith
  have hone : 2 * (1 : ℝ) ^ n + 1 ^ (n - 1) = 3 := by
    rw [one_pow, one_pow]
    norm_num
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hcont
    (show (2 : ℝ) ∈ Set.Icc (2 * ((1 : ℝ) / 2) ^ n + (1 / 2) ^ (n - 1))
      (2 * (1 : ℝ) ^ n + 1 ^ (n - 1)) from ⟨hhalf.le, by rw [hone]; norm_num⟩)
  have hfz' : 2 * z ^ n + z ^ (n - 1) = 2 := hfz
  have hz1 : 1 / 2 < z := by
    rcases hz.1.eq_or_lt with h | h
    · rw [← h] at hfz'
      linarith
    · exact h
  have hz2 : z < 1 := by
    rcases hz.2.eq_or_lt with h | h
    · rw [h] at hfz'
      linarith
    · exact h
  refine ⟨z, ⟨hz1, hz2, hfz'⟩, ?_⟩
  rintro y ⟨hy1, _, hfy⟩
  rcases lt_trichotomy y z with h | h | h
  · have := hmono y z (by linarith) h
    linarith
  · exact h
  · have := hmono z y (by linarith) h
    linarith

/-- At throughput two the root is `(√17 - 1)/4`. -/
theorem throughput_two_root :
    2 * ((Real.sqrt 17 - 1) / 4) ^ 2 + ((Real.sqrt 17 - 1) / 4) ^ (2 - 1) = 2 ∧
      1 / 2 < (Real.sqrt 17 - 1) / 4 ∧ (Real.sqrt 17 - 1) / 4 < 1 := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg _
  have h4 : 4 < Real.sqrt 17 := by nlinarith
  have h5 : Real.sqrt 17 < 5 := by nlinarith
  refine ⟨?_, by linarith, by linarith⟩
  show 2 * ((Real.sqrt 17 - 1) / 4) ^ 2 + ((Real.sqrt 17 - 1) / 4) ^ 1 = 2
  linear_combination (1 / 8) * h17

end OriginOfLifeMonograph
