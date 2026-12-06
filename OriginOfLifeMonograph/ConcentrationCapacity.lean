module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

/-!
# Section 2. Concentration capacity

The growth rate `G` of a fractional contrast, the threshold concentration
`p_ρ`, the exact stationary capacity of a shared volume and of separate local
volumes over `Fin k`, the washout time below capacity, and the single-slot
Lyapunov function.
-/

@[expose] public section

namespace OriginOfLifeMonograph

open Finset

/-- Logarithmic growth rate of the fractional contrast at concentration `p`. -/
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

theorem tangent_concavity (h ℓ p q r ρ : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    G h ℓ q ρ + (2 * h / q ^ 2 + (h - 1) / 2 * (1 - ρ ^ 2)) * (p - q) - G h ℓ p r =
      2 * h * (p - q) ^ 2 / (p * q ^ 2) + (h - 1) / 2 * p * (r ^ 2 - ρ ^ 2) := by
  unfold G
  field_simp
  ring

/-- `q · G(q, ρ)` is a quadratic polynomial in `q`. -/
theorem mul_G (h ℓ q ρ : ℝ) (hq : q ≠ 0) :
    q * G h ℓ q ρ = (h - 1) / 2 * (1 - ρ ^ 2) * q ^ 2 - 2 * ℓ * q - 2 * h := by
  unfold G
  field_simp
  ring

/-- The three facts about `p_ρ` used below, with `s` the square root. -/
theorem pCrit_facts (h ℓ ρ : ℝ) (hh : 1 < h) (hℓ : 0 ≤ ℓ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ℓ < Real.sqrt (ℓ ^ 2 + h * (h - 1) * (1 - ρ ^ 2)) ∧
    0 < pCrit h ℓ ρ ∧
    (h - 1) / 2 * (1 - ρ ^ 2) * pCrit h ℓ ρ =
      ℓ + Real.sqrt (ℓ ^ 2 + h * (h - 1) * (1 - ρ ^ 2)) ∧
    2 * h = (Real.sqrt (ℓ ^ 2 + h * (h - 1) * (1 - ρ ^ 2)) - ℓ) * pCrit h ℓ ρ := by
  have hw : 0 < 1 - ρ ^ 2 := by nlinarith
  have hh1 : 0 < h - 1 := by linarith
  have hpos : 0 < h * (h - 1) * (1 - ρ ^ 2) := by positivity
  have hnn : 0 ≤ ℓ ^ 2 + h * (h - 1) * (1 - ρ ^ 2) := by positivity
  set s := Real.sqrt (ℓ ^ 2 + h * (h - 1) * (1 - ρ ^ 2)) with hs
  have hs2 : s ^ 2 = ℓ ^ 2 + h * (h - 1) * (1 - ρ ^ 2) := Real.sq_sqrt hnn
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsl : ℓ < s := by nlinarith
  have hden : 0 < (h - 1) * (1 - ρ ^ 2) := by positivity
  have hP : pCrit h ℓ ρ = 2 * (ℓ + s) / ((h - 1) * (1 - ρ ^ 2)) := rfl
  refine ⟨hsl, ?_, ?_, ?_⟩
  · rw [hP]
    have : 0 < 2 * (ℓ + s) := by linarith
    positivity
  · rw [hP]
    field_simp
  · rw [hP]
    field_simp
    nlinarith

theorem threshold_concentration (h ℓ ρ : ℝ) (hh : 1 < h) (hℓ : 0 ≤ ℓ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 < pCrit h ℓ ρ ∧ G h ℓ (pCrit h ℓ ρ) ρ = 0 ∧
      ∀ q : ℝ, 0 < q → (0 ≤ G h ℓ q ρ ↔ pCrit h ℓ ρ ≤ q) := by
  obtain ⟨hsl, hP0, e1, e2⟩ := pCrit_facts h ℓ ρ hh hℓ hρ hρ1
  set s := Real.sqrt (ℓ ^ 2 + h * (h - 1) * (1 - ρ ^ 2)) with hs
  set P := pCrit h ℓ ρ with hPdef
  have hw : 0 < 1 - ρ ^ 2 := by nlinarith
  have hc : 0 < (h - 1) / 2 * (1 - ρ ^ 2) := by
    have : 0 < h - 1 := by linarith
    positivity
  -- factorisation of q G(q, ρ)
  have factor : ∀ q : ℝ, q ≠ 0 →
      q * G h ℓ q ρ = (q - P) * ((h - 1) / 2 * (1 - ρ ^ 2) * q + s - ℓ) := by
    intro q hq
    rw [mul_G h ℓ q ρ hq]
    linear_combination q * e1 - e2
  refine ⟨hP0, ?_, ?_⟩
  · have hz := factor P hP0.ne'
    rw [sub_self, zero_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hP0.ne'
  · intro q hq
    have hf : 0 < (h - 1) / 2 * (1 - ρ ^ 2) * q + s - ℓ := by
      have : 0 < (h - 1) / 2 * (1 - ρ ^ 2) * q := mul_pos hc hq
      linarith
    have hfac := factor q hq.ne'
    constructor
    · intro hG
      by_contra hlt
      rw [not_le] at hlt
      have h1 : q * G h ℓ q ρ < 0 := by
        rw [hfac]
        exact mul_neg_of_neg_of_pos (by linarith) hf
      have h2 : 0 ≤ q * G h ℓ q ρ := mul_nonneg hq.le hG
      linarith
    · intro hle
      have h1 : 0 ≤ q * G h ℓ q ρ := by
        rw [hfac]
        exact mul_nonneg (by linarith) hf.le
      exact (mul_nonneg_iff_of_pos_left hq).mp h1

/-- Unequal allocation of a concentration budget cannot raise the summed
contrast growth above that of the equal allocation. -/
theorem gain_sum_bound {k : ℕ} (h ℓ q ρ : ℝ) (p r : Fin k → ℝ)
    (hh : 1 ≤ h) (hq : 0 < q) (hρ : ρ ^ 2 ≤ 1)
    (hp : ∀ i, 0 < p i) (hr : ∀ i, ρ ^ 2 ≤ (r i) ^ 2)
    (budget : ∑ i, p i ≤ (k : ℝ) * q) :
    ∑ i, G h ℓ (p i) (r i) ≤ (k : ℝ) * G h ℓ q ρ := by
  set m := 2 * h / q ^ 2 + (h - 1) / 2 * (1 - ρ ^ 2) with hm
  have hh0 : 0 ≤ h := by linarith
  have hm0 : 0 ≤ m := by
    have h1 : 0 ≤ 2 * h / q ^ 2 := by positivity
    have h2 : 0 ≤ (h - 1) / 2 * (1 - ρ ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hpoint : ∀ i, G h ℓ (p i) (r i) ≤ G h ℓ q ρ + m * (p i - q) := by
    intro i
    have gap := tangent_concavity h ℓ (p i) q (r i) ρ (hp i).ne' hq.ne'
    rw [← hm] at gap
    have t₁ : 0 ≤ 2 * h * (p i - q) ^ 2 / (p i * q ^ 2) := by
      have := hp i
      positivity
    have t₂ : 0 ≤ (h - 1) / 2 * p i * ((r i) ^ 2 - ρ ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith) (hp i).le) (sub_nonneg.mpr (hr i))
    linarith
  calc ∑ i, G h ℓ (p i) (r i)
      ≤ ∑ i, (G h ℓ q ρ + m * (p i - q)) := Finset.sum_le_sum fun i _ => hpoint i
    _ = (k : ℝ) * G h ℓ q ρ + m * ((∑ i, p i) - (k : ℝ) * q) := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ (k : ℝ) * G h ℓ q ρ := by
        have := mul_nonpos_of_nonneg_of_nonpos hm0 (sub_nonpos.mpr budget)
        linarith

/-- The concentration drift on the line of stationary signed concentration. -/
theorem concentrationDrift_eq (b h ℓ p r : ℝ) (hp : p ≠ 0) :
    concentrationDrift b h p r = p * (b - 2 * ℓ - p) - p * G h ℓ p r := by
  unfold concentrationDrift G
  field_simp
  ring

/-- A stationary slot with nonzero contrast sits at `p = b - 2ℓ` and has
vanishing contrast growth. -/
theorem stationary_slot (b h ℓ p r : ℝ) (hp : 0 < p) (hr : r ≠ 0)
    (hs : signedDrift b ℓ p r = 0) (hc : concentrationDrift b h p r = 0) :
    G h ℓ p r = 0 := by
  unfold signedDrift at hs
  have hb : b - 2 * ℓ - p = 0 := by
    rcases mul_eq_zero.mp hs with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hp.ne'
      · exact absurd h2 hr
    · exact h1
  rw [concentrationDrift_eq b h ℓ p r hp.ne', hb, mul_zero, zero_sub, neg_eq_zero] at hc
  exact (mul_eq_zero.mp hc).resolve_left hp.ne'

/-- A signed margin `ρ > 0` forces a nonzero contrast of square at least `ρ²`. -/
theorem margin_sq {ρ r : ℝ} (hρ : 0 < ρ) (w : Bool)
    (hm : ρ ≤ (if w then r else -r)) : r ≠ 0 ∧ ρ ^ 2 ≤ r ^ 2 := by
  cases w
  · simp only [Bool.false_eq_true, ite_false] at hm
    refine ⟨by intro h0; rw [h0] at hm; linarith, by nlinarith⟩
  · simp only [ite_true] at hm
    refine ⟨by intro h0; rw [h0] at hm; linarith, by nlinarith⟩

/-- The equal allocation at `p_ρ` is stationary for every sign word. -/
theorem word_witness {k : ℕ} (word : Fin k → Bool) (h ℓ ρ : ℝ) (hh : 1 < h)
    (hℓ : 0 ≤ ℓ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    (∀ i : Fin k, ρ ≤ (if word i then (if word i then ρ else -ρ)
        else -(if word i then ρ else -ρ))) ∧
    (∀ i : Fin k, (if word i then ρ else -ρ) ^ 2 < 1) ∧
    (∀ i : Fin k, signedDrift (pCrit h ℓ ρ + 2 * ℓ) ℓ (pCrit h ℓ ρ)
        (if word i then ρ else -ρ) = 0) ∧
    (∀ i : Fin k, concentrationDrift (pCrit h ℓ ρ + 2 * ℓ) h (pCrit h ℓ ρ)
        (if word i then ρ else -ρ) = 0) := by
  obtain ⟨hP0, hG0, -⟩ := threshold_concentration h ℓ ρ hh hℓ hρ hρ1
  have hsq : ∀ i : Fin k, (if word i then ρ else -ρ) ^ 2 = ρ ^ 2 := by
    intro i
    cases word i <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    cases word i <;> simp
  · intro i
    rw [hsq]
    nlinarith
  · intro i
    unfold signedDrift
    ring
  · intro i
    rw [concentrationDrift_eq _ h ℓ _ _ hP0.ne']
    have hGi : G h ℓ (pCrit h ℓ ρ) (if word i then ρ else -ρ) = 0 := by
      unfold G at hG0 ⊢
      rw [hsq]
      exact hG0
    rw [hGi]
    ring

theorem shared_capacity {k : ℕ} (hk : 0 < k) (word : Fin k → Bool)
    (h ℓ ρ D : ℝ) (hh : 1 < h) (hℓ : 0 ≤ ℓ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    (∃ (b : ℝ) (p r : Fin k → ℝ), (∀ i, 0 < p i) ∧ (∑ i, p i ≤ D) ∧
        (∀ i, ρ ≤ (if word i then r i else -r i)) ∧ (∀ i, (r i) ^ 2 < 1) ∧
        (∀ i, signedDrift b ℓ (p i) (r i) = 0) ∧
        (∀ i, concentrationDrift b h (p i) (r i) = 0)) ↔
      (k : ℝ) * pCrit h ℓ ρ ≤ D := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hP0, -, hiff⟩ := threshold_concentration h ℓ ρ hh hℓ hρ hρ1
  constructor
  · rintro ⟨b, p, r, hp, budget, hs, -, hsd, hcd⟩
    have hG : ∀ i, G h ℓ (p i) (r i) = 0 := fun i =>
      stationary_slot b h ℓ (p i) (r i) (hp i) (margin_sq hρ (word i) (hs i)).1 (hsd i) (hcd i)
    have hDpos : 0 < D := by
      have : 0 < ∑ i, p i :=
        Finset.sum_pos (fun i _ => hp i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      linarith
    have hq : 0 < D / k := div_pos hDpos hkR
    have hbud : ∑ i, p i ≤ (k : ℝ) * (D / k) := by
      rw [mul_div_cancel₀ D hkR.ne']
      exact budget
    have hsum := gain_sum_bound h ℓ (D / k) ρ p r hh.le hq (by nlinarith) hp
      (fun i => (margin_sq hρ (word i) (hs i)).2) hbud
    simp only [hG, Finset.sum_const_zero] at hsum
    have hGq : 0 ≤ G h ℓ (D / k) ρ := nonneg_of_mul_nonneg_right hsum hkR
    have := (hiff (D / k) hq).mp hGq
    rw [le_div_iff₀ hkR] at this
    linarith
  · intro hD
    obtain ⟨w1, w2, w3, w4⟩ := word_witness word h ℓ ρ hh hℓ hρ hρ1
    refine ⟨pCrit h ℓ ρ + 2 * ℓ, fun _ => pCrit h ℓ ρ, fun i => if word i then ρ else -ρ,
      fun _ => hP0, ?_, w1, w2, w3, w4⟩
    simpa using hD

theorem local_capacity {k : ℕ} (hk : 0 < k) (word : Fin k → Bool)
    (h ℓ ρ q : ℝ) (hh : 1 < h) (hℓ : 0 ≤ ℓ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    (∃ (b : ℝ) (p r : Fin k → ℝ), (∀ i, 0 < p i) ∧ (∀ i, p i ≤ q) ∧
        (∀ i, ρ ≤ (if word i then r i else -r i)) ∧ (∀ i, (r i) ^ 2 < 1) ∧
        (∀ i, signedDrift b ℓ (p i) (r i) = 0) ∧
        (∀ i, concentrationDrift b h (p i) (r i) = 0)) ↔
      pCrit h ℓ ρ ≤ q := by
  obtain ⟨hP0, -, hiff⟩ := threshold_concentration h ℓ ρ hh hℓ hρ hρ1
  constructor
  · rintro ⟨b, p, r, hp, cap, hs, -, hsd, hcd⟩
    let i : Fin k := ⟨0, hk⟩
    obtain ⟨hr0, hrsq⟩ := margin_sq hρ (word i) (hs i)
    have hG := stationary_slot b h ℓ (p i) (r i) (hp i) hr0 (hsd i) (hcd i)
    have hmono : G h ℓ (p i) (r i) ≤ G h ℓ (p i) ρ := by
      unfold G
      have : 0 ≤ (h - 1) / 2 * p i * ((r i) ^ 2 - ρ ^ 2) :=
        mul_nonneg (mul_nonneg (by linarith) (hp i).le) (sub_nonneg.mpr hrsq)
      nlinarith
    have := (hiff (p i) (hp i)).mp (by linarith)
    exact this.trans (cap i)
  · intro hq
    obtain ⟨w1, w2, w3, w4⟩ := word_witness word h ℓ ρ hh hℓ hρ hρ1
    exact ⟨pCrit h ℓ ρ + 2 * ℓ, fun _ => pCrit h ℓ ρ, fun i => if word i then ρ else -ρ,
      fun _ => hP0, fun _ => hq, w1, w2, w3, w4⟩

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
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, -, hiff⟩ := threshold_concentration h ℓ ρ hh hℓ hρ hρ1
  have hq : 0 < D / k := div_pos hD hkR
  have hGneg : G h ℓ (D / k) ρ < 0 := by
    by_contra hcon
    rw [not_lt] at hcon
    have := (hiff (D / k) hq).mp hcon
    rw [le_div_iff₀ hkR] at this
    linarith
  refine ⟨hGneg, ?_⟩
  set C := (k : ℝ) * G h ℓ (D / k) ρ with hC
  set φ : ℝ → ℝ := fun s => ∑ i, Real.log (r i s) with hφ
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt φ (∑ i, G h ℓ (p i t) (r i t)) (Set.Icc (0 : ℝ) T) t := by
    intro t ht
    exact HasDerivWithinAt.fun_sum fun i _ => dyn i t ht
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) T, ∑ i, G h ℓ (p i t) (r i t) ≤ C := by
    intro t ht
    apply gain_sum_bound h ℓ (D / k) ρ (fun i => p i t) (fun i => r i t) hh.le hq
      (by nlinarith) (fun i => hp i t ht)
    · intro i
      have := (margin i t ht).1
      nlinarith
    · rw [mul_div_cancel₀ D hkR.ne']
      exact budget t ht
  have hcont : ContinuousOn φ (Set.Icc (0 : ℝ) T) := fun t ht =>
    (hderiv t ht).continuousWithinAt
  have hint : interior (Set.Icc (0 : ℝ) T) = Set.Ioo 0 T := interior_Icc
  have hat : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt φ (∑ i, G h ℓ (p i t) (r i t)) t := by
    intro t ht
    exact (hderiv t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hdiff : DifferentiableOn ℝ φ (interior (Set.Icc (0 : ℝ) T)) := by
    rw [hint]
    intro t ht
    exact (hat t ht).differentiableAt.differentiableWithinAt
  have hle : ∀ t ∈ interior (Set.Icc (0 : ℝ) T), deriv φ t ≤ C := by
    rw [hint]
    intro t ht
    rw [(hat t ht).deriv]
    exact hbound t (Set.Ioo_subset_Icc_self ht)
  have hmv := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (0 : ℝ) T) hcont hdiff hle
    0 (Set.left_mem_Icc.mpr hT) T (Set.right_mem_Icc.mpr hT) hT
  have h0 : φ 0 ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    have hm := margin i 0 (Set.left_mem_Icc.mpr hT)
    exact Real.log_nonpos (by linarith) hm.2
  have hTge : (k : ℝ) * Real.log ρ ≤ φ T := by
    have : ∑ _i : Fin k, Real.log ρ ≤ φ T := by
      apply Finset.sum_le_sum
      intro i _
      exact Real.log_le_log hρ (margin i T (Set.right_mem_Icc.mpr hT)).1
    simpa using this
  have hmain : (k : ℝ) * Real.log ρ ≤ (k : ℝ) * (G h ℓ (D / k) ρ * T) := by
    have : φ T - φ 0 ≤ C * (T - 0) := hmv
    rw [hC] at this
    nlinarith
  have hlog : Real.log ρ ≤ G h ℓ (D / k) ρ * T := le_of_mul_le_mul_left hmain hkR
  rw [le_div_iff₀ (by linarith), one_div, Real.log_inv]
  linarith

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
  have h1 : HasDerivAt (fun s => (p s - (b - 2 * ℓ)) ^ 2 / 2)
      ((p t - (b - 2 * ℓ)) * p') t := by
    have := ((hpd.sub_const (b - 2 * ℓ)).pow 2).div_const 2
    convert this using 1
    simp
    ring
  have hne : u t / Z ≠ 0 := (div_pos hu hZ).ne'
  have h2 : HasDerivAt (fun s => Real.log (u s / Z)) (u' / Z / (u t / Z)) t :=
    (hud.div_const Z).log hne
  have h3 : HasDerivAt (fun s => u s - Z - Z * Real.log (u s / Z))
      (u' - Z * (u' / Z / (u t / Z))) t := (hud.sub_const Z).sub (h2.const_mul Z)
  have h4 := h1.add (h3.const_mul ((h - 1) / 4))
  convert h4 using 1
  have hsimp : Z * (u' / Z / (u t / Z)) = Z * u' / u t := by
    field_simp
  rw [hsimp, hu', hp']
  have e : Z * (2 * u t * (b - 2 * ℓ - p t)) / u t = 2 * Z * (b - 2 * ℓ - p t) := by
    field_simp
  rw [e]
  linear_combination (-(p t - (b - 2 * ℓ))) * heq

theorem lyapunov_damping_positive (h ℓ B p : ℝ) (hp : 0 ≤ p) (hh : 1 < h)
    (branch : 4 * ℓ < (h - 1) * B) :
    0 < (h + 1) / 2 * (p + B) - (B + 2 * ℓ) := by
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ h + 1 by linarith) hp]

end OriginOfLifeMonograph
