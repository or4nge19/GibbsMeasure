/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.Fiber

/-!
# Gaussian asymptotics of lattice heat integrals

The symbol of the lattice Laplacian of `ℤ^ι` is `ε(κ) = ∑_μ 4 sin² (κ_μ / 2)`
(`latticeLaplaceSymbol`), a function on the Brillouin zone `[-π, π]^ι` (`brillouinZone`). There
it is comparable to `|κ|² = ∑ κ_μ²`: `(4/π²) |κ|² ≤ ε(κ) ≤ |κ|²` (`mul_le_latticeLaplaceSymbol`,
`latticeLaplaceSymbol_le`) and `|κ|² - ε(κ) ≤ |κ|⁴ / 12` (`sum_sq_sub_latticeLaplaceSymbol_le`).

## Main statement

* `exists_abs_integral_brillouinZone_sub_le`: **the large-time asymptotics of lattice heat
  integrals.** If `P` is continuous and, on the Brillouin zone, differs from a continuous
  `Pₘ`, homogeneous of degree `m` with `|Pₘ(u)| ≤ A |u|^m`, by at most `B |κ|^{m+1}`, then there
  is `K` with, for every `s ≥ 1`,
  `|∫_{[-π,π]^ι} e^{-s² ε(κ)} P(κ) dκ - s^{-(d+m)} ∫_{ℝ^ι} e^{-|u|²} Pₘ(u) du| ≤ K s^{-(d+m+1)}`,
  `d = card ι`. At large proper time `s²` only the principal part of `P` at zero momentum
  contributes, through a Gaussian moment (`integral_prod_pow_mul_exp_neg_sum_sq`).

This is [CA] Lemma 10.6 (Gaussian asymptotics of lattice heat integrals), in every dimension, the
analytic step of the lattice one-loop computation. The proof substitutes `κ = u / s`, splits the
integrand into the Gaussian moment and three remainders, and bounds them by the Gaussian majorants
`|u|ⁿ e^{-c |u|²}` (`integrable_sqrt_sum_sq_pow_mul_exp`) and
`Real.abs_exp_neg_sub_exp_neg_le_of_le`.

Searched: Mathlib at the pin (no lattice heat kernel, no Laplace-type asymptotics on a torus;
`Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation` is the theta identity), open Mathlib
PRs ("heat kernel", "Laplace method": none).
-/

@[expose] public section

open MeasureTheory Real Set

variable {ι : Type*} [Fintype ι]

/-! ### The lattice Laplace symbol -/

/-- **The symbol of the lattice Laplacian** of `ℤ^ι`, `ε(κ) = ∑_μ 4 sin² (κ_μ / 2)`. -/
noncomputable def latticeLaplaceSymbol (κ : ι → ℝ) : ℝ :=
  ∑ μ, 4 * sin (κ μ / 2) ^ 2

/-- The Brillouin zone `[-π, π]^ι` of `ℤ^ι`. -/
noncomputable def brillouinZone (ι : Type*) : Set (ι → ℝ) :=
  univ.pi fun _ ↦ Icc (-π) π

omit [Fintype ι] in
theorem isClosed_brillouinZone : IsClosed (brillouinZone ι) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc

theorem continuous_latticeLaplaceSymbol : Continuous (latticeLaplaceSymbol (ι := ι)) := by
  unfold latticeLaplaceSymbol
  fun_prop

theorem latticeLaplaceSymbol_nonneg (κ : ι → ℝ) : 0 ≤ latticeLaplaceSymbol κ :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- `ε(κ) ≤ |κ|²`. -/
theorem latticeLaplaceSymbol_le (κ : ι → ℝ) : latticeLaplaceSymbol κ ≤ ∑ μ, κ μ ^ 2 := by
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  have := sin_sq_le_sq (x := κ μ / 2)
  nlinarith

/-- `(4/π²) |κ|² ≤ ε(κ)` on the Brillouin zone. -/
theorem mul_le_latticeLaplaceSymbol {κ : ι → ℝ} (hκ : κ ∈ brillouinZone ι) :
    4 / π ^ 2 * ∑ μ, κ μ ^ 2 ≤ latticeLaplaceSymbol κ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  obtain ⟨h₁, h₂⟩ := hκ μ (mem_univ μ)
  have habs : |κ μ / 2| ≤ π / 2 := by
    rw [abs_le]; constructor <;> linarith
  have h := mul_abs_le_abs_sin habs
  have h' : (2 / π * |κ μ / 2|) ^ 2 ≤ |sin (κ μ / 2)| ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, sq_abs, sq_abs, div_pow] at h'
  have hπ : 0 < π := pi_pos
  have : 4 / π ^ 2 * κ μ ^ 2 = 4 * (2 ^ 2 / π ^ 2 * (κ μ / 2) ^ 2) := by
    field_simp
  rw [this]
  linarith

/-- `|κ|² - ε(κ) ≤ |κ|⁴ / 12`. -/
theorem sum_sq_sub_latticeLaplaceSymbol_le (κ : ι → ℝ) :
    ∑ μ, κ μ ^ 2 - latticeLaplaceSymbol κ ≤ (∑ μ, κ μ ^ 2) ^ 2 / 12 := by
  have hcoord (x : ℝ) : x ^ 2 - 4 * sin (x / 2) ^ 2 ≤ (x ^ 2) ^ 2 / 12 := by
    have h₁ := abs_sub_sin_le (x / 2)
    have h₂ := abs_sin_le_abs (x := x / 2)
    have hfac : x ^ 2 - 4 * sin (x / 2) ^ 2 =
        (x - 2 * sin (x / 2)) * (x + 2 * sin (x / 2)) := by ring
    have hb₁ : |x - 2 * sin (x / 2)| ≤ |x| ^ 3 / 24 := by
      have : x - 2 * sin (x / 2) = 2 * (x / 2 - sin (x / 2)) := by ring
      rw [this, abs_mul, abs_two]
      rw [abs_div, abs_two] at h₁
      nlinarith [abs_nonneg x]
    have hb₂ : |x + 2 * sin (x / 2)| ≤ 2 * |x| := by
      calc |x + 2 * sin (x / 2)| ≤ |x| + |2 * sin (x / 2)| := abs_add_le _ _
        _ = |x| + 2 * |sin (x / 2)| := by rw [abs_mul, abs_two]
        _ ≤ |x| + 2 * (|x| / 2) := by rw [abs_div, abs_two] at h₂; linarith
        _ = 2 * |x| := by ring
    have hprod : |x ^ 2 - 4 * sin (x / 2) ^ 2| ≤ |x| ^ 3 / 24 * (2 * |x|) := by
      rw [hfac, abs_mul]
      exact mul_le_mul hb₁ hb₂ (abs_nonneg _) (by positivity)
    have h4 : |x| ^ 4 = (x ^ 2) ^ 2 := by
      rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
    have hx4 : |x| ^ 3 / 24 * (2 * |x|) = (x ^ 2) ^ 2 / 12 := by
      rw [← h4]; ring
    linarith [le_abs_self (x ^ 2 - 4 * sin (x / 2) ^ 2)]
  have hsum : ∑ μ, (κ μ ^ 2) ^ 2 ≤ (∑ μ, κ μ ^ 2) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun μ _ ↦ sq_nonneg _
  calc ∑ μ, κ μ ^ 2 - latticeLaplaceSymbol κ
      = ∑ μ, (κ μ ^ 2 - 4 * sin (κ μ / 2) ^ 2) := by
        rw [latticeLaplaceSymbol, Finset.sum_sub_distrib]
    _ ≤ ∑ μ, (κ μ ^ 2) ^ 2 / 12 := Finset.sum_le_sum fun μ _ ↦ hcoord (κ μ)
    _ = (∑ μ, (κ μ ^ 2) ^ 2) / 12 := by rw [Finset.sum_div]
    _ ≤ (∑ μ, κ μ ^ 2) ^ 2 / 12 := by gcongr

/-! ### Gaussian majorants on `ℝ^ι` -/

/-- `|e^{-a} - e^{-b}| ≤ (b - a) e^{-a}` for `a ≤ b`. -/
theorem Real.abs_exp_neg_sub_exp_neg_le_of_le {a b : ℝ} (hab : a ≤ b) :
    |exp (-a) - exp (-b)| ≤ (b - a) * exp (-a) := by
  have h₁ : exp (-b) ≤ exp (-a) := exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (by linarith)]
  have h₂ : exp (-b) = exp (-a) * exp (-(b - a)) := by rw [← exp_add]; ring_nf
  have h₃ : 1 - (b - a) ≤ exp (-(b - a)) := by linarith [add_one_le_exp (-(b - a))]
  rw [h₂]
  nlinarith [exp_pos (-a)]

/-- The square of the sup norm is at most the sum of squares. -/
theorem pi_norm_sq_le_sum_sq (u : ι → ℝ) : ‖u‖ ^ 2 ≤ ∑ μ, u μ ^ 2 := by
  have hnn : 0 ≤ ∑ μ, u μ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have : ‖u‖ ≤ √(∑ μ, u μ ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun μ ↦ ?_
    rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) hnn, sq_abs]
    exact Finset.single_le_sum (f := fun ν ↦ u ν ^ 2) (fun ν _ ↦ sq_nonneg _)
      (Finset.mem_univ μ)
  calc ‖u‖ ^ 2 ≤ √(∑ μ, u μ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = ∑ μ, u μ ^ 2 := sq_sqrt hnn

/-- **Gaussian moments are finite**: `|u|ⁿ e^{-c |u|²}` is integrable on `ℝ^ι` for `c > 0`, `|u|`
the Euclidean norm. -/
theorem integrable_sqrt_sum_sq_pow_mul_exp (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ι → ℝ ↦ √(∑ μ, u μ ^ 2) ^ n * exp (-(c * ∑ μ, u μ ^ 2))) := by
  set K : ℝ := 1 + n.factorial * (2 / c) ^ n
  have hbound : ∀ u : ι → ℝ, √(∑ μ, u μ ^ 2) ^ n * exp (-(c * ∑ μ, u μ ^ 2)) ≤
      K * exp (-(c / 2 * ‖u‖ ^ 2)) := fun u ↦ by
    set S := ∑ μ, u μ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hr : 0 ≤ √S := sqrt_nonneg _
    -- `r ^ n ≤ 1 + S ^ n`
    have hpow : √S ^ n ≤ 1 + S ^ n := by
      rcases le_total (√S) 1 with h | h
      · have := pow_le_one₀ hr h (n := n)
        have : 0 ≤ S ^ n := pow_nonneg hS n
        linarith
      · have h₁ : √S ^ n ≤ √S ^ (2 * n) := pow_le_pow_right₀ h (by omega)
        rw [pow_mul, sq_sqrt hS] at h₁
        linarith
    -- `S ^ n ≤ n! (2/c)^n e^{(c/2) S}`
    have hfac : S ^ n ≤ n.factorial * (2 / c) ^ n * exp (c / 2 * S) := by
      have h := pow_div_factorial_le_exp (x := c / 2 * S) (by positivity) n
      have hfpos : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
      rw [div_le_iff₀ hfpos, mul_pow] at h
      have hc2 : (c / 2) ^ n * (2 / c) ^ n = 1 := by
        rw [← mul_pow, div_mul_div_comm, mul_comm c 2, div_self (by positivity), one_pow]
      calc S ^ n = ((c / 2) ^ n * (2 / c) ^ n) * S ^ n := by rw [hc2, one_mul]
        _ = (c / 2) ^ n * S ^ n * (2 / c) ^ n := by ring
        _ ≤ exp (c / 2 * S) * n.factorial * (2 / c) ^ n := by gcongr
        _ = n.factorial * (2 / c) ^ n * exp (c / 2 * S) := by ring
    have hnorm := pi_norm_sq_le_sum_sq u
    have he₁ : exp (-(c * S)) ≤ exp (-(c / 2 * S)) := exp_le_exp.2 (by nlinarith)
    have he₂ : exp (-(c / 2 * S)) ≤ exp (-(c / 2 * ‖u‖ ^ 2)) := exp_le_exp.2 (by nlinarith)
    have hsplit : exp (-(c * S)) = exp (-(c / 2 * S)) * exp (-(c / 2 * S)) := by
      rw [← exp_add]; ring_nf
    calc √S ^ n * exp (-(c * S)) ≤ (1 + S ^ n) * exp (-(c * S)) := by gcongr
      _ = exp (-(c * S)) + S ^ n * exp (-(c * S)) := by ring
      _ ≤ exp (-(c / 2 * S)) +
          n.factorial * (2 / c) ^ n * exp (c / 2 * S) * exp (-(c * S)) := by gcongr
      _ = exp (-(c / 2 * S)) + n.factorial * (2 / c) ^ n * exp (-(c / 2 * S)) := by
          have hee : exp (c / 2 * S) * exp (-(c * S)) = exp (-(c / 2 * S)) := by
            rw [← exp_add]; ring_nf
          rw [mul_assoc (_ * _), hee]
      _ = K * exp (-(c / 2 * S)) := by ring
      _ ≤ K * exp (-(c / 2 * ‖u‖ ^ 2)) := by gcongr
  refine ((integrable_exp_neg_mul_norm_sq (volume : Measure (ι → ℝ))
    (half_pos hc)).const_mul K).mono' ?_ (Filter.Eventually.of_forall fun u ↦ ?_)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [Real.norm_of_nonneg (by positivity)]
    exact hbound u

/-! ### The asymptotics -/

/-- **Gaussian asymptotics of lattice heat integrals.** Let `P` be continuous, and near `0` equal
to a continuous function `Pₘ`, homogeneous of degree `m`, up to `O(|κ|^{m+1})` on the Brillouin
zone. Then for `s ≥ 1`
`∫_{[-π,π]^ι} e^{-s² ε(κ)} P(κ) dκ = s^{-(d+m)} ∫_{ℝ^ι} e^{-|u|²} Pₘ(u) du + O(s^{-(d+m+1)})`,
`d = card ι`: the lattice integral at large proper time `s²` is the Gaussian moment of the
principal part of `P` at zero momentum. -/
theorem exists_abs_integral_brillouinZone_sub_le {P Pm : (ι → ℝ) → ℝ} {m : ℕ}
    (hP : Continuous P) (hPm : Continuous Pm)
    (hhom : ∀ c : ℝ, 0 < c → ∀ u, Pm (c • u) = c ^ m * Pm u)
    {A B : ℝ} (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B)
    (hA : ∀ u, |Pm u| ≤ A * √(∑ μ, u μ ^ 2) ^ m)
    (hB : ∀ κ ∈ brillouinZone ι, |P κ - Pm κ| ≤ B * √(∑ μ, κ μ ^ 2) ^ (m + 1)) :
    ∃ K, ∀ s : ℝ, 1 ≤ s →
      |(∫ κ in brillouinZone ι, exp (-(s ^ 2 * latticeLaplaceSymbol κ)) * P κ) -
        (s ^ (Fintype.card ι + m))⁻¹ * ∫ u, exp (-∑ μ, u μ ^ 2) * Pm u| ≤
        K * (s ^ (Fintype.card ι + m + 1))⁻¹ := by
  set d := Fintype.card ι
  set r : (ι → ℝ) → ℝ := fun u ↦ √(∑ μ, u μ ^ 2)
  set J : ℕ → ℝ → ℝ := fun n c ↦ ∫ u : ι → ℝ, r u ^ n * exp (-(c * ∑ μ, u μ ^ 2))
  have hπ : 0 < π := pi_pos
  have hc4 : 0 < 4 / π ^ 2 := by positivity
  refine ⟨(A * J (m + 4) (4 / π ^ 2) + B * J (m + 5) (4 / π ^ 2)) / 12 + B * J (m + 1) 1 +
    A * J m (1 / 2), fun s hs ↦ ?_⟩
  have hs₀ : 0 < s := by linarith
  -- auxiliary facts
  have hS (u : ι → ℝ) : 0 ≤ ∑ μ, u μ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq_smul (u : ι → ℝ) : ∑ μ, (s⁻¹ • u) μ ^ 2 = (s ^ 2)⁻¹ * ∑ μ, u μ ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Finset.mul_sum]
  have hr_smul (u : ι → ℝ) : r (s⁻¹ • u) = s⁻¹ * r u := by
    simp only [r]
    rw [hsq_smul, sqrt_mul (by positivity), sqrt_inv, sqrt_sq hs₀.le]
  have hr_sq (u : ι → ℝ) : r u ^ 2 = ∑ μ, u μ ^ 2 := sq_sqrt (hS u)
  have hr₀ (u : ι → ℝ) : 0 ≤ r u := sqrt_nonneg _
  have hPm_smul (u : ι → ℝ) : Pm (s⁻¹ • u) = (s ^ m)⁻¹ * Pm u := by
    rw [hhom _ (inv_pos.2 hs₀), inv_pow]
  have hspow (n : ℕ) : (s ^ (n + 1))⁻¹ ≤ (s ^ n)⁻¹ :=
    inv_anti₀ (pow_pos hs₀ n) (pow_le_pow_right₀ hs (by omega))
  -- the scaled region and the decomposition
  set Z : Set (ι → ℝ) := {u | s⁻¹ • u ∈ brillouinZone ι}
  have hZ : MeasurableSet Z :=
    (isClosed_brillouinZone.preimage (continuous_const_smul s⁻¹)).measurableSet
  set g : (ι → ℝ) → ℝ := fun u ↦ exp (-∑ μ, u μ ^ 2) * Pm u
  set E₁ : (ι → ℝ) → ℝ := Z.indicator fun u ↦
    (exp (-(s ^ 2 * latticeLaplaceSymbol (s⁻¹ • u))) - exp (-∑ μ, u μ ^ 2)) * P (s⁻¹ • u)
  set E₂ : (ι → ℝ) → ℝ := Z.indicator fun u ↦
    exp (-∑ μ, u μ ^ 2) * (P (s⁻¹ • u) - (s ^ m)⁻¹ * Pm u)
  set E₃ : (ι → ℝ) → ℝ := Zᶜ.indicator fun u ↦ (s ^ m)⁻¹ * g u
  have hdecomp (u : ι → ℝ) : (brillouinZone ι).indicator
      (fun κ ↦ exp (-(s ^ 2 * latticeLaplaceSymbol κ)) * P κ) (s⁻¹ • u) =
      E₁ u + E₂ u + (s ^ m)⁻¹ * g u - E₃ u := by
    by_cases hu : u ∈ Z
    · have hu' : s⁻¹ • u ∈ brillouinZone ι := hu
      simp only [E₁, E₂, E₃, g, indicator_of_mem hu, indicator_of_mem hu',
        indicator_of_notMem (notMem_compl_iff.2 hu)]
      ring
    · have hu' : s⁻¹ • u ∉ brillouinZone ι := hu
      simp only [E₁, E₂, E₃, g, indicator_of_notMem hu, indicator_of_notMem hu',
        indicator_of_mem (mem_compl hu)]
      ring
  -- pointwise bounds
  have hP_bound (u : ι → ℝ) (hu : u ∈ Z) :
      |P (s⁻¹ • u)| ≤ (s ^ m)⁻¹ * (A * r u ^ m + B * r u ^ (m + 1)) := by
    have h₁ := hB _ hu
    have h₂ := hA (s⁻¹ • u)
    change |P (s⁻¹ • u) - Pm (s⁻¹ • u)| ≤ B * r (s⁻¹ • u) ^ (m + 1) at h₁
    change |Pm (s⁻¹ • u)| ≤ A * r (s⁻¹ • u) ^ m at h₂
    rw [hr_smul, mul_pow] at h₁ h₂
    have hle : (s⁻¹) ^ (m + 1) ≤ (s ^ m)⁻¹ := by
      rw [inv_pow]; exact hspow m
    have hm : (s⁻¹) ^ m = (s ^ m)⁻¹ := inv_pow s m
    calc |P (s⁻¹ • u)| ≤ |Pm (s⁻¹ • u)| + |P (s⁻¹ • u) - Pm (s⁻¹ • u)| := by
          have := abs_add_le (Pm (s⁻¹ • u)) (P (s⁻¹ • u) - Pm (s⁻¹ • u))
          simpa using this
      _ ≤ A * ((s⁻¹) ^ m * r u ^ m) + B * ((s⁻¹) ^ (m + 1) * r u ^ (m + 1)) := add_le_add h₂ h₁
      _ ≤ A * ((s ^ m)⁻¹ * r u ^ m) + B * ((s ^ m)⁻¹ * r u ^ (m + 1)) := by
          rw [hm]; gcongr
      _ = (s ^ m)⁻¹ * (A * r u ^ m + B * r u ^ (m + 1)) := by ring
  have hE₁ (u : ι → ℝ) : |E₁ u| ≤ (s ^ (m + 1))⁻¹ / 12 * (A * (r u ^ (m + 4) *
      exp (-(4 / π ^ 2 * ∑ μ, u μ ^ 2))) + B * (r u ^ (m + 5) *
        exp (-(4 / π ^ 2 * ∑ μ, u μ ^ 2)))) := by
    by_cases hu : u ∈ Z
    · simp only [E₁, indicator_of_mem hu, abs_mul]
      have hb := hP_bound u hu
      set a := s ^ 2 * latticeLaplaceSymbol (s⁻¹ • u)
      have ha_le : a ≤ ∑ μ, u μ ^ 2 := by
        have := latticeLaplaceSymbol_le (s⁻¹ • u)
        rw [hsq_smul] at this
        have : s ^ 2 * latticeLaplaceSymbol (s⁻¹ • u) ≤ s ^ 2 * ((s ^ 2)⁻¹ * ∑ μ, u μ ^ 2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
      have ha_ge : 4 / π ^ 2 * ∑ μ, u μ ^ 2 ≤ a := by
        have := mul_le_latticeLaplaceSymbol (show s⁻¹ • u ∈ brillouinZone ι from hu)
        rw [hsq_smul] at this
        have : s ^ 2 * (4 / π ^ 2 * ((s ^ 2)⁻¹ * ∑ μ, u μ ^ 2)) ≤
            s ^ 2 * latticeLaplaceSymbol (s⁻¹ • u) := mul_le_mul_of_nonneg_left this (by positivity)
        have hss : s ^ 2 * (4 / π ^ 2 * ((s ^ 2)⁻¹ * ∑ μ, u μ ^ 2)) =
            4 / π ^ 2 * ∑ μ, u μ ^ 2 := by field_simp
        linarith
      have hdiff : ∑ μ, u μ ^ 2 - a ≤ (∑ μ, u μ ^ 2) ^ 2 / 12 * (s ^ 2)⁻¹ := by
        have := sum_sq_sub_latticeLaplaceSymbol_le (s⁻¹ • u)
        rw [hsq_smul] at this
        have : s ^ 2 * ((s ^ 2)⁻¹ * ∑ μ, u μ ^ 2 - latticeLaplaceSymbol (s⁻¹ • u)) ≤
            s ^ 2 * (((s ^ 2)⁻¹ * ∑ μ, u μ ^ 2) ^ 2 / 12) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        have h₁ : s ^ 2 * ((s ^ 2)⁻¹ * ∑ μ, u μ ^ 2 - latticeLaplaceSymbol (s⁻¹ • u)) =
            ∑ μ, u μ ^ 2 - a := by
          simp only [a]; field_simp
        have h₂ : s ^ 2 * (((s ^ 2)⁻¹ * ∑ μ, u μ ^ 2) ^ 2 / 12) =
            (∑ μ, u μ ^ 2) ^ 2 / 12 * (s ^ 2)⁻¹ := by
          field_simp
        linarith
      have hexp : |exp (-a) - exp (-∑ μ, u μ ^ 2)| ≤
          (∑ μ, u μ ^ 2) ^ 2 / 12 * (s ^ 2)⁻¹ * exp (-(4 / π ^ 2 * ∑ μ, u μ ^ 2)) := by
        calc |exp (-a) - exp (-∑ μ, u μ ^ 2)| ≤ (∑ μ, u μ ^ 2 - a) * exp (-a) :=
              Real.abs_exp_neg_sub_exp_neg_le_of_le ha_le
          _ ≤ (∑ μ, u μ ^ 2) ^ 2 / 12 * (s ^ 2)⁻¹ * exp (-(4 / π ^ 2 * ∑ μ, u μ ^ 2)) := by
              gcongr
      have hS4 : (∑ μ, u μ ^ 2) ^ 2 = r u ^ 4 := by rw [← hr_sq]; ring
      have hs2 : (s ^ 2)⁻¹ * (s ^ m)⁻¹ ≤ (s ^ (m + 1))⁻¹ := by
        rw [← mul_inv, ← pow_add]
        exact inv_anti₀ (pow_pos hs₀ _) (pow_le_pow_right₀ hs (by omega))
      calc |exp (-a) - exp (-∑ μ, u μ ^ 2)| * |P (s⁻¹ • u)|
          ≤ ((∑ μ, u μ ^ 2) ^ 2 / 12 * (s ^ 2)⁻¹ * exp (-(4 / π ^ 2 * ∑ μ, u μ ^ 2))) *
            ((s ^ m)⁻¹ * (A * r u ^ m + B * r u ^ (m + 1))) :=
            mul_le_mul hexp hb (abs_nonneg _) (by positivity)
        _ = (s ^ 2)⁻¹ * (s ^ m)⁻¹ / 12 * (A * (r u ^ (m + 4) *
              exp (-(4 / π ^ 2 * ∑ μ, u μ ^ 2))) + B * (r u ^ (m + 5) *
                exp (-(4 / π ^ 2 * ∑ μ, u μ ^ 2)))) := by
            rw [hS4]; ring
        _ ≤ (s ^ (m + 1))⁻¹ / 12 * (A * (r u ^ (m + 4) *
              exp (-(4 / π ^ 2 * ∑ μ, u μ ^ 2))) + B * (r u ^ (m + 5) *
                exp (-(4 / π ^ 2 * ∑ μ, u μ ^ 2)))) := by
            gcongr
    · simp only [E₁, indicator_of_notMem hu, abs_zero]
      positivity
  have hE₂ (u : ι → ℝ) : |E₂ u| ≤ (s ^ (m + 1))⁻¹ * (B * (r u ^ (m + 1) *
      exp (-(1 * ∑ μ, u μ ^ 2)))) := by
    by_cases hu : u ∈ Z
    · simp only [E₂, indicator_of_mem hu, abs_mul, abs_exp, one_mul]
      have h₁ := hB _ hu
      change |P (s⁻¹ • u) - Pm (s⁻¹ • u)| ≤ B * r (s⁻¹ • u) ^ (m + 1) at h₁
      rw [hr_smul, mul_pow, hPm_smul, inv_pow] at h₁
      calc exp (-∑ μ, u μ ^ 2) * |P (s⁻¹ • u) - (s ^ m)⁻¹ * Pm u|
          ≤ exp (-∑ μ, u μ ^ 2) * (B * ((s ^ (m + 1))⁻¹ * r u ^ (m + 1))) := by gcongr
        _ = (s ^ (m + 1))⁻¹ * (B * (r u ^ (m + 1) * exp (-∑ μ, u μ ^ 2))) := by ring
    · simp only [E₂, indicator_of_notMem hu, abs_zero]
      positivity
  have hE₃ (u : ι → ℝ) : |E₃ u| ≤ (s ^ (m + 1))⁻¹ * (A * (r u ^ m *
      exp (-(1 / 2 * ∑ μ, u μ ^ 2)))) := by
    by_cases hu : u ∈ Zᶜ
    · simp only [E₃, g, indicator_of_mem hu, abs_mul, abs_exp, abs_inv,
        abs_of_pos (pow_pos hs₀ m)]
      -- outside the scaled zone `|u|² ≥ π² s²`
      have hfar : π ^ 2 * s ^ 2 ≤ ∑ μ, u μ ^ 2 := by
        have : ¬ ∀ μ, (s⁻¹ • u) μ ∈ Icc (-π) π := fun h ↦ hu (fun μ _ ↦ h μ)
        obtain ⟨μ, hμ⟩ := not_forall.1 this
        have hμ' : π < |s⁻¹ * u μ| := by
          simp only [Pi.smul_apply, smul_eq_mul, mem_Icc, not_and_or, not_le] at hμ
          rcases hμ with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [abs_mul, abs_inv, abs_of_pos hs₀, lt_inv_mul_iff₀ hs₀] at hμ'
        have hsq : (s * π) ^ 2 ≤ u μ ^ 2 := by
          rw [← sq_abs (u μ)]; exact pow_le_pow_left₀ (by positivity) hμ'.le 2
        calc π ^ 2 * s ^ 2 = (s * π) ^ 2 := by ring
          _ ≤ u μ ^ 2 := hsq
          _ ≤ ∑ ν, u ν ^ 2 := Finset.single_le_sum (f := fun ν ↦ u ν ^ 2)
              (fun ν _ ↦ sq_nonneg _) (Finset.mem_univ μ)
      have hexp : exp (-∑ μ, u μ ^ 2) ≤ s⁻¹ * exp (-(1 / 2 * ∑ μ, u μ ^ 2)) := by
        have h₁ : exp (-∑ μ, u μ ^ 2) =
            exp (-(1 / 2 * ∑ μ, u μ ^ 2)) * exp (-(1 / 2 * ∑ μ, u μ ^ 2)) := by
          rw [← exp_add]; ring_nf
        have h₂ : exp (-(1 / 2 * ∑ μ, u μ ^ 2)) ≤ s⁻¹ := by
          have hπ2 : (2 : ℝ) ≤ π ^ 2 := by nlinarith [two_le_pi]
          have h₃ : s ≤ 1 / 2 * ∑ μ, u μ ^ 2 := by nlinarith
          have h₄ : 1 / 2 * ∑ μ, u μ ^ 2 ≤ exp (1 / 2 * ∑ μ, u μ ^ 2) := by
            linarith [add_one_le_exp (1 / 2 * ∑ μ, u μ ^ 2)]
          rw [exp_neg, inv_le_inv₀ (exp_pos _) hs₀]
          linarith
        rw [h₁, mul_comm s⁻¹]
        exact mul_le_mul_of_nonneg_left h₂ (exp_pos _).le
      have hPm := hA u
      calc (s ^ m)⁻¹ * (exp (-∑ μ, u μ ^ 2) * |Pm u|)
          ≤ (s ^ m)⁻¹ * (s⁻¹ * exp (-(1 / 2 * ∑ μ, u μ ^ 2)) * (A * r u ^ m)) := by
            gcongr
        _ = (s ^ (m + 1))⁻¹ * (A * (r u ^ m * exp (-(1 / 2 * ∑ μ, u μ ^ 2)))) := by
            rw [pow_succ, mul_inv]; ring
    · simp only [E₃, indicator_of_notMem hu, abs_zero]
      positivity
  -- integrability
  have hint (n : ℕ) (c : ℝ) (hc : 0 < c) :
      Integrable (fun u : ι → ℝ ↦ r u ^ n * exp (-(c * ∑ μ, u μ ^ 2))) :=
    integrable_sqrt_sum_sq_pow_mul_exp n hc
  have hcont_smul : Continuous fun u : ι → ℝ ↦ s⁻¹ • u := continuous_const_smul _
  have hmeas₁ : AEStronglyMeasurable E₁ := by
    refine (Continuous.aestronglyMeasurable ?_).indicator hZ
    exact ((continuous_exp.comp ((continuous_const.mul
      (continuous_latticeLaplaceSymbol.comp hcont_smul)).neg)).sub
        (continuous_exp.comp (by fun_prop))).mul (hP.comp hcont_smul)
  have hmeas₂ : AEStronglyMeasurable E₂ := by
    refine (Continuous.aestronglyMeasurable ?_).indicator hZ
    exact (continuous_exp.comp (by fun_prop)).mul
      ((hP.comp hcont_smul).sub (continuous_const.mul hPm))
  have hmeas₃ : AEStronglyMeasurable E₃ := by
    refine (Continuous.aestronglyMeasurable ?_).indicator hZ.compl
    exact continuous_const.mul ((continuous_exp.comp (by fun_prop)).mul hPm)
  have hI₁ : Integrable E₁ := by
    refine (((hint (m + 4) _ hc4).const_mul A).add ((hint (m + 5) _ hc4).const_mul B)
      |>.const_mul ((s ^ (m + 1))⁻¹ / 12)).mono' hmeas₁ (Filter.Eventually.of_forall
        fun u ↦ ?_)
    rw [Real.norm_eq_abs]; exact hE₁ u
  have hI₂ : Integrable E₂ :=
    (((hint (m + 1) 1 one_pos).const_mul B).const_mul _).mono' hmeas₂
      (Filter.Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hE₂ u)
  have hI₃ : Integrable E₃ :=
    (((hint m (1 / 2) (by norm_num)).const_mul A).const_mul _).mono' hmeas₃
      (Filter.Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hE₃ u)
  have hIg : Integrable g := by
    refine ((hint m 1 one_pos).const_mul A).mono' ?_ (Filter.Eventually.of_forall fun u ↦ ?_)
    · exact Continuous.aestronglyMeasurable ((continuous_exp.comp (by fun_prop)).mul hPm)
    · simp only [g, Real.norm_eq_abs, abs_mul, abs_exp, one_mul]
      calc exp (-∑ μ, u μ ^ 2) * |Pm u| ≤ exp (-∑ μ, u μ ^ 2) * (A * r u ^ m) := by
            gcongr; exact hA u
        _ = A * (r u ^ m * exp (-∑ μ, u μ ^ 2)) := by ring
  -- the change of variables
  have hcv : (∫ κ in brillouinZone ι, exp (-(s ^ 2 * latticeLaplaceSymbol κ)) * P κ) =
      (s ^ d)⁻¹ * ∫ u, (brillouinZone ι).indicator
        (fun κ ↦ exp (-(s ^ 2 * latticeLaplaceSymbol κ)) * P κ) (s⁻¹ • u) := by
    rw [← integral_indicator isClosed_brillouinZone.measurableSet,
      Measure.integral_comp_inv_smul_of_nonneg volume _ hs₀.le, Module.finrank_fintype_fun_eq_card,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs₀.ne'), one_mul]
  have hsplit : (∫ u, (brillouinZone ι).indicator
      (fun κ ↦ exp (-(s ^ 2 * latticeLaplaceSymbol κ)) * P κ) (s⁻¹ • u)) =
      (∫ u, E₁ u) + (∫ u, E₂ u) + (s ^ m)⁻¹ * (∫ u, g u) - ∫ u, E₃ u := by
    simp_rw [hdecomp]
    have h₁ : Integrable fun u ↦ E₁ u + E₂ u + (s ^ m)⁻¹ * g u :=
      (hI₁.add hI₂).add (hIg.const_mul _)
    have h₂ : Integrable fun u ↦ E₁ u + E₂ u := hI₁.add hI₂
    have e₁ : (∫ u, (E₁ u + E₂ u + (s ^ m)⁻¹ * g u - E₃ u)) =
        (∫ u, (E₁ u + E₂ u + (s ^ m)⁻¹ * g u)) - ∫ u, E₃ u := integral_sub h₁ hI₃
    have e₂ : (∫ u, (E₁ u + E₂ u + (s ^ m)⁻¹ * g u)) =
        (∫ u, (E₁ u + E₂ u)) + ∫ u, (s ^ m)⁻¹ * g u := integral_add h₂ (hIg.const_mul _)
    have e₃ : (∫ u, (E₁ u + E₂ u)) = (∫ u, E₁ u) + ∫ u, E₂ u := integral_add hI₁ hI₂
    rw [e₁, e₂, e₃, integral_const_mul]
  have hb₁ : |∫ u, E₁ u| ≤ (s ^ (m + 1))⁻¹ / 12 *
      (A * J (m + 4) (4 / π ^ 2) + B * J (m + 5) (4 / π ^ 2)) := by
    have hf₁ := (hint (m + 4) _ hc4).const_mul A
    have hf₂ := (hint (m + 5) _ hc4).const_mul B
    have hmaj : Integrable fun u ↦ (s ^ (m + 1))⁻¹ / 12 *
        (A * (r u ^ (m + 4) * exp (-(4 / π ^ 2 * ∑ μ, u μ ^ 2))) +
          B * (r u ^ (m + 5) * exp (-(4 / π ^ 2 * ∑ μ, u μ ^ 2)))) :=
      (hf₁.add hf₂).const_mul _
    have h := norm_integral_le_of_norm_le hmaj
      (Filter.Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hE₁ u)
    have e : (∫ u, (A * (r u ^ (m + 4) * exp (-(4 / π ^ 2 * ∑ μ, u μ ^ 2))) +
        B * (r u ^ (m + 5) * exp (-(4 / π ^ 2 * ∑ μ, u μ ^ 2))))) =
        (∫ u, A * (r u ^ (m + 4) * exp (-(4 / π ^ 2 * ∑ μ, u μ ^ 2)))) +
          ∫ u, B * (r u ^ (m + 5) * exp (-(4 / π ^ 2 * ∑ μ, u μ ^ 2))) :=
      integral_add hf₁ hf₂
    rw [Real.norm_eq_abs, integral_const_mul, e, integral_const_mul, integral_const_mul] at h
    exact h
  have hb₂ : |∫ u, E₂ u| ≤ (s ^ (m + 1))⁻¹ * (B * J (m + 1) 1) := by
    have h := norm_integral_le_of_norm_le (((hint (m + 1) 1 one_pos).const_mul B).const_mul
      ((s ^ (m + 1))⁻¹)) (Filter.Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs]; exact hE₂ u)
    rw [Real.norm_eq_abs, integral_const_mul, integral_const_mul] at h
    exact h
  have hb₃ : |∫ u, E₃ u| ≤ (s ^ (m + 1))⁻¹ * (A * J m (1 / 2)) := by
    have h := norm_integral_le_of_norm_le (((hint m (1 / 2) (by norm_num)).const_mul A).const_mul
      ((s ^ (m + 1))⁻¹)) (Filter.Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs]; exact hE₃ u)
    rw [Real.norm_eq_abs, integral_const_mul, integral_const_mul] at h
    exact h
  -- assembly
  have hg_eq : (∫ u, exp (-∑ μ, u μ ^ 2) * Pm u) = ∫ u, g u := rfl
  rw [hcv, hsplit, hg_eq]
  have hpow_add : (s ^ (d + m))⁻¹ = (s ^ d)⁻¹ * (s ^ m)⁻¹ := by rw [pow_add, mul_inv]
  have hpow_add' : (s ^ (d + m + 1))⁻¹ = (s ^ d)⁻¹ * (s ^ (m + 1))⁻¹ := by
    rw [add_assoc, pow_add, mul_inv]
  rw [hpow_add, hpow_add']
  have hsd : 0 < (s ^ d)⁻¹ := inv_pos.2 (pow_pos hs₀ d)
  have key : (s ^ d)⁻¹ * ((∫ u, E₁ u) + (∫ u, E₂ u) + (s ^ m)⁻¹ * (∫ u, g u) - ∫ u, E₃ u) -
      (s ^ d)⁻¹ * (s ^ m)⁻¹ * (∫ u, g u) =
      (s ^ d)⁻¹ * ((∫ u, E₁ u) + (∫ u, E₂ u) - ∫ u, E₃ u) := by ring
  rw [key, abs_mul, abs_of_pos hsd]
  have htri : |(∫ u, E₁ u) + (∫ u, E₂ u) - ∫ u, E₃ u| ≤
      |∫ u, E₁ u| + |∫ u, E₂ u| + |∫ u, E₃ u| := by
    calc |(∫ u, E₁ u) + (∫ u, E₂ u) - ∫ u, E₃ u|
        ≤ |(∫ u, E₁ u) + ∫ u, E₂ u| + |∫ u, E₃ u| := abs_sub _ _
      _ ≤ |∫ u, E₁ u| + |∫ u, E₂ u| + |∫ u, E₃ u| := by
          gcongr; exact abs_add_le _ _
  calc (s ^ d)⁻¹ * |(∫ u, E₁ u) + (∫ u, E₂ u) - ∫ u, E₃ u|
      ≤ (s ^ d)⁻¹ * ((s ^ (m + 1))⁻¹ / 12 *
          (A * J (m + 4) (4 / π ^ 2) + B * J (m + 5) (4 / π ^ 2)) +
        (s ^ (m + 1))⁻¹ * (B * J (m + 1) 1) + (s ^ (m + 1))⁻¹ * (A * J m (1 / 2))) := by
        gcongr
        linarith
    _ = ((A * J (m + 4) (4 / π ^ 2) + B * J (m + 5) (4 / π ^ 2)) / 12 + B * J (m + 1) 1 +
        A * J m (1 / 2)) * ((s ^ d)⁻¹ * (s ^ (m + 1))⁻¹) := by ring
