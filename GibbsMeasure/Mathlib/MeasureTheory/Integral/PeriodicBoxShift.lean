/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PeriodicContourShift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Real shifts of a box integral of a periodic function

Let `F` on `ι → ℝ` (`ι` finite) be continuous and periodic of period `b - a` in every coordinate.
Then its integral over the box `[a, b]^ι` does not change when the argument is shifted by any
real vector (`MeasureTheory.integral_pi_Icc_add_eq_of_periodic`):

  `∫_{[a, b]^ι} F (θ + c) dθ = ∫_{[a, b]^ι} F θ dθ`.

This is the invariance of the average over a fundamental domain of `(ℝ / (b - a) ℤ)^ι` under
translations; for `[a, b] = [-π, π]` it is the statement that a twist average does not see a
constant background (QED3, the harmonic twist average of the matter measures).

* `MeasureTheory.integral_pi_Icc_add_single_eq_of_periodic`: one coordinate, by Fubini through
  `Complex.insertCoord` (`integral_pi_Icc_eq_integral_insertCoord`) and the one-variable
  periodicity `Function.Periodic.intervalIntegral_add_eq`.

Searched (pin `d13f23b7`): Mathlib's `Function.Periodic.intervalIntegral_add_eq` is one variable;
the carrier's `Complex.integral_pi_Icc_add_mul_I_eq_of_seam` (`PeriodicContourShift`) shifts the
box in the imaginary directions.
-/

@[expose] public section

noncomputable section

open Set

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A real shift of one coordinate of a box integral of a periodic function**: for `F`
continuous and periodic of period `b - a` in the coordinate `j`,
`∫_{[a, b]^ι} F (θ + c e_j) dθ = ∫_{[a, b]^ι} F θ dθ`. -/
theorem integral_pi_Icc_add_single_eq_of_periodic (j : ι) {a b : ℝ} (hab : a ≤ b)
    {F : (ι → ℝ) → E} (hF : Continuous F)
    (hper : ∀ θ, F (θ + Pi.single j (b - a)) = F θ) (c : ℝ) :
    ∫ θ in univ.pi (fun _ ↦ Icc a b), F (θ + Pi.single j c) =
      ∫ θ in univ.pi (fun _ ↦ Icc a b), F θ := by
  have hK : IsCompact (univ.pi fun _ : ι ↦ Icc a b) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hF' : Continuous fun θ ↦ F (θ + Pi.single j c) :=
    hF.comp (continuous_id.add continuous_const)
  rw [integral_pi_Icc_eq_integral_insertCoord j hab (hF'.continuousOn.integrableOn_compact hK),
    integral_pi_Icc_eq_integral_insertCoord j hab (hF.continuousOn.integrableOn_compact hK)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have hins : ∀ x d, Complex.insertCoord j (x, ξ) + Pi.single j d =
      Complex.insertCoord j (x + d, ξ) := fun x d ↦ by
    funext i
    by_cases h : i = j
    · subst h
      simp [Complex.insertCoord_apply]
    · simp [Complex.insertCoord_apply, h]
  have hp : Function.Periodic (fun x ↦ F (Complex.insertCoord j (x, ξ))) (b - a) := fun x ↦ by
    simp only
    rw [← hins, hper]
  simp only [hins]
  calc ∫ x in a..b, F (Complex.insertCoord j (x + c, ξ))
      = ∫ x in a + c..b + c, F (Complex.insertCoord j (x, ξ)) :=
        intervalIntegral.integral_comp_add_right (fun x ↦ F (Complex.insertCoord j (x, ξ))) c
    _ = ∫ x in a..b, F (Complex.insertCoord j (x, ξ)) := by
        have h := hp.intervalIntegral_add_eq (a + c) a
        rwa [show a + c + (b - a) = b + c by ring, show a + (b - a) = b by ring] at h

/-- **A real shift of a box integral of a function periodic in every coordinate**: for `F`
continuous and periodic of period `b - a` in each coordinate and every `c : ι → ℝ`,
`∫_{[a, b]^ι} F (θ + c) dθ = ∫_{[a, b]^ι} F θ dθ`. -/
theorem integral_pi_Icc_add_eq_of_periodic {a b : ℝ} (hab : a ≤ b) {F : (ι → ℝ) → E}
    (hF : Continuous F) (hper : ∀ j θ, F (θ + Pi.single j (b - a)) = F θ) (c : ι → ℝ) :
    ∫ θ in univ.pi (fun _ ↦ Icc a b), F (θ + c) = ∫ θ in univ.pi (fun _ ↦ Icc a b), F θ := by
  have key : ∀ s : Finset ι, ∫ θ in univ.pi (fun _ ↦ Icc a b),
      F (θ + ∑ i ∈ s, Pi.single i (c i)) = ∫ θ in univ.pi (fun _ ↦ Icc a b), F θ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      have hG : Continuous fun θ ↦ F (θ + ∑ i ∈ s, Pi.single i (c i)) :=
        hF.comp (continuous_id.add continuous_const)
      have hGper : ∀ θ, (fun θ ↦ F (θ + ∑ i ∈ s, Pi.single i (c i)))
          (θ + Pi.single j (b - a)) = (fun θ ↦ F (θ + ∑ i ∈ s, Pi.single i (c i))) θ :=
        fun θ ↦ by
          simp only
          rw [add_right_comm, hper]
      have h1 := integral_pi_Icc_add_single_eq_of_periodic j hab hG hGper (c j)
      simp only at h1
      rw [← ih, ← h1]
      simp only [add_assoc]
  have h := key Finset.univ
  rwa [Finset.univ_sum_single] at h

end MeasureTheory
