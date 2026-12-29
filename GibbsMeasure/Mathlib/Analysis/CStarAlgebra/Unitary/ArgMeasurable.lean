/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Measurability of the argument of a unitary

`Unitary.argSelfAdjoint u = cfc arg u` is continuous only where `-1` is not in the spectrum. It is
nevertheless Borel measurable on the unitary group of every C⋆-algebra in which unitaries have
finite spectrum (`Unitary.measurable_argSelfAdjoint`), in particular on `U(n)`
(`Matrix.measurable_argSelfAdjoint`).

**Proof.** The principal argument on the unit circle is the pointwise limit of the continuous
functions `argApprox k`: the argument `t ∈ (-π, π]` is sent to `max t (π - 2πk (t + π))`, which
is `π` at `t = -π` and at `t = π`, so it descends to the circle, and it equals `t` for `k` large
(`eventually_argApprox_eq`). For each `k`, `u ↦ cfc (argApprox k) u` is continuous on the unitary
group (`ContinuousOn.cfc'` on the unit circle). On a finite spectrum the approximants eventually
agree with the argument at every point, so the continuous functional calculi eventually agree with
`argSelfAdjoint u` (`cfc_congr`). A pointwise limit of measurable functions into a metrizable
space is measurable.
-/

@[expose] public section

open Complex Filter Topology Real

namespace Complex

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- **The continuous approximants of the principal argument**: the argument `t ∈ (-π, π]` sent to
`max t (π - 2πk (t + π))`, read on the circle `ℝ / 2πℤ`. -/
noncomputable def argApprox (k : ℕ) (z : ℂ) : ℝ :=
  AddCircle.liftIco (2 * π) (-π) (fun t ↦ max t (π - 2 * π * k * (t + π))) (arg z : Real.Angle)

theorem argApprox_eq (k : ℕ) (z : ℂ) :
    argApprox k z = max (arg z) (π - 2 * π * k * (arg z + π)) := by
  have hz := neg_pi_lt_arg z
  have hz' := arg_le_pi z
  rcases hz'.lt_or_eq with h | h
  · exact AddCircle.liftIco_coe_apply ⟨hz.le, by linarith⟩
  · have e : (arg z : Real.Angle) = ((-π : ℝ) : Real.Angle) := by
      rw [h, Real.Angle.coe_neg, Real.Angle.neg_coe_pi]
    have h2 : (0 : ℝ) ≤ 2 * π * k * (π + π) := by positivity
    have hv : max (-π) (π - 2 * π * k * (-π + π)) =
        max (arg z) (π - 2 * π * k * (arg z + π)) := by
      rw [h, neg_add_cancel, mul_zero, sub_zero, max_eq_right (by linarith [pi_pos]),
        max_eq_left (by linarith)]
    rw [argApprox, e]
    exact (AddCircle.liftIco_coe_apply (show -π ∈ Set.Ico (-π) (-π + 2 * π) by
      constructor <;> linarith [pi_pos])).trans hv

theorem continuousAt_argApprox (k : ℕ) {z : ℂ} (hz : z ≠ 0) : ContinuousAt (argApprox k) z := by
  have hc : Continuous (AddCircle.liftIco (2 * π) (-π)
      (fun t : ℝ ↦ max t (π - 2 * π * k * (t + π)))) := by
    refine AddCircle.liftIco_continuous ?_ (continuous_id.max (by fun_prop)).continuousOn
    rw [show -π + 2 * π = π by ring]
    have h2 : (0 : ℝ) ≤ 2 * π * k * (π + π) := by positivity
    simp only [neg_add_cancel, mul_zero, sub_zero]
    rw [max_eq_right (by linarith [pi_pos]), max_eq_left (by linarith)]
  exact hc.continuousAt.comp (continuousAt_arg_coe_angle hz)

/-- **The approximants are eventually the argument** at every point. -/
theorem eventually_argApprox_eq (z : ℂ) : ∀ᶠ k : ℕ in atTop, argApprox k z = arg z := by
  have hz := neg_pi_lt_arg z
  have hpos : 0 < 2 * π * (arg z + π) := by
    have := pi_pos
    have : 0 < arg z + π := by linarith
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((π - arg z) / (2 * π * (arg z + π)))
  filter_upwards [eventually_ge_atTop N] with k hk
  rw [argApprox_eq, max_eq_left]
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_lt_iff₀ hpos] at hN
  nlinarith

end Complex

namespace Unitary

variable {A : Type*} [CStarAlgebra A]

/-- **The argument of a unitary is measurable** on the unitary group of a C⋆-algebra whose
unitaries have finite spectrum: it is the pointwise limit of the continuous maps
`u ↦ cfc (argApprox k) u`. -/
theorem measurable_argSelfAdjoint [MeasurableSpace A] [BorelSpace A]
    (hfin : ∀ u : unitary A, (spectrum ℂ (u : A)).Finite) :
    Measurable (argSelfAdjoint : unitary A → selfAdjoint A) := by
  set F : ℕ → unitary A → A := fun k u ↦ cfc (fun z ↦ (argApprox k z : ℂ)) (u : A) with hF
  have hcont (k : ℕ) : Continuous (F k) := by
    rw [← continuousOn_univ]
    refine ContinuousOn.cfc' (isCompact_sphere (0 : ℂ) 1) _ continuous_subtype_val.continuousOn
      (fun u _ ↦ spectrum.subset_circle_of_unitary u.2) (fun u _ ↦ inferInstance) ?_
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    exact (continuous_ofReal.continuousAt.comp (continuousAt_argApprox k hz0)).continuousWithinAt
  have hlim : Tendsto F atTop (𝓝 fun u ↦ (argSelfAdjoint u : A)) := by
    refine tendsto_pi_nhds.2 fun u ↦ tendsto_const_nhds.congr' ?_
    have hall := ((hfin u).eventually_all (l := atTop)).2 fun z _ ↦ eventually_argApprox_eq z
    filter_upwards [hall] with k hk
    simp only [hF, argSelfAdjoint_coe]
    exact (cfc_congr fun z hz ↦ by simp [hk z hz]).symm
  exact (measurable_of_tendsto_metrizable (fun k ↦ (hcont k).measurable) hlim).subtype_mk

end Unitary

namespace Matrix

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The argument on `U(n)` is measurable.** -/
theorem measurable_argSelfAdjoint :
    Measurable (Unitary.argSelfAdjoint : unitary (Matrix n n ℂ) → selfAdjoint (Matrix n n ℂ)) :=
  Unitary.measurable_argSelfAdjoint fun u ↦ Matrix.finite_spectrum (u : Matrix n n ℂ)

end Matrix
