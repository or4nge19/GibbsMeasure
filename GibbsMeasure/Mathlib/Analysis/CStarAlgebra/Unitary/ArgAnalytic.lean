/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary
public import Mathlib.Topology.Algebra.Module.Star

/-!
# Calculus of self-adjoint-valued maps and of the argument of a unitary

For a C⋆-algebra `A`, maps with values in `selfAdjoint A` are differentiable or analytic as soon
as their values in `A` are: the self-adjoint part `selfAdjointPartL ℝ A` is a continuous left
inverse of the inclusion (`selfAdjointPartL_coe`).

* `HasDerivAt.of_coe_selfAdjoint`, `AnalyticAt.of_coe_selfAdjoint`.
* `Unitary.exists_analyticAt_coe_argSelfAdjoint`: **the argument of an analytic family of
  unitaries near `1` is analytic**, on a fixed ball around `1` (through the local logarithm,
  `Unitary.exists_argSelfAdjoint_eq_log`).

Searched: Mathlib at the pin (`selfAdjointPartL`, `selfAdjointPart_comp_subtype_selfAdjoint`,
`Unitary.argSelfAdjoint`; no calculus of `argSelfAdjoint`); carrier:
`Unitary.exists_argSelfAdjoint_eq_log` (`Haar/Unitary`), `hasDerivAt_argSelfAdjoint_comp`
(`LinearisedAverage`, derivative along a curve).
-/

@[expose] public section

open Complex Filter

variable {A : Type*} [CStarAlgebra A]

/-- The self-adjoint part of a self-adjoint element is itself. -/
@[simp]
theorem selfAdjointPartL_coe (a : selfAdjoint A) : selfAdjointPartL ℝ A (a : A) = a :=
  LinearMap.congr_fun (selfAdjointPart_comp_subtype_selfAdjoint (R := ℝ) (A := A)) a

/-- A curve in `selfAdjoint A` has the derivative of its values in `A`. -/
theorem HasDerivAt.of_coe_selfAdjoint {F : ℝ → selfAdjoint A} {v : selfAdjoint A} {t₀ : ℝ}
    (h : HasDerivAt (fun t ↦ (F t : A)) (v : A) t₀) : HasDerivAt F v t₀ := by
  have h' := (selfAdjointPartL ℝ A).hasFDerivAt.comp_hasDerivAt t₀ h
  refine (h'.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · exact (selfAdjointPartL_coe (F t)).symm
  · exact selfAdjointPartL_coe v

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A self-adjoint-valued map whose values in `A` are analytic is analytic. -/
theorem AnalyticAt.of_coe_selfAdjoint {f : P → selfAdjoint A} {p₀ : P}
    (hf : AnalyticAt ℝ (fun p ↦ (f p : A)) p₀) : AnalyticAt ℝ f p₀ := by
  have h := ((selfAdjointPartL ℝ A).analyticAt _).comp hf
  exact h.congr (Eventually.of_forall fun p ↦ selfAdjointPartL_coe (f p))

namespace Unitary

/-- **The argument of an analytic family of unitaries near `1` is analytic**: there is `r > 0`
such that `p ↦ arg (f p)` is analytic at every `p₀` where `f` is analytic with `f p₀` within `r`
of `1`. -/
theorem exists_analyticAt_coe_argSelfAdjoint : ∃ r > 0, ∀ {f : P → unitary A} {p₀ : P},
    AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ → ‖(f p₀ : A) - 1‖ < r →
      AnalyticAt ℝ (fun p ↦ (argSelfAdjoint (f p) : A)) p₀ := by
  obtain ⟨ℓ, r, hr, han, -, harg⟩ := exists_argSelfAdjoint_eq_log (A := A)
  refine ⟨r, hr, fun {f p₀} hf h₀ ↦ ?_⟩
  have hc : ContinuousAt (fun p ↦ ‖(f p : A) - 1‖) p₀ :=
    (hf.continuousAt.sub continuousAt_const).norm
  have h₁ : AnalyticAt ℝ (fun p ↦ ℓ (f p : A)) p₀ :=
    AnalyticAt.comp (g := ℓ) (f := fun p ↦ (f p : A)) (han _ h₀).restrictScalars hf
  have hℓ : AnalyticAt ℝ (fun p ↦ -(I • ℓ (f p : A))) p₀ := (h₁.const_smul (c := I)).neg
  refine hℓ.congr ?_
  filter_upwards [hc.eventually (gt_mem_nhds h₀)] with p hp
  exact (harg (f p) hp).symm

end Unitary
