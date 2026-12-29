/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The derivative vanishes along a line on which the map is constant

If `t ↦ f (x + t • v)` is constant, then `fderiv 𝕜 f x v = 0`: when `f` is differentiable at `x`
this is the line derivative of a constant (`HasFDerivAt.hasLineDerivAt`), and otherwise the
derivative is `0`. The two-index form reads one component of a map into a double product: a
component that does not see the direction `v` has derivative `0` in that direction (the locality
of a derivative).

## Main statements

* `fderiv_apply_eq_zero_of_forall_add_smul_eq`
* `fderiv_apply_apply_eq_zero_of_forall_add_smul_eq`
-/

@[expose] public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The derivative vanishes along a line of constancy**: if `f (x + t • v) = f x` for every
scalar `t`, then `fderiv 𝕜 f x v = 0`. -/
theorem fderiv_apply_eq_zero_of_forall_add_smul_eq {f : E → F} {x v : E}
    (h : ∀ t : 𝕜, f (x + t • v) = f x) : fderiv 𝕜 f x v = 0 := by
  by_cases hf : DifferentiableAt 𝕜 f x
  · have h1 : HasDerivAt (fun t : 𝕜 ↦ f (x + t • v)) (fderiv 𝕜 f x v) 0 :=
      hf.hasFDerivAt.hasLineDerivAt v
    have h2 : (fun t : 𝕜 ↦ f (x + t • v)) = fun _ ↦ f x := funext h
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const 0 (f x))
  · rw [fderiv_zero_of_not_differentiableAt hf]
    rfl

/-- **A component that does not see a direction has derivative `0` in it**: for
`Φ : E → Π j, R j → F`, if `Φ (z + t • v) j c = Φ z j c` for every scalar `t`, then
`fderiv 𝕜 Φ z v j c = 0` (finite index types). No differentiability is assumed: when `Φ` is not
differentiable at `z` its derivative is `0`. -/
theorem fderiv_apply_apply_eq_zero_of_forall_add_smul_eq {J : Type*} [Finite J] {R : J → Type*}
    [∀ j, Finite (R j)] {Φ : E → (j : J) → R j → F} {z v : E} {j : J} {c : R j}
    (h : ∀ t : 𝕜, Φ (z + t • v) j c = Φ z j c) : fderiv 𝕜 Φ z v j c = 0 := by
  have := Fintype.ofFinite J
  have := fun j ↦ Fintype.ofFinite (R j)
  by_cases hΦ : DifferentiableAt 𝕜 Φ z
  · have hc : HasFDerivAt (fun z ↦ Φ z j c)
        ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : R j ↦ F) c).comp
          ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun j : J ↦ R j → F) j).comp
            (fderiv 𝕜 Φ z))) z :=
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : R j ↦ F) c).hasFDerivAt.comp z
        ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun j : J ↦ R j → F) j).hasFDerivAt.comp z
          hΦ.hasFDerivAt)
    have e := fderiv_apply_eq_zero_of_forall_add_smul_eq (𝕜 := 𝕜) (f := fun z ↦ Φ z j c) h
    rw [hc.fderiv] at e
    exact e
  · rw [fderiv_zero_of_not_differentiableAt hΦ]
    rfl
