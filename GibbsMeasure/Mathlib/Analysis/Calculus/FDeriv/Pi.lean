/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The derivative of a map into a finite double product, read at one component

`fderiv_apply` reads the derivative of a differentiable `Φ : E → Π i, F' i` at one component.
This file gives the two-index form for `Φ : E → Π j, R j → F` over finite index types, with
the differentiability of every component as the hypothesis (`differentiableAt_pi`).

## Main statements

* `fderiv_apply_apply_of_differentiableAt`: `fderiv Φ z v j c = fderiv (fun z ↦ Φ z j c) z v`.
-/

@[expose] public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The derivative of a map into a finite double product, read at one component**: if every
component `z ↦ Φ z j c` is differentiable at `z`, then `fderiv Φ z v j c` is the derivative of
that component applied to `v`. -/
theorem fderiv_apply_apply_of_differentiableAt {J : Type*} [Finite J] {R : J → Type*}
    [∀ j, Finite (R j)] {Φ : E → (j : J) → R j → F} {z : E}
    (h : ∀ j c, DifferentiableAt 𝕜 (fun z ↦ Φ z j c) z) (v : E) (j : J) (c : R j) :
    fderiv 𝕜 Φ z v j c = fderiv 𝕜 (fun z ↦ Φ z j c) z v := by
  have := Fintype.ofFinite J
  have := fun j ↦ Fintype.ofFinite (R j)
  have hΦ : DifferentiableAt 𝕜 Φ z :=
    differentiableAt_pi.2 fun j ↦ differentiableAt_pi.2 fun c ↦ h j c
  have hc : HasFDerivAt (fun z ↦ Φ z j c)
      ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : R j ↦ F) c).comp
        ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun j : J ↦ R j → F) j).comp
          (fderiv 𝕜 Φ z))) z :=
    (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : R j ↦ F) c).hasFDerivAt.comp z
      ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun j : J ↦ R j → F) j).hasFDerivAt.comp z
        hΦ.hasFDerivAt)
  rw [hc.fderiv]
  rfl
