/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Derivatives of maps that read their argument through a projection

If `f z = f (P z)` for a continuous linear map `P`, the derivative of `f` at `0` reads its
direction through `P` as well: `fderiv f 0 (P w) = fderiv f 0 w` (when `f` is not differentiable
at `0` both sides vanish). For a family `f Y z = f (P Y) (P z)` with `P` idempotent, a bound
`‖fderiv (f Y) 0 - fderiv (f 0) 0‖ ≤ K ‖Y‖` on a ball localises to
`‖fderiv (f Y) 0 w - fderiv (f 0) 0 w‖ ≤ K ρ ‖P w‖` whenever `‖P Y‖ ≤ ρ`: only the part of `Y`
and of `w` seen by `P` enters.

* `fderiv_zero_apply_map_eq_of_forall_eq`: the derivative at `0` reads its direction through `P`.
* `norm_fderiv_zero_apply_sub_le_of_forall_eq_map`: the localised difference bound.
* `fderiv_zero_apply_eq_of_eventuallyEq_comp`: near `0`, `f = Ad ∘ g ∘ T` for continuous linear
  maps `T`, `Ad` and `g` differentiable at `0` give `fderiv f 0 w = Ad (fderiv g 0 (T w))`.
-/

@[expose] public section

open Filter Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The derivative at `0` of a map that reads its argument through `P` reads its direction
through `P`**: if `f z = f (P z)` for every `z`, then `fderiv f 0 (P w) = fderiv f 0 w`. -/
theorem fderiv_zero_apply_map_eq_of_forall_eq {f : E → F} (P : E →L[𝕜] E)
    (hf : ∀ z, f z = f (P z)) (w : E) : fderiv 𝕜 f 0 (P w) = fderiv 𝕜 f 0 w := by
  by_cases hd : DifferentiableAt 𝕜 f 0
  · have hfP : f ∘ P = f := funext fun z ↦ (hf z).symm
    have hP0 : P 0 = 0 := map_zero P
    have h := fderiv_comp (x := (0 : E)) (g := f) (by rw [hP0]; exact hd) P.differentiableAt
    rw [hfP, hP0, P.fderiv] at h
    exact (DFunLike.congr_fun h w).symm
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- **A difference bound of derivatives localises to the part seen by a projection**: let
`f Y z = f (P Y) (P z)` with `P` idempotent, and `‖fderiv (f Y) 0 - fderiv (f 0) 0‖ ≤ K ‖Y‖` for
`‖Y‖ ≤ R`. If `‖P Y‖ ≤ ρ ≤ R`, then
`‖fderiv (f Y) 0 w - fderiv (f 0) 0 w‖ ≤ K ρ ‖P w‖` for every direction `w`. -/
theorem norm_fderiv_zero_apply_sub_le_of_forall_eq_map {f : E → E → F} (P : E →L[𝕜] E)
    (hPP : ∀ v, P (P v) = P v) (hf : ∀ Y z, f Y z = f (P Y) (P z)) {K R ρ : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ Y, ‖Y‖ ≤ R → ‖fderiv 𝕜 (f Y) 0 - fderiv 𝕜 (f 0) 0‖ ≤ K * ‖Y‖) {Y : E}
    (hY : ‖P Y‖ ≤ ρ) (hρ : ρ ≤ R) (w : E) :
    ‖fderiv 𝕜 (f Y) 0 w - fderiv 𝕜 (f 0) 0 w‖ ≤ K * ρ * ‖P w‖ := by
  have hP0 : P 0 = 0 := map_zero P
  have hY' : f Y = f (P Y) := funext fun z ↦ by rw [hf Y z, hf (P Y) z, hPP]
  have h1 : fderiv 𝕜 (f (P Y)) 0 (P w) = fderiv 𝕜 (f (P Y)) 0 w :=
    fderiv_zero_apply_map_eq_of_forall_eq P (fun z ↦ by rw [hf (P Y) z, hf (P Y) (P z), hPP, hPP]) w
  have h0 : fderiv 𝕜 (f 0) 0 (P w) = fderiv 𝕜 (f 0) 0 w :=
    fderiv_zero_apply_map_eq_of_forall_eq P (fun z ↦ by rw [hf 0 z, hf 0 (P z), hP0, hPP]) w
  rw [hY', ← h1, ← h0, ← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have hK' := hK (P Y) (hY.trans hρ)
  calc ‖fderiv 𝕜 (f (P Y)) 0 - fderiv 𝕜 (f 0) 0‖ * ‖P w‖ ≤ K * ‖P Y‖ * ‖P w‖ :=
        mul_le_mul_of_nonneg_right hK' (norm_nonneg _)
    _ ≤ K * ρ * ‖P w‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY hK0) (norm_nonneg _)

/-- **The derivative at `0` through continuous linear maps on both sides**: if `f = Ad ∘ g ∘ T`
near `0`, with `T`, `Ad` continuous linear and `g` differentiable at `0`, then
`fderiv f 0 w = Ad (fderiv g 0 (T w))`. -/
theorem fderiv_zero_apply_eq_of_eventuallyEq_comp {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {f : E → F} {g : E → G} (T : E →L[𝕜] E) (Ad : G →L[𝕜] F)
    (hev : f =ᶠ[𝓝 0] fun z ↦ Ad (g (T z))) (hg : DifferentiableAt 𝕜 g 0) (w : E) :
    fderiv 𝕜 f 0 w = Ad (fderiv 𝕜 g 0 (T w)) := by
  have hg' : HasFDerivAt g (fderiv 𝕜 g 0) (T 0) := by
    rw [map_zero]
    exact hg.hasFDerivAt
  have h₁ : HasFDerivAt (fun z ↦ Ad (g (T z))) (Ad.comp ((fderiv 𝕜 g 0).comp T)) 0 :=
    Ad.hasFDerivAt.comp (0 : E) (hg'.comp (0 : E) T.hasFDerivAt)
  have h : HasFDerivAt f (Ad.comp ((fderiv 𝕜 g 0).comp T)) 0 :=
    HasFDerivAt.congr_of_eventuallyEq h₁ hev
  rw [h.fderiv]
  rfl
