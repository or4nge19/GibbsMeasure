/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Two derivatives of a continuous multilinear map along a curve on the diagonal

For a continuous multilinear map `f` on copies of `E` indexed by a finite type `ι` and a map
`g : G → E`, the map `y ↦ f (g y, …, g y)` has the derivative
`u ↦ ∑_i f (g x, …, Dg(x) u, …, g x)`, with `Dg(x) u` in the slot `i`
(`ContinuousMultilinearMap.fderiv_diagonal_comp_apply`). When `g` is `C²` at `x`, two derivatives
act on one slot or on two different slots: `D²(y ↦ f (g y, …, g y))(x)[u, v]` is the sum over the
slots `i` of `f` with `D²g(x)[u, v]` in the slot `i`, plus the sum over the ordered pairs `i ≠ j`
of `f` with `Dg(x) u` in the slot `i` and `Dg(x) v` in the slot `j`, and `g x` in the other slots
(`ContinuousMultilinearMap.iteratedFDeriv_two_apply_diagonal_comp`).

## Searches

Mathlib has the first derivative of `y ↦ f (g₁ y, …, gₙ y)` (`HasFDerivAt.multilinear_comp`) and
the `n`-th derivative of `x ↦ f (x, …, x)`
(`ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal`); no declaration gives the second
derivative of `y ↦ f (g y, …, g y)` (search `multilinear_comp`, `comp_diagonal`,
`iteratedFDeriv_two_apply`).
-/

@[expose] public section

open Finset Function Filter Topology

namespace ContinuousMultilinearMap

variable {𝕜 ι E F G : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The derivative of `y ↦ f (g y, …, g y)` is `∑_i f (g x, …, g', …, g x)`, with `g'` in the
slot `i`. -/
theorem hasFDerivAt_diagonal_comp (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F)
    {g : G → E} {g' : G →L[𝕜] E} {x : G} (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f fun _ ↦ g y)
      (∑ i, (f.toContinuousLinearMap (fun _ ↦ g x) i).comp g') x :=
  HasFDerivAt.multilinear_comp (f := f) (g := fun _ ↦ g) (g' := fun _ ↦ g') fun _ ↦ hg

/-- The derivative of `y ↦ f (g y, …, g y)` along `u` is `∑_i f (g x, …, Dg(x) u, …, g x)`, with
`Dg(x) u` in the slot `i`. -/
theorem fderiv_diagonal_comp_apply (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F)
    {g : G → E} {x : G} (hg : DifferentiableAt 𝕜 g x) (u : G) :
    fderiv 𝕜 (fun y ↦ f fun _ ↦ g y) x u =
      ∑ i, f (update (fun _ ↦ g x) i (fderiv 𝕜 g x u)) := by
  rw [(f.hasFDerivAt_diagonal_comp hg.hasFDerivAt).fderiv]
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, toContinuousLinearMap_apply]

/-- **The second derivative of a continuous multilinear map on the diagonal of a `C²` curve**:
for `g` twice differentiable at `x`, `D²(y ↦ f (g y, …, g y))(x)[u, v]` is the sum over the
slots `i` of `f` with `D²g(x)[u, v]` in the slot `i`, plus the sum over the ordered pairs
`i ≠ j` of `f` with `Dg(x) u` in the slot `i` and `Dg(x) v` in the slot `j`, and `g x` in the
other slots. -/
theorem iteratedFDeriv_two_apply_diagonal_comp
    (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F) {g : G → E} {x : G}
    (hg : ContDiffAt 𝕜 2 g x) (u v : G) :
    iteratedFDeriv 𝕜 2 (fun y ↦ f fun _ ↦ g y) x ![u, v] =
      ∑ i, f (update (fun _ ↦ g x) i (iteratedFDeriv 𝕜 2 g x ![u, v])) +
        ∑ i, ∑ j ∈ univ.erase i,
          f (update (update (fun _ ↦ g x) j (fderiv 𝕜 g x v)) i (fderiv 𝕜 g x u)) := by
  have hg1 : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 g y :=
    (hg.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have hdg : HasFDerivAt (fderiv 𝕜 g) (fderiv 𝕜 (fderiv 𝕜 g) x) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hh : ContDiffAt 𝕜 2 (fun y ↦ f fun _ ↦ g y) x :=
    (f.contDiffAt (n := 2)).comp x (contDiffAt_pi.2 fun _ ↦ hg)
  have hdh : HasFDerivAt (fderiv 𝕜 fun y ↦ f fun _ ↦ g y)
      (fderiv 𝕜 (fderiv 𝕜 fun y ↦ f fun _ ↦ g y) x) x :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hdgv : HasFDerivAt (fun y ↦ fderiv 𝕜 g y v) ((fderiv 𝕜 (fderiv 𝕜 g) x).flip v) x := by
    simpa using hdg.clm_apply (hasFDerivAt_const v x)
  have hφ : HasFDerivAt (fun y ↦ fderiv 𝕜 (fun y ↦ f fun _ ↦ g y) y v)
      ((fderiv 𝕜 (fderiv 𝕜 fun y ↦ f fun _ ↦ g y) x).flip v) x := by
    simpa using hdh.clm_apply (hasFDerivAt_const v x)
  have heq : (fun y ↦ fderiv 𝕜 (fun y ↦ f fun _ ↦ g y) y v) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, f (update (fun _ ↦ g y) i (fderiv 𝕜 g y v)) := by
    filter_upwards [hg1] with y hy
    exact f.fderiv_diagonal_comp_apply hy v
  have hψ : HasFDerivAt (fun y ↦ ∑ i, f (update (fun _ ↦ g y) i (fderiv 𝕜 g y v)))
      (∑ i, ∑ j, (f.toContinuousLinearMap (update (fun _ ↦ g x) i (fderiv 𝕜 g x v)) j).comp
        (update (fun _ ↦ fderiv 𝕜 g x) i ((fderiv 𝕜 (fderiv 𝕜 g) x).flip v) j)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.multilinear_comp (f := f)
      (g := fun j y ↦ update (fun _ ↦ g y) i (fderiv 𝕜 g y v) j)
      (g' := fun j ↦ update (fun _ ↦ fderiv 𝕜 g x) i ((fderiv 𝕜 (fderiv 𝕜 g) x).flip v) j)
      fun j ↦ by
        rcases eq_or_ne j i with rfl | hji
        · simpa only [update_self] using hdgv
        · simpa only [update_of_ne hji] using (hg.differentiableAt (by simp)).hasFDerivAt
  have hU := congrArg (fun L ↦ L u) (hφ.unique (hψ.congr_of_eventuallyEq heq))
  simp only [ContinuousLinearMap.flip_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    toContinuousLinearMap_apply] at hU
  have hT : (∑ i, ∑ j ∈ univ.erase i,
      f (update (update (fun _ ↦ g x) j (fderiv 𝕜 g x v)) i (fderiv 𝕜 g x u))) =
      ∑ i, ∑ j ∈ univ.erase i,
        f (update (update (fun _ ↦ g x) i (fderiv 𝕜 g x v)) j (fderiv 𝕜 g x u)) :=
    sum_comm' fun i j ↦ by
      simp only [mem_univ, mem_erase, true_and, and_true]
      exact ne_comm
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hU, hT, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← add_sum_erase _ _ (mem_univ i), update_self, update_idem, ContinuousLinearMap.flip_apply]
  congr 1
  exact sum_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj)]

end ContinuousMultilinearMap
