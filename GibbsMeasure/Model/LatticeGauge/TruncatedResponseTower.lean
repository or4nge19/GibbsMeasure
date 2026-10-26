/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Multiscale
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreen
public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredKernel

/-!
# The truncated response tower

The geometry on which the depth-free differentiated response kernel (DFK, research note RS6) is
stated: a truncated tower of nested domains `Ω 1 ⊇ ⋯ ⊇ Ω k` on the torus `(ℤ/n)^ι`, each a union
of blocks of side `L ^ j` and separated by `ϱ L ^ j` (`TruncatedResponseTower`, on
`LatticeGauge.Multiscale.IsMultiscaleGeometry`), with

* the **hierarchy sources** `T.Source`: the block labels `y = layerCorner y`, one per block of
  side `L ^ j(y)` of the layer regions;
* the **source scale** `T.srcScale y = L ^ j(y)` and the **source measure** `T.srcMeasure y =
  L ^ (d j(y))`, the measure `s_j^d` of a hierarchy label in RS6 (1.5);
* the **hierarchy distance** `T.dist = layerDist` of the torus graph (CMP 99b);
* the **top layer** `T.IsTop x`: `x` lies in the innermost domain `Ω k`, and the **top stencil**
  `T.IsTopStencil r y`: every site within torus distance `r` of `y` is in the top layer (the
  collar property of the observations, RS2 (2.12)).

The summation lemma over the sources at the hierarchy distance (`sum_exp_neg_dist_le`) is
`LatticeGauge.Multiscale.sum_exp_neg_layerDist_layerCorner_le`, uniform in the depth, the volume
and the domains; this is the multiscale sum of RS6 §3.2 that the kernel calculus of
`GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredKernel` uses.

**Not in this file:** the analytic data of RS6 §9.1 (the real minimizer base, the polydiscs, the
Landau and axial minimizers of CMP 102b and the observables `Ψ_{i,o}`). Their analytic core is
proved abstractly in the scaled norms of the tower (`TruncatedResponseTower.scaledData`): the
constrained solution `ℋ(B)` on the polydisc with constants chosen before the depth
(`exists_analyticOnNhd_constrainedSolution_of_small`), its response kernel
(`isKernelBounded_measuredKernelOf_fderiv_constrainedSolution`) and the kernel of a local
observable (`Matrix.exists_observable_kernel_of_weightedRowNorm`). Owed: the scaled bounds of the
nonlinearity `δV/δA′` (CMP 102b Proposition 4) and of the constraint remainder (CMP 98
Proposition 4 on nested domains), the gauge reduction (CMP 102b Proposition 2) and the
identification with the minimiser (Proposition 7).

## References

* T. Bałaban, CMP 99 (1985), 389 (the hierarchy distance and measures); CMP 102 (1985), 277.
-/

@[expose] public section

open Finset

namespace LatticeGauge

open Multiscale

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **A truncated response tower** (RS6 §9.1): a block side `L`, a depth `k`, a torus side `n`,
nested domains `Ω` forming a multiscale geometry (unions of blocks of side `L ^ j`, `L ^ k ∣ n`),
separated by `ϱ L ^ j` with `ϱ > 1`. -/
structure TruncatedResponseTower where
  /-- The block side. -/
  L : ℕ
  /-- The depth. -/
  depth : ℕ
  /-- The torus side. -/
  n : ℕ
  [neZero : NeZero n]
  /-- The nested domains. -/
  Ω : ℕ → Finset (ι → ZMod n)
  /-- The separation constant. -/
  ϱ : ℝ
  geom : IsMultiscaleGeometry L depth Ω
  one_lt_ϱ : 1 < ϱ
  sep : ∀ j, 1 ≤ j → j < depth → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
    ϱ * (L : ℝ) ^ j < (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y

namespace TruncatedResponseTower

variable {ι} (T : TruncatedResponseTower ι)

attribute [instance] TruncatedResponseTower.neZero

/-- The **hierarchy sources**: the block labels `y = layerCorner y`. -/
def Source : Type _ :=
  {y : ι → ZMod T.n // layerCorner T.L T.depth T.Ω y = y}

noncomputable instance : Fintype T.Source := by
  unfold Source
  infer_instance

/-- The position of a source on the torus. -/
def pos (y : T.Source) : ι → ZMod T.n :=
  y.1

/-- The **source scale** `L ^ j(y)`. -/
noncomputable def srcScale (x : ι → ZMod T.n) : ℝ :=
  layerScale T.L T.depth T.Ω x

/-- The **source measure** `L ^ (d j(y))`, the hierarchy measure `s_j^d`. -/
noncomputable def srcMeasure (x : ι → ZMod T.n) : ℝ :=
  T.srcScale x ^ Fintype.card ι

/-- The **hierarchy distance** of the tower: the layer distance of the torus graph. -/
noncomputable def dist (x y : ι → ZMod T.n) : ℝ :=
  layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod T.n)))
    T.L T.depth T.Ω x y

/-- A site is in the **top layer** if it lies in the innermost domain. -/
def IsTop (x : ι → ZMod T.n) : Prop :=
  x ∈ T.Ω T.depth

/-- A **top stencil** of radius `r` at `y`: every site within torus distance `r` of `y` is in the
top layer. -/
def IsTopStencil (r : ℕ) (y : ι → ZMod T.n) : Prop :=
  ∀ x, (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod T.n))).dist x y ≤
    r → T.IsTop x

theorem srcScale_pos (hL : 0 < T.L) (x : ι → ZMod T.n) : 0 < T.srcScale x :=
  layerScale_pos hL x

theorem srcMeasure_pos (hL : 0 < T.L) (x : ι → ZMod T.n) : 0 < T.srcMeasure x :=
  pow_pos (T.srcScale_pos hL x) _

theorem dist_nonneg (x y : ι → ZMod T.n) : 0 ≤ T.dist x y :=
  layerDist_nonneg (Nat.cast_nonneg _) x y

theorem dist_comm (x y : ι → ZMod T.n) : T.dist x y = T.dist y x :=
  layerDist_comm (Nat.cast_nonneg _) x y

theorem dist_triangle (x y z : ι → ZMod T.n) : T.dist x z ≤ T.dist x y + T.dist y z :=
  layerDist_triangle (SimpleGraph.addCayley_connected (CubicalCochain.closure_range_single_zmod
    fun _ : ι ↦ T.n)) (Nat.cast_nonneg _) x y z

/-- **The multiscale sum over the sources** (CMP 96 Lemma 2.1, (2.61); RS6 §3.2): for `a > 0` with
`2 d log L ≤ (a / 2) (ϱ - 1)`, `∑_{y} e^{-a d(x, y)} ≤ e^{a d} C(d, L, a)`, uniformly in the
depth, the volume and the domains. -/
theorem sum_exp_neg_dist_le {a : ℝ} (ha : 0 < a)
    (hcond : 2 * Fintype.card ι * Real.log T.L ≤ a / 2 * (T.ϱ - 1)) (x : ι → ZMod T.n) :
    ∑ y : T.Source, Real.exp (-(a * T.dist x (T.pos y))) ≤
      Real.exp (a * Fintype.card ι) * (3 ^ Fintype.card ι * (T.L : ℝ) ^ (2 * Fintype.card ι) *
        Real.exp a * ∑' m : ℕ, (m : ℝ) ^ Fintype.card ι * Real.exp (-(a / 2) * m)) := by
  have h := sum_exp_neg_layerDist_layerCorner_le T.geom.one_le T.geom.pow_dvd T.one_lt_ϱ
    T.geom.nested T.geom.block T.sep ha hcond x
  refine le_trans (le_of_eq ?_) h
  exact (Finset.sum_subtype (univ.filter fun y ↦ layerCorner T.L T.depth T.Ω y = y)
    (p := fun y ↦ layerCorner T.L T.depth T.Ω y = y) (fun y ↦ by simp)
    (fun y ↦ Real.exp (-(a * T.dist x y)))).symm

end TruncatedResponseTower

end LatticeGauge
