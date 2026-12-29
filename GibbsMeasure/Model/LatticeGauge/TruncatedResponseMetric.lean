/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TruncatedResponseTower
public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredAction

/-!
# The hierarchy distance of a truncated response tower as kernel positions

The measured-kernel calculus (`Matrix.IsKernelBounded`, `Matrix.measuredApply`) places the
indices of a kernel at positions in a pseudometric space. On a truncated response tower `T` the
positions are torus sites and the distance is the hierarchy distance `T.dist`, the layer distance
of the torus graph (CMP 99 (1985) 389). This file makes that identification and feeds the native
metric bound into the supported interpolation of research note rs100 (4.4)–(4.5):

* `TruncatedResponseTower.pseudoMetricSpace`: `T.dist` as a pseudometric on the torus sites
  (`dist_self`, `dist_comm`, `dist_triangle`);
* `TruncatedResponseTower.pow_mul_dist_sub_le_dist_layerCorner` (rs100 (4.5a) on the tower): the
  block labels of `x` and `y` are at hierarchy distance at least `L ^ -k d_𝕋(x, y) - 2 #ι`
  (`Multiscale.pow_mul_dist_sub_le_layerDist_layerCorner` with the geometry of `T`);
* `TruncatedResponseTower.mul_norm_apply_le_of_hasDerivAt_measuredApply_layerCorner` (rs100 (4.5)
  at the native metric): for a response `Φ` of `V`-valued fields whose derivative along `t ↦ t b`
  is a measured kernel (scalar or operator-valued entries) of weighted row norm at most `c` at
  rate `ρ` for the hierarchy distance of the block labels, a
  field `b` with `W_J ‖b‖ ≤ Q` supported in `S` has
  `|W_I(x)| ‖Φ(b)(x)‖ ≤ c Q e^{-ρ (L^{-k} D - 2 #ι)}` for every `D` at most the torus distance
  from the site of `x` to the sites of `S`
  (`Matrix.mul_norm_apply_le_of_hasDerivAt_measuredApply`).

The physical derivative kernel of the background minimizer of CMP 122 (1989) 175, (1.80), its
positions, measures and collar, and its row bound (CMP 102 (1985) 277, (189)–(190)) are owed
(Divergences row CMP122a-1.80-LOC); this file states only the metric bridge.
-/

@[expose] public section

open Finset Real

namespace LatticeGauge

open Multiscale

namespace TruncatedResponseTower

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (T : TruncatedResponseTower ι)

/-- The hierarchy distance vanishes on the diagonal. -/
theorem dist_self (x : ι → ZMod T.n) : T.dist x x = 0 :=
  layerDist_self (Nat.cast_nonneg _) x

/-- **The hierarchy distance as a pseudometric** on the torus sites: the positions of the
measured kernels of the tower. -/
@[instance_reducible]
noncomputable def pseudoMetricSpace : PseudoMetricSpace (ι → ZMod T.n) where
  dist := T.dist
  dist_self := T.dist_self
  dist_comm := T.dist_comm
  dist_triangle := T.dist_triangle

/-- **The native metric bound on the block labels of the tower** (research note rs100 (4.5a)):
`L ^ -k d_𝕋(x, y) - 2 #ι ≤ d(⌊x⌋, ⌊y⌋)` for the hierarchy distance `d = T.dist`, the torus graph
distance `d_𝕋` and the block labels `⌊x⌋ = layerCorner x` at depth `k`. -/
theorem pow_mul_dist_sub_le_dist_layerCorner (x y : ι → ZMod T.n) :
    (T.L : ℝ)⁻¹ ^ T.depth * (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod T.n))).dist x y - 2 * Fintype.card ι ≤
      T.dist (layerCorner T.L T.depth T.Ω x) (layerCorner T.L T.depth T.Ω y) :=
  pow_mul_dist_sub_le_layerDist_layerCorner T.geom.one_le T.geom.nested T.geom.block x y

/-- **Supported interpolation at the hierarchy distance of the block labels** (research note
rs100 (4.4)–(4.5) with (4.5a)): let the fields on `I` and `J`, valued in a fibre `V` on which the
kernel entries `R` act boundedly (scalars `R = V = 𝕜`, or `R = V →L[ℝ] V`), sit at the torus
sites `sI`, `sJ`,
read at their block labels; let `Φ 0 = 0` and let the derivative of `t ↦ Φ (t b)` on `[0, 1]` be
the measured action of a kernel `K t` whose forward kernel has weighted row norm at most `c` for
the weight `e^{ρ d(⌊sI x⌋, ⌊sJ z⌋)}`, `ρ ≥ 0`. If `W_J(z) ‖b(z)‖ ≤ Q` and `b` vanishes off `S`,
then `|W_I(x)| ‖Φ(b)(x)‖ ≤ c Q e^{-ρ (L^{-k} D - 2 #ι)}` whenever `D ≤ d_𝕋(sI x, sJ z)` for every
`z ∈ S`. Auxiliary to the localization of CMP 122 (1989) 175, (1.80), NOT the source statement:
the response kernel of the actual background and its row bound are owed (Divergences row
CMP122a-1.80-LOC). -/
theorem mul_norm_apply_le_of_hasDerivAt_measuredApply_layerCorner {I J R V : Type*}
    [Fintype I] [Fintype J] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedRing R]
    [NormedAlgebra ℝ R] [Module R V] [IsBoundedSMul R V] {sI : I → ι → ZMod T.n}
    {sJ : J → ι → ZMod T.n} {ρ : ℝ} (hρ : 0 ≤ ρ) {μJ : J → ℝ} {WI : I → ℝ} {WJ : J → ℝ}
    (hWJ : ∀ z, 0 < WJ z) {Φ : (J → V) → I → V} (h0 : Φ 0 = 0) {b : J → V}
    {K : ℝ → Matrix I J R} {c : NNReal}
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Φ (s • b)) (Matrix.measuredApply μJ (K t) b) t)
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.weightedRowNorm (Matrix.expWeight ρ fun x z ↦
      T.dist (layerCorner T.L T.depth T.Ω (sI x)) (layerCorner T.L T.depth T.Ω (sJ z)))
        (Matrix.forwardKernel μJ WI WJ (K t)) ≤ c)
    {Q : ℝ} (hQ : 0 ≤ Q) (hb : ∀ z, WJ z * ‖b z‖ ≤ Q) {S : Set J} (hS : ∀ z ∉ S, b z = 0)
    (x : I) {D : ℝ} (hD : ∀ z ∈ S, D ≤ (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod T.n))).dist (sI x) (sJ z)) :
    |WI x| * ‖Φ b x‖ ≤
      c * Q * exp (-(ρ * ((T.L : ℝ)⁻¹ ^ T.depth * D - 2 * Fintype.card ι))) := by
  let _ : PseudoMetricSpace (ι → ZMod T.n) := T.pseudoMetricSpace
  refine Matrix.mul_norm_apply_le_of_hasDerivAt_measuredApply hρ
    (pI := fun x ↦ layerCorner T.L T.depth T.Ω (sI x))
    (pJ := fun z ↦ layerCorner T.L T.depth T.Ω (sJ z)) hWJ h0 hd hK hQ hb hS x fun z hz ↦ ?_
  have hLk : 0 ≤ (T.L : ℝ)⁻¹ ^ T.depth := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (hD z hz) hLk) _).trans
    (T.pow_mul_dist_sub_le_dist_layerCorner (sI x) (sJ z))

end TruncatedResponseTower

end LatticeGauge
