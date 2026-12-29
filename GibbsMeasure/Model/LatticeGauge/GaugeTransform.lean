/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Basic
public import GibbsMeasure.Prereqs.Transformation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Group

/-!
# Gauge transformations of a gauge field on a graph

Let a graph have vertices `S` and edges `L`, the edge `l` running from `src l` to `tgt l`
(multiple edges and loops allowed). A gauge field is `U : L → G`, the parallel transport along
each edge. A gauge transformation `u : S → G` changes the frame at every vertex, and the transport
along `l` becomes `u (src l) * U l * (u (tgt l))⁻¹` (`LatticeGauge.gaugeTransform`). It is a left
action of the group `S → G` (`gaugeTransform_one`, `gaugeTransform_mul`), and it acts edge by
edge, so it moves a field with one edge reset by `Function.update` to the transformed field with
that edge reset to the transformed value (`gaugeTransform_update`).

As a transformation of the configuration space in the sense of Georgii (5.1)
(`MeasureTheory.GibbsMeasure.Transformation`), a gauge transformation fixes the edges and changes
the spin on `l` by `g ↦ u (src l) * g * (u (tgt l))⁻¹` (`LatticeGauge.gaugeTransformation`, acting
as `gaugeTransform`, `gaugeTransformation_toFun`); this is the form in which it enters Gibbs
specifications and their symmetries. For a measure `ν` on `G` invariant under left and right
multiplication (a Haar probability on a compact group,
`MeasureTheory.Measure.IsHaarMeasure.isMulRightInvariant_of_compactSpace`), every gauge
transformation preserves `ν` on each edge (`measurePreserving_gaugeTransformation_spin`), hence the
product prior `ν^L` (`measurePreserving_gaugeTransform`): on each edge it is a left translation
followed by a right translation.

On a lattice `X` with unit steps `e : ι → X`, the link `⟨x, μ⟩` is the edge from `x` to
`x + e μ` (`LatticeLink.target`), and the holonomy of the square at `x` is conjugated by the frame
at `x` (`squareHolonomy_gaugeTransform`, `plaquetteHolonomy_gaugeTransform`).
-/

@[expose] public section

open MeasureTheory Function

namespace LatticeGauge

variable {L S G : Type*} [Group G]

/-- The gauge transformation `u : S → G` of a field `U` on the edges `l : src l → tgt l` of a
graph: the transport along `l` becomes `u (src l) * U l * (u (tgt l))⁻¹`. -/
def gaugeTransform (src tgt : L → S) (u : S → G) (U : L → G) : L → G :=
  fun l ↦ u (src l) * U l * (u (tgt l))⁻¹

variable (src tgt : L → S)

@[simp]
theorem gaugeTransform_apply (u : S → G) (U : L → G) (l : L) :
    gaugeTransform src tgt u U l = u (src l) * U l * (u (tgt l))⁻¹ :=
  rfl

/-- A group homomorphism intertwines gauge transformations on any graph. -/
theorem map_gaugeTransform {H : Type*} [Group H] (f : G →* H) (u : S → G) (U : L → G) :
    f ∘ gaugeTransform src tgt u U = gaugeTransform src tgt (f ∘ u) (f ∘ U) := by
  funext l
  simp only [Function.comp_apply, gaugeTransform_apply, map_mul, map_inv]

@[simp]
theorem gaugeTransform_one (U : L → G) : gaugeTransform src tgt 1 U = U := by
  ext l; simp

/-- Gauge transformations act on the left: transforming by `v`, then by `u`, is transforming by
`u * v`. -/
theorem gaugeTransform_mul (u v : S → G) (U : L → G) :
    gaugeTransform src tgt (u * v) U = gaugeTransform src tgt u (gaugeTransform src tgt v U) := by
  ext l; simp only [gaugeTransform_apply, Pi.mul_apply]; group

theorem gaugeTransform_inv_gaugeTransform (u : S → G) (U : L → G) :
    gaugeTransform src tgt u⁻¹ (gaugeTransform src tgt u U) = U := by
  rw [← gaugeTransform_mul, inv_mul_cancel, gaugeTransform_one]

/-- A gauge transformation acts edge by edge: resetting the edge `l₀` to `g` and transforming is
transforming and resetting `l₀` to the transformed value `u (src l₀) * g * (u (tgt l₀))⁻¹`. -/
theorem gaugeTransform_update [DecidableEq L] (u : S → G) (U : L → G) (l₀ : L) (g : G) :
    gaugeTransform src tgt u (update U l₀ g) =
      update (gaugeTransform src tgt u U) l₀ (u (src l₀) * g * (u (tgt l₀))⁻¹) := by
  ext l
  rcases eq_or_ne l l₀ with rfl | h <;> simp [*]

section Measure

variable [MeasurableSpace G] [MeasurableMul G]

theorem measurable_gaugeTransform (u : S → G) : Measurable (gaugeTransform (G := G) src tgt u) :=
  measurable_pi_iff.2 fun l ↦ by
    simp only [gaugeTransform_apply]
    fun_prop

/-- Gauge transformations preserve the product prior `ν^L` of a left- and right-invariant measure
`ν`: on each edge, `U l ↦ u (src l) * U l * (u (tgt l))⁻¹` is a left translation followed by a
right translation. -/
theorem measurePreserving_gaugeTransform [Fintype L] (ν : Measure G) [SigmaFinite ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (u : S → G) :
    MeasurePreserving (gaugeTransform src tgt u) (Measure.pi fun _ : L ↦ ν)
      (Measure.pi fun _ : L ↦ ν) :=
  measurePreserving_pi (fun _ : L ↦ ν) (fun _ : L ↦ ν) fun l ↦
    (measurePreserving_mul_right ν (u (tgt l))⁻¹).comp (measurePreserving_mul_left ν (u (src l)))

/-- **A gauge transformation as a transformation of the configuration space** (Georgii (5.1)): the
edges stay, and the spin on the edge `l` changes by `g ↦ u (src l) * g * (u (tgt l))⁻¹`. It acts on
fields as `gaugeTransform` (`gaugeTransformation_toFun`). -/
def gaugeTransformation (u : S → G) : MeasureTheory.GibbsMeasure.Transformation L G where
  sites := Equiv.refl L
  spin l := (MeasurableEquiv.mulLeft (u (src l))).trans (MeasurableEquiv.mulRight (u (tgt l))⁻¹)

@[simp]
theorem gaugeTransformation_toFun (u : S → G) :
    (gaugeTransformation src tgt u).toFun = gaugeTransform src tgt u :=
  rfl

/-- A gauge transformation preserves a left and right invariant measure on every edge. -/
theorem measurePreserving_gaugeTransformation_spin (ν : Measure G) [ν.IsMulLeftInvariant]
    [ν.IsMulRightInvariant] (u : S → G) (l : L) :
    MeasurePreserving ((gaugeTransformation src tgt u).spin l) ν ν :=
  (measurePreserving_mul_right ν _).comp (measurePreserving_mul_left ν _)

end Measure

/-! ### Links of a lattice -/

variable {X ι : Type*}

/-- The site `x + e μ` at which the link `⟨x, μ⟩` ends. -/
def LatticeLink.target [Add X] (e : ι → X) (l : LatticeLink X ι) : X :=
  l.site + e l.dir

@[simp]
theorem LatticeLink.target_mk [Add X] (e : ι → X) (x : X) (μ : ι) :
    LatticeLink.target e ⟨x, μ⟩ = x + e μ :=
  rfl

/-- **Gauge covariance of the square holonomy**: under a gauge transformation of a lattice gauge
field, the holonomy around the square at `x` is conjugated by the frame at `x`. -/
theorem squareHolonomy_gaugeTransform [AddCommSemigroup X] (e : ι → X) (u : X → G)
    (U : LatticeLink X ι → G) (x : X) (μ ν : ι) :
    squareHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) x μ ν =
      u x * squareHolonomy e U x μ ν * (u x)⁻¹ := by
  simp only [squareHolonomy, gaugeTransform_apply, LatticeLink.target_mk, add_right_comm x (e μ)]
  group

theorem plaquetteHolonomy_gaugeTransform [AddCommSemigroup X] [LT ι] (e : ι → X) (u : X → G)
    (U : LatticeLink X ι → G) (p : LatticePlaquette X ι) :
    plaquetteHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) p =
      u p.site * plaquetteHolonomy e U p * (u p.site)⁻¹ :=
  squareHolonomy_gaugeTransform e u U p.site p.dir1 p.dir2

end LatticeGauge
