/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeTransform
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group

/-!
# Parallel transport along lattice paths

On a lattice `X` (an additive group) with unit steps `e : ι → X`, a path from `x` is a word
`w : List (ι × Bool)` of steps, read as the words of `FreeGroup ι`: `(μ, true)` steps from `y` to
`y + e μ` along the link `⟨y, μ⟩`, and `(μ, false)` steps from `y` to `y - e μ` against the link
`⟨y - e μ, μ⟩`. No compatibility condition is needed: a word and a start determine the path. It
ends at `pathEnd e x w`, which is `x` plus the signed sum of the steps on a commutative lattice
(`pathEnd_eq_add_sum`).

The parallel transport of a gauge field `U : LatticeLink X ι → G` along it is the ordered product
of `U` along the links traversed forward and `U⁻¹` along those traversed backward
(`pathHolonomy`). It is multiplicative under concatenation (`pathHolonomy_append`), inverted on
the reversed path `FreeGroup.invRev w` (`pathHolonomy_invRev`), conjugated by the frames at the
two ends under a gauge transformation (`pathHolonomy_gaugeTransform`), and a measurable and a
continuous function of the field (`measurable_pathHolonomy`, `continuous_pathHolonomy`). The
plaquette holonomy is the transport around the boundary word `[(μ, true), (ν, true), (μ, false),
(ν, false)]` (`squareHolonomy_eq_pathHolonomy`).

**Gauge fixing along contours.** Let every site `x` carry a contour variable `W x U ∈ G` that is
gauge covariant from a root `root x`, `W x (u • U) = u (root x) * W x U * (u x)⁻¹`, and trivial at
the roots. Then the frames `u x := W x U` form a gauge transformation, equal to `1` at every root,
after which every contour variable is `1` (`exists_gaugeTransform_eq_one`). The transports along
a family of paths from roots are such variables (`exists_gaugeTransform_pathHolonomy_eq_one`):
every gauge field is gauge equivalent, by a transformation fixing the roots, to one with trivial
transport along every chosen path. These are the axial gauges; the frames are the cumulative
transports.
-/

@[expose] public section

open Function

namespace LatticeGauge

variable {X ι G : Type*} [Group G]

section Path

variable [AddGroup X] (e : ι → X)

/-- The site reached from `x` by the step `s`: `x + e μ` for `s = (μ, true)`, `x - e μ` for
`s = (μ, false)`. -/
def stepTarget (x : X) (s : ι × Bool) : X :=
  if s.2 then x + e s.1 else x - e s.1

/-- The site at which the path from `x` with word `w` ends. -/
def pathEnd (x : X) (w : List (ι × Bool)) : X :=
  w.foldl (stepTarget e) x

/-- The parallel transport of `U` along one step from `x`: `U ⟨x, μ⟩` forward along `μ`,
`(U ⟨x - e μ, μ⟩)⁻¹` backward. -/
def stepTransport (U : LatticeLink X ι → G) (x : X) (s : ι × Bool) : G :=
  if s.2 then U ⟨x, s.1⟩ else (U ⟨x - e s.1, s.1⟩)⁻¹

/-- **The parallel transport along a lattice path**: the ordered product of the transports of `U`
along the steps of the word `w` from `x`. -/
def pathHolonomy (U : LatticeLink X ι → G) : X → List (ι × Bool) → G
  | _, [] => 1
  | x, s :: w => stepTransport e U x s * pathHolonomy U (stepTarget e x s) w

variable {e} (U : LatticeLink X ι → G)

@[simp]
theorem pathEnd_nil (x : X) : pathEnd e x [] = x :=
  rfl

@[simp]
theorem pathEnd_cons (x : X) (s : ι × Bool) (w : List (ι × Bool)) :
    pathEnd e x (s :: w) = pathEnd e (stepTarget e x s) w :=
  rfl

theorem pathEnd_append (x : X) (w₁ w₂ : List (ι × Bool)) :
    pathEnd e x (w₁ ++ w₂) = pathEnd e (pathEnd e x w₁) w₂ :=
  List.foldl_append ..

@[simp]
theorem pathHolonomy_nil (x : X) : pathHolonomy e U x [] = 1 :=
  rfl

@[simp]
theorem pathHolonomy_cons (x : X) (s : ι × Bool) (w : List (ι × Bool)) :
    pathHolonomy e U x (s :: w) = stepTransport e U x s * pathHolonomy e U (stepTarget e x s) w :=
  rfl

theorem pathHolonomy_singleton (x : X) (s : ι × Bool) :
    pathHolonomy e U x [s] = stepTransport e U x s := by
  simp

/-- The transport along a concatenation is the product of the transports, the second path
starting where the first ends. -/
theorem pathHolonomy_append (x : X) (w₁ w₂ : List (ι × Bool)) :
    pathHolonomy e U x (w₁ ++ w₂) =
      pathHolonomy e U x w₁ * pathHolonomy e U (pathEnd e x w₁) w₂ := by
  induction w₁ generalizing x with
  | nil => simp
  | cons s w ih => simp [ih, mul_assoc]

/-- Undoing a step returns to its start. -/
theorem stepTarget_stepTarget_not (x : X) (s : ι × Bool) :
    stepTarget e (stepTarget e x s) (s.1, !s.2) = x := by
  obtain ⟨μ, _ | _⟩ := s <;> simp [stepTarget]

/-- The transport back along a step is the inverse of the transport along it. -/
theorem stepTransport_stepTarget_not (x : X) (s : ι × Bool) :
    stepTransport e U (stepTarget e x s) (s.1, !s.2) = (stepTransport e U x s)⁻¹ := by
  obtain ⟨μ, _ | _⟩ := s <;> simp [stepTarget, stepTransport]

/-- The reversed path `FreeGroup.invRev w` from the end of `w` returns to the start of `w`. -/
theorem pathEnd_invRev (x : X) (w : List (ι × Bool)) :
    pathEnd e (pathEnd e x w) (FreeGroup.invRev w) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [FreeGroup.invRev_cons, pathEnd_append, pathEnd_cons, ih]
    exact stepTarget_stepTarget_not x s

/-- **The transport along the reversed path is the inverse.** -/
theorem pathHolonomy_invRev (x : X) (w : List (ι × Bool)) :
    pathHolonomy e U (pathEnd e x w) (FreeGroup.invRev w) = (pathHolonomy e U x w)⁻¹ := by
  induction w generalizing x with
  | nil => simp [FreeGroup.invRev]
  | cons s w ih =>
    rw [FreeGroup.invRev_cons, pathEnd_cons, pathHolonomy_append, ih, pathEnd_invRev,
      pathHolonomy_cons, mul_inv_rev]
    simp [FreeGroup.invRev, stepTransport_stepTarget_not]

/-- Under a gauge transformation the transport along a step is conjugated by the frames at its
two ends. -/
theorem stepTransport_gaugeTransform (u : X → G) (x : X) (s : ι × Bool) :
    stepTransport e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) x s =
      u x * stepTransport e U x s * (u (stepTarget e x s))⁻¹ := by
  obtain ⟨μ, _ | _⟩ := s <;> simp [stepTransport, stepTarget, mul_assoc]

/-- **Gauge covariance of parallel transport**: under a gauge transformation the transport along
a path is conjugated by the frames at its start and its end. -/
theorem pathHolonomy_gaugeTransform (u : X → G) (x : X) (w : List (ι × Bool)) :
    pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) x w =
      u x * pathHolonomy e U x w * (u (pathEnd e x w))⁻¹ := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathHolonomy_cons, ih, stepTransport_gaugeTransform, pathHolonomy_cons, pathEnd_cons]
    group

omit [AddGroup X] in
theorem measurable_stepTransport [AddGroup X] [MeasurableSpace G] [MeasurableInv G] (x : X)
    (s : ι × Bool) : Measurable fun U : LatticeLink X ι → G ↦ stepTransport e U x s := by
  unfold stepTransport
  split_ifs
  · exact measurable_pi_apply _
  · exact (measurable_pi_apply _).inv

/-- The transport along a fixed path is a measurable function of the gauge field. -/
theorem measurable_pathHolonomy [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (x : X) (w : List (ι × Bool)) :
    Measurable fun U : LatticeLink X ι → G ↦ pathHolonomy e U x w := by
  induction w generalizing x with
  | nil => exact measurable_const
  | cons s w ih => exact (measurable_stepTransport x s).mul (ih _)

omit [AddGroup X] in
theorem continuous_stepTransport [AddGroup X] [TopologicalSpace G] [ContinuousInv G] (x : X)
    (s : ι × Bool) : Continuous fun U : LatticeLink X ι → G ↦ stepTransport e U x s := by
  unfold stepTransport
  split_ifs
  · exact continuous_apply _
  · exact (continuous_apply _).inv

/-- The transport along a fixed path is a continuous function of the gauge field. -/
theorem continuous_pathHolonomy [TopologicalSpace G] [IsTopologicalGroup G] (x : X)
    (w : List (ι × Bool)) : Continuous fun U : LatticeLink X ι → G ↦ pathHolonomy e U x w := by
  induction w generalizing x with
  | nil => exact continuous_const
  | cons s w ih => exact (continuous_stepTransport x s).mul (ih _)

end Path

section Comm

variable [AddCommGroup X] {e : ι → X}

/-- The end of a path is its start plus the signed sum of its steps. -/
theorem pathEnd_eq_add_sum (x : X) (w : List (ι × Bool)) :
    pathEnd e x w = x + (w.map fun s ↦ if s.2 then e s.1 else -e s.1).sum := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    obtain ⟨μ, _ | _⟩ := s <;> simp [ih, stepTarget, sub_eq_add_neg, add_assoc]

/-- On a commutative lattice, rearranging the steps of a path does not move its end. -/
theorem pathEnd_eq_of_perm {w w' : List (ι × Bool)} (h : w.Perm w') (x : X) :
    pathEnd e x w = pathEnd e x w' := by
  rw [pathEnd_eq_add_sum, pathEnd_eq_add_sum, (h.map _).sum_eq]

/-- Following `w` and then `w'` backwards is the transport along `w` times the inverse transport
along `w'`, when the two paths end at the same site. -/
theorem pathHolonomy_append_invRev (U : LatticeLink X ι → G) {x : X} {w w' : List (ι × Bool)}
    (h : pathEnd e x w = pathEnd e x w') :
    pathHolonomy e U x (w ++ FreeGroup.invRev w') =
      pathHolonomy e U x w * (pathHolonomy e U x w')⁻¹ := by
  rw [pathHolonomy_append, h, pathHolonomy_invRev]

/-- **The plaquette holonomy is the transport around the boundary of the square**, the word
`[(μ, true), (ν, true), (μ, false), (ν, false)]` from `x`. -/
theorem squareHolonomy_eq_pathHolonomy (U : LatticeLink X ι → G) (x : X) (μ ν : ι) :
    squareHolonomy e U x μ ν =
      pathHolonomy e U x [(μ, true), (ν, true), (μ, false), (ν, false)] := by
  simp [squareHolonomy, stepTransport, stepTarget, add_sub_right_comm, mul_assoc]

theorem pathEnd_square (x : X) (μ ν : ι) :
    pathEnd e x [(μ, true), (ν, true), (μ, false), (ν, false)] = x := by
  simp [stepTarget, add_sub_right_comm]

end Comm

/-! ### Gauge fixing along contours -/

/-- **Gauge fixing along contours.** Let the contour variables `W x U` be gauge covariant from
the roots `root x`, `W x (u • U) = u (root x) * W x U * (u x)⁻¹`, and trivial at the roots. Every
gauge field is then gauge equivalent, by a transformation equal to `1` at the roots, to one whose
contour variables are all `1`: take the frames `u x := W x U`. -/
theorem exists_gaugeTransform_eq_one {L S : Type*} (src tgt : L → S) (root : S → S)
    (W : S → (L → G) → G)
    (hW : ∀ u U x, W x (gaugeTransform src tgt u U) = u (root x) * W x U * (u x)⁻¹)
    (hroot : ∀ x U, W (root x) U = 1) (U : L → G) :
    ∃ u : S → G, (∀ x, u (root x) = 1) ∧ ∀ x, W x (gaugeTransform src tgt u U) = 1 :=
  ⟨fun x ↦ W x U, fun x ↦ hroot x U, fun x ↦ by rw [hW, hroot, one_mul, mul_inv_cancel]⟩

/-- **Axial gauges exist.** Given a path `word x` from a root `root x` to every site `x`, empty
at the roots, every gauge field is gauge equivalent, by a transformation equal to `1` at the
roots, to one with trivial transport along every one of these paths. The frames are the
cumulative transports `pathHolonomy e U (root x) (word x)`. -/
theorem exists_gaugeTransform_pathHolonomy_eq_one [AddGroup X] (e : ι → X) (root : X → X)
    (word : X → List (ι × Bool)) (hend : ∀ x, pathEnd e (root x) (word x) = x)
    (hroot : ∀ x, word (root x) = []) (U : LatticeLink X ι → G) :
    ∃ u : X → G, (∀ x, u (root x) = 1) ∧ ∀ x,
      pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) (root x)
        (word x) = 1 :=
  exists_gaugeTransform_eq_one LatticeLink.site (LatticeLink.target e) root
    (fun x U ↦ pathHolonomy e U (root x) (word x))
    (fun u U x ↦ by simp only [pathHolonomy_gaugeTransform, hend])
    (fun x U ↦ by simp only [hroot, pathHolonomy_nil]) U

end LatticeGauge
