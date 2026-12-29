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
(ν, false)]` (`squareHolonomy_eq_pathHolonomy`). Relative to a background `V₀`, the transport
of `V′` is `∏_b R(V₀(Γ_{x, b₋})) V′_b` (`relativePathHolonomy`, T. Bałaban, CMP 99 (1985), 75,
(1.19)), the transport of `V′V₀` times the inverse transport of `V₀` (`relativePathHolonomy_eq`,
(1.21)).

**Locality.** The links traversed by a path are `pathLinks e x w` (the step `(μ, true)` from `y`
traverses `⟨y, μ⟩`, the step `(μ, false)` traverses `⟨y - e μ, μ⟩`), and the transport depends
on the field only there (`pathHolonomy_congr`). The reversed path traverses them in the reverse
order (`pathLinks_invRev`), and a straight path of `k` steps along `μ` traverses
`⟨x + i e μ, μ⟩`, `i < k` (`mem_pathLinks_replicate_true`; `mem_pathLinks_replicate_false`
backwards). A step followed by its reverse cancels (`pathHolonomy_append_cons_cons_not`,
`pathHolonomy_replicate_append_replicate_not`).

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

omit [AddGroup X] in
/-- A group homomorphism commutes with the transport along a step. -/
theorem map_stepTransport [AddGroup X] {H F : Type*} [Group H] [FunLike F G H]
    [MonoidHomClass F G H] (φ : F) (x : X) (s : ι × Bool) :
    φ (stepTransport e U x s) = stepTransport e (φ ∘ U) x s := by
  obtain ⟨μ, _ | _⟩ := s <;> simp [stepTransport]

/-- **A group homomorphism commutes with parallel transport.** -/
theorem map_pathHolonomy {H F : Type*} [Group H] [FunLike F G H] [MonoidHomClass F G H] (φ : F)
    (x : X) (w : List (ι × Bool)) : φ (pathHolonomy e U x w) = pathHolonomy e (φ ∘ U) x w := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih => rw [pathHolonomy_cons, map_mul, ih, map_stepTransport, pathHolonomy_cons]

/-! ### The links of a path -/

variable (e) in
/-- The link traversed by the step `s` from `x`: `⟨x, μ⟩` forward, `⟨x - e μ, μ⟩` backward. -/
def stepLink (x : X) (s : ι × Bool) : LatticeLink X ι :=
  if s.2 then ⟨x, s.1⟩ else ⟨x - e s.1, s.1⟩

variable (e) in
/-- The links traversed by the path from `x` with word `w`, in order. -/
def pathLinks : X → List (ι × Bool) → List (LatticeLink X ι)
  | _, [] => []
  | x, s :: w => stepLink e x s :: pathLinks (stepTarget e x s) w

@[simp]
theorem pathLinks_nil (x : X) : pathLinks e x [] = [] :=
  rfl

@[simp]
theorem pathLinks_cons (x : X) (s : ι × Bool) (w : List (ι × Bool)) :
    pathLinks e x (s :: w) = stepLink e x s :: pathLinks e (stepTarget e x s) w :=
  rfl

theorem pathLinks_append (x : X) (w₁ w₂ : List (ι × Bool)) :
    pathLinks e x (w₁ ++ w₂) = pathLinks e x w₁ ++ pathLinks e (pathEnd e x w₁) w₂ := by
  induction w₁ generalizing x with
  | nil => simp
  | cons s w ih => simp [ih]

/-- The links of a prefix of a path are a prefix of its links. -/
theorem pathLinks_take (x : X) (w : List (ι × Bool)) (k : ℕ) :
    pathLinks e x (w.take k) = (pathLinks e x w).take k := by
  induction w generalizing x k with
  | nil => simp
  | cons s w ih =>
    cases k with
    | zero => simp
    | succ k => simp [pathLinks_cons, ih]

theorem stepTransport_congr {U V : LatticeLink X ι → G} {x : X} {s : ι × Bool}
    (h : U (stepLink e x s) = V (stepLink e x s)) :
    stepTransport e U x s = stepTransport e V x s := by
  obtain ⟨μ, _ | _⟩ := s <;> simp_all [stepTransport, stepLink]

/-- **Locality of parallel transport**: the transport along a path depends only on the field on
the links it traverses. -/
theorem pathHolonomy_congr {U V : LatticeLink X ι → G} {x : X} {w : List (ι × Bool)}
    (h : ∀ l ∈ pathLinks e x w, U l = V l) : pathHolonomy e U x w = pathHolonomy e V x w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    simp only [pathLinks_cons, List.mem_cons, forall_eq_or_imp] at h
    rw [pathHolonomy_cons, pathHolonomy_cons, stepTransport_congr h.1, ih h.2]

theorem stepLink_stepTarget_not (x : X) (s : ι × Bool) :
    stepLink e (stepTarget e x s) (s.1, !s.2) = stepLink e x s := by
  obtain ⟨μ, _ | _⟩ := s <;> simp [stepLink, stepTarget]

/-- The reversed path traverses the links of the path in the reverse order. -/
theorem pathLinks_invRev (x : X) (w : List (ι × Bool)) :
    pathLinks e (pathEnd e x w) (FreeGroup.invRev w) = (pathLinks e x w).reverse := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [FreeGroup.invRev_cons, pathEnd_cons, pathLinks_append, ih, pathEnd_invRev, pathLinks_cons,
      List.reverse_cons]
    obtain ⟨μ, b⟩ := s
    simp [FreeGroup.invRev, ← stepLink_stepTarget_not x (μ, b)]

/-- The straight path of `k` steps along `μ` from `x` traverses the links `⟨x + i e μ, μ⟩`,
`i < k`. -/
theorem mem_pathLinks_replicate_true {x : X} {μ : ι} {k : ℕ} {l : LatticeLink X ι} :
    l ∈ pathLinks e x (List.replicate k (μ, true)) ↔ ∃ i < k, l = ⟨x + i • e μ, μ⟩ := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, pathLinks_cons, List.mem_cons, ih]
    simp only [stepLink, stepTarget, ite_true]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, k.succ_pos, by simp⟩
      · exact ⟨i + 1, by omega, by rw [succ_nsmul', add_assoc]⟩
    · rintro ⟨i, hi, rfl⟩
      rcases i with _ | i
      · simp
      · exact Or.inr ⟨i, by omega, by rw [succ_nsmul', add_assoc]⟩

/-- The straight path of `k` steps against `μ` from `x` traverses the links
`⟨x - (i + 1) e μ, μ⟩`, `i < k`. -/
theorem mem_pathLinks_replicate_false {x : X} {μ : ι} {k : ℕ} {l : LatticeLink X ι} :
    l ∈ pathLinks e x (List.replicate k (μ, false)) ↔ ∃ i < k, l = ⟨x - (i + 1) • e μ, μ⟩ := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, pathLinks_cons, List.mem_cons, ih]
    simp only [stepLink, stepTarget, Bool.false_eq_true, ite_false]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, k.succ_pos, by simp⟩
      · exact ⟨i + 1, by omega, by rw [succ_nsmul _ (i + 1), sub_add_eq_sub_sub_swap]⟩
    · rintro ⟨i, hi, rfl⟩
      rcases i with _ | i
      · simp
      · exact Or.inr ⟨i, by omega, by rw [succ_nsmul _ (i + 1), sub_add_eq_sub_sub_swap]⟩

/-! ### Free cancellation -/

/-- **A step followed by its reverse cancels** in the transport. -/
theorem pathHolonomy_append_cons_cons_not (x : X) (w w' : List (ι × Bool)) (s : ι × Bool) :
    pathHolonomy e U x (w ++ s :: (s.1, !s.2) :: w') = pathHolonomy e U x (w ++ w') := by
  rw [pathHolonomy_append, pathHolonomy_append, pathHolonomy_cons, pathHolonomy_cons,
    stepTransport_stepTarget_not, stepTarget_stepTarget_not, mul_inv_cancel_left]

/-- `k` steps along `μ` followed by `k` steps back cancel in the transport. -/
theorem pathHolonomy_replicate_append_replicate_not (x : X) (μ : ι) (b : Bool) (k : ℕ)
    (w : List (ι × Bool)) :
    pathHolonomy e U x (List.replicate k (μ, b) ++ List.replicate k (μ, !b) ++ w) =
      pathHolonomy e U x w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', List.replicate_succ, List.append_assoc, List.append_assoc,
      List.singleton_append, List.cons_append]
    have h := pathHolonomy_append_cons_cons_not (e := e) U x (List.replicate k (μ, b))
      (List.replicate k (μ, !b) ++ w) (μ, b)
    rw [h, ← List.append_assoc, ih]

end Path

/-! ### The transport relative to a background -/

section Relative

variable [AddGroup X]

variable (e : ι → X) in
/-- **The transport of `V′` relative to a background `V₀`** along the word `w` from `x`
(T. Bałaban, CMP 99 (1985), 75, (1.19)): the ordered product `∏_b R(V₀(Γ_{x, b₋})) V′_b` over the
steps of the path, `R(g) h = g h g⁻¹`. The relative variable of a step is the transport of `V′V₀`
along it times the inverse transport of `V₀`: `V′_b` forward along the link `b`
(`relativePathHolonomy_cons_true`), `R(V₀_b⁻¹) V′_b⁻¹` backward
(`relativePathHolonomy_cons_false`). -/
def relativePathHolonomy (V₀ V' : LatticeLink X ι → G) : X → List (ι × Bool) → G
  | _, [] => 1
  | x, s :: w => stepTransport e (V' * V₀) x s * (stepTransport e V₀ x s)⁻¹ *
      (stepTransport e V₀ x s * relativePathHolonomy V₀ V' (stepTarget e x s) w *
        (stepTransport e V₀ x s)⁻¹)

variable {e : ι → X}

@[simp]
theorem relativePathHolonomy_nil (V₀ V' : LatticeLink X ι → G) (x : X) :
    relativePathHolonomy e V₀ V' x [] = 1 :=
  rfl

theorem relativePathHolonomy_cons_true (V₀ V' : LatticeLink X ι → G) (x : X) (μ : ι)
    (w : List (ι × Bool)) :
    relativePathHolonomy e V₀ V' x ((μ, true) :: w) =
      V' ⟨x, μ⟩ * (V₀ ⟨x, μ⟩ * relativePathHolonomy e V₀ V' (x + e μ) w * (V₀ ⟨x, μ⟩)⁻¹) := by
  simp [relativePathHolonomy, stepTransport, stepTarget]

theorem relativePathHolonomy_cons_false (V₀ V' : LatticeLink X ι → G) (x : X) (μ : ι)
    (w : List (ι × Bool)) :
    relativePathHolonomy e V₀ V' x ((μ, false) :: w) =
      (V₀ ⟨x - e μ, μ⟩)⁻¹ * (V' ⟨x - e μ, μ⟩)⁻¹ * V₀ ⟨x - e μ, μ⟩ *
        ((V₀ ⟨x - e μ, μ⟩)⁻¹ * relativePathHolonomy e V₀ V' (x - e μ) w * V₀ ⟨x - e μ, μ⟩) := by
  simp [relativePathHolonomy, stepTransport, stepTarget]

/-- **The transport of `V′V₀` is the relative transport times the transport of `V₀`** (the
expansion (1.21) along a path): `(R(V₀)V′)(Γ) = (V′V₀)(Γ) V₀(Γ)⁻¹`. -/
theorem relativePathHolonomy_eq (V₀ V' : LatticeLink X ι → G) (x : X) (w : List (ι × Bool)) :
    relativePathHolonomy e V₀ V' x w =
      pathHolonomy e (V' * V₀) x w * (pathHolonomy e V₀ x w)⁻¹ := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [relativePathHolonomy, ih, pathHolonomy_cons, pathHolonomy_cons]
    group

/-- **The relative axial condition** (1.19): the transport of `V′` relative to `V₀` along a path
is `1` iff `V′V₀` and `V₀` have the same transport along it. -/
theorem relativePathHolonomy_eq_one_iff {V₀ V' : LatticeLink X ι → G} {x : X}
    {w : List (ι × Bool)} :
    relativePathHolonomy e V₀ V' x w = 1 ↔
      pathHolonomy e (V' * V₀) x w = pathHolonomy e V₀ x w := by
  rw [relativePathHolonomy_eq, mul_inv_eq_one]

end Relative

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
