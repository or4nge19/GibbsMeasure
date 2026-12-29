/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedNorm
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# The even Grassmann algebra as a commutative Banach algebra

The even part `CliffordAlgebra.even 0` of the exterior algebra (the Clifford algebra of the zero
quadratic form) is central (`ExteriorAlgebra.even_le_center`), hence a commutative ring. Over `ℂ`,
for a basis `b` of `M` indexed by a finite linearly ordered type and **positive** weights `w`, the
weighted coefficient norm `ExteriorAlgebra.weightedCoeffNorm b w` is a ring norm on it; the type
synonym `ExteriorAlgebra.WeightedEven b w` carries it as a `NormedCommRing`, a normed `ℂ`-algebra
with `‖1‖ = 1`, complete since finite dimensional. This is the norm interface of
`SimpleGraph.map_exp_sum_eq_exp_sum_localClusterSum` (the even Grassmann algebra with the
coefficient norm of NLM1 §6.1, "a commutative Banach algebra").

* `ExteriorAlgebra.WeightedEven.norm_def`: `‖x‖ = weightedCoeffNorm b w x`.
* `ExteriorAlgebra.WeightedEven.normedCommRing`, `normedAlgebra`, `normOneClass`, `completeSpace`.

Positivity of the weights is needed for definiteness and is supplied as `Fact (∀ i, 0 < w i)`.
-/

@[expose] public section

noncomputable section

namespace ExteriorAlgebra

section Center

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Even elements of the exterior algebra are central.** -/
theorem even_le_center :
    CliffordAlgebra.even (0 : QuadraticForm R M) ≤ Subalgebra.center R (ExteriorAlgebra R M) := by
  intro x hx
  replace hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0 := by
    rw [← CliffordAlgebra.even_toSubmodule]; exact hx
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | ι_mul_ι_mul m₁ m₂ x _ hx => exact Subalgebra.mul_mem _ (ι_mul_ι_mem_center m₁ m₂) hx

/-- The even part of the exterior algebra is commutative. -/
instance : CommRing (CliffordAlgebra.even (0 : QuadraticForm R M)) :=
  { (inferInstance : Ring (CliffordAlgebra.even (0 : QuadraticForm R M))) with
    mul_comm := fun x y => Subtype.ext
      ((Subalgebra.mem_center_iff.1 (even_le_center x.2)) y).symm }

end Center

variable {M I : Type*} [AddCommGroup M] [Module ℂ M]

/-- The even part of the complex exterior algebra of `M`, to be normed by the weighted coefficient
norm of the basis `b` with weights `w`. -/
def WeightedEven (_b : Module.Basis I ℂ M) (_w : I → ℝ) : Type _ :=
  CliffordAlgebra.even (0 : QuadraticForm ℂ M)

namespace WeightedEven

variable (b : Module.Basis I ℂ M) (w : I → ℝ)

instance : CommRing (WeightedEven b w) :=
  inferInstanceAs (CommRing (CliffordAlgebra.even (0 : QuadraticForm ℂ M)))

instance : Algebra ℂ (WeightedEven b w) :=
  inferInstanceAs (Algebra ℂ (CliffordAlgebra.even (0 : QuadraticForm ℂ M)))

/-- The inclusion into the exterior algebra. -/
def val : WeightedEven b w →ₐ[ℂ] ExteriorAlgebra ℂ M :=
  (CliffordAlgebra.even (0 : QuadraticForm ℂ M)).val

theorem val_injective : Function.Injective (val b w) := Subtype.val_injective

variable [Fintype I] [LinearOrder I]

/-- The even part of a finite-dimensional Grassmann algebra is finite dimensional. -/
instance finiteDimensional : FiniteDimensional ℂ (WeightedEven b w) := by
  have : FiniteDimensional ℂ (ExteriorAlgebra ℂ M) :=
    Module.Finite.of_basis b.ExteriorAlgebra
  exact inferInstanceAs (FiniteDimensional ℂ (CliffordAlgebra.even (0 : QuadraticForm ℂ M)))

/-- For positive weights, the weighted coefficient norm is a ring norm on the even part. -/
def ringNorm (hw : ∀ i, 0 < w i) : RingNorm (WeightedEven b w) where
  toFun x := weightedCoeffNorm b w (val b w x)
  map_zero' := by rw [map_zero, weightedCoeffNorm_zero]
  add_le' x y := by
    rw [map_add]; exact weightedCoeffNorm_add_le (fun i => (hw i).le) _ _
  neg' x := by rw [map_neg, weightedCoeffNorm_neg]
  mul_le' x y := by
    rw [map_mul]; exact weightedCoeffNorm_mul_le (fun i => (hw i).le) _ _
  eq_zero_of_map_eq_zero' x hx := by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun i _ => (hw i).le)).1 hx
    have hrepr : b.ExteriorAlgebra.repr (val b w x) = 0 := Finsupp.ext fun s => by
      rcases mul_eq_zero.1 (hterm s (Finset.mem_univ s)) with h | h
      · exact norm_eq_zero.1 h
      · exact absurd h (Finset.prod_pos fun i _ => hw i).ne'
    have hx0 : val b w x = 0 := b.ExteriorAlgebra.repr.injective (by rw [hrepr, map_zero])
    exact val_injective b w (by rw [hx0, map_zero])

variable [hw : Fact (∀ i, 0 < w i)]

instance normedCommRing : NormedCommRing (WeightedEven b w) :=
  { (ringNorm b w hw.out).toNormedRing with mul_comm := mul_comm }

theorem norm_def (x : WeightedEven b w) : ‖x‖ = weightedCoeffNorm b w (val b w x) := rfl

instance normedAlgebra : NormedAlgebra ℂ (WeightedEven b w) :=
  { (inferInstance : Algebra ℂ (WeightedEven b w)) with
    norm_smul_le := fun c x => by
      rw [norm_def, norm_def, map_smul]
      exact weightedCoeffNorm_smul_le (fun i => (hw.out i).le) c _ }

instance normOneClass : NormOneClass (WeightedEven b w) :=
  ⟨by rw [norm_def, map_one, weightedCoeffNorm_one]⟩

instance completeSpace : CompleteSpace (WeightedEven b w) :=
  FiniteDimensional.completeSpace ℂ _

end WeightedEven

end ExteriorAlgebra
