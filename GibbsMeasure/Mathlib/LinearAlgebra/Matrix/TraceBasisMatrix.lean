/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Basic.Real.Star
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Pi

/-!
# Real trace coordinates of a map on fields

For subspace-valued inputs, reconstruction detects whether the output stays in the subspace.
-/

@[expose] public section

open Matrix

namespace Submodule

variable {A κ X Y : Type*} [NonUnitalNonAssocRing A] [Module ℝ A] [SMulCommClass ℝ A A]
  [Fintype κ] [DecidableEq κ] {𝔤 : Submodule ℝ A} {b : Module.Basis κ ℝ 𝔤} {τ : A →ₗ[ℝ] ℝ}
  (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)

include hb

theorem sum_trace_mul_smul_of_mem {x : A} (hx : x ∈ 𝔤) :
    ∑ i, τ ((b i : A) * x) • (b i : A) = x := by
  let v : κ → ℝ := b.repr ⟨x, hx⟩
  have he : ∑ i, v i • (b i : A) = x := by
    simpa only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] using
      congrArg (fun y : 𝔤 ↦ (y : A)) (b.sum_repr ⟨x, hx⟩)
  have hc (i : κ) : τ ((b i : A) * x) = v i := by
    rw [← he, Finset.mul_sum, map_sum]
    simp only [mul_smul_comm, map_smul, hb, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [hc, he]

variable [StarAddMonoid A] [StarModule ℝ A] [Fintype X] [DecidableEq X]
  (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
  (T : (X → selfAdjoint A) →ₗ[ℝ] Y → selfAdjoint A)
  {f : X → selfAdjoint A} (hf : ∀ x, (f x : A) ∈ 𝔤)

include hf

/-- Only the input needs to lie in the subspace to compute the trace coordinates. -/
theorem mulVec_trace_mul_of_mem (y : Y) (i : κ) :
    (Matrix.of (fun (r : Y × κ) (p : X × κ) ↦
      τ ((b r.2 : A) * (T (Pi.single p.1 (inclusion h𝔤 (b p.2))) r.1 : A))) *ᵥ
        fun p ↦ τ ((b p.2 : A) * (f p.1 : A))) (y, i) = τ ((b i : A) * (T f y : A)) := by
  have he : f = ∑ p : X × κ, τ ((b p.2 : A) * (f p.1 : A)) •
      Pi.single p.1 (inclusion h𝔤 (b p.2)) := by
    rw [Fintype.sum_prod_type]
    refine (Finset.univ_sum_single f).symm.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
    let g := LinearMap.single ℝ (fun _ : X ↦ selfAdjoint A) x
    have hx : f x = ∑ i, τ ((b i : A) * (f x : A)) •
        (inclusion h𝔤 (b i) : selfAdjoint A) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      exact (sum_trace_mul_smul_of_mem hb (hf x)).symm
    exact (congrArg g hx).trans ((map_sum g _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ map_smul g _ _))
  conv_rhs => rw [he, map_sum]
  simp only [mulVec, dotProduct, of_apply, map_smul, Finset.sum_apply, Pi.smul_apply,
    AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_smul, Finset.mul_sum, mul_smul_comm,
    map_sum, smul_eq_mul, mul_comm]

/-- At each site, equality with the synthesis of the matrix output detects membership. -/
theorem mem_iff_sum_mulVec_trace_smul_eq (y : Y) :
    (T f y : A) ∈ 𝔤 ↔
      ∑ i, (Matrix.of (fun (r : Y × κ) (p : X × κ) ↦
        τ ((b r.2 : A) * (T (Pi.single p.1 (inclusion h𝔤 (b p.2))) r.1 : A))) *ᵥ
          fun p ↦ τ ((b p.2 : A) * (f p.1 : A))) (y, i) • (b i : A) = (T f y : A) := by
  simp only [mulVec_trace_mul_of_mem hb h𝔤 T hf]
  refine ⟨sum_trace_mul_smul_of_mem hb, fun h ↦ ?_⟩
  rw [← h]
  exact 𝔤.sum_mem fun i _ ↦ 𝔤.smul_mem _ (b i).2

end Submodule
