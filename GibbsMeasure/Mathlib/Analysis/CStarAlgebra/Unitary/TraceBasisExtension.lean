/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ConjRepRestrict
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Extending a trace-orthonormal colour basis

A trace-orthonormal ambient basis identifies the pairing with the Euclidean inner product.
Transporting Mathlib's orthonormal extension theorem back gives an adapted basis on the
original index type. The ambient C⋆-norm is unchanged.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Submodule

variable {A κ η : Type*} [CStarAlgebra A] {𝔤 𝔥 : Submodule ℝ A} {τ : A →L[ℝ] ℝ}
  [DecidableEq κ] {b : Module.Basis κ ℝ 𝔤}

/-- The coordinates of a member of the subspace are its trace pairings. -/
theorem repr_eq_trace_mul [Finite κ]
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (x : 𝔤) (a : κ) : b.repr x a = τ ((b a : A) * x) := by
  let := Fintype.ofFinite κ
  rw [trace_mul_eq_sum_repr_mul hb]
  simp [Module.Basis.repr_self, Finsupp.single_apply]

/-- Extend a subspace basis without changing its vectors, the trace or the ambient index type. -/
theorem exists_basis_extension_of_trace_mul [Finite η] [DecidableEq η]
    (h : 𝔤 ≤ 𝔥) (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {B : Module.Basis η ℝ 𝔥}
    (hB : ∀ a a', τ ((B a : A) * B a') = if a = a' then 1 else 0) :
    ∃ (C : Module.Basis η ℝ 𝔥) (e : κ ↪ η),
      (∀ a a', τ ((C a : A) * C a') = if a = a' then 1 else 0) ∧
      ∀ a, (C (e a) : A) = b a := by
  classical
  let := Fintype.ofFinite η
  let T : 𝔥 ≃ₗ[ℝ] EuclideanSpace ℝ η :=
    B.equivFun.trans (WithLp.linearEquiv 2 ℝ (η → ℝ)).symm
  have ht (x y : 𝔥) : ⟪T x, T y⟫ = τ ((x : A) * y) := by
    rw [trace_mul_eq_sum_repr_mul hB]
    change ⟪WithLp.toLp 2 (B.equivFun x), WithLp.toLp 2 (B.equivFun y)⟫ = _
    rw [EuclideanSpace.inner_toLp_toLp]
    simp [dotProduct, mul_comm]
  let v : κ → EuclideanSpace ℝ η := fun a ↦ T (inclusion h (b a))
  have hv : Orthonormal ℝ v := by
    refine orthonormal_iff_ite.mpr fun a a' ↦ ?_
    dsimp only [v]
    rw [ht]
    exact hb a a'
  have hs₀ := (orthonormal_subtype_range hv.linearIndependent.injective).mpr hv
  obtain ⟨s, C, hs, hC⟩ := hs₀.exists_orthonormalBasis_extension
  let r : ↥s ≃ η := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis C.toBasis).symm.trans finrank_euclideanSpace)
  let j : κ ↪ ↥s := ⟨fun a ↦ ⟨v a, hs (Set.mem_range_self a)⟩,
    fun _ _ he ↦ hv.linearIndependent.injective (congrArg Subtype.val he)⟩
  refine ⟨(C.reindex r).toBasis.map T.symm, j.trans r.toEmbedding, ?_, ?_⟩
  · intro a a'
    rw [← ht, Module.Basis.map_apply, Module.Basis.map_apply, T.apply_symm_apply,
      T.apply_symm_apply]
    exact (C.reindex r).inner_eq_ite a a'
  · intro a
    have hc : (C.reindex r) (r (j a)) = v a := by
      rw [OrthonormalBasis.reindex_apply, r.symm_apply_apply, hC]
      rfl
    change (T.symm ((C.reindex r) (r (j a))) : A) = _
    rw [hc, show v a = T (inclusion h (b a)) from rfl, T.symm_apply_apply]
    rfl

end Submodule
