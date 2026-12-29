/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.SelfAdjointBasis
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TraceBasisProjection

/-!
# Trace coordinates on a complex span

Only the included basis vectors need to be trace orthonormal.
-/

@[expose] public section

open scoped ComplexOrder

variable {A κ η : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [PartialOrder A] [StarOrderedRing A] [DecidableEq κ] [Fintype η] {𝔤 : Submodule ℝ A}

/-- Ambient coordinates extend the trace coefficients by zero. -/
theorem Module.Basis.ofSelfAdjoint_repr_eq_extend (b : Module.Basis κ ℝ 𝔤)
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ i j, τ ((b i : A) * b j) = τ ((b j : A) * b i))
    (hb : ∀ i j, (τ ((b i : A) * b j)).re = if i = j then 1 else 0)
    (B : Module.Basis η ℝ (selfAdjoint A)) (e : κ ↪ η) (he : ∀ i, (B (e i) : A) = b i)
    {z : A} (hz : z ∈ Submodule.span ℂ (𝔤 : Set A)) :
    ⇑(B.ofSelfAdjoint.repr z) = Function.extend e (fun i ↦ τ ((b i : A) * z)) 0 := by
  let : Finite κ := _root_.Finite.of_injective e e.injective
  let := Fintype.ofFinite κ
  have h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A := by
    intro x hx
    have h := congrArg 𝔤.subtype (b.sum_repr ⟨x, hx⟩)
    rw [map_sum] at h
    change 𝔤.subtype ⟨x, hx⟩ ∈ _
    rw [← h]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, Submodule.subtype_apply, ← he]
    exact Submodule.smul_mem _ _ (B (e i)).property
  let c := Function.extend e (fun i ↦ τ ((b i : A) * z)) 0
  have hs : ∑ j, c j • B.ofSelfAdjoint j = z := by
    refine Eq.trans ?_ (PositiveLinearMap.sum_map_mul_smul_of_mem_span h𝔤 htr hb hz)
    refine (Fintype.sum_of_injective e e.injective _ _ ?_ ?_).symm
    · intro j hj
      simp only [c, Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_smul]
    · intro i
      simp only [c, ofSelfAdjoint_apply, he, e.injective.extend_apply]
  simpa only [hs] using B.ofSelfAdjoint.repr_sum_self c
