/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.TraceNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.SelfAdjointSpan

/-!
# Trace coordinates on the complex span of a real subspace

Symmetry on basis pairs lifts real orthonormality to complex duality.
For a faithful functional in finite dimension the same sum gives the GNS projection.
-/

@[expose] public section

open scoped ComplexOrder

namespace PositiveLinearMap

section

variable {A κ : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [PartialOrder A] [StarOrderedRing A]
  {𝔤 : Submodule ℝ A} {b : Module.Basis κ ℝ 𝔤} [DecidableEq κ]
  {τ : A →ₚ[ℂ] ℂ} (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
  (htr : ∀ i j, τ ((b i : A) * b j) = τ ((b j : A) * b i))
  (hb : ∀ i j, (τ ((b i : A) * b j)).re = if i = j then 1 else 0)

include h𝔤 htr hb

/-- The basis is self-dual for the complex bilinear pairing induced by `τ`. -/
theorem map_mul_eq_ite_of_re (i j : κ) :
    τ ((b i : A) * b j) = if i = j then 1 else 0 := by
  have hs (a : κ) : star (b a : A) = b a := h𝔤 (b a).2
  have ht : τ (star ((b i : A) * b j)) = starRingEnd ℂ (τ ((b i : A) * b j)) :=
    map_star_of_forall_mul_star_nonneg τ (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) _
  rw [star_mul, hs, hs, htr j i] at ht
  apply Complex.ext
  · rw [hb]
    split <;> rfl
  · rw [Complex.conj_eq_iff_im.1 ht.symm]
    split <;> rfl

variable [Fintype κ]

/-- Trace coordinates reconstruct every element of the complex span. -/
theorem sum_map_mul_smul_of_mem_span {z : A} (hz : z ∈ Submodule.span ℂ (𝔤 : Set A)) :
    ∑ i, τ ((b i : A) * z) • (b i : A) = z := by
  obtain ⟨v, hv⟩ : ∃ v : κ → ℂ, ∑ i, v i • (b i : A) = z :=
    ⟨_, Submodule.sum_repr_smul_of_mem_span_complex b h𝔤 hz⟩
  have hc (i : κ) : τ ((b i : A) * z) = v i := by
    rw [← hv, Finset.mul_sum, map_sum]
    simp only [mul_smul_comm, map_smul, map_mul_eq_ite_of_re h𝔤 htr hb, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [hc, hv]

end

variable {A κ : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {𝔤 : Submodule ℝ A} {b : Module.Basis κ ℝ 𝔤} [DecidableEq κ]
  {τ : A →ₚ[ℂ] ℂ} (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
  (htr : ∀ i j, τ ((b i : A) * b j) = τ ((b j : A) * b i))
  (hb : ∀ i j, (τ ((b i : A) * b j)).re = if i = j then 1 else 0)
  [Fintype κ]

include h𝔤 htr hb

/-- Trace coefficients also compute the orthogonal projection of an arbitrary input. -/
theorem starProjection_eq_sum_map_mul [FiniteDimensional ℂ A]
    (hf : ∀ a, τ (star a * a) = 0 → a = 0) (z : A) :
    τ.starProjection hf (Submodule.span ℂ (𝔤 : Set A)) z =
      ∑ i, τ ((b i : A) * z) • (b i : A) := by
  let V := Submodule.span ℂ (𝔤 : Set A)
  have hV : ∀ x ∈ V, star x ∈ V := by
    intro x hx
    obtain ⟨a, ha, b, hb', rfl⟩ := (Submodule.mem_span_complex_iff 𝔤).1 hx
    rw [star_add, star_smul, show star a = a from h𝔤 ha, show star b = b from h𝔤 hb']
    exact V.add_mem (Submodule.subset_span ha) (V.smul_mem _ (Submodule.subset_span hb'))
  refine (sum_map_mul_smul_of_mem_span h𝔤 htr hb
    (starProjection_apply_mem hf V z)).symm.trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • (b i : A))
    (map_mul_starProjection hf V hV (Submodule.subset_span (b i).2) z)

end PositiveLinearMap
