/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceDual
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Topology.Algebra.Module.Star
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# The trace-pairing gradient of a real functional is Hermitian

For a finite index type `β` and a differentiable functional `V` on a complex normed space `E`
read by a linear surjection `e` onto the complex matrix fields `β → Matrix m m ℂ`, conjugation real
near a real point `x₀` for a real-linear `σ` read as the adjoint (`V (σ z) = (V z)⋆`,
`e (σ x) = (e x)⋆`, `σ x₀ = x₀`), the field `f` representing its derivative at `x₀` in the
bilinear trace pairing (`V′(x₀) δ = ∑_b tr ((e δ)_b f_b)`,
`Matrix.apply_eq_sum_trace_mul_sum_single`) is Hermitian: the derivative intertwines `σ` with the
conjugation (the real derivatives of `V ∘ σ` and `conj ∘ V` agree), so
`∑_b tr (M_b f_b) = ∑_b tr (M_b f_b⋆)` for every field `M`, and the pairing is nondegenerate
(`Matrix.eq_of_forall_sum_trace_mul_eq`). This is the reality of the functional derivative
`δV/δA′` of a real action at a real configuration (T. Bałaban, CMP 102 (1985) 277, (84)–(98) on
`𝔤^c`). No norm on the matrices is used: `E` carries the norm (e.g. a scaled supremum norm).
-/

@[expose] public section

open Filter Topology Finset

namespace Matrix

variable {β m : Type*} [Fintype β] [Fintype m]

/-- **The trace-pairing gradient of a conjugation-real functional at a real point is
Hermitian**: let `σ` be a real-linear map of a complex normed space `E` read by a linear
surjection `e` onto the matrix fields as the adjoint (`e (σ x) = (e x)⋆`). If `V (σ z) = (V z)⋆`
near `x₀ = σ x₀`, `V` has the derivative `ℓ` at `x₀` and `ℓ δ = ∑_b tr ((e δ)_b f_b)` for every
`δ`, then every `f_b` is Hermitian. -/
theorem isHermitian_of_hasFDerivAt_of_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : E →L[ℝ] E) (e : E →ₗ[ℂ] (β → Matrix m m ℂ)) (he : Function.Surjective e)
    (heσ : ∀ x, e (σ x) = star (e x)) {V : E → ℂ} {x₀ : E} (hx₀ : σ x₀ = x₀)
    (hreal : ∀ᶠ z in 𝓝 x₀, V (σ z) = star (V z)) {ℓ : E →L[ℂ] ℂ} (hℓ : HasFDerivAt V ℓ x₀)
    {f : β → Matrix m m ℂ} (hf : ∀ δ, ℓ δ = ∑ b, (e δ b * f b).trace) (b : β) :
    (f b).IsHermitian := by
  have key (v : E) : ℓ (σ v) = star (ℓ v) := by
    have h1 : HasFDerivAt (𝕜 := ℝ) V (ℓ.restrictScalars ℝ) (σ x₀) := by
      rw [hx₀]
      exact hℓ.restrictScalars ℝ
    have h2 : HasFDerivAt (𝕜 := ℝ) (fun z ↦ V (σ z)) ((ℓ.restrictScalars ℝ).comp σ) x₀ :=
      h1.comp x₀ σ.hasFDerivAt
    have h3 : HasFDerivAt (𝕜 := ℝ) (fun z ↦ star (V z))
        ((starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (ℓ.restrictScalars ℝ)) x₀ :=
      (starL' ℝ : ℂ ≃L[ℝ] ℂ).hasFDerivAt.comp x₀ (hℓ.restrictScalars ℝ)
    have h := congrArg (fun T : E →L[ℝ] ℂ ↦ T v) (h2.unique (h3.congr_of_eventuallyEq hreal))
    simpa using h
  have hpair (M : β → Matrix m m ℂ) :
      ∑ b, (M b * f b).trace = ∑ b, (M b * star (f b)).trace := by
    obtain ⟨v, hv⟩ := he (star M)
    have h1 := key v
    rw [hf, hf, heσ, hv, star_star] at h1
    rw [h1, star_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Pi.star_apply, ← trace_conjTranspose, conjTranspose_mul, ← star_eq_conjTranspose,
      ← star_eq_conjTranspose, star_star, trace_mul_comm]
  have hfe := eq_of_forall_sum_trace_mul_eq (F := f) (G := fun b ↦ star (f b)) hpair
  change (f b)ᴴ = f b
  rw [← star_eq_conjTranspose]
  exact (congrFun hfe b).symm

end Matrix
