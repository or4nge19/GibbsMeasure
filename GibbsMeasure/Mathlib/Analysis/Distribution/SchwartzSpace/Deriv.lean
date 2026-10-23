/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Line derivatives of dilations; the codifferential of a two-form

* `SchwartzMap.lineDerivOp_dilate`: `∂_v (dilate ℓ f) = ℓ⁻¹ • dilate ℓ (∂_v f)`.
* `SchwartzMap.codifferential β ν = -∑_μ ∂_μ β_{μν}` on `ℝⁿ`, the Euclidean codifferential
  `d^*` of a family `β` (a two-form when antisymmetric); it preserves compact support
  (`hasCompactSupport_codifferential`) and intertwines `ℓ • dilate ℓ` on `β` with `dilate ℓ`
  on `d^* β` (`codifferential_smul_dilate`).

## Searches

Mathlib `d13f23b7`: the `LineDeriv` instance on `𝓢(E, F)` (`∂_{v}`),
`HasCompactSupport.fderiv_apply`, `fderiv_of_notMem_tsupport`; no differential forms or
codifferential on Schwartz space (the carrier's codifferentials are on cubical cochains).
-/

@[expose] public section

open Set LineDeriv

namespace SchwartzMap

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `∂_v (dilate ℓ f) = ℓ⁻¹ • dilate ℓ (∂_v f)`. -/
theorem lineDerivOp_dilate (ℓ : ℝ) (hℓ : 0 < ℓ) (f : 𝓢(V, E)) (v : V) :
    ∂_{v} (dilate ℓ hℓ f) = ℓ⁻¹ • dilate ℓ hℓ (∂_{v} f) := by
  ext x
  have h : HasFDerivAt (fun y ↦ ℓ • f (ℓ⁻¹ • y))
      (ℓ • (fderiv ℝ f (ℓ⁻¹ • x)).comp (ℓ⁻¹ • ContinuousLinearMap.id ℝ V)) x :=
    ((f.hasFDerivAt (ℓ⁻¹ • x)).comp x
      ((ContinuousLinearMap.id ℝ V).hasFDerivAt.const_smul ℓ⁻¹)).const_smul ℓ
  have e : ⇑(dilate ℓ hℓ f) = fun y ↦ ℓ • f (ℓ⁻¹ • y) := funext (dilate_apply ℓ hℓ f)
  rw [lineDerivOp_apply_eq_fderiv, e, h.fderiv]
  simp [dilate_apply, lineDerivOp_apply_eq_fderiv, smul_smul, mul_comm]

omit [FiniteDimensional ℝ V] in
theorem hasCompactSupport_lineDerivOp {f : 𝓢(V, E)} (hf : HasCompactSupport f) (v : V) :
    HasCompactSupport ((∂_{v} f : 𝓢(V, E)) : V → E) :=
  hf.fderiv_apply (𝕜 := ℝ) v

variable {n : ℕ}

/-- The codifferential `(d^* β)_ν = -∑_μ ∂_μ β_{μν}` of a family `β` of Schwartz functions on
`ℝⁿ` (a two-form when `β` is antisymmetric). -/
noncomputable def codifferential (β : Fin n → Fin n → 𝓢(EuclideanSpace ℝ (Fin n), E))
    (ν : Fin n) : 𝓢(EuclideanSpace ℝ (Fin n), E) :=
  -∑ μ, ∂_{EuclideanSpace.single μ (1 : ℝ)} (β μ ν)

theorem codifferential_apply (β : Fin n → Fin n → 𝓢(EuclideanSpace ℝ (Fin n), E)) (ν : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    codifferential β ν x = -∑ μ, fderiv ℝ (β μ ν) x (EuclideanSpace.single μ 1) := by
  simp [codifferential, lineDerivOp_apply_eq_fderiv]

theorem hasCompactSupport_codifferential {β : Fin n → Fin n → 𝓢(EuclideanSpace ℝ (Fin n), E)}
    (hβ : ∀ μ ν, HasCompactSupport (β μ ν)) (ν : Fin n) :
    HasCompactSupport (codifferential β ν) := by
  refine HasCompactSupport.intro (isCompact_iUnion fun μ ↦ hβ μ ν) fun x hx ↦ ?_
  simp only [mem_iUnion, not_exists] at hx
  simp [codifferential_apply, fderiv_of_notMem_tsupport ℝ (hx _)]

/-- `d^*(ℓ • dilate ℓ β) = dilate ℓ (d^* β)`. -/
theorem codifferential_smul_dilate (β : Fin n → Fin n → 𝓢(EuclideanSpace ℝ (Fin n), E))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (ν : Fin n) :
    codifferential (fun μ ν ↦ ℓ • dilate ℓ hℓ (β μ ν)) ν = dilate ℓ hℓ (codifferential β ν) := by
  simp only [codifferential, map_neg, map_sum, lineDerivOp_smul, lineDerivOp_dilate, smul_smul,
    mul_inv_cancel₀ hℓ.ne', one_smul]

end SchwartzMap
