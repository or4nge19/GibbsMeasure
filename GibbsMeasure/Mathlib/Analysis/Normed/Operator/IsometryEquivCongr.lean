/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Semilinear isometries of spaces of bounded operators

Transporting the domain and codomain by semilinear isometric equivalences preserves
the operator norm. This bundles the existing `ContinuousLinearEquiv.arrowCongrSL`
as a semilinear isometric equivalence, including conjugation by antiunitaries.
-/

@[expose] public section

namespace LinearIsometryEquiv

variable {𝕜 𝕜' E E' F F' : Type*}
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
  [NormedSpace 𝕜' E'] [NormedSpace 𝕜' F']
  {σ : 𝕜 →+* 𝕜'} {σ' : 𝕜' →+* 𝕜} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  [RingHomIsometric σ] [RingHomIsometric σ']

/-- Change of orthonormal coordinates on both sides of a bounded operator,
allowing semilinear coordinate maps. -/
def arrowCongrSL (e : E ≃ₛₗᵢ[σ] E') (f : F ≃ₛₗᵢ[σ] F') :
    (E →L[𝕜] F) ≃ₛₗᵢ[σ] (E' →L[𝕜'] F') where
  toLinearEquiv :=
    (e.toContinuousLinearEquiv.arrowCongrSL f.toContinuousLinearEquiv).toLinearEquiv
  norm_map' T := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
      change ‖f (T (e.symm x))‖ ≤ ‖T‖ * ‖x‖
      rw [f.norm_map, ← e.symm.norm_map x]
      exact T.le_opNorm _
    · refine T.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
      have h := (show E' →L[𝕜'] F' from e.toContinuousLinearEquiv.arrowCongrSL
        f.toContinuousLinearEquiv T).le_opNorm (e x)
      change ‖f (T (e.symm (e x)))‖ ≤ _ at h
      simpa only [ContinuousLinearEquiv.arrowCongrSL_apply,
        ContinuousLinearEquiv.arrowCongrSL_toLinearEquiv_apply, e.symm_apply_apply,
        f.norm_map, e.norm_map] using h

@[simp]
theorem arrowCongrSL_apply (e : E ≃ₛₗᵢ[σ] E') (f : F ≃ₛₗᵢ[σ] F')
    (T : E →L[𝕜] F) (x : E') : e.arrowCongrSL f T x = f (T (e.symm x)) := rfl

/-- The transport of the identity operator is the identity. -/
theorem arrowCongrSL_one (e : E ≃ₛₗᵢ[σ] E') : e.arrowCongrSL e (1 : E →L[𝕜] E) = 1 := by
  ext x
  rw [arrowCongrSL_apply, one_apply_eq_self, apply_symm_apply, one_apply_eq_self]

/-- Transport by one semilinear isometric equivalence on both sides is multiplicative. -/
theorem arrowCongrSL_mul (e : E ≃ₛₗᵢ[σ] E') (S T : E →L[𝕜] E) :
    e.arrowCongrSL e (S * T) = e.arrowCongrSL e S * e.arrowCongrSL e T := by
  ext x
  simp only [mul_apply_eq_comp, arrowCongrSL_apply, symm_apply_apply]

/-- An operator intertwined by `e` passes through the transport of a sandwich:
if `e ∘ H = H' ∘ e`, then the transport of `H X H` is `H' (e X e⁻¹) H'`. -/
theorem arrowCongrSL_mul_mul_of_comp_eq (e : E ≃ₛₗᵢ[σ] E') (H : E →L[𝕜] E)
    (H' : E' →L[𝕜'] E') (hH : ∀ x, e (H x) = H' (e x)) (X : E →L[𝕜] E) :
    e.arrowCongrSL e (H * X * H) = H' * e.arrowCongrSL e X * H' := by
  ext x
  have h₁ : e.symm (H' x) = H (e.symm x) := by
    rw [symm_apply_eq, hH, apply_symm_apply]
  simp only [mul_apply_eq_comp, arrowCongrSL_apply]
  rw [hH, h₁]

end LinearIsometryEquiv
