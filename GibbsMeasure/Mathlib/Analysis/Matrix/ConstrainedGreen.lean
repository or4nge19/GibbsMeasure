/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.ConstrainedGreenPerturb
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Positive matrix inverses as constrained Green operators

The inverse of a positive matrix is the Green operator on the whole Euclidean space,
with scalars restricted to the reals. This identifies principal-compression inverses
with the existing seminorm perturbation algebra, without changing their read maps.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
  {A B : Matrix n n 𝕜}

omit [DecidableEq n] in
/-- A strictly positive weighted quadratic lower bound makes a Hermitian matrix positive
definite. The weights may vary by coordinate; no uniform minimum is needed. -/
theorem IsHermitian.posDef_of_sum_mul_norm_sq_le (hA : A.IsHermitian)
    {Γ : n → ℝ} (hΓ : ∀ i, 0 < Γ i)
    (hlower : ∀ v, ∑ i, Γ i * ‖v i‖ ^ 2 ≤ RCLike.re (star v ⬝ᵥ (A *ᵥ v))) :
    A.PosDef := by
  classical
  refine PosDef.of_dotProduct_mulVec_pos hA fun v hv ↦ RCLike.pos_iff.2 ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 hv
    refine lt_of_lt_of_le (Finset.sum_pos' (fun j _ ↦
      mul_nonneg (hΓ j).le (sq_nonneg _)) ⟨i, Finset.mem_univ _, ?_⟩) (hlower v)
    exact mul_pos (hΓ i) (sq_pos_of_pos (norm_pos_iff.2 hi))
  · have h := congrArg RCLike.im (hA.star_dotProduct_mulVec_comm v v)
    simp only [RCLike.star_def, RCLike.conj_im] at h
    linarith

/-- Positive definiteness gives positivity of the real form on the whole space. -/
theorem PosDef.isPosOn_top_toEuclideanLin (hA : A.PosDef) :
    (⊤ : Submodule ℝ (EuclideanSpace 𝕜 n)).IsPosOn
      (A.toEuclideanLin.restrictScalars ℝ) := by
  intro x _ hx
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (by ext i; exact congrFun h i)
  have hp := hA.re_dotProduct_pos hx'
  change 0 < (RCLike.reLm : 𝕜 →ₗ[ℝ] ℝ) (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) at hp
  rw [dotProduct, map_sum] at hp
  change 0 < inner ℝ x (A.toEuclideanLin x)
  simpa only [PiLp.inner_apply, toLpLin_apply, real_inner_eq_re_inner,
    RCLike.inner_apply, dotProduct, Pi.star_apply, RCLike.reLm_coe,
    RCLike.star_def, mul_comm] using hp

/-- The canonical whole-space Green solution is the actual nonsingular inverse. -/
theorem PosDef.constrainedGreen_top_eq_inv_mulVec (hA : A.PosDef)
    (f : EuclideanSpace 𝕜 n) :
    ((⊤ : Submodule ℝ (EuclideanSpace 𝕜 n)).constrainedGreen
      (A.toEuclideanLin.restrictScalars ℝ) hA.isPosOn_top_toEuclideanLin f :
        EuclideanSpace 𝕜 n) = A⁻¹.toEuclideanLin f := by
  apply Submodule.constrainedGreen_eq hA.isPosOn_top_toEuclideanLin Submodule.mem_top
  intro x _
  have heq : A.toEuclideanLin (A⁻¹.toEuclideanLin f) = f := by
    rw [← LinearMap.comp_apply, ← toLpLin_mul 2 2 2,
      mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA.isUnit),
      toLpLin_one, LinearMap.id_apply]
  change inner ℝ x (A.toEuclideanLin (A⁻¹.toEuclideanLin f)) = inner ℝ x f
  rw [heq]

/-- The seminorm Neumann bound for the actual positive matrix inverse. -/
theorem seminorm_inv_add_mulVec_le_of_mul_le (hA : A.PosDef) (hAB : (A + B).PosDef)
    (p q : Seminorm ℝ (EuclideanSpace 𝕜 n)) {C ε : ℝ} (hC : 0 ≤ C)
    (hG : ∀ f, p (A⁻¹.toEuclideanLin f) ≤ C * q f)
    (hB : ∀ g, q (B.toEuclideanLin g) ≤ ε * p g) (hCε : C * ε ≤ 1 / 2)
    (f : EuclideanSpace 𝕜 n) :
    p ((A + B)⁻¹.toEuclideanLin f) ≤ 2 * C * q f := by
  have hpos : (⊤ : Submodule ℝ (EuclideanSpace 𝕜 n)).IsPosOn
      (A.toEuclideanLin.restrictScalars ℝ + B.toEuclideanLin.restrictScalars ℝ) := by
    simpa only [map_add, LinearMap.restrictScalars_add] using
      hAB.isPosOn_top_toEuclideanLin
  have hG' : ∀ f, p ((⊤ : Submodule ℝ (EuclideanSpace 𝕜 n)).constrainedGreen
      (A.toEuclideanLin.restrictScalars ℝ) hA.isPosOn_top_toEuclideanLin f) ≤ C * q f := by
    intro g
    rw [hA.constrainedGreen_top_eq_inv_mulVec]
    exact hG g
  have h := Submodule.seminorm_constrainedGreen_add_le_of_mul_le
    hA.isPosOn_top_toEuclideanLin hpos p q hC hG' hB hCε f
  have heq : ((⊤ : Submodule ℝ (EuclideanSpace 𝕜 n)).constrainedGreen
      (A.toEuclideanLin.restrictScalars ℝ + B.toEuclideanLin.restrictScalars ℝ)
      hpos f : EuclideanSpace 𝕜 n) = (A + B)⁻¹.toEuclideanLin f := by
    simpa only [map_add, LinearMap.restrictScalars_add] using
      hAB.constrainedGreen_top_eq_inv_mulVec f
  rwa [heq] at h

/-- Simultaneous changes of the positive matrix and its source. The defect is measured
before inversion, so this uses only the flat inverse bound and the Neumann smallness. -/
theorem seminorm_inv_add_mulVec_sub_le (hA : A.PosDef) (hAB : (A + B).PosDef)
    (p q : Seminorm ℝ (EuclideanSpace 𝕜 n)) {C ε : ℝ} (hC : 0 ≤ C)
    (hG : ∀ f, p (A⁻¹.toEuclideanLin f) ≤ C * q f)
    (hB : ∀ g, q (B.toEuclideanLin g) ≤ ε * p g) (hCε : C * ε ≤ 1 / 2)
    (f g : EuclideanSpace 𝕜 n) :
    p ((A + B)⁻¹.toEuclideanLin g - A⁻¹.toEuclideanLin f) ≤
      2 * C * (q (g - f) + ε * p (A⁻¹.toEuclideanLin f)) := by
  have hleft : (A + B)⁻¹.toEuclideanLin
      ((A + B).toEuclideanLin (A⁻¹.toEuclideanLin f)) = A⁻¹.toEuclideanLin f := by
    rw [← LinearMap.comp_apply, ← toLpLin_mul 2 2 2,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hAB.isUnit),
      toLpLin_one, LinearMap.id_apply]
  have hright : A.toEuclideanLin (A⁻¹.toEuclideanLin f) = f := by
    rw [← LinearMap.comp_apply, ← toLpLin_mul 2 2 2,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA.isUnit),
      toLpLin_one, LinearMap.id_apply]
  have heq : (A + B)⁻¹.toEuclideanLin g - A⁻¹.toEuclideanLin f =
      (A + B)⁻¹.toEuclideanLin ((g - f) - B.toEuclideanLin (A⁻¹.toEuclideanLin f)) := by
    calc
      _ = (A + B)⁻¹.toEuclideanLin (g - (A + B).toEuclideanLin
          (A⁻¹.toEuclideanLin f)) := by rw [map_sub, hleft]
      _ = _ := by
        congr 1
        rw [map_add, LinearMap.add_apply, hright]
        abel
  rw [heq]
  refine (seminorm_inv_add_mulVec_le_of_mul_le hA hAB p q hC hG hB hCε _).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((map_sub_le_add q _ _).trans (add_le_add le_rfl (hB _))) (mul_nonneg (by norm_num) hC)

end Matrix
