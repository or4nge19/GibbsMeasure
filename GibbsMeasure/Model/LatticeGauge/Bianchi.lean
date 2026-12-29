/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Basic
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Basic

/-!
# The lattice Bianchi identity

On the cube at `x` spanned by three directions `μ, ν, κ` of a lattice with commuting
translations, the holonomies of the six faces, each conjugated by the link from `x` to the base
point of the face and oriented as the boundary of the cube, multiply to `1`
(`squareHolonomy_bianchi`): the non-abelian counterpart of `d ∘ d = 0` on `1`-cochains
(`CubicalCochain.coboundary_coboundary`). It holds for every group-valued field.

For a field of unitaries of a C⋆-ring the conjugations are isometries, so the distance of one
face holonomy to `1` is at most the sum of the distances of the other five
(`norm_squareHolonomy_sub_one_le_bianchi`): a face cannot carry more curvature than the rest of
the boundary of a cube through it.
-/

@[expose] public section

namespace LatticeGauge

variable {X ι : Type*} [AddCommSemigroup X]

/-- **The lattice Bianchi identity**: on the cube at `x` spanned by `μ, ν, κ`, the six face
holonomies, conjugated by the links `U(x, ν)`, `U(x, κ)`, `U(x, μ)` from `x` to the base points
`x + e ν`, `x + e κ`, `x + e μ` of the far faces, multiply to `1`. -/
theorem squareHolonomy_bianchi {G : Type*} [Group G] (e : ι → X) (U : LatticeLink X ι → G)
    (x : X) (μ ν κ : ι) :
    squareHolonomy e U x μ ν *
        (U ⟨x, ν⟩ * squareHolonomy e U (x + e ν) μ κ * (U ⟨x, ν⟩)⁻¹) *
        squareHolonomy e U x ν κ *
        (U ⟨x, κ⟩ * (squareHolonomy e U (x + e κ) μ ν)⁻¹ * (U ⟨x, κ⟩)⁻¹) *
        (squareHolonomy e U x μ κ)⁻¹ *
        (U ⟨x, μ⟩ * (squareHolonomy e U (x + e μ) ν κ)⁻¹ * (U ⟨x, μ⟩)⁻¹) = 1 := by
  simp only [squareHolonomy, add_right_comm x (e ν) (e μ), add_right_comm x (e κ) (e μ),
    add_right_comm x (e κ) (e ν)]
  group

/-- **A face of a cube is as close to `1` as the other five together**, for unitary fields:
`‖U(∂s) - 1‖ ≤ Σ ‖U(∂s′) - 1‖` over the five other faces `s′` of a cube through the square `s`
(`squareHolonomy_bianchi`; conjugation by a unitary and inversion preserve the distance to `1`,
and the distance of a product to `1` is at most the sum over the factors). -/
theorem norm_squareHolonomy_sub_one_le_bianchi {A : Type*} [NormedRing A] [StarRing A]
    [CStarRing A] (e : ι → X) (U : LatticeLink X ι → unitary A) (x : X) (μ ν κ : ι) :
    ‖((squareHolonomy e U x μ ν : unitary A) : A) - 1‖ ≤
      ‖((squareHolonomy e U (x + e ν) μ κ : unitary A) : A) - 1‖ +
        ‖((squareHolonomy e U x ν κ : unitary A) : A) - 1‖ +
        ‖((squareHolonomy e U (x + e κ) μ ν : unitary A) : A) - 1‖ +
        ‖((squareHolonomy e U x μ κ : unitary A) : A) - 1‖ +
        ‖((squareHolonomy e U (x + e μ) ν κ : unitary A) : A) - 1‖ := by
  have hconj (g a : unitary A) : ‖((a * g * a⁻¹ : unitary A) : A) - 1‖ = ‖(g : A) - 1‖ := by
    simpa using CStarRing.norm_coe_unitary_inv_mul_mul_sub_one a⁻¹ g
  have h := squareHolonomy_bianchi e U x μ ν κ
  set a := U ⟨x, μ⟩
  set b := U ⟨x, ν⟩
  set c := U ⟨x, κ⟩
  set F₁ := squareHolonomy e U x μ ν
  set F₂ := squareHolonomy e U (x + e ν) μ κ
  set F₃ := squareHolonomy e U x ν κ
  set F₄ := squareHolonomy e U (x + e κ) μ ν
  set F₅ := squareHolonomy e U x μ κ
  set F₆ := squareHolonomy e U (x + e μ) ν κ
  have hF : F₁ = ((b * F₂ * b⁻¹) * F₃ * (c * F₄⁻¹ * c⁻¹) * F₅⁻¹ * (a * F₆⁻¹ * a⁻¹))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← h]
    group
  have h1 := CStarRing.norm_coe_unitary_mul_mul_sub_one_le (b * F₂ * b⁻¹ * F₃ * (c * F₄⁻¹ * c⁻¹))
    F₅⁻¹ (a * F₆⁻¹ * a⁻¹)
  have h2 := CStarRing.norm_coe_unitary_mul_mul_sub_one_le (b * F₂ * b⁻¹) F₃ (c * F₄⁻¹ * c⁻¹)
  rw [hconj, CStarRing.norm_coe_unitary_inv_sub_one, CStarRing.norm_coe_unitary_inv_sub_one] at h1
  rw [hconj, hconj, CStarRing.norm_coe_unitary_inv_sub_one] at h2
  rw [hF, CStarRing.norm_coe_unitary_inv_sub_one]
  linarith

end LatticeGauge
