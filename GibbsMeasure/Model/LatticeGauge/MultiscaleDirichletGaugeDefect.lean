/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeDefectPointwise
public import GibbsMeasure.Mathlib.Data.Matrix.SubmatrixMul

/-!
# The gauge defect with Dirichlet conditions has no boundary term

T. Bałaban, CMP 99 (1985), 389, p. 417: the operators of (3.109)–(3.138) live on `Ω₀` with
Dirichlet conditions, the `1`-forms of `Ω₀` being the links with an end point in `Ω₀` (CMP 96
(1984), 223, p. 224). Restricted products with the covariant differences are the restrictions of
the products, so `𝒲 = (H - Ξ) D G′ R` on `Ω₀` has no boundary term.

## References

* T. Bałaban, Comm. Math. Phys. 99 (1985), 389–434, pp. 417–419; 96 (1984), 223–250, p. 224.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **`M_S D_S = (M D)_{S, S}`** for every matrix `M` of the links (Dirichlet conditions on `Sᶜ`):
a link without an end point in `S` does not read the fields of `S`. -/
theorem submatrix_mul_torusDiffMatrix_submatrix_bondOn_eq (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) :
    M.submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) *
      (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) =
      (M * torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) :=
  Matrix.submatrix_mul_submatrix_of_injective _ _ _ Subtype.val_injective _ fun c y hc ↦ by
    have hc' : ¬(c.1.1 ∈ S ∨ c.1.1 + Pi.single c.1.2 1 ∈ S) := fun h ↦ hc ⟨c, h⟩ rfl
    obtain ⟨h₀, h₁⟩ := not_or.1 hc'
    exact torusDiffMatrix_apply_eq_zero U (fun h ↦ h₀ (h ▸ y.2)) (fun h ↦ h₁ (h ▸ y.2))

/-- `D_Sᴴ M_S = (Dᴴ M)_{S, S}` for every matrix `M` of the links. -/
theorem conjTranspose_torusDiffMatrix_submatrix_bondOn_mul_submatrix_eq (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) :
    ((torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *
      M.submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) =
      ((torusDiffMatrix U)ᴴ * M).submatrix
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) := by
  have h := congrArg conjTranspose (submatrix_mul_torusDiffMatrix_submatrix_bondOn_eq S U Mᴴ)
  simpa only [conjTranspose_mul, conjTranspose_submatrix, conjTranspose_conjTranspose] using h

section Hessian

variable {A : Type*} [CStarAlgebra A]

/-- **The entry shape of `H_S D_S`** (CMP 99 (3.116)–(3.117), on `S` with Dirichlet conditions):
the bound of `layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le` holds on `S`. -/
theorem layerScale_mul_norm_bondOn_torusHessianMatrix_mul_torusDiffMatrix_apply_le
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ε : ℝ} (hε : 0 ≤ ε) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (hJ : ∀ l : LatticeLink (ι → ZMod n) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W l‖ ≤
        ε / layerScale L k Ω l.site ^ 3)
    (S : Finset (ι → ZMod n)) (j : BondOn S κ) (y : {x : (ι → ZMod n) × κ // x.1 ∈ S}) :
    layerScale L k Ω j.1.1.1 * layerScale L k Ω y.1.1 ^ 2 *
        ‖((torusHessianMatrix b τ W).submatrix (Subtype.val : BondOn S κ → _)
            (Subtype.val : BondOn S κ → _) *
          (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix
            (Subtype.val : BondOn S κ → _)
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)) j y‖ ≤
      2 * ‖τ‖ * (∑ c, ‖(b c : A)‖) ^ 2 * (L : ℝ) ^ 2 * ε *
        ((if j.1.1.1 = y.1.1 then 1 else 0) +
          (if j.1.1.1 + Pi.single j.1.1.2 1 = y.1.1 then 1 else 0)) := by
  rw [submatrix_mul_torusDiffMatrix_submatrix_bondOn_eq, submatrix_apply]
  exact layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le b hτ hτs hb proj hproj
    hgeom hϱ hsep hε W hJ j.1 y.1

end Hessian

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.submatrix_mul_torusDiffMatrix_submatrix_bondOn_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.submatrix_mul_torusDiffMatrix_submatrix_bondOn_eq

/-- info:
'LatticeGauge.Multiscale.conjTranspose_torusDiffMatrix_submatrix_bondOn_mul_submatrix_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.conjTranspose_torusDiffMatrix_submatrix_bondOn_mul_submatrix_eq

/-- info:
'LatticeGauge.Multiscale.layerScale_mul_norm_bondOn_torusHessianMatrix_mul_torusDiffMatrix_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.layerScale_mul_norm_bondOn_torusHessianMatrix_mul_torusDiffMatrix_apply_le
