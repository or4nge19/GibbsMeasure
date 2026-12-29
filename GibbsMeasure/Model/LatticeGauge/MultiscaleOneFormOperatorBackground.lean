/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormGreenBackground
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColour

/-!
# The `1`-form operator at a background: the Hodge Laplacian and a mass part

**Against the print's setting, first.** The print's operator (T. Bałaban, CMP 99 (1985), 389,
(3.122), p. 420, `G⁻¹ = Δ_π + D R D* + Q* a Q`) is on a domain `Ω₀` with Dirichlet conditions on
`Ω₀ᶜ` (p. 417); here the domain is the torus. The block bound below is at the covariant model of
the averages, ANOTHER OBJECT than the print's (3.15), (3.19); the part `E` is a binder and its
block Schur bound is a premise.

On the torus `(ℤ/n)^ι` with a multiscale geometry and a unitary field `U`, the matrix of the
operator of the `1`-forms (`multiscaleOneFormOperator univ L k Ω U Q' Q a` before its compression
to `BondOn univ κ`) is `½ C(U)ᴴ C(U) + X R Xᴴ + Qᴴ W Q`, `X` the covariant differences on the
gauge functions of the torus and `R` the Landau projection of the averaging `Q'`. Since
`X Xᴴ = D(U) D(U)ᴴ`, it is the Hodge Laplacian `Δ₁(U) = ½ C(U)ᴴ C(U) + D(U) D(U)ᴴ` plus the mass
part `Qᴴ W Q - X (1 - R) Xᴴ`; the print adds to it the part `Δ'(U) - Δ'_π(U)` of (3.10) and
(3.120), which here is a matrix `E` taken as a binder.

* `submatrix_oneFormLaplacian_add_oneFormMass_eq`: the identity
  `(Δ₁(U) + M).submatrix val val = multiscaleOneFormOperator univ L k Ω U Q' Q a +
  E.submatrix val val`,
  `M = Qᴴ W Q - X (1 - R) Xᴴ + E`, at every field, averaging, matrix of line sums and coupling:
  the statements on `Δ₁(U) + M` of `MultiscaleOneFormConjugationBackground` and
  `MultiscaleOneFormGreenBackground` are statements on `multiscaleOneFormOperator univ`.
* `exists_blockSchurNorm_scale_oneFormMass_le`: at the covariant model of the averages
  (`layerCellSumMatrix`, `levelLineSumMatrix` at `U`) and the backgrounds whose plaquettes in the
  cells are small, `𝒩_ν(S M S) ≤ m₀ + p₀ + e₀` whenever `𝒩_ν(S E S) ≤ e₀`, with the line mass
  bound `m₀` of `blockSchurNorm_scale_lineMass_scale_le` and the projection bound `p₀` of
  `exists_blockSchurNorm_landauProjection_le`, uniformly in the volume, the depth and the domains.
* `blockSchurNorm_scale_oneFormMass_le_of_le`: the same bound at one geometry for every averaging
  `Q'`, from the bound `p₀` of its projection term (the frame form:
  `IsUniformAveragingFrame.exists_blockSchurNorm_scale_oneFormMass_le`).
* `blockSchurNorm_scale_oneFormMass_le_of_lineMass_le`: the same at one geometry for EVERY matrix
  `Q` of `1`-form averages, from a bound `m_Q` of its line mass `𝒩_ν(S Qᴴ W Q S)` (the covariant
  line sums are the instance `blockSchurNorm_scale_oneFormMass_le_of_le`).
* `inv_mul_sum_le_re_oneFormLaplacian_add_of_le` (REDUCTION, premise first the lower bound
  `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, (G⁻¹ + E) v⟩` of the operator of record on `BondOn univ κ`): the lower
  bound `K₃⁻¹ ∑ ‖w‖² / ℓ² ≤ Re ⟨w, (Δ₁(U) + M) w⟩` on all bonds.
* `norm_plaquetteHolonomy_adjointColour_comp_sub_one_le`: the plaquette bound of `U₀` with values
  in a C*-algebra gives that of the colour field `Ad ∘ U₀`, with the factor
  `4 ∑ ‖τ‖ ‖b_i‖ ‖b_j‖` of the trace and the basis (not `2`).
* `isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le` (REDUCTION, the same
  premise first): at one geometry the operator of record is invertible and the blocks of its
  scaled inverse are at most `2 K₃ e^{2 d t} e^{-t D}`.
* `exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le` (REDUCTION,
  the same premise first, at each geometry): the same at the covariant model of the averages, the
  constants of the block bound of the mass part chosen before `ν, ϱ, K₃, e₀, t` and the geometry.
* `isUnit_and_blockNorm_scale_inv_mul_inv_submatrix_multiscaleOneFormOperator_add_le` (REDUCTION,
  the same premise first): the same for the compression of the operator of record to `BondOn S κ`,
  every set `S` of sites, through `blockNorm_scale_inv_mul_scale_inv_le_bondOn`,
  `norm_star_dotProduct_inv_oneFormLaplacian_add_le_bondOn` and
  `isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le_bondOn` (the statements at the
  torus with `BondOn univ κ` replaced by `BondOn S κ`).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, Sect. D, pp. 417–422.
-/

@[expose] public section

open Finset Matrix
open scoped NNReal Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

section Identity

variable [DecidableEq ι] {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The `1`-form operator on the torus at a background is the Hodge Laplacian plus a mass part**
(AGAINST THE PRINT, FIRST: the print's operator `G⁻¹ = Δ_π + D R D* + Q* a Q`, T. Bałaban, CMP 99
(1985), 389, (3.122), p. 420, is on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`, p. 417;
here the torus, and the part `Δ'(U) - Δ'_π(U)` of (3.10), (3.120) is the binder `E`): for every
unitary field `U`, averaging `Q'`, matrix of line sums `Q`, coupling `a` and matrix `E`,
`(Δ₁(U) + M).submatrix val val = multiscaleOneFormOperator univ L k Ω U Q' Q a +
E.submatrix val val`
with `Δ₁(U) = ½ C(U)ᴴ C(U) + D(U) D(U)ᴴ`, `M = Qᴴ W Q - X (1 - R) Xᴴ + E`, `X` the differences on
the gauge functions of the torus and `R` the Landau projection of `Q'`, since
`X Xᴴ = D(U) D(U)ᴴ` (`submatrix_val_univ_mul_conjTranspose`). A matrix `E_B` on `BondOn univ κ`
is `E.submatrix val val` for `E = E_B.submatrix e e`, `e b = ⟨b, _⟩` (every bond meets the
torus). -/
theorem submatrix_oneFormLaplacian_add_oneFormMass_eq
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (a : ℝ)
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) :
    Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
        torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
        (Qᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) * Q -
          (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
            ((torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ + E))
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) =
    multiscaleOneFormOperator univ L k Ω U Q' Q a + E.submatrix Subtype.val Subtype.val := by
  have h1 : (torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
          (ι → ZMod n) × κ) * multiscaleLandauProjection univ L k Ω U Q' a *
      ((torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
          (ι → ZMod n) × κ))ᴴ =
      torusDiffMatrix U * (torusDiffMatrix U)ᴴ -
        (torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) * (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
        ((torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ))ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, submatrix_val_univ_mul_conjTranspose]
    abel
  rw [multiscaleOneFormOperator, h1]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply]
  exact (fun a b w y e ↦ by ring : ∀ a b w y e : ℂ, a + b + (w - y + e) = a + (b - y) + w + e)
    _ _ _ _ _

end Identity

section Mass

variable [DecidableEq ι] [LinearOrder ι]

omit [LinearOrder ι] in
/-- **The block Schur norm of the mass part from the bounds of its three parts, every matrix of
`1`-form averages** (the form of `blockSchurNorm_scale_oneFormMass_le_of_le` generic in the
matrix `Q` of the averages of the `1`-forms; its instance at the covariant line sums is that
theorem, with the line mass bound `blockSchurNorm_scale_lineMass_scale_le`): at one multiscale
geometry, for every unitary field `U`, every averaging `Q'` of the cells, every `Q` and every `E`,
if `𝒩_ν(S Qᴴ W Q S) ≤ m_Q`, the projection term `S X (1 - R) Xᴴ S` (`R` the Landau projection of
`Q'`) has `𝒩_ν ≤ p₀` and `𝒩_ν(S E S) ≤ e₀`, then the mass part `M = Qᴴ W Q - X (1 - R) Xᴴ + E` has
`𝒩_ν(S M S) ≤ m_Q + p₀ + e₀`, `S` the scale of the base site (the triangle inequality of the block
Schur norm, `l2_blockSchurNorm_add_le`, `l2_blockSchurNorm_sub_le`). -/
theorem blockSchurNorm_scale_oneFormMass_le_of_lineMass_le {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (a : ℝ) {ν mQ p₀ e₀ : ℝ}
    (hQ : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ mQ)
    (hP : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ) *
          (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
          ((torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ))ᴴ *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ p₀)
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hE : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀) :
    (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q -
            (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
            ((torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ + E) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      mQ + p₀ + e₀ := by
  have key : ∀ (w : (ι → ZMod n) → (ι → ZMod n) → ℝ≥0)
      (p : ((ι → ZMod n) × ι) × κ → ι → ZMod n)
      (Sd A F : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
      (X : Matrix (((ι → ZMod n) × ι) × κ)
        {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
      (Z : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
        {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ),
      blockSchurNorm w p p (Sd * (A - X * Z * Xᴴ + F) * Sd) ≤
        blockSchurNorm w p p (Sd * A * Sd) + blockSchurNorm w p p (Sd * X * Z * Xᴴ * Sd) +
          blockSchurNorm w p p (Sd * F * Sd) := by
    intro w p Sd A F X Z
    have e : Sd * (A - X * Z * Xᴴ + F) * Sd =
        Sd * A * Sd - Sd * X * Z * Xᴴ * Sd + Sd * F * Sd := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc]
    rw [e]
    exact (l2_blockSchurNorm_add_le p p _ _).trans
      (add_le_add (l2_blockSchurNorm_sub_le p p _ _) le_rfl)
  refine (NNReal.coe_le_coe.2 (key _ _ _ _ _ _ _)).trans ?_
  rw [NNReal.coe_add, NNReal.coe_add]
  exact add_le_add (add_le_add hQ hP) hE

omit [LinearOrder ι] in
/-- **The block Schur norm of the mass part from the bound of the projection term, every averaging**
(AGAINST THE PRINT'S SETTING, FIRST: the print's operator is on a domain `Ω₀` with Dirichlet
conditions on `Ω₀ᶜ`, T. Bałaban, CMP 99 (1985), 389, p. 417, here the torus; the `1`-form averages
are the covariant line sums `levelLineSumMatrix` at `U`, ANOTHER OBJECT than the print's (3.15); the
part `E` is a binder whose block Schur bound `𝒩_ν(S E S) ≤ e₀` is a PREMISE; NO PRINTED
COUNTERPART: the print bounds the perturbation `Δ'_π` in (3.131), p. 422): at one multiscale
geometry separated by `ϱ ≥ 4 d L`, for every unitary field `U`, every averaging `Q'` of the cells
and every `E`, if the projection term `S X (1 - R) Xᴴ S` (`R` the Landau projection of `Q'`) has
`𝒩_ν ≤ p₀` and `𝒩_ν(S E S) ≤ e₀`, then the mass part `M = Qᴴ W Q - X (1 - R) Xᴴ + E` has
`𝒩_ν(S M S) ≤ m₀ + p₀ + e₀`, `m₀ = a y₀²` the line mass bound of
`blockSchurNorm_scale_lineMass_scale_le`, `S` the scale of the base site. -/
theorem blockSchurNorm_scale_oneFormMass_le_of_le {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱL : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {a : ℝ} (ha : 0 ≤ a) {ν p₀ e₀ : ℝ}
    (hν : 0 ≤ ν)
    (hP : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ) *
          (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
          ((torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ))ᴴ *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ p₀)
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hE : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀) :
    (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω U)ᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
              levelLineSumMatrix univ o L k Ω U -
            (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
            ((torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ + E) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 + p₀ + e₀ := by
  have hM := blockSchurNorm_scale_lineMass_scale_le o hgeom hϱL hsep U ha hν (S := univ)
  exact blockSchurNorm_scale_oneFormMass_le_of_lineMass_le U Q' _ a (by convert hM) hP E hE

variable (ι κ) in
/-- **The block Schur norm of the mass part of the `1`-form operator at a background, covariant
model** (AGAINST THE PRINT'S SETTING, FIRST: the print's operator is on a domain `Ω₀` with
Dirichlet conditions on `Ω₀ᶜ`, T. Bałaban, CMP 99 (1985), 389, p. 417, here the torus; the
averages are the covariant model `layerCellSumMatrix`, `levelLineSumMatrix` at `U`, ANOTHER
OBJECT than the print's (3.15), (3.19); the background enters through the plaquettes of the cells
only; the part `E` is a binder whose block Schur bound `𝒩_ν(S E S) ≤ e₀` is a PREMISE. NO
PRINTED COUNTERPART: the print bounds the perturbation `Δ'_π` in (3.131), p. 422, and does not
split its operator this way): with the constants `c_g, c_K, λ, λ_K, ϱ₀` of
`exists_blockSchurNorm_landauProjection_le`, chosen before the volume, the depth and the domains,
for every `ν, ϱ` as there with `4 d L ≤ ϱ`, every multiscale geometry separated by `ϱ` and every
field whose plaquettes in the cell of a corner `c` are at most `ε₀ ℓ(c)⁻²`, the mass part
`M = Qᴴ W Q - X (1 - R) Xᴴ + E` (`Q` the line sums of the bonds of the levels at `U`, `R` the
Landau projection of the axial cell sums at `U` and the coupling `a`) has
`𝒩_ν(S M S) ≤ m₀ + p₀ + e₀`, `m₀ = a y₀²` (`blockSchurNorm_scale_lineMass_scale_le`) and
`p₀ = (c_g L κ_ν)² c_K κ_ν`, `S` the scale of the base site. -/
theorem exists_blockSchurNorm_scale_oneFormMass_le [Nonempty ι] [Nonempty κ] {L : ℕ}
    (hL : 1 ≤ L) {a ε₀ : ℝ} (ha : 0 < a) (hε₀ : 0 ≤ ε₀)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * ε₀ ^ 2 < min (2 / (Fintype.card ι : ℝ)) a) :
    ∃ c_g c_K lam lamK ϱ₀ : ℝ, 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox c (L ^ layer k Ω c) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          ε₀ / layerScale L k Ω c ^ 2) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
    ∀ (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) (e₀ : ℝ),
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
        e₀ →
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
            ((levelLineSumMatrix univ o L k Ω U)ᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
                levelLineSumMatrix univ o L k Ω U -
              (torusDiffMatrix U).submatrix id
                (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                  (ι → ZMod n) × κ) *
              (1 - multiscaleLandauProjection univ L k Ω U (layerCellSumMatrix o L k Ω U) a) *
              ((torusDiffMatrix U).submatrix id
                (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                  (ι → ZMod n) × κ))ᴴ + E) *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
        a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
          (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
            (c_K * layerSumConst (Fintype.card ι) L ν) + e₀ := by
  obtain ⟨c_g, c₀, c_K, lam, lamK, ϱ₀, hcg, -, hcK, hlam, hlamK, hϱ₀, HP⟩ :=
    exists_blockSchurNorm_landauProjection_le ι κ hL ha hε₀ hsmall
  refine ⟨c_g, c_K, lam, lamK, ϱ₀, hcg, hcK, hlam, hlamK, hϱ₀,
    fun ν ϱ hν hνl hνK hϱ hθ hcount hϱL n _ k Ω U o hgeom ho ho' hU hsep E e₀ hE ↦ ?_⟩
  have hP := (HP ν ϱ hν hνl hνK hϱ hθ hcount n k Ω U o hgeom ho ho' hU hsep univ
    (fun _ _ ↦ mem_univ _)).1
  exact blockSchurNorm_scale_oneFormMass_le_of_le o hgeom hϱL hsep U _ ha.le hν.le
    (by convert hP) E hE

end Mass

section Bridge

variable [DecidableEq ι] {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The lower bound of the operator of record gives the lower bound of `Δ₁(U) + M` on all
bonds** (REDUCTION; the premise named first is the lower bound
`∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, (G⁻¹ + E) v⟩` on `BondOn univ κ` of the operator of record
`G⁻¹ + E = multiscaleOneFormOperator univ L k Ω U Q' Q a + E.submatrix val val`; AGAINST THE
PRINT, FIRST: the print's operator is on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`,
T. Bałaban, CMP 99 (1985), 389, p. 417, here the torus): for every matrix `M` with
`(Δ₁(U) + M).submatrix val val = G⁻¹ + E` (the mass part of
`submatrix_oneFormLaplacian_add_oneFormMass_eq`), every `1`-form `w` on the bonds of the torus has
`K₃⁻¹ ∑ ‖w b‖² / ℓ(b)² ≤ Re ⟨w, (Δ₁(U) + M) w⟩`, the lower bound of
`isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le` with `γ = K₃⁻¹` (every bond meets
the torus, so `Subtype.val` is a bijection onto the bonds). -/
theorem inv_mul_sum_le_re_oneFormLaplacian_add_of_le
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    {Q : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ} {a : ℝ}
    {E M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {K₃ : ℝ}
    (h3 : ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        K₃ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val) *ᵥ v)))
    (hK₃ : 0 < K₃)
    (hId : Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
        torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) =
      multiscaleOneFormOperator univ L k Ω U Q' Q a + E.submatrix Subtype.val Subtype.val)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    K₃⁻¹ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
      RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
        M) *ᵥ w)) := by
  have hbij : Function.Bijective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    ⟨Subtype.val_injective, fun b ↦ ⟨⟨b, Or.inl (mem_univ _)⟩, rfl⟩⟩
  have h := h3 (fun i ↦ w i.1)
  rw [← hId, star_dotProduct_submatrix_mulVec Subtype.val_injective,
    extend_val_bondOn_univ w] at h
  have hN : ∑ i : BondOn (univ : Finset (ι → ZMod n)) κ,
      (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖w i.1‖ ^ 2 =
      ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 :=
    Fintype.sum_bijective _ hbij _ _ fun _ ↦ (div_eq_inv_mul _ _).symm
  rw [inv_mul_le_iff₀ hK₃, ← hN]
  exact h

end Bridge

section Background

variable [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

omit [NeZero n] in
/-- **The plaquette bound of the colour field `Ad ∘ U₀` from that of `U₀`** (AGAINST THE SHARP
CONSTANT, FIRST: the factor is `c_b = 4 ∑_{i, j} ‖τ‖ ‖b_i‖ ‖b_j‖` of
`selfAdjoint.norm_adjointColour_sub_one_le_mul_norm`, a constant of the trace and the basis, NOT
the `2` of `‖Ad g - 1‖ ≤ 2 ‖g - 1‖`): if every plaquette of a field `U₀` with values in the
unitaries of a C*-algebra `A` has `‖U₀(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²` at its base site, then the colour
field `selfAdjoint.adjointColour b τ hτ hb ∘ U₀` has `‖(Ad ∘ U₀)(∂p) - 1‖ ≤ c_b ε₁ ℓ(p)⁻²`: its
holonomies are the images of those of `U₀` under the monoid homomorphism `Ad`. -/
theorem norm_plaquetteHolonomy_adjointColour_comp_sub_one_le {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    {U₀ : LatticeLink (ι → ZMod n) ι → unitary A} {ε₁ : ℝ}
    (hU₀ : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U₀ p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2)
    (p : LatticePlaquette (ι → ZMod n) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (selfAdjoint.adjointColour b τ hτ hb ∘ U₀) p :
        unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
      (4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * ε₁ / layerScale L k Ω p.site ^ 2 := by
  have hmap : plaquetteHolonomy (Pi.single · 1) (selfAdjoint.adjointColour b τ hτ hb ∘ U₀) p =
      selfAdjoint.adjointColour b τ hτ hb (plaquetteHolonomy (Pi.single · 1) U₀ p) := by
    simp [plaquetteHolonomy, squareHolonomy]
  rw [hmap, mul_div_assoc]
  exact (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb _).trans
    (mul_le_mul_of_nonneg_left (hU₀ p) (by positivity))

/-- **Statement 4 at one geometry on the operator of record** (REDUCTION; the premise named first
is the lower bound `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, (G⁻¹ + E) v⟩` on `BondOn univ κ` of the operator of
record `G⁻¹ + E = multiscaleOneFormOperator univ L k Ω U Q' Q a + E.submatrix val val`; AGAINST
THE PRINT, FIRST: the print's operator is on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`,
T. Bałaban, CMP 99 (1985), 389, p. 417, here the torus; the second premise is the block Schur
bound `𝒩_ν(S M S) ≤ m₀` of a matrix `M` with `(Δ₁(U) + M).submatrix val val = G⁻¹ + E`, the
mass part of `submatrix_oneFormLaplacian_add_oneFormMass_eq`; NO PRINTED COUNTERPART: toward
Theorem 3.12, p. 423, (3.133), p. 422): with the plaquette bound `κ₀` at the base sites, layers
jumping by
at most one and the budget `2 d e t² + 4 d L² κ₀ t + t c_ν m₀ ≤ K₃⁻¹ / 4`, the operator
`G⁻¹ + E` is invertible and the blocks of `S⁻¹ (G⁻¹ + E)⁻¹ S⁻¹` between the cells of the
corners `y`, `z` are at most `2 K₃ e^{2 d t} e^{-t D(y, z)}`, `D` the layer distance
(`isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le` at `γ = K₃⁻¹`). -/
theorem isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    {Q : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ} {a : ℝ}
    {E M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {K₃ : ℝ}
    (h3 : ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        K₃ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val) *ᵥ v)))
    (hK₃ : 0 < K₃)
    (hId : Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
        torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) =
      multiscaleOneFormOperator univ L k Ω U Q' Q a + E.submatrix Subtype.val Subtype.val)
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (htν : t ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤
          K₃⁻¹ / 4) :
    IsUnit (multiscaleOneFormOperator univ L k Ω U Q' Q a +
      E.submatrix Subtype.val Subtype.val) ∧
    ∀ y z : ι → ZMod n, layerCorner L k Ω z = z →
      blockNorm (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
        (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
          (multiscaleOneFormOperator univ L k Ω U Q' Q a +
            E.submatrix Subtype.val Subtype.val)⁻¹ *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
        2 * K₃ * Real.exp (2 * Fintype.card ι * t) *
          Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y z)) := by
  have h := isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le
    (inv_mul_sum_le_re_oneFormLaplacian_add_of_le h3 hK₃ hId) (inv_pos.2 hK₃) hgeom hadj hκ₀ hU
    hν hM ht ht1 htν hbud
  rw [hId, div_inv_eq_mul] at h
  exact h

end Background

section Class

variable [LinearOrder ι]

variable (ι κ) in
/-- **Statement 4 on the operator of record at the covariant model of the averages, uniformly**
(REDUCTION; the premise named first is the lower bound `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, (G⁻¹ + E) v⟩` on
`BondOn univ κ` of the operator of record at each geometry; AGAINST THE PRINT, FIRST: the print's
operator is on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`, T. Bałaban, CMP 99 (1985), 389,
p. 417, here the torus; the averages are the covariant model `layerCellSumMatrix`,
`levelLineSumMatrix` at `U`, ANOTHER OBJECT than the print's (3.15), (3.19); the part `E` is a
binder whose block Schur bound `𝒩_ν(S E S) ≤ e₀` is a premise; NO PRINTED COUNTERPART: toward
Theorem 3.12, p. 423, (3.133), p. 422): the constants `c_g, c_K, λ, λ_K, ϱ₀` of
`exists_blockSchurNorm_scale_oneFormMass_le` at `ε₀ = κ₀` are chosen from `d`, `κ`, `L`, `a` and
`κ₀`, before `ν, ϱ`, the constants `K₃, e₀, t`, the volume, the depth, the domains, the field and
`E`; then for every field whose plaquettes have `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` at their base sites,
every `E` with `𝒩_ν(S E S) ≤ e₀` and the lower bound with `K₃`, under the budget
`2 d e t² + 4 d L² κ₀ t + t c_ν (m₀ + p₀ + e₀) ≤ K₃⁻¹ / 4`, the operator is invertible and the
blocks of `S⁻¹ (G⁻¹ + E)⁻¹ S⁻¹` between the cells of the corners `y`, `z` are at most
`2 K₃ e^{2 d t} e^{-t D(y, z)}`. The plaquettes of a cell are bounded through their base sites,
which lie in the cell (`layerCorner_cornerBoxSite`, `layerScale_layerCorner`). -/
theorem exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le
    [Nonempty ι] [Nonempty κ] {L : ℕ} (hL : 1 ≤ L) {a κ₀ : ℝ} (ha : 0 < a) (hκ₀ : 0 ≤ κ₀)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * κ₀ ^ 2 < min (2 / (Fintype.card ι : ℝ)) a) :
    ∃ c_g c_K lam lamK ϱ₀ : ℝ, 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ K₃ e₀ t : ℝ, 0 < K₃ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
    ∀ E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
        e₀ →
      (∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U
            (layerCellSumMatrix o L k Ω U) (levelLineSumMatrix univ o L k Ω U) a +
            E.submatrix Subtype.val Subtype.val) *ᵥ v))) →
      IsUnit (multiscaleOneFormOperator univ L k Ω U (layerCellSumMatrix o L k Ω U)
        (levelLineSumMatrix univ o L k Ω U) a + E.submatrix Subtype.val Subtype.val) ∧
      ∀ y z : ι → ZMod n, layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
          (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            (multiscaleOneFormOperator univ L k Ω U (layerCellSumMatrix o L k Ω U)
              (levelLineSumMatrix univ o L k Ω U) a + E.submatrix Subtype.val Subtype.val)⁻¹ *
            diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * K₃ * Real.exp (2 * Fintype.card ι * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y z)) := by
  obtain ⟨c_g, c_K, lam, lamK, ϱ₀, hcg, hcK, hlam, hlamK, hϱ₀, H⟩ :=
    exists_blockSchurNorm_scale_oneFormMass_le ι κ hL ha hκ₀ hsmall
  refine ⟨c_g, c_K, lam, lamK, ϱ₀, hcg, hcK, hlam, hlamK, hϱ₀, fun ν ϱ hν hνl hνK hϱ hθ hcount
    hϱL K₃ e₀ t hK₃ ht ht1 htν hbud n _ k Ω U o hgeom ho ho' hU hsep E hE h3 ↦ ?_⟩
  have hcell : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω c ^ 2 := by
    intro c hc p hp
    obtain ⟨j, hj, -, -⟩ := hp
    have h1 : layerCorner L k Ω p.site = c := by
      rw [← hj]
      exact layerCorner_cornerBoxSite hgeom.one_le hgeom.pow_dvd hgeom.nested hgeom.block hc j
    have h2 := layerScale_layerCorner hgeom p.site
    rw [h1] at h2
    rw [h2]
    exact hU p
  exact isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le h3 hK₃
    (submatrix_oneFormLaplacian_add_oneFormMass_eq U _ _ a E) hgeom
    (layer_add_single_le hgeom hsep (hϱ₀.trans_le hϱ).le) hκ₀ hU hν
    (H ν ϱ hν hνl hνK hϱ hθ hcount hϱL n k Ω U o hgeom ho ho' hcell hsep E e₀ hE) ht ht1 htν hbud

end Class

section DomainBlock

variable [DecidableEq ι] {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The block bound of `A = ℓ⁻¹ G ℓ⁻¹` on the bonds of a domain from the first estimate**: the
statement of `blockNorm_scale_inv_mul_scale_inv_le` with the bonds of the torus replaced by
`BondOn S κ`, the links with an end point in a set `S` of sites, by the same proof: if `G` on
`BondOn S κ` satisfies the first estimate at rate `t` with constant `C`, the blocks of
`A = ℓ⁻¹ G ℓ⁻¹` between the cells of the corners `y`, `z` (the bonds grouped by the cells of their
base sites) are at most `C e^{2 d t} e^{-t D(y, z)}`. -/
theorem blockNorm_scale_inv_mul_scale_inv_le_bondOn {S : Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {C t : ℝ}
    (hC : 0 ≤ C) (ht : 0 ≤ t)
    {G : Matrix (BondOn S κ) (BondOn S κ) ℂ}
    (hG : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn S κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ (G *ᵥ f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    {y z : ι → ZMod n} (hz : layerCorner L k Ω z = z) :
    blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn S κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * G *
        diagonal (fun i : BondOn S κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
      C * Real.exp (2 * Fintype.card ι * t) *
        Real.exp (-(t * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  refine l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le (by positivity) fun g f hg hf ↦ ?_
  set F := univ.filter fun w ↦ layerCorner L k Ω w = z
  have hF : F.Nonempty := ⟨z, mem_filter.2 ⟨mem_univ _, hz⟩⟩
  have key := star_dotProduct_diagonal_mul_mul_diagonal_mulVec G
    (fun i : BondOn S κ ↦ (layerScale L k Ω i.1.1.1)⁻¹) g f
  simp only [RCLike.ofReal_eq_complex_ofReal] at key
  set s : BondOn S κ → ℂ :=
    fun i ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ) with hsdef
  have hn (u : BondOn S κ → ℂ) :
      ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖s i * u i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 :=
    sum_congr rfl fun i _ ↦ by
      rw [hsdef, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hℓ _).le),
        mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (hℓ _).ne', one_pow, one_mul]
  have hf' : ∀ i, s i * f i ≠ 0 → i.1.1.1 ∈ F := fun i hi ↦
    mem_filter.2 ⟨mem_univ _, hf i (right_ne_zero_of_mul hi)⟩
  have hg' : ∀ i, s i * g i ≠ 0 →
      t * (layerDist 𝕋 (L : ℝ) k Ω y z - 2 * Fintype.card ι) ≤
        t * infLayerDist L k Ω F hF i.1.1.1 := fun i hi ↦
    mul_le_mul_of_nonneg_left (sub_two_mul_le_infLayerDist hgeom (hg i (right_ne_zero_of_mul hi))
      hF) ht
  rw [key]
  refine (hG F hF _ _ _ hf' hg').trans (le_of_eq ?_)
  rw [hn, hn, show -(t * (layerDist 𝕋 (L : ℝ) k Ω y z - 2 * Fintype.card ι)) =
    2 * Fintype.card ι * t + -(t * layerDist 𝕋 (L : ℝ) k Ω y z) by ring, Real.exp_add]
  ring

end DomainBlock

section Domain

variable [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **Weighted decay of the inverse of the `1`-form operator at a background, compressed to the
bonds of a domain** (REDUCTION; the premise named first is the lower bound
`γ ‖ℓ⁻¹ w‖² ≤ Re ⟨w, T w⟩` of `T = Δ₁(U) + M` on all bonds of the torus; AGAINST THE PRINT,
FIRST: the operator is the compression of `T` to `BondOn S κ`, not `multiscaleOneFormOperator S`
(whose Landau projection is that of the gauge functions on `S`), and the print's operator on a
proper first domain, T. Bałaban, CMP 99 (1985), 389, p. 417, is not identified with it here; NO
PRINTED COUNTERPART: toward Theorem 3.12, p. 423, (3.133), p. 422): the statement and the proof of
`norm_star_dotProduct_inv_oneFormLaplacian_add_le` with `BondOn univ κ` replaced by `BondOn S κ`,
the lower bound restricting to every set of bonds. -/
theorem norm_star_dotProduct_inv_oneFormLaplacian_add_le_bondOn
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {γ : ℝ}
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)))
    (hγ : 0 < γ) (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (htν : t ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ γ / 4)
    {S F : Finset (ι → ZMod n)} (hF : F.Nonempty) {D₀ : ℝ}
    {f g : BondOn S κ → ℂ} (hf : ∀ i, f i ≠ 0 → i.1.1.1 ∈ F)
    (hg : ∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) :
    ‖star g ⬝ᵥ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        f)‖ ≤
      2 / γ * Real.exp (-D₀) * (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
        √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)) := by
  have hL : 0 < L := hgeom.one_le
  have hconj : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)) - 1 / 4 * ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 ≤
      RCLike.re (star w ⬝ᵥ ((diagonal (fun x : ((ι → ZMod n) × ι) × κ ↦
          (Real.exp (t * infLayerDist L k Ω F hF x.1.1) : ℂ)) *
        (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M) *
        diagonal (fun x : ((ι → ZMod n) × ι) × κ ↦
          (Real.exp (-(t * infLayerDist L k Ω F hF x.1.1)) : ℂ))) *ᵥ w)) := by
    intro w
    have h := abs_re_dotProduct_exp_conj_oneFormLaplacian_add_sub_le hgeom hadj hκ₀ hU M hν hM
      ht ht1 htν (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF) w
    have hN : 0 ≤ ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 :=
      sum_nonneg fun b _ ↦ by positivity
    have e : 1 / 4 * ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 =
        γ / 4 * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun x _ ↦ by ring
    rw [e]
    linarith [(abs_le.1 h).1, mul_le_mul_of_nonneg_right hbud hN]
  exact Matrix.norm_star_dotProduct_inv_submatrix_le_of_scaled Subtype.val_injective hγ
    (σ := fun x : ((ι → ZMod n) × ι) × κ ↦ layerScale L k Ω x.1.1)
    (fun x ↦ layerScale_pos hL _)
    (fun w ↦ le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hB w))
    hconj (fun i hi ↦ by rw [infLayerDist_eq_zero hF (hf i hi), mul_zero]) hg

/-- **The `1`-form operator at a background compressed to the bonds of a domain is invertible
and its inverse decays in block norms** (REDUCTION; the premise named first is the lower bound
`γ ‖ℓ⁻¹ w‖² ≤ Re ⟨w, T w⟩` of `T = Δ₁(U) + M` on all bonds of the torus; AGAINST THE PRINT,
FIRST: the operator is the compression of `T` to `BondOn S κ`, and the print's operator on a
proper first domain, T. Bałaban, CMP 99 (1985), 389, p. 417, is not identified with it here; NO
PRINTED COUNTERPART: toward Theorem 3.12, p. 423, (3.133), p. 422): for every set `S` of sites,
under the
hypotheses of `isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le`, `T` read on
`BondOn S κ` is invertible and the blocks of `ℓ⁻¹ T⁻¹ ℓ⁻¹` between the cells of the corners `y`,
`z` are at most `(2/γ) e^{2 d t} e^{-t D(y, z)}`. -/
theorem isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le_bondOn
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {γ : ℝ}
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)))
    (hγ : 0 < γ) (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (htν : t ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ γ / 4)
    (S : Finset (ι → ZMod n)) :
    IsUnit (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)) ∧
    ∀ y z : ι → ZMod n, layerCorner L k Ω z = z →
      blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
        (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
        (diagonal (fun i : BondOn S κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
          (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
            ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
            torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
          (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
          (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *
          diagonal (fun i : BondOn S κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
        2 / γ * Real.exp (2 * Fintype.card ι * t) *
          Real.exp (-(t * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
  have hL : 0 < L := hgeom.one_le
  refine ⟨isUnit_of_sum_mul_norm_sq_le
    (Γ := fun i : BondOn S κ ↦ γ / layerScale L k Ω i.1.1.1 ^ 2)
    (fun i ↦ div_pos hγ (pow_pos (layerScale_pos hL _) 2))
    (sum_mul_norm_sq_le_re_submatrix Subtype.val_injective
      (Γ := fun x : ((ι → ZMod n) × ι) × κ ↦ γ / layerScale L k Ω x.1.1 ^ 2)
      (fun w ↦ le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hB w))),
    fun y z hz ↦ blockNorm_scale_inv_mul_scale_inv_le_bondOn hgeom (div_pos two_pos hγ).le ht
      (fun F hF D₀ f g hf hg ↦
        norm_star_dotProduct_inv_oneFormLaplacian_add_le_bondOn hB hγ hgeom hadj
        hκ₀ hU hν hM ht ht1 htν hbud hF hf hg) hz⟩

/-- **Statement 4 with a domain: the operator of record compressed to the bonds of a set of
sites** (REDUCTION; the premise named first is the lower bound
`∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, (G⁻¹ + E) v⟩` on `BondOn univ κ` of the operator of record
`G⁻¹ + E = multiscaleOneFormOperator univ L k Ω U Q' Q a + E.submatrix val val`; AGAINST THE
PRINT, FIRST: the operator is the compression of `G⁻¹ + E` to `BondOn S κ` along the inclusion
`i ↦ ⟨i.1, _⟩` into `BondOn univ κ`; the print's operator on a proper first domain, T. Bałaban,
CMP 99 (1985), 389, p. 417, is not identified with it here; the second premise is the block Schur
bound `𝒩_ν(ℓ M ℓ) ≤ m₀` of a matrix `M` with `(Δ₁(U) + M).submatrix val val = G⁻¹ + E`, the mass
part of `submatrix_oneFormLaplacian_add_oneFormMass_eq`; NO PRINTED COUNTERPART: toward
Theorem 3.12, p. 423, (3.133), p. 422): for every set `S` of sites, under the hypotheses of
`isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le`, the compression is
invertible and the blocks of its scaled inverse between the cells of the corners `y`, `z` are at
most `2 K₃ e^{2 d t} e^{-t D(y, z)}` (at `S = univ`, the statement at the torus). -/
theorem isUnit_and_blockNorm_scale_inv_mul_inv_submatrix_multiscaleOneFormOperator_add_le
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    {Q : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ} {a : ℝ}
    {E M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {K₃ : ℝ}
    (h3 : ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        K₃ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val) *ᵥ v)))
    (hK₃ : 0 < K₃)
    (hId : Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
        torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) =
      multiscaleOneFormOperator univ L k Ω U Q' Q a + E.submatrix Subtype.val Subtype.val)
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (htν : t ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤
          K₃⁻¹ / 4)
    (S : Finset (ι → ZMod n)) :
    IsUnit ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
        E.submatrix Subtype.val Subtype.val).submatrix
      (fun i : BondOn S κ ↦
        (⟨i.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod n)) κ))
      (fun i : BondOn S κ ↦
        (⟨i.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod n)) κ))) ∧
    ∀ y z : ι → ZMod n, layerCorner L k Ω z = z →
      blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
        (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
        (diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
          ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
              E.submatrix Subtype.val Subtype.val).submatrix
            (fun i : BondOn S κ ↦
              (⟨i.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod n)) κ))
            (fun i : BondOn S κ ↦
              (⟨i.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod n)) κ)))⁻¹ *
          diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
        2 * K₃ * Real.exp (2 * Fintype.card ι * t) *
          Real.exp (-(t * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
  have e : (multiscaleOneFormOperator univ L k Ω U Q' Q a +
        E.submatrix Subtype.val Subtype.val).submatrix
        (fun i : BondOn S κ ↦
          (⟨i.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod n)) κ))
        (fun i : BondOn S κ ↦
          (⟨i.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod n)) κ)) =
      Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
        torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
      (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
      (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) := by
    rw [← hId]
    rfl
  have h := isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le_bondOn
    (inv_mul_sum_le_re_oneFormLaplacian_add_of_le h3 hK₃ hId) (inv_pos.2 hK₃) hgeom hadj hκ₀ hU
    hν hM ht ht1 htν hbud S
  rw [← e, div_inv_eq_mul] at h
  exact h

end Domain

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_scale_oneFormMass_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockSchurNorm_scale_oneFormMass_le_of_le

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_scale_oneFormMass_le_of_lineMass_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockSchurNorm_scale_oneFormMass_le_of_lineMass_le
