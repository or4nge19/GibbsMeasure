/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovarianceBackground

/-!
# The normalised line covariance on a domain: decay of its inverse

The form on a set `S` of sites of `blockNorm_inv_lineCovariance_multiscaleOneFormOperator_add_le`:
the operator of the `1`-forms of `S` with Dirichlet conditions on `Sᶜ` (T. Bałaban, CMP 99 (1985),
389, (3.122), p. 420, on the domain `Ω₀`, p. 417), the rows on the bonds of the levels meeting
`S`, and a right inverse of the rows on the links of `S`.

* `blockNorm_inv_lineCovariance_multiscaleOneFormOperator_on_add_le` (REDUCTION; the premises
  named first are the weighted lower bound of `G_S⁻¹ + E` and the block Schur bound of its scaled
  inverse): the blocks of `Ĉ⁻¹`, `Ĉ = W^{1/2} Q (G_S⁻¹ + E)⁻¹ Q* W^{1/2}`, between two bonds of
  `S` decay exponentially in the layer distance of their anchors.
-/

@[expose] public section

open Finset Matrix
open scoped NNReal Matrix.Norms.L2Operator ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

attribute [local instance] instDecidableEqLevelBondRows

section Reduction

variable {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The inverse of the normalised line covariance of a domain**: with `G_S⁻¹` the operator of
the `1`-forms of `S` and `E` a Hermitian part compressed to the links of `S`, under the weighted
lower bound `h3` of `G_S⁻¹ + E`, the block Schur bound `hA` of `ℓ⁻¹ (G_S⁻¹ + E)⁻¹ ℓ⁻¹`, a right
inverse `T` of the rows `Q` on the links of `S` with the bound `hE` of its energy and the block
Schur bound `hY` of `W^{1/2} Q ℓ`, the blocks of `Ĉ⁻¹`,
`Ĉ = W^{1/2} Q (G_S⁻¹ + E)⁻¹ Q* W^{1/2}`, between the bonds `c₁`, `c₂` of `S` are at most
`2 c e^{-t D(r(c₁), r(c₂))}`, `t = min (ν / 2) (e ν / (4 c y₀² a₀))`, `r` the anchor of a bond
(REDUCTION of the (3.132) bound of T. Bałaban, CMP 99 (1985), 389, p. 422, on `Ω₀ = S`, to `h3`,
`hA`, `hT`, `hE` and `hY`; for rows in `IsLevelBondRowsOn S`, `T` and its energy at `E = 0` are
`IsLevelBondRowsOn.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le`). -/
theorem blockNorm_inv_lineCovariance_multiscaleOneFormOperator_on_add_le
    {S : Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    {Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ} {a : ℝ}
    {E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {C : ℝ}
    (h3 : ∀ v : BondOn S κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        C * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator S L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val) *ᵥ v)))
    {ν a₀ : ℝ}
    (hA : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn S κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
        (multiscaleOneFormOperator S L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val)⁻¹ *
        diagonal (fun i : BondOn S κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹)) : ℝ) ≤ a₀)
    (hgeom : IsMultiscaleGeometry L k Ω) (hC : 0 < C) (ha : 0 ≤ a) (hEh : E.IsHermitian)
    {T : Matrix (BondOn S κ) (LevelBond S L k Ω × κ) ℂ}
    (hT : Q.submatrix id (Subtype.val : BondOn S κ → _) * T = 1)
    {c : ℝ} (hc : 0 < c)
    (hE : ∀ y : LevelBond S L k Ω × κ → ℂ,
      RCLike.re (star (T *ᵥ y) ⬝ᵥ ((multiscaleOneFormOperator S L k Ω U Q' Q a +
        E.submatrix Subtype.val Subtype.val) *ᵥ (T *ᵥ y))) ≤
        c * ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖y r‖ ^ 2)
    (hν : 0 < ν) {y₀ : ℝ}
    (hY : (blockSchurNorm (expWeight ν fun u v : (ι → ZMod n) ⊕ LevelBond S L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond S L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond S L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond S L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (fun i : BondOn S κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        Q.submatrix id (Subtype.val : BondOn S κ → _) *
        diagonal (fun i : BondOn S κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ))) : ℝ) ≤ y₀)
    (c₁ c₂ : LevelBond S L k Ω) :
    blockNorm Prod.fst Prod.fst
      (diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        (Q.submatrix id (Subtype.val : BondOn S κ → _) *
          (multiscaleOneFormOperator S L k Ω U Q' Q a +
            E.submatrix Subtype.val Subtype.val)⁻¹ *
          (Q.submatrix id (Subtype.val : BondOn S κ → _))ᴴ) *
        diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c₁ c₂ ≤
      2 * c * Real.exp (-(min (ν / 2) (Real.exp 1 * ν / (4 * c * (y₀ ^ 2 * a₀))) *
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
            else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) • (Pi.single c₁.1.2 1 : ι → ZMod n))
          (if layer k Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
            else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) • (Pi.single c₂.1.2 1 : ι → ZMod n)))) := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hgeom.one_le
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  have hW (r : LevelBond S L k Ω × κ) :
      0 < levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 :=
    div_pos one_pos (pow_pos (pow_pos hLpos _) _)
  have hM : (multiscaleOneFormOperator S L k Ω U Q' Q a +
      E.submatrix Subtype.val Subtype.val).IsHermitian :=
    (posSemidef_multiscaleOneFormOperator S U Q' Q ha).isHermitian.add
      (hEh.submatrix Subtype.val)
  have hE' : ∀ y : LevelBond S L k Ω × κ → ℂ,
      RCLike.re (star (T *ᵥ y) ⬝ᵥ ((multiscaleOneFormOperator S L k Ω U Q' Q a +
        E.submatrix Subtype.val Subtype.val) *ᵥ (T *ᵥ y))) ≤
        c * ∑ r, √(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) ^ 2 * ‖y r‖ ^ 2 :=
    fun y ↦ (hE y).trans_eq (by
      congr 1
      exact sum_congr rfl fun r _ ↦ by rw [Real.sq_sqrt (hW r).le])
  have hA' : (blockSchurNorm (expWeight ν fun u v : (ι → ZMod n) ⊕ LevelBond S L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond S L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond S L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun i : BondOn S κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (fun i : BondOn S κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (diagonal (fun i : BondOn S κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
        (multiscaleOneFormOperator S L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val)⁻¹ *
        diagonal (fun i : BondOn S κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹)) : ℝ) ≤ a₀ :=
    (l2_blockSchurNorm_comp_le_of_injective Sum.inl_injective _
      (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1) _).trans hA
  have key := l2_blockNorm_inv_diagonal_mul_mul_inv_mul_conjTranspose_mul_diagonal_le hA' h3
    (fun i ↦ inv_pos.2 (pow_pos (hℓ _) 2)) hC hM hT
    (fun r ↦ (Real.sqrt_pos.2 (hW r)).ne') hc hE' (fun _ _ ↦ layerDist_nonneg hL0 _ _)
    (fun _ ↦ layerDist_self hL0 _) (fun _ _ _ ↦ layerDist_triangle torus_connected hL0 _ _ _)
    (fun _ _ ↦ layerDist_comm hL0 _ _) hν (fun i ↦ (hℓ _).ne') hY (Sum.inr c₁) (Sum.inr c₂)
  have hb : ∀ X : Matrix (LevelBond S L k Ω × κ)
      (LevelBond S L k Ω × κ) ℂ,
      blockNorm (fun r : LevelBond S L k Ω × κ ↦
          (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond S L k Ω))
        (fun r : LevelBond S L k Ω × κ ↦
          (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond S L k Ω)) X (Sum.inr c₁) (Sum.inr c₂) =
        blockNorm Prod.fst Prod.fst X c₁ c₂ := fun X ↦ by
    rw [blockNorm, blockNorm]
    congr 1
    ext r r'
    simp only [blockIndicator_apply, Sum.inr.injEq]
  rw [← hb]
  exact key

end Reduction

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.blockNorm_inv_lineCovariance_multiscaleOneFormOperator_on_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockNorm_inv_lineCovariance_multiscaleOneFormOperator_on_add_le
