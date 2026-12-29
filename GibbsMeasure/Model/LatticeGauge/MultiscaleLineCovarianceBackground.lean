/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedCovarianceDecay
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineMass
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovarianceDecay
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormLowerBoundBackground
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormOperatorDecay

/-!
# The normalised line covariance at a background: decay of its inverse

**Against the print's setting, first.** T. Bałaban, CMP 99 (1985), 389, (3.132), p. 422, bounds
the blocks of `(Q G Q*)⁻¹` for the print's operator `G⁻¹ = Δ_π + D R D* + Q* a Q` of (3.122),
p. 420, on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` (p. 417); here the domain is the
torus. The print gives no proof of (3.132) at a background: "We will not repeat these
considerations here" (p. 422). The part `E` of the operator (the print's `Δ' - Δ'_π`, (3.10),
(3.120)) is a binder: it is Hermitian and its block bound is a premise. A right inverse `T` of
the line sums with a bound of its energy is a premise. The bound is stated in the normalised
coarse coordinates of the flat statement `exists_blockNorm_inv_lineCovariance_le`,
`Ĉ = W^{1/2} Q G Q* W^{1/2}`, `W_j = (L^j)^{-(d+4)}`; the print's weights
`(L^j η)^{-2} (L^{j'} η)^{-d}` are not derived.

* `blockNorm_inv_lineCovariance_multiscaleOneFormOperator_add_le` (REDUCTION; the premises named
  first are the weighted lower bound of `G⁻¹ + E` and the block Schur bound of its scaled
  inverse): at one geometry, for every field, every averaging `Q'`, every matrix of line sums `Q`
  and every Hermitian `E`, the blocks of `Ĉ⁻¹` between two coarse bonds decay exponentially in
  the layer distance of their anchors
  (`Matrix.l2_blockNorm_inv_diagonal_mul_mul_inv_mul_conjTranspose_mul_diagonal_le`).
* `exists_blockNorm_inv_lineCovariance_add_le_of_plaquette` (FIRST INSTANCE, at the covariant
  model of the averages `layerCellSumMatrix`, `levelLineSumMatrix` at the field, ANOTHER OBJECT
  than the print's (3.15), (3.19)): the two premises are discharged by
  `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette` and
  `exists_blockSchurNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette`, the
  locality of the line sums by `blockSchurNorm_lineMass_le`, uniformly at the backgrounds with
  small plaquettes.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, Sect. D, pp. 417–423.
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

/-- Said first: the print's operator (T. Bałaban, CMP 99 (1985), 389, (3.122), p. 420) is on a
domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` (p. 417), here the torus; with the actual
`E = Δ′ - Δ′_π` ((3.10), p. 392; (3.120), p. 419) the premises `h3` and `hA` rest on a block bound
of `E` that has no printed counterpart and is not proved, and on the smallness of the plaquette
defects of the field `W` itself whose adjoint action is the colour field `U = Ad W`, not only of
`U`; the averaging `Q'`,
the line sums `Q` and the part `E` are binders (`E` Hermitian); the right inverse `T` of the line
sums on the bonds of the torus with the bound `c` of its energy is a premise; the print gives no
proof of (3.132), p. 422. REDUCTION: the premises named first are `h3`, the weighted lower bound
`∑ ℓ⁻² ‖v‖² ≤ C Re ⟨v, (G⁻¹ + E) v⟩`, and `hA`, the block Schur bound `a₀` at the rate `ν` of
`S⁻¹ (G⁻¹ + E)⁻¹ S⁻¹`, the blocks the corners of the base sites with the layer distance.

**Statement 5 on the operator of record at one geometry**: with `hY` the block Schur bound `y₀`
of `W^{1/2} Q S` (rows labelled by their coarse bond, columns by their corner, the layer
distance of the anchors), the blocks of the inverse of `Ĉ = W^{1/2} Q (G⁻¹ + E)⁻¹ Q* W^{1/2}`
between the coarse bonds `c₁`, `c₂` are at most `2 c e^{-t D(r(c₁), r(c₂))}`,
`t = min (ν / 2) (e ν / (4 c y₀² a₀))`, `r` the anchor of a coarse bond. -/
theorem blockNorm_inv_lineCovariance_multiscaleOneFormOperator_add_le
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    {Q : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ} {a : ℝ}
    {E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {C : ℝ}
    (h3 : ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        C * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val) *ᵥ v)))
    {ν a₀ : ℝ}
    (hA : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
        (multiscaleOneFormOperator univ L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val)⁻¹ *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹)) : ℝ) ≤ a₀)
    (hgeom : IsMultiscaleGeometry L k Ω) (hC : 0 < C) (ha : 0 ≤ a) (hEh : E.IsHermitian)
    {T : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (LevelBond univ L k Ω × κ) ℂ}
    (hT : Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) * T = 1)
    {c : ℝ} (hc : 0 < c)
    (hE : ∀ y : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      RCLike.re (star (T *ᵥ y) ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
        E.submatrix Subtype.val Subtype.val) *ᵥ (T *ᵥ y))) ≤
        c * ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖y r‖ ^ 2)
    (hν : 0 < ν) {y₀ : ℝ}
    (hY : (blockSchurNorm (expWeight ν fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ))) : ℝ) ≤ y₀)
    (c₁ c₂ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    blockNorm Prod.fst Prod.fst
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
          (multiscaleOneFormOperator univ L k Ω U Q' Q a +
            E.submatrix Subtype.val Subtype.val)⁻¹ *
          (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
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
  have hW (r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) :
      0 < levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 :=
    div_pos one_pos (pow_pos (pow_pos hLpos _) _)
  have hM : (multiscaleOneFormOperator univ L k Ω U Q' Q a +
      E.submatrix Subtype.val Subtype.val).IsHermitian :=
    (posSemidef_multiscaleOneFormOperator univ U Q' Q ha).isHermitian.add
      (hEh.submatrix Subtype.val)
  have hE' : ∀ y : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      RCLike.re (star (T *ᵥ y) ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
        E.submatrix Subtype.val Subtype.val) *ᵥ (T *ᵥ y))) ≤
        c * ∑ r, √(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) ^ 2 * ‖y r‖ ^ 2 :=
    fun y ↦ (hE y).trans_eq (by
      congr 1
      exact sum_congr rfl fun r _ ↦ by rw [Real.sq_sqrt (hW r).le])
  have hA' : (blockSchurNorm (expWeight ν fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
        (multiscaleOneFormOperator univ L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val)⁻¹ *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹)) : ℝ) ≤ a₀ :=
    (l2_blockSchurNorm_comp_le_of_injective Sum.inl_injective _
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1) _).trans hA
  have key := l2_blockNorm_inv_diagonal_mul_mul_inv_mul_conjTranspose_mul_diagonal_le hA' h3
    (fun i ↦ inv_pos.2 (pow_pos (hℓ _) 2)) hC hM hT
    (fun r ↦ (Real.sqrt_pos.2 (hW r)).ne') hc hE' (fun _ _ ↦ layerDist_nonneg hL0 _ _)
    (fun _ ↦ layerDist_self hL0 _) (fun _ _ _ ↦ layerDist_triangle torus_connected hL0 _ _ _)
    (fun _ _ ↦ layerDist_comm hL0 _ _) hν (fun i ↦ (hℓ _).ne') hY (Sum.inr c₁) (Sum.inr c₂)
  have hb : ∀ X : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ,
      blockNorm (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
        (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω)) X (Sum.inr c₁) (Sum.inr c₂) =
        blockNorm Prod.fst Prod.fst X c₁ c₂ := fun X ↦ by
    rw [blockNorm, blockNorm]
    congr 1
    ext r r'
    simp only [blockIndicator_apply, Sum.inr.injEq]
  rw [← hb]
  exact key

/-- Said first: the print's operator (T. Bałaban, CMP 99 (1985), 389, (3.122), p. 420) is on a
domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` (p. 417), here the torus; NO PRINTED COUNTERPART:
the print states the bounds (3.133) of the operator `H` of (3.126) pointwise, p. 422.

**The constrained minimiser in the block Schur algebra, at every matrix of line sums**: for every
`G` on the `1`-form coordinates of the torus and every matrix `Q` of line sums, with
`H = G Q* (Q G Q*)⁻¹` (`Matrix.constrainedMinimizer`), `S⁻¹ H W^{-1/2} = A Yᴴ Ĉ⁻¹`
(`Matrix.diagonal_inv_mul_constrainedMinimizer_mul_diagonal_inv`), so the block Schur norm at the
rate `σ ≥ 0` is at most `N_A N_Y N_C`, the bounds of `A = S⁻¹ G S⁻¹`, `Y = W^{1/2} Q S` and
`Ĉ⁻¹`, `Ĉ = W^{1/2} Q G Q* W^{1/2}`. -/
theorem blockSchurNorm_scale_inv_mul_constrainedMinimizer_submatrix_le
    (hgeom : IsMultiscaleGeometry L k Ω) {σ NA NY NC : ℝ} (hσ : 0 ≤ σ)
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ)
    (Q : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hA : (blockSchurNorm (expWeight σ (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω)) (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) * G *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹)) : ℝ) ≤ NA)
    (hY : (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ))) : ℝ) ≤ NY)
    (hC : (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) * G *
          (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ : ℝ) ≤ NC) :
    (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
        constrainedMinimizer G (Q.submatrix id (Subtype.val : BondOn (univ : Finset
            (ι → ZMod n)) κ → _)) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)⁻¹)) : ℝ) ≤ NA * NY *
              NC := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hgeom.one_le
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  have hW (r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) :
      0 < √(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) :=
    Real.sqrt_pos.2 (div_pos one_pos (pow_pos (pow_pos hLpos _) _))
  have h := diagonal_inv_mul_constrainedMinimizer_mul_diagonal_inv (𝕜 := ℂ) G
    (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))
    (a := fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerScale L k Ω i.1.1.1)
    (b := fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      √(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1))
    (fun i ↦ (hℓ _).ne') (fun r ↦ (hW r).ne')
  simp only [RCLike.ofReal_eq_complex_ofReal] at h
  rw [h]
  set D := fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v) with hD
  have hw : ∀ i j k, expWeight σ D i k ≤ expWeight σ D i j * expWeight σ D j k :=
    expWeight_le_mul hσ fun x y z ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _
  have hsymm : (fun y y' ↦ expWeight σ D y' y) = expWeight σ D := funext fun y ↦ funext fun y' ↦
    NNReal.coe_inj.1 (by
      rw [coe_expWeight, coe_expWeight, hD]
      simp only
      rw [layerDist_comm (Nat.cast_nonneg L)])
  set A := diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) * G *
    diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) with hAdef
  set Y := diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
    Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
    diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)) with hYdef
  set C := diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
    (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) * G *
      (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ) *
    diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) with hCdef
  have h1 := l2_blockSchurNorm_mul_le hw (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
    (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω)) (fun r : LevelBond (univ : Finset
            (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
    (A * Yᴴ) C⁻¹
  have h2 := l2_blockSchurNorm_mul_le hw (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
    (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
            (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω)) A Yᴴ
  have h3 := l2_blockSchurNorm_conjTranspose (w := expWeight σ D) (fun r : LevelBond (univ : Finset
      (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
    (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω)) Y
  rw [hsymm] at h3
  have hA' := (l2_blockSchurNorm_comp_le_of_injective Sum.inl_injective (expWeight σ D)
    (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
    (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1) A).trans hA
  have hNA : 0 ≤ NA := (NNReal.coe_nonneg _).trans hA'
  have hNY : 0 ≤ NY := (NNReal.coe_nonneg _).trans hY
  refine (NNReal.coe_le_coe.2 (h1.trans (mul_le_mul_of_nonneg_right h2 zero_le))).trans ?_
  rw [NNReal.coe_mul, NNReal.coe_mul, h3]
  exact mul_le_mul (mul_le_mul hA' hY (NNReal.coe_nonneg _) hNA) hC (NNReal.coe_nonneg _)
    (mul_nonneg hNA hNY)

/-- Said first: the print's operator (T. Bałaban, CMP 99 (1985), 389, (3.122), p. 420) is on a
domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` (p. 417), here the torus; with the actual
`E = Δ′ - Δ′_π` ((3.10), p. 392; (3.120), p. 419) the premises `h3` and `hA` rest on a block bound
of `E` that has no printed counterpart and is not proved, and on the smallness of the plaquette
defects of the field `W` itself whose adjoint action is the colour field `U = Ad W`, not only of
`U`; the averaging `Q'`,
the line sums `Q` and the part `E` are binders (`E` Hermitian); the right inverse `T` with the
bound `c` of its energy is a premise; the print states (3.133) pointwise and gives no proof of
(3.132), p. 422. REDUCTION: the premises named first are `h3` and `hA`, as in
`blockNorm_inv_lineCovariance_multiscaleOneFormOperator_add_le`.

**Statement 6 on the operator of record at one geometry, the first bound of (3.133) in the block
Schur algebra**: under the premises of statement 5, the separation `ϱ > 1` of the domains, a rate
`σ > 0` with `2 σ ≤ t`, `t = min (ν / 2) (e ν / (4 c y₀² a₀))`, and the counting condition at
`σ`: `Ĉ = W^{1/2} Q (G⁻¹ + E)⁻¹ Q* W^{1/2}` is invertible, `𝒩_σ(Ĉ⁻¹) ≤ 4 d c κ_σ`
(`blockSchurNorm_le_of_blockNorm_anchor_le`), and the constrained minimiser
`H = (G⁻¹ + E)⁻¹ Q* (Q (G⁻¹ + E)⁻¹ Q*)⁻¹` (the print's `H` of (3.126)) has
`𝒩_σ(S⁻¹ H W^{-1/2}) ≤ a₀ y₀ 4 d c κ_σ`. -/
theorem blockSchurNorm_constrainedMinimizer_multiscaleOneFormOperator_add_le
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    {Q : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ} {a : ℝ}
    {E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {C : ℝ}
    (h3 : ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        C * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val) *ᵥ v)))
    {ν a₀ : ℝ}
    (hA : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
        (multiscaleOneFormOperator univ L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val)⁻¹ *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹)) : ℝ) ≤ a₀)
    (hgeom : IsMultiscaleGeometry L k Ω) (hC : 0 < C) (ha : 0 ≤ a) (hEh : E.IsHermitian)
    {T : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (LevelBond univ L k Ω × κ) ℂ}
    (hT : Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) * T = 1)
    {c : ℝ} (hc : 0 < c)
    (hE : ∀ y : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      RCLike.re (star (T *ᵥ y) ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
        E.submatrix Subtype.val Subtype.val) *ᵥ (T *ᵥ y))) ≤
        c * ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖y r‖ ^ 2)
    (hν : 0 < ν) {y₀ : ℝ}
    (hY : (blockSchurNorm (expWeight ν fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ))) : ℝ) ≤ y₀)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {σ : ℝ} (hσ : 0 < σ)
    (hσt : 2 * σ ≤ min (ν / 2) (Real.exp 1 * ν / (4 * c * (y₀ ^ 2 * a₀))))
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1)) :
    IsUnit (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
            (multiscaleOneFormOperator univ L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val)⁻¹ *
          (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ))) ∧
    (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
            (multiscaleOneFormOperator univ L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val)⁻¹ *
          (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ : ℝ) ≤
      4 * Fintype.card ι * c * layerSumConst (Fintype.card ι) L σ ∧
    (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
        constrainedMinimizer (multiscaleOneFormOperator univ L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val)⁻¹ (Q.submatrix id (Subtype.val : BondOn
              (univ : Finset (ι → ZMod n)) κ → _)) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)⁻¹)) : ℝ) ≤
      a₀ * y₀ * (4 * Fintype.card ι * c * layerSumConst (Fintype.card ι) L σ) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := hLpos.le
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  have hWp (r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) :
      0 < levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 :=
    div_pos one_pos (pow_pos (pow_pos hLpos _) _)
  have hM : (multiscaleOneFormOperator univ L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val).IsHermitian :=
    (posSemidef_multiscaleOneFormOperator univ U Q' Q ha).isHermitian.add
      (hEh.submatrix Subtype.val)
  have hX := (posDef_mul_inv_mul_conjTranspose_and_sum_mul_norm_sq_le_of_mul_eq_one h3
    (fun i ↦ inv_pos.2 (pow_pos (hℓ _) 2)) hC hM hT hWp hE).1
  have hs : IsUnit (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ))) :=
    isUnit_diagonal.2 (Pi.isUnit_iff.2 fun r ↦
      Ne.isUnit (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hWp r)).ne'))
  have hdec := blockNorm_inv_lineCovariance_multiscaleOneFormOperator_add_le h3 hA hgeom hC ha
    hEh hT hc hE hν hY
  have hCinv := blockSchurNorm_le_of_blockNorm_anchor_le hgeom hϱ hsep hσ hσt hcond
    (by positivity : (0 : ℝ) ≤ 2 * c)
    (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
      else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
    (fun c ↦ layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c.1.1.1.2) c.2)
    (fun z ↦ card_filter_anchor_eq_le hgeom z) hdec
  have hCinv' := hCinv.trans_eq (by ring :
    2 * (Fintype.card ι : ℝ) * (2 * c) * layerSumConst (Fintype.card ι) L σ =
      4 * Fintype.card ι * c * layerSumConst (Fintype.card ι) L σ)
  have hσν : σ ≤ ν := by
    have := hσt.trans (min_le_left _ _)
    linarith
  have hAσ := (l2_blockSchurNorm_expWeight_mono (fun _ _ ↦ layerDist_nonneg hL0 _ _) hσν _ _
    _).trans hA
  have hYσ := (l2_blockSchurNorm_expWeight_mono (fun _ _ ↦ layerDist_nonneg hL0 _ _) hσν _ _
    _).trans hY
  exact ⟨(hs.mul hX.isUnit).mul hs, hCinv',
    blockSchurNorm_scale_inv_mul_constrainedMinimizer_submatrix_le hgeom hσ.le _ Q hAσ hYσ
      hCinv'⟩

end Reduction

section Instance

variable (ι κ) in
/-- Said first: the print's operator (T. Bałaban, CMP 99 (1985), 389, (3.122), p. 420) is on a
domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` (p. 417), here the torus; the block bound of the
actual `E = Δ′ - Δ′_π` ((3.10), p. 392; (3.120), p. 419), `𝒩_ν(S E S) ≤ e₀`, has no printed
counterpart and is not proved, and with the actual `E` this statement also needs the smallness of
the plaquette defects of the field `W` itself whose adjoint action is the colour field `U = Ad W`,
not only of `U`; FIRST INSTANCE at the
covariant model of the averages (`layerCellSumMatrix`, `levelLineSumMatrix` at the field),
ANOTHER OBJECT than the print's (3.15), (3.19); the part `E` is a binder, Hermitian with the
block Schur bound `𝒩_ν(S E S) ≤ e₀` a premise; the right inverse `T` of the line sums with the
bound `c` of its energy is a premise, and the rate depends on `c`; the plaquettes only, a WEAKER
hypothesis than (3.35)–(3.36); the print gives no proof of (3.132), p. 422.

**Statement 5 on the operator of record at the backgrounds with small plaquettes, uniformly**:
for `L ≥ 2` and `a > 0` there are `K₃, K₄, κ₀ > 0`, `κ₁ ≥ κ₀` and the constants
`c_g, c_K, λ, λ_K, ϱ₀` of
`exists_blockSchurNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette`, chosen
from `d`, `κ`, `L` and `a` only, before `ν, ϱ`, `e₀, t, ν'`, the volume, the depth, the domains,
the field, `E`, `c` and `T`, such that under the conditions of that statement (its budget
written with `κ₁`) and
`e₀ ≤ K₄⁻¹`, on every multiscale geometry with `4 L^k ≤ n` separated by `ϱ`, at every field with
`‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`, for every Hermitian `E` with `𝒩_ν(S E S) ≤ e₀` and every right
inverse `T` of the line sums on the bonds of the torus with
`Re ⟨T y, (G⁻¹ + E) T y⟩ ≤ c ∑ W ‖y‖²`, the blocks of the inverse of
`Ĉ = W^{1/2} Q (G⁻¹ + E)⁻¹ Q* W^{1/2}` between the coarse bonds `c₁`, `c₂` are at most
`2 c e^{-t D(r(c₁), r(c₂))}`, `t = min (ν' / 2) (e ν' / (4 c y₀² a₀))`,
`y₀ = max (2 L^d) (4 d) e^{ν' (4 d L + 4)}`, `a₀ = 2 K₃ e^{2 d t} κ_{ν'}`. -/
theorem exists_blockNorm_inv_lineCovariance_add_le_of_plaquette [Nonempty ι] [Nonempty κ]
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ K₄ κ₀ κ₁ c_g c_K lam lamK ϱ₀ : ℝ, 0 < K₃ ∧ 0 < K₄ ∧ 0 < κ₀ ∧ κ₀ ≤ κ₁ ∧ 0 ≤ c_g ∧
      0 ≤ c_K ∧
      0 < lam ∧ 0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ e₀ t ν' : ℝ, e₀ ≤ K₃⁻¹ → e₀ ≤ K₄⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₁ * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
      0 < ν' → 2 * ν' ≤ t → 2 * Fintype.card ι * Real.log L ≤ ν' / 2 * (ϱ - 1) →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (o : List ι),
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ n → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
    ∀ E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ, E.IsHermitian →
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
        e₀ →
    ∀ (c : ℝ) (T : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ), 0 < c →
      (levelLineSumMatrix univ o L k Ω U).submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) * T = 1 →
      (∀ y : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
        RCLike.re (star (T *ᵥ y) ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U
          (layerCellSumMatrix o L k Ω U) (levelLineSumMatrix univ o L k Ω U) a +
          E.submatrix Subtype.val Subtype.val) *ᵥ (T *ᵥ y))) ≤
          c * ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖y r‖ ^ 2) →
    ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω U).submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
            (multiscaleOneFormOperator univ L k Ω U (layerCellSumMatrix o L k Ω U)
              (levelLineSumMatrix univ o L k Ω U) a + E.submatrix Subtype.val Subtype.val)⁻¹ *
            ((levelLineSumMatrix univ o L k Ω U).submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c₁ c₂ ≤
        2 * c * Real.exp (-(min (ν' / 2) (Real.exp 1 * ν' / (4 * c *
          ((((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
              Real.exp (ν' * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 * K₃ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L ν')))) *
          layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω
            (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
              else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) • (Pi.single c₁.1.2 1 : ι → ZMod n))
            (if layer k Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
              else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) • (Pi.single c₂.1.2 1 : ι → ZMod n)))) := by
  obtain ⟨K₃, κ₁, c_g, c_K, lam, lamK, ϱ₁, hK₃, hκ₁, hcg, hcK, hlam, hlamK, hϱ₁, H⟩ :=
    exists_blockSchurNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette ι κ hL
      ha (exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette ι κ hL ha)
  obtain ⟨KP, ϱ₂, κ₂, hKP, hκ₂, HP⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette ι κ hL ha
  refine ⟨K₃, 2 * KP, min κ₁ κ₂, κ₁, c_g, c_K, lam, lamK, max ϱ₁ ϱ₂, hK₃, by positivity,
    lt_min hκ₁ hκ₂, min_le_left _ _, hcg, hcK, hlam, hlamK, hϱ₁.trans_le (le_max_left _ _),
    fun ν ϱ hν hνl hνK hϱ hθ hcount hϱL e₀ t ν' he₀ he₀' ht ht1 htν hbud hν' htν' hcount' n _ k
      Ω U o hgeom h4 ho ho' hU hsep E hEh hEs c T hc hT hE c₁ c₂ ↦ ?_⟩
  have hU₁ : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have hU₂ : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have hA := (H ν ϱ hν hνl hνK ((le_max_left _ _).trans hϱ) hθ hcount hϱL e₀ t ν' he₀ ht ht1 htν
    hbud hν' htν' hcount' n k Ω U o hgeom h4 ho ho' hU₁ hsep E hEs).2
  have h3 : ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        2 * KP * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U
          (layerCellSumMatrix o L k Ω U) (levelLineSumMatrix univ o L k Ω U) a +
          E.submatrix Subtype.val Subtype.val) *ᵥ v)) := fun v ↦ by
    have h1 := HP n k Ω o hgeom h4 ho ho' ϱ ((le_max_right _ _).trans hϱ) hsep U hU₂ v
    have h2 := abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm hgeom hν.le E v
    have hS : 0 ≤ ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
      sum_nonneg fun _ _ ↦ by positivity
    have hB := (neg_le_abs _).trans (h2.trans (mul_le_mul_of_nonneg_right hEs hS))
    have hK : 2 * KP * e₀ ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left he₀' (by positivity : (0 : ℝ) ≤ 2 * KP)
      rwa [mul_inv_cancel₀ (show (2 * KP : ℝ) ≠ 0 by positivity)] at h
    have k1 := mul_le_mul_of_nonneg_left hB hKP.le
    have k2 := mul_le_mul_of_nonneg_right hK hS
    rw [add_mulVec, dotProduct_add, map_add]
    linarith
  have hY := (l2_blockSchurNorm_submatrix_le (e := id)
    (e' := (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))
    Function.injective_id Subtype.val_injective _
    (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
    (fun b : ((ι → ZMod n) × ι) × κ ↦
      (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
    (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
      levelLineSumMatrix univ o L k Ω U *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)))).trans
    (blockSchurNorm_lineMass_le o hgeom hϱL hsep U zero_le_one hν'.le (S := univ) (κ := κ))
  have hsub : (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
      levelLineSumMatrix univ o L k Ω U *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
        id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) =
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        (levelLineSumMatrix univ o L k Ω U).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)) := by
    ext r i
    simp only [submatrix_apply, id, mul_diagonal, diagonal_mul]
  rw [hsub, Real.sqrt_one, one_mul] at hY
  exact blockNorm_inv_lineCovariance_multiscaleOneFormOperator_add_le h3 hA hgeom
    (by positivity) ha.le hEh hT hc hE hν' hY c₁ c₂

variable (ι κ) in
/-- Said first: the print's operator (T. Bałaban, CMP 99 (1985), 389, (3.122), p. 420) is on a
domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` (p. 417), here the torus; the block bound of the
actual `E = Δ′ - Δ′_π` ((3.10), p. 392; (3.120), p. 419), `𝒩_ν(S E S) ≤ e₀`, has no printed
counterpart and is not proved, and with the actual `E` this statement also needs the smallness of
the plaquette defects of the field `W` itself whose adjoint action is the colour field `U = Ad W`,
not only of `U`; FIRST INSTANCE at the
covariant model of the averages (`layerCellSumMatrix`, `levelLineSumMatrix` at the field),
ANOTHER OBJECT than the print's (3.15), (3.19); the part `E` is a binder, Hermitian with the
block Schur bound `𝒩_ν(S E S) ≤ e₀` a premise; the right inverse `T` with the bound `c` of its
energy is a premise; the plaquettes only, a WEAKER hypothesis than (3.35)–(3.36); the print
states (3.133) pointwise, p. 422.

**Statement 6 on the operator of record at the backgrounds with small plaquettes, uniformly, the
first bound of (3.133) in the block Schur algebra**: with the constants of
`exists_blockNorm_inv_lineCovariance_add_le_of_plaquette`, chosen from `d`, `κ`, `L` and `a`
only, under its hypotheses and for every rate `σ > 0` with `2 σ ≤ t` (the rate of that statement)
and the counting condition at `σ`: `Ĉ` is invertible, `𝒩_σ(Ĉ⁻¹) ≤ 4 d c κ_σ`, and the
constrained minimiser `H = (G⁻¹ + E)⁻¹ Q* (Q (G⁻¹ + E)⁻¹ Q*)⁻¹` has
`𝒩_σ(S⁻¹ H W^{-1/2}) ≤ a₀ y₀ 4 d c κ_σ`, `a₀ = 2 K₃ e^{2 d t} κ_{ν'}`,
`y₀ = max (2 L^d) (4 d) e^{ν' (4 d L + 4)}`. -/
theorem exists_blockSchurNorm_constrainedMinimizer_add_le_of_plaquette [Nonempty ι]
    [Nonempty κ] {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ K₄ κ₀ κ₁ c_g c_K lam lamK ϱ₀ : ℝ, 0 < K₃ ∧ 0 < K₄ ∧ 0 < κ₀ ∧ κ₀ ≤ κ₁ ∧ 0 ≤ c_g ∧
      0 ≤ c_K ∧
      0 < lam ∧ 0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ e₀ t ν' : ℝ, e₀ ≤ K₃⁻¹ → e₀ ≤ K₄⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₁ * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
      0 < ν' → 2 * ν' ≤ t → 2 * Fintype.card ι * Real.log L ≤ ν' / 2 * (ϱ - 1) →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (o : List ι),
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ n → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
    ∀ E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ, E.IsHermitian →
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
        e₀ →
    ∀ (c : ℝ) (T : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ), 0 < c →
      (levelLineSumMatrix univ o L k Ω U).submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) * T = 1 →
      (∀ y : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
        RCLike.re (star (T *ᵥ y) ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U
          (layerCellSumMatrix o L k Ω U) (levelLineSumMatrix univ o L k Ω U) a +
          E.submatrix Subtype.val Subtype.val) *ᵥ (T *ᵥ y))) ≤
          c * ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖y r‖ ^ 2) →
    ∀ σ : ℝ, 0 < σ →
      2 * σ ≤ min (ν' / 2) (Real.exp 1 * ν' / (4 * c *
          ((((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
              Real.exp (ν' * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 * K₃ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L ν')))) →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
      IsUnit (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        ((levelLineSumMatrix univ o L k Ω U).submatrix id (Subtype.val : BondOn (univ : Finset
            (ι → ZMod n)) κ → _) * (multiscaleOneFormOperator univ L k Ω U
                (layerCellSumMatrix o L k Ω U)
            (levelLineSumMatrix univ o L k Ω U) a + E.submatrix Subtype.val Subtype.val)⁻¹ *
          ((levelLineSumMatrix univ o L k Ω U).submatrix id (Subtype.val : BondOn (univ : Finset
              (ι → ZMod n)) κ → _))ᴴ) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ))) ∧
      (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
        (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
        (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        ((levelLineSumMatrix univ o L k Ω U).submatrix id (Subtype.val : BondOn (univ : Finset
            (ι → ZMod n)) κ → _) * (multiscaleOneFormOperator univ L k Ω U
                (layerCellSumMatrix o L k Ω U)
            (levelLineSumMatrix univ o L k Ω U) a + E.submatrix Subtype.val Subtype.val)⁻¹ *
          ((levelLineSumMatrix univ o L k Ω U).submatrix id (Subtype.val : BondOn (univ : Finset
              (ι → ZMod n)) κ → _))ᴴ) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ : ℝ) ≤
        4 * Fintype.card ι * c * layerSumConst (Fintype.card ι) L σ ∧
      (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
        (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
        (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
          constrainedMinimizer (multiscaleOneFormOperator univ L k Ω U
              (layerCellSumMatrix o L k Ω U)
            (levelLineSumMatrix univ o L k Ω U) a + E.submatrix Subtype.val Subtype.val)⁻¹
            ((levelLineSumMatrix univ o L k Ω U).submatrix id (Subtype.val : BondOn (univ : Finset
                (ι → ZMod n)) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)⁻¹)) : ℝ) ≤
        2 * K₃ * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L ν' *
          (((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν' * (4 * Fintype.card ι * L + 4))) *
          (4 * Fintype.card ι * c * layerSumConst (Fintype.card ι) L σ) := by
  obtain ⟨K₃, κ₁, c_g, c_K, lam, lamK, ϱ₁, hK₃, hκ₁, hcg, hcK, hlam, hlamK, hϱ₁, H⟩ :=
    exists_blockSchurNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette ι κ hL
      ha (exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette ι κ hL ha)
  obtain ⟨KP, ϱ₂, κ₂, hKP, hκ₂, HP⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette ι κ hL ha
  refine ⟨K₃, 2 * KP, min κ₁ κ₂, κ₁, c_g, c_K, lam, lamK, max ϱ₁ ϱ₂, hK₃, by positivity,
    lt_min hκ₁ hκ₂, min_le_left _ _, hcg, hcK, hlam, hlamK, hϱ₁.trans_le (le_max_left _ _),
    fun ν ϱ hν hνl hνK hϱ hθ hcount hϱL e₀ t ν' he₀ he₀' ht ht1 htν hbud hν' htν' hcount' n _ k
      Ω U o hgeom h4 ho ho' hU hsep E hEh hEs c T hc hT hE σ hσ hσt hcond ↦ ?_⟩
  have hU₁ : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have hU₂ : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have hA := (H ν ϱ hν hνl hνK ((le_max_left _ _).trans hϱ) hθ hcount hϱL e₀ t ν' he₀ ht ht1 htν
    hbud hν' htν' hcount' n k Ω U o hgeom h4 ho ho' hU₁ hsep E hEs).2
  have h3 : ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        2 * KP * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U
          (layerCellSumMatrix o L k Ω U) (levelLineSumMatrix univ o L k Ω U) a +
          E.submatrix Subtype.val Subtype.val) *ᵥ v)) := fun v ↦ by
    have h1 := HP n k Ω o hgeom h4 ho ho' ϱ ((le_max_right _ _).trans hϱ) hsep U hU₂ v
    have h2 := abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm hgeom hν.le E v
    have hS : 0 ≤ ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
      sum_nonneg fun _ _ ↦ by positivity
    have hB := (neg_le_abs _).trans (h2.trans (mul_le_mul_of_nonneg_right hEs hS))
    have hK : 2 * KP * e₀ ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left he₀' (by positivity : (0 : ℝ) ≤ 2 * KP)
      rwa [mul_inv_cancel₀ (show (2 * KP : ℝ) ≠ 0 by positivity)] at h
    have k1 := mul_le_mul_of_nonneg_left hB hKP.le
    have k2 := mul_le_mul_of_nonneg_right hK hS
    rw [add_mulVec, dotProduct_add, map_add]
    linarith
  have hY := (l2_blockSchurNorm_submatrix_le (e := id)
    (e' := (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))
    Function.injective_id Subtype.val_injective _
    (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
    (fun b : ((ι → ZMod n) × ι) × κ ↦
      (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
    (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
      levelLineSumMatrix univ o L k Ω U *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)))).trans
    (blockSchurNorm_lineMass_le o hgeom hϱL hsep U zero_le_one hν'.le (S := univ) (κ := κ))
  have hsub : (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
      levelLineSumMatrix univ o L k Ω U *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
        id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) =
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        (levelLineSumMatrix univ o L k Ω U).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)) := by
    ext r i
    simp only [submatrix_apply, id, mul_diagonal, diagonal_mul]
  rw [hsub, Real.sqrt_one, one_mul] at hY
  exact blockSchurNorm_constrainedMinimizer_multiscaleOneFormOperator_add_le h3 hA hgeom
    (by positivity) ha.le hEh hT hc hE hν' hY (hϱ₁.trans_le ((le_max_left _ _).trans hϱ)) hsep
    hσ hσt hcond

end Instance

end LatticeGauge.Multiscale
