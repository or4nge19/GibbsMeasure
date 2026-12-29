/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatGreenWeightedColour
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatMinimizer
public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedGreenKernel

/-!
# The bond-block bounds of the constrained Green operator at `U = 1` under a multiscale mass

The Neumann bound of a perturbed constrained Green operator
(`Matrix.seminorm_one_sub_constrainedMinimizer_inv_add_toEuclideanLin_le`) on the leaf's tori and
operator at `U = 1`, with the line-sum constraint: the flat operator of the `1`-forms `T` (`U = 1`,
the axial cell sums, the line sums `𝒬` of the levels, mass `1`), the line sums `𝒬` as the
constraint, the seminorms `q = max (|·|_(-1), |∇ ·|_(-2))` and `p =
|·|_(-3)` of the colour vectors of the bonds (weights `ℓ(x)`, `ℓ(x)²`, `ℓ(x)³`), the reference bound
`q (K_T f) ≤ B₀ p f` (`exists_norm_euclideanField_constrainedGreen_mulVec_weighted_le`), and the
perturbation `E = ε diag(ℓ(x)⁻²)` (a multiscale mass), which maps `q` to `p` with constant `ε`.

* `exists_norm_euclideanField_constrainedGreen_add_mass_mulVec_weighted_le`: for `B₀ ε ≤ 1/2` the
  constrained Green operator of `T + E` has the bounds of `K_T` with `2 B₀`, uniformly in the
  volume, the depth, the domains, the axial order and the colour type. Every hypothesis of the
  Neumann bound holds here together (the determinants by positive definiteness,
  `exists_posDef_multiscaleOneFormOperator_one`, `injective_vecMul_levelLineSumMatrix_submatrix`).

The line sums are the linear part at `U = 1` of the print's new average (CMP 98 (1985), (125)).
The leaf's data map `mixedData` linearises to the composite root averages (`iterLinearAverageC`,
`fderiv_iterCoarseLogC_zero_apply`), which differ from the line sums
(`Abelian.unitLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage`,
`Abelian.linearAverageC_unitLoop_ne_zero`, at `d = 2`); the transfer of these bounds to the leaf's
constraint is owed.

The perturbation is a mass, not the change of the operator from `U = 1` to a curved background:
that change is not small in one global gauge (a flat field with non-trivial holonomy), and its
bound at references in local gauges is owed.
-/

@[expose] public section

open Finset Matrix
open scoped NNReal ComplexOrder

namespace LatticeGauge.Multiscale

universe u

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

attribute [local instance] instDecidableEqLevelBondRows

variable (ι) in
/-- **The bond-block sup → sup bounds of the constrained Green operator at `U = 1` under a
multiscale mass**: with `B₀`, `ϱ₀` uniform in the volume, depth, domains, axial order and colour
type, for every `ε ≥ 0` with `B₀ ε ≤ 1/2`, `E = ε diag(ℓ(x)⁻²)` and `1`-forms `f` with
`‖f(x, ν)‖ ≤ F ℓ(x)^{-3}`, the constrained Green operator `K_{T+E} = (1 - H 𝒬) (T + E)⁻¹` of the
flat operator `T` plus `E` satisfies `‖(K_{T+E} f)(x, ν)‖ ≤ 2 B₀ F ℓ(x)^{-1}` and
`‖(K_{T+E} f)(x + e_μ, ν) - (K_{T+E} f)(x, ν)‖ ≤ 2 B₀ F ℓ(x)^{-2}`. Proof: the Neumann bound
`Matrix.seminorm_one_sub_constrainedMinimizer_inv_add_toEuclideanLin_le` with the reference bound
`exists_norm_euclideanField_constrainedGreen_mulVec_weighted_le` at the axial cell sums (its
hypotheses: `exists_pos_isCellAverage_layerCellSumMatrix_one`), `p (E u) ≤ ε q u`, and the
determinants by positive definiteness. -/
theorem exists_norm_euclideanField_constrainedGreen_add_mass_mulVec_weighted_le [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ B₀ ϱ₀ : ℝ, 0 ≤ B₀ ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] (ε : ℝ), 0 ≤ ε → B₀ * ε ≤ 1 / 2 →
    ∀ (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) (F : ℝ),
      (∀ x ν, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        F * (layerScale L k Ω x ^ 3)⁻¹) →
    ∀ (x : ι → ZMod n) (ν : ι),
      ‖euclideanField (fun b ↦ (((1 - constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
            (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1 +
            diagonal (fun b : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((ε * (layerScale L k Ω b.1.1.1 ^ 2)⁻¹ : ℝ) : ℂ)))⁻¹
          ((levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
          (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
        (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
            (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1 +
          diagonal (fun b : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((ε * (layerScale L k Ω b.1.1.1 ^ 2)⁻¹ : ℝ) : ℂ)))⁻¹) *ᵥ f)
          ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤ 2 * B₀ * F * (layerScale L k Ω x)⁻¹ ∧
      ∀ μ : ι, ‖euclideanField (fun b ↦ (((1 - constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
            (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1 +
            diagonal (fun b : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((ε * (layerScale L k Ω b.1.1.1 ^ 2)⁻¹ : ℝ) : ℂ)))⁻¹
          ((levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
          (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
        (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
            (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1 +
          diagonal (fun b : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((ε * (layerScale L k Ω b.1.1.1 ^ 2)⁻¹ : ℝ) : ℂ)))⁻¹) *ᵥ f)
          ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ 1, ν) -
        euclideanField (fun b ↦ (((1 - constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
            (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1 +
            diagonal (fun b : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((ε * (layerScale L k Ω b.1.1.1 ^ 2)⁻¹ : ℝ) : ℂ)))⁻¹
          ((levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
          (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
        (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
            (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1 +
          diagonal (fun b : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((ε * (layerScale L k Ω b.1.1.1 ^ 2)⁻¹ : ℝ) : ℂ)))⁻¹) *ᵥ f)
          ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤ 2 * B₀ * F * (layerScale L k Ω x ^ 2)⁻¹ := by
  obtain ⟨B₀, ϱ₁, hB₀, H⟩ := exists_norm_euclideanField_constrainedGreen_mulVec_weighted_le ι hL
  obtain ⟨ϱ₂, HP⟩ := exists_posDef_multiscaleOneFormOperator_one ι (by omega : 1 ≤ L)
    (one_pos : (0 : ℝ) < 1)
  refine ⟨B₀, max ϱ₁ ϱ₂, hB₀, fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep κ _ _ ε hε hBε f F hf x ν ↦
    ?_⟩
  obtain ⟨γ', hγ', hQa, hKQ⟩ := exists_pos_isCellAverage_layerCellSumMatrix_one hgeom ho ho' κ
  have HS := H ϱ (le_of_max_le_left hϱ) n k Ω o hgeom ho ho' hsep κ
    (layerCellSumMatrix o L k Ω 1) γ' hγ' hQa hKQ (fun _ ↦ Iff.rfl)
  have hT := HP ϱ (le_of_max_le_right hϱ) n k Ω o hgeom ho ho' hsep κ
  have hℓ (y : ι → ZMod n) : 0 < layerScale L k Ω y := layerScale_pos (NeZero.pos L) y
  -- the colour vectors of the bonds as linear read-outs
  let ev : (ι → ZMod n) × ι →
      EuclideanSpace ℂ (BondOn (univ : Finset (ι → ZMod n)) κ) →ₗ[ℝ] EuclideanSpace ℂ κ := fun xν ↦
    { toFun := fun g ↦ euclideanField (fun b ↦ g.ofLp ⟨b, Or.inl (mem_univ _)⟩) xν
      map_add' := fun g g' ↦ by ext i; simp [euclideanField]
      map_smul' := fun c g ↦ by ext i; simp [euclideanField] }
  have hev (xν : (ι → ZMod n) × ι) (g : EuclideanSpace ℂ (BondOn (univ : Finset (ι → ZMod n)) κ)) :
      ev xν g = euclideanField (fun b ↦ g.ofLp ⟨b, Or.inl (mem_univ _)⟩) xν := rfl
  -- the seminorms `|·|_(-1)`, `|∇ ·|_(-2)` and `|·|_(-3)`
  let q₁ : Seminorm ℝ (EuclideanSpace ℂ (BondOn (univ : Finset (ι → ZMod n)) κ)) :=
    univ.sup fun xν : (ι → ZMod n) × ι ↦ (show ℝ≥0 from ⟨layerScale L k Ω xν.1, (hℓ xν.1).le⟩) •
      (normSeminorm ℝ (EuclideanSpace ℂ κ)).comp (ev xν)
  let q₂ : Seminorm ℝ (EuclideanSpace ℂ (BondOn (univ : Finset (ι → ZMod n)) κ)) :=
    univ.sup fun xνμ : ((ι → ZMod n) × ι) × ι ↦
      (show ℝ≥0 from ⟨layerScale L k Ω xνμ.1.1 ^ 2, pow_nonneg (hℓ xνμ.1.1).le 2⟩) •
        (normSeminorm ℝ (EuclideanSpace ℂ κ)).comp
          (ev (xνμ.1.1 + Pi.single xνμ.2 1, xνμ.1.2) - ev xνμ.1)
  let p : Seminorm ℝ (EuclideanSpace ℂ (BondOn (univ : Finset (ι → ZMod n)) κ)) :=
    univ.sup fun xν : (ι → ZMod n) × ι ↦
      (show ℝ≥0 from ⟨layerScale L k Ω xν.1 ^ 3, pow_nonneg (hℓ xν.1).le 3⟩) •
        (normSeminorm ℝ (EuclideanSpace ℂ κ)).comp (ev xν)
  have hq₁ (xν : (ι → ZMod n) × ι) (g : EuclideanSpace ℂ (BondOn (univ : Finset (ι → ZMod n)) κ)) :
      layerScale L k Ω xν.1 * ‖ev xν g‖ ≤ (q₁ ⊔ q₂) g :=
    (Seminorm.le_finset_sup_apply (mem_univ xν) : _ ≤ q₁ g).trans
      (by rw [Seminorm.sup_apply]; exact le_sup_left)
  have hq₂ (xν : (ι → ZMod n) × ι) (μ : ι)
      (g : EuclideanSpace ℂ (BondOn (univ : Finset (ι → ZMod n)) κ)) :
      layerScale L k Ω xν.1 ^ 2 * ‖ev (xν.1 + Pi.single μ 1, xν.2) g - ev xν g‖ ≤
        (q₁ ⊔ q₂) g :=
    (Seminorm.le_finset_sup_apply (mem_univ (xν, μ)) : _ ≤ q₂ g).trans
      (by rw [Seminorm.sup_apply]; exact le_sup_right)
  have hp (xν : (ι → ZMod n) × ι) (g : EuclideanSpace ℂ (BondOn (univ : Finset (ι → ZMod n)) κ)) :
      layerScale L k Ω xν.1 ^ 3 * ‖ev xν g‖ ≤ p g :=
    (Seminorm.le_finset_sup_apply (mem_univ xν) : _ ≤ p g).trans le_rfl
  -- the source bound of `F`
  have hp' (g : EuclideanSpace ℂ (BondOn (univ : Finset (ι → ZMod n)) κ)) (x' : ι → ZMod n)
      (ν' : ι) : ‖euclideanField (fun b ↦ g.ofLp ⟨b, Or.inl (mem_univ _)⟩) (x', ν')‖ ≤
        p g * (layerScale L k Ω x' ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (hℓ x') 3), mul_comm]
    exact hp (x', ν') g
  -- the reference bound `hK`
  have hK : ∀ g : EuclideanSpace ℂ (BondOn (univ : Finset (ι → ZMod n)) κ),
      (q₁ ⊔ q₂) (((1 - constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
            (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹
          ((levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
          (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
        (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
            (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1)
              1)⁻¹).toEuclideanLin g) ≤ B₀ * p g := by
    intro g
    have hb := HS g.ofLp (p g) (hp' g)
    have hB : 0 ≤ B₀ * p g := mul_nonneg hB₀ (apply_nonneg _ _)
    rw [Seminorm.sup_apply]
    refine sup_le (Seminorm.finset_sup_apply_le hB fun xν _ ↦ ?_)
      (Seminorm.finset_sup_apply_le hB fun xνμ _ ↦ ?_)
    · change layerScale L k Ω xν.1 * ‖ev xν _‖ ≤ B₀ * p g
      rw [hev, ← le_div_iff₀' (hℓ xν.1), div_eq_mul_inv]
      exact (hb xν.1 xν.2).1
    · change layerScale L k Ω xνμ.1.1 ^ 2 *
        ‖(ev (xνμ.1.1 + Pi.single xνμ.2 1, xνμ.1.2) - ev xνμ.1) _‖ ≤ B₀ * p g
      rw [LinearMap.sub_apply, hev, hev, ← le_div_iff₀' (pow_pos (hℓ xνμ.1.1) 2),
        div_eq_mul_inv]
      exact (hb xνμ.1.1 xνμ.1.2).2 xνμ.2
  -- the perturbation bound `hE`
  have hEv (xν : (ι → ZMod n) × ι) (u : EuclideanSpace ℂ (BondOn (univ : Finset (ι → ZMod n)) κ)) :
      ev xν ((diagonal (fun b : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((ε * (layerScale L k Ω b.1.1.1 ^ 2)⁻¹ : ℝ) : ℂ))).toEuclideanLin u) =
        (ε * (layerScale L k Ω xν.1 ^ 2)⁻¹) • ev xν u := by
    ext i
    simp [hev, euclideanField, mulVec_diagonal, Complex.real_smul]
  have hE : ∀ u : EuclideanSpace ℂ (BondOn (univ : Finset (ι → ZMod n)) κ),
      p ((diagonal (fun b : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((ε * (layerScale L k Ω b.1.1.1 ^ 2)⁻¹ : ℝ) : ℂ))).toEuclideanLin u) ≤
        ε * (q₁ ⊔ q₂) u := by
    intro u
    refine Seminorm.finset_sup_apply_le (mul_nonneg hε (apply_nonneg _ _)) fun xν _ ↦ ?_
    change layerScale L k Ω xν.1 ^ 3 * ‖ev xν _‖ ≤ ε * (q₁ ⊔ q₂) u
    have h2 : layerScale L k Ω xν.1 ^ 2 ≠ 0 := pow_ne_zero 2 (hℓ xν.1).ne'
    rw [hEv, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hε (inv_nonneg.2 (pow_nonneg (hℓ xν.1).le 2)))]
    calc layerScale L k Ω xν.1 ^ 3 * (ε * (layerScale L k Ω xν.1 ^ 2)⁻¹ * ‖ev xν u‖)
        = ε * (layerScale L k Ω xν.1 * ‖ev xν u‖) *
            (layerScale L k Ω xν.1 ^ 2 * (layerScale L k Ω xν.1 ^ 2)⁻¹) := by ring
      _ = ε * (layerScale L k Ω xν.1 * ‖ev xν u‖) := by rw [mul_inv_cancel₀ h2, mul_one]
      _ ≤ ε * (q₁ ⊔ q₂) u := mul_le_mul_of_nonneg_left (hq₁ xν u) hε
  -- the determinants
  have hD : (diagonal (fun b : BondOn (univ : Finset (ι → ZMod n)) κ ↦
      ((ε * (layerScale L k Ω b.1.1.1 ^ 2)⁻¹ : ℝ) : ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.2 fun b ↦
      Complex.zero_le_real.2 (mul_nonneg hε (inv_nonneg.2 (pow_nonneg (hℓ _).le 2)))
  have hTE := hT.add_posSemidef hD
  have hinj := injective_vecMul_levelLineSumMatrix_submatrix (o := o) (κ := κ) hgeom
  have hN := seminorm_one_sub_constrainedMinimizer_inv_add_toEuclideanLin_le hT hTE
    ((levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))
    (hT.isUnit_det_mul_inv_mul_conjTranspose hinj) (hTE.isUnit_det_mul_inv_mul_conjTranspose hinj)
    (q₁ ⊔ q₂) p hB₀ hBε hK (fun u _ ↦ hE u) (WithLp.toLp 2 f)
  -- read off the conclusion
  have hF : 0 ≤ F := (mul_nonneg_iff_of_pos_right (inv_pos.2 (pow_pos (hℓ x) 3))).1
    ((norm_nonneg _).trans (hf x ν))
  have hpF : p (WithLp.toLp 2 f) ≤ F := Seminorm.finset_sup_apply_le hF fun xν _ ↦ by
    change layerScale L k Ω xν.1 ^ 3 * ‖ev xν (WithLp.toLp 2 f)‖ ≤ F
    rw [hev, ← le_div_iff₀' (pow_pos (hℓ xν.1) 3), div_eq_mul_inv]
    exact hf xν.1 xν.2
  have hfin := hN.trans (mul_le_mul_of_nonneg_left hpF (mul_nonneg zero_le_two hB₀))
  refine ⟨?_, fun μ ↦ ?_⟩
  · exact ((le_div_iff₀' (hℓ x)).2 ((hq₁ (x, ν) _).trans hfin)).trans_eq (div_eq_mul_inv _ _)
  · exact ((le_div_iff₀' (pow_pos (hℓ x) 2)).2 ((hq₂ (x, ν) μ _).trans hfin)).trans_eq
      (div_eq_mul_inv _ _)

/-- info:
'LatticeGauge.Multiscale.exists_norm_euclideanField_constrainedGreen_add_mass_mulVec_weighted_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_euclideanField_constrainedGreen_add_mass_mulVec_weighted_le

end LatticeGauge.Multiscale
