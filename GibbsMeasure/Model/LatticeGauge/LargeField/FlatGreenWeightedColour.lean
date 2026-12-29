/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatGreenWeighted
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatCriticalColour
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainSequence

/-!
# The bond-block bounds of the constrained Green operator `G̃` at `U = 1`, every colour

T. Bałaban, CMP 102 (1985) 277 (CMP 102b; local `reference_docs/balaban1985-3`), (158), (165)
(F.md:145), and CMP 99 (1985) 389 (CMP 99b; `balaban1985-2`), the global form (3.47) at
`γ = -3`. At the flat field the constrained Green operator `G̃ = (1 - H 𝒬) 𝒯⁻¹`
(`exists_norm_constrainedGreen_mulVec_weighted_le`, one colour, the axial cell sums) acts on
each colour as the one-colour operator, so its weighted sup bounds hold for the colour vectors of
the bonds (the bond blocks), for every colour type and every averaging `Q'` of the cells with
the kernel of the axial cell sums (the operator `𝒯` reads `Q'` only through that kernel,
`multiscaleOneFormOperator_eq_of_ker`).

* `exists_constrainedGreen_one_kronecker`: `G̃` at `U = 1` is a pair `X ⊗ₖ 1` at two colour types.
* `exists_norm_euclideanField_constrainedGreen_mulVec_weighted_le`: **the bond-block sup → sup
  bounds of `G̃` at `U = 1`**, `|G̃ f|_(-1)`, `|∇ G̃ f|_(-2) ≤ B₀ |f|_(-3)` on the colour vectors,
  uniformly in the volume, the depth, the domains, the axial order, the colour type and the
  averaging `Q'`; `B₀`, `ϱ₀` are those of the one-colour theorem.
* `exists_pos_isCellAverage_layerCellSumMatrix_one`: the averaging hypotheses hold at the axial
  cell sums.
* `exists_norm_euclideanField_constrainedGreen_weighted_le_isDomainSequence`: the same bounds
  at the quantifiers of the lgt leaf `exists_minimalOrbit_and_unique_criticalOrbit` (the tori
  `(ℤ/L^K N)^ι`, Bałaban's domain sequences with cubes `L^m₁` and separation `R L^m₁`, `R ≥ R₁`).

The bond constraint is the line sums `𝒬` of the carrier at `U = 1`, the linear part at `U = 1` of
the print's new average (CMP 98 (1985), (125)). The leaf's data map `mixedData` linearises to the
composite root averages (`iterLinearAverageC`, `fderiv_iterCoarseLogC_zero_apply`), which differ
from the line sums
(`Abelian.unitLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage`,
`Abelian.linearAverageC_unitLoop_ne_zero`, at `d = 2`); the transfer of these bounds to the leaf's
constraint is owed.
-/

@[expose] public section

open Finset Matrix
open scoped Kronecker

namespace LatticeGauge.Multiscale

universe u

section Pairs

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {κ' : Type*} [Fintype κ'] [DecidableEq κ']

attribute [local instance] instDecidableEqLevelBondRows

/-- **The constrained Green operator `G̃ = (1 - H 𝒬) 𝒯⁻¹` at `U = 1` is a pair** `X ⊗ₖ 1` at
`κ` and `κ'` (`𝒯⁻¹`, `H` and the line sums `𝒬` are pairs,
`exists_multiscaleOneFormOperator_one_kronecker`, `exists_flatVariationalH_kronecker`,
`exists_levelLineSumMatrix_one_submatrix_kronecker`). -/
theorem exists_constrainedGreen_one_kronecker (o : List ι) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) :
    ∃ X : Matrix {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))}
        {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))} ℂ,
      ((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω
          (1 : LatticeLink (ι → ZMod n) ι →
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
          (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹).submatrix
          (Equiv.prodSubtypeFstEquivSubtypeProd
            (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
              y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm
          (Equiv.prodSubtypeFstEquivSubtypeProd
            (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
              y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm = X ⊗ₖ 1 ∧
      ((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ' →L[ℂ] EuclideanSpace ℂ κ'))
          (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹
          ((levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ' →L[ℂ] EuclideanSpace ℂ κ'))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ' → _)) *
          (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ' →L[ℂ] EuclideanSpace ℂ κ'))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ' → _)) *
        (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ' →L[ℂ] EuclideanSpace ℂ κ'))
          (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹).submatrix
          (Equiv.prodSubtypeFstEquivSubtypeProd
            (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
              y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm
          (Equiv.prodSubtypeFstEquivSubtypeProd
            (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
              y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm = X ⊗ₖ 1 := by
  have hQ := exists_levelLineSumMatrix_one_submatrix_kronecker (L := L) (k := k) (Ω := Ω)
    (κ := κ) (κ' := κ') univ o
  have hG := exists_kronecker_one_submatrix_inv
    (exists_multiscaleOneFormOperator_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ)
      (κ' := κ') univ o o 1)
  have hH := exists_flatVariationalH_kronecker (ι := ι) (n := n) (κ := κ) (κ' := κ') o L k Ω
  unfold flatVariationalH at hH
  exact exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_sub
    (exists_kronecker_one_submatrix_one (R := ℂ)
      (Equiv.prodSubtypeFstEquivSubtypeProd (β := κ)
        (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))))
      (Equiv.prodSubtypeFstEquivSubtypeProd (β := κ')
        (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n)))))
    (exists_kronecker_one_submatrix_mul hH hQ)) hG

end Pairs

section Uniform

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

attribute [local instance] instDecidableEqLevelBondRows

variable (ι) in
/-- **The bond-block sup → sup bounds of the constrained Green operator at `U = 1`, for every
colour type and every averaging of the cells with the kernel of the axial cell sums** (the
first-order bounds of `G̃ = (1 - H 𝒬) 𝒯⁻¹` that CMP 102b (165) uses, F.md:145, in the global form
(3.47) of CMP 99b at `γ = -3`, read on the colour vectors of the bonds): there are `B₀ ≥ 0` and
`ϱ₀`, depending on `d` and `L` only, such that for every torus side, depth, multiscale geometry
separated by `ϱ ≥ ϱ₀`, complete axial order, colour type `κ`, averaging `Q'` of the cells (lower
bound `γ' > 0`, invertible coarse operator, the kernel of the axial cell sums: the hypotheses of
`exists_blockSchurNorm_constrainedGreen_le`) and `1`-form `f` with `‖f(x, ν)‖ ≤ F ℓ(x)^{-3}`
(colour-vector norms):

  `‖(G̃ f)(x, ν)‖ ≤ B₀ F ℓ(x)^{-1}`, `‖(G̃ f)(x + e_μ, ν) - (G̃ f)(x, ν)‖ ≤ B₀ F ℓ(x)^{-2}`,

`𝒯 = multiscaleOneFormOperator` at `Q'` and `a = 1`, `H = G 𝒬ᴴ (𝒬 G 𝒬ᴴ)⁻¹`, `𝒬` the line sums.
Proof: `𝒯` at `Q'` is `𝒯` at the axial cell sums (`multiscaleOneFormOperator_eq_of_ker`), `G̃` is
a pair `X ⊗ₖ 1` (`exists_constrainedGreen_one_kronecker`), and each bound is the one-colour bound
`exists_norm_constrainedGreen_mulVec_weighted_le` at a one-colour source with the norms of the
colour vectors (`exists_norm_toLp_mulVec_le_of_kronecker`,
`exists_norm_toLp_mulVec_sub_le_of_kronecker`); `B₀`, `ϱ₀` are its constants. -/
theorem exists_norm_euclideanField_constrainedGreen_mulVec_weighted_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) :
    ∃ B₀ ϱ₀ : ℝ, 0 ≤ B₀ ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ]
      (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (γ' : ℝ), 0 < γ' →
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) Q' 1 γ' →
      IsUnit (cornerGreenSq univ L k Ω 1 Q' 1) →
      (∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
        averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) →
    ∀ (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) (F : ℝ),
      (∀ x ν, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        F * (layerScale L k Ω x ^ 3)⁻¹) →
    ∀ (x : ι → ZMod n) (ν : ι),
      ‖euclideanField (fun b ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          Q' (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹
          ((levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
          (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
        (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          Q' (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹) *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        B₀ * F * (layerScale L k Ω x)⁻¹ ∧
      ∀ μ : ι, ‖euclideanField (fun b ↦ (((1 - constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          Q' (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹
          ((levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
          (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
        (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          Q' (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹) *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)
            (x + Pi.single μ 1, ν) -
          euclideanField (fun b ↦ (((1 - constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          Q' (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹
          ((levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
          (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
        (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          Q' (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹) *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        B₀ * F * (layerScale L k Ω x ^ 2)⁻¹ := by
  obtain ⟨B₀, ϱ₀, hB₀, H⟩ := exists_norm_constrainedGreen_mulVec_weighted_le ι hL
  refine ⟨B₀, ϱ₀, hB₀, fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep κ _ _ Q' γ' hγ' hQ hKQ hker f F hf
    x ν ↦ ?_⟩
  have hγ₀ := cellBound_one_pos (ι := ι) (one_pos : (0 : ℝ) < 1)
  have hQa : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hBa := isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQa univ
  rw [multiscaleOneFormOperator_eq_of_ker hgeom hQ.supp hQa.supp univ (fun x _ ↦ mem_univ _)
    (isUnit_multiscaleOperatorOn hgeom zero_le_one hγ' hQ univ) hKQ hBa
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hBa) hker]
  have hM := exists_constrainedGreen_one_kronecker (ι := ι) (n := n) (κ := κ) (κ' := Unit)
    o L k Ω
  have HU := H ϱ hϱ n k Ω o hgeom ho ho' hsep
  refine ⟨?_, fun μ ↦ ?_⟩
  · obtain ⟨f₀, hf₀, hle⟩ := exists_norm_toLp_mulVec_le_of_kronecker hM f
      ⟨(x, ν), Or.inl (mem_univ _)⟩
    exact hle.trans (HU (fun b ↦ f₀ ⟨b.1.1, b.2⟩) F
      (fun x' ν' ↦ (hf₀ _).trans_le (hf x' ν')) x ν).1
  · obtain ⟨f₀, hf₀, hle⟩ := exists_norm_toLp_mulVec_sub_le_of_kronecker hM f
      ⟨(x + Pi.single μ 1, ν), Or.inl (mem_univ _)⟩ ⟨(x, ν), Or.inl (mem_univ _)⟩
    exact hle.trans ((HU (fun b ↦ f₀ ⟨b.1.1, b.2⟩) F
      (fun x' ν' ↦ (hf₀ _).trans_le (hf x' ν')) x ν).2 μ)

/-- **Witness of the averaging hypotheses of
`exists_norm_euclideanField_constrainedGreen_mulVec_weighted_le`**: at every multiscale geometry,
complete axial order and colour type, the axial cell sums at `U = 1` are an averaging of the cells
with a positive lower bound, their coarse operator is invertible, and they have their own kernel. -/
theorem exists_pos_isCellAverage_layerCellSumMatrix_one [Nonempty ι] {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {o : List ι} (hgeom : IsMultiscaleGeometry L k Ω)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (κ : Type*) [Fintype κ] [DecidableEq κ] :
    ∃ γ' : ℝ, 0 < γ' ∧
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (layerCellSumMatrix o L k Ω 1) 1 γ' ∧
      IsUnit (cornerGreenSq univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (layerCellSumMatrix o L k Ω 1) 1) := by
  have hγ₀ := cellBound_one_pos (ι := ι) (one_pos : (0 : ℝ) < 1)
  have hQa : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  exact ⟨_, hγ₀, hQa, isUnit_cornerGreenSq_layerCellSumMatrix univ
    (isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQa univ)⟩

variable (ι) in
/-- **The bond-block sup → sup bounds of `G̃` at `U = 1` on the leaf's tori and domain sequences**
(the form of `exists_norm_euclideanField_constrainedGreen_mulVec_weighted_le` at the quantifiers of
the lgt leaf `exists_minimalOrbit_and_unique_criticalOrbit`, CMP 102b (1), CMP 99 (1.3)–(1.4)):
there are `B₀ ≥ 0` and `R₁`, depending on `d` and `L` only, such that on every torus `(ℤ/L^K N)^ι`,
for every cube side `L^m₁`, every `R = L^r ≥ R₁` and every domain sequence with cubes of side `L^m₁`
and separation `R L^m₁` (`IsDomainSequence`), complete axial order, colour type, averaging `Q'` of
the cells with the kernel of the axial cell sums and `1`-form `f` with `‖f(x, ν)‖ ≤ F ℓ(x)^{-3}`,
`‖(G̃ f)(x, ν)‖ ≤ B₀ F ℓ(x)^{-1}` and `‖(G̃ f)(x + e_μ, ν) - (G̃ f)(x, ν)‖ ≤ B₀ F ℓ(x)^{-2}`. `R₁`
does not depend on `m₁` (it is `⌈ϱ₀⌉`, `ϱ₀` of the general form); the leaf's domains after `k ≤ K`
steps, `LargeField.truncatedDomains Ω k`, are a domain sequence with the same parameters
(`LargeField.isDomainSequence_truncatedDomains`), hence an instance. -/
theorem exists_norm_euclideanField_constrainedGreen_weighted_le_isDomainSequence
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∃ R₁ : ℕ, ∀ (m₁ N : ℕ) [NeZero N] (K r : ℕ), R₁ ≤ L ^ r →
    ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)),
      IsDomainSequence L N K (L ^ m₁) ((L ^ r * L ^ m₁ : ℕ) : ℝ) Ω →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ]
      (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
      (γ' : ℝ), 0 < γ' → IsCellAverage L K Ω (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) Q' 1 γ' →
      IsUnit (cornerGreenSq univ L K Ω 1 Q' 1) →
      (∀ l, averageOn univ L K Ω Q' *ᵥ l = 0 ↔
        averageOn univ L K Ω (layerCellSumMatrix o L K Ω 1) *ᵥ l = 0) →
    ∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (F : ℝ),
      (∀ x ν, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        F * (layerScale L K Ω x ^ 3)⁻¹) →
    ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField (fun b ↦ (((1 - constrainedMinimizer
          (multiscaleOneFormOperator univ L K Ω (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          Q' (levelLineSumMatrix univ o L K Ω 1) 1)⁻¹
          ((levelLineSumMatrix univ o L K Ω (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          (levelLineSumMatrix univ o L K Ω (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
        (multiscaleOneFormOperator univ L K Ω (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          Q' (levelLineSumMatrix univ o L K Ω 1) 1)⁻¹) *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        B₀ * F * (layerScale L K Ω x)⁻¹ ∧
      ∀ μ : ι, ‖euclideanField (fun b ↦ (((1 - constrainedMinimizer
          (multiscaleOneFormOperator univ L K Ω (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          Q' (levelLineSumMatrix univ o L K Ω 1) 1)⁻¹
          ((levelLineSumMatrix univ o L K Ω (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          (levelLineSumMatrix univ o L K Ω (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
        (multiscaleOneFormOperator univ L K Ω (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          Q' (levelLineSumMatrix univ o L K Ω 1) 1)⁻¹) *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)
            (x + Pi.single μ 1, ν) -
          euclideanField (fun b ↦ (((1 - constrainedMinimizer
          (multiscaleOneFormOperator univ L K Ω (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          Q' (levelLineSumMatrix univ o L K Ω 1) 1)⁻¹
          ((levelLineSumMatrix univ o L K Ω (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          (levelLineSumMatrix univ o L K Ω (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
        (multiscaleOneFormOperator univ L K Ω (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          Q' (levelLineSumMatrix univ o L K Ω 1) 1)⁻¹) *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        B₀ * F * (layerScale L K Ω x ^ 2)⁻¹ := by
  obtain ⟨B₀, ϱ₀, hB₀, H⟩ :=
    exists_norm_euclideanField_constrainedGreen_mulVec_weighted_le ι hL
  refine ⟨B₀, hB₀, ⌈ϱ₀⌉₊, fun m₁ N _ K r hr Ω hΩ ↦ ?_⟩
  have hϱ : ϱ₀ ≤ ((L ^ r * L ^ m₁ : ℕ) : ℝ) := (Nat.le_ceil ϱ₀).trans
    (Nat.cast_le.2 (hr.trans (Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos L) m₁))))
  exact fun o ho ho' ↦ H _ hϱ (towerSize L N K) K Ω o hΩ.isMultiscaleGeometry ho ho'
    hΩ.separated_of_one_le

end Uniform

/-- info:
'LatticeGauge.Multiscale.exists_constrainedGreen_one_kronecker'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_constrainedGreen_one_kronecker

/-- info:
'LatticeGauge.Multiscale.exists_norm_euclideanField_constrainedGreen_mulVec_weighted_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_euclideanField_constrainedGreen_mulVec_weighted_le

/-- info:
'LatticeGauge.Multiscale.exists_pos_isCellAverage_layerCellSumMatrix_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_pos_isCellAverage_layerCellSumMatrix_one

/-- info:
'LatticeGauge.Multiscale.exists_norm_euclideanField_constrainedGreen_weighted_le_isDomainSequence'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_euclideanField_constrainedGreen_weighted_le_isDomainSequence

end LatticeGauge.Multiscale
