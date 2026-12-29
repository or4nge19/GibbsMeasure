/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedMinimizerPointwise
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalRegularity
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizerGauge
public import GibbsMeasure.Model.LatticeGauge.MultiscaleObservation

/-!
# The flat variational operator `H` of CMP 102b §C

T. Bałaban, *The variational problem and background fields in renormalization group method for
lattice gauge theories*, CMP 102 (1985) 277 (CMP 102b; local `reference_docs/balaban1985-3`), §C
(C.md:7–11): "The operators `Δ`, `Q` and `R` define the operator `H`. … it is an operator defined
on configurations `B` and giving a minimum of the quadratic form `½ ⟨A, Δ A⟩` under the
restrictions `L^j η Q_j A = B` on `Λ_j`, `j = 0, 1, …, k`, `R D* A = 0`. Thus it has the following
properties `L^j η Q_j H B = B` on `Λ_j`, `R D* H B = 0`". In §F (F.md:101: "all the operators in
this section are taken without any external gauge field configuration (or alternatively with the
configuration equal to 1)") it is the flat operator, on the torus `(ℤ/n)^ι` at `η = 1`: `½ Δ` is
the curl form `½ C* C` (`Δ₁`), `Q` the carrier's line sums on the bonds of the levels
(`levelLineSumMatrix`; Bałaban's average is `m^{-d}` times it, CMP 102b (154)–(156)), `D` the flat
differences and `R` the Landau projection of the flat axial cell sum.

## Main statements

* `multiscaleOneFormOperator_one_eq_gaugeForm`: the operator of the `1`-forms of the torus is the
  gauge-fixed form `Δ₁ + D R D* + Q* W Q` of `Matrix.isLeast_dotProduct_mulVec_constrainedMinimizer
  _of_gauge`, read on the `1`-form coordinates.
* `isLeast_constrainedMinimizer_multiscaleOneFormOperator_one`: **CMP 102b C.md:7–11 at `U = 1`**:
  if `T` is positive definite, `H = G Q* (Q G Q*)⁻¹`, `G = T⁻¹`, satisfies `Q H B = B` and
  `R D* H B = 0`, and `H B` is the unique minimiser of `A* Δ₁ A` under the two restrictions (the
  gauge property `R D* G Q* = 0` is rs17 (7.7),
  `landau_mul_torusDiff_conjTranspose_mul_inv_mul_levelLineSum_conjTranspose`).
* `posDef_multiscaleOneFormOperator_one_of_unit`: `T` at `κ` colours is positive definite if it
  is at one colour (`T = T₀ ⊗ₖ 1`, `exists_multiscaleOneFormOperator_one_kronecker`).
* `exists_posDef_multiscaleOneFormOperator_one`: `T` is positive definite for domains separated
  by `ϱ ≥ ϱ₀`, uniformly in the volume, the depth, the domains and the colour type.
* `exists_norm_euclideanField_le_sum_of_isMinimizer_of_lt`: **CMP 102b (161), first line**
  (F.md:123), at the variational `H`, on tori with `3 L^k < n`: `∃ B₀ ≥ 0, δ₀ > 0, ϱ₀`, uniformly
  in the volume, the depth, the domains and the colour type, `|HB|, ℓ |∇HB|, ℓ² |∂*∂HB|,
  ℓ² |ΔHB| ≤ B₀ ∑_c e^{-δ₀ D(y, c₋)} m_c^{-1} |B'(c)|`, `B' = m^{-d} B` (from rs17 (27.13),
  `exists_norm_euclideanField_constrainedMinimizer_mulVec_le_sum`, at fixed rates).
* **The variational `H` under finite covers of the torus** (`(ℤ/n)^ι → (ℤ/m)^ι`, `m ∣ n`, the
  pulled-back domains): the flat curl, differences, line sums and their adjoints commute with the
  pullback (`covariantCurlMatrix_one_torusReduce_mulVec`,
  `conjTranspose_covariantCurlMatrix_one_torusReduce_mulVec`,
  `torusDiffMatrix_submatrix_one_torusReduce_mulVec`, `levelLineSumMatrix_one_torusReduce_mulVec`,
  `conjTranspose_levelLineSumMatrix_one_torusReduce_mulVec`, the image bond
  `levelBondReduce`), hence the operator of the `1`-forms
  (`multiscaleOneFormOperator_one_torusReduce_mulVec`) and the variational `H`
  (`constrainedMinimizer_multiscaleOneFormOperator_one_torusReduce_mulVec`: `H̃ (B ∘ π) =
  (H B) ∘ π`); the kernel sum of (161) on the cover is at most `q^d` times the one on the base
  (`sum_levelBondReduce_mul_exp_le`).
* `exists_norm_euclideanField_le_sum_of_isMinimizer`: **CMP 102b (161), first line, at the
  variational `H`, on every torus** (the fourfold cover removes `3 L^k < n`; `B₀` becomes
  `4^d B₀`).
* `sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale`: the count (162) over the coarse bonds,
  with the gain `ℓ(x)⁻¹` of the scale of the site; `sum_inv_mul_exp_neg_layerDist_anchor_le` is
  its scale-free form.
* `flatVariationalH`, `flatLandauCodiff`, `exists_norm_flatVariationalH_le`: the variational `H`
  and the Landau rows `R D*` as matrices and **(161) as a kernel bound at one colour**: `Q H = 1`,
  `R D* H = 0`,
  `|H((x, ν), c)| ≤ B₀ m_c^{-d} e^{-δ₀ D(y, c₋)} m_c⁻¹`, and the same times `ℓ(x)⁻¹` for its first
  differences (the operator bound in the layered norm on the tower:
  `exists_rightInverse_towerFlatVariationalH`, RetainedConstraintScale).
* `inv_mul_norm_levelLineSumMatrix_one_mulVec_le`: **the data bound (155) from (152) and (156)**:
  the line sums `B = Q A` of a `1`-form with `|A| ≤ c ℓ⁻¹` satisfy `m_c^{-d} |B(c)| ≤ L c` on
  every bond of the levels (the outer-source data hypothesis of the reduction of (164) for the
  data of a Landau representative); witness `norm_euclideanField_zero_le`.
* `exists_le_quarter_mul_max_of_isMinimizer`: **reduction of CMP 102b (164)** at the variational
  `H` to the data bounds (160) and (155) (`le_quarter_mul_max_of_kernel_sum`); witness of its data
  hypotheses `kernelData_hypotheses_zero`.

Not here (Divergences E2-ROUTE): the data bound (160) (L1) and the Landau representative of
CMP 99a Theorem 2 at `U₀ = 1` on the cube tower ((152), (156); L2), whose data satisfy (155) by
`inv_mul_norm_levelLineSumMatrix_one_mulVec_le`.
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace LatticeGauge.Multiscale

universe u

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The flat gauge field. -/
local notation "𝟙" => (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))

attribute [local instance] instDecidableEqLevelBondRows

/-! ### The variational `H` at one geometry -/

section OneGeometry

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {o : List ι} {a : ℝ}
  {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {γ : ℝ}

/-- The flat curl form `½ C* C` on the `1`-forms of the torus (Bałaban's `½ Δ` at `U = 1`). -/
local notation "Δ₁" => Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
  ((covariantCurlMatrix (Pi.single · 1) 𝟙)ᴴ * covariantCurlMatrix (Pi.single · 1) 𝟙))
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) Subtype.val

/-- The flat differences read on the `1`-form coordinates of the torus. -/
local notation "𝒟" => Matrix.submatrix (torusDiffMatrix 𝟙)
  (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
  (Subtype.val : {x : (ι → ZMod n) × κ // Prod.fst x ∈ (univ : Finset (ι → ZMod n))} →
    (ι → ZMod n) × κ)

/-- The flat Landau projection of the axial cell sum. -/
local notation "ℛ₀" => multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1

/-- The flat line sums read on the `1`-forms of the torus. -/
local notation "𝒬₁" => Matrix.submatrix (levelLineSumMatrix univ o L k Ω 𝟙) id
  (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)

/-- The operator of the `1`-forms of the torus. -/
local notation "𝒯" =>
  multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a

/-- **The operator of the `1`-forms of the torus is the gauge-fixed form** `Δ₁ + D R D* + Q* W Q`
read on the `1`-form coordinates (`W` the level weights), for every averaging `Q'` of the cells
with the kernel of the axial cell sum. -/
theorem multiscaleOneFormOperator_one_eq_gaugeForm [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (ha : 0 ≤ a)
    (hγ : 0 < γ) (hQ : IsCellAverage L k Ω 𝟙 Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 𝟙 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 𝟙) *ᵥ l = 0) :
    𝒯 = Δ₁ + 𝒟 * ℛ₀ * (𝒟)ᴴ + (𝒬₁)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) * 𝒬₁ := by
  rw [multiscaleOneFormOperator_one_eq_submatrix hgeom ho ho' ha hγ hQ hKQ hker]
  rfl

/-- **The variational `H` of CMP 102b §C at `U = 1`** (C.md:7–11: "an operator defined on
configurations `B` and giving a minimum of the quadratic form `½ ⟨A, Δ A⟩` under the restrictions
`L^j η Q_j A = B` on `Λ_j`, `j = 0, 1, …, k`, `R D* A = 0`. Thus it has the following properties
`L^j η Q_j H B = B` on `Λ_j`, `R D* H B = 0`"), on the torus at `η = 1`, with the carrier's line
sums `Q` (Bałaban's `L^j η Q_j` up to the scales of (154)–(156),
`Matrix.constrainedMinimizer_mul_left`): if the operator `T` of the `1`-forms is positive definite
(`posDef_multiscaleOneFormOperator_one`, `exists_posDef_multiscaleOneFormOperator_one`), then
`H = G Q* (Q G Q*)⁻¹`, `G = T⁻¹`, satisfies `Q H B = B` and `R D* H B = 0`, `H B` minimises
`A* Δ₁ A` (`Δ₁ = ½ C* C`) on `{A | Q A = B, R D* A = 0}`, and it is the only minimiser there. The
gauge property `R D* G Q* = 0` is rs17 (7.7) (CMP 96 (2.34)),
`landau_mul_torusDiff_conjTranspose_mul_inv_mul_levelLineSum_conjTranspose`. -/
theorem isLeast_constrainedMinimizer_multiscaleOneFormOperator_one [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (ha : 0 ≤ a)
    (hγ : 0 < γ) (hQ : IsCellAverage L k Ω 𝟙 Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 𝟙 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 𝟙) *ᵥ l = 0) (hT : (𝒯).PosDef)
    (B : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) :
    (𝒬₁ *ᵥ (constrainedMinimizer (𝒯)⁻¹ 𝒬₁ *ᵥ B) = B ∧
      ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ (constrainedMinimizer (𝒯)⁻¹ 𝒬₁ *ᵥ B)) = 0) ∧
    IsLeast ((fun A ↦ star A ⬝ᵥ Δ₁ *ᵥ A) '' {A | 𝒬₁ *ᵥ A = B ∧ ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ A) = 0})
      (star (constrainedMinimizer (𝒯)⁻¹ 𝒬₁ *ᵥ B) ⬝ᵥ Δ₁ *ᵥ (constrainedMinimizer (𝒯)⁻¹ 𝒬₁ *ᵥ B)) ∧
    ∀ A, 𝒬₁ *ᵥ A = B → ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ A) = 0 →
      star A ⬝ᵥ Δ₁ *ᵥ A =
        star (constrainedMinimizer (𝒯)⁻¹ 𝒬₁ *ᵥ B) ⬝ᵥ Δ₁ *ᵥ (constrainedMinimizer (𝒯)⁻¹ 𝒬₁ *ᵥ B) →
      A = constrainedMinimizer (𝒯)⁻¹ 𝒬₁ *ᵥ B := by
  have h77 := landau_mul_torusDiff_conjTranspose_mul_inv_mul_levelLineSum_conjTranspose hgeom ho
    ho' ha hγ hQ hKQ hker hT.isUnit
  have hMeq := multiscaleOneFormOperator_one_eq_gaugeForm hgeom ho ho' ha hγ hQ hKQ hker
  rw [hMeq] at hT h77 ⊢
  exact isLeast_dotProduct_mulVec_constrainedMinimizer_of_gauge hT
    (injective_vecMul_levelLineSumMatrix_submatrix hgeom) h77 B

/-- **A minimiser of the flat variational problem is `H B`** (the uniqueness clause of
`isLeast_constrainedMinimizer_multiscaleOneFormOperator_one`): if `T` is positive definite, every
`A` with `Q A = B`, `R D* A = 0` and `A* Δ₁ A ≤ A'* Δ₁ A'` for all such `A'` is
`H B = G Q* (Q G Q*)⁻¹ B`. -/
theorem eq_constrainedMinimizer_of_isMinimizer [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (ha : 0 ≤ a)
    (hγ : 0 < γ) (hQ : IsCellAverage L k Ω 𝟙 Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 𝟙 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 𝟙) *ᵥ l = 0) (hT : (𝒯).PosDef)
    {B : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ}
    {A : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ} (hA : 𝒬₁ *ᵥ A = B)
    (hRA : ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ A) = 0)
    (hmin : ∀ A', 𝒬₁ *ᵥ A' = B → ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ A') = 0 →
      star A ⬝ᵥ Δ₁ *ᵥ A ≤ star A' ⬝ᵥ Δ₁ *ᵥ A') :
    A = constrainedMinimizer (𝒯)⁻¹ 𝒬₁ *ᵥ B := by
  obtain ⟨⟨hH, hRH⟩, hlst, huniq⟩ := isLeast_constrainedMinimizer_multiscaleOneFormOperator_one
    hgeom ho ho' ha hγ hQ hKQ hker hT B
  exact huniq A hA hRA (le_antisymm (hmin _ hH hRH) (hlst.2 ⟨A, ⟨hA, hRA⟩, rfl⟩))

/-- **The flat operator of the `1`-forms is positive definite at `κ` colours if it is at one
colour**: at `U = 1` with the axial cell sum, `T` relabelled is `T₀ ⊗ₖ 1` for every colour type
(`exists_multiscaleOneFormOperator_one_kronecker`), and `T₀ ⊗ₖ 1_Unit` restricts to `T₀`. -/
theorem posDef_multiscaleOneFormOperator_one_of_unit (o o' : List ι) (a : ℝ)
    (h : (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o' L k Ω 1) a).PosDef) :
    (multiscaleOneFormOperator univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙)
      (levelLineSumMatrix univ o' L k Ω 𝟙) a).PosDef := by
  obtain ⟨X, hX, hX'⟩ := exists_multiscaleOneFormOperator_one_kronecker (L := L) (k := k)
    (Ω := Ω) (κ := κ) (κ' := Unit) univ o o' a
  have h1 : (X ⊗ₖ (1 : Matrix Unit Unit ℂ)).PosDef := hX' ▸ h.submatrix (Equiv.injective _)
  have h2 : X.PosDef := by
    have h3 := h1.submatrix (e := fun y ↦ (y, ())) fun y y' hy ↦ congrArg Prod.fst hy
    convert h3 using 1
    ext y y'
    simp
  set e := Equiv.prodSubtypeFstEquivSubtypeProd (β := κ)
    (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
      y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))) with he
  have h4 : ((X ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix e e).PosDef :=
    (h2.kronecker PosDef.one).submatrix e.injective
  rw [← hX, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at h4
  exact h4

end OneGeometry

/-! ### Uniform positivity -/

variable (ι) in
/-- **The flat operator of the `1`-forms is positive definite, uniformly** in the volume, the
depth, the domains and the colour type, for domains separated by `ϱ ≥ ϱ₀`: the gauge-fixed
coercivity at one colour (`exists_sum_mul_norm_sq_le_gaugeFixed_one`,
`posDef_multiscaleOneFormOperator_one`) transferred to `κ` colours
(`posDef_multiscaleOneFormOperator_one_of_unit`). -/
theorem exists_posDef_multiscaleOneFormOperator_one [Nonempty ι] {L : ℕ} (hL : 1 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ],
      (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a).PosDef := by
  obtain ⟨K, ϱ₀, hK, H⟩ := exists_sum_mul_norm_sq_le_gaugeFixed_one ι Unit hL ha
  refine ⟨ϱ₀, fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep κ _ _ ↦ ?_⟩
  refine posDef_multiscaleOneFormOperator_one_of_unit o o a ?_
  have hQ₀ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have hB₀ := isUnit_multiscaleOperatorOn hgeom ha.le (cellBound_one_pos (ι := ι) ha) hQ₀ univ
  exact posDef_multiscaleOneFormOperator_one hgeom ho ho' ha hK
    (H n k Ω o hgeom ho ho' ϱ hϱ hsep) (cellBound_one_pos ha) hQ₀
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hB₀) fun _ ↦ Iff.rfl

/-! ### Two limits in the separation -/

/-- `c₁ (l / (ϱ - 1)) ≤ c₂` for every large `ϱ`, if `c₂ > 0`. -/
theorem eventually_mul_div_sub_one_le (c₁ l : ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    ∀ᶠ ϱ in atTop, c₁ * (l / (ϱ - 1)) ≤ c₂ := by
  have hg : Tendsto (fun ϱ : ℝ ↦ ϱ - 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b + 1, fun x hx ↦ by linarith⟩
  have h : Tendsto (fun ϱ : ℝ ↦ c₁ * (l / (ϱ - 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := l)).div_atTop hg |>.const_mul c₁
  exact h.eventually (ge_mem_nhds hc₂)

/-- `c₁ ≤ c₂ (ϱ - 1)` for every large `ϱ`, if `c₂ > 0`. -/
theorem eventually_le_mul_sub_one (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    ∀ᶠ ϱ in atTop, c₁ ≤ c₂ * (ϱ - 1) := by
  refine eventually_atTop.2 ⟨c₁ / c₂ + 1, fun ϱ hϱ ↦ ?_⟩
  have h : c₁ / c₂ ≤ ϱ - 1 := by linarith
  have hc : c₂ ≠ 0 := hc₂.ne'
  calc c₁ = c₂ * (c₁ / c₂) := by field_simp
    _ ≤ c₂ * (ϱ - 1) := mul_le_mul_of_nonneg_left h hc₂.le

/-! ### CMP 102b (161) at the variational `H` -/

variable (ι) in
/-- **CMP 102b (161), first line, at the variational `H`** (F.md:123: "`|HB|, |∇^η HB|,
|∂^{η*} ∂^η HB|, |Δ^η HB| ≤ B₀ ∑_{c ∈ ℭ_k} e^{-δ₀ d(y₁, c₋)} (L^{j(c)} η)^{-1} |B(c)|`"), with
`H` the operator of C.md:7–11 at `U = 1` (F.md:101), on the torus `(ℤ/n)^ι` at `η = 1`: there
are `B₀ ≥ 0`, `δ₀ > 0` and `ϱ₀` such that for domains separated by `ϱ ≥ ϱ₀`, every number of
colours and every `B`, any minimiser `A` of `½ ⟨A, Δ A⟩ = A* Δ₁ A` under `Q A = B`, `R D* A = 0`
(it exists and is `H B`, `isLeast_constrainedMinimizer_multiscaleOneFormOperator_one`) has, at
every bond `(x, ν')`,
  `|A|, ℓ(x) |∇A|, ℓ(x)² |½ C* C A|, ℓ(x)² |(½ C* C + D D*) A| ≤
    B₀ ∑_c m_c^{-d} e^{-δ₀ D(y, c₋)} m_c^{-1} ‖B(c)‖`,
`m_c = L^{j(c)}`, `ℓ(x) ≥ 1` the scale of `x` (`one_le_layerScale`), `y` the corner of `x`,
`c₋` the end of `c` in its layer and `‖B(c)‖` the norm of the colour vector. With Bałaban's
normalisation of the averages (`m^{-d}` times the carrier's line sums, (154)–(156)) his data are
`B' = m^{-d} B`, so `m_c^{-d} ‖B(c)‖ = |B'(c)|`; `∂^{η*} ∂^η = ½ C* C` and `Δ^η = ½ C* C + D D*`
at `U = 1`. The factors `ℓ(x)^{-1}`, `ℓ(x)^{-2}` are the scale factors of C.md:13 ("`|∇ H B| ≤
B₀ (L^j η)^{-2} |B|` on `Ω_j`"); dropping them (`ℓ(x) ≥ 1`) gives the printed line. Proof: the
minimiser is `H B` (`eq_constrainedMinimizer_of_isMinimizer`, `T` positive definite by
`exists_posDef_multiscaleOneFormOperator_one`), and the explicit bounds
`exists_norm_euclideanField_constrainedMinimizer_mulVec_le_sum` (rs17 (27.13)) at the axial cell
sum, `a = 1`, with the rates `ν = min λ λ_K / 4`, `μ = t` the smallest admissible and the
separation large. The torus side `3 L^k < n` is that of
`exists_norm_euclideanField_constrainedMinimizer_mulVec_le_sum`; the source has no torus, and the
side is removed by a fourfold cover in `exists_norm_euclideanField_le_sum_of_isMinimizer`. -/
theorem exists_norm_euclideanField_le_sum_of_isMinimizer_of_lt [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ B₀ δ₀ ϱ₀ : ℝ, 0 ≤ B₀ ∧ 0 < δ₀ ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] [Nonempty κ]
      (B : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ)
      (A : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ),
      (levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val *ᵥ A = B →
      multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *ᵥ
        (((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix Subtype.val
            Subtype.val)ᴴ *ᵥ A) = 0 →
      (∀ A' : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
        (levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val *ᵥ A' = B →
        multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *ᵥ
          (((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix Subtype.val
              Subtype.val)ᴴ *ᵥ A') = 0 →
        star A ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
            Subtype.val Subtype.val *ᵥ A) ≤
        star A' ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
            Subtype.val Subtype.val *ᵥ A')) →
    ∀ (x : ι → ZMod n) (ν' : ι),
      ‖euclideanField (fun b ↦ A ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * √(∑ i, ‖B (c, i)‖ ^ 2) ∧
      (∀ μ' : ι, ‖euclideanField (fun b ↦ A ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ' 1, ν') -
          euclideanField (fun b ↦ A ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          B₀ * (layerScale L k Ω x)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * √(∑ i, ‖B (c, i)‖ ^ 2)) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)) *ᵥ
        fun b ↦ A ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          B₀ * (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * √(∑ i, ‖B (c, i)‖ ^ 2) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ) *ᵥ
        fun b ↦ A ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          B₀ * (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * √(∑ i, ‖B (c, i)‖ ^ 2) := by
  obtain ⟨γ, c_p, δ_p, c_g, c_K, lam, lamK, ϱ₁, hγ, -, hδp, -, hcK, hlam, hlamK, -, H⟩ :=
    exists_norm_euclideanField_constrainedMinimizer_mulVec_le_sum ι hL one_pos
  obtain ⟨ϱP, HP⟩ := exists_posDef_multiscaleOneFormOperator_one ι (by omega : 1 ≤ L) one_pos
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hl := layerSumConst_nonneg (Fintype.card ι) L
  set ν : ℝ := min lam lamK / 4 with hν
  have hν0 : 0 < ν := div_pos (lt_min hlam hlamK) four_pos
  have hν1 : 4 * ν ≤ lam := by rw [hν]; linarith only [min_le_left lam lamK]
  have hν2 : 4 * ν ≤ lamK := by rw [hν]; linarith only [min_le_right lam lamK]
  set T₃ : ℝ := γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
    (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν) +
      1 * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
        Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2)))
  have hT₃ : 0 < T₃ := div_pos hγ (mul_pos (mul_pos (by norm_num) (mul_pos (Real.exp_pos _)
    (add_pos (mul_pos two_pos hd) (div_pos two_pos hν0)))) (add_pos_of_pos_of_nonneg one_pos
      (add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hcK (hl ν))) (by positivity))))
  set T₄ : ℝ := √(γ / (8 * (2 * Fintype.card ι * Real.exp 1)))
  have hT₄ : 0 < T₄ := Real.sqrt_pos.2 (div_pos hγ (mul_pos (by norm_num)
    (mul_pos (mul_pos two_pos hd) (Real.exp_pos 1))))
  set t : ℝ := min (min (ν / 4) (δ_p / 8)) (min (min 1 (ν / 2)) (min T₃ T₄))
  have ht0 : 0 < t := lt_min (lt_min (div_pos hν0 four_pos) (div_pos hδp (by norm_num)))
    (lt_min (lt_min one_pos (half_pos hν0)) (lt_min hT₃ hT₄))
  have ht1 : t ≤ ν / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have ht2 : t ≤ δ_p / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have ht3 : t ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht4 : t ≤ ν / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht5 : t ≤ T₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht6 : t ≤ T₄ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set X : ℝ := 8 * (4 * oneFormLiftConst (Fintype.card ι) + 1) *
    (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
      Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
      (2 / γ * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L (t / 2)))
  have hX : 0 < X := mul_pos (mul_pos (by norm_num)
    (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (oneFormLiftConst_nonneg _)) one_pos))
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (div_pos two_pos hγ).le (Real.exp_pos _).le) (hl _))))
  set Mn : ℝ := min (t / 2 / 2) (t / 2 / X)
  have hMn : 0 < Mn := lt_min (half_pos (half_pos ht0)) (div_pos (half_pos ht0) hX)
  set M' : ℝ := min (t / 8) (Mn / 2)
  have hM' : 0 < M' := lt_min (div_pos ht0 (by norm_num)) (half_pos hMn)
  have hev : ∀ᶠ ϱ in atTop, ϱ₁ ≤ ϱ ∧ ϱP ≤ ϱ ∧ Real.log L / (ϱ - 1) ≤ ν ∧
      ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ_p / 2 ∧
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ t / 4 ∧
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) ∧
      2 * Fintype.card ι * Real.log L ≤ t / 8 / 2 * (ϱ - 1) ∧ 4 * Fintype.card ι * L ≤ ϱ ∧
      2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) ∧
      |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤ Mn / 2 ∧
      8 * (Real.log L / (ϱ - 1)) ≤ M' ∧
      2 * Fintype.card ι * Real.log L ≤ M' / 2 / 2 * (ϱ - 1) :=
    (eventually_ge_atTop ϱ₁).and ((eventually_ge_atTop ϱP).and
      (((eventually_mul_div_sub_one_le 1 (Real.log L) hν0).mono fun _ h ↦ by
        rwa [one_mul] at h).and
      ((eventually_mul_div_sub_one_le _ _ (half_pos hδp)).and
      ((eventually_mul_div_sub_one_le _ _ (div_pos ht0 four_pos)).and
      ((eventually_le_mul_sub_one _ (half_pos hν0)).and
      ((eventually_le_mul_sub_one _ (half_pos (div_pos ht0 (by norm_num)))).and
      ((eventually_ge_atTop _).and
      ((eventually_le_mul_sub_one _ (half_pos (half_pos ht0))).and
      ((eventually_mul_div_sub_one_le _ _ (half_pos hMn)).and
      ((eventually_mul_div_sub_one_le _ _ hM').and
      (eventually_le_mul_sub_one _ (half_pos (half_pos hM')))))))))))))
  obtain ⟨ϱ₂, hϱ₂⟩ := eventually_atTop.1 hev
  set K₁ : ℝ := (2 * (L : ℝ) ^ Fintype.card ι * Real.exp (t / 8 * (4 * Fintype.card ι * L + 4)) *
    (c_p * (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
      (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
        layerSumConst (Fintype.card ι) L t ^ 2 +
        8 * Fintype.card ι * 1 * Real.exp (2 * t * (4 * Fintype.card ι * L + 4)) + 1) *
      layerSumConst (Fintype.card ι) L (t / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
      layerSumConst (Fintype.card ι) L (t / 8))) *
    (2 * (4 * oneFormLiftConst (Fintype.card ι) + 1) *
      (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
    (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (M' / 2))
  set K₃ : ℝ := 2 * (L : ℝ) ^ Fintype.card ι * Real.exp (t / 8 * (4 * Fintype.card ι * L + 4)) *
    (2 * (4 * oneFormLiftConst (Fintype.card ι) + 1) *
      (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| + 1) * (L : ℝ) ^ 2 *
    (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (M' / 2))
  set K₄ : ℝ := (2 * (L : ℝ) ^ Fintype.card ι * Real.exp (t / 8 * (4 * Fintype.card ι * L + 4)) *
    (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
      (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
        layerSumConst (Fintype.card ι) L t ^ 2 +
        8 * Fintype.card ι * 1 * Real.exp (2 * t * (4 * Fintype.card ι * L + 4)) + 1) *
      layerSumConst (Fintype.card ι) L (t / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)))) *
    (2 * (4 * oneFormLiftConst (Fintype.card ι) + 1) *
      (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
    (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (M' / 2))
  refine ⟨max 0 (max (max K₁ K₃) K₄), M' / 4, ϱ₂, le_max_left _ _, div_pos hM' four_pos,
    fun ϱ hϱ n _ k Ω o hgeom ho ho' h3 hsep κ _ _ _ B A hA hRA hmin x ν' ↦ ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := hϱ₂ ϱ hϱ
  have hQ₀ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hγ₀ := cellBound_one_pos (ι := ι) (one_pos : (0 : ℝ) < 1)
  have hKQ₀ := isUnit_cornerGreenSq_layerCellSumMatrix univ
    (isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQ₀ univ)
  have hAeq := eq_constrainedMinimizer_of_isMinimizer hgeom ho ho' zero_le_one hγ₀ hQ₀ hKQ₀
    (fun _ ↦ Iff.rfl) (HP ϱ e2 n k Ω o hgeom ho ho' hsep κ) hA hRA hmin
  subst hAeq
  have H' := H ν t ϱ t hν0 hν1 hν2 ht0 (by linarith only [ht1]) (by linarith only [ht2]) le_rfl
    e1 e3 e4 e5 e6 e7 e8 ht3 ht4 ht5 ht6 e9 e10 e11 e12 n k Ω o hgeom ho ho' h3 hsep κ
    (layerCellSumMatrix o L k Ω 1) _ hγ₀ hQ₀ hKQ₀ (fun _ ↦ Iff.rfl) B x ν'
  have hℓ : 0 ≤ (layerScale L k Ω x)⁻¹ := inv_nonneg.2 (layerScale_pos (by omega) x).le
  refine ⟨H'.1.trans (Finset.sum_le_sum fun c _ ↦ ?_), fun μ' ↦ (H'.2.1 μ').trans
    (Finset.sum_le_sum fun c _ ↦ ?_), H'.2.2.1.trans (Finset.sum_le_sum fun c _ ↦ ?_),
    H'.2.2.2.trans (Finset.sum_le_sum fun c _ ↦ ?_)⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (by positivity)) (Real.exp_pos _).le) (by positivity))
      (Real.sqrt_nonneg _)
    exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hℓ) (by positivity))
      (Real.exp_pos _).le) (by positivity)) (Real.sqrt_nonneg _)
    exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity)) (Real.exp_pos _).le) (by positivity)) (Real.sqrt_nonneg _)
    exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity)) (Real.exp_pos _).le) (by positivity)) (Real.sqrt_nonneg _)
    exact le_max_of_le_right (le_max_right _ _)

/-! ### The variational `H` under finite torus covers -/

section Cover

open Abelian

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- Reading a matrix through the columns of a subtype containing every index. -/
theorem submatrix_id_val_mulVec {α β : Type*} [Fintype β] {p : β → Prop} [Fintype (Subtype p)]
    (hp : ∀ b, p b) (M : Matrix α β ℂ) (u : Subtype p → ℂ) :
    M.submatrix id Subtype.val *ᵥ u = M *ᵥ fun b ↦ u ⟨b, hp b⟩ := by
  ext a
  simp only [mulVec, dotProduct, submatrix_apply, id]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hp) _ _ fun _ ↦ rfl

omit [LinearOrder ι] in
/-- **The adjoint flat differences**: `((∇_μ)ᴴ w)(x) = w(x - e_μ) - w(x)` at `U = 1`. -/
theorem conjTranspose_covariantStep_one_mulVec [DecidableEq ι] (w : (ι → ZMod n) × κ → ℂ)
    (μ : ι) (x : ι → ZMod n) (j : κ) :
    ((covariantStep (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
      μ)ᴴ *ᵥ w) (x, j) = w (x - Pi.single μ 1, j) - w (x, j) := by
  have h := congrArg (fun z : 𝔼 ↦ z j) (euclideanField_conjTranspose_transportShift_mulVec
    (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) μ w x)
  have h1 : (((1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
      ⟨x - Pi.single μ 1, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) = 1 := rfl
  simp only [h1, star_one, one_apply_eq_self] at h
  simp only [covariantStep, conjTranspose_sub, conjTranspose_one, sub_mulVec, one_mulVec,
    Pi.sub_apply]
  exact (congrArg (· - w (x, j)) h).trans rfl

variable {m : ℕ} [NeZero m] (h : m ∣ n)

/-- **The flat curl of a pulled-back `1`-form** is the pulled-back curl. -/
theorem covariantCurlMatrix_one_torusReduce_mulVec (v : ((ι → ZMod m) × ι) × κ → ℂ) :
    (covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι →
        unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ fun b ↦ v ((torusReduce ι h b.1.1, b.1.2), b.2)) =
      fun r ↦ (covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod m) ι →
        unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ v) ((torusReduce ι h r.1.1, r.1.2), r.2) := by
  funext ⟨⟨x, μ, ν⟩, i⟩
  rw [covariantCurlMatrix_mulVec, covariantCurlMatrix_mulVec, covariantStep_one_mulVec,
    covariantStep_one_mulVec, covariantStep_one_mulVec, covariantStep_one_mulVec]
  simp only [map_add, torusReduce_single]

/-- **The adjoint flat curl of a pulled-back plaquette field** is the pulled-back adjoint curl. -/
theorem conjTranspose_covariantCurlMatrix_one_torusReduce_mulVec
    (F : ((ι → ZMod m) × (ι × ι)) × κ → ℂ) :
    ((covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι →
        unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *ᵥ fun r ↦ F ((torusReduce ι h r.1.1, r.1.2), r.2)) =
      fun b ↦ ((covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod m) ι →
        unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *ᵥ F) ((torusReduce ι h b.1.1, b.1.2), b.2) := by
  funext ⟨⟨x, ν⟩, i⟩
  rw [conjTranspose_covariantCurlMatrix_mulVec, conjTranspose_covariantCurlMatrix_mulVec]
  simp only [conjTranspose_covariantStep_one_mulVec, map_sub, torusReduce_single]

/-- **The flat differences of a pulled-back gauge function**, on the coordinates of the torus. -/
theorem torusDiffMatrix_submatrix_one_torusReduce_mulVec
    (u : {x : (ι → ZMod m) × κ // x.1 ∈ (univ : Finset (ι → ZMod m))} → ℂ) :
    ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *ᵥ
        fun x ↦ u ⟨(torusReduce ι h x.1.1, x.1.2), mem_univ _⟩) =
      fun b ↦ ((torusDiffMatrix (1 : LatticeLink (ι → ZMod m) ι →
        unitary (𝔼 →L[ℂ] 𝔼))).submatrix id (Subtype.val :
            {x : (ι → ZMod m) × κ // x.1 ∈ (univ : Finset (ι → ZMod m))} → _) *ᵥ u)
          ((torusReduce ι h b.1.1, b.1.2), b.2) := by
  rw [submatrix_id_val_mulVec (fun x : (ι → ZMod n) × κ ↦ mem_univ x.1),
    submatrix_id_val_mulVec (fun x : (ι → ZMod m) × κ ↦ mem_univ x.1)]
  exact covariantDiffMatrix_comp_map_mulVec (torusReduce ι h) (torusReduce_single h) 1
    (fun y ↦ u ⟨y, mem_univ y.1⟩)

/-- **The adjoint flat differences of a pulled-back `1`-form**, on the coordinates of the torus. -/
theorem conjTranspose_torusDiffMatrix_submatrix_one_torusReduce_mulVec
    (w : ((ι → ZMod m) × ι) × κ → ℂ) :
    (((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ *ᵥ
        fun b ↦ w ((torusReduce ι h b.1.1, b.1.2), b.2)) =
      fun x ↦ (((torusDiffMatrix (1 : LatticeLink (ι → ZMod m) ι →
        unitary (𝔼 →L[ℂ] 𝔼))).submatrix id (Subtype.val :
            {x : (ι → ZMod m) × κ // x.1 ∈ (univ : Finset (ι → ZMod m))} → _))ᴴ *ᵥ w)
          ⟨(torusReduce ι h x.1.1, x.1.2), mem_univ _⟩ := by
  funext x
  rw [conjTranspose_submatrix, conjTranspose_submatrix]
  exact congrFun (conjTranspose_covariantDiffMatrix_comp_map_mulVec (torusReduce ι h)
    (torusReduce_single h) 1 w) x.1

/-- **The bonds of the levels of the pulled-back domains** on the whole torus are the bonds over
the bonds of the levels (`isLevelBond_filter_torusReduce_iff` at `S = univ`). -/
theorem isLevelBond_univ_filter_torusReduce_iff {L k j : ℕ} {Ω : ℕ → Finset (ι → ZMod m)}
    (hgeom : IsMultiscaleGeometry L k Ω) (hj : j ≤ k) (y : ι → ZMod n) (μ : ι) :
    IsLevelBond (univ : Finset (ι → ZMod n)) L k
        (fun i ↦ univ.filter (torusReduce ι h · ∈ Ω i)) j y μ ↔
      IsLevelBond (univ : Finset (ι → ZMod m)) L k Ω j (torusReduce ι h y) μ := by
  have := isLevelBond_filter_torusReduce_iff h hgeom hj univ y μ
  simpa only [mem_univ, filter_true] using this

/-- **The image of a bond of the levels** of the pulled-back domains under the reduction of the
tori: the same level and direction, the reduced corner. -/
noncomputable def levelBondReduce {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod m)}
    (hgeom : IsMultiscaleGeometry L k Ω)
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k
      (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))) :
    LevelBond (univ : Finset (ι → ZMod m)) L k Ω :=
  ⟨((c.1.1.1, torusReduce ι h c.1.1.2), c.1.2),
    (isLevelBond_univ_filter_torusReduce_iff h hgeom (Nat.lt_succ_iff.1 c.1.1.1.2) _ _).1 c.2⟩

/-- **The line sums of a pulled-back `1`-form** are the line sums at the image bonds. -/
theorem levelLineSumMatrix_one_torusReduce_mulVec {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod m)}
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι) (v : ((ι → ZMod m) × ι) × κ → ℂ) :
    (levelLineSumMatrix univ o L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ
        fun b ↦ v ((torusReduce ι h b.1.1, b.1.2), b.2)) =
      fun c ↦ (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod m) ι →
        unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ v) (levelBondReduce h hgeom c.1, c.2) := by
  funext c
  rw [levelLineSumMatrix_mulVec, levelLineSumMatrix_mulVec]
  exact congrArg (fun z : 𝔼 ↦ z c.2) (levelLineSum_one_filter_torusReduce h hgeom.one_le
    ((pow_dvd_pow L (Nat.lt_succ_iff.1 c.1.1.1.1.2)).trans hgeom.pow_dvd) o v c.1.1.1.2
      c.1.1.2)

omit [DecidableEq κ] in
/-- **The bonds of the levels over a bond of the levels** are its lifts: summing over them is
summing over the sites over its corner. -/
theorem sum_filter_levelBondReduce_eq {M : Type*} [AddCommMonoid M] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod m)} (hgeom : IsMultiscaleGeometry L k Ω)
    (c : LevelBond (univ : Finset (ι → ZMod m)) L k Ω) (f : (ι → ZMod n) → M) :
    ∑ c' ∈ univ.filter (fun c' ↦ levelBondReduce h hgeom c' = c), f c'.1.1.2 =
      ∑ y' ∈ univ.filter (torusReduce ι h · = c.1.1.2), f y' := by
  refine Finset.sum_bij' (fun c' _ ↦ c'.1.1.2)
    (fun y' hy' ↦ ⟨((c.1.1.1, y'), c.1.2), (isLevelBond_univ_filter_torusReduce_iff h hgeom
      (Nat.lt_succ_iff.1 c.1.1.1.2) y' c.1.2).2 (by rw [(mem_filter.1 hy').2]; exact c.2)⟩)
    (fun c' hc' ↦ ?_) (fun y' hy' ↦ ?_) (fun c' hc' ↦ ?_) (fun y' hy' ↦ rfl) (fun c' hc' ↦ rfl)
  · have := congrArg (fun d : LevelBond (univ : Finset (ι → ZMod m)) L k Ω ↦ d.1.1.2)
      (mem_filter.1 hc').2
    exact mem_filter.2 ⟨mem_univ _, this⟩
  · refine mem_filter.2 ⟨mem_univ _, Subtype.ext ?_⟩
    change ((c.1.1.1, torusReduce ι h y'), c.1.2) = c.1
    rw [(mem_filter.1 hy').2]
  · have hc := congrArg Subtype.val (mem_filter.1 hc').2
    change ((c'.1.1.1, torusReduce ι h c'.1.1.2), c'.1.2) = c.1 at hc
    refine Subtype.ext ?_
    change ((c.1.1.1, c'.1.1.2), c.1.2) = c'.1
    rw [← hc]

omit [LinearOrder ι] [Fintype κ] [DecidableEq κ] in
/-- **Regrouping the lifts of a block**: summing over the blocks over `y` and their sites is
summing over the block of `y` and the fibres of its sites. -/
theorem sum_filter_torusReduce_sum_block {M : Type*} [AddCommMonoid M] [DecidableEq ι] {L j : ℕ}
    (hLm : L ^ j ∣ m) (y : ι → ZMod m) (g : (ι → ZMod n) → M) :
    ∑ y' ∈ univ.filter (torusReduce ι h · = y),
        ∑ x' ∈ univ.filter (fun x' ↦ blockCorner L j x' = y'), g x' =
      ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y),
        ∑ x' ∈ univ.filter (torusReduce ι h · = x), g x' := by
  have hs : univ.filter (fun x' ↦ blockCorner L j (torusReduce ι h x') = y) =
      univ.filter (fun x' ↦ torusReduce ι h (blockCorner L j x') = y) :=
    filter_congr fun x' _ ↦ by rw [torusReduce_blockCorner h hLm]
  have h1 := sum_fiberwise_of_maps_to (s := univ.filter (fun x' ↦
      torusReduce ι h (blockCorner L j x') = y)) (t := univ.filter (torusReduce ι h · = y))
    (g := blockCorner L j) (fun x' hx' ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx').2⟩) g
  have h2 := sum_fiberwise_of_maps_to (s := univ.filter (fun x' ↦
      blockCorner L j (torusReduce ι h x') = y)) (t := univ.filter (blockCorner L j · = y))
    (g := torusReduce ι h) (fun x' hx' ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx').2⟩) g
  rw [hs] at h2
  refine Eq.trans ?_ (h1.trans h2.symm |>.trans ?_)
  · refine sum_congr rfl fun y' hy' ↦ sum_congr ?_ fun _ _ ↦ rfl
    rw [filter_filter]
    refine filter_congr fun x' _ ↦ ⟨fun hx ↦ ⟨by rw [hx]; exact (mem_filter.1 hy').2, hx⟩,
      fun hx ↦ hx.2⟩
  · refine sum_congr rfl fun x hx ↦ sum_congr ?_ fun _ _ ↦ rfl
    rw [hs.symm, filter_filter]
    refine (filter_congr fun x' _ ↦ ⟨fun hx' ↦ hx'.2, fun hx' ↦ ⟨?_, hx'⟩⟩)
    rw [hx']
    exact (mem_filter.1 hx).2

omit [LinearOrder ι] [NeZero m] [Fintype κ] [DecidableEq κ] in
/-- **Translating a fibre**: the sites over `x` translated by `t e_μ` are the sites over
`x + t e_μ`. -/
theorem sum_filter_torusReduce_add_nsmul {M : Type*} [AddCommMonoid M] [DecidableEq ι]
    (x : ι → ZMod m) (t : ℕ) (μ : ι) (g : (ι → ZMod n) → M) :
    ∑ x' ∈ univ.filter (torusReduce ι h · = x), g (x' + t • (Pi.single μ 1 : ι → ZMod n)) =
      ∑ z ∈ univ.filter (torusReduce ι h · = x + t • (Pi.single μ 1 : ι → ZMod m)), g z := by
  refine Finset.sum_nbij' (fun x' ↦ x' + t • (Pi.single μ 1 : ι → ZMod n))
    (fun z ↦ z - t • (Pi.single μ 1 : ι → ZMod n)) (fun x' hx' ↦ ?_) (fun z hz ↦ ?_)
    (fun x' _ ↦ add_sub_cancel_right _ _) (fun z _ ↦ sub_add_cancel _ _) (fun _ _ ↦ rfl)
  · simp only [mem_filter, mem_univ, true_and] at hx' ⊢
    rw [map_add, map_nsmul, torusReduce_single, hx']
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [map_sub, map_nsmul, torusReduce_single, hz, add_sub_cancel_right]

omit [DecidableEq κ] in
/-- **The line sums of the fibre sums**: summing the line sums of a `1`-form over the bonds of
the levels lying over `c` gives the line sum at `c` of its sums over the fibres of the bonds. -/
theorem sum_levelBondReduce_levelLineSumMatrix_one_mulVec [DecidableEq κ] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod m)} (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) (c : LevelBond (univ : Finset (ι → ZMod m)) L k Ω)
    (i : κ) :
    ∑ c' ∈ univ.filter (fun c' ↦ levelBondReduce h hgeom c' = c),
        (levelLineSumMatrix univ o L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ w) (c', i) =
      (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod m) ι →
        unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ fun b ↦ ∑ z ∈ univ.filter (torusReduce ι h · = b.1.1),
          w ((z, b.1.2), b.2)) (c, i) := by
  simp only [levelLineSumMatrix_mulVec, levelLineSum_one_apply]
  have hd : L ^ (c.1.1.1 : ℕ) ∣ m := (pow_dvd_pow L (Nat.lt_succ_iff.1 c.1.1.1.2)).trans
    hgeom.pow_dvd
  have hfib : ∀ c' ∈ univ.filter (fun c' ↦ levelBondReduce h hgeom c' = c),
      (c'.1.1.1 : ℕ) = c.1.1.1 ∧ c'.1.2 = c.1.2 := fun c' hc' ↦ by
    have hc := congrArg Subtype.val (mem_filter.1 hc').2
    change ((c'.1.1.1, torusReduce ι h c'.1.1.2), c'.1.2) = c.1 at hc
    rw [← hc]
    exact ⟨rfl, rfl⟩
  calc _ = ∑ c' ∈ univ.filter (fun c' ↦ levelBondReduce h hgeom c' = c),
        ∑ x' ∈ univ.filter (fun x' ↦ blockCorner L c.1.1.1 x' = c'.1.1.2),
          ∑ t ∈ range (L ^ (c.1.1.1 : ℕ)),
            w ((x' + t • (Pi.single c.1.2 1 : ι → ZMod n), c.1.2), i) :=
        sum_congr rfl fun c' hc' ↦ by rw [(hfib c' hc').1, (hfib c' hc').2]
    _ = ∑ y' ∈ univ.filter (torusReduce ι h · = c.1.1.2),
        ∑ x' ∈ univ.filter (fun x' ↦ blockCorner L c.1.1.1 x' = y'),
          ∑ t ∈ range (L ^ (c.1.1.1 : ℕ)),
            w ((x' + t • (Pi.single c.1.2 1 : ι → ZMod n), c.1.2), i) :=
        sum_filter_levelBondReduce_eq h hgeom c (fun y' ↦
          ∑ x' ∈ univ.filter (fun x' ↦ blockCorner L c.1.1.1 x' = y'),
            ∑ t ∈ range (L ^ (c.1.1.1 : ℕ)),
              w ((x' + t • (Pi.single c.1.2 1 : ι → ZMod n), c.1.2), i))
    _ = ∑ x ∈ univ.filter (fun x ↦ blockCorner L c.1.1.1 x = c.1.1.2),
        ∑ x' ∈ univ.filter (torusReduce ι h · = x), ∑ t ∈ range (L ^ (c.1.1.1 : ℕ)),
          w ((x' + t • (Pi.single c.1.2 1 : ι → ZMod n), c.1.2), i) :=
        sum_filter_torusReduce_sum_block h hd c.1.1.2 _
    _ = _ := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun t _ ↦ ?_
        exact sum_filter_torusReduce_add_nsmul h x t c.1.2
          (fun z ↦ w ((z, c.1.2), i))

omit [LinearOrder ι] [NeZero m] [Fintype κ] in
/-- **The fibre sums of a unit field** are the unit field of the image bond. -/
theorem sum_filter_torusReduce_pi_single [DecidableEq ι] (x : ((ι → ZMod n) × ι) × κ)
    (b : ((ι → ZMod m) × ι) × κ) :
    ∑ z ∈ univ.filter (torusReduce ι h · = b.1.1),
        (Pi.single x (1 : ℂ) : ((ι → ZMod n) × ι) × κ → ℂ) ((z, b.1.2), b.2) =
      (Pi.single ((torusReduce ι h x.1.1, x.1.2), x.2) (1 : ℂ) :
        ((ι → ZMod m) × ι) × κ → ℂ) b := by
  by_cases hb : b = ((torusReduce ι h x.1.1, x.1.2), x.2)
  · subst hb
    rw [Pi.single_eq_same, Finset.sum_eq_single x.1.1]
    · simp
    · intro z _ hz
      exact Pi.single_eq_of_ne (fun he ↦ hz (congrArg (fun y ↦ y.1.1) he)) 1
    · intro hx
      simp at hx
  · rw [Pi.single_eq_of_ne hb]
    refine sum_eq_zero fun z hz ↦ Pi.single_eq_of_ne (fun he ↦ hb ?_) 1
    rw [← he]
    dsimp only
    rw [(mem_filter.1 hz).2]

/-- **The adjoint line sums of a pulled-back field of the bonds of the levels** are the pulled-back
adjoint line sums (the fibre sums of `sum_levelBondReduce_levelLineSumMatrix_one_mulVec` at the
unit fields). -/
theorem conjTranspose_levelLineSumMatrix_one_torusReduce_mulVec {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod m)} (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    (w : LevelBond (univ : Finset (ι → ZMod m)) L k Ω × κ → ℂ) :
    ((levelLineSumMatrix univ o L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *ᵥ
        fun c ↦ w (levelBondReduce h hgeom c.1, c.2)) =
      fun b ↦ ((levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod m) ι →
        unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *ᵥ w) ((torusReduce ι h b.1.1, b.1.2), b.2) := by
  refine Matrix.conjTranspose_mulVec_comp_of_sum_fiber
    (π := fun b : ((ι → ZMod n) × ι) × κ ↦ ((torusReduce ι h b.1.1, b.1.2), b.2))
    (π' := fun c : LevelBond (univ : Finset (ι → ZMod n)) L k
      (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) × κ ↦ (levelBondReduce h hgeom c.1, c.2))
    (fun x r ↦ ?_) w
  rw [Finset.sum_filter_prodMap_eq]
  have key := sum_levelBondReduce_levelLineSumMatrix_one_mulVec h hgeom o (Pi.single x 1) r.1 r.2
  simp only [mulVec_single_one, col_apply] at key
  rw [key]
  have hpush : (fun b : ((ι → ZMod m) × ι) × κ ↦
      ∑ z ∈ univ.filter (torusReduce ι h · = b.1.1),
        (Pi.single x (1 : ℂ) : ((ι → ZMod n) × ι) × κ → ℂ) ((z, b.1.2), b.2)) =
      (Pi.single ((torusReduce ι h x.1.1, x.1.2), x.2) (1 : ℂ) :
        ((ι → ZMod m) × ι) × κ → ℂ) :=
    funext fun b ↦ sum_filter_torusReduce_pi_single h x b
  rw [hpush, mulVec_single_one, col_apply]


omit [NeZero m] [DecidableEq κ] in
/-- Reading a matrix of the bonds through the `1`-form coordinates of the whole torus. -/
theorem submatrix_val_val_bondOn_univ_mulVec
    (M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (u : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
    M.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val *ᵥ u =
      fun s : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (M *ᵥ fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) s.1 := by
  funext s
  simp only [mulVec, dotProduct, submatrix_apply]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
    (Or.inl (mem_univ b.1.1) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
      b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))) _ _ fun _ ↦ rfl

/-- **The flat curl form of a pulled-back `1`-form** is the pulled-back curl form. -/
theorem half_curl_one_torusReduce_mulVec (v : ((ι → ZMod m) × ι) × κ → ℂ) :
    ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι →
        unitary (𝔼 →L[ℂ] 𝔼)))ᴴ * covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)) *ᵥ
        fun b : ((ι → ZMod n) × ι) × κ ↦ v ((torusReduce ι h b.1.1, b.1.2), b.2)) =
      fun b ↦ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod m) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod m)) 1)) *ᵥ v)
        ((torusReduce ι h b.1.1, b.1.2), b.2) := by
  rw [smul_mulVec, ← mulVec_mulVec, covariantCurlMatrix_one_torusReduce_mulVec h,
    conjTranspose_covariantCurlMatrix_one_torusReduce_mulVec h, smul_mulVec,
    ← mulVec_mulVec]
  rfl

/-- **The flat differences of a pulled-back gauge function** are the pulled-back differences. -/
theorem torusDiffMatrix_one_torusReduce_mulVec (w : (ι → ZMod m) × κ → ℂ) :
    (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ
        fun s ↦ w (torusReduce ι h s.1, s.2)) =
      fun r ↦ (torusDiffMatrix (1 : LatticeLink (ι → ZMod m) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ w)
        ((torusReduce ι h r.1.1, r.1.2), r.2) :=
  covariantDiffMatrix_comp_map_mulVec (torusReduce ι h) (torusReduce_single h) 1 w

/-- **The adjoint flat differences of a pulled-back `1`-form** are the pulled-back adjoint
differences. -/
theorem conjTranspose_torusDiffMatrix_one_torusReduce_mulVec (w : ((ι → ZMod m) × ι) × κ → ℂ) :
    ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *ᵥ
        fun r ↦ w ((torusReduce ι h r.1.1, r.1.2), r.2)) =
      fun s ↦ ((torusDiffMatrix (1 : LatticeLink (ι → ZMod m) ι →
        unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *ᵥ w) (torusReduce ι h s.1, s.2) :=
  conjTranspose_covariantDiffMatrix_comp_map_mulVec (torusReduce ι h) (torusReduce_single h) 1 w

/-- **The flat Weitzenböck operator of a pulled-back `1`-form** (`½ C* C + D D*`) is the
pulled-back operator. -/
theorem half_curl_add_diff_one_torusReduce_mulVec (v : ((ι → ZMod m) × ι) × κ → ℂ) :
    ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι →
        unitary (𝔼 →L[ℂ] 𝔼)))ᴴ * covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ) *ᵥ
        fun b : ((ι → ZMod n) × ι) × κ ↦ v ((torusReduce ι h b.1.1, b.1.2), b.2)) =
      fun b ↦ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod m) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod m)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod m) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod m) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ) *ᵥ v)
        ((torusReduce ι h b.1.1, b.1.2), b.2) := by
  rw [add_mulVec, half_curl_one_torusReduce_mulVec h, ← mulVec_mulVec,
    conjTranspose_torusDiffMatrix_one_torusReduce_mulVec h v,
    torusDiffMatrix_one_torusReduce_mulVec h]
  funext b
  simp only [Pi.add_apply, add_mulVec, ← mulVec_mulVec]

/-- `half_curl_one_torusReduce_mulVec` for a field on the `1`-form coordinates of the torus. -/
theorem half_curl_one_bondOn_torusReduce_mulVec
    (u : BondOn (univ : Finset (ι → ZMod m)) κ → ℂ) :
    ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι →
        unitary (𝔼 →L[ℂ] 𝔼)))ᴴ * covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)) *ᵥ
        fun b : ((ι → ZMod n) × ι) × κ ↦
          u ⟨((torusReduce ι h b.1.1, b.1.2), b.2), Or.inl (mem_univ _)⟩) =
      fun b ↦ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod m) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod m)) 1)) *ᵥ
            fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) ((torusReduce ι h b.1.1, b.1.2), b.2) :=
  half_curl_one_torusReduce_mulVec h (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩)

/-- `half_curl_add_diff_one_torusReduce_mulVec` for a field on the `1`-form coordinates of the
torus. -/
theorem half_curl_add_diff_one_bondOn_torusReduce_mulVec
    (u : BondOn (univ : Finset (ι → ZMod m)) κ → ℂ) :
    ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι →
        unitary (𝔼 →L[ℂ] 𝔼)))ᴴ * covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ) *ᵥ
        fun b : ((ι → ZMod n) × ι) × κ ↦
          u ⟨((torusReduce ι h b.1.1, b.1.2), b.2), Or.inl (mem_univ _)⟩) =
      fun b ↦ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod m) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod m)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod m) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod m) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ) *ᵥ
            fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) ((torusReduce ι h b.1.1, b.1.2), b.2) :=
  half_curl_add_diff_one_torusReduce_mulVec h (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩)

/-- **The operator of the `1`-forms before restriction commutes with the pullback**: the
gauge-fixed form `½ C* C + D R D* + Q* W Q` of `multiscaleOneFormOperator` at `U = 1`, the axial
cell sum and `a > 0`, on pulled-back `1`-forms, for the pulled-back domains. -/
theorem gaugeFixedOneForm_one_torusReduce_mulVec [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod m)} (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {a : ℝ} (ha : 0 < a) (v : ((ι → ZMod m) × ι) × κ → ℂ) :
    ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι →
        unitary (𝔼 →L[ℂ] 𝔼)))ᴴ * covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
      (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
        (Subtype.val :
            {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
          multiscaleLandauProjection univ L k
          (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) 1
          (layerCellSumMatrix o L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) 1) a *
        ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
          (Subtype.val :
            {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ +
      (levelLineSumMatrix univ o L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
        diagonal (fun b : LevelBond (univ : Finset (ι → ZMod n)) L k
          (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
        levelLineSumMatrix univ o L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) 1) *ᵥ
        fun b : ((ι → ZMod n) × ι) × κ ↦ v ((torusReduce ι h b.1.1, b.1.2), b.2)) =
      fun b ↦ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod m) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod m)) 1) +
        (torusDiffMatrix (1 : LatticeLink (ι → ZMod m) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
          (Subtype.val :
            {x : (ι → ZMod m) × κ // x.1 ∈ (univ : Finset (ι → ZMod m))} → _) *
          multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω
            (1 : LatticeLink (ι → ZMod m) ι → unitary (𝔼 →L[ℂ] 𝔼))) a *
          ((torusDiffMatrix (1 : LatticeLink (ι → ZMod m) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
            (Subtype.val :
            {x : (ι → ZMod m) × κ // x.1 ∈ (univ : Finset (ι → ZMod m))} → _))ᴴ +
        (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod m) ι →
          unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
          diagonal (fun b : LevelBond (univ : Finset (ι → ZMod m)) L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω 1) *ᵥ v) ((torusReduce ι h b.1.1, b.1.2), b.2) := by
  have hW (z : LevelBond (univ : Finset (ι → ZMod m)) L k Ω × κ → ℂ) :
      (diagonal (fun b : LevelBond (univ : Finset (ι → ZMod n)) L k
        (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) × κ ↦
          ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *ᵥ
        fun c ↦ z (levelBondReduce h hgeom c.1, c.2)) =
      fun c ↦ (diagonal (fun b : LevelBond (univ : Finset (ι → ZMod m)) L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *ᵥ z)
          (levelBondReduce h hgeom c.1, c.2) := by
    funext c
    simp only [mulVec_diagonal]
    rfl
  simp only [add_mulVec, ← mulVec_mulVec]
  rw [half_curl_one_torusReduce_mulVec h,
    conjTranspose_torusDiffMatrix_submatrix_one_torusReduce_mulVec h,
    multiscaleLandauProjection_layerCellSumMatrix_one_filter_torusReduce_mulVec h hgeom o ho ho' ha,
    torusDiffMatrix_submatrix_one_torusReduce_mulVec h,
    levelLineSumMatrix_one_torusReduce_mulVec h hgeom o, hW,
    conjTranspose_levelLineSumMatrix_one_torusReduce_mulVec h hgeom o]
  rfl

/-- **The flat operator of the `1`-forms commutes with the pullback** to a finite cover of the
torus, for the pulled-back domains, at the axial cell sum and `a > 0`:
`T̃ (u ∘ π) = (T u) ∘ π`. -/
theorem multiscaleOneFormOperator_one_torusReduce_mulVec [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod m)} (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {a : ℝ} (ha : 0 < a)
    (u : BondOn (univ : Finset (ι → ZMod m)) κ → ℂ) :
    (multiscaleOneFormOperator univ L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (layerCellSumMatrix o L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) 1)
        (levelLineSumMatrix univ o L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) 1) a *ᵥ
        fun b ↦ u ⟨((torusReduce ι h b.1.1.1, b.1.1.2), b.1.2), Or.inl (mem_univ _)⟩) =
      fun b ↦ (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod m) ι →
        unitary (𝔼 →L[ℂ] 𝔼)) (layerCellSumMatrix o L k Ω 1)
          (levelLineSumMatrix univ o L k Ω 1) a *ᵥ u)
          ⟨((torusReduce ι h b.1.1.1, b.1.1.2), b.1.2), Or.inl (mem_univ _)⟩ := by
  rw [multiscaleOneFormOperator, multiscaleOneFormOperator, submatrix_val_val_bondOn_univ_mulVec,
    submatrix_val_val_bondOn_univ_mulVec]
  funext b
  exact congrFun (gaugeFixedOneForm_one_torusReduce_mulVec h hgeom o ho ho' ha
    (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩)) b.1


/-- **The variational `H` commutes with the pullback** to a finite cover of the torus: for the
pulled-back domains and data `B ∘ π`, `H̃ (B ∘ π) = (H B) ∘ π`, `H = G Q* (Q G Q*)⁻¹`,
`G = T⁻¹`, at the axial cell sum and `a > 0`, when both operators of the `1`-forms are positive
definite (`exists_posDef_multiscaleOneFormOperator_one`). -/
theorem constrainedMinimizer_multiscaleOneFormOperator_one_torusReduce_mulVec [Nonempty ι]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod m)} (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {a : ℝ} (ha : 0 < a)
    (hT : (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod m) ι →
      unitary (𝔼 →L[ℂ] 𝔼)) (layerCellSumMatrix o L k Ω 1)
        (levelLineSumMatrix univ o L k Ω 1) a).PosDef)
    (hT' : (multiscaleOneFormOperator univ L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
      (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
      (layerCellSumMatrix o L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) 1)
      (levelLineSumMatrix univ o L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) 1) a).PosDef)
    (B : LevelBond (univ : Finset (ι → ZMod m)) L k Ω × κ → ℂ) :
    (constrainedMinimizer (multiscaleOneFormOperator univ L k
        (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (layerCellSumMatrix o L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) 1)
        (levelLineSumMatrix univ o L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) 1) a)⁻¹
        ((levelLineSumMatrix univ o L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *ᵥ
        fun c ↦ B (levelBondReduce h hgeom c.1, c.2)) =
      fun b ↦ (constrainedMinimizer (multiscaleOneFormOperator univ L k Ω
        (1 : LatticeLink (ι → ZMod m) ι → unitary (𝔼 →L[ℂ] 𝔼)) (layerCellSumMatrix o L k Ω 1)
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
        ((levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod m) ι →
          unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod m)) κ → _)) *ᵥ B)
        ⟨((torusReduce ι h b.1.1.1, b.1.1.2), b.1.2), Or.inl (mem_univ _)⟩ := by
  have hbo {t : ℕ} [NeZero t] (b : ((ι → ZMod t) × ι) × κ) :
      b.1.1 ∈ (univ : Finset (ι → ZMod t)) ∨ b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset _) :=
    Or.inl (mem_univ _)
  refine Matrix.constrainedMinimizer_mulVec_comp
    (π := fun b : BondOn (univ : Finset (ι → ZMod n)) κ ↦
      (⟨((torusReduce ι h b.1.1.1, b.1.1.2), b.1.2), Or.inl (mem_univ _)⟩ :
        BondOn (univ : Finset (ι → ZMod m)) κ))
    (ρ := fun c : LevelBond (univ : Finset (ι → ZMod n)) L k
      (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) × κ ↦ (levelBondReduce h hgeom c.1, c.2))
    (fun v ↦ Matrix.inv_mulVec_comp
      (fun u ↦ multiscaleOneFormOperator_one_torusReduce_mulVec h hgeom o ho ho' ha u)
      hT'.isUnit hT.isUnit v) (fun v ↦ ?_) (fun w ↦ ?_)
    ((isUnit_iff_isUnit_det _).2 (hT.isUnit_det_mul_inv_mul_conjTranspose
      (injective_vecMul_levelLineSumMatrix_submatrix hgeom)))
    ((isUnit_iff_isUnit_det _).2 (hT'.isUnit_det_mul_inv_mul_conjTranspose
      (injective_vecMul_levelLineSumMatrix_submatrix (hgeom.filter_torusReduce h)))) B
  · rw [submatrix_id_val_mulVec hbo, submatrix_id_val_mulVec hbo]
    exact levelLineSumMatrix_one_torusReduce_mulVec h hgeom o (fun b ↦ v ⟨b, hbo b⟩)
  · rw [conjTranspose_submatrix, conjTranspose_submatrix]
    funext b
    exact congrFun (conjTranspose_levelLineSumMatrix_one_torusReduce_mulVec h hgeom o w) b.1

omit [NeZero m] [Fintype κ] [DecidableEq κ] in
/-- **The anchor of a lifted bond of the levels lies over the anchor of its image**. -/
theorem torusReduce_levelBondAnchor {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod m)}
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k
      (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))) :
    torusReduce ι h (if layer k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) c.1.1.2 =
        c.1.1.1 then c.1.1.2
      else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) =
      if layer k Ω (torusReduce ι h c.1.1.2) = c.1.1.1 then torusReduce ι h c.1.1.2
        else torusReduce ι h c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod m) := by
  rw [apply_ite (torusReduce ι h), layer_filter_torusReduce, map_add, map_nsmul,
    torusReduce_single]

omit [Fintype κ] [DecidableEq κ] in
/-- **The count of the lifts of a bond of the levels**: for a cover of degree `q` per direction,
`∑_{c'} g(π c') ≤ q^d ∑_c g(c)` for `g ≥ 0` (each fibre has at most `q^d` bonds,
`card_filter_torusReduce_le`). -/
theorem sum_levelBondReduce_le {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod m)}
    (hgeom : IsMultiscaleGeometry L k Ω) {q : ℕ} (hq : n = q * m)
    (g : LevelBond (univ : Finset (ι → ZMod m)) L k Ω → ℝ) (hg : ∀ c, 0 ≤ g c) :
    ∑ c', g (levelBondReduce h hgeom c') ≤ (q : ℝ) ^ Fintype.card ι * ∑ c, g c := by
  rw [← Finset.sum_fiberwise univ (levelBondReduce h hgeom)
    (fun c' ↦ g (levelBondReduce h hgeom c')), mul_sum]
  refine sum_le_sum fun c _ ↦ ?_
  have hcard : #(univ.filter (fun c' ↦ levelBondReduce h hgeom c' = c)) ≤ q ^ Fintype.card ι := by
    have e := sum_filter_levelBondReduce_eq h hgeom c (fun _ ↦ (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one] at e
    rw [e]
    exact card_filter_torusReduce_le h hq _
  calc ∑ c' ∈ univ.filter (fun c' ↦ levelBondReduce h hgeom c' = c),
        g (levelBondReduce h hgeom c') =
      ∑ c' ∈ univ.filter (fun c' ↦ levelBondReduce h hgeom c' = c), g c :=
        sum_congr rfl fun c' hc' ↦ by rw [(mem_filter.1 hc').2]
    _ = #(univ.filter (fun c' ↦ levelBondReduce h hgeom c' = c)) * g c := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) ^ Fintype.card ι * g c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hg c)

omit [Fintype κ] [DecidableEq κ] in
/-- **The kernel sum of (161) on a cover is at most `q^d` times the kernel sum on the base**:
the layer distance does not increase under the reduction (`layerDist_torusReduce_le`), the
corners and anchors lie over the corners and anchors (`torusReduce_layerCorner`,
`torusReduce_levelBondAnchor`), and each bond of the levels has at most `q^d` lifts. -/
theorem sum_levelBondReduce_mul_exp_le {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod m)}
    (hgeom : IsMultiscaleGeometry L k Ω) {q : ℕ} (hq : n = q * m) {P δ₀ : ℝ} (hP : 0 ≤ P)
    (hδ₀ : 0 ≤ δ₀) (x : ι → ZMod n) (Bn : LevelBond (univ : Finset (ι → ZMod m)) L k Ω → ℝ)
    (hBn : ∀ c, 0 ≤ Bn c) :
    ∑ c' : LevelBond (univ : Finset (ι → ZMod n)) L k
        (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)),
      P * (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k
          (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
          (layerCorner L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) x)
          (if layer k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) c'.1.1.2 = c'.1.1.1
            then c'.1.1.2
            else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n)))) *
        ((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ * Bn (levelBondReduce h hgeom c') ≤
      ∑ c : LevelBond (univ : Finset (ι → ZMod m)) L k Ω,
        (q : ℝ) ^ Fintype.card ι * P * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod m))) (L : ℝ) k Ω
            (layerCorner L k Ω (torusReduce ι h x))
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod m)))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * Bn c := by
  set g : LevelBond (univ : Finset (ι → ZMod m)) L k Ω → ℝ := fun c ↦
    P * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod m))) (L : ℝ) k Ω (layerCorner L k Ω (torusReduce ι h x))
        (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
          else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod m)))) *
      ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * Bn c with hg
  have hg0 : ∀ c, 0 ≤ g c := fun c ↦ by
    have := hBn c
    positivity
  calc _ ≤ ∑ c', g (levelBondReduce h hgeom c') := sum_le_sum fun c' _ ↦ by
        have hD := layerDist_torusReduce_le h (L := L) (k := k) Ω
          (layerCorner L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) x)
          (if layer k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) c'.1.1.2 = c'.1.1.1
            then c'.1.1.2
            else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n))
        rw [torusReduce_layerCorner h hgeom.pow_dvd, torusReduce_levelBondAnchor h] at hD
        have hL0 : (0 : ℝ) ≤ ((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ := by positivity
        have hLd : (0 : ℝ) ≤ (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hD hδ₀)))
          (mul_nonneg hP hLd)) hL0) (hBn _)
    _ ≤ (q : ℝ) ^ Fintype.card ι * ∑ c, g c := sum_levelBondReduce_le h hgeom hq g hg0
    _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun c _ ↦ by simp only [hg]; ring


end Cover

open Abelian in
variable (ι) in
/-- **CMP 102b (161), first line, at the variational `H`, on every torus** (F.md:123, with `H`
the operator of C.md:7–11 at `U = 1`, F.md:101): the bound of
`exists_norm_euclideanField_le_sum_of_isMinimizer_of_lt` with the torus side `3 L^k < n`
removed (SMALL-TORUS). On the fourfold cover `(ℤ/4n)^ι → (ℤ/n)^ι` (`3 L^k < 4 n` since
`L^k ∣ n`) the pulled-back domains form a multiscale geometry with the same separation, the
variational `H` of the cover sends the pulled-back data to the pulled-back `H B`
(`constrainedMinimizer_multiscaleOneFormOperator_one_torusReduce_mulVec`), so the bound on the
cover applies to the pulled-back minimiser at a site over `x`; the curl form and the Weitzenböck
operator commute with the pullback (`half_curl_one_torusReduce_mulVec`,
`half_curl_add_diff_one_torusReduce_mulVec`), the layer scale is the scale of the image, and the
kernel sum over the bonds of the cover is at most `4^d` times the kernel sum on the torus
(`sum_levelBondReduce_mul_exp_le`), whence `B₀` becomes `4^d B₀`. The constants depend on `d`
and `L` only. -/
theorem exists_norm_euclideanField_le_sum_of_isMinimizer [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ B₀ δ₀ ϱ₀ : ℝ, 0 ≤ B₀ ∧ 0 < δ₀ ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] [Nonempty κ]
      (B : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ)
      (A : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ),
      (levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val *ᵥ A = B →
      multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *ᵥ
        (((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix Subtype.val
            Subtype.val)ᴴ *ᵥ A) = 0 →
      (∀ A' : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
        (levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val *ᵥ A' = B →
        multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *ᵥ
          (((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix Subtype.val
              Subtype.val)ᴴ *ᵥ A') = 0 →
        star A ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
            Subtype.val Subtype.val *ᵥ A) ≤
        star A' ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
            Subtype.val Subtype.val *ᵥ A')) →
    ∀ (x : ι → ZMod n) (ν' : ι),
      ‖euclideanField (fun b ↦ A ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * √(∑ i, ‖B (c, i)‖ ^ 2) ∧
      (∀ μ' : ι, ‖euclideanField (fun b ↦ A ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ' 1, ν') -
          euclideanField (fun b ↦ A ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          B₀ * (layerScale L k Ω x)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * √(∑ i, ‖B (c, i)‖ ^ 2)) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)) *ᵥ
        fun b ↦ A ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          B₀ * (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * √(∑ i, ‖B (c, i)‖ ^ 2) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ) *ᵥ
        fun b ↦ A ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          B₀ * (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * √(∑ i, ‖B (c, i)‖ ^ 2) := by
  obtain ⟨B₀, δ₀, ϱ₀, hB₀, hδ₀, H⟩ := exists_norm_euclideanField_le_sum_of_isMinimizer_of_lt ι hL
  obtain ⟨ϱP, HP⟩ := exists_posDef_multiscaleOneFormOperator_one ι (by omega : 1 ≤ L) one_pos
  refine ⟨((4 : ℕ) : ℝ) ^ Fintype.card ι * B₀, δ₀, max ϱ₀ ϱP, by positivity, hδ₀,
    fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep κ _ _ _ B A hA hRA hmin x ν' ↦ ?_⟩
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱP : ϱP ≤ ϱ := (le_max_right _ _).trans hϱ
  have hγ₀ := cellBound_one_pos (ι := ι) (one_pos : (0 : ℝ) < 1)
  have hQ₀ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hKQ₀ := isUnit_cornerGreenSq_layerCellSumMatrix univ
    (isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQ₀ univ)
  have hT := HP ϱ hϱP n k Ω o hgeom ho ho' hsep κ
  have hAeq := eq_constrainedMinimizer_of_isMinimizer hgeom ho ho' zero_le_one hγ₀ hQ₀ hKQ₀
    (fun _ ↦ Iff.rfl) hT hA hRA hmin
  subst hAeq
  -- the fourfold cover `(ℤ/4n)^ι → (ℤ/n)^ι`, on which `3 L^k < 4 n`
  have hdvd : n ∣ 4 * n := dvd_mul_left n 4
  have hg' := hgeom.filter_torusReduce hdvd
  have h3 : 3 * L ^ k < 4 * n := by
    have := Nat.le_of_dvd (NeZero.pos n) hgeom.pow_dvd
    have := NeZero.pos n
    omega
  have hs : ∀ j, 1 ≤ j → j < k → ∀ y ∉ univ.filter (torusReduce ι hdvd · ∈ Ω j),
      ∀ z ∈ univ.filter (torusReduce ι hdvd · ∈ Ω (j + 1)),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (4 * n)))).dist y z : ℝ) := by
    intro j hj hjk y hy z hz
    have hy' : torusReduce ι hdvd y ∉ Ω j := by simpa using hy
    have hz' : torusReduce ι hdvd z ∈ Ω (j + 1) := (mem_filter.1 hz).2
    exact (hsep j hj hjk _ hy' _ hz').trans_le (by exact_mod_cast dist_torusReduce_le hdvd y z)
  have hT' := HP ϱ hϱP (4 * n) k _ o hg' ho ho' hs κ
  have hQ₀' : IsCellAverage L k (fun j ↦ univ.filter (torusReduce ι hdvd · ∈ Ω j))
      (1 : LatticeLink (ι → ZMod (4 * n)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k (fun j ↦ univ.filter (torusReduce ι hdvd · ∈ Ω j)) 1) 1
      (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hg' ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hKQ₀' := isUnit_cornerGreenSq_layerCellSumMatrix univ
    (isUnit_multiscaleOperatorOn hg' zero_le_one hγ₀ hQ₀' univ)
  obtain ⟨⟨hH, hRH⟩, hlst, -⟩ := isLeast_constrainedMinimizer_multiscaleOneFormOperator_one hg' ho
    ho' zero_le_one hγ₀ hQ₀' hKQ₀' (fun _ ↦ Iff.rfl) hT'
    (fun c ↦ B (levelBondReduce hdvd hgeom c.1, c.2))
  have hpull := constrainedMinimizer_multiscaleOneFormOperator_one_torusReduce_mulVec hdvd hgeom
    o ho ho' one_pos hT hT' B
  rw [hpull] at hH hRH hlst
  obtain ⟨x', rfl⟩ := exists_torusReduce_eq hdvd x
  have H' := H ϱ hϱ₀ (4 * n) k _ o hg' ho ho' h3 hs κ _ _ hH hRH
    (fun A' h1 h2 ↦ hlst.2 ⟨A', ⟨h1, h2⟩, rfl⟩) x' ν'
  have hK (P : ℝ) (hP : 0 ≤ P) := sum_levelBondReduce_mul_exp_le hdvd hgeom (q := 4) rfl hP
    hδ₀.le x' (fun c ↦ √(∑ i, ‖B (c, i)‖ ^ 2)) (fun _ ↦ Real.sqrt_nonneg _)
  have hℓ : layerScale L k (fun j ↦ univ.filter (torusReduce ι hdvd · ∈ Ω j)) x' =
      layerScale L k Ω (torusReduce ι hdvd x') := by
    simp only [layerScale, layer_filter_torusReduce]
  have hℓ0 : 0 ≤ (layerScale L k Ω (torusReduce ι hdvd x'))⁻¹ :=
    inv_nonneg.2 (layerScale_pos (by omega) _).le
  have hℓ2 : 0 ≤ (layerScale L k Ω (torusReduce ι hdvd x') ^ 2)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (layerScale_pos (by omega) _).le 2)
  refine ⟨(H'.1).trans (hK B₀ hB₀), fun μ' ↦ ?_, ?_, ?_⟩
  · have h2 := H'.2.1 μ'
    rw [hℓ] at h2
    have hx : torusReduce ι hdvd (x' + Pi.single μ' 1) =
        torusReduce ι hdvd x' + Pi.single μ' 1 := by
      rw [map_add, torusReduce_single]
    rw [← hx]
    exact h2.trans ((hK _ (mul_nonneg hB₀ hℓ0)).trans_eq (sum_congr rfl fun c _ ↦ by ring))
  · have h3' := H'.2.2.1
    rw [hℓ] at h3'
    dsimp only at h3'
    rw [half_curl_one_bondOn_torusReduce_mulVec hdvd] at h3'
    exact h3'.trans ((hK _ (mul_nonneg hB₀ hℓ2)).trans_eq (sum_congr rfl fun c _ ↦ by ring))
  · have h4 := H'.2.2.2
    rw [hℓ] at h4
    dsimp only at h4
    rw [half_curl_add_diff_one_bondOn_torusReduce_mulVec hdvd] at h4
    exact h4.trans ((hK _ (mul_nonneg hB₀ hℓ2)).trans_eq (sum_congr rfl fun c _ ↦ by ring))


/-! ### The count (162) over the coarse bonds and the reduction of (164) -/

/-- **The count (162) over the coarse bonds** (CMP 102b (162), F.md:129: `B₃ = 72 d³ L³ B₀
sup sup ∑_{y₂} e^{-δ₀ d(y₁, y₂)/2} (d(y₁, y₂) + 1) (L^{j₂} η)⁻¹`, "`B₃` depends on `d` and `L`
only"): over the coarse bonds `c` of the levels with anchor `c₋` (at most `2 d` bonds per
anchor, `card_filter_anchor_eq_le`; the anchor is a corner of the layer `j(c)`,
`layerCorner_anchor_of_isLevelBond`, `layer_anchor_of_isLevelBond`), under the counting
condition, `∑_c m_c⁻¹ (D(y, c₋) + 1) e^{-a D(y, c₋)} ≤ 2 d L (1 + 2 / a) C(d, L, a / 4)`,
`m_c = L^{j(c)}`, `y` the corner of `x`, here with the gain `ℓ(x)⁻¹` of the scale of `x`
(`sum_inv_mul_exp_le_of_le_layerScale` at `σ = ℓ(y) = ℓ(x)`, `layerScale_layerCorner`): the
bonds `c` finer than the layer of `x` are paid by the separation of the layers. This is the count
of the operator bound `|H B| ≤ B₀ (L^j η)⁻¹ |B|` on `Ω_j` (CMP 102b C.md:13) from (161) at data
`|m_c^{-d} B(c)| ≤ |B|`. -/
theorem sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 4 / 2 * (ϱ - 1))
    (x : ι → ZMod n) :
    ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
      ((layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω (layerCorner L k Ω x) (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) + 1) *
        Real.exp (-(a * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))))) ≤
      (layerScale L k Ω x)⁻¹ *
        (2 * Fintype.card ι * (L * (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 4))) := by
  set r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → ZMod n := fun c ↦
    if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
    else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) with hr
  set g : (ι → ZMod n) → ℝ := fun z ↦ (layerScale L k Ω z)⁻¹ *
    ((layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω (layerCorner L k Ω x) z + 1) *
      Real.exp (-(a * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z))) with hg
  have hg0 : ∀ z, 0 ≤ g z := fun z ↦ mul_nonneg
    (inv_nonneg.2 (layerScale_pos hgeom.one_le z).le) (mul_nonneg (by
      linarith [layerDist_nonneg (Nat.cast_nonneg L) (G := SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (k := k) (Ω := Ω)
        (layerCorner L k Ω x) z]) (Real.exp_pos _).le)
  have hm : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      ((L : ℝ) ^ (c.1.1.1 : ℕ)) = layerScale L k Ω (r c) := fun c ↦ by
    rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c.1.1.1.2) c.2).1]
  have hrc : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, layerCorner L k Ω (r c) = r c :=
    fun c ↦ layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c.1.1.1.2) c.2
  calc _ = ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, g (r c) :=
        sum_congr rfl fun c _ ↦ by rw [hm c]
    _ = ∑ z ∈ univ.filter (fun y ↦ layerCorner L k Ω y = y),
          ∑ c ∈ univ.filter (fun c ↦ r c = z), g z := by
        rw [← sum_fiberwise_of_maps_to (g := r)
          (t := univ.filter (fun y ↦ layerCorner L k Ω y = y))
          (fun c _ ↦ mem_filter.2 ⟨mem_univ _, hrc c⟩)]
        refine sum_congr rfl fun z _ ↦ sum_congr rfl fun c hc ↦ ?_
        rw [(mem_filter.1 hc).2]
    _ ≤ ∑ z ∈ univ.filter (fun y ↦ layerCorner L k Ω y = y), 2 * Fintype.card ι * g z :=
        sum_le_sum fun z _ ↦ by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_anchor_eq_le hgeom z)
            (hg0 z)
    _ = 2 * Fintype.card ι * ∑ z ∈ univ.filter (fun y ↦ layerCorner L k Ω y = y), g z :=
        (mul_sum _ _ _).symm
    _ ≤ 2 * Fintype.card ι * ((layerScale L k Ω (layerCorner L k Ω x))⁻¹ *
          (L * (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 4))) :=
        mul_le_mul_of_nonneg_left (sum_inv_mul_exp_le_of_le_layerScale hgeom hϱ hsep ha hcond
          (layerScale_pos hgeom.one_le _) le_rfl) (by positivity)
    _ = _ := by rw [layerScale_layerCorner hgeom x]; ring

/-- **The count (162) over the coarse bonds**, the scale-free form
(`sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale` and `ℓ(x) ≥ 1`):
`∑_c m_c⁻¹ (D(y, c₋) + 1) e^{-a D(y, c₋)} ≤ 2 d L (1 + 2 / a) C(d, L, a / 4)`. -/
theorem sum_inv_mul_exp_neg_layerDist_anchor_le [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 4 / 2 * (ϱ - 1))
    (x : ι → ZMod n) :
    ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
      ((layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω (layerCorner L k Ω x) (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) + 1) *
        Real.exp (-(a * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))))) ≤
      2 * Fintype.card ι * (L * (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 4)) := by
  refine (sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale hgeom hϱ hsep ha hcond x).trans ?_
  have hS := layerSumConst_pos (Fintype.card ι) L hgeom.one_le (a := a / 4) (by positivity)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hC : 0 ≤ 2 * Fintype.card ι * (L * (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 4)) :=
    by positivity
  exact mul_le_of_le_one_left hC (inv_le_one_of_one_le₀ (one_le_layerScale hgeom.one_le x))

/-- **The data bound (155) from the first bound of (152) and from (156)** (CMP 102b F.md:59–85;
CMP 99a Theorem 2, (1.36)–(1.37), at `U₀ = 1`, `η = 1`): if a `1`-form `A` has
`|A(x, ν)| ≤ c ℓ(x)⁻¹` on every bond ((152): `L^j η |A| < 9 d L² B₁ M ε₀` on `Ω′_j`, `ℓ(x)` the
scale of `x`), its line sums (`(156)`: `Q(ηA) = B`, in the carrier's normalisation `B = m^d B′`)
satisfy `m_c^{-d} |B(c)| ≤ L c` on every bond `c = (j, y, μ)` of the levels, under the separation
`4 d L ≤ ϱ`: the bonds read by the line sums of `c` start in its two blocks, whose sites have layer
`≥ j - 1` (`blockCorner_add_nsmul_single`, `sub_one_le_layer_and_layerDist_anchor_le`), so
`|A| ≤ c L^{1-j}` there, and there are `m_c^{d+1}` of them. This is the outer-source data
hypothesis of `exists_le_quarter_mul_max_of_isMinimizer` for the data of a Landau representative
(with `c = c₀ M ε₀` and `M ≤ M_Δ (D_c + 1)`); the source bounds the same data through (151) and
(154) instead (`|B| < 18 d² L³ M ε₀`). The representative itself (CMP 99a Theorem 2 at `U₀ = 1` on
the cube tower) is owed (Divergences E2-ROUTE, L2). -/
theorem inv_mul_norm_levelLineSumMatrix_one_mulVec_le [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (o : List ι) {c : ℝ} (A : ((ι → ZMod n) × ι) × κ → ℂ)
    (hA : ∀ x ν, ‖euclideanField A (x, ν)‖ ≤ c * (layerScale L k Ω x)⁻¹)
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    (((L : ℝ) ^ (b.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        √(∑ i, ‖(levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
          unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ A) (b, i)‖ ^ 2) ≤ L * c := by
  have hL : 0 < L := hgeom.one_le
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hjk : (b.1.1.1 : ℕ) ≤ k := Nat.lt_succ_iff.1 b.1.1.1.2
  have hc : 0 ≤ c := by
    have h := (norm_nonneg _).trans (hA b.1.1.2 b.1.2)
    exact le_of_mul_le_mul_right (by rwa [zero_mul])
      (inv_pos.2 (layerScale_pos hgeom.one_le b.1.1.2))
  have hn : √(∑ i, ‖(levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ A) (b, i)‖ ^ 2) =
      ‖levelLineSum o L b.1.1.1 (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) A
        b.1.1.2 b.1.2‖ := by
    rw [EuclideanSpace.norm_eq]
    simp only [levelLineSumMatrix_mulVec]
  have hf : levelLineSum o L b.1.1.1 (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) A
      b.1.1.2 b.1.2 = ∑ x ∈ univ.filter (fun x ↦ blockCorner L b.1.1.1 x = b.1.1.2),
        ∑ t ∈ range (L ^ (b.1.1.1 : ℕ)),
          euclideanField A (x + t • (Pi.single b.1.2 1 : ι → ZMod n), b.1.2) := by
    simp [levelLineSum, blockTransport, lineTransport]
  have hterm : ∀ x ∈ univ.filter (fun x ↦ blockCorner L b.1.1.1 x = b.1.1.2),
      ∀ t ∈ range (L ^ (b.1.1.1 : ℕ)),
        ‖euclideanField A (x + t • (Pi.single b.1.2 1 : ι → ZMod n), b.1.2)‖ ≤
          c * ((L : ℝ) ^ ((b.1.1.1 : ℕ) - 1))⁻¹ := by
    intro x hx t ht
    have hw := blockCorner_add_nsmul_single hL ((pow_dvd_pow L hjk).trans hgeom.pow_dvd) x
      b.1.2 (le_of_lt (mem_range.1 ht))
    rw [(mem_filter.1 hx).2] at hw
    have hlay := (sub_one_le_layer_and_layerDist_anchor_le hgeom hϱ hsep hjk b.2 hw).1
    refine (hA _ _).trans (mul_le_mul_of_nonneg_left ?_ hc)
    exact inv_anti₀ (pow_pos hL0 _) (pow_le_pow_right₀ hL1 hlay)
  have hcard : #(univ.filter (fun x ↦ blockCorner L b.1.1.1 x = b.1.1.2)) =
      (L ^ (b.1.1.1 : ℕ)) ^ Fintype.card ι := by
    have h := card_filter_blockCorner_eq hL ((pow_dvd_pow L hjk).trans hgeom.pow_dvd) b.1.1.2
    rwa [b.2.1] at h
  have hpow : (L : ℝ) ^ (b.1.1.1 : ℕ) ≤ L * (L : ℝ) ^ ((b.1.1.1 : ℕ) - 1) := by
    rcases Nat.eq_zero_or_pos (b.1.1.1 : ℕ) with h0 | h0
    · rw [h0]
      simpa using hL1
    · rw [← pow_succ', Nat.sub_add_cancel h0]
  have hP : (0 : ℝ) < (L : ℝ) ^ ((b.1.1.1 : ℕ) - 1) := pow_pos hL0 _
  rw [hn, hf]
  calc _ ≤ (((L : ℝ) ^ (b.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L b.1.1.1 x = b.1.1.2),
          ∑ _t ∈ range (L ^ (b.1.1.1 : ℕ)), c * ((L : ℝ) ^ ((b.1.1.1 : ℕ) - 1))⁻¹ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun x hx ↦
          (norm_sum_le _ _).trans (sum_le_sum fun t ht ↦ hterm x hx t ht))) (by positivity)
    _ = (L : ℝ) ^ (b.1.1.1 : ℕ) * c * ((L : ℝ) ^ ((b.1.1.1 : ℕ) - 1))⁻¹ := by
        rw [sum_const, sum_const, card_range, hcard, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        field_simp
    _ ≤ L * c := by
        rw [show (L : ℝ) ^ (b.1.1.1 : ℕ) * c * ((L : ℝ) ^ ((b.1.1.1 : ℕ) - 1))⁻¹ =
          (L : ℝ) ^ (b.1.1.1 : ℕ) / (L : ℝ) ^ ((b.1.1.1 : ℕ) - 1) * c by ring]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hP).2 hpow) hc

omit [LinearOrder ι] [NeZero n] [DecidableEq κ] in
/-- **Witness of the hypothesis of `inv_mul_norm_levelLineSumMatrix_one_mulVec_le`**: the zero
`1`-form satisfies `|A| ≤ c ℓ⁻¹` for every `c ≥ 0`. -/
theorem norm_euclideanField_zero_le {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hL : 1 ≤ L)
    {c : ℝ} (hc : 0 ≤ c) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (0 : ((ι → ZMod n) × ι) × κ → ℂ) (x, ν)‖ ≤
      c * (layerScale L k Ω x)⁻¹ := by
  have h : euclideanField (0 : ((ι → ZMod n) × ι) × κ → ℂ) (x, ν) = 0 := by ext i; rfl
  rw [h, norm_zero]
  exact mul_nonneg hc (inv_nonneg.2 (layerScale_pos hL x).le)

variable (ι) in
/-- **Reduction of CMP 102b (164) at the variational `H` to the data bounds (160) and (155)**
(F.md:117–143; rs29 §3): with the constants `B₀`, `δ₀` of (161)
(`exists_norm_euclideanField_le_sum_of_isMinimizer`) and the count `S` of (162)
(`sum_inv_mul_exp_neg_layerDist_anchor_le`, `S = 2 d L (1 + 4 / δ₀) C(d, L, δ₀ / 8)`, depending
on `d` and `L` only), for domains separated by `ϱ ≥ ϱ₀`: let `A` be the minimiser of `A* Δ₁ A`
under `Q A = B`, `R D* A = 0` (it is `H B`), `D_c` the distance of the corner of `x` from the
anchor `c₋` of the coarse bond `c`, and Bałaban's data `|B'(c)| = m_c^{-d} ‖B(c)‖` bounded on the
inner bonds by `K₁ M_Δ (D_c + 1) ε₁` ((160) after `2 d² + |c - y| ≤ 3 d² M_Δ (D_c + 1)`) and on
the others by `K₁ M_Δ (D_c + 1) ε₀` beyond the collar `ρ ≤ D_c` ((155)). If `B₃ = 4 B₀ K₁ S`
((162)) and `B₃ e^{-δ₀ ρ / 2} ≤ 1/2` ((163)), then (164):
`|A|, |∇A|, |½ C* C A|, |(½ C* C + D D*) A| ≤ ¼ M_Δ max {B₃ ε₁, ½ ε₀}` at every bond `(x, ν')`
(`le_quarter_mul_max_of_kernel_sum`). The inner data bound is the owed (L1) (160); the outer one
holds for the data of a Landau representative with (152)
(`inv_mul_norm_levelLineSumMatrix_one_mulVec_le`), the representative (CMP 99a Theorem 2 at
`U₀ = 1`, L2) being owed (Divergences E2-ROUTE); the hypotheses hold at `B = 0`, `K₁ = 0`,
`ρ = 0`. -/
theorem exists_le_quarter_mul_max_of_isMinimizer [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ B₀ δ₀ ϱ₀ S : ℝ, 0 ≤ B₀ ∧ 0 < δ₀ ∧ 0 ≤ S ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] [Nonempty κ]
      (B : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ)
      (A : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ),
      (levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val *ᵥ A = B →
      multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *ᵥ
        (((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix Subtype.val
            Subtype.val)ᴴ *ᵥ A) = 0 →
      (∀ A' : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
        (levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val *ᵥ A' = B →
        multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *ᵥ
          (((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix Subtype.val
              Subtype.val)ᴴ *ᵥ A') = 0 →
        star A ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
            Subtype.val Subtype.val *ᵥ A) ≤
        star A' ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
            Subtype.val Subtype.val *ᵥ A')) →
    ∀ (x : ι → ZMod n) (inner : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → Prop)
      (K₁ ρ MΔ ε₀ ε₁ B₃ : ℝ), 0 ≤ K₁ → 0 ≤ MΔ → 0 ≤ ε₀ → 0 ≤ ε₁ →
      (∀ c, inner c → (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ i, ‖B (c, i)‖ ^ 2) ≤
        K₁ * MΔ * (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) + 1) * ε₁) →
      (∀ c, ¬ inner c →
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ i, ‖B (c, i)‖ ^ 2) ≤
          K₁ * MΔ * (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) + 1) * ε₀ ∧
        ρ ≤ layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))) →
      B₃ = 4 * (B₀ * K₁) * S → B₃ * Real.exp (-(δ₀ / 2 * ρ)) ≤ 1 / 2 → ∀ ν' : ι,
      ‖euclideanField (fun b ↦ A ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        1 / 4 * MΔ * max (B₃ * ε₁) (ε₀ / 2) ∧
      (∀ μ' : ι, ‖euclideanField (fun b ↦ A ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ' 1, ν') -
          euclideanField (fun b ↦ A ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        1 / 4 * MΔ * max (B₃ * ε₁) (ε₀ / 2)) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)) *ᵥ
        fun b ↦ A ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        1 / 4 * MΔ * max (B₃ * ε₁) (ε₀ / 2) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ) *ᵥ
        fun b ↦ A ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        1 / 4 * MΔ * max (B₃ * ε₁) (ε₀ / 2) := by
  obtain ⟨B₀, δ₀, ϱ₀, hB₀, hδ₀, H⟩ := exists_norm_euclideanField_le_sum_of_isMinimizer ι hL
  obtain ⟨ϱ₃, hϱ₃⟩ := eventually_atTop.1 ((eventually_ge_atTop ϱ₀).and ((eventually_gt_atTop 1).and
    (eventually_le_mul_sub_one (2 * Fintype.card ι * Real.log L)
      (half_pos (div_pos (half_pos hδ₀) four_pos)))))
  refine ⟨B₀, δ₀, ϱ₃, 2 * Fintype.card ι * (L * (1 + 2 / (δ₀ / 2)) *
      layerSumConst (Fintype.card ι) L (δ₀ / 2 / 4)), hB₀, hδ₀,
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (Nat.cast_nonneg L)
      (by have := hδ₀.le; positivity)) (layerSumConst_nonneg _ _ _)),
    fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep κ _ _ _ B A hA hRA hmin x inner K₁ ρ MΔ ε₀ ε₁ B₃
      hK₁ hMΔ hε₀ hε₁ hin hout hB₃ h163 ν' ↦ ?_⟩
  obtain ⟨e0, e1, e2⟩ := hϱ₃ ϱ hϱ
  have H' := H ϱ e0 n k Ω o hgeom ho ho' hsep κ B A hA hRA hmin x ν'
  have hS := sum_inv_mul_exp_neg_layerDist_anchor_le hgeom e1 hsep (half_pos hδ₀) e2 x
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have key : ∀ v : ℝ, v ≤ ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * √(∑ i, ‖B (c, i)‖ ^ 2) →
      v ≤ 1 / 4 * MΔ * max (B₃ * ε₁) (ε₀ / 2) := fun v hv ↦
    le_quarter_mul_max_of_kernel_sum univ inner (fun c ↦ layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
        (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
          else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))
      (fun c ↦ (L : ℝ) ^ (c.1.1.1 : ℕ))
      (fun c ↦ B₀ * ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ i, ‖B (c, i)‖ ^ 2)))
      (mul_nonneg hB₀ hK₁) hδ₀.le hMΔ hε₀ hε₁ (fun c _ ↦ pow_pos hL0 _)
      (fun c _ ↦ layerDist_nonneg (Nat.cast_nonneg L) _ _)
      (hv.trans_eq (sum_congr rfl fun c _ ↦ by ring))
      (fun c _ hc ↦ (mul_le_mul_of_nonneg_left (hin c hc) hB₀).trans_eq (by ring))
      (fun c _ hc ↦ ⟨(mul_le_mul_of_nonneg_left (hout c hc).1 hB₀).trans_eq (by ring),
        (hout c hc).2⟩) hS hB₃ h163
  have hℓ1 : (layerScale L k Ω x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_layerScale (by omega) x)
  have hℓ2 : (layerScale L k Ω x ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_layerScale (by omega) x))
  refine ⟨key _ H'.1, fun μ' ↦ key _ ((H'.2.1 μ').trans (sum_le_sum fun c _ ↦ ?_)),
    key _ (H'.2.2.1.trans (sum_le_sum fun c _ ↦ ?_)),
    key _ (H'.2.2.2.trans (sum_le_sum fun c _ ↦ ?_))⟩
  · rw [show ∀ p q r s t : ℝ, B₀ * p * q * r * s * t = p * (B₀ * q * r * s * t) by
      intros; ring]
    exact mul_le_of_le_one_left (by positivity) hℓ1
  · rw [show ∀ p q r s t : ℝ, B₀ * p * q * r * s * t = p * (B₀ * q * r * s * t) by
      intros; ring]
    exact mul_le_of_le_one_left (by positivity) hℓ2
  · rw [show ∀ p q r s t : ℝ, B₀ * p * q * r * s * t = p * (B₀ * q * r * s * t) by
      intros; ring]
    exact mul_le_of_le_one_left (by positivity) hℓ2


omit [Fintype ι] [LinearOrder ι] [NeZero n] [DecidableEq κ] in
/-- **Witness of the data hypotheses of `exists_le_quarter_mul_max_of_isMinimizer`**: at `B = 0`,
`K₁ = 0`, `B₃ = 0` the inner and outer data bounds, `B₃ = 4 B₀ K₁ S` and (163) hold for every
scale `m`, distance `D`, `M_Δ`, `ε`, collar `ρ` and rate `δ₀`. -/
theorem kernelData_hypotheses_zero (m MΔ D ε B₀ S ρ δ₀ : ℝ) :
    m⁻¹ * √(∑ _i : κ, ‖(0 : ℂ)‖ ^ 2) ≤ 0 * MΔ * (D + 1) * ε ∧ (0 : ℝ) = 4 * (B₀ * 0) * S ∧
      (0 : ℝ) * Real.exp (-(δ₀ / 2 * ρ)) ≤ 1 / 2 := by
  simp

/-! ### The variational `H` as a kernel -/

variable (κ) in
/-- **The flat variational operator `H` of CMP 102b §C as a matrix** (C.md:7–11 at `U = 1`,
F.md:101): `H = G Q* (Q G Q*)⁻¹`, `G = T⁻¹` (`constrainedMinimizer`), on the `1`-forms of the
torus with `κ` colours, `Q` the line sums on the bonds of the levels (`levelLineSumMatrix`) and
`T` the operator of the `1`-forms (`multiscaleOneFormOperator`) with the axial cell sum along `o`
and `a = 1`. When `T` is positive definite (separated domains,
`exists_posDef_multiscaleOneFormOperator_one`) `H B` is the unique minimiser of `½ ⟨A, Δ A⟩`
under `Q A = B`, `R D* A = 0` (`isLeast_constrainedMinimizer_multiscaleOneFormOperator_one`). -/
noncomputable def flatVariationalH (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) :
    Matrix (BondOn (univ : Finset (ι → ZMod n)) κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ :=
  constrainedMinimizer (multiscaleOneFormOperator univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙)
    (levelLineSumMatrix univ o L k Ω 𝟙) 1)⁻¹
    ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val)

variable (κ) in
/-- **The flat Landau rows `R D*` of CMP 102b §C** (C.md:7–11, (153): `R D* A = 0`, at `U = 1`):
the Landau projection of the axial cell sum along `o` (`multiscaleLandauProjection`, `a = 1`)
after the adjoint flat differences, on the `1`-forms of the torus with `κ` colours. The variational
`H` satisfies `R D* H = 0` (`exists_norm_flatVariationalH_le`). -/
noncomputable def flatLandauCodiff (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) :
    Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      (BondOn (univ : Finset (ι → ZMod n)) κ) ℂ :=
  multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 *
    ((torusDiffMatrix 𝟙).submatrix Subtype.val Subtype.val)ᴴ

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- At one colour the colour norm of the unit datum `δ_c` at `c'` is `δ_{c c'}`. -/
theorem sqrt_sum_norm_single_unit_sq {α : Type*} [DecidableEq α] (c c' : α) :
    √(∑ i : Unit, ‖(Pi.single (c, ()) (1 : ℂ) : α × Unit → ℂ) (c', i)‖ ^ 2) =
      if c' = c then 1 else 0 := by
  by_cases h : c' = c
  · subst h
    simp
  · simp [h]

variable (ι) in
/-- **CMP 102b (161) as a kernel bound at one colour** (F.md:123; with C.md:13, "`|H B| ≤ B₀
(L^j η)^{-1} |B|`, `|∇ H B| ≤ B₀ (L^j η)^{-2} |B|` on `Ω_j`", Theorem 3.12 of CMP 99b, at
`U = 1`): there are `B₀ ≥ 0`, `δ₀ > 0` and `ϱ₀`, depending on `d` and `L` only, such that for
separated domains (`ϱ ≥ ϱ₀`) and every axial order `o` the flat variational `H` at one colour
(`flatVariationalH`)
* is a right inverse of the line sums: the line sums over the bond `c'` of the column of `c` are
  `δ_{c c'}` (`Q H = 1`, `isLeast_constrainedMinimizer_multiscaleOneFormOperator_one`);
* satisfies the Landau condition `R D* H = 0` on every column (`flatLandauCodiff`; C.md:9);
* has the kernel bounds `|H((x, ν), c)| ≤ B₀ m_c^{-d} e^{-δ₀ D(y, c₋)} m_c^{-1}` and
  `|H((x + e_μ, ν), c) - H((x, ν), c)| ≤ B₀ ℓ(x)^{-1} m_c^{-d} e^{-δ₀ D(y, c₋)} m_c^{-1}`, `y` the
  corner of `x` (`exists_norm_euclideanField_le_sum_of_isMinimizer` at the datum `δ_c`, whose
  column is the minimiser). -/
theorem exists_norm_flatVariationalH_le [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ B₀ δ₀ ϱ₀ : ℝ, 0 ≤ B₀ ∧ 0 < δ₀ ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      (∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L c'.1.1.1 x = c'.1.1.2),
          ∑ t ∈ range (L ^ (c'.1.1.1 : ℕ)), flatVariationalH Unit o L k Ω
            ⟨((x + t • Pi.single c'.1.2 1, c'.1.2), ()), Or.inl (mem_univ _)⟩ (c, ()) =
          if c' = c then 1 else 0) ∧
      (∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, flatLandauCodiff Unit o L k Ω *ᵥ
        (fun b ↦ flatVariationalH Unit o L k Ω b (c, ())) = 0) ∧
      ∀ (x : ι → ZMod n) (ν : ι) (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω),
        ‖flatVariationalH Unit o L k Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
          B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
              (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ ∧
        ∀ μ : ι, ‖flatVariationalH Unit o L k Ω
            ⟨((x + Pi.single μ 1, ν), ()), Or.inl (mem_univ _)⟩ (c, ()) -
          flatVariationalH Unit o L k Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
          B₀ * (layerScale L k Ω x)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
              (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ := by
  obtain ⟨B₀, δ₀, ϱ₀, hB₀, hδ₀, H⟩ := exists_norm_euclideanField_le_sum_of_isMinimizer ι hL
  obtain ⟨ϱP, HP⟩ := exists_posDef_multiscaleOneFormOperator_one ι (by omega : 1 ≤ L) one_pos
  refine ⟨B₀, δ₀, max ϱ₀ ϱP, hB₀, hδ₀, fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep ↦ ?_⟩
  have hγ₀ := cellBound_one_pos (ι := ι) (one_pos : (0 : ℝ) < 1)
  have hQ₀ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hKQ₀ := isUnit_cornerGreenSq_layerCellSumMatrix univ
    (isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQ₀ univ)
  have hT := HP ϱ ((le_max_right _ _).trans hϱ) n k Ω o hgeom ho ho' hsep Unit
  have hls := fun B ↦ isLeast_constrainedMinimizer_multiscaleOneFormOperator_one hgeom ho ho'
    zero_le_one hγ₀ hQ₀ hKQ₀ (fun _ ↦ Iff.rfl) hT B
  have hcol (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
      flatVariationalH Unit o L k Ω *ᵥ Pi.single (c, ()) 1 =
        fun b ↦ flatVariationalH Unit o L k Ω b (c, ()) := by
    rw [mulVec_single_one]
    rfl
  refine ⟨fun c c' ↦ ?_, fun c ↦ ?_, fun x ν c ↦ ?_⟩
  · have h1 : ((levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
          Subtype.val *ᵥ (flatVariationalH Unit o L k Ω *ᵥ Pi.single (c, ()) 1)) (c', ()) =
        (Pi.single (c, ()) 1 : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × Unit → ℂ)
          (c', ()) :=
      congrFun (hls (Pi.single (c, ()) 1)).1.1 (c', ())
    rw [hcol, submatrix_id_val_mulVec (fun _ ↦ Or.inl (mem_univ _)), levelLineSumMatrix_mulVec,
      levelLineSum_one_eq_blockLineSum] at h1
    simp only [blockLineSum, euclideanField, WithLp.ofLp_sum, Finset.sum_apply] at h1
    rw [h1, Pi.single_apply]
    simp
  · have h : multiscaleLandauProjection univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
        (layerCellSumMatrix o L k Ω 1) 1 *ᵥ (((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix Subtype.val
            Subtype.val)ᴴ *ᵥ (flatVariationalH Unit o L k Ω *ᵥ Pi.single (c, ()) 1)) = 0 :=
      (hls (Pi.single (c, ()) 1)).1.2
    rw [hcol, mulVec_mulVec] at h
    exact h
  · have hmin := hls (Pi.single (c, ()) 1)
    have hH := H ϱ ((le_max_left _ _).trans hϱ) n k Ω o hgeom ho ho' hsep Unit
      (Pi.single (c, ()) 1) (flatVariationalH Unit o L k Ω *ᵥ Pi.single (c, ()) 1)
      hmin.1.1 hmin.1.2 (fun A' hA' hRA' ↦ hmin.2.1.2 ⟨A', ⟨hA', hRA'⟩, rfl⟩) x ν
    simp only [sqrt_sum_norm_single_unit_sq, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, ite_true] at hH
    refine ⟨?_, fun μ ↦ ?_⟩
    · have h := hH.1
      rw [norm_euclideanField_unit, hcol] at h
      exact h
    · have h := hH.2.1 μ
      rw [norm_euclideanField_sub_unit, hcol] at h
      exact h

end LatticeGauge.Multiscale
