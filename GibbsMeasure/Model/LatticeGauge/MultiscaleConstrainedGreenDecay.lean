/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovarianceDecay

/-!
# The constrained Green operator of the flat `1`-forms in the block Schur algebra

At the trivial gauge field on the torus `(ℤ/n)^ι` with a multiscale geometry, let
`T = multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a`, `G = T⁻¹`, `𝒬` the sum-normalised line sums of
the bonds of the levels, `H = G 𝒬* (𝒬 G 𝒬*)⁻¹` the constrained minimiser, `d₀` the flat
differences, `R` the Landau projection of the flat axial cell sum and `Gₛ` its Green function at
coupling `1` (rs17 §25.1). This file proves rs17 §25.6, (25.24) and the second bound of (25.25),
for the constrained Green operator of rs17 (7.9),

  `𝔊 = (1 - H 𝒬) G - G d₀ R d₀* G`.

* **The identity of rs17 §7.3 from (7.6)**:
  `inv_multiscaleOneFormOperator_one_mul_torusDiff_mul_landau` (`G d₀ R = d₀ Gₛ R`), from
  `gaugeFixed_one_mul_torusDiff_mul_inv_mul_landau` (rs17 (7.6), `T d₀ Gₛ R = d₀ R`): the flat
  curl of a gradient vanishes (`covariantCurlMatrix_one_mul_torusDiffMatrix_one`), `Δ Gₛ R = R`
  (`laplacianOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection`, from `Q' Gₛ R = 0`,
  `averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection`), and the line sums of a
  gauge direction of `N(Q')` vanish (`levelLineSumMatrix_one_mul_torusDiff_mul_inv_mul_landau`).
* **rs17 (7.7)** (CMP96 (2.31), (2.34)): `R d₀* G d₀ R = R`
  (`landau_mul_torusDiff_conjTranspose_mul_inv_mul_torusDiff_mul_landau`), `𝒬 G d₀ R = 0`
  (`levelLineSum_mul_inv_mul_torusDiff_mul_landau`) and `R d₀* G 𝒬* = 0`
  (`landau_mul_torusDiff_conjTranspose_mul_inv_mul_levelLineSum_conjTranspose`).
* **rs17 (25.24)**: `scale_inv_mul_constrainedGreen_mul_scale_inv_eq`,
  `S⁻¹ 𝔊 S⁻¹ = A - A Y* Ĉ⁻¹ Y A - U R U*` with `A = S⁻¹ G S⁻¹`, `Y` the normalised line mass,
  `Ĉ` the normalised line covariance and `U = S⁻¹ d₀ Gₛ`; abstract form
  `Matrix.diagonal_inv_mul_constrainedCovariance_sub_mul_diagonal_inv` (from `G d₀ R = d₀ Gₛ R` and
  `R² = R = R*`, `G d₀ R d₀* G = d₀ Gₛ R Gₛ d₀*`).
* **rs17 (25.25), second bound**: `blockSchurNorm_scale_inv_mul_constrainedGreen_le` at one geometry
  (`𝒩_σ(S⁻¹ 𝔊 S⁻¹) ≤ N_A + (N_A y N_C) (y N_A) + N_U² N_R`, from
  `blockSchurNorm_scale_inv_constrainedMinimizer_mul_lineMass_mul_le`, the case `X = A` of
  `blockSchurNorm_mul_lineMass_conjTranspose_mul_mul_lineMass_mul_le`, and
  `blockSchurNorm_scale_inv_torusDiff_mul_mul_conjTranspose_le`), assembled from the bounds of
  (25.5), (25.17) and (25.20) in `blockSchurNorm_scale_inv_mul_constrainedGreen_le_of_bounds`
  (`𝒩_ν(R) ≤ 1 + N_Z² N_J`: `blockSchurNorm_multiscaleLandauProjection_univ_le`), and uniformly
  in the volume, the depth, the domains and the colour type (colour-free constants, by the
  Kronecker pairs of `MultiscaleColourFree`) in `exists_blockSchurNorm_constrainedGreen_le`:
  `𝒩_σ(S⁻¹ 𝔊 S⁻¹) ≤ g₀ = a₀ + a₀² y₀² c_I + u₀² r₀`.

**Source strength.** The constant `g₀` is the printed one, with `a₀ = 2 e^{2 d t} κ_τ / γ`,
`y₀ = 2 max(2 L^d, 4 d) e^{ν R_Q}`, `c_I = 4 d C_J κ_σ`, `u₀ = c_g L κ_ν`,
`r₀ = 1 + (c₀ L κ_ν)² c_K κ_ν`; the proof gives `y₀ / 2`. The constants `c_g, c₀, c_K` of (25.1)
enter both `p₀` (through the hypothesis on `t`) and `u₀, r₀`, as in rs17: the witnesses of the
endpoint chain and of `exists_blockSchurNorm_landau_le` are joined by their maxima. The rate is any
`σ` with `2 σ ≤ t_C` (rs17: `σ = t_C / 2`). `R` is the Landau projection of the flat axial cell
sum, which is the projection of `T` for every averaging `Q'` with its kernel
(`multiscaleLandauProjection_eq_of_ker`), and `Gₛ` is its Green function at coupling `1`
(rs17 §25.1: "the scalar mass may be fixed to `a = 1`").

## References

* rs17 `solution-r7.md`, §7.3, (7.6), (7.7), (7.9); §25.6, (25.24), (25.25).
* T. Bałaban, *Propagators for lattice gauge theories in a background field*, CMP 99 (1985), 389.
-/

@[expose] public section

open Finset Matrix RCLike
open scoped NNReal Matrix.Norms.L2Operator ComplexOrder

namespace Matrix

variable {m l s 𝕜 : Type*} [Fintype m] [Fintype l] [Fintype s] [DecidableEq m] [DecidableEq l]
  [RCLike 𝕜]

/-- **The rescaled constrained covariance** (rs17 (25.24), abstract): if `G D R = D Gₛ R` (rs17
§7.3, from (7.6)) for a star projection `R` and Hermitian `G`, `Gₛ`, then for real nonvanishing
scalings `a`, `b`, `a⁻¹ ((1 - H X) G - G D R Dᴴ G) a⁻¹ = A - (A Yᴴ Ĉ⁻¹) (Y A) - U R Uᴴ` with
`H = G Xᴴ (X G Xᴴ)⁻¹`, `A = a⁻¹ G a⁻¹`, `Y = b X a`, `Ĉ = b (X G Xᴴ) b`, `U = a⁻¹ D Gₛ`. -/
theorem diagonal_inv_mul_constrainedCovariance_sub_mul_diagonal_inv (G : Matrix m m 𝕜)
    (X : Matrix l m 𝕜) (D : Matrix m s 𝕜) (R Gs : Matrix s s 𝕜) {a : m → ℝ} {b : l → ℝ}
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (hG : G.IsHermitian) (hR : IsStarProjection R)
    (h77 : G * D * R = D * Gs * R) :
    diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) *
        ((1 - constrainedMinimizer G X * X) * G - G * D * R * Dᴴ * G) *
        diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) =
      diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) * G * diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) -
        ((diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) * G * diagonal (fun i ↦ ((a i)⁻¹ : 𝕜))) *
          (diagonal (fun i ↦ (b i : 𝕜)) * X * diagonal (fun i ↦ (a i : 𝕜)))ᴴ *
          (diagonal (fun i ↦ (b i : 𝕜)) * (X * G * Xᴴ) * diagonal (fun i ↦ (b i : 𝕜)))⁻¹) *
        ((diagonal (fun i ↦ (b i : 𝕜)) * X * diagonal (fun i ↦ (a i : 𝕜))) *
          (diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) * G * diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)))) -
        (diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) * D * Gs) * R *
          (diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) * D * Gs)ᴴ := by
  have h1 : diagonal (fun i ↦ (a i : 𝕜)) * diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i ↦ mul_inv_cancel₀ (by exact_mod_cast ha i))
  have h2 : diagonal (fun i ↦ ((b i)⁻¹ : 𝕜)) * diagonal (fun i ↦ (b i : 𝕜)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i ↦ inv_mul_cancel₀ (by exact_mod_cast hb i))
  have hsa : (diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)))ᴴ = diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i ↦ by simp)
  have hH := diagonal_inv_mul_constrainedMinimizer_mul_diagonal_inv G X ha hb
  -- the gauge term
  have hgauge : G * D * R * Dᴴ * G = D * Gs * R * (D * Gs)ᴴ := by
    have hRR : R = R * R := hR.isIdempotentElem.eq.symm
    have hRs : Rᴴ = R := hR.isSelfAdjoint
    have hGDR : (G * D * R)ᴴ = R * Dᴴ * G := by
      rw [conjTranspose_mul, conjTranspose_mul, hRs, hG.eq, Matrix.mul_assoc]
    calc G * D * R * Dᴴ * G = G * D * R * (R * Dᴴ * G) := by
          conv_lhs => rw [hRR]
          simp only [Matrix.mul_assoc]
      _ = (D * Gs * R) * (D * Gs * R)ᴴ := by rw [← hGDR, h77]
      _ = D * Gs * (R * Rᴴ) * (D * Gs)ᴴ := by
          rw [conjTranspose_mul (D * Gs) R]
          simp only [Matrix.mul_assoc]
      _ = D * Gs * R * (D * Gs)ᴴ := by rw [hRs, ← hRR]
  have hU : (diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) * D * Gs)ᴴ =
      (D * Gs)ᴴ * diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) := by
    rw [Matrix.mul_assoc, conjTranspose_mul, hsa]
  rw [hgauge, hU, ← hH]
  calc diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) *
        ((1 - constrainedMinimizer G X * X) * G - D * Gs * R * (D * Gs)ᴴ) *
        diagonal (fun i ↦ ((a i)⁻¹ : 𝕜))
      = diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) * G * diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) -
          diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) * constrainedMinimizer G X *
            (diagonal (fun i ↦ ((b i)⁻¹ : 𝕜)) * diagonal (fun i ↦ (b i : 𝕜))) * X *
            (diagonal (fun i ↦ (a i : 𝕜)) * diagonal (fun i ↦ ((a i)⁻¹ : 𝕜))) * G *
            diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) -
          diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) * D * Gs * R * ((D * Gs)ᴴ *
            diagonal (fun i ↦ ((a i)⁻¹ : 𝕜))) := by
        rw [h1, h2, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

end Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- The flat gauge field. -/
local notation "𝟙" =>
  (1 : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))

/-- The flat differences read on the `1`-form coordinates of the torus. -/
local notation "𝒟" => Matrix.submatrix (torusDiffMatrix 𝟙)
  (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
  (Subtype.val : {x : (ι → ZMod n) × κ // Prod.fst x ∈ (univ : Finset (ι → ZMod n))} →
    (ι → ZMod n) × κ)

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### rs17 §7.3, (7.6) and (7.7), at the flat operator of the `1`-forms -/

/-- **`Q' G' R = 0`** (rs17 §7.2): the Landau projection maps into the kernel of the averaged
Green function, if `Q' G'² Q'*` is invertible. -/
theorem averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (hK : IsUnit (cornerGreenSq S L k Ω U Q a)) :
    averageOn S L k Ω Q * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
      multiscaleLandauProjection S L k Ω U Q a = 0 := by
  have h : averageOn S L k Ω Q * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
      ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ *
        (cornerGreenSq S L k Ω U Q a)⁻¹ *
        (averageOn S L k Ω Q * (multiscaleOperatorOn S L k Ω U Q a)⁻¹)) =
      cornerGreenSq S L k Ω U Q a * (cornerGreenSq S L k Ω U Q a)⁻¹ *
        (averageOn S L k Ω Q * (multiscaleOperatorOn S L k Ω U Q a)⁻¹) := by
    rw [cornerGreenSq]
    simp only [Matrix.mul_assoc]
  rw [multiscaleLandauProjection, Matrix.mul_sub, Matrix.mul_one, h,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hK), Matrix.one_mul, sub_self]

/-- **`Δ G' R = R`** (rs17 §7.2): on the range of the Landau projection the Green function
inverts the Laplacian, `Δ_U G' R = R`, if `G'` and `Q' G'² Q'*` are invertible and the averaging
reads each cell only on its sites. -/
theorem laplacianOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    (hK : IsUnit (cornerGreenSq S L k Ω U Q a)) :
    laplacianOn S U * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
      multiscaleLandauProjection S L k Ω U Q a = multiscaleLandauProjection S L k Ω U Q a := by
  have hdec := multiscaleOperatorOn_eq_add (U := U) (a := a) hgeom hsupp S hS
  have hΔ : laplacianOn S U = multiscaleOperatorOn S L k Ω U Q a -
      (averageOn S L k Ω Q)ᴴ * cornerWeight S L k Ω a * averageOn S L k Ω Q := by
    rw [hdec, add_sub_cancel_right]
  have h0 := averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection S U Q a hK
  rw [hΔ, Matrix.sub_mul, Matrix.sub_mul,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB), Matrix.one_mul]
  have h1 : (averageOn S L k Ω Q)ᴴ * cornerWeight S L k Ω a * averageOn S L k Ω Q *
      (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * multiscaleLandauProjection S L k Ω U Q a =
      (averageOn S L k Ω Q)ᴴ * cornerWeight S L k Ω a * (averageOn S L k Ω Q *
        (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * multiscaleLandauProjection S L k Ω U Q a) := by
    simp only [Matrix.mul_assoc]
  rw [h1, h0, Matrix.mul_zero, sub_zero]

/-- **The flat curl of a gradient vanishes**, as matrices: `C D = 0` at `U = 1`. -/
theorem covariantCurlMatrix_one_mul_torusDiffMatrix_one :
    covariantCurlMatrix (Pi.single · 1)
        𝟙 *
      torusDiffMatrix 𝟙 = 0 :=
  Matrix.ext_iff_mulVec.2 fun w ↦ by
    rw [← mulVec_mulVec, covariantCurlMatrix_one_mulVec_torusDiffMatrix_one_mulVec, zero_mulVec]


/-- **The line sums of a gauge direction of the range of `G' R` vanish** (rs17 §7.3, `Q d₀ λ = 0`
below (7.6)):
at `U = 1`, `Q D G' R = 0` for the flat axial cell sum at coupling `1`. -/
theorem levelLineSumMatrix_one_mul_torusDiff_mul_inv_mul_landau [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι) :
    levelLineSumMatrix univ o L k Ω 𝟙 *
        (torusDiffMatrix 𝟙).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        (multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹ *
        multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 = 0 := by
  have hK := isUnit_cornerGreenSq_layerCellSumMatrix univ
    (isUnit_multiscaleOperatorOn_layerCellSumMatrix_one (κ := κ) hgeom o)
  refine Matrix.ext_iff_mulVec.2 fun v ↦ ?_
  set l := ((multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹ *
    multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1) *ᵥ v with hl
  have h0 : averageOn univ L k Ω (layerCellSumMatrix o L k Ω
      𝟙) *ᵥ l = 0 := by
    rw [hl, mulVec_mulVec, ← Matrix.mul_assoc,
      averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ 1 _ 1 hK,
      zero_mulVec]
  have hw := (averageOn_univ_layerCellSumMatrix_one_mulVec_eq_zero_iff o l).1 h0
  have e : (levelLineSumMatrix univ o L k Ω 𝟙 * (torusDiffMatrix 𝟙).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
          (ι → ZMod n) × κ) *
      (multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹ *
      multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1) *ᵥ v =
      levelLineSumMatrix univ o L k Ω 𝟙 *ᵥ ((torusDiffMatrix 𝟙).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
          (ι → ZMod n) × κ) *ᵥ l) := by
    rw [hl, mulVec_mulVec, mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  rw [e, zero_mulVec, submatrix_mulVec_univ]
  exact levelLineSumMatrix_one_mulVec_torusDiffMatrix_one_mulVec hgeom univ o hw

/-- **The flat gauge-fixed operator on a gauge direction of the range of `R`** (rs17 (7.6)):
`(½ Cᴴ C + D R Dᴴ + Qᴴ W Q) D G' R = D R` at `U = 1`, `G'` the Green function of the flat axial
cell sum at coupling `1` and `R` its Landau projection. -/
theorem gaugeFixed_one_mul_torusDiff_mul_inv_mul_landau [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    (W : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) :
    ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1)
          𝟙)ᴴ *
        covariantCurlMatrix (Pi.single · 1)
          𝟙) +
      (torusDiffMatrix 𝟙).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 *
        ((torusDiffMatrix 𝟙).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ))ᴴ +
      (levelLineSumMatrix univ o L k Ω
        𝟙)ᴴ * diagonal W *
        levelLineSumMatrix univ o L k Ω
          𝟙)) *
      ((torusDiffMatrix 𝟙).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        (multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹ *
        multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1) =
      (torusDiffMatrix 𝟙).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 := by
  have hB := isUnit_multiscaleOperatorOn_layerCellSumMatrix_one (κ := κ) hgeom o
  have hK := isUnit_cornerGreenSq_layerCellSumMatrix univ hB
  set C := covariantCurlMatrix (Pi.single · 1)
    𝟙 with hCdef
  set X := (torusDiffMatrix 𝟙).submatrix id
    (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) with hX
  set R := multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω
    𝟙) 1 with hR
  set Gs := (multiscaleOperatorOn univ L k Ω 1 (layerCellSumMatrix o L k Ω
    𝟙) 1)⁻¹ with hGs
  set Q := levelLineSumMatrix univ o L k Ω
    𝟙 with hQ
  have hCX : C * X = 0 := Matrix.ext_iff_mulVec.2 fun v ↦ by
    rw [← mulVec_mulVec, hX, submatrix_mulVec_univ, hCdef,
      covariantCurlMatrix_one_mulVec_torusDiffMatrix_one_mulVec, zero_mulVec]
  have hΔ : Xᴴ * X * Gs * R = R := by
    rw [hX, ← laplacianOn_eq_conjTranspose_mul]
    exact laplacianOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection hgeom
      (fun _ _ h ↦ layerCellSumMatrix_apply_ne_zero h) univ (fun _ _ ↦ mem_univ _) hB hK
  have hQX : Q * X * Gs * R = 0 := levelLineSumMatrix_one_mul_torusDiff_mul_inv_mul_landau hgeom o
  have hRR : R * R = R := (isStarProjection_multiscaleLandauProjection univ hK).isIdempotentElem.eq
  calc ((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C) + X * R * Xᴴ + Qᴴ * diagonal W * Q)) * (X * Gs * R)
      = ((1 / 2 : ℝ) : ℂ) • (Cᴴ * (C * X * Gs * R)) + X * R * (Xᴴ * X * Gs * R) +
          Qᴴ * diagonal W * (Q * X * Gs * R) := by
        simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = X * R := by
        rw [hCX, hΔ, hQX, Matrix.mul_assoc X R R, hRR]
        simp

/-- **The identity of rs17 §7.3 from (7.6)** (`G d₀ r = d₀ λ` for `r = Δ₀ λ`), at the flat operator
of the `1`-forms of the torus: `G d₀ R = d₀ Gₛ R`, with
`G = T⁻¹`, `T = multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a` for an averaging `Q'` of the cells
with the kernel of the axial cell sum, `d₀` the flat differences read on the `1`-form
coordinates, `Gₛ = G'` the Green function of the flat axial cell sum at coupling `1` and `R` its
Landau projection (the one gauge projection, `multiscaleLandauProjection_eq_of_ker`). `T` is
invertible by `posDef_multiscaleOneFormOperator_one`. -/
theorem inv_multiscaleOneFormOperator_one_mul_torusDiff_mul_landau [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {a : ℝ} (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hQ : IsCellAverage L k Ω 𝟙 Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 1 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0)
    (hT : IsUnit (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω
      𝟙) a)) :
    (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω
        𝟙) a)⁻¹ *
      (torusDiffMatrix 𝟙).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
      multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 =
    (torusDiffMatrix 𝟙).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
      (multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹ *
      multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 := by
  have hbij : Function.Bijective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    ⟨Subtype.val_injective, fun b ↦ ⟨⟨b, Or.inl (mem_univ _)⟩, rfl⟩⟩
  have hTe := multiscaleOneFormOperator_one_eq_submatrix hgeom ho ho' ha hγ hQ hKQ hker
  have hM := gaugeFixed_one_mul_torusDiff_mul_inv_mul_landau (κ := κ) hgeom o
    (fun b : LevelBond univ L k Ω × κ ↦ ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ))
  have hsub (P : Matrix (((ι → ZMod n) × ι) × κ)
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
      (N : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
        {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ) :
      (P * N).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) id =
        P.submatrix Subtype.val id * N := by
    ext i j
    simp only [submatrix_apply, Matrix.mul_apply, id]
  have hTX : multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω
        𝟙) a *
      ((torusDiffMatrix 𝟙).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
      (multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹ *
      multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1) =
      (torusDiffMatrix 𝟙).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
      multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 := by
    have e1 := hsub ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
      unitary (𝔼 →L[ℂ] 𝔼))).submatrix id Subtype.val *
        (multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹)
      (multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)
    have e2 := hsub ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
      unitary (𝔼 →L[ℂ] 𝔼))).submatrix id Subtype.val)
      (multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹
    have e3 := hsub ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
      unitary (𝔼 →L[ℂ] 𝔼))).submatrix id Subtype.val)
      (multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)
    simp only [submatrix_submatrix, Function.id_comp, Function.comp_id] at e2 e3
    rw [e2] at e1
    rw [hTe, ← e1, ← e3, ← submatrix_mul _ _ _ _ _ hbij, hM]
  rw [Matrix.mul_assoc, ← hTX, ← Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hT), Matrix.one_mul]

/-- **rs17 (7.7), first identity** (CMP96 (2.31)), at the flat operator of the `1`-forms of the
torus: `R d₀* G d₀ R = R`, from `G d₀ R = d₀ Gₛ R`
(`inv_multiscaleOneFormOperator_one_mul_torusDiff_mul_landau`), `d₀* d₀ = Δ`
(`laplacianOn_eq_conjTranspose_mul`), `Δ Gₛ R = R`
(`laplacianOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection`) and `R² = R`. -/
theorem landau_mul_torusDiff_conjTranspose_mul_inv_mul_torusDiff_mul_landau [Nonempty ι]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {a : ℝ} (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hQ : IsCellAverage L k Ω 𝟙 Q' a γ) (hKQ : IsUnit (cornerGreenSq univ L k Ω 𝟙 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 𝟙) *ᵥ l = 0)
    (hT : IsUnit (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙)
      a)) :
    multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 * (𝒟)ᴴ *
        (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
        𝒟 * multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 =
      multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 := by
  have hB := isUnit_multiscaleOperatorOn_layerCellSumMatrix_one (κ := κ) hgeom o
  have hK := isUnit_cornerGreenSq_layerCellSumMatrix univ hB
  have h77 := inv_multiscaleOneFormOperator_one_mul_torusDiff_mul_landau hgeom ho ho' ha hγ hQ hKQ
    hker hT
  have hbij : Function.Bijective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    ⟨Subtype.val_injective, fun b ↦ ⟨⟨b, Or.inl (mem_univ _)⟩, rfl⟩⟩
  have hDD : laplacianOn univ 𝟙 = (𝒟)ᴴ * 𝒟 := by
    rw [laplacianOn_eq_conjTranspose_mul, ← submatrix_id_id
      (((torusDiffMatrix 𝟙).submatrix id (Subtype.val :
        {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → (ι → ZMod n) × κ))ᴴ *
      (torusDiffMatrix 𝟙).submatrix id (Subtype.val :
        {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → (ι → ZMod n) × κ)),
      submatrix_mul _ _ _ _ _ hbij]
    rfl
  have hΔ := laplacianOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection hgeom
    (fun _ _ h ↦ layerCellSumMatrix_apply_ne_zero h) univ (fun _ _ ↦ mem_univ _) hB hK
  have hRR := (isStarProjection_multiscaleLandauProjection univ hK).isIdempotentElem.eq
  calc _ = multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 * (𝒟)ᴴ *
        ((multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
          𝒟 * multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1) := by
        simp only [Matrix.mul_assoc]
    _ = multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 *
        ((𝒟)ᴴ * 𝒟 * (multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹ *
          multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1) := by
        rw [h77]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hDD, hΔ, hRR]

/-- **rs17 (7.7), second identity** (CMP96 (2.34)), at the flat operator of the `1`-forms of the
torus: `𝒬 G d₀ R = 0`, from `G d₀ R = d₀ Gₛ R` and `𝒬 d₀ Gₛ R = 0`
(`levelLineSumMatrix_one_mul_torusDiff_mul_inv_mul_landau`). -/
theorem levelLineSum_mul_inv_mul_torusDiff_mul_landau [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {a : ℝ} (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hQ : IsCellAverage L k Ω 𝟙 Q' a γ) (hKQ : IsUnit (cornerGreenSq univ L k Ω 𝟙 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 𝟙) *ᵥ l = 0)
    (hT : IsUnit (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙)
      a)) :
    (levelLineSumMatrix univ o L k Ω 𝟙).submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *
        (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
        𝒟 * multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 = 0 := by
  have h77 := inv_multiscaleOneFormOperator_one_mul_torusDiff_mul_landau hgeom ho ho' ha hγ hQ hKQ
    hker hT
  have hbij : Function.Bijective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    ⟨Subtype.val_injective, fun b ↦ ⟨⟨b, Or.inl (mem_univ _)⟩, rfl⟩⟩
  have hQD : (levelLineSumMatrix univ o L k Ω 𝟙).submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) * 𝒟 =
      levelLineSumMatrix univ o L k Ω 𝟙 * (torusDiffMatrix 𝟙).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
          (ι → ZMod n) × κ) := by
    rw [← submatrix_id_id (levelLineSumMatrix univ o L k Ω 𝟙 * (torusDiffMatrix 𝟙).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
        (ι → ZMod n) × κ)), submatrix_mul _ _ _ _ _ hbij]
    rfl
  calc _ = (levelLineSumMatrix univ o L k Ω 𝟙).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *
        ((multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
          𝒟 * multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1) := by
        simp only [Matrix.mul_assoc]
    _ = (levelLineSumMatrix univ o L k Ω 𝟙).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) * 𝒟 *
        (multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹ *
        multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 := by
        rw [h77]
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hQD]; exact levelLineSumMatrix_one_mul_torusDiff_mul_inv_mul_landau hgeom o

/-- **rs17 (7.7), third identity** (CMP96 (2.34)), at the flat operator of the `1`-forms of the
torus: `R d₀* G 𝒬* = 0`, the adjoint of `levelLineSum_mul_inv_mul_torusDiff_mul_landau` (`G` is
Hermitian and `R` a star projection). -/
theorem landau_mul_torusDiff_conjTranspose_mul_inv_mul_levelLineSum_conjTranspose [Nonempty ι]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {a : ℝ} (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hQ : IsCellAverage L k Ω 𝟙 Q' a γ) (hKQ : IsUnit (cornerGreenSq univ L k Ω 𝟙 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 𝟙) *ᵥ l = 0)
    (hT : IsUnit (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙)
      a)) :
    multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 * (𝒟)ᴴ *
        (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
        ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ = 0 := by
  have h := congrArg conjTranspose
    (levelLineSum_mul_inv_mul_torusDiff_mul_landau hgeom ho ho' ha hγ hQ hKQ hker hT)
  have hG : (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙)
      a)⁻¹.IsHermitian :=
    (posSemidef_multiscaleOneFormOperator univ 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙)
      ha).isHermitian.inv
  have hR := (isStarProjection_multiscaleLandauProjection univ
    (isUnit_cornerGreenSq_layerCellSumMatrix univ
      (isUnit_multiscaleOperatorOn_layerCellSumMatrix_one (κ := κ) hgeom o))).isSelfAdjoint
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_zero, hG.eq,
    ← star_eq_conjTranspose, hR.star_eq] at h
  simpa only [Matrix.mul_assoc] using h

/-! ### rs17 (25.24) and (25.25) -/

/-- **rs17 (25.24) at the flat operator of the `1`-forms of the torus**: with `G = T⁻¹`,
`T = multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a`, `H = G 𝒬* (𝒬 G 𝒬*)⁻¹`
(`Matrix.constrainedMinimizer`), `R` the Landau projection, `d₀` the flat differences and
`𝔊 = (1 - H 𝒬) G - G d₀ R d₀* G` (rs17 (7.9)): `S⁻¹ 𝔊 S⁻¹ = A - A Y* Ĉ⁻¹ Y A - U R U*`, with
`A = S⁻¹ G S⁻¹`, `Y = W₁^{1/2} 𝒬 S` the normalised line mass at coupling `1`,
`Ĉ = W₁^{1/2} (𝒬 G 𝒬*) W₁^{1/2}` and `U = S⁻¹ d₀ Gₛ`, `Gₛ` the Green function of the flat axial cell
sum at coupling `1` (rs17 §25.1). -/
theorem scale_inv_mul_constrainedGreen_mul_scale_inv_eq [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {a : ℝ} (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hQ : IsCellAverage L k Ω 𝟙 Q' a γ) (hKQ : IsUnit (cornerGreenSq univ L k Ω 𝟙 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 𝟙) *ᵥ l = 0)
    (hT : IsUnit (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙)
      a)) :
    diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
        ((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω 𝟙 Q'
              (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹
            ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val) *
            (levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val) *
          (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ -
        (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
          𝒟 *
          multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 *
          (𝒟)ᴴ *
          (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹) *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) =
      diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
        (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) -
      ((diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
          (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) *
        ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω 𝟙 *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
          id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val *
            (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
            ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val)ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹) *
      ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω 𝟙 *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
          id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
          (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)))) -
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
          𝒟 *
          (multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹) *
        multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 *
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
          𝒟 *
          (multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹)ᴴ := by
  have hL : 0 < L := hgeom.one_le
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hL x
  have hW (j : ℕ) : 0 < √(levelBondWeight (Fintype.card ι) L j 1) :=
    Real.sqrt_pos.2 (by unfold levelBondWeight; exact div_pos one_pos (pow_pos (pow_pos
      (by exact_mod_cast hL) _) _))
  have h77 := inv_multiscaleOneFormOperator_one_mul_torusDiff_mul_landau hgeom ho ho' ha hγ hQ hKQ
    hker hT
  have hG : (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙)
      a)⁻¹.IsHermitian :=
    (posSemidef_multiscaleOneFormOperator univ 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙)
      ha).isHermitian.inv
  have hR := isStarProjection_multiscaleLandauProjection univ
    (isUnit_cornerGreenSq_layerCellSumMatrix univ
      (isUnit_multiscaleOperatorOn_layerCellSumMatrix_one (κ := κ) hgeom o))
  have h := Matrix.diagonal_inv_mul_constrainedCovariance_sub_mul_diagonal_inv (𝕜 := ℂ)
    (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹
    ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val)
    (𝒟)
    (multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)
    (multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹
    (a := fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerScale L k Ω i.1.1.1)
    (b := fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      √(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1))
    (fun i ↦ (hℓ _).ne') (fun r ↦ (hW _).ne') hG hR h77
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_inv] at h
  have hY : (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω 𝟙 *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
          id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) =
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        (levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)) := by
    ext r i
    simp only [submatrix_apply, id, mul_diagonal, diagonal_mul]
  rw [hY]
  exact h

/-- **The gauge term of rs17 (25.24) in the block Schur algebra**: `𝒩_σ(U R U*) ≤ 𝒩_σ(U)² 𝒩_σ(R)`
for `U = S⁻¹ d₀ Gₛ` on the `1`-form coordinates of the torus, read off the bound on the links. -/
theorem blockSchurNorm_scale_inv_torusDiff_mul_mul_conjTranspose_le {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {σ NU NR : ℝ} (hσ : 0 ≤ σ)
    (Gs R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (hU : (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
          layerCorner L k Ω x.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)⁻¹) *
          (torusDiffMatrix 𝟙).submatrix id Subtype.val * Gs) : ℝ) ≤ NU)
    (hR : (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
          layerCorner L k Ω x.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
          layerCorner L k Ω x.1.1) R : ℝ) ≤ NR) :
    (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      ((diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * 𝒟 * Gs) * R *
          (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * 𝒟 * Gs)ᴴ) : ℝ) ≤ NU ^ 2 * NR := by
  set Dc := layerDist 𝕋 (L : ℝ) k Ω with hDc
  have hwc : ∀ i j k, expWeight σ Dc i k ≤ expWeight σ Dc i j * expWeight σ Dc j k :=
    expWeight_le_mul hσ fun x y z ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _
  have hsymmc : ∀ y y', expWeight σ Dc y y' = expWeight σ Dc y' y := fun y y' ↦
    NNReal.coe_inj.1 (by rw [coe_expWeight, coe_expWeight, hDc, layerDist_comm (Nat.cast_nonneg L)])
  set Uf := diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)⁻¹) *
    (torusDiffMatrix 𝟙).submatrix id Subtype.val * Gs with hUf
  have hUb : diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * 𝒟 * Gs =
      Uf.submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) id := by
    ext i x
    rw [hUf, Matrix.mul_assoc, Matrix.mul_assoc, submatrix_apply, diagonal_mul, diagonal_mul]
    simp only [Matrix.mul_apply, submatrix_apply, id, Complex.ofReal_inv]
  have hU' : (blockSchurNorm (expWeight σ Dc)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
        layerCorner L k Ω x.1.1)
      (Uf.submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) id) : ℝ) ≤
      NU :=
    (l2_blockSchurNorm_submatrix_le (w := expWeight σ Dc)
      (p := fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (q := fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
        layerCorner L k Ω x.1.1) Subtype.val_injective Function.injective_id Uf).trans hU
  rw [hUb]
  refine (NNReal.coe_le_coe.2 (l2_blockSchurNorm_mul_mul_conjTranspose_le hwc hsymmc
    (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
    (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
      layerCorner L k Ω x.1.1) _ R)).trans ?_
  rw [NNReal.coe_mul, NNReal.coe_pow]
  exact mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) hU' 2) hR (NNReal.coe_nonneg _)
    (sq_nonneg _)

/-- **`(X Y* Z) (Y A)` in the block Schur algebra** (the constrained terms of rs17 (25.24) and
(25.26)): under the separation `4 d L ≤ ϱ`, `𝒩_σ(X) ≤ N_X` (the rows of `X` labelled by the corners
`q`), `𝒩_σ(Z) ≤ N_Z` (the coarse bonds labelled by themselves with the pseudometric of their
anchors) and `𝒩_σ(A) ≤ N_A` give `𝒩_σ((X Y* Z) (Y A)) ≤ (N_X y N_Z) (y N_A)`,
`y = max(2 L^d, 4 d) e^{σ R_Q}` (`blockSchurNorm_mul_lineMass_conjTranspose_mul_le` and the line
mass bound `blockSchurNorm_lineMass_le`). -/
theorem blockSchurNorm_mul_lineMass_conjTranspose_mul_mul_lineMass_mul_le {m : Type*} [Fintype m]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {σ NX NZ NA : ℝ} (hσ : 0 ≤ σ) (q : m → ι → ZMod n)
    (X : Matrix m (BondOn (univ : Finset (ι → ZMod n)) κ) ℂ)
    (Z : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (A : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ)
    (hX : (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω)) q
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1) X : ℝ) ≤ NX)
    (hZ : (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist 𝕋 (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω)) Z : ℝ) ≤ NZ)
    (hA : (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1) A : ℝ) ≤ NA) :
    (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω)) q
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (X * ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 𝟙 *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
              ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
            id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *
          Z *
        ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 𝟙 *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
              ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
            id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *
          A)) : ℝ) ≤
      NX * (((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (σ * (4 * Fintype.card ι * L + 4))) * NZ *
        ((((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (σ * (4 * Fintype.card ι * L + 4))) * NA) := by
  set D := fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
    layerDist 𝕋 (L : ℝ) k Ω
      (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
      (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v) with hD
  have hw : ∀ i j k, expWeight σ D i k ≤ expWeight σ D i j * expWeight σ D j k :=
    expWeight_le_mul hσ fun x y z ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _
  set qX := fun x : m ↦ (Sum.inl (q x) : (ι → ZMod n) ⊕ LevelBond univ L k Ω)
  set qc := fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
    (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω)
  set pr := fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
    (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω)
  set Yf := diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
    levelLineSumMatrix univ o L k Ω 𝟙 *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)) with hYf
  set Ym := Yf.submatrix id
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) with hYm
  set y := ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
    Real.exp (σ * (4 * Fintype.card ι * L + 4)) with hy
  have hH := blockSchurNorm_mul_lineMass_conjTranspose_mul_le o hgeom hϱ hsep hσ q X Z hX hZ
  have hY := (l2_blockSchurNorm_submatrix_le (e := id)
    (e' := (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))
    Function.injective_id Subtype.val_injective (expWeight σ D) pr
    (fun b : ((ι → ZMod n) × ι) × κ ↦
      (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω)) Yf).trans
    (blockSchurNorm_lineMass_le o hgeom hϱ hsep 𝟙 zero_le_one hσ (S := univ) (κ := κ))
  rw [Real.sqrt_one, one_mul] at hY
  have hA' := (l2_blockSchurNorm_comp_le_of_injective Sum.inl_injective (expWeight σ D)
    (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
    (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1) A).trans hA
  have hNA : 0 ≤ NA := (NNReal.coe_nonneg _).trans hA'
  have hy0 : 0 ≤ y := by positivity
  have hYA : (blockSchurNorm (expWeight σ D) pr qc (Ym * A) : ℝ) ≤ y * NA :=
    (NNReal.coe_le_coe.2 (l2_blockSchurNorm_mul_le hw pr qc qc Ym A)).trans
      (by rw [NNReal.coe_mul]; exact mul_le_mul hY hA' (NNReal.coe_nonneg _) hy0)
  have hNH : 0 ≤ NX * y * NZ := (NNReal.coe_nonneg _).trans hH
  exact (l2_blockSchurNorm_le_of_injective Sum.inl_injective (expWeight σ D) _ _ _).trans
      ((NNReal.coe_le_coe.2 (l2_blockSchurNorm_mul_le hw qX pr qc _ _)).trans
        (by rw [NNReal.coe_mul]; exact mul_le_mul hH hYA (NNReal.coe_nonneg _) hNH))

/-- **The constrained term of rs17 (25.24) in the block Schur algebra**: under the separation
`4 d L ≤ ϱ`, `𝒩_σ(A) ≤ N_A` and `𝒩_σ(Ĉ⁻¹) ≤ N_C` give `𝒩_σ((A Y* Ĉ⁻¹) (Y A)) ≤ (N_A y N_C) (y N_A)`,
`y = max(2 L^d, 4 d) e^{σ R_Q}` (`blockSchurNorm_scale_inv_mul_constrainedMinimizer_le` and the line
mass bound `blockSchurNorm_lineMass_le`). -/
theorem blockSchurNorm_scale_inv_constrainedMinimizer_mul_lineMass_mul_le {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {σ NA NC : ℝ} (hσ : 0 ≤ σ)
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ)
    (hA : (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * G *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤ NA)
    (hC : (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist 𝕋 (L : ℝ) k Ω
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
          ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val * G *
            ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val)ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ : ℝ) ≤ NC) :
    (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (((diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * G *
            diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) *
          ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 𝟙 *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
              ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
            id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
            ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val * G *
              ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val)ᴴ) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹) *
        ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 𝟙 *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
              ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
            id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *
          (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * G *
            diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))))) : ℝ) ≤
      NA * (((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (σ * (4 * Fintype.card ι * L + 4))) * NC *
        ((((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (σ * (4 * Fintype.card ι * L + 4))) * NA) :=
  blockSchurNorm_mul_lineMass_conjTranspose_mul_mul_lineMass_mul_le o hgeom hϱ hsep hσ
    (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1) _ _ _ hA hC hA

/-- **rs17 (25.25), second bound, at one geometry**: under the separation `4 d L ≤ ϱ`, if
`𝒩_σ(A) ≤ N_A` (`A = S⁻¹ G S⁻¹`, the bonds grouped by the cells of their base sites),
`𝒩_σ(Ĉ⁻¹) ≤ N_C` (the coarse bonds labelled by themselves with the pseudometric of their anchors),
`𝒩_σ(U) ≤ N_U` (`U = S⁻¹ d₀ Gₛ` on the links) and `𝒩_σ(R) ≤ N_R`, `σ ≥ 0`, then
`𝒩_σ(A - A Y* Ĉ⁻¹ Y A - U R U*) ≤ N_A + (N_A y N_C) (y N_A) + N_U² N_R`,
`y = max(2 L^d, 4 d) e^{σ R_Q}`; with `N_A = a₀`, `N_C = c_I`, `N_U = u₀`, `N_R = r₀` this is
`g₀ = a₀ + a₀² y₀² c_I + u₀² r₀` (here with `y₀ / 2`). -/
theorem blockSchurNorm_scale_inv_mul_constrainedGreen_le {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {σ NA NC NU NR : ℝ} (hσ : 0 ≤ σ)
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ)
    (Gs R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (hA : (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * G *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤ NA)
    (hC : (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist 𝕋 (L : ℝ) k Ω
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
          ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val * G *
            ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val)ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ : ℝ) ≤ NC)
    (hU : (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
          layerCorner L k Ω x.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)⁻¹) *
          (torusDiffMatrix 𝟙).submatrix id Subtype.val * Gs) : ℝ) ≤ NU)
    (hR : (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
          layerCorner L k Ω x.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
          layerCorner L k Ω x.1.1) R : ℝ) ≤ NR) :
    (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * G *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) -
        ((diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * G *
            diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) *
          ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 𝟙 *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
              ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
            id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
            ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val * G *
              ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val)ᴴ) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹) *
        ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 𝟙 *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
              ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
            id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *
          (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * G *
            diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)))) -
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            𝒟 * Gs) * R *
          (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            𝒟 * Gs)ᴴ) : ℝ) ≤
      NA + NA * (((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (σ * (4 * Fintype.card ι * L + 4))) * NC *
        ((((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (σ * (4 * Fintype.card ι * L + 4))) * NA) + NU ^ 2 * NR := by
  refine (NNReal.coe_le_coe.2 (l2_blockSchurNorm_sub_le _ _ _ _)).trans ?_
  rw [NNReal.coe_add]
  refine add_le_add ((NNReal.coe_le_coe.2 (l2_blockSchurNorm_sub_le _ _ _ _)).trans ?_)
    (blockSchurNorm_scale_inv_torusDiff_mul_mul_conjTranspose_le hσ Gs R hU hR)
  rw [NNReal.coe_add]
  exact add_le_add hA
    (blockSchurNorm_scale_inv_constrainedMinimizer_mul_lineMass_mul_le o hgeom hϱ hsep hσ G hA hC)

/-- **The Landau projection of the flat axial cell sum in the block Schur algebra** (rs17 (25.7),
second bound, at one geometry): `𝒩_ν(R) ≤ 1 + N_Z² N_J` if `𝒩_ν(Z) ≤ N_Z` and `𝒩_ν(J) ≤ N_J`, from
`R = I - Z J Z*` (`multiscaleLandauProjection_eq_one_sub_normalised`). -/
theorem blockSchurNorm_multiscaleLandauProjection_univ_le {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    {ν NZ NJ : ℝ} (hν : 0 ≤ ν)
    (hZ : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
        layerCorner L k Ω x.1.1)
      (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
      ((multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹ *
        (averageOn univ L k Ω (layerCellSumMatrix o L k Ω 𝟙))ᴴ *
        diagonal fun i : CornerIndex L k Ω univ κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) : ℝ) ≤ NZ)
    (hJ : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun i : CornerIndex L k Ω univ κ ↦ i.1.1) (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
      (diagonal (fun i : CornerIndex L k Ω univ κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
        (cornerGreenSq univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹ *
        diagonal (fun i : CornerIndex L k Ω univ κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) : ℝ) ≤ NJ) :
    (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
        layerCorner L k Ω x.1.1)
      (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
        layerCorner L k Ω x.1.1)
      (multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1) : ℝ) ≤
      1 + NZ ^ 2 * NJ := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set D := layerDist 𝕋 (L : ℝ) k Ω with hD
  have hw : ∀ i j k, expWeight ν D i k ≤ expWeight ν D i j * expWeight ν D j k :=
    expWeight_le_mul hν fun x y z ↦ layerDist_triangle torus_connected hL0 x y z
  have hsymm : ∀ y y', expWeight ν D y y' = expWeight ν D y' y := fun y y' ↦
    NNReal.coe_inj.1 (by rw [coe_expWeight, coe_expWeight, hD, layerDist_comm hL0 y y'])
  have hdiag : ∀ y, expWeight ν D y y ≤ 1 := fun y ↦ le_of_eq (NNReal.coe_inj.1 (by
    rw [coe_expWeight, hD, layerDist_self hL0, mul_zero, Real.exp_zero, NNReal.coe_one]))
  rw [multiscaleLandauProjection_eq_one_sub_normalised hgeom.one_le univ]
  refine le_trans (NNReal.coe_le_coe.2 (l2_blockSchurNorm_sub_le _ _ _ _)) ?_
  push_cast
  refine add_le_add (l2_blockSchurNorm_one_le hdiag _) (le_trans (NNReal.coe_le_coe.2
    (l2_blockSchurNorm_mul_mul_conjTranspose_le
      (q := fun i : CornerIndex L k Ω univ κ ↦ i.1.1) hw hsymm _ _ _)) ?_)
  push_cast
  exact mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) hZ 2) hJ (NNReal.coe_nonneg _)
    (sq_nonneg _)

/-- **rs17 (25.24)–(25.25), second bound, at one geometry, from the bounds of (25.5), (25.17) and
(25.20)**: if `𝒩_σ(A) ≤ N_A`, the colour blocks of `Ĉ⁻¹` are at most `K e^{-ρ D(r(c), r(c'))}` with
`2 σ ≤ ρ`, `𝒩_ν(U) ≤ N_U`, `𝒩_ν(Z) ≤ N_Z`, `𝒩_ν(J) ≤ N_J` and `σ ≤ ν`, then
`𝒩_σ(S⁻¹ 𝔊 S⁻¹) ≤ N_A + N_A y c_I (y N_A) + N_U² (1 + N_Z² N_J)`, `c_I = 2 d K κ_σ`,
`y = max(2 L^d, 4 d) e^{σ R_Q}`. `T` is invertible by `posDef_multiscaleOneFormOperator_one`. -/
theorem blockSchurNorm_scale_inv_mul_constrainedGreen_le_of_bounds [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {a : ℝ} (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hQ : IsCellAverage L k Ω 𝟙 Q' a γ) (hKQ : IsUnit (cornerGreenSq univ L k Ω 𝟙 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 𝟙) *ᵥ l = 0)
    (hT : IsUnit (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙)
      a)) {ϱ : ℝ} (hϱ1 : 1 < ϱ) (hϱL : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {ν σ ρ NA K NU NZ NJ : ℝ} (hσ : 0 < σ) (hσν : σ ≤ ν) (hσρ : 2 * σ ≤ ρ)
    (hσc : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1)) (hK : 0 ≤ K)
    (hA : (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
        (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤ NA)
    (hdec : ∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val *
            (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
            ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val)ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c c' ≤
        K * Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
          (if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
            else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n)))))
    (hU : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
          layerCorner L k Ω x.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)⁻¹) *
          (torusDiffMatrix 𝟙).submatrix id Subtype.val *
          (multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹) : ℝ) ≤ NU)
    (hZ : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
        layerCorner L k Ω x.1.1)
      (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
      ((multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹ *
        (averageOn univ L k Ω (layerCellSumMatrix o L k Ω 𝟙))ᴴ *
        diagonal fun i : CornerIndex L k Ω univ κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) : ℝ) ≤ NZ)
    (hJ : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun i : CornerIndex L k Ω univ κ ↦ i.1.1) (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
      (diagonal (fun i : CornerIndex L k Ω univ κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
        (cornerGreenSq univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹ *
        diagonal (fun i : CornerIndex L k Ω univ κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) : ℝ) ≤ NJ) :
    (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
        ((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω 1 Q'
              (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
            ((levelLineSumMatrix univ o L k Ω
              𝟙).submatrix id Subtype.val) *
            (levelLineSumMatrix univ o L k Ω
              𝟙).submatrix id Subtype.val) *
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ -
        (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
          Matrix.submatrix (torusDiffMatrix
            𝟙)
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ) *
          multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *
          (Matrix.submatrix (torusDiffMatrix
            𝟙)
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ))ᴴ *
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹) *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      NA + NA * (((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (σ * (4 * Fintype.card ι * L + 4))) *
          (2 * Fintype.card ι * K * layerSumConst (Fintype.card ι) L σ) *
        ((((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (σ * (4 * Fintype.card ι * L + 4))) * NA) + NU ^ 2 * (1 + NZ ^ 2 * NJ) := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hD : ∀ y y' : ι → ZMod n, 0 ≤ layerDist 𝕋 (L : ℝ) k Ω y y' := fun _ _ ↦
    layerDist_nonneg hL0 _ _
  have hCinv := blockSchurNorm_le_of_blockNorm_anchor_le hgeom hϱ1 hsep hσ hσρ hσc hK
    (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
      else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
    (fun c ↦ layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c.1.1.1.2) c.2)
    (fun z ↦ card_filter_anchor_eq_le hgeom z) hdec
  have hUσ := (l2_blockSchurNorm_expWeight_mono hD hσν _ _ _).trans hU
  have hRσ := (l2_blockSchurNorm_expWeight_mono hD hσν _ _ _).trans
    (blockSchurNorm_multiscaleLandauProjection_univ_le hgeom o (hσ.le.trans hσν) hZ hJ)
  rw [scale_inv_mul_constrainedGreen_mul_scale_inv_eq hgeom ho ho' ha hγ hQ hKQ hker hT]
  exact blockSchurNorm_scale_inv_mul_constrainedGreen_le o hgeom hϱL hsep hσ.le _ _ _ hA hCinv
    hUσ hRσ

section Uniform

universe u

variable [LinearOrder ι]

variable (ι) in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **rs17 (25.24)–(25.25): the constrained Green operator in the block Schur algebra**, uniformly
in the volume, the depth, the domains and the colour type. For `L ≥ 2` and `a > 0` there are
`γ > 0` ((19.4)) and the constants `c_g, c₀, c_K, λ, λ_K, ϱ₀` of (25.1) such that, under the
hypotheses of `exists_blockSchurNorm_constrainedMinimizer_le` (rates `t`, `τ = t/2`, `σ` with
`2 σ ≤ t_C`), `𝒩_σ(S⁻¹ 𝔊 S⁻¹) ≤ g₀ = a₀ + a₀² y₀² c_I + u₀² r₀` for the constrained Green operator
`𝔊 = (1 - H 𝒬) G - G d₀ R d₀* G` of rs17 (7.9), `G = T⁻¹`, `H = G 𝒬* (𝒬 G 𝒬*)⁻¹`, `R` the Landau
projection, with `a₀ = 2 e^{2 d t} κ_τ / γ`, `y₀ = 2 max(2 L^d, 4 d) e^{ν R_Q}`,
`c_I = 4 d C_J κ_σ`, `C_J = 4 K_d + a`, `u₀ = c_g L κ_ν` and `r₀ = 1 + (c₀ L κ_ν)² c_K κ_ν`
((25.5), (25.7)). **Constants are colour-free** (rs17): they are those of the one-colour instance
at the cell sums (`κ = Unit`), for every nonempty colour type `κ` and every averaging `Q'` with
the kernel of the cell sums: `T` reads `Q'` only through that kernel
(`multiscaleOneFormOperator_eq_of_ker`) and `S⁻¹ 𝔊 S⁻¹` is `X ⊗ₖ 1_κ` with the one-colour `X` (the
Kronecker pairs of `G`, the line sums, the differences and the Landau projection), so its block
Schur norm is that of one colour (`Matrix.blockSchurNorm_eq_of_submatrix_eq_kronecker_one`). -/
theorem exists_blockSchurNorm_constrainedGreen_le [Nonempty ι] {L : ℕ} (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    ∃ γ c_g c₀ c_K lam lamK ϱ₀ : ℝ, 0 < γ ∧ 0 ≤ c_g ∧ 0 ≤ c₀ ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] [Nonempty κ],
    ∀ (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (γ' : ℝ), 0 < γ' →
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) Q' a γ' →
      IsUnit (cornerGreenSq univ L k Ω 1 Q' a) →
      (∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
        averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) →
    ∀ t : ℝ, 0 < t → t ≤ 1 → t ≤ ν / 2 →
      t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
        (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
          a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) →
      t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))) →
      2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) →
    ∀ σ : ℝ, 0 < σ →
      2 * σ ≤ min (t / 2 / 2) (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
        (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
          (2 / γ * Real.exp (2 * Fintype.card ι * t) *
            layerSumConst (Fintype.card ι) L (t / 2))))) →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
    (blockSchurNorm (expWeight σ (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
        ((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω 1 Q'
              (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
            ((levelLineSumMatrix univ o L k Ω
              (1 : LatticeLink (ι → ZMod n) ι →
                  unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
                Subtype.val) *
            (levelLineSumMatrix univ o L k Ω
              (1 : LatticeLink (ι → ZMod n) ι →
                  unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
                Subtype.val) *
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ -
        (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
          Matrix.submatrix (torusDiffMatrix
            (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ) *
          multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *
          (Matrix.submatrix (torusDiffMatrix
            (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ))ᴴ *
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹) *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      2 / γ * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L (t / 2) +
        (2 / γ * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L (t / 2)) ^ 2 *
          (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
          (4 * Fintype.card ι * (4 * oneFormLiftConst (Fintype.card ι) + a) *
            layerSumConst (Fintype.card ι) L σ) +
        (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (1 + (c₀ * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
            (c_K * layerSumConst (Fintype.card ι) L ν)) := by
  obtain ⟨γ, c_g, c_K, lam, lamK, ϱ₀, hγ, hcg, hcK, hlam, hlamK, H⟩ :=
    exists_blockNorm_inv_lineCovariance_le ι hL ha
  have hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * (0 : ℝ) ^ 2 <
      min (2 / (Fintype.card ι : ℝ)) 1 := by
    have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    rw [zero_pow two_ne_zero, mul_zero]
    exact lt_min (by positivity) one_pos
  obtain ⟨c_g', c₀, c_K', lam', lamK', ϱ₂, hcg', hc₀, hcK', hlam', hlamK', -, HL⟩ :=
    exists_blockSchurNorm_landau_le ι Unit (one_le_two.trans hL) one_pos le_rfl hsmall
  obtain ⟨K, ϱ₁, hK, Hcoer⟩ :=
    exists_sum_mul_norm_sq_le_gaugeFixed_one ι Unit (one_le_two.trans hL) ha
  refine ⟨γ, max c_g c_g', c₀, max c_K c_K', min lam lam', min lamK lamK', max ϱ₀ (max ϱ₁ ϱ₂),
    hγ, le_max_of_le_left hcg, hc₀, le_max_of_le_left hcK, lt_min hlam hlam',
    lt_min hlamK hlamK', fun ν ϱ hν hνl hνK hϱ hθ hcount hϱL n _ k Ω o hgeom ho ho' h3 hsep κ _ _ _
      Q' γ' hγ' hQ hKQ hker t ht ht1 htν ht2 ht3 hτ σ hσ hσt hσc ↦ ?_⟩
  obtain rfl : ‹DecidableEq ι› = fun a b ↦ LinearOrder.toDecidableEq a b := Subsingleton.elim _ _
  -- one colour at the cell sums
  have hγU : 0 < cellBound (Fintype.card ι) (1 / 2) a 0 := cellBound_one_pos ha
  have hQU : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have hKU := isUnit_cornerGreenSq_layerCellSumMatrix univ
    (isUnit_multiscaleOperatorOn hgeom ha.le hγU hQU univ)
  -- `T` of `Q'` is `T` of the cell sums, which is `T₀ ⊗ₖ 1_κ`
  have hQa : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have hBa := isUnit_multiscaleOperatorOn hgeom ha.le hγU hQa univ
  rw [multiscaleOneFormOperator_eq_of_ker hgeom hQ.supp hQa.supp univ (fun x _ ↦ mem_univ _)
    (isUnit_multiscaleOperatorOn hgeom ha.le hγ' hQ univ) hKQ hBa
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hBa) hker]
  have hG := exists_kronecker_one_submatrix_inv
    (exists_multiscaleOneFormOperator_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ)
      (κ' := Unit) univ o o a)
  have hs := exists_kronecker_one_submatrix_diagonal (R := ℂ)
    (eβ := Equiv.prodSubtypeFstEquivSubtypeProd (β := κ) (p := fun y : (ι → ZMod n) × ι ↦
      y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))))
    (eβ' := Equiv.prodSubtypeFstEquivSubtypeProd (β := Unit) (p := fun y : (ι → ZMod n) × ι ↦
      y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))))
    (d := fun i ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))
    (d' := fun i ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))
    (w := fun y ↦ (((layerScale L k Ω y.1.1)⁻¹ : ℝ) : ℂ)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hQ1 := exists_levelLineSumMatrix_one_submatrix_kronecker (L := L) (k := k) (Ω := Ω)
    (κ := κ) (κ' := Unit) univ o
  have hH := exists_kronecker_one_submatrix_mul
    (exists_kronecker_one_submatrix_mul hG (exists_kronecker_one_submatrix_conjTranspose hQ1))
    (exists_kronecker_one_submatrix_inv (exists_kronecker_one_submatrix_mul
      (exists_kronecker_one_submatrix_mul hQ1 hG)
      (exists_kronecker_one_submatrix_conjTranspose hQ1)))
  have hHQ := exists_kronecker_one_submatrix_sub (exists_kronecker_one_submatrix_one (R := ℂ)
    (Equiv.prodSubtypeFstEquivSubtypeProd (β := κ) (p := fun y : (ι → ZMod n) × ι ↦
      y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))))
    (Equiv.prodSubtypeFstEquivSubtypeProd (β := Unit) (p := fun y : (ι → ZMod n) × ι ↦
      y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n)))))
    (exists_kronecker_one_submatrix_mul hH hQ1)
  have hD := exists_kronecker_one_submatrix_submatrix (exists_kronecker_one_of_eq
    (torusDiffMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ))
    (torusDiffMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := Unit)))
    (f := Subtype.val) (g := Subtype.val) (f' := Subtype.val) (g' := Subtype.val)
    (f₀ := Subtype.val) (g₀ := Subtype.val)
    (eα₂ := Equiv.prodSubtypeFstEquivSubtypeProd (β := κ) (p := fun y : (ι → ZMod n) × ι ↦
      y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))))
    (eα₂' := Equiv.prodSubtypeFstEquivSubtypeProd (β := Unit) (p := fun y : (ι → ZMod n) × ι ↦
      y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))))
    (eβ₂ := Equiv.prodSubtypeFstEquivSubtypeProd (β := κ)
      (p := (· ∈ (univ : Finset (ι → ZMod n)))))
    (eβ₂' := Equiv.prodSubtypeFstEquivSubtypeProd (β := Unit)
      (p := (· ∈ (univ : Finset (ι → ZMod n)))))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hR := exists_multiscaleLandauProjection_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ)
    (κ' := Unit) univ o 1
  obtain ⟨X, hX, hX'⟩ := exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul hs
    (exists_kronecker_one_submatrix_sub (exists_kronecker_one_submatrix_mul hHQ hG)
      (exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul
        (exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul hG hD) hR)
        (exists_kronecker_one_submatrix_conjTranspose hD)) hG))) hs
  refine le_of_eq_of_le (congrArg (fun x : NNReal ↦ (x : ℝ))
    ((blockSchurNorm_eq_of_submatrix_eq_kronecker_one hX
      (P := fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (Q := fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (p := fun y ↦ layerCorner L k Ω y.1.1) (q := fun y ↦ layerCorner L k Ω y.1.1)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).trans
    (blockSchurNorm_eq_of_submatrix_eq_kronecker_one hX'
      (P := fun i : BondOn (univ : Finset (ι → ZMod n)) Unit ↦ layerCorner L k Ω i.1.1.1)
      (Q := fun i : BondOn (univ : Finset (ι → ZMod n)) Unit ↦ layerCorner L k Ω i.1.1.1)
      (p := fun y ↦ layerCorner L k Ω y.1.1) (q := fun y ↦ layerCorner L k Ω y.1.1)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).symm)) ?_
  clear hX hX' hs hG hQ1 hH hHQ hD hR hQ hKQ hker hQa hBa
  have hϱ0 : ϱ₀ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ1 : ϱ₁ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ2 : ϱ₂ ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hL1 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hϱ1' : 1 < ϱ := by nlinarith
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  set M := ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) with hMdef
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  -- the hypothesis on `t` at the smaller constants
  have ht2' : t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
      (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) +
        a * (2 * M * Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) := by
    refine ht2.trans (div_le_div_of_nonneg_left hγ.le (by positivity) ?_)
    gcongr
    · exact le_max_left _ _
    · exact le_max_left _ _
  obtain ⟨hA, -, -, hdec, -⟩ := H ν ϱ hν (hνl.trans (min_le_left _ _))
    (hνK.trans (min_le_left _ _)) hϱ0 hθ hcount hϱL n k Ω o hgeom ho ho' h3 hsep Unit
    (layerCellSumMatrix o L k Ω 1) _ hγU hQU hKU
    (fun _ ↦ Iff.rfl) t ht ht1 htν ht2' ht3 hτ
  have hCJ : 0 < (4 * oneFormLiftConst (Fintype.card ι) + a) := by
    have := oneFormLiftConst_nonneg (Fintype.card ι)
    linarith
  have hσ2 : σ ≤ t / 2 := by
    have := hσt.trans (min_le_left _ _)
    linarith
  have hσν : σ ≤ ν := by linarith
  have hAσ := (l2_blockSchurNorm_expWeight_mono (fun _ _ ↦ layerDist_nonneg hL0 _ _) hσ2 _ _
    _).trans hA
  obtain ⟨-, hU, hZ, hJ⟩ := HL ν ϱ hν (hνl.trans (min_le_right _ _))
    (hνK.trans (min_le_right _ _)) hϱ2 hθ hcount n k Ω 1 o hgeom ho ho'
    (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy]) hsep univ
    (fun _ _ ↦ mem_univ _)
  have hT := (posDef_multiscaleOneFormOperator_one hgeom ho ho' ha hK
    (Hcoer n k Ω o hgeom ho ho' ϱ hϱ1 hsep) hγU hQU hKU (fun _ ↦ Iff.rfl)).isUnit
  refine (blockSchurNorm_scale_inv_mul_constrainedGreen_le_of_bounds hgeom ho ho' ha.le hγU hQU
    hKU (fun _ ↦ Iff.rfl) hT hϱ1' hϱL hsep hσ hσν hσt hσc (by positivity) hAσ hdec hU hZ
    hJ).trans ?_
  -- the constants
  set a₀ := 2 / γ * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L (t / 2)
  have ha₀ : 0 ≤ a₀ := mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  have hκσ := layerSumConst_nonneg (Fintype.card ι) L σ
  have hy : M * Real.exp (σ * (4 * Fintype.card ι * L + 4)) ≤
      2 * M * Real.exp (ν * (4 * Fintype.card ι * L + 4)) := by
    have he : Real.exp (σ * (4 * Fintype.card ι * L + 4)) ≤
        Real.exp (ν * (4 * Fintype.card ι * L + 4)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hσν (by positivity))
    have h2 : M * Real.exp (ν * (4 * Fintype.card ι * L + 4)) ≤
        2 * M * Real.exp (ν * (4 * Fintype.card ι * L + 4)) := by
      have := mul_nonneg hM (Real.exp_pos (ν * (4 * Fintype.card ι * L + 4))).le
      linarith
    exact (mul_le_mul_of_nonneg_left he hM).trans h2
  have hy0 : 0 ≤ M * Real.exp (σ * (4 * Fintype.card ι * L + 4)) := by positivity
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · calc a₀ * (M * Real.exp (σ * (4 * Fintype.card ι * L + 4))) *
          (2 * Fintype.card ι * (2 * (4 * oneFormLiftConst (Fintype.card ι) + a)) *
            layerSumConst (Fintype.card ι) L σ) *
          (M * Real.exp (σ * (4 * Fintype.card ι * L + 4)) * a₀)
        = a₀ ^ 2 * (M * Real.exp (σ * (4 * Fintype.card ι * L + 4))) ^ 2 *
          (4 * Fintype.card ι * (4 * oneFormLiftConst (Fintype.card ι) + a) *
            layerSumConst (Fintype.card ι) L σ) := by ring
      _ ≤ _ := by gcongr
  · gcongr
    · exact le_max_right _ _
    · exact le_max_right _ _

end Uniform

end LatticeGauge.Multiscale

