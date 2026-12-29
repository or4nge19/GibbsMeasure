/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrection
public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedGreenDecay
public import GibbsMeasure.Model.LatticeGauge.MultiscaleTowerGaugeInvariance
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowLevelBond
public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedGreenElimination

/-!
# The print's `G` at the Hessian of the action, in closed form through `G₀`

T. Bałaban, CMP 99 (1985), 389: `G⁻¹ = Δ_π + D R D* + Q* a Q` below (3.122), p. 420, with `Δ_π`
the Hessian on the gauge complement ((3.119), p. 419), and `G₀ = (Δ + D R D* + Q* a Q)⁻¹`, p. 421,
where the print expands `G = G₀ (I - Δ'_π G₀)⁻¹ = Σₙ G₀ (Δ'_π G₀)ⁿ` ((3.130)). Here, on all links
of the torus at the colour field `Ad W`, with `Δ` the Hessian matrix (`torusHessianMatrix`), `D`
the covariant differences, `G'` and `R` the scalar Green operator and the Landau projection of an
averaging `Q'` of the cells (`multiscaleOperatorOn`, `multiscaleLandauProjection`), a bond
constraint `Qb` with weight `Wb`, `T = Δ + D R Dᴴ + Qbᴴ Wb Qb` and `P = D G' R`:

* `conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one`: `(D* D + Q'* W Q') G' = 1` on a
  union of cells: the Landau data of the multiscale averaging (`Matrix.pullbackGaugeForm_mul_eq`);
* `gaugeComplementHessian_eq_pullback`: `Δ_π = Πᴴ Δ Π`, `Π = 1 - D G' R Dᴴ`;
* `posDef_gaugeComplementHessian_add` (REDUCTION): `Δ_π + D R Dᴴ + Qbᴴ Wb Qb` is positive definite
  with `T`;
* `inv_gaugeComplementHessian_add_eq` (REDUCTION): its inverse is
  `T⁻¹ - (P - T⁻¹ (Δ P)) N₀ (Pᴴ - (Δ P)ᴴ T⁻¹) + P Pᴴ` for some and every `N₀` with
  `(R - Θ₀) N₀ = R`, `Θ₀ = Pᴴ (Δ P) - (Δ P)ᴴ T⁻¹ (Δ P)`: a closed form of the print's `G` through
  `G₀ = T⁻¹`, with no series and no smallness of `Δ'_π`;
* `inv_mul_inv_gaugeComplementHessian_add_mul_conjTranspose_eq` (REDUCTION): the coarse form
  `(Qb G Qbᴴ)⁻¹ = (Qb T⁻¹ Qbᴴ)⁻¹ + H₀ᴴ (Δ P) N (Δ P)ᴴ H₀`, `H₀ = constrainedMinimizer T⁻¹ Qb`;
* `submatrix_bondOn_univ_mulVec_submatrix_mulVec`,
  `exists_mulVec_torusDiffMatrix_univ_eq_zero_of_gaugeAverage_of_plaquette`: (3.115) on `N(Q')`,
  p. 418, at the print's averages under the plaquette bound `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²` of a
  separated geometry, on all links of the torus
  (`exists_mulVec_torusDiffMatrix_eq_zero_of_gaugeAverage_eq_zero_of_plaquette` at `S = univ`):
  the premise `hQD` of the three at the print's averages.

THE PREMISES, said first. `T` positive definite: at the print's averages and small plaquettes,
`exists_gaugeComplementHessian_premises_of_plaquette` (`MultiscaleGaugeComplementInverseWitness`,
together with `hB`, `hK`, `hQD`). `Qb T⁻¹ Qbᴴ` invertible: at the print's averages and small
plaquettes, `exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette`
(`MultiscaleGaugeComplementCurved`), which also states the three conclusions below with every
premise discharged (`exists_pullbackGauge_coarse_eq_of_plaquette`).
`G'` invertible: `isUnit_multiscaleOperatorOn` for an averaging of the
cells. `Q' G'² Q'*` invertible: for the kernels of a uniformly averaging frame at small plaquettes,
`IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq`. `Q'` reads each cell only on its
sites: `cellKernelMatrix_apply_ne_zero` for a cell matrix of kernels. `hQD`: at the print's
averages, under the plaquette bound of a layered background, for small `ε₁` and separated layers,
`exists_mulVec_torusDiffMatrix_univ_eq_zero_of_gaugeAverage_of_plaquette`. The
joint witness of the matrix layer is `Matrix.PosDef.inv_pullbackGaugeForm_eq_of_landau_witness`
(`R ≠ 1`, a nonzero Ward defect, `Θ₀ ≠ 0`); the joint witness at a curved background of the torus
is `gaugeComplementHessian_premises_witness`.

AGAINST THE PRINT, FIRST: the print's operators are on a domain with Dirichlet conditions
(p. 417); here all links of the torus. The print's route to its estimates of `G` is the series
(3.130); here the exact closed form.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.115)–(3.130), pp. 418–421.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

section Scalar

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The scalar Green operator inverts `D* D + Q'* W Q'`** (T. Bałaban, CMP 99 (1985), 389,
(3.21)–(3.25), p. 394): on a union `S` of cells, for an averaging `Q'` reading each cell only on
its sites and `G' = (Ω₀ (Δ_U + Q'* a Q') Ω₀)⁻¹` invertible, `(D* D + Q'* W Q') G' = 1`, `D` the
covariant differences read on the fields of `S` and `W` the weights of the corners
(`multiscaleOperatorOn_eq_add`, `laplacianOn_eq_conjTranspose_mul`). -/
theorem conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one
    (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q a)) :
    (((torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *
        (torusDiffMatrix U).submatrix id Subtype.val +
      (averageOn S L k Ω Q)ᴴ * cornerWeight S L k Ω a * averageOn S L k Ω Q) *
        (multiscaleOperatorOn S L k Ω U Q a)⁻¹ = 1 := by
  rw [← laplacianOn_eq_conjTranspose_mul, ← multiscaleOperatorOn_eq_add hgeom hsupp S hS]
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB)

omit [DecidableEq κ] in
/-- **On the torus the `1`-forms of `univ` are all links**: a matrix `Q` read on the `1`-forms of
`univ` (`BondOn univ κ`), applied to a matrix `M` read from them, is `Q M` on all links. -/
theorem submatrix_bondOn_univ_mulVec_submatrix_mulVec {ρ σ σ' : Type*} [Fintype σ]
    (Q : Matrix ρ (((ι → ZMod n) × ι) × κ) ℂ) (M : Matrix (((ι → ZMod n) × ι) × κ) σ' ℂ)
    (e : σ → σ') (v : σ → ℂ) :
    Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *ᵥ
        (M.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) e *ᵥ v) =
      Q *ᵥ (M.submatrix id e *ᵥ v) := by
  rw [submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective]
  have h : M.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) e *ᵥ v =
      fun i ↦ (M.submatrix id e *ᵥ v) i.1 := by
    funext i
    simp only [mulVec, dotProduct, submatrix_apply, id]
  rw [h, extend_val_bondOn_univ]

end Scalar

section Hessian

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n] (L k : ℕ)
  (Ω : ℕ → Finset (ι → ZMod n)) (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
  (htr : ∀ x y, τ (x * y) = τ (y * x))

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

variable (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)
  (W : LatticeLink (ι → ZMod n) ι → unitary A)
  (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

/-- The covariant differences at `Ad W` read on the fields of the torus. -/
local notation "𝔇" W =>
  Matrix.submatrix (torusDiffMatrix (𝒰 W)) id (Subtype.val :
    {x : (ι → ZMod n) × κ // Prod.fst x ∈ (univ : Finset (ι → ZMod n))} → (ι → ZMod n) × κ)

/-- The Landau projection of `Q'` at `Ad W` on the torus. -/
local notation "ℛ" W => multiscaleLandauProjection univ L k Ω (𝒰 W) Q' a

/-- The scalar Green operator `G'` of `Q'` at `Ad W` on the torus. -/
local notation "𝒢" W => (multiscaleOperatorOn univ L k Ω (𝒰 W) Q' a)⁻¹

/-- The Hessian matrix at the real part of `τ` and the background `W`. -/
local notation "ℋ" W => torusHessianMatrix b τᵣ W

/-- The gauge directions `D G' R` of the range of the Landau projection. -/
local notation "𝒫" W => (𝔇 W) * (𝒢 W) * (ℛ W)

/-- **`Δ_π` is the Landau pullback of the Hessian** (T. Bałaban, CMP 99 (1985), 389, (3.119),
p. 419: `⟨A, Δ_π A⟩ = ⟨A - D G' R D* A, Δ (A - D G' R D* A)⟩`; here all links of the torus):
`gaugeComplementHessian = (1 - D G' R Dᴴ)ᴴ H (1 - D G' R Dᴴ)`, the form `Πᴴ F Π` of the Landau
pullback `Π = 1 - D g R Dᴴ` (`Matrix.pullbackGaugeForm_mul_eq`) at `F = H`, `g = G'`. -/
theorem gaugeComplementHessian_eq_pullback :
    gaugeComplementHessian L k Ω b τ htr hb W Q' a =
      (1 - (𝔇 W) * (𝒢 W) * (ℛ W) * (𝔇 W)ᴴ)ᴴ * torusHessianMatrix b τᵣ W *
        (1 - (𝔇 W) * (𝒢 W) * (ℛ W) * (𝔇 W)ᴴ) := by
  unfold gaugeComplementHessian multiscaleLandauGauge
  simp only [Matrix.mul_assoc]

/-- REDUCTION, THE PREMISES NAMED FIRST: `hT`, the form `Δ + D R Dᴴ + Qbᴴ Wb Qb` positive definite;
`hQD`, the bond constraint `Qb` vanishes on the gauge directions `D λ`, `λ ∈ N(Q')` (the kernel
form of (3.115), p. 418, of T. Bałaban, CMP 99 (1985), 389); `hK` and `hB`, `Q' G'² Q'*` and `G'`
invertible; `Q'` reads each cell only on its sites. THE PRINT'S SETTING, AGAINST IT FIRST: the
print's operators are on a domain `Ω₀` with Dirichlet conditions (p. 417), here all links of the
torus; `Δ` is the Hessian matrix at `Ad W` (`torusHessianMatrix` at the real part of `τ`); `Qb` and
`Wb` are binders (the print's `Q` of (3.15) and its weights `a`).

**The print's `G⁻¹` is positive definite with `Δ_a`** (`G⁻¹ = Δ_π + D R D* + Q* a Q` below (3.122),
p. 420; `Δ_a = Δ + D R D* + Q* a Q`, (3.111), p. 417): `Δ_π + D R Dᴴ + Qbᴴ Wb Qb` is positive
definite, `Δ_π = gaugeComplementHessian`. It is `Matrix.PosDef.pullbackGaugeForm_of_landau` at the
Landau data of `Q'` (`g = G'`, `gaugeComplementHessian_eq_pullback`). -/
theorem posDef_gaugeComplementHessian_add {ρ : Type*} [Fintype ρ]
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ c y, Q' c y ≠ 0 → layerCorner L k Ω y.1 = c.1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω (𝒰 W) Q' a))
    (hK : IsUnit (cornerGreenSq univ L k Ω (𝒰 W) Q' a))
    {Qb : Matrix ρ (((ι → ZMod n) × ι) × κ) ℂ} {Wb : Matrix ρ ρ ℂ}
    (hQD : ∀ v, averageOn univ L k Ω Q' *ᵥ v = 0 → Qb *ᵥ ((𝔇 W) *ᵥ v) = 0)
    (hT : ((ℋ W) + (𝔇 W) * (ℛ W) * (𝔇 W)ᴴ + Qbᴴ * Wb * Qb).PosDef) :
    (gaugeComplementHessian L k Ω b τ htr hb W Q' a + (𝔇 W) * (ℛ W) * (𝔇 W)ᴴ +
      Qbᴴ * Wb * Qb).PosDef := by
  have hP := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ (𝒰 W)
    Q' a
  rw [gaugeComplementHessian_eq_pullback]
  exact Matrix.PosDef.pullbackGaugeForm_of_landau
    (conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one hgeom hsupp univ
      (fun _ _ ↦ mem_univ _) hB)
    (averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ (𝒰 W) Q' a hK)
    hP.isIdempotentElem.eq hP.isSelfAdjoint hQD hT

/-- REDUCTION, THE PREMISES NAMED FIRST: those of `posDef_gaugeComplementHessian_add` (`hT`: the
form `T = Δ + D R Dᴴ + Qbᴴ Wb Qb` positive definite; `hQD`: the kernel form of (3.115), p. 418, of
T. Bałaban, CMP 99 (1985), 389; `hK`, `hB`: `Q' G'² Q'*` and `G'` invertible; `Q'` reads each cell
only on its sites). THE PRINT'S SETTING, AGAINST IT FIRST: the print's operators are on a domain
`Ω₀` with Dirichlet conditions (p. 417), here all links of the torus; `Δ` is the Hessian matrix at
`Ad W`; `Qb` and `Wb` are binders (the print's `Q` of (3.15) and its weights `a`).

**The print's `G` in closed form through `G₀`** (p. 421: `G₀ = (Δ + D R D* + Q* a Q)⁻¹` and
`G = G₀ (I - Δ'_π G₀)⁻¹ = Σₙ G₀ (Δ'_π G₀)ⁿ`, (3.130), with `G⁻¹ = Δ_π + D R D* + Q* a Q` below
(3.122), p. 420): with `P = D G' R` and `Θ₀ = Pᴴ (Δ P) - (Δ P)ᴴ T⁻¹ (Δ P)`, some `N₀` has
`(R - Θ₀) N₀ = R`, and for every such `N₀`
`(Δ_π + D R Dᴴ + Qbᴴ Wb Qb)⁻¹ = T⁻¹ - (P - T⁻¹ (Δ P)) N₀ (Pᴴ - (Δ P)ᴴ T⁻¹) + P Pᴴ`, `T⁻¹ = G₀`.
No series and no smallness of `Δ'_π` are used. It is
`Matrix.PosDef.inv_pullbackGaugeForm_eq_of_landau` at the Landau data of `Q'` (`g = G'`). -/
theorem inv_gaugeComplementHessian_add_eq {ρ : Type*} [Fintype ρ]
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ c y, Q' c y ≠ 0 → layerCorner L k Ω y.1 = c.1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω (𝒰 W) Q' a))
    (hK : IsUnit (cornerGreenSq univ L k Ω (𝒰 W) Q' a))
    {Qb : Matrix ρ (((ι → ZMod n) × ι) × κ) ℂ} {Wb : Matrix ρ ρ ℂ}
    (hQD : ∀ v, averageOn univ L k Ω Q' *ᵥ v = 0 → Qb *ᵥ ((𝔇 W) *ᵥ v) = 0)
    {T : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (hTF : T = (ℋ W) + (𝔇 W) * (ℛ W) * (𝔇 W)ᴴ + Qbᴴ * Wb * Qb) (hT : T.PosDef) :
    (∃ N : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
        {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ,
      ((ℛ W) - ((𝒫 W)ᴴ * ((ℋ W) * (𝒫 W)) - ((ℋ W) * (𝒫 W))ᴴ * T⁻¹ * ((ℋ W) * (𝒫 W)))) * N =
        (ℛ W)) ∧
    ∀ N : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
        {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ,
      ((ℛ W) - ((𝒫 W)ᴴ * ((ℋ W) * (𝒫 W)) - ((ℋ W) * (𝒫 W))ᴴ * T⁻¹ * ((ℋ W) * (𝒫 W)))) * N =
          (ℛ W) →
        (gaugeComplementHessian L k Ω b τ htr hb W Q' a + (𝔇 W) * (ℛ W) * (𝔇 W)ᴴ +
            Qbᴴ * Wb * Qb)⁻¹ =
          T⁻¹ - ((𝒫 W) - T⁻¹ * ((ℋ W) * (𝒫 W))) * N * ((𝒫 W)ᴴ - ((ℋ W) * (𝒫 W))ᴴ * T⁻¹) +
            (𝒫 W) * (𝒫 W)ᴴ := by
  have hP := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ (𝒰 W)
    Q' a
  rw [gaugeComplementHessian_eq_pullback]
  exact Matrix.PosDef.inv_pullbackGaugeForm_eq_of_landau
    (conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one hgeom hsupp univ
      (fun _ _ ↦ mem_univ _) hB)
    (averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ (𝒰 W) Q' a hK)
    hP.isIdempotentElem.eq hP.isSelfAdjoint hQD hTF hT

/-- REDUCTION, THE PREMISES NAMED FIRST: those of `inv_gaugeComplementHessian_add_eq` and `hS`,
`Qb T⁻¹ Qbᴴ` invertible. THE PRINT'S SETTING, AGAINST IT FIRST: as in
`inv_gaugeComplementHessian_add_eq` (all links of the torus in the place of a domain with
Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; `Qb`, `Wb` binders).

**The print's coarse form `(Q G Q*)⁻¹` through `G₀`** (`H B = G Q* (Q G Q*)⁻¹ B`, (3.126), p. 420,
with `G⁻¹ = Δ_π + D R D* + Q* a Q` below (3.122); `G₀ = (Δ + D R D* + Q* a Q)⁻¹`, p. 421): with
`P = D G' R`, `H₀ = constrainedMinimizer T⁻¹ Qb` (the print's `H` at `G₀`), `K = (1 - H₀ Qb) T⁻¹`
and `Θ = Pᴴ (Δ P) - (Δ P)ᴴ K (Δ P)`, some `N` has `(R - Θ) N = R`, and for every such `N`
`(Qb G Qbᴴ)⁻¹ = (Qb T⁻¹ Qbᴴ)⁻¹ + H₀ᴴ (Δ P) N (Δ P)ᴴ H₀`, `G` the inverse of
`Δ_π + D R Dᴴ + Qbᴴ Wb Qb`. It is
`Matrix.PosDef.inv_mul_inv_pullbackGaugeForm_mul_conjTranspose_eq_of_landau` at the Landau data
of `Q'` (`g = G'`). -/
theorem inv_mul_inv_gaugeComplementHessian_add_mul_conjTranspose_eq {ρ : Type*} [Fintype ρ]
    [DecidableEq ρ] (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ c y, Q' c y ≠ 0 → layerCorner L k Ω y.1 = c.1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω (𝒰 W) Q' a))
    (hK : IsUnit (cornerGreenSq univ L k Ω (𝒰 W) Q' a))
    {Qb : Matrix ρ (((ι → ZMod n) × ι) × κ) ℂ} {Wb : Matrix ρ ρ ℂ}
    (hQD : ∀ v, averageOn univ L k Ω Q' *ᵥ v = 0 → Qb *ᵥ ((𝔇 W) *ᵥ v) = 0)
    {T : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (hTF : T = (ℋ W) + (𝔇 W) * (ℛ W) * (𝔇 W)ᴴ + Qbᴴ * Wb * Qb) (hT : T.PosDef)
    (hS : IsUnit (Qb * T⁻¹ * Qbᴴ).det) :
    (∃ N : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
        {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ,
      ((ℛ W) - ((𝒫 W)ᴴ * ((ℋ W) * (𝒫 W)) - ((ℋ W) * (𝒫 W))ᴴ *
        ((1 - Matrix.constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) * ((ℋ W) * (𝒫 W)))) * N = (ℛ W)) ∧
    ∀ N : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
        {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ,
      ((ℛ W) - ((𝒫 W)ᴴ * ((ℋ W) * (𝒫 W)) - ((ℋ W) * (𝒫 W))ᴴ *
        ((1 - Matrix.constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) * ((ℋ W) * (𝒫 W)))) * N = (ℛ W) →
        (Qb * (gaugeComplementHessian L k Ω b τ htr hb W Q' a + (𝔇 W) * (ℛ W) * (𝔇 W)ᴴ +
            Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ =
          (Qb * T⁻¹ * Qbᴴ)⁻¹ + (Matrix.constrainedMinimizer T⁻¹ Qb)ᴴ * ((ℋ W) * (𝒫 W)) * N *
            ((ℋ W) * (𝒫 W))ᴴ * Matrix.constrainedMinimizer T⁻¹ Qb := by
  have hP := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ (𝒰 W)
    Q' a
  rw [gaugeComplementHessian_eq_pullback]
  exact Matrix.PosDef.inv_mul_inv_pullbackGaugeForm_mul_conjTranspose_eq_of_landau
    (conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one hgeom hsupp univ
      (fun _ _ ↦ mem_univ _) hB)
    (averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ (𝒰 W) Q' a hK)
    hP.isIdempotentElem.eq hP.isSelfAdjoint hQD hTF hT hS

end Hessian

section Tower

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Type*} [CStarAlgebra A] {κ : Type*}
  [Fintype κ] [DecidableEq κ]

open scoped Real

/-- Said first: as `exists_mulVec_torusDiffMatrix_eq_zero_of_gaugeAverage_eq_zero_of_plaquette`
(the print's averages read as the carrier's tower averages with the contour family; the kernel
consequence of (3.115) of T. Bałaban, CMP 99 (1985), 389, p. 418, not the identity; the plaquette
bound `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²` of a separated geometry in the place of (3.35)), here with all
links of the torus in the place of a domain with Dirichlet conditions (p. 417).

**CMP 99 (3.115) on `N(Q')` on the torus, on all links, under the plaquette bound**: under the
hypotheses of `exists_mulVec_torusDiffMatrix_eq_zero_of_gaugeAverage_eq_zero_of_plaquette` at
`S = univ`, `Q D v = 0` for every gauge function `v` on the torus whose cell averages vanish, `D`
the covariant differences at `Ad U` on all links read on the fields of the torus: the premise
`hQD` of `posDef_gaugeComplementHessian_add` at the print's averages. The `1`-forms of `univ` are
all links (`submatrix_bondOn_univ_mulVec_submatrix_mulVec`). -/
theorem exists_mulVec_torusDiffMatrix_univ_eq_zero_of_gaugeAverage_of_plaquette
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ}, k ≤ K →
    IsMultiscaleGeometry L k Ω →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    ∀ {ε₀ : ℝ}, (L : ℝ) ^ 2 * ε₁ ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, Fintype.card ι + 1 ≤ s →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ →
    ∀ {Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ},
    Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ))) →
    ∀ v : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ,
    averageOn univ L k Ω (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
      contourFamily k Ω U c z (selfAdjoint.adjointColour b τ hτ hb))) *ᵥ v = 0 →
    Q *ᵥ ((torusDiffMatrix (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))).submatrix id
      Subtype.val *ᵥ v) = 0 := by
  obtain ⟨r, hr, H⟩ :=
    exists_mulVec_torusDiffMatrix_eq_zero_of_gaugeAverage_eq_zero_of_plaquette (ι := ι)
      (A := A) (κ := κ) hL b hτ hb
  refine ⟨r, hr, fun N K _ hN k Ω ϱ hkK hgeom hsep U ε₁ hε₁ hU ε₀ hε hC hεr s hs hϱ Q hQ v
    hv ↦ ?_⟩
  have h := H N K hN hkK hgeom hsep U hε₁ hU hε hC hεr hs hϱ (fun _ _ ↦ mem_univ _) hQ v hv
  rwa [submatrix_bondOn_univ_mulVec_submatrix_mulVec] at h

end Tower

end LatticeGauge.Multiscale

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Multiscale.conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one

/-- info:
'LatticeGauge.Multiscale.submatrix_bondOn_univ_mulVec_submatrix_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.submatrix_bondOn_univ_mulVec_submatrix_mulVec

/-- info:
'LatticeGauge.Multiscale.gaugeComplementHessian_eq_pullback'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.gaugeComplementHessian_eq_pullback

/-- info:
'LatticeGauge.Multiscale.posDef_gaugeComplementHessian_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.posDef_gaugeComplementHessian_add

/-- info:
'LatticeGauge.Multiscale.inv_gaugeComplementHessian_add_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.inv_gaugeComplementHessian_add_eq

/-- info:
'LatticeGauge.Multiscale.inv_mul_inv_gaugeComplementHessian_add_mul_conjTranspose_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.inv_mul_inv_gaugeComplementHessian_add_mul_conjTranspose_eq

/-- info:
'LatticeGauge.Multiscale.exists_mulVec_torusDiffMatrix_univ_eq_zero_of_gaugeAverage_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_mulVec_torusDiffMatrix_univ_eq_zero_of_gaugeAverage_of_plaquette
