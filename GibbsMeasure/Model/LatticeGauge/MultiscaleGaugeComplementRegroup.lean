/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementRows
public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedGreenEliminationRegroup

/-!
# The print's `G` on a source, through `G₀`, with `D G' R` acting last

T. Bałaban, CMP 99 (1985), 389, p. 421: `G₀ = (Δ + D R D* + Q* a Q)⁻¹`, and the print's `G` with
`G⁻¹ = Δ_π + D R D* + Q* a Q` (below (3.122), p. 420). On all links of the torus at the colour
field `Ad W`, with `P = D G' R`, `𝒲 = Δ P` and `Θ₀ = Pᴴ 𝒲 - 𝒲ᴴ G₀ 𝒲`,
`inv_gaugeComplementHessian_add_eq` writes `G` through `G₀` and a right inverse `N₀` of `R - Θ₀`
on the corner of the Landau projection `R`. Here `N₀` is two-sided, and `G f` is written so that
`P` and `G₀` act only on fields built from `w = G₀ f` by `𝒲`, `𝒲ᴴ`, `R Dᴴ G₀` and `N₀`:
with `r = 𝒲 (R Dᴴ w)`,
`G f = w - P N₀ R Dᴴ G₀ r + G₀ (r + 𝒲 N₀ R Dᴴ G₀ r) + P 𝒲ᴴ w`.
At a derivative source `f = ∇_U* J` this is the form in which the second entry of (3.43) (p. 398)
for `G` is read term by term: `w` is the derivative-source value of `G₀`, and `P` meets only the
fields `N₀ R Dᴴ G₀ r` and `𝒲ᴴ w`.

* `inv_gaugeComplementHessian_add_mulVec_eq` (REDUCTION to the premises of
  `inv_gaugeComplementHessian_add_eq`): the two-sided `N₀` exists, and the identity holds for
  every two-sided `N₀`;
* `exists_inv_gaugeComplementHessian_add_mulVec_eq_of_plaquette`: every premise discharged, for a
  uniformly averaging frame and rows in `IsLevelBondRows` at small plaquettes (the regime of
  `IsUniformAveragingFrame.exists_gaugeComplementHessian_premises_of_rows`); the carrier's
  averages are an instance (the `example` after it);
* `inv_gaugeComplementHessian_add_mulVec_eq_curved_witness`: that regime and the identity at a
  curved background, at the carrier's averages;
* `norm_smul_euclideanField_sub_le_of_eq_sub_add_add`,
  `exists_norm_smul_inv_gaugeComplementHessian_add_mulVec_sub_le_of_plaquette`: in that regime the
  transported cut differences of `G f` are at most the sum of those of the four terms.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions and
the background free outside `Ω₀` (pp. 396, 417), here all links of the torus; the hypothesis on the
background is a bound on every plaquette, in the place of (3.35); `L ≥ 3` where stated (the print:
`L > 1`). The averages: `Q′` is the cell kernel of a uniformly averaging frame and `Qb` any rows in
`IsLevelBondRows` at that kernel. The carrier's averages at the contour family of all axial
orderings (`contourFamily`) are an instance: `Qb` the tower block-sum average, a READING of `Q_j(U)`
of (3.15), and `Q′` the cell kernel of `gaugeAverageKernel`, in the place of the single contour of
(3.18)–(3.19); neither is identified with the print's. Throughout, `G` and `G₀` are the print's
formulas (pp. 420–421) at these averages, and `𝒲`, `Θ₀` are built from them; nothing here is
claimed for the print's averages. The print reads `G` through the series
(3.130); the identity here is exact, and no smallness of `Θ₀` is used.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

omit [DecidableEq κ] in
/-- **A transported cut difference splits over the four terms**: for a linear map `S` of the colour
space, scalars `z, z'` and points `e, e'`, if `u = w - v₁ + v₂ + v₃` then
`‖S (z' u(e')) - z u(e)‖` is at most the sum of the same differences of `w`, `v₁`, `v₂`, `v₃`
(`euclideanField` is linear and `S` is additive). -/
theorem norm_smul_euclideanField_sub_le_of_eq_sub_add_add {X : Type*}
    (S : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (z z' : ℂ) (e e' : X)
    {u w v₁ v₂ v₃ : X × κ → ℂ} (hu : u = w - v₁ + v₂ + v₃) :
    ‖S (z' • euclideanField u e') - z • euclideanField u e‖ ≤
      ‖S (z' • euclideanField w e') - z • euclideanField w e‖ +
      ‖S (z' • euclideanField v₁ e') - z • euclideanField v₁ e‖ +
      ‖S (z' • euclideanField v₂ e') - z • euclideanField v₂ e‖ +
      ‖S (z' • euclideanField v₃ e') - z • euclideanField v₃ e‖ := by
  subst hu
  have e1 : ∀ y, euclideanField (w - v₁ + v₂ + v₃) y =
      euclideanField w y - euclideanField v₁ y + euclideanField v₂ y + euclideanField v₃ y := by
    intro y
    ext i
    simp [euclideanField]
  rw [e1, e1]
  have key : S (z' • (euclideanField w e' - euclideanField v₁ e' + euclideanField v₂ e' +
      euclideanField v₃ e')) - z • (euclideanField w e - euclideanField v₁ e + euclideanField v₂ e +
      euclideanField v₃ e) =
      (S (z' • euclideanField w e') - z • euclideanField w e) -
        (S (z' • euclideanField v₁ e') - z • euclideanField v₁ e) +
        (S (z' • euclideanField v₂ e') - z • euclideanField v₂ e) +
        (S (z' • euclideanField v₃ e') - z • euclideanField v₃ e) := by
    simp only [smul_add, smul_sub, map_add, map_sub]
    abel
  rw [key]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)

section Hessian

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {n : ℕ} [NeZero n]
  (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (b : Module.Basis κ ℝ (selfAdjoint A))
  (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))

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

/-- REDUCTION, THE PREMISES NAMED FIRST: those of `inv_gaugeComplementHessian_add_eq` (`hT`: the
form `T = Δ + D R Dᴴ + Qbᴴ Wb Qb` positive definite; `hQD`: the kernel form of (3.115), p. 418, of
T. Bałaban, CMP 99 (1985), 389; `hK`, `hB`: `Q' G'² Q'*` and `G'` invertible; `Q'` reads each cell
only on its sites); they hold together at a curved background by
`gaugeComplementHessian_premises_curved_witness`. THE PRINT'S SETTING, AGAINST IT FIRST: the print's
operators are on a domain `Ω₀` with Dirichlet conditions (p. 417), here all links of the torus;
`Δ` is the Hessian matrix at `Ad W`; `Qb` and `Wb` are binders (the print's `Q` of (3.15) and its
weights `a`).

**The print's `G` applied to a source, through `G₀`, with `P` acting after `𝒲` or `𝒲ᴴ` only**
(`G⁻¹ = Δ_π + D R D* + Q* a Q` below (3.122), p. 420; `G₀ = T⁻¹`, p. 421): with `P = D G' R`,
`𝒲 = Δ P` and `Θ₀ = Pᴴ 𝒲 - 𝒲ᴴ T⁻¹ 𝒲`, some `N₀` has `(R - Θ₀) N₀ = R` and `N₀ (R - Θ₀) = R`;
for every such `N₀`, source `f`, `w = T⁻¹ f` and `r = 𝒲 (R Dᴴ w)`,
`(Δ_π + D R Dᴴ + Qbᴴ Wb Qb)⁻¹ f =
w - P (N₀ (R Dᴴ (T⁻¹ r))) + T⁻¹ (r + 𝒲 (N₀ (R Dᴴ (T⁻¹ r)))) + P (𝒲ᴴ w)`. No series and no
smallness of `Θ₀` are used. It is `Matrix.PosDef.inv_pullbackGaugeForm_mulVec_eq_of_landau` at the
Landau data of `Q'` (`g = G'`, `gaugeComplementHessian_eq_pullback`). -/
theorem inv_gaugeComplementHessian_add_mulVec_eq {ρ : Type*} [Fintype ρ]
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
        (ℛ W) ∧
      N * ((ℛ W) - ((𝒫 W)ᴴ * ((ℋ W) * (𝒫 W)) - ((ℋ W) * (𝒫 W))ᴴ * T⁻¹ * ((ℋ W) * (𝒫 W)))) =
        (ℛ W)) ∧
    ∀ N : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
        {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ,
      ((ℛ W) - ((𝒫 W)ᴴ * ((ℋ W) * (𝒫 W)) - ((ℋ W) * (𝒫 W))ᴴ * T⁻¹ * ((ℋ W) * (𝒫 W)))) * N =
          (ℛ W) →
      N * ((ℛ W) - ((𝒫 W)ᴴ * ((ℋ W) * (𝒫 W)) - ((ℋ W) * (𝒫 W))ᴴ * T⁻¹ * ((ℋ W) * (𝒫 W)))) =
          (ℛ W) →
      ∀ f w r : ((ι → ZMod n) × ι) × κ → ℂ, w = T⁻¹ *ᵥ f →
        r = ((ℋ W) * (𝒫 W)) *ᵥ (((ℛ W) * (𝔇 W)ᴴ) *ᵥ w) →
        (gaugeComplementHessian L k Ω b τ htr hb W Q' a + (𝔇 W) * (ℛ W) * (𝔇 W)ᴴ +
            Qbᴴ * Wb * Qb)⁻¹ *ᵥ f =
          w - (𝒫 W) *ᵥ (N *ᵥ (((ℛ W) * (𝔇 W)ᴴ) *ᵥ (T⁻¹ *ᵥ r))) +
            T⁻¹ *ᵥ (r + ((ℋ W) * (𝒫 W)) *ᵥ (N *ᵥ (((ℛ W) * (𝔇 W)ᴴ) *ᵥ (T⁻¹ *ᵥ r)))) +
            (𝒫 W) *ᵥ (((ℋ W) * (𝒫 W))ᴴ *ᵥ w) := by
  have hP := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ (𝒰 W)
    Q' a
  rw [gaugeComplementHessian_eq_pullback]
  exact Matrix.PosDef.inv_pullbackGaugeForm_mulVec_eq_of_landau
    (conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one hgeom hsupp univ
      (fun _ _ ↦ mem_univ _) hB)
    (averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ (𝒰 W) Q' a hK)
    hP.isIdempotentElem.eq hP.isSelfAdjoint hQD hTF hT

end Hessian

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The print's `G` on a source, through `G₀`, for a uniformly averaging frame and rows in the
class**: in the regime of `IsUniformAveragingFrame.exists_gaugeComplementHessian_premises_of_rows`
(the constants after the frame and the radius `R`), with `Qb`, `Wb`, `Q'` the kernel of the frame,
`D`, `Rℓ`, `P = D G' Rℓ`, `T = Δ + D Rℓ Dᴴ + Qbᴴ Wb Qb`, `𝒲 = Δ P` and `Θ₀ = Pᴴ 𝒲 - 𝒲ᴴ T⁻¹ 𝒲`:
some `N₀` has `(Rℓ - Θ₀) N₀ = Rℓ` and `N₀ (Rℓ - Θ₀) = Rℓ`, and for every such `N₀`, source `f`,
`w = T⁻¹ f` and `r = 𝒲 (Rℓ Dᴴ w)`,
`G f = w - P (N₀ (Rℓ Dᴴ (T⁻¹ r))) + T⁻¹ (r + 𝒲 (N₀ (Rℓ Dᴴ (T⁻¹ r)))) + P (𝒲ᴴ w)`,
`G⁻¹ = Δ_π + D Rℓ Dᴴ + Qbᴴ Wb Qb` (T. Bałaban, CMP 99 (1985), 389, pp. 420–421):
`inv_gaugeComplementHessian_add_mulVec_eq` with the premises of the class form. -/
theorem exists_inv_gaugeComplementHessian_add_mulVec_eq_of_plaquette [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) (R : ℕ) :
    ∃ ϱ₀ ε₀ q₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₀ ∧ 0 < q₀ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (q KQ : ℝ), |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      (∃ N₀ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ *
          (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ ∧
        N₀ * (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) = Rℓ) ∧
      ∀ N₀ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ →
        N₀ * (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) = Rℓ →
        ∀ f w r : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, w = T⁻¹ *ᵥ f →
          r = (torusHessianMatrix b τᵣ W * P) *ᵥ ((Rℓ * Dᴴ) *ᵥ w) →
          (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
              Qbᴴ * Wb * Qb)⁻¹ *ᵥ f =
            w - P *ᵥ (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r))) +
              T⁻¹ *ᵥ (r + (torusHessianMatrix b τᵣ W * P) *ᵥ
                (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r)))) +
              P *ᵥ ((torusHessianMatrix b τᵣ W * P)ᴴ *ᵥ w) := by
  obtain ⟨ϱ₀, ε₀, q₀, ν₀, hε₀, hq₀, H⟩ :=
    hΦ.exists_gaugeComplementHessian_premises_of_rows b τ htr hb hL ha hγ hε₁ hC₀ R
  refine ⟨ϱ₀, ε₀, q₀, ν₀, hε₀, hq₀, fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep o ho ho' F hF W hW q KQ hq
    Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT ↦ ?_⟩
  obtain ⟨hB, hK, hQD, HT⟩ := H N K hN k Ω hkK hgeom ϱ hϱ hsep o ho ho' F hF W hW q KQ hq Qb hQb
  subst hWb hQ' hD hRℓ hP
  obtain ⟨hTd, -⟩ := HT T hT
  have hsupp : ∀ c y, cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x) c y ≠ 0 →
      layerCorner L k Ω y.1 = c.1 := fun c y h ↦ cellKernelMatrix_apply_ne_zero h
  exact inv_gaugeComplementHessian_add_mulVec_eq L k Ω b τ htr hb W _ a hgeom hsupp hB hK hQD
    hT hTd

/-- **The transported cut differences of `G` on a source split over the four terms of `G₀`, for a
uniformly averaging frame and rows in the class**: in the regime of
`exists_inv_gaugeComplementHessian_add_mulVec_eq_of_plaquette`, for every two-sided `N₀`, source
`f`, `w = T⁻¹ f`, `r = 𝒲 (Rℓ Dᴴ w)`, linear map `S` of the colour space, scalars `z, z'` and bonds
`e, e'`, the difference `S (z' (G f)(e')) - z (G f)(e)` is at most the sum of the same differences
of `w`, `P (N₀ (Rℓ Dᴴ (T⁻¹ r)))`, `T⁻¹ (r + 𝒲 (N₀ (Rℓ Dᴴ (T⁻¹ r))))` and `P (𝒲ᴴ w)`: the identity
and `norm_smul_euclideanField_sub_le_of_eq_sub_add_add`. -/
theorem exists_norm_smul_inv_gaugeComplementHessian_add_mulVec_sub_le_of_plaquette [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) (R : ℕ) :
    ∃ ϱ₀ ε₀ q₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₀ ∧ 0 < q₀ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (q KQ : ℝ), |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      (∃ N₀ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ *
          (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ ∧
        N₀ * (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) = Rℓ) ∧
      ∀ N₀ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ →
        N₀ * (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) = Rℓ →
        ∀ f w r : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, w = T⁻¹ *ᵥ f →
          r = (torusHessianMatrix b τᵣ W * P) *ᵥ ((Rℓ * Dᴴ) *ᵥ w) →
          ∀ (S : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (z z' : ℂ)
            (e e' : (ι → ZMod (towerSize L N K)) × ι),
          ‖S (z' • euclideanField ((gaugeComplementHessian L k Ω b τ htr hb W Q' a +
                D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ *ᵥ f) e') -
              z • euclideanField ((gaugeComplementHessian L k Ω b τ htr hb W Q' a +
                D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ *ᵥ f) e‖ ≤
            ‖S (z' • euclideanField w e') - z • euclideanField w e‖ +
            ‖S (z' • euclideanField (P *ᵥ (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r)))) e') -
              z • euclideanField (P *ᵥ (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r)))) e‖ +
            ‖S (z' • euclideanField (T⁻¹ *ᵥ (r + (torusHessianMatrix b τᵣ W * P) *ᵥ
                (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r))))) e') -
              z • euclideanField (T⁻¹ *ᵥ (r + (torusHessianMatrix b τᵣ W * P) *ᵥ
                (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r))))) e‖ +
            ‖S (z' • euclideanField (P *ᵥ ((torusHessianMatrix b τᵣ W * P)ᴴ *ᵥ w)) e') -
              z • euclideanField (P *ᵥ ((torusHessianMatrix b τᵣ W * P)ᴴ *ᵥ w)) e‖ := by
  obtain ⟨ϱ₀, ε₀, q₀, ν₀, hε₀, hq₀, H⟩ :=
    exists_inv_gaugeComplementHessian_add_mulVec_eq_of_plaquette
    b τ htr hb hL ha hΦ hγ hε₁ hC₀ R
  refine ⟨ϱ₀, ε₀, q₀, ν₀, hε₀, hq₀, fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep o ho ho' F hF W hW q KQ hq
    Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT ↦ ?_⟩
  have Hc := H N K hN k Ω hkK hgeom ϱ hϱ hsep o ho ho' F hF W hW q KQ hq Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ P hP T hT
  exact ⟨Hc.1, fun N₀ hN₀ hN₀' f w r hw hr S z z' e e' ↦
    norm_smul_euclideanField_sub_le_of_eq_sub_add_add S z z' e e' (Hc.2 N₀ hN₀ hN₀' f w r hw hr)⟩

/-- The (0.4) instance of `exists_inv_gaugeComplementHessian_add_mulVec_eq_of_plaquette`: the
frames of the tower, the contour family and the averages of the tower at `q = q₀`. -/
example [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      (∃ N₀ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ *
          (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ ∧
        N₀ * (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) = Rℓ) ∧
      ∀ N₀ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ →
        N₀ * (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) = Rℓ →
        ∀ f w r : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, w = T⁻¹ *ᵥ f →
          r = (torusHessianMatrix b τᵣ W * P) *ᵥ ((Rℓ * Dᴴ) *ᵥ w) →
          (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
              Qbᴴ * Wb * Qb)⁻¹ *ᵥ f =
            w - P *ᵥ (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r))) +
              T⁻¹ *ᵥ (r + (torusHessianMatrix b τᵣ W * P) *ᵥ
                (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r)))) +
              P *ᵥ ((torusHessianMatrix b τᵣ W * P)ᴴ *ᵥ w) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨ϱ₀, ε₀, q₀, ν₀, hε₀, hq₀, H⟩ :=
    exists_inv_gaugeComplementHessian_add_mulVec_eq_of_plaquette
    b τ htr hb (by omega) ha hΦ hγ hε₁ hC (2 * (Fintype.card ι + 1) * L)
  obtain ⟨KQ, -, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨max ϱ₀ ϱ₂, min ε₀ α₁, ν₀ + ν₁, lt_min hε₀ hα₁,
    fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb ↦ ?_⟩
  have hrows := HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) Qb hQb
  exact H N K (by omega) k Ω hkK hgeom ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) q₀ KQ
    (abs_of_pos hq₀).le Qb hrows

/-- The (0.4) instance of
`exists_norm_smul_inv_gaugeComplementHessian_add_mulVec_sub_le_of_plaquette`. -/
example [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      (∃ N₀ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ *
          (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ ∧
        N₀ * (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) = Rℓ) ∧
      ∀ N₀ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ →
        N₀ * (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) = Rℓ →
        ∀ f w r : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, w = T⁻¹ *ᵥ f →
          r = (torusHessianMatrix b τᵣ W * P) *ᵥ ((Rℓ * Dᴴ) *ᵥ w) →
          ∀ (S : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (z z' : ℂ)
            (e e' : (ι → ZMod (towerSize L N K)) × ι),
          ‖S (z' • euclideanField ((gaugeComplementHessian L k Ω b τ htr hb W Q' a +
                D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ *ᵥ f) e') -
              z • euclideanField ((gaugeComplementHessian L k Ω b τ htr hb W Q' a +
                D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ *ᵥ f) e‖ ≤
            ‖S (z' • euclideanField w e') - z • euclideanField w e‖ +
            ‖S (z' • euclideanField (P *ᵥ (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r)))) e') -
              z • euclideanField (P *ᵥ (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r)))) e‖ +
            ‖S (z' • euclideanField (T⁻¹ *ᵥ (r + (torusHessianMatrix b τᵣ W * P) *ᵥ
                (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r))))) e') -
              z • euclideanField (T⁻¹ *ᵥ (r + (torusHessianMatrix b τᵣ W * P) *ᵥ
                (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r))))) e‖ +
            ‖S (z' • euclideanField (P *ᵥ ((torusHessianMatrix b τᵣ W * P)ᴴ *ᵥ w)) e') -
              z • euclideanField (P *ᵥ ((torusHessianMatrix b τᵣ W * P)ᴴ *ᵥ w)) e‖ := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨ϱ₀, ε₀, q₀, ν₀, hε₀, hq₀, H⟩ :=
    exists_norm_smul_inv_gaugeComplementHessian_add_mulVec_sub_le_of_plaquette
    b τ htr hb (by omega) ha hΦ hγ hε₁ hC (2 * (Fintype.card ι + 1) * L)
  obtain ⟨KQ, -, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨max ϱ₀ ϱ₂, min ε₀ α₁, ν₀ + ν₁, lt_min hε₀ hα₁,
    fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb ↦ ?_⟩
  have hrows := HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) Qb hQb
  exact H N K (by omega) k Ω hkK hgeom ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) q₀ KQ
    (abs_of_pos hq₀).le Qb hrows

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: a WITNESS, with the data of `gaugeComplementHessian_premises_curved_witness`
(the `2 × 2` matrices, depth `K = k` for every `k`, every domain the whole torus, `a = 1`, the
carrier's averages at the contour family, not the print's, T. Bałaban, CMP 99 (1985), 389,
(3.15)).

**The print's `G` on a source, through `G₀`, at a curved background**: for `L ≥ 3`, directions
`μ₀ < ν₀` and every depth `k` there are a base `N + 1` and a background `W` of `2 × 2` unitaries
whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, such that in the same example some
`N₀` has `(R - Θ₀) N₀ = R` and `N₀ (R - Θ₀) = R`, and for every source `f`, `w = T⁻¹ f` and
`r = 𝒲 (R Dᴴ w)`, `G f = w - P (N₀ (R Dᴴ (T⁻¹ r))) + T⁻¹ (r + 𝒲 (N₀ (R Dᴴ (T⁻¹ r)))) + P (𝒲ᴴ w)`
(`exists_inv_gaugeComplementHessian_add_mulVec_eq_of_plaquette` at the frames and averages of the
tower, and the field of `exists_const_plaquetteHolonomy_le_and_ne`).

Exercises: (i) the regime of `exists_inv_gaugeComplementHessian_add_mulVec_eq_of_plaquette` holds
at one curved background, and its conclusion is instantiated there; (iii) non-degeneracy: the
curvature is stated in the same example. Not (ii). NOT shown: `𝒲 = Δ P ≠ 0` at this background
(the three correction terms may vanish); the matrix layer's witness with a nonzero Ward defect is
`Matrix.PosDef.inv_pullbackGaugeForm_eq_of_landau_witness`. -/
theorem inv_gaugeComplementHessian_add_mulVec_eq_curved_witness [Nonempty κ] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) (k : ℕ) :
    ∃ (N : ℕ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) k)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) k)) := fun _ ↦ univ
      let Q' := cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) k contourFamily k Ω W c z 𝒜)
      let D := (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
        (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) k)))} → _)
      let Rℓ := multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' 1
      let P := D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' 1)⁻¹ * Rℓ
      let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) k))) L k Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) k)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b k) (levelBasis b (k - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (k - r.1.1.1.1))
              (⟨towerIndex L (N + 1) k (k - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Wb := diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 : ℝ) : ℂ))
      let T := torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      ∃ N₀ : Matrix {x : (ι → ZMod (towerSize L (N + 1) k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) k)))}
          {x : (ι → ZMod (towerSize L (N + 1) k)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) k)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ *
          (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ ∧
        N₀ * (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) = Rℓ ∧
        ∀ f w r : ((ι → ZMod (towerSize L (N + 1) k)) × ι) × κ → ℂ, w = T⁻¹ *ᵥ f →
          r = (torusHessianMatrix b τᵣ W * P) *ᵥ ((Rℓ * Dᴴ) *ᵥ w) →
          (gaugeComplementHessian L k Ω b τ htr hb W Q' 1 + D * Rℓ * Dᴴ +
              Qbᴴ * Wb * Qb)⁻¹ *ᵥ f =
            w - P *ᵥ (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r))) +
              T⁻¹ *ᵥ (r + (torusHessianMatrix b τᵣ W * P) *ᵥ
                (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r)))) +
              P *ᵥ ((torusHessianMatrix b τᵣ W * P)ᴴ *ᵥ w) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖ := by positivity
  obtain ⟨γ, εΦ, ϱΦ, hγ, hεΦ, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) one_pos
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖) * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨ϱ₀, ε₀, q₀, ν₀, hε₀, hq₀, H⟩ :=
    exists_inv_gaugeComplementHessian_add_mulVec_eq_of_plaquette
    b τ htr hb (by omega) one_pos hΦ hγ hεΦ hC (2 * (Fintype.card ι + 1) * L)
  obtain ⟨KQ, -, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  have hls : ∀ x, layerScale L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₀ + ν₁ + 1) k)))) x = (L : ℝ) ^ k :=
    fun x ↦ by
      unfold layerScale
      rw [layer_const_univ]
  obtain ⟨W, h1, -, h3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L (ν₀ + ν₁ + 1) k)) (Pi.single · 1) hμν
    (η := min ε₀ α₁ / ((L : ℝ) ^ k) ^ 2)
    (div_pos (lt_min hε₀ hα₁) (pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) 2))
  have hgeom : IsMultiscaleGeometry L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₀ + ν₁ + 1) k)))) :=
    isMultiscaleGeometry_const_univ (Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
      ⟨ν₀ + ν₁ + 1, towerSize_eq k⟩
  have hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L (ν₀ + ν₁ + 1) k)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        min ε₀ α₁ / layerScale L k (fun _ ↦ univ) p.site ^ 2 := fun p ↦ by
    rw [hls]
    exact h1 p
  have hrows := HQ' (ν₀ + ν₁ + 1) k k (fun _ ↦ univ) hgeom le_rfl (by omega) (max ϱ₀ ϱ₂)
    (le_max_right _ _) (fun _ _ _ x hx ↦ absurd (mem_univ x) hx) univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) _ rfl
  have Hc := H (ν₀ + ν₁ + 1) k (by omega) k (fun _ ↦ univ) le_rfl hgeom (max ϱ₀ ϱ₂)
    (le_max_left _ _) (fun _ _ _ x hx ↦ absurd (mem_univ x) hx) univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) q₀ KQ
    (abs_of_pos hq₀).le _ hrows _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
  refine ⟨ν₀ + ν₁, W, ?_⟩
  intro Ω Q' D Rℓ P Qb Wb T
  obtain ⟨N₀, hN₀, hN₀'⟩ := Hc.1
  exact ⟨h3, N₀, hN₀, hN₀', Hc.2 N₀ hN₀ hN₀'⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.inv_gaugeComplementHessian_add_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.inv_gaugeComplementHessian_add_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.exists_inv_gaugeComplementHessian_add_mulVec_eq_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_inv_gaugeComplementHessian_add_mulVec_eq_of_plaquette

/-- info:
'LatticeGauge.Multiscale.inv_gaugeComplementHessian_add_mulVec_eq_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.inv_gaugeComplementHessian_add_mulVec_eq_curved_witness

/-- info:
'LatticeGauge.Multiscale.norm_smul_euclideanField_sub_le_of_eq_sub_add_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_smul_euclideanField_sub_le_of_eq_sub_add_add

/-- info:
'LatticeGauge.Multiscale.exists_norm_smul_inv_gaugeComplementHessian_add_mulVec_sub_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_smul_inv_gaugeComplementHessian_add_mulVec_sub_le_of_plaquette
