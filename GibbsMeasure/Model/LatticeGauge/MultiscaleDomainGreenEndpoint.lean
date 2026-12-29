/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormEndpointBondOn
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenWeighted
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainHessianDecayWitness

/-!
# The first-order `L²` endpoints of the Green function of the `1`-forms of a domain

T. Bałaban, CMP 99 (1985), 389, (3.46), entries 2, 3 and 5 (p. 398), `‖h ∇_U G λ‖`, `‖h G ∇_U* λ‖`,
`‖h ∇_U G ∇_U* λ‖`, for `G = (Δ_a↾Ω₀)⁻¹` read as the compression to the bonds of `Ω₀` of the torus
operator `Δ₁(Ad U) + M + E_P`, `E_P = H_P - ½ Cᴴ C`.

* `isUnit_det_and_endpoints_inv_submatrix_le_of_le`: the three endpoints of the compressions of
  the operator of record, from its lower bound on the torus.
* `exists_endpoints_inv_torusHessianMatrixOn_add_le_of_mem`: the three endpoints for
  `G = (Δ_a↾Ω₀)⁻¹` at the print's operator under (3.35) on the plaquettes of `Ω₀` only.
* `exists_endpoints_inv_torusHessianMatrixOn_add_le_hyperplane`: its hypotheses hold together at a
  box with a plaquette of holonomy `-1` outside it.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Generic

variable {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

open scoped Matrix.Norms.L2Operator in
/-- **The weighted endpoints of the compressions of the `1`-form operator of record** (REDUCTION;
the premises named first are those of `isUnit_det_and_norm_star_dotProduct_inv_submatrix_le_of_le`,
with `E` Hermitian and `a ≥ 0`): on the bonds of every set `S` of sites
`T = (Δ₁(U) + M)↾S`, `M = Qᴴ W Q - X (1 - R) Xᴴ + E`, is invertible, and with
`b_t = √(1 + (m₀ + d L² κ₀) C) + √d e t √C`, `|⟨J, ∇_U T⁻¹ f⟩| ≤ 2 b_t √C e^{-D₀} ‖J‖ ‖ℓ f‖`,
`|⟨g, T⁻¹ ∇_U* J⟩| ≤ 2 b_t √C e^{-D₀} ‖ℓ g‖ ‖J‖` and
`|⟨J₁, ∇_U T⁻¹ ∇_U* J₂⟩| ≤ 2 b_t² e^{-D₀} ‖J₁‖ ‖J₂‖`, the sources based in `Z`, the outputs where
`t · dist(·, Z) ≥ D₀`. -/
theorem isUnit_det_and_endpoints_inv_submatrix_le_of_le
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    {Q : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ} {a : ℝ}
    {E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {C : ℝ}
    (h3 : ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        C * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val) *ᵥ v)))
    (hC : 0 < C) (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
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
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (htν : t ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ C⁻¹ / 4)
    (hE : E.IsHermitian) (ha : 0 ≤ a) (S : Finset (ι → ZMod n)) :
    IsUnit (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
        (Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q -
          (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
            ((torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ + E))
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)).det ∧
    (∀ (Z : Finset (ι → ZMod n)) (hZ : Z.Nonempty) (D₀ : ℝ) (f : BondOn S κ → ℂ)
      (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ), (∀ i, f i ≠ 0 → i.1.1.1 ∈ Z) →
      (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Z hZ r.2.1.1) →
      ‖star J ⬝ᵥ (((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)) *ᵥ
        ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
        (Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q -
          (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
            ((torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ + E))
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ f))‖ ≤
      2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C⁻¹) +
          √(Fintype.card ι) * Real.exp 1 * t / √(C⁻¹)) / √(C⁻¹) * Real.exp (-D₀) *
        (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) ∧
    (∀ (Z : Finset (ι → ZMod n)) (hZ : Z.Nonempty) (D₀ : ℝ) (g : BondOn S κ → ℂ)
      (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ), (∀ r, J r ≠ 0 → r.2.1.1 ∈ Z) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Z hZ i.1.1.1) →
      ‖star g ⬝ᵥ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
        (Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q -
          (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
            ((torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ + E))
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        (((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ J))‖ ≤
      2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C⁻¹) +
          √(Fintype.card ι) * Real.exp 1 * t / √(C⁻¹)) / √(C⁻¹) * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2))) ∧
    ∀ (Z : Finset (ι → ZMod n)) (hZ : Z.Nonempty) (D₀ : ℝ)
      (J₁ J₂ : ι × (((ι → ZMod n) × ι) × κ) → ℂ), (∀ r, J₂ r ≠ 0 → r.2.1.1 ∈ Z) →
      (∀ r, J₁ r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Z hZ r.2.1.1) →
      ‖star J₁ ⬝ᵥ (((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)) *ᵥ
        ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
        (Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q -
          (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
            ((torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ + E))
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        (((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ J₂)))‖ ≤
      2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C⁻¹) +
          √(Fintype.card ι) * Real.exp 1 * t / √(C⁻¹)) ^ 2 * Real.exp (-D₀) *
        (√(∑ r, ‖J₁ r‖ ^ 2) * √(∑ r, ‖J₂ r‖ ^ 2)) := by
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq U Q' Q a E
  have hB := inv_mul_sum_le_re_oneFormLaplacian_add_of_le h3 hC hId
  have hK : (0 : ℝ) < C⁻¹ := inv_pos.2 hC
  have hH1 := (posSemidef_multiscaleOneFormOperator univ U Q' Q ha).isHermitian.add
    (hE.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))
  rw [← hId] at hH1
  have hH := hH1.submatrix fun i : BondOn S κ ↦
    (⟨i.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod n)) κ)
  rw [Matrix.submatrix_submatrix] at hH
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).1
    (isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le_bondOn hB hK hgeom hadj hκ₀
      hU hν hM ht ht1 htν hbud S).1, fun Z hZ D₀ f J hf hJ ↦ ?_, fun Z hZ D₀ g J hJ hg ↦ ?_,
    fun Z hZ D₀ J₁ J₂ hJ₂ hJ₁ ↦ ?_⟩
  · exact norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_le_bondOn hB hK hgeom hadj
      hκ₀ hU hν hM ht ht1 htν hbud hZ hf hJ
  · exact norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le_bondOn hB hK hgeom hadj
      hκ₀ hU hν hM ht ht1 htν hbud hH hZ hJ hg
  · exact norm_star_dotProduct_componentwise_inv_oneFormLaplacian_mixed_le_bondOn (S := S) hB hK
      hgeom hadj hκ₀ hU hν hM ht ht1 htν hbud hZ hJ₂ hJ₁

end Generic

section Domain

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99 (1985),
389, p. 396), with the readings of
`exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_le_of_mem`.

**Entries 2, 3 and 5 of (3.46) for the Green function of the `1`-forms of `Ω₀`** (p. 398,
Theorem 3.3, p. 399, for `G = T⁻¹`, `T = (H_P + D R Dᴴ + Qᴴ W Q)↾S` the operator of (3.27) at the
Hessian of the action of the plaquettes of `S`, named by an equation): there are `B ≥ 0`, `t > 0`,
`ϱ₀`, `ε₁ > 0` and `ν₀`, bound before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, `Q`, such
that `T` is invertible and, for sources based in `Z` and outputs where `t · dist(·, Z) ≥ D₀`,
`|⟨J, ∇_U G f⟩| ≤ B e^{-D₀} ‖J‖ ‖ℓ f‖`, `|⟨g, G ∇_U* J⟩| ≤ B e^{-D₀} ‖ℓ g‖ ‖J‖` and
`|⟨J₁, ∇_U G ∇_U* J₂⟩| ≤ B e^{-D₀} ‖J₁‖ ‖J₂‖`, `∇_U` the componentwise covariant difference. The
print's `‖h v‖` for `h` on a cube is at most `|h|` times the supremum of `|⟨J, v⟩|` over `J` on that
cube with `‖J‖ ≤ 1`; the scale `L^j η` of entry 2 is read at the source (p. 398). -/
theorem exists_endpoints_inv_torusHessianMatrixOn_add_le_of_mem [Nonempty ι] [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B t : ℝ, 0 ≤ B ∧ 0 < t ∧ ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ, T = (torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) →
      IsUnit T ∧
      (∀ (Z : Finset (ι → ZMod (towerSize L N K))) (hZ : Z.Nonempty) (D₀ : ℝ) (f : BondOn S κ → ℂ)
        (J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ), (∀ i, f i ≠ 0 → i.1.1.1 ∈ Z) →
        (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Z hZ r.2.1.1) →
        ‖star J ⬝ᵥ (((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
            (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix (𝒰 U) r.2 (b.1.1, b.2) else 0 :
            Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)) *ᵥ (T⁻¹ *ᵥ f))‖ ≤
          B * Real.exp (-D₀) *
            (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) ∧
      (∀ (Z : Finset (ι → ZMod (towerSize L N K))) (hZ : Z.Nonempty) (D₀ : ℝ) (g : BondOn S κ → ℂ)
        (J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ), (∀ r, J r ≠ 0 → r.2.1.1 ∈ Z) →
        (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Z hZ i.1.1.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
            (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix (𝒰 U) r.2 (b.1.1, b.2) else 0 :
            Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))ᴴ *ᵥ J))‖ ≤
          B * Real.exp (-D₀) *
            (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2))) ∧
      ∀ (Z : Finset (ι → ZMod (towerSize L N K))) (hZ : Z.Nonempty) (D₀ : ℝ)
        (J₁ J₂ : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ), (∀ r, J₂ r ≠ 0 → r.2.1.1 ∈ Z) →
        (∀ r, J₁ r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Z hZ r.2.1.1) →
        ‖star J₁ ⬝ᵥ (((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
            (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix (𝒰 U) r.2 (b.1.1, b.2) else 0 :
            Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)) *ᵥ (T⁻¹ *ᵥ
          (((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
            (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix (𝒰 U) r.2 (b.1.1, b.2) else 0 :
            Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))ᴴ *ᵥ J₂)))‖ ≤
          B * Real.exp (-D₀) * (√(∑ r, ‖J₁ r‖ ^ 2) * √(∑ r, ‖J₂ r‖ ^ 2)) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨C₃, ϱ₃, ε₃, hC₃, hε₃, H3⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_mem b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨ν, m₀, ϱ₄, ε₄, ν₄, hν, hm₀, hε₄, H4⟩ :=
    exists_blockSchurNorm_scale_oneFormMass_add_le_of_mem b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨γ, _CK, ϱ₆, ε₆, hγ, -, hε₆, H6⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near (ι := ι)
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb) hCad
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min ε₃ (min ε₄ ε₆) := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; exact lt_min hε₃ (lt_min hε₄ hε₆)
  have hε₁3 : ε₁ ≤ ε₃ := by rw [hε₁def]; exact min_le_left _ _
  have hε₁4 : ε₁ ≤ ε₄ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₁6 : ε₁ ≤ ε₆ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨κ₀, hκ₀def⟩ : ∃ κ₀ : ℝ,
      κ₀ = (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * (ε₁ + 2) := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ₀ := by rw [hκ₀def]; exact mul_nonneg hCad (by linarith)
  obtain ⟨t, ht0, ht1, htν, hbud⟩ :=
    exists_pos_combesThomas_rate_le (Fintype.card ι) L hC₃ hκ₀ hν hm₀
  obtain ⟨bt, hbt⟩ : ∃ bt : ℝ, bt = √(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C₃⁻¹) +
      √(Fintype.card ι) * Real.exp 1 * t / √(C₃⁻¹) := ⟨_, rfl⟩
  have hbt0 : 0 ≤ bt := by
    rw [hbt]
    exact add_nonneg (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg
      (Real.sqrt_nonneg _) (Real.exp_pos _).le) ht0.le) (Real.sqrt_nonneg _))
  have hc₂ : 0 ≤ 2 * bt / √(C₃⁻¹) :=
    div_nonneg (mul_nonneg zero_le_two hbt0) (Real.sqrt_nonneg _)
  have hc₅ : 0 ≤ 2 * bt ^ 2 := mul_nonneg zero_le_two (sq_nonneg _)
  obtain ⟨rP, hrPdef⟩ : ∃ rP : ℝ, rP = 4 * ((Fintype.card ι : ℝ) + 1) * L := ⟨_, rfl⟩
  refine ⟨2 * bt / √(C₃⁻¹) + 2 * bt ^ 2, t, add_nonneg hc₂ hc₅, ht0,
    max (max ϱ₃ ϱ₄) (max ϱ₆ (rP * L + 4)), ε₁, ν₄, hε₁,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q hQ T hT ↦ ?_⟩
  have hϱ3 : ϱ₃ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ4 : ϱ₄ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ6 : ϱ₆ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱP : rP * L + 4 ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hrP0 : 0 ≤ rP * L := by rw [hrPdef]; positivity
  have hϱ1 : (1 : ℝ) < ϱ := by linarith only [hϱP, hrP0]
  have hsep6 : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₆ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hϱ6 (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  obtain ⟨QT, hQT⟩ : ∃ QT : Matrix
      (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      QT = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) := ⟨_, rfl⟩
  have h3 := H3 N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ3 hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁3 (sq_nonneg _))) QT hQT
  have hM := H4 N K hNν k Ω o hkK hgeom ho ho' ϱ hϱ4 hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁4 (sq_nonneg _))) QT hQT
  have hS1 : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < torusDist x y := fun x hx y hy ↦
    lt_of_lt_of_le (by linarith only [hϱ1, hsepS x hx y hy]) (dist_le_torusDist x y)
  have hUall : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (𝒰 U) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2 := fun p ↦ by
    rw [hκ₀def]
    exact norm_plaquetteHolonomy_adjointColour_comp_sub_one_le b hτ hb
      (norm_plaquetteHolonomy_sub_one_le_add_two_of_mem hgeom.nested hS1
        (fun p hp ↦ exists_mem_pathLinks_not_mem_of_not_mem_filter hp) hε₁.le hU) p
  have key := isUnit_det_and_endpoints_inv_submatrix_le_of_le h3 hC₃ hgeom
    (layer_add_single_le hgeom hsep hϱ1.le) hκ₀ hUall hν hM ht0.le ht1 htν hbud
    (isHermitian_torusHessianMatrixOn_sub_curl b τ htr hb U _) ha.le S
  have hnear : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱP hp hl)⟩)
  have hK6 := H6 N K k Ω hgeom hkK hsep6 o ho ho' F hF U ε₁ hε₁.le hε₁6 rP hrPdef.ge hnear
  have e0 := torusHessianMatrixOn_sub_add_eq_submatrix_univ b τ htr hb hgeom F U ha.le hγ hK6.1
    (fun S' hS' ↦ (hK6.2 S' hS').1) S hS (fun x hx y hy ↦ by
      have h1 : (1 : ℝ) < ϱ := hϱ1
      exact_mod_cast h1.trans (hsepS x hx y hy))
    (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
        ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) Q hQ QT hQT 0
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq (𝒰 U)
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) QT a
    (torusHessianMatrixOn b τᵣ
      (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
        ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
      ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (𝒰 U)))
  simp only [sub_zero] at e0
  rw [e0, ← hId, Matrix.submatrix_submatrix] at hT
  subst hT
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).2 key.1, fun Z hZ D₀ f J hf hJ ↦ ?_,
    fun Z hZ D₀ g J hJ hg ↦ ?_, fun Z hZ D₀ J₁ J₂ hJ₂ hJ₁ ↦ ?_⟩
  · refine (key.2.1 Z hZ D₀ f J hf hJ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by positivity))
    rw [← hbt]
    exact le_add_of_nonneg_right hc₅
  · refine (key.2.2.1 Z hZ D₀ g J hJ hg).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by positivity))
    rw [← hbt]
    exact le_add_of_nonneg_right hc₅
  · refine (key.2.2.2 Z hZ D₀ J₁ J₂ hJ₂ hJ₁).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by positivity))
    rw [← hbt]
    exact le_add_of_nonneg_left hc₂


open scoped Matrix.Norms.L2Operator in
/-- **A domain with a plaquette of holonomy `-1` outside it, at which entries 2, 3 and 5 of (3.46)
hold**: with the constants `B`, `t` of `exists_endpoints_inv_torusHessianMatrixOn_add_le_of_mem`,
for every half-width `r ≥ r₀` and torus of side `L N ≥ 2 r + 3 L`, `N ≥ n_v`, at the geometry of
depth `1` of the block of the origin, the box `S` of half-width `r` and the background `W = -1` on
the links transverse to `μ₀` based on `x μ₀ = r + 2 L`: `S ≠ univ`, a plaquette has holonomy `-1`,
the plaquettes of `S` have holonomy `1`, and the three endpoints hold.
Exercises: (i) the hypotheses of the theorem jointly, at the print's averages; (iii) the holonomy
`-1` outside `S`, stated here. -/
theorem exists_endpoints_inv_torusHessianMatrixOn_add_le_hyperplane
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    {μ₀ ν₀ : ι} (hν₀ : ν₀ ≠ μ₀) :
    ∃ B t : ℝ, 0 ≤ B ∧ 0 < t ∧ ∃ r₀ nv : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ (N : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      nv ≤ N →
      2 * r + 3 * L ≤ L * N →
      let Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)) := fun j ↦
        if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
      let S : Finset (ι → ZMod (towerSize L N 1)) :=
        univ.filter fun x ↦ ∀ μ, (x μ + (r : ZMod (towerSize L N 1))).val < 2 * r + 2 * L
      let x₀ : ι → ZMod (towerSize L N 1) :=
        Pi.single μ₀ ((r + 2 * L - 1 : ℕ) : ZMod (towerSize L N 1))
      let W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A := fun l ↦
        if l.dir ≠ μ₀ ∧ l.site μ₀ = x₀ μ₀ + 1 then (-1 : unitary A) else 1
      let P : Finset (LatticePlaquette (ι → ZMod (towerSize L N 1)) ι) :=
        univ.filter fun p ↦ ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S
      ∀ Q : Matrix (LevelBond S L 1 Ω × κ) (((ι → ZMod (towerSize L N 1)) × ι) × κ) ℂ,
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L N 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))) →
      S ≠ univ ∧ (∃ p, plaquetteHolonomy (Pi.single · 1) W p = -1) ∧
      (∀ p ∈ P, plaquetteHolonomy (Pi.single · 1) W p = 1) ∧
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ, T = (torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) W +
            (torusDiffMatrix (𝒰 W)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N 1)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L 1 Ω (𝒰 W)
                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω W c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 W)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L 1 Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ) →
      IsUnit T ∧
      (∀ (Z : Finset (ι → ZMod (towerSize L N 1))) (hZ : Z.Nonempty) (D₀ : ℝ) (f : BondOn S κ → ℂ)
        (J : ι × (((ι → ZMod (towerSize L N 1)) × ι) × κ) → ℂ), (∀ i, f i ≠ 0 → i.1.1.1 ∈ Z) →
        (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L 1 Ω Z hZ r.2.1.1) →
        ‖star J ⬝ᵥ (((of fun (r : ι × (((ι → ZMod (towerSize L N 1)) × ι) × κ))
            (b : ((ι → ZMod (towerSize L N 1)) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix (𝒰 W) r.2 (b.1.1, b.2) else 0 :
            Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ)) *ᵥ (T⁻¹ *ᵥ f))‖ ≤
          B * Real.exp (-D₀) *
            (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, layerScale L 1 Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) ∧
      (∀ (Z : Finset (ι → ZMod (towerSize L N 1))) (hZ : Z.Nonempty) (D₀ : ℝ) (g : BondOn S κ → ℂ)
        (J : ι × (((ι → ZMod (towerSize L N 1)) × ι) × κ) → ℂ), (∀ r, J r ≠ 0 → r.2.1.1 ∈ Z) →
        (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L 1 Ω Z hZ i.1.1.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (((of fun (r : ι × (((ι → ZMod (towerSize L N 1)) × ι) × κ))
            (b : ((ι → ZMod (towerSize L N 1)) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix (𝒰 W) r.2 (b.1.1, b.2) else 0 :
            Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ))ᴴ *ᵥ J))‖ ≤
          B * Real.exp (-D₀) *
            (√(∑ i, layerScale L 1 Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2))) ∧
      ∀ (Z : Finset (ι → ZMod (towerSize L N 1))) (hZ : Z.Nonempty) (D₀ : ℝ)
        (J₁ J₂ : ι × (((ι → ZMod (towerSize L N 1)) × ι) × κ) → ℂ), (∀ r, J₂ r ≠ 0 → r.2.1.1 ∈ Z) →
        (∀ r, J₁ r ≠ 0 → D₀ ≤ t * infLayerDist L 1 Ω Z hZ r.2.1.1) →
        ‖star J₁ ⬝ᵥ (((of fun (r : ι × (((ι → ZMod (towerSize L N 1)) × ι) × κ))
            (b : ((ι → ZMod (towerSize L N 1)) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix (𝒰 W) r.2 (b.1.1, b.2) else 0 :
            Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ)) *ᵥ (T⁻¹ *ᵥ
          (((of fun (r : ι × (((ι → ZMod (towerSize L N 1)) × ι) × κ))
            (b : ((ι → ZMod (towerSize L N 1)) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix (𝒰 W) r.2 (b.1.1, b.2) else 0 :
            Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ))ᴴ *ᵥ J₂)))‖ ≤
          B * Real.exp (-D₀) * (√(∑ r, ‖J₁ r‖ ^ 2) * √(∑ r, ‖J₂ r‖ ^ 2)) := by
  obtain ⟨B, t, hB, ht, ϱ₀, ε₁, nv, hε₁, H⟩ :=
    exists_endpoints_inv_torusHessianMatrixOn_add_le_of_mem b τ htr hb (ι := ι) (κ := κ) hL ha
  refine ⟨B, t, hB, ht, ⌈ϱ₀⌉₊ + 1, nv, fun r hr N _ hN hN2 hNν hNr ↦ ?_⟩
  intro Ω S x₀ W P Q hQ
  have hL0 : 0 < L := by omega
  have hn : 2 * r + 3 * L ≤ towerSize L N 1 := by
    change 2 * r + 3 * L ≤ L * N
    exact hNr
  have hgeom : IsMultiscaleGeometry L 1 Ω :=
    isMultiscaleGeometry_blockOfOrigin (by omega) (by change L ∣ L * N; exact dvd_mul_right L N)
  have hv1 : (1 : ZMod (towerSize L N 1)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have h1n : (1 : ZMod (towerSize L N 1)) ≠ 0 := fun h ↦ by
    have h' := congrArg ZMod.val h
    rw [hv1, ZMod.val_zero] at h'
    exact one_ne_zero h'
  have hx₀ : x₀ μ₀ + 1 = ((r + 2 * L : ℕ) : ZMod (towerSize L N 1)) := by
    change (Pi.single μ₀ ((r + 2 * L - 1 : ℕ) : ZMod (towerSize L N 1)) :
      ι → ZMod (towerSize L N 1)) μ₀ + 1 = _
    rw [Pi.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
  have hS : ∀ z ∈ S, z μ₀ ≠ x₀ μ₀ + 1 := fun z hz hzμ ↦ by
    have h' := (mem_filter.1 hz).2 μ₀
    rw [hzμ, hx₀, ← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)] at h'
    omega
  have hΩS : Ω 1 ⊆ S := fun y hy ↦ by
    have hy0 : blockCorner L 1 y = 0 := by simpa [Ω] using hy
    refine mem_filter.2 ⟨mem_univ _, fun μ ↦ ?_⟩
    have hyv := val_lt_of_blockCorner_one_eq_zero hL0 hy0 μ
    have hvr : ((r : ℕ) : ZMod (towerSize L N 1)).val = r := ZMod.val_natCast_of_lt (by omega)
    rw [ZMod.val_add, hvr, Nat.mod_eq_of_lt (by omega)]
    omega
  have hr0 : ϱ₀ < r := lt_of_le_of_lt (Nat.le_ceil ϱ₀)
    (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
  have hsepS : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))).dist x y : ℝ) := fun x hx y hy ↦ by
    have hy0 : blockCorner L 1 y = 0 := by simpa [Ω] using hy
    have h := lt_torusDist_of_not_forall_val_add_lt hL0 hn
      (fun h ↦ hx (mem_filter.2 ⟨mem_univ _, h⟩)) hy0
    rw [torusDist_eq_dist] at h
    exact hr0.trans h
  have hP1 : ∀ p ∈ P, plaquetteHolonomy (Pi.single · 1) W p = 1 := fun p hp ↦
    plaquetteHolonomy_eq_one_of_forall_mem_pathLinks p fun l hl ↦
      hyperplaneField_eq_one_of_mem x₀ μ₀ hS l ((mem_filter.1 hp).2 l hl)
  have hplaq : ∃ p, plaquetteHolonomy (Pi.single · 1) W p = -1 := by
    rcases lt_or_gt_of_ne hν₀ with h | h
    · exact ⟨⟨x₀, ν₀, μ₀, h⟩, plaquetteHolonomy_hyperplaneField_eq_neg_one h1n x₀ μ₀ _
        (by rw [pathLinks_squareWord]; simp)⟩
    · exact ⟨⟨x₀, μ₀, ν₀, h⟩, plaquetteHolonomy_hyperplaneField_eq_neg_one h1n x₀ μ₀ _
        (by rw [pathLinks_squareWord]; simp)⟩
  have hSne : S ≠ univ := fun h ↦ hS (x₀ + Pi.single μ₀ 1) (by rw [h]; exact mem_univ _)
    (by simp)
  exact ⟨hSne, hplaq, hP1, H N 1 hN hN2 hNν 1 Ω (univ : Finset ι).toList le_rfl hgeom
    (by change 4 * L ^ 1 ≤ L * N; nlinarith) (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ₀ le_rfl (fun j hj hj1 ↦ absurd hj1 (by omega))
    contourFamily isContourChoice_contourFamily W S hΩS hsepS
    (fun p hp ↦ by
      rw [hP1 p hp, OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hε₁.le (sq_nonneg _)) Q hQ⟩

end Domain

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.isUnit_det_and_endpoints_inv_submatrix_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.isUnit_det_and_endpoints_inv_submatrix_le_of_le

/-- info:
'LatticeGauge.Multiscale.exists_endpoints_inv_torusHessianMatrixOn_add_le_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_endpoints_inv_torusHessianMatrixOn_add_le_of_mem

/-- info:
'LatticeGauge.Multiscale.exists_endpoints_inv_torusHessianMatrixOn_add_le_hyperplane'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_endpoints_inv_torusHessianMatrixOn_add_le_hyperplane
