/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerCurved
public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedGreenPulledForm

/-!
# The Green operator of the pulled form, doubly constrained, at the print's objects

T. Bałaban, CMP 99 (1985), 389. The pulled form `G⁻¹ = Δ_π + D R D* + Q* a Q` (below (3.122),
(3.126), p. 420) has the constrained minimiser `H + (P - K Δ P) N (Δ P)ᴴ H`
(`exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette`). Its constrained Green operator on
`ker Q ∩ ker (R D*)`, `G - G Q* (Q G Q*)⁻¹ Q G - P P*`, is written here through the same objects.

* `exists_pullbackGauge_constrainedGreen_eq_of_plaquette`: at every background with small
  plaquettes, `(1 - H_π Q) G - P Pᴴ = K - (P - K (Δ P)) N (Pᴴ - (Δ P)ᴴ K)`, every premise
  discharged (`Matrix.PosDef.inv_pullbackGaugeForm_sub_eq_of_landau`);
* `pullbackGauge_constrainedGreen_eq_curved_witness`: its regime and its conclusion at a curved
  background.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35); the averages of the `1`-forms are a READING of `Q_j(U)` of (3.15).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.120)–(3.126), (3.152)–(3.153).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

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

include htr hb in
/-- Said first: as `exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette` (the print's
operators on a domain `Ω₀` with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417, here
all links of the torus; the print's averages read as the carrier's; the plaquettes only, in the
place of (3.35); `L ≥ 3`).

**The doubly constrained Green operator of the pulled form through `G₀`, at every background with
small plaquettes, every premise discharged**: with the constants and the objects of
`exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette` (`P = D G' R`, `Δ` the Hessian matrix,
`T = Δ + D R Dᴴ + Qbᴴ Wb Qb`, `H = constrainedMinimizer T⁻¹ Qb`, `K = (1 - H Qb) T⁻¹`,
`Θ = Pᴴ (Δ P) - (Δ P)ᴴ K (Δ P)`): some `N` has `(R - Θ) N = R`, and for every such `N` the pulled
form `G⁻¹ = Δ_π + D R Dᴴ + Qbᴴ Wb Qb` (below (3.122)) has `(1 - H_π Qb) G - P Pᴴ = K - (P - K (Δ P))
N (Pᴴ - (Δ P)ᴴ K)`, `H_π = constrainedMinimizer G Qb`,
`(1 - H_π Qb) G = G - G Qbᴴ (Qb G Qbᴴ)⁻¹ Qb G`: the constrained Green operator of the pulled form on
`ker Qb ∩ ker (R Dᴴ)` (the splitting (3.152)–(3.153) at the pulled form of (3.126), at the carrier's
averages), written through the objects of `G₀ = T⁻¹`, the defect `Δ P` and `N`. Proof:
`Matrix.PosDef.inv_pullbackGaugeForm_sub_eq_of_landau` at the Landau data of `Q'` (`g = G'`) and
`gaugeComplementHessian_eq_pullback`, with every premise from
`exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette`. -/
theorem exists_pullbackGauge_constrainedGreen_eq_of_plaquette [Nonempty ι] [Nonempty κ]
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
      (∃ N₁ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          ((1 - Matrix.constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *
            (torusHessianMatrix b τᵣ W * P))) * N₁ = Rℓ) ∧
      ∀ N₁ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          ((1 - Matrix.constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *
            (torusHessianMatrix b τᵣ W * P))) * N₁ = Rℓ →
        (1 - Matrix.constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb * Qb) *
            (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
              P * Pᴴ =
          (1 - Matrix.constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹ -
            (P - (1 - Matrix.constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹ *
              (torusHessianMatrix b τᵣ W * P)) * N₁ * (Pᴴ - (torusHessianMatrix b τᵣ W * P)ᴴ *
                ((1 - Matrix.constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹)) := by
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H⟩ := exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette
    b τ htr hb (ι := ι) (κ := κ) hL ha
  refine ⟨ϱ₀, ε₁, ν₀, hε₁, fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ P hP T hT ↦ ?_⟩
  obtain ⟨hB, hK, hQD, HT⟩ := H N K hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb
  subst hWb hQ' hD hRℓ hP
  obtain ⟨hTd, hS⟩ := HT T hT
  have hsupp : ∀ c y, cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) c y ≠ 0 →
        layerCorner L k Ω y.1 = c.1 := fun c y h ↦ cellKernelMatrix_apply_ne_zero h
  have hPr := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
    (fun l ↦ 𝒜 (W l))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a
  have hg := conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one hgeom hsupp univ
    (fun _ _ ↦ mem_univ _) hB
  have hQ'gR := averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ
    (fun l ↦ 𝒜 (W l))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a hK
  refine ⟨(Matrix.PosDef.inv_mul_inv_pullbackGaugeForm_mul_conjTranspose_eq_of_landau hg hQ'gR
    hPr.isIdempotentElem.eq hPr.isSelfAdjoint hQD hT hTd hS).1, fun N₁ hN₁ ↦ ?_⟩
  rw [gaugeComplementHessian_eq_pullback]
  exact Matrix.PosDef.inv_pullbackGaugeForm_sub_eq_of_landau hg hQ'gR
    hPr.isIdempotentElem.eq hPr.isSelfAdjoint hQD hT hTd hS hN₁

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

/-- Said first: a WITNESS, with the data of `pullbackGauge_constrainedMinimizer_eq_curved_witness`
(the `2 × 2` matrices, depth `K = k` for every `k`, every domain the whole torus, `a = 1`, the
print's averages at the contour family read as the carrier's, T. Bałaban, CMP 99 (1985), 389,
(3.15)).

**The doubly constrained Green operator of the pulled form through `G₀`, at a curved background**:
for `L ≥ 3`, directions `μ₀ < ν₀` and every depth `k` there are a base `N + 1` and a background `W`
of `2 × 2` unitaries whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, such that in
the same example some `N₁` has `(R - Θ) N₁ = R` and `(1 - H_π Qb) G - P Pᴴ = K - (P - K (Δ P)) N₁
(Pᴴ - (Δ P)ᴴ K)`, `G⁻¹ = Δ_π + D R Dᴴ + Qbᴴ Wb Qb`
(`exists_pullbackGauge_constrainedGreen_eq_of_plaquette` at `N = ν₀` and the field of
`exists_const_plaquetteHolonomy_le_and_ne`).

Exercises: (i) the regime of `exists_pullbackGauge_constrainedGreen_eq_of_plaquette` holds at one
curved background, and its conclusion is instantiated there; (iii) non-degeneracy: the curvature is
stated in the same example. Not (ii). NOT shown: `Δ P ≠ 0` (a nonzero correction) at this
background; the matrix layer's witness with a nonzero defect, a nonzero correction `K (F A)` and
`Θ ≠ 0` is `Matrix.inv_conjTranspose_mul_mul_add_sub_eq_of_wardDefect_witness`. -/
theorem pullbackGauge_constrainedGreen_eq_curved_witness [Nonempty κ] {L : ℕ} [NeZero L]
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
      let Hm := Matrix.constrainedMinimizer T⁻¹ Qb
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      ∃ N₁ : Matrix {x : (ι → ZMod (towerSize L (N + 1) k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) k)))}
          {x : (ι → ZMod (towerSize L (N + 1) k)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) k)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          ((1 - Hm * Qb) * T⁻¹) * (torusHessianMatrix b τᵣ W * P))) * N₁ = Rℓ ∧
        (1 - Matrix.constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' 1 +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb * Qb) *
            (gaugeComplementHessian L k Ω b τ htr hb W Q' 1 + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
              P * Pᴴ =
          (1 - Hm * Qb) * T⁻¹ - (P - (1 - Hm * Qb) * T⁻¹ * (torusHessianMatrix b τᵣ W * P)) *
            N₁ * (Pᴴ - (torusHessianMatrix b τᵣ W * P)ᴴ * ((1 - Hm * Qb) * T⁻¹)) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H⟩ := exists_pullbackGauge_constrainedGreen_eq_of_plaquette
    b τ htr hb (ι := ι) (κ := κ) hL one_pos
  have hls : ∀ x, layerScale L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₀ + 1) k)))) x = (L : ℝ) ^ k :=
    fun x ↦ by
      unfold layerScale
      rw [layer_const_univ]
  obtain ⟨W, h1, -, h3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L (ν₀ + 1) k)) (Pi.single · 1) hμν
    (η := ε₁ / ((L : ℝ) ^ k) ^ 2)
    (div_pos hε₁ (pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) 2))
  have hgeom : IsMultiscaleGeometry L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₀ + 1) k)))) :=
    isMultiscaleGeometry_const_univ (Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
      ⟨ν₀ + 1, towerSize_eq k⟩
  have Hc := H (ν₀ + 1) k (Nat.le_succ ν₀) k (fun _ ↦ univ) le_rfl hgeom ϱ₀ le_rfl
    (fun _ _ _ x hx ↦ absurd (mem_univ x) hx) W (fun p ↦ by rw [hls]; exact h1 p) _ rfl _ rfl
    _ rfl _ rfl _ rfl _ rfl _ rfl
  refine ⟨ν₀, W, ?_⟩
  intro Ω Q' D Rℓ P Qb Wb T Hm
  obtain ⟨N₁, hN₁⟩ := Hc.1
  exact ⟨h3, N₁, hN₁, Hc.2 N₁ hN₁⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_pullbackGauge_constrainedGreen_eq_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_pullbackGauge_constrainedGreen_eq_of_plaquette

/-- info:
'LatticeGauge.Multiscale.pullbackGauge_constrainedGreen_eq_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pullbackGauge_constrainedGreen_eq_curved_witness
