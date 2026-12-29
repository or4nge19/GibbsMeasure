/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainHessianDecay

/-!
# The Green function of the `1`-forms of a domain from bounds on the torus

T. Bałaban, CMP 99 (1985), 389: the first inequality of (3.46) (p. 398) for the operator of a
domain `Ω₀`, read as the compression to the bonds of `Ω₀` of a torus operator `T + E_P - Ξ`. The
coercivity of the torus operator and a block Schur bound of its mass part give the Combes–Thomas
bound of the compression for every matrix `Ξ`; at `Ξ = 0`, with the bounds of
`MultiscaleDomainHessianDecay`, this is (3.46) under (3.35) on `Ω₀` only.

* `torusHessianMatrixOn_sub_add_eq_submatrix_univ`: the operator of a domain minus `Ξ` is a
  compression of a torus operator;
* `exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_sub_le_of_bounds`: the decay of its
  inverse from the coercivity and the mass bound on the torus;
* `exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_le_of_mem`: the first inequality of
  (3.46) for `G = (Δ_a↾Ω₀)⁻¹` from the regularity on `Ω₀` only.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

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
/-- **The operator of a domain minus `Ξ` is a compression of a torus operator**: for plaquettes
`P` and a matrix `Ξ`, `(H_P - Ξ + D R Dᴴ + Qᴴ W Q)↾S` on `S ⊇ Ω₁` is the compression to the bonds
of `S` of `T + (H_P - ½ Cᴴ C - Ξ)`, `T` the operator of the torus at the same averages
(`multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ'`). -/
theorem torusHessianMatrixOn_sub_add_eq_submatrix_univ {L N K k : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω)
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {a γ : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hQ' : IsCellAverage L k Ω (𝒰 U)
      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
        (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a γ)
    (hK : ∀ S : Finset (ι → ZMod (towerSize L N K)), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      IsUnit (cornerGreenSq S L k Ω (𝒰 U)
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a))
    (S : Finset (ι → ZMod (towerSize L N K))) (hS : Ω 1 ⊆ S)
    (hsep : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y)
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))))
    (QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQT : QT = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))))
    (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) :
    (torusHessianMatrixOn b τᵣ P U - Ξ +
      (torusDiffMatrix (𝒰 U)).submatrix id
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
        multiscaleLandauProjection S L k Ω (𝒰 U)
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a *
        ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
      Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
      (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
      (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) =
      (multiscaleOneFormOperator univ L k Ω (𝒰 U)
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) QT a +
        (torusHessianMatrixOn b τᵣ P U -
          ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ).submatrix Subtype.val
              Subtype.val).submatrix
        (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ))
        (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) := by
  have e1 : (torusHessianMatrixOn b τᵣ
        P U - Ξ +
      (torusDiffMatrix (𝒰 U)).submatrix id
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
        multiscaleLandauProjection S L k Ω (𝒰 U)
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a *
        ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
      Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
      Subtype.val Subtype.val =
      multiscaleOneFormOperator S L k Ω (𝒰 U)
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) Q a +
        (torusHessianMatrixOn b τᵣ
            P U -
          ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ).submatrix Subtype.val Subtype.val := by
    ext i j
    simp only [multiscaleOneFormOperator, Matrix.add_apply, Matrix.sub_apply, submatrix_apply]
    ring
  rw [e1]
  exact multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ' b
    (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb) hgeom F U ha
    hγ hQ' hK S hS hsep Q hQ QT hQT _

open scoped Matrix.Norms.L2Operator in
/-- **The decay of the inverse of the operator of the domain minus a matrix `Ξ` from bounds on
the torus**: for every coercivity constant `C`, rate `ν` and bound `m₀` there are `K₀, t > 0`,
`ϱ₀` and `ε₁ > 0` such that, under the hypotheses of
`exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_le_of_mem` without the volume, every
matrix `Ξ` with `T + E_P - Ξ` coercive with constant `C` on the torus and `𝒩_ν(ℓ M ℓ) ≤ m₀` for its
mass part `M = Qᴴ W Q - X (1 - R) Xᴴ + E_P - Ξ` gives `(H_P - Ξ + D R Dᴴ + Qᴴ W Q)↾S` invertible
with blocks of `ℓ⁻¹ Δ⁻¹ ℓ⁻¹` at most `K₀ e^{-t D(y, z)}` (the Combes–Thomas bound of the
compression, as in that theorem). -/
theorem exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_sub_le_of_bounds [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) {C ν m₀ : ℝ} (hC : 0 < C)
    (hν : 0 < ν) (hm₀ : 0 ≤ m₀) :
    ∃ K₀ t : ℝ, 0 < K₀ ∧ 0 < t ∧ ∃ ϱ₀ ε₁ : ℝ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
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
      ∀ QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (QT = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          C * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω (𝒰 U)
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
              QT a +
            (torusHessianMatrixOn b τᵣ
                (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                  ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                    l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
              ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ).submatrix Subtype.val
                Subtype.val) *ᵥ v))) →
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (layerScale L k Ω q.1.1 : ℂ)) *
          (QTᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ×
              κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * QT -
            (torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            (1 - multiscaleLandauProjection univ L k Ω (𝒰 U)
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a) *
            ((torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ +
            (torusHessianMatrixOn b τᵣ
                (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                  ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                    l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
              ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ)) *
          diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω q.1.1 : ℂ))) : ℝ) ≤ m₀ →
      IsUnit ((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U - Ξ +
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
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)) ∧
      ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
          (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            ((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U - Ξ +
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
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ *
            diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          K₀ * Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, _CK, ϱ₆, ε₆, hγ, -, hε₆, H6⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near (ι := ι)
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb) hCad
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = ε₆ := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; exact hε₆
  have hε₁6 : ε₁ ≤ ε₆ := le_of_eq hε₁def
  obtain ⟨κ₀, hκ₀def⟩ : ∃ κ₀ : ℝ,
      κ₀ = (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * (ε₁ + 2) := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ₀ := by rw [hκ₀def]; exact mul_nonneg hCad (by linarith)
  obtain ⟨Bt, hBtdef⟩ : ∃ Bt : ℝ, Bt = 2 * Fintype.card ι * Real.exp 1 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ +
      Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) * m₀ := ⟨_, rfl⟩
  have hBt : 0 ≤ Bt := by
    rw [hBtdef]
    exact add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) hκ₀))
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) hm₀)
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = min (1 / 2) (min (ν / 2) (C⁻¹ / 4 / (Bt + 1))) := ⟨_, rfl⟩
  have hCi : 0 < C⁻¹ / 4 / (Bt + 1) := div_pos (div_pos (inv_pos.2 hC) four_pos) (by linarith)
  have ht0 : 0 < t := by
    rw [htdef]
    exact lt_min (by norm_num) (lt_min (by linarith) hCi)
  have ht1 : t ≤ 1 / 2 := by rw [htdef]; exact min_le_left _ _
  have htν : t ≤ ν / 2 := by rw [htdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have htB : t ≤ C⁻¹ / 4 / (Bt + 1) := by
    rw [htdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hbud : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
      t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ C⁻¹ / 4 := by
    have htt : t ^ 2 ≤ t := by nlinarith only [ht0, ht1]
    have hd : (0 : ℝ) ≤ 2 * Fintype.card ι * Real.exp 1 := by positivity
    have hle : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
        4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ t * Bt := by
      rw [hBtdef]
      nlinarith only [mul_le_mul_of_nonneg_left htt hd]
    have hB1 : 0 < Bt + 1 := by linarith
    have h2 : t * Bt ≤ C⁻¹ / 4 / (Bt + 1) * Bt := mul_le_mul_of_nonneg_right htB hBt
    have h3 : C⁻¹ / 4 / (Bt + 1) * Bt ≤ C⁻¹ / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hB1]
      nlinarith only [hCi, hB1, hBt, div_pos (inv_pos.2 hC) four_pos]
    linarith only [hle, h2, h3]
  obtain ⟨rP, hrPdef⟩ : ∃ rP : ℝ, rP = 4 * ((Fintype.card ι : ℝ) + 1) * L := ⟨_, rfl⟩
  refine ⟨2 * C * Real.exp (2 * Fintype.card ι * t), t,
    mul_pos (mul_pos two_pos hC) (Real.exp_pos _), ht0,
    max ϱ₆ (rP * L + 4), ε₁, hε₁,
    fun N K _ k Ω o hkK hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q hQ QT hQT Ξ h3 hM ↦ ?_⟩
  have hϱ6 : ϱ₆ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱP : rP * L + 4 ≤ ϱ := (le_max_right _ _).trans hϱ
  have hrP0 : 0 ≤ rP * L := by rw [hrPdef]; positivity
  have hϱ1 : (1 : ℝ) < ϱ := by linarith only [hϱP, hrP0]
  have hsep6 : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₆ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hϱ6 (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq (𝒰 U)
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) QT a
    (torusHessianMatrixOn b τᵣ
        (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
      ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ)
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
  have hCT := isUnit_and_blockNorm_scale_inv_mul_inv_submatrix_multiscaleOneFormOperator_add_le
    h3 hC hId hgeom (fun x μ ↦ layer_add_single_le hgeom hsep hϱ1.le x μ) hκ₀ hUall hν hM
    ht0.le ht1 htν hbud S
  have hnear : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱP hp hl)⟩)
  have hK6 := H6 N K k Ω hgeom hkK hsep6 o ho ho' F hF U ε₁ hε₁.le hε₁6 rP hrPdef.ge hnear
  rw [torusHessianMatrixOn_sub_add_eq_submatrix_univ b τ htr hb hgeom F U ha.le hγ hK6.1
    (fun S' hS' ↦ (hK6.2 S' hS').1) S hS (fun x hx y hy ↦ by
      have h1 : (1 : ℝ) < ϱ := hϱ1
      exact_mod_cast h1.trans (hsepS x hx y hy)) _ Q hQ QT hQT Ξ]
  exact hCT

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99 (1985),
389, p. 396); `Sᶜ` farther than `ϱ` from `Ω₁`. READINGS, as in
`exists_sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_towerLevelLineSum_on_of_mem`: (3.35) in its
plaquette form; the line sums the carrier's block-sum averages; the volume hypotheses and `L ≥ 3`;
`(L^j η)²` written `ℓ(y) ℓ(z)` and `layerDist` for `d(y, y')` (p. 398).

**The Green function of the `1`-forms of `Ω₀` decays, from the regularity on `Ω₀` only**
(the first inequality of (3.46), p. 398, for `G = (Δ_a↾Ω₀)⁻¹`, `Δ_a↾Ω₀` the operator of (3.27)
at the Hessian of the action of the plaquettes of `Ω₀`, CMP 102 (1985), 277, (5)): there are
`K₀, t > 0`, `ϱ₀`, `ε₁ > 0` and `ν₀`, bound before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, `Q`,
such that `Δ = (H_P + D R Dᴴ + Qᴴ W Q)↾S` is invertible and the blocks of `ℓ⁻¹ Δ⁻¹ ℓ⁻¹` between
the cells of the corners `y`, `z` are at most `K₀ e^{-t D(y, z)}` whenever
`‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²` on the plaquettes `p` of `P`, those each link of which has an end in
`S`. -/
theorem exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_le_of_mem [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₀ t : ℝ, 0 < K₀ ∧ 0 < t ∧ ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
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
      IsUnit ((torusHessianMatrixOn b τᵣ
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
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)) ∧
      ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
          (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            ((torusHessianMatrixOn b τᵣ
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
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ *
            diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          K₀ * Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)) := by
  obtain ⟨C, ϱ₃, ε₃, hC, hε₃, H3⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_mem b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨ν, m₀, ϱ₄, ε₄, ν₄, hν, hm₀, hε₄, H4⟩ :=
    exists_blockSchurNorm_scale_oneFormMass_add_le_of_mem b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨K₀, t, hK₀, ht, ϱ₀, ε₀, hε₀, HA⟩ :=
    exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_sub_le_of_bounds b τ htr hb
      (ι := ι) (κ := κ) hL ha hC hν hm₀
  refine ⟨K₀, t, hK₀, ht, max ϱ₀ (max ϱ₃ ϱ₄), min ε₀ (min ε₃ ε₄), ν₄,
    lt_min hε₀ (lt_min hε₃ hε₄),
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q hQ ↦ ?_⟩
  have hϱ0 : ϱ₀ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ3 : ϱ₃ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ4 : ϱ₄ ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hε0 : min ε₀ (min ε₃ ε₄) ≤ ε₀ := min_le_left _ _
  have hε3 : min ε₀ (min ε₃ ε₄) ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : min ε₀ (min ε₃ ε₄) ≤ ε₄ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨QT, hQT⟩ : ∃ QT : Matrix
      (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      QT = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) := ⟨_, rfl⟩
  have h3 := H3 N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ3 hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε3 (sq_nonneg _))) QT hQT
  have hM := H4 N K hNν k Ω o hkK hgeom ho ho' ϱ hϱ4 hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε4 (sq_nonneg _))) QT hQT
  have key := HA N K k Ω o hkK hgeom ho ho' ϱ hϱ0 hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε0 (sq_nonneg _))) Q hQ QT hQT 0
    (fun v ↦ by simpa only [sub_zero] using h3 v) (by simpa only [sub_zero] using hM)
  simpa only [sub_zero] using key

end Domain

/-- info:
'LatticeGauge.Multiscale.torusHessianMatrixOn_sub_add_eq_submatrix_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.torusHessianMatrixOn_sub_add_eq_submatrix_univ

/-- info:
'LatticeGauge.Multiscale.exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_sub_le_of_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_sub_le_of_bounds

/-- info:
'LatticeGauge.Multiscale.exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_le_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_le_of_mem

end LatticeGauge.Multiscale
