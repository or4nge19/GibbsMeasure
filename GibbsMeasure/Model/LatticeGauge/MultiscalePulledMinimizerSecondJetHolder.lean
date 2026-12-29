/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerSecondJetValue
public import GibbsMeasure.Model.LatticeGauge.MultiscaleMinimizerSecondJet
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeDefectSecondJetHolder

/-!
# The transported Hölder bounds of the source and of the solution at `Δ_a - Δ^{(2)}`

T. Bałaban, CMP 99 (1985), 389. With `Ξ` the matrix of the second jets of the averages at a small
real multiplier, `𝒲₁ = (H - Ξ) D G′⁻¹ R` and `Θ₁ = 𝒲₁ᴴ A - 𝒲₁ᴴ G̃₁ 𝒲₁`, this file bounds on the
whole torus, in the transported Hölder norm, the source `𝒲₁ᴴ H₁m e_c` of the correction of the
columns of the print's `H₁` ((3.129)) and the solutions of `u = s + Θ₁ u`: the inputs of the
covariant differences of the correction in the gradient entry of (3.133).

* `exists_norm_pathHolonomy_sub_le_of_eq_add_hessianCurlDefect_sub`: the value and the transported
  Hölder bound of the solution, from those of the source;
* `exists_norm_pathHolonomy_gaugeDefect_sub_conjTranspose_column_le`: the
  transported Hölder bound of `𝒲₁ᴴ H₁m e_c`;
* `pathHolonomy_gaugeDefect_sub_conjTranspose_column_curved_witness`: the hypotheses
  of the second together at a curved background with a nonvanishing real multiplier.

Readings as in `MultiscalePulledMinimizerSecondJetValue`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.111)–(3.138), pp. 417–423.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- The constant of the transported Hölder bound of the solution is monotone: with
`0 ≤ ε_J ≤ ε_J*`, `0 ≤ B_φ ≤ B_*`, `A' ≥ 0`, nonnegative constants and
`C₃ + T (C₄ ε_J* + C₅ X C_Ξ B_*) ≤ K`, the bound of the solution at `e = C_Ξ B_φ` is at most
`(A₁ + (2 C₆ K ε_J + 2 C₇ C_Ξ K B_φ) A') a b c`. -/
theorem add_mul_holderBound_le {A₁ C₆ C₇ C₃ C₄ C₅ T X CΞ εJ εJs Bφ Bs A' K a b c : ℝ}
    (hC₆ : 0 ≤ C₆) (hC₇ : 0 ≤ C₇) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅) (hT : 0 ≤ T) (hX : 0 ≤ X)
    (hCΞ : 0 ≤ CΞ) (hεJ : 0 ≤ εJ) (hεJs : εJ ≤ εJs) (hBφ : 0 ≤ Bφ) (hBs : Bφ ≤ Bs)
    (hA' : 0 ≤ A') (hK : C₃ + T * (C₄ * εJs + C₅ * (X * (CΞ * Bs))) ≤ K) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (A₁ + (C₆ * εJ + C₇ * (CΞ * Bφ)) *
        ((C₃ + T * (C₄ * εJ + C₅ * (X * (CΞ * Bφ)))) * (2 * A'))) * a * b * c ≤
      (A₁ + (2 * C₆ * K * εJ + 2 * C₇ * CΞ * K * Bφ) * A') * a * b * c := by
  have h1 : C₄ * εJ + C₅ * (X * (CΞ * Bφ)) ≤ C₄ * εJs + C₅ * (X * (CΞ * Bs)) :=
    add_le_add (mul_le_mul_of_nonneg_left hεJs hC₄) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBs hCΞ) hX) hC₅)
  have h2 : C₃ + T * (C₄ * εJ + C₅ * (X * (CΞ * Bφ))) ≤ K :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hT)).trans hK
  have h3 : 0 ≤ C₆ * εJ + C₇ * (CΞ * Bφ) :=
    add_nonneg (mul_nonneg hC₆ hεJ) (mul_nonneg hC₇ (mul_nonneg hCΞ hBφ))
  have h4 : (C₆ * εJ + C₇ * (CΞ * Bφ)) *
      ((C₃ + T * (C₄ * εJ + C₅ * (X * (CΞ * Bφ)))) * (2 * A')) ≤
      (2 * C₆ * K * εJ + 2 * C₇ * CΞ * K * Bφ) * A' :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (mul_nonneg zero_le_two hA'))
      h3).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl h4) ha) hb) hc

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

open scoped Matrix.Norms.L2Operator in
/-- **The solutions of `u = s + Θ₁ u` on the whole torus, in the value and the transported Hölder
norms, at every power `p` of the scale**: for `L ≥ 3`, `a > 0`, every integer `p` with
`|p - 1| ≤ 3` and `β₀ < 1` there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are
`C₆, C₇ ≥ 0`, `B_* > 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the
depth, the geometry, the separation, the background and the multiplier, such that, under the
hypotheses of `exists_norm_wardCorrection_hessianCurlDefect_sub_le_zpow` at `p`, every solution
has `‖u(z)‖ ≤ 2 A' ℓ(z)^p e^{-(μ/256) D(z, c₀)}` and, if the transported differences of `s` along
the words `w` of length at most `ℓ(y)` are at most
`A₁ ℓ(y)^p (|w| / ℓ(y))^β e^{-(μ/256) D(y, c₀)}`, `0 ≤ β ≤ β₀`, those of `u` are at most
`(A₁ + (C₆ ε_J + C₇ B_φ) A') ℓ(y)^p (|w| / ℓ(y))^β e^{-(μ/256) D(y, c₀)}`. Proof:
`IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub_sub` and
`IsUniformAveragingFrame.exists_norm_pathHolonomy_le_of_eq_add_gaugeDefect_sub_sub` at the contour
frame and `p`, `R = 2 (d + 1) L`, with their hypotheses discharged as in
`exists_norm_wardCorrection_hessianCurlDefect_sub_le_zpow`, and `add_mul_holderBound_le`. -/
theorem exists_norm_pathHolonomy_sub_le_of_eq_add_hessianCurlDefect_sub_zpow [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) (hp : (p - 1).natAbs ≤ 3) {β₀ : ℝ} (hβ₀ : β₀ < 1) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₆ C₇ Bs εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₆ ∧ 0 ≤ C₇ ∧ 0 < Bs ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
      0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          (((torusHessianMatrix b τᵣ W - Ξ)
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                          contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ ((multiscaleLandauProjection univ L k Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                    contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          (((torusHessianMatrix b τᵣ W - Ξ) *
                            torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                (((torusHessianMatrix b τᵣ W - Ξ)
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                            contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        (∀ z : ι → ZMod (towerSize L N K), ‖euclideanField u z‖ ≤
          2 * A' * layerScale L k Ω z ^ p *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) ∧
        ∀ (A₁ β : ℝ), 0 ≤ β → β ≤ β₀ →
        (∀ (y : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
          (w.length : ℝ) ≤ layerScale L k Ω y →
          ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
                (fun l ↦ 𝒜 (W l)) y w :
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (euclideanField s (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) y w)) -
            euclideanField s y‖ ≤
          A₁ * layerScale L k Ω y ^ p * ((w.length : ℝ) / layerScale L k Ω y) ^ β *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ (y : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
          (w.length : ℝ) ≤ layerScale L k Ω y →
          ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
                (fun l ↦ 𝒜 (W l)) y w :
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (euclideanField u (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) y w)) -
            euclideanField u y‖ ≤
          (A₁ + (C₆ * εJ + C₇ * Bφ) * A') * layerScale L k Ω y ^ p *
            ((w.length : ℝ) / layerScale L k Ω y) ^ β *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀)) := by
  have hL2 : 2 ≤ L := by omega
  have hL0 : 0 < L := by omega
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  refine (hΦ.exists_norm_pathHolonomy_le_of_eq_add_gaugeDefect_sub_sub b
    (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hL2 ha
    (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) (Nat.cast_nonneg _) p hβ₀).elim
    fun C₁ h ↦ h.elim fun C₂ h ↦ h.elim fun C₃ h ↦ h.elim fun C₄ h ↦ h.elim fun C₅ h ↦
      h.elim fun C₆ h ↦ h.elim fun C₇ h ↦ h.elim fun lam₀ h ↦ h.elim fun ϱ₀ h ↦
        h.elim fun ε₂ h ↦ h.elim fun ν₀ h4 ↦ ?_
  have hC₁ := h4.1
  have hC₂ := h4.2.1
  have hC₃ := h4.2.2.1
  have hC₄ := h4.2.2.2.1
  have hC₅ := h4.2.2.2.2.1
  have hC₆ := h4.2.2.2.2.2.1
  have hC₇ := h4.2.2.2.2.2.2.1
  have hlam₀ := h4.2.2.2.2.2.2.2.1
  have hε₂ := h4.2.2.2.2.2.2.2.2.1
  have H4 := h4.2.2.2.2.2.2.2.2.2
  refine (hΦ.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub_sub b
    (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hL2 ha
    (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) (Nat.cast_nonneg _) p).elim
    fun D₁ h ↦ h.elim fun D₂ h ↦ h.elim fun _D₃ h ↦ h.elim fun _D₄ h ↦ h.elim fun D₅ h ↦
      h.elim fun lam₁ h ↦ h.elim fun ϱ₃ h ↦ h.elim fun ε₃ h ↦ h.elim fun ν₃ h5 ↦ ?_
  have hD₁ := h5.1
  have hD₂ := h5.2.1
  have hD₅ := h5.2.2.2.2.1
  have hlam₁ := h5.2.2.2.2.2.1
  have hε₃ := h5.2.2.2.2.2.2.1
  have H5 := h5.2.2.2.2.2.2.2
  obtain ⟨_KQ, CΞ, -, hCΞ, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, H7q⟩ := H7 1 one_pos
  obtain ⟨μ₃, hμ₃, H3⟩ :=
    exists_norm_constrainedGreen_mulVec_hessianCurlDefect_sub_le_zpow b τ htr hb
      (ι := ι) (κ := κ) hL ha
  refine ⟨min μ₃ (min (256 * lam₀) (256 * lam₁)),
    lt_min hμ₃ (lt_min (by positivity) (by positivity)), fun μ hμ hμ₀ ↦ ?_⟩
  obtain ⟨C, Bs₃, εs₃, ϱs₃, νs₃, hC0, hBs₃, hεs₃, H3'⟩ :=
    H3 μ hμ (hμ₀.trans (min_le_left _ _))
  have hμl : μ / 8 / 32 ≤ lam₀ := by
    linarith only [hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hμl₁ : μ / 8 / 32 ≤ lam₁ := by
    linarith only [hμ₀.trans ((min_le_right _ _).trans (min_le_right _ _))]
  have hCG : 0 ≤ C * (L : ℝ) ^ (p - 1).natAbs :=
    mul_nonneg hC0 (pow_nonneg (Nat.cast_nonneg L) _)
  have hX : 0 ≤ Real.exp ((μ / 8 / 32 + μ / 8 / 32) * Fintype.card ι) *
      (C * (L : ℝ) ^ (p - 1).natAbs) := mul_nonneg (Real.exp_pos _).le hCG
  obtain ⟨eJ, eB, heJ, heB, HJ⟩ := exists_pos_forall_add_mul_sq_mul_add_le_half hC₁ hC₂ hC₅ hX
    (Real.exp_pos (μ / 8 / 32 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L))).le hCΞ
  obtain ⟨fJ, fB, hfJ, hfB, HJ'⟩ := exists_pos_forall_add_mul_sq_mul_add_le_half hD₁ hD₂ hD₅ hX
    (Real.exp_pos (μ / 8 / 32 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L))).le hCΞ
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = C₃ + Real.exp ((μ / 8 / 32 + μ / 8 / 32) * Fintype.card ι) *
      (C * (L : ℝ) ^ (p - 1).natAbs) * (C₄ * min eJ fJ + C₅ *
        (Real.exp (μ / 8 / 32 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L)) *
          (CΞ * min Bs₃ (min eB fB)))) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K₀ := by
    rw [hK₀]
    exact add_nonneg hC₃ (mul_nonneg hX (add_nonneg (mul_nonneg hC₄ (le_min heJ.le hfJ.le))
      (mul_nonneg hC₅ (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg hCΞ (le_min hBs₃.le (le_min heB.le hfB.le)))))))
  refine ⟨2 * C₆ * K₀, 2 * C₇ * CΞ * K₀, min Bs₃ (min eB fB), min ε₂ (min ε₃ (min εs₃ α₁)),
    min eJ fJ, max ϱ₀ (max ϱ₃ (max ϱs₃ ϱ₂)), max ν₀ (max ν₃ (max νs₃ ν₁)),
    mul_nonneg (mul_nonneg zero_le_two hC₆) hK0,
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC₇) hCΞ) hK0,
    lt_min hBs₃ (lt_min heB hfB), lt_min hε₂ (lt_min hε₃ (lt_min hεs₃ hα₁)), lt_min heJ hfJ,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb φm Bφ hBφ0 hBφs
      hφ hφr Ξ hΞ c₀ u s A' hu hs ↦ ?_⟩
  have hεJs' := hεJs
  have hBφs' := hBφs
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs hBφs hεJs
  obtain ⟨hϱ₀, hϱ₃, hϱs₃, hϱ₂⟩ := hϱ
  obtain ⟨hN₀, hN₃, hNs₃, hN₁⟩ := hN
  obtain ⟨hε₂', hε₃', hεs₃', hα⟩ := hεs
  obtain ⟨hB₃, hBe, hBf⟩ := hBφs
  obtain ⟨hJe, hJf⟩ := hεJs
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱ₀ (pow_nonneg (Nat.cast_nonneg L) j))
      (hsep j hj hjk x hx y hy)
  have hsep₃ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₃ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱ₃ (pow_nonneg (Nat.cast_nonneg L) j))
      (hsep j hj hjk x hx y hy)
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hα (sq_nonneg _))
  have hA0 : 0 ≤ A' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans ((hs c₀).trans_eq
    (mul_assoc _ _ _))) (mul_pos (zpow_pos (layerScale_pos hL0 c₀) _) (Real.exp_pos _))
  subst hΞ
  have Hc := H7q N K k Ω hgeom hkK hN₁ ϱ hϱ₂ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 _ rfl
  have key₁ := H5 N K k Ω hgeom hkK (Nat.zero_le _) hN₃ hsep₃
    univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W ε hε0 hε₃' hW εJ hεJ hJ c₀ _
    (C * (L : ℝ) ^ (p - 1).natAbs) (μ / 8 / 32) hCG
    (div_nonneg (div_nonneg hμ.le (by norm_num)) (by norm_num)) hμl₁
    (fun f B r₁ hr₁ hf x' ν' ↦ H3' N K k Ω hgeom hkK hNs₃ ϱ hϱs₃ hsep W ε hε0 hεs₃' hW Qb hQb φm
      Bφ hBφ0 hB₃ hφ hφr _ rfl (p - 1) hp c₀ f B r₁ hr₁ hf x' ν')
    _ (CΞ * Bφ) (Hc.2.2.2.2.2 φm hφr) (mul_nonneg hCΞ hBφ0) (Hc.2.2.2.2.1 φm Bφ hBφ0 hφ)
    (HJ' εJ Bφ hεJ hJf hBφ0 hBf) u s A' hu hs
  refine ⟨key₁.1, fun A₁ β hβ hββ₀ hH y w hw ↦ ?_⟩
  have key := H4 N K k Ω hgeom hkK (Nat.zero_le _) hN₀ hsep₀
    univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W ε hε0 hε₂' hW εJ hεJ hJ c₀ _
    (C * (L : ℝ) ^ (p - 1).natAbs) (μ / 8 / 32) hCG
    (div_nonneg (div_nonneg hμ.le (by norm_num)) (by norm_num)) hμl
    (fun f B r₁ hr₁ hf x' ν' ↦ H3' N K k Ω hgeom hkK hNs₃ ϱ hϱs₃ hsep W ε hε0 hεs₃' hW Qb hQb φm
      Bφ hBφ0 hB₃ hφ hφr _ rfl (p - 1) hp c₀ f B r₁ hr₁ hf x' ν')
    _ (CΞ * Bφ) (Hc.2.2.2.2.2 φm hφr) (mul_nonneg hCΞ hBφ0) (Hc.2.2.2.2.1 φm Bφ hBφ0 hφ)
    (HJ εJ Bφ hεJ hJe hBφ0 hBe) u s A' hu hs A₁ β hβ hββ₀ hH y w hw
  exact key.trans (add_mul_holderBound_le hC₆ hC₇ hC₄ hC₅ hX (Real.exp_pos _).le hCΞ hεJ hεJs'
    hBφ0 hBφs' hA0 hK₀.ge (zpow_nonneg (layerScale_pos hL0 y).le _)
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (layerScale_pos hL0 y).le) β)
    (Real.exp_pos _).le)

open scoped Matrix.Norms.L2Operator in
/-- **The solutions of `u = s + Θ₁ u` on the whole torus, in the value and the transported Hölder
norms**: for `L ≥ 3`, `a > 0` and `β₀ < 1` there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀`
there are `C₆, C₇ ≥ 0`, `B_* > 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, bound before the
volume, the depth, the geometry, the separation, the background and the multiplier, such that,
under the hypotheses of `exists_norm_wardCorrection_hessianCurlDefect_sub_le`, every solution has
`‖u(z)‖ ≤ 2 A' ℓ(z)⁻¹ e^{-(μ/256) D(z, c₀)}` and, if the transported differences of `s` along the
words `w` of length at most `ℓ(y)` are at most `A₁ ℓ(y)⁻¹ (|w| / ℓ(y))^β e^{-(μ/256) D(y, c₀)}`,
`0 ≤ β ≤ β₀`, those of `u` are at most
`(A₁ + (C₆ ε_J + C₇ B_φ) A') ℓ(y)⁻¹ (|w| / ℓ(y))^β e^{-(μ/256) D(y, c₀)}`: the case `p = -1`
of `exists_norm_pathHolonomy_sub_le_of_eq_add_hessianCurlDefect_sub_zpow`. -/
theorem exists_norm_pathHolonomy_sub_le_of_eq_add_hessianCurlDefect_sub [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    {β₀ : ℝ} (hβ₀ : β₀ < 1) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₆ C₇ Bs εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₆ ∧ 0 ≤ C₇ ∧ 0 < Bs ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
      0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          (((torusHessianMatrix b τᵣ W - Ξ)
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                          contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ ((multiscaleLandauProjection univ L k Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                    contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          (((torusHessianMatrix b τᵣ W - Ξ) *
                            torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                (((torusHessianMatrix b τᵣ W - Ξ)
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                            contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ (-1 : ℤ) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        (∀ z : ι → ZMod (towerSize L N K), ‖euclideanField u z‖ ≤
          2 * A' * layerScale L k Ω z ^ (-1 : ℤ) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) ∧
        ∀ (A₁ β : ℝ), 0 ≤ β → β ≤ β₀ →
        (∀ (y : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
          (w.length : ℝ) ≤ layerScale L k Ω y →
          ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
                (fun l ↦ 𝒜 (W l)) y w :
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (euclideanField s (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) y w)) -
            euclideanField s y‖ ≤
          A₁ * layerScale L k Ω y ^ (-1 : ℤ) * ((w.length : ℝ) / layerScale L k Ω y) ^ β *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ (y : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
          (w.length : ℝ) ≤ layerScale L k Ω y →
          ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
                (fun l ↦ 𝒜 (W l)) y w :
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (euclideanField u (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) y w)) -
            euclideanField u y‖ ≤
          (A₁ + (C₆ * εJ + C₇ * Bφ) * A') * layerScale L k Ω y ^ (-1 : ℤ) *
            ((w.length : ℝ) / layerScale L k Ω y) ^ β *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀)) := by
  exact exists_norm_pathHolonomy_sub_le_of_eq_add_hessianCurlDefect_sub_zpow b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj (-1) (by decide) hβ₀

open scoped Matrix.Norms.L2Operator in
/-- **The transported Hölder bound of the source `𝒲₁ᴴ H₁m e_c` on the whole torus, at every small
rate**: for `L ≥ 3`, `a > 0` and `β₀ < 1` there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀`
there are `C_H, C_H′ ≥ 0`, `B_* > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the
depth, the geometry, the separation, the background and the multiplier, such that under the
hypotheses of `exists_rate_norm_gaugeDefect_sub_conjTranspose_constrainedMinimizer_sub_le`
`‖T_w s(z_w) - s(z)‖ ≤ (C_H ε_J + C_H′ B_φ) m_c^{-d} ℓ(z)⁻¹ (|w| / ℓ(z))^β e^{-(μ/256) D(z, a_c)}`,
`s = 𝒲₁ᴴ H₁m e_c`, for every word `w` of length at most `ℓ(z)` and every `0 ≤ β ≤ β₀`. Proof:
`IsUniformAveragingFrame.exists_norm_pathHolonomy_gaugeDefect_sub_zpow_le` at the contour frame,
`q = 0`, `R = 2 (d + 1) L`, on the value of `H₁m e_c`
(`exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_sub_le`), with `Ξ` Hermitian and
in the sup form by conclusions (5), (6) of `exists_towerLevelLineSum_rows_of_plaquette`. -/
theorem exists_norm_pathHolonomy_gaugeDefect_sub_conjTranspose_column_le
    [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    {β₀ : ℝ} (hβ₀ : β₀ < 1) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ CH CH' Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ CH ∧ 0 ≤ CH' ∧ 0 < Bs ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
        0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
      ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
        Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) →
      ∀ (c₁ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L
          k Ω × κ) (z : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        (w.length : ℝ) ≤ layerScale L k Ω z → ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) z w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (euclideanField (fun v : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          (((torusHessianMatrix b τᵣ W - Ξ)
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun b' ↦
            ((constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c
                    z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
                (Qb.submatrix id
                  (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                  (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
                Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨v, mem_univ _⟩)
              (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) z w)) -
          euclideanField (fun v : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          (((torusHessianMatrix b τᵣ W - Ξ)
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun b' ↦
            ((constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c
                    z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
                (Qb.submatrix id
                  (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                  (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
                Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨v, mem_univ _⟩) z‖ ≤
          (CH * εJ + CH' * Bφ) * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            layerScale L k Ω z ^ (-1 : ℤ) * ((w.length : ℝ) / layerScale L k Ω z) ^ β *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z
              (if layer k Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
                else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hL2 : 2 ≤ L := by omega
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨_KQ, CΞ, -, hCΞ, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, H7q⟩ := H7 1 one_pos
  obtain ⟨lam₁, C, hlam₁, hC₁, Bs₁, εs₁, ϱs₁, νs₁, hBs₁, hεs₁, H1⟩ :=
    exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_sub_le b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨C₁, C₂, lam₀, ϱ₀, ε₂, ν₀, hC₁', hC₂, hlam₀, hε₂, H2⟩ :=
    hΦ.exists_norm_pathHolonomy_gaugeDefect_sub_zpow_le b
      (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hL2 ha
      (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) (Nat.cast_nonneg _) 0 hβ₀
  refine ⟨min (256 * lam₀) (256 * lam₁), lt_min (by positivity) (by positivity),
    fun μ hμ hμ₀ ↦ ?_⟩
  have hr0 : 0 ≤ μ / 8 / 32 := by positivity
  have hr₀ : μ / 8 / 32 ≤ lam₀ := by linarith only [hμ₀.trans (min_le_left _ _)]
  have hr₁ : μ / 8 / 32 ≤ lam₁ := by linarith only [hμ₀.trans (min_le_right _ _)]
  refine ⟨C₁ * (C * Real.exp (μ / 8 / 32 * Fintype.card ι)),
    C₂ * CΞ * (C * Real.exp (μ / 8 / 32 * Fintype.card ι)), Bs₁, min εs₁ (min ε₂ α₁),
    max ϱs₁ (max ϱ₀ ϱ₂), max νs₁ (max ν₀ ν₁),
    mul_nonneg hC₁' (mul_nonneg hC₁ (Real.exp_pos _).le),
    mul_nonneg (mul_nonneg hC₂ hCΞ) (mul_nonneg hC₁ (Real.exp_pos _).le), hBs₁,
    lt_min hεs₁ (lt_min hε₂ hα₁),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hJ Qb hQb φm Bφ hBφ0 hBφs hφ
      hφr Ξ hΞ c₁ z w hw β hβ hββ₀ ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs
  obtain ⟨hϱs₁, hϱ₀, hϱ₂⟩ := hϱ
  obtain ⟨hN₁, hN₀, hN₇⟩ := hN
  obtain ⟨hε₁, hε₂', hα⟩ := hεs
  have hs1 : √(∑ r, ‖(Pi.single c₁ 1 : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L
      k Ω × κ → ℂ) r‖ ^ 2) = 1 := by
    rw [Fintype.sum_eq_single c₁ fun r hr ↦ by
        rw [Pi.single_eq_of_ne hr, norm_zero, zero_pow two_ne_zero],
      Pi.single_eq_same, norm_one, one_pow, Real.sqrt_one]
  have H1' := H1 N K k Ω hgeom hkK hN₁ ϱ hϱs₁ hsep W ε hε0 hε₁ hW Qb hQb φm Bφ hBφ0 hBφs hφ hφr
    Ξ hΞ c₁.1 (Pi.single c₁ 1) (fun r hr ↦ Classical.byContradiction fun h ↦
      hr (Pi.single_eq_of_ne (fun e ↦ h (congrArg Prod.fst e)) 1))
  have hm : 0 ≤ (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)
  have hv : ∀ y : (ι → ZMod (towerSize L N K)) × ι,
      ‖euclideanField (fun b' ↦
        ((constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c
              z 𝒜)) Qb a +
          (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c₁ 1)
          ⟨b', Or.inl (mem_univ _)⟩) y‖ ≤
        C * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (μ / 8 / 32 * Fintype.card ι) * layerScale L k Ω y.1 ^ (0 : ℤ) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y.1
            (if layer k Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
              else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L N K))))) := fun y ↦ by
    refine ((H1' y.1 y.2).trans_eq (by rw [hs1, mul_one])).trans ?_
    refine (mul_le_mul_of_nonneg_left (exp_neg_mul_layerDist_layerCorner_le hgeom hr0 hr₁ y.1 _)
      (mul_nonneg hC₁ hm)).trans_eq ?_
    rw [zpow_zero]
    ring
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱ₀ (pow_nonneg (Nat.cast_nonneg L) j))
      (hsep j hj hjk x hx y hy)
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hα (sq_nonneg _))
  subst hΞ
  have Hc := H7q N K k Ω hgeom hkK hN₇ ϱ hϱ₂ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 _ rfl
  have key := H2 N K k Ω hgeom hkK (Nat.zero_le _) hN₀ hsep₀ univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily W ε hε0 hε₂'
    hW εJ hεJ0 hJ _ (CΞ * Bφ) (Hc.2.2.2.2.2 φm hφr) (mul_nonneg hCΞ hBφ0)
    (Hc.2.2.2.2.1 φm Bφ hBφ0 hφ) (μ / 8 / 32) hr0 hr₀
    (if layer k Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
      else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
        (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L N K))) _
    (C * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      Real.exp (μ / 8 / 32 * Fintype.card ι)) hv z w hw β hβ hββ₀
  refine key.trans_eq ?_
  rw [show (0 : ℤ) - 1 = -1 by norm_num]
  ring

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

/-- **The hypotheses of
`exists_norm_pathHolonomy_gaugeDefect_sub_conjTranspose_column_le` hold together
at a curved background with a nonvanishing real multiplier, and its conclusion holds there**, at
`2 × 2` complex matrices, depth `K = k = 1`, the data of
`towerLevelLineSum_rows_of_plaquette_witness` at the theorem's `ε_*` and `B_*`, the rate `μ = μ₀`,
the bound of the current read off the background, `ε_J = ∑_l ‖J(l)‖ ℓ(l)³`.

Exercises: (i) premise satisfiability, jointly; (iii) the curvature, a coarse bond and the
nonvanishing multiplier are stated in the same example. Not (ii). NOT shown: `ε_J > 0`, `Ξ ≠ 0`,
a lower bound of the transported difference. -/
theorem pathHolonomy_gaugeDefect_sub_conjTranspose_column_curved_witness [Nonempty κ]
    {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    {β₀ : ℝ} (hβ₀ : β₀ < 1) :
    ∃ r₀ CH CH' Bs : ℝ, 0 < r₀ ∧ 0 ≤ CH ∧ 0 ≤ CH' ∧ 0 < Bs ∧ ∃ (N : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ) (εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      (∀ c i, φm c i ≠ 0) ∧ (∀ c i, star (φm c i) = φm c i) ∧ 0 ≤ εJ ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ
            (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦ fderiv ℝ
              (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦
                towerNewCoord contourFamily W (1 - (c.1.1.1 : ℕ)) Y
                  ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ))
      ∀ (c₁ : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (z : ι → ZMod (towerSize L (N + 1) 1)) (w : List (ι × Bool)),
        (w.length : ℝ) ≤ layerScale L 1 Ω z → ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1))
              (fun l ↦ 𝒜 (W l)) z w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (euclideanField (fun v : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
          ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ
            fun y ↦ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τᵣ W - Ξ) * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun b' ↦
                ((constrainedMinimizer (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
                    (cellKernelMatrix L 1 Ω (fun c z ↦
                      gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
                    (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
                  (Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
                  diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))
                    L 1 Ω × κ ↦ (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
                  Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨v, mem_univ _⟩)
              (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)) z w)) -
          euclideanField (fun v : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
          ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ
            fun y ↦ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τᵣ W - Ξ) * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun b' ↦
                ((constrainedMinimizer (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
                    (cellKernelMatrix L 1 Ω (fun c z ↦
                      gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
                    (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
                  (Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
                  diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))
                    L 1 Ω × κ ↦ (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
                  Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨v, mem_univ _⟩) z‖ ≤
          (CH * εJ + CH' * Bs) * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            layerScale L 1 Ω z ^ (-1 : ℤ) * ((w.length : ℝ) / layerScale L 1 Ω z) ^ β *
            Real.exp (-(r₀ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω z
              (if layer 1 Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
                else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L (N + 1) 1)))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨r₀, hr₀, H₀⟩ :=
    exists_norm_pathHolonomy_gaugeDefect_sub_conjTranspose_column_le b τ htr
      hb (ι := ι) (κ := κ) hL ha proj hproj hβ₀
  obtain ⟨CB, CB', Bs, εs, ϱs, νs, hCB, hCB', hBs, hεs, H⟩ := H₀ r₀ hr₀ le_rfl
  obtain ⟨Ω, W, φm, hgeom, hsep, -, -, hW, hφ, hφr, hcurv, hne, hφ0⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs hBs
  have hL1 : 1 ≤ L := by omega
  have hJ0 : ∀ l ∈ (univ : Finset (LatticeLink (ι → ZMod (towerSize L (νs + 1) 1)) ι)),
      0 ≤ ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 1) 1))) proj 1 W l‖ *
        layerScale L 1 Ω l.site ^ 3 := fun l _ ↦
    mul_nonneg (norm_nonneg _) (pow_nonneg (layerScale_pos (k := 1) (Ω := Ω) hL1 _).le 3)
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L (νs + 1) 1)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 1) 1))) proj 1 W l‖ ≤
        (∑ l' : LatticeLink (ι → ZMod (towerSize L (νs + 1) 1)) ι,
          ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 1) 1))) proj 1 W l'‖ *
            layerScale L 1 Ω l'.site ^ 3) / layerScale L 1 Ω l.site ^ 3 := fun l ↦ by
    rw [le_div_iff₀ (pow_pos (layerScale_pos (k := 1) (Ω := Ω) hL1 _) 3)]
    exact single_le_sum hJ0 (mem_univ l)
  refine ⟨r₀, CB, CB', Bs, hr₀, hCB, hCB', hBs, νs, Ω, W, φm, _, hcurv, hne, hφ0, hφr,
    sum_nonneg hJ0, hJ, ?_⟩
  intro Qb Ξ c₁ z w hw β hβ hββ₀
  exact H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl hW
    _ (sum_nonneg hJ0) hJ Qb rfl φm Bs hBs.le le_rfl hφ hφr Ξ rfl c₁ z w hw β
    hβ hββ₀

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.add_mul_holderBound_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.add_mul_holderBound_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_sub_le_of_eq_add_hessianCurlDefect_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_sub_le_of_eq_add_hessianCurlDefect_sub

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_gaugeDefect_sub_conjTranspose_column_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_gaugeDefect_sub_conjTranspose_column_le

/-- info:
'LatticeGauge.Multiscale.pathHolonomy_gaugeDefect_sub_conjTranspose_column_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pathHolonomy_gaugeDefect_sub_conjTranspose_column_curved_witness

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_sub_le_of_eq_add_hessianCurlDefect_sub_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_sub_le_of_eq_add_hessianCurlDefect_sub_zpow
