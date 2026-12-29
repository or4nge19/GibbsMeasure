/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledCoarseKernel
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerValue

/-!
# An a priori bound of the solutions of `u = s + Θ₀ u`

T. Bałaban, CMP 99 (1985), 389. The print's `G` (below (3.122), p. 420) is read through a two-sided
inverse `N₀` of `R - Θ₀` (`MultiscaleGaugeComplementValue`); this file bounds the solutions of
`u = s + Θ₀ u` in the weighted sup norms `Y_p`.

* `exists_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub_of_plaquette` (REDUCTION to the numeric
  regime of the class theorem and to the smallness of the current): the a priori bound of the
  solutions of `u = s + Θ₀ u` for a uniformly averaging frame and rows in the class, for every `p`
  with `|p - 1| ≤ 3`; its instance at the carrier's objects follows (an `example`).

The readings against the print (domain, hypotheses on the background, averages) are those
of `MultiscaleGaugeComplementValue` (AGAINST THE PRINT there).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.111)–(3.132), pp. 417–422.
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

open scoped Matrix.Norms.L2Operator in
/-- **The a priori bound of `N₀ = (1 - Θ₀)⁻¹` for a uniformly averaging frame and rows in the
class** (REDUCTION to the numeric regime of the first conjunct of
`IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows` and to the
smallness of the current; `Θ₀ = Pᴴ (Δ P) - (Δ P)ᴴ T_c⁻¹ (Δ P)`, `T_c = G⁻¹(Qb) + Δ'` on all links
of the torus, T. Bałaban, CMP 99 (1985), 389, below (3.122), p. 420): for `Φ` uniformly averaging
at `Ad`, `L ≥ 2`, `a > 0`, `|p - 1| ≤ 3`, a row radius `R ≥ 2` and `K_Q ≥ 0` there are constants,
and for every `q₂ > 0` there are `ε_s > 0`, `ϱ_s`, `ν_s`, such that in the regime above, for every
order, contour choice and `Qb` in `IsLevelBondRows` at the kernel of `Φ`, `R`, `q₂` and `K_Q`,
every solution of `u = s + Θ₀ u` with `‖s(y)‖ ≤ A ℓ(y)^p e^{-(r/32) D(y, c₀)}` has
`‖u(z)‖ ≤ 2 A ℓ(z)^p e^{-(r/32) D(z, c₀)}`. Proof: the class theorem at `E = Δ'`, Hermitian, with
the sup form `norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette`. -/
theorem exists_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub_of_plaquette [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) (hp : (p - 1).natAbs ≤ 3) (R : ℕ) (hR : 2 ≤ R) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ Cρ cH : ℝ, 0 ≤ Cρ ∧ 0 ≤ cH ∧
    ∃ K₀ c_p δ c_g c_K lam lamK K₀' c_g' c_K' lam' lamK' C₁ C₂ lam₀ : ℝ,
    0 < K₀ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 0 < K₀' ∧ 0 ≤ c_g' ∧
    0 ≤ c_K' ∧ 0 < lam' ∧ 0 < lamK' ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧
    ∀ q₂ : ℝ, 0 < q₂ → ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → 4 * ν ≤ lam' → 4 * ν ≤ lamK' →
      Real.log L / (ϱ - 1) ≤ ν → 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * (cH * ε) ≤ (4 * K₀)⁻¹ →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * (cH * ε) ≤ (4 * K₀')⁻¹ →
      ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + ν) * (((R : ℝ) + 1) * L
                    + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * (cH * ε) * Real.exp
                  (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀)⁻¹ / 4 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + ν) * (((R : ℝ) + 1) * L
                    + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
              (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K' * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * (cH * ε) * Real.exp
                  (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀')⁻¹ / 4 →
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * (cH * ε)) *
            Real.exp (μ / 4 * ((R : ℝ) * L + 2
                * Fintype.card ι))) ≤ 1 / 2 →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) →
      ∀ δ₁ δ₂ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)))) →
      δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) → δ₁ + δ₂ < 1 →
      2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) →
      ∀ cC y₀ a₀ : ℝ,
      cC = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) →
      y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp (((t / 2) + ν) * (((R : ℝ) + 1) * L
            + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) →
      a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
        layerSumConst (Fintype.card ι) L (t / 2) →
      |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤
        min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2 →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 2 / 2
              * (ϱ - 1) →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 / 2 / 2
              * (ϱ - 1) →
      3 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64 →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64 / 2
              * (ϱ - 1) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      let r : ℝ := min (μ / 8) (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2
          * a₀))) / 2)
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * (((R : ℝ) + 1) * L
                  + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * (((R : ℝ) + 1) * L
                    + Fintype.card ι))) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      let CG : ℝ := 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          (L : ℝ) ^ (p - 1).natAbs * layerSumConst (Fintype.card ι) L (r / 64)
      r / 32 ≤ lam₀ →
      C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r / 32 + r / 32) * Fintype.card ι) * CG) ≤ 1 / 2 →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q₂ KQ Qb →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
                                          a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ ((multiscaleLandauProjection univ L k Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)
                    *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)⁻¹
                            *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ p *
          Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ z, ‖euclideanField u z‖ ≤ 2 * A' * layerScale L k Ω z ^ p *
          Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hd' : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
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
  refine (hΦ.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows b
    (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₁ hC₀ hCad hρ hL ha p
    hp).elim fun K₀ h ↦ h.elim fun c_p h ↦ h.elim fun δ h ↦ h.elim fun c_g h ↦
      h.elim fun c_K h ↦ h.elim fun lam h ↦ h.elim fun lamK h ↦ h.elim fun ϱK h ↦
      h.elim fun εK h ↦ h.elim fun ν₀ h ↦ h.elim fun K₀' h ↦ h.elim fun c_g' h ↦
      h.elim fun c_K' h ↦ h.elim fun lam' h ↦ h.elim fun lamK' h ↦ h.elim fun ϱK' h ↦
      h.elim fun εK' h ↦ h.elim fun C₁ h ↦ h.elim fun C₂ h ↦ h.elim fun lam₀ h ↦
      h.elim fun ϱ₀ h ↦ h.elim fun ε₂ h ↦ h.elim fun ν₁ hTc ↦ ?_
  refine ⟨4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖,
    4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))), hCad, by positivity,
    K₀, c_p, δ, c_g, c_K, lam, lamK, K₀', c_g', c_K', lam', lamK', C₁, C₂, lam₀,
    hTc.1, hTc.2.1, hTc.2.2.1, hTc.2.2.2.1, hTc.2.2.2.2.1, hTc.2.2.2.2.2.1, hTc.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have hϱK := hTc.2.2.2.2.2.2.2.1
  have hεK := hTc.2.2.2.2.2.2.2.2.1
  have hϱK' := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hεK' := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hε₂ := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have HT := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  intro q₂ hq₂
  refine ⟨min (min εK εK') ε₂,
    max (max (max ϱK ϱK') ϱ₀) (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
      (max (4 * Fintype.card ι * (L : ℝ)) (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
        (2 * ((R : ℝ) + 1) * L)))),
    max (max ν₀ ν₁) (max M₀ (12 * L + 16 * Fintype.card ι + 16)),
    lt_min (lt_min hεK hεK') hε₂, ?_⟩
  intro N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hεs hW ν hν hνl hνK hνl' hνK' hθ
    hcondν hβe hβe' t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁ hδ₂
    hδ hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64 εJ hεJ hJ r F₀ CG hrl hθJ Qb hQb
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs
  obtain ⟨⟨⟨hϱK1, hϱK'1⟩, hϱ₀1⟩, hϱA5, hϱA₂, hϱA₃, hϱR⟩ := hϱ
  obtain ⟨⟨hN₀, hN₁⟩, hM₀, hN12⟩ := hN
  obtain ⟨⟨hεK1, hεK'1⟩, hε₂1⟩ := hεs
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN12
  have hM₀L : M₀ ≤ L * N := hM₀.trans (le_mul_of_one_le_left (Nat.zero_le N) (by omega))
  have hϱA : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ := by linarith only [hϱA5]
  have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have h4L : 4 * (L : ℝ) ≤ ϱ :=
    (mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 4 * Fintype.card ι by linarith only [hd'])
      (Nat.cast_nonneg L)).trans hϱA₂
  have he : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) * ε := mul_nonneg (by positivity) hε0
  have hE1 : ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (x : (ι → ZMod (towerSize L N K)) × ι),
      ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ v) x‖ ≤
        4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) * ε / layerScale L k Ω x.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 x.1 : ℝ) ≤
              (R : ℝ) * layerScale L k Ω x.1},
            ‖euclideanField v b'.1‖ := fun v x ↦
    (norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette L k Ω b τ htr hb W
      (R := (R : ℝ)) hε0 (by omega) hgeom.nested hsep h4L hR2
      hW v x).trans_eq (by ring)
  have hT' := HT N K k Ω o hgeom hkK hM₀L hV.2.2.1 hN₀ ho ho' ϱ hϱK1 hV.2.2.2 hϱK'1 hϱA hϱA₂
    hϱA₃ hsep F hF W ε hε0 hεK1 hεK'1 hW R hϱR ν hν
    hcondν ν hν hνl hνK hθ hνl' hνK' hcondν Qb q₂ KQ hq₂.le hKQ hQb.read hQb.near hQb.entry
    (hessianCurlDefect b τ htr hb W) _ he (isHermitian_hessianCurlDefect b τ htr hb W) hE1 hβe
    hβe' t ht.le ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁ hδ₂ hδ
    (t / 2) (half_pos ht) (le_of_eq (by ring)) hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG
    hcondG h3θ h64 hN₁ hϱ₀1 hε₂1 εJ hεJ hJ hrl
  exact fun c₀ ↦ (hT' c₀).1 hθJ

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub_of_plaquette`. -/
example [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) (hp : (p - 1).natAbs ≤ 3) :
    ∃ Cρ KQ cH : ℝ, 0 ≤ Cρ ∧ 0 ≤ KQ ∧ 0 ≤ cH ∧
    ∃ K₀ c_p δ c_g c_K lam lamK K₀' c_g' c_K' lam' lamK' C₁ C₂ lam₀ : ℝ,
    0 < K₀ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 0 < K₀' ∧ 0 ≤ c_g' ∧
    0 ≤ c_K' ∧ 0 < lam' ∧ 0 < lamK' ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧
    ∀ q₂ : ℝ, 0 < q₂ → ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → 4 * ν ≤ lam' → 4 * ν ≤ lamK' →
      Real.log L / (ϱ - 1) ≤ ν → 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * (cH * ε) ≤ (4 * K₀)⁻¹ →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * (cH * ε) ≤ (4 * K₀')⁻¹ →
      ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * (cH * ε) * Real.exp (2 * ν * (((2 * (Fintype.card ι + 1)
                  * L : ℕ) : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀)⁻¹ / 4 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
              (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K' * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * (cH * ε) * Real.exp (2 * ν * (((2 * (Fintype.card ι + 1)
                  * L : ℕ) : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀')⁻¹ / 4 →
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * (cH * ε)) *
            Real.exp (μ / 4 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L + 2
                * Fintype.card ι))) ≤ 1 / 2 →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) →
      ∀ δ₁ δ₂ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)))) →
      δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) → δ₁ + δ₂ < 1 →
      2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) →
      ∀ cC y₀ a₀ : ℝ,
      cC = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) →
      y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp (((t / 2) + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
            + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) →
      a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
        layerSumConst (Fintype.card ι) L (t / 2) →
      |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤
        min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2 →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 2 / 2
              * (ϱ - 1) →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 / 2 / 2
              * (ϱ - 1) →
      3 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64 →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64 / 2
              * (ϱ - 1) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      let r : ℝ := min (μ / 8) (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2
          * a₀))) / 2)
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                  + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι))) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      let CG : ℝ := 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          (L : ℝ) ^ (p - 1).natAbs * layerSumConst (Fintype.card ι) L (r / 64)
      r / 32 ≤ lam₀ →
      C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r / 32 + r / 32) * Fintype.card ι) * CG) ≤ 1 / 2 →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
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
                          ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z
                    𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                            contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ p *
          Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ z, ‖euclideanField u z‖ ≤ 2 * A' * layerScale L k Ω z ^ p *
          Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQ, hKQ, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  have hR : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    rw [mul_assoc]
    omega
  refine (exists_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub_of_plaquette b τ htr hb (by omega) ha
      hΦ hγ
    hε₁ hC proj hproj p hp (2 * (Fintype.card ι + 1) * L) hR hKQ).elim fun Cρ h ↦ h.elim fun cH hX ↦
        ?_
  refine hX.2.2.elim fun K₀ h ↦ h.elim fun c_p h ↦ h.elim fun δ h ↦ h.elim fun c_g h ↦
    h.elim fun c_K h ↦ h.elim fun lam h ↦ h.elim fun lamK h ↦ h.elim fun K₀' h ↦
    h.elim fun c_g' h ↦ h.elim fun c_K' h ↦ h.elim fun lam' h ↦ h.elim fun lamK' h ↦
    h.elim fun C₁ h ↦ h.elim fun C₂ h ↦ h.elim fun lam₀ hY ↦ ?_
  refine ⟨Cρ, KQ, cH, hX.1, hKQ, hX.2.1, K₀, c_p, δ, c_g, c_K, lam, lamK, K₀', c_g', c_K', lam',
    lamK', C₁, C₂, lam₀, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, hY.2.2.2.2.1, hY.2.2.2.2.2.1,
        hY.2.2.2.2.2.2.1, hY.2.2.2.2.2.2.2.1, hY.2.2.2.2.2.2.2.2.1, hY.2.2.2.2.2.2.2.2.2.1,
        hY.2.2.2.2.2.2.2.2.2.2.1, hY.2.2.2.2.2.2.2.2.2.2.2.1, hY.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hY.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun q₂ hq₂ ↦ ?_⟩
  obtain ⟨εs, ϱs, νs, hεs, H'⟩ := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 q₂ hq₂
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₂ hq₂
  refine ⟨min εs α₁, max ϱs ϱ₂, νs + ν₁, lt_min hεs hα₁, ?_⟩
  intro N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW ν hν hνl hνK hνl' hνK' hθ hcondν hβe
    hβe' t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁ hδ₂ hδ hcond'
    cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64 εJ hεJ hJ r F₀ CG hrl hθJ Qb hQb
  exact H' N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW ν hν hνl
    hνK hνl' hνK' hθ hcondν hβe hβe' t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall
    hcond8 δ₁ δ₂ hδ₁ hδ₂ hδ hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64 εJ hεJ hJ
    hrl hθJ Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub_of_plaquette
