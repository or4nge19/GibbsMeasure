/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledColumnGradient

/-!
# The solutions of the pulled form at every weight `ℓ^p`

T. Bałaban, CMP 99 (1985), 389. The corrections of the constrained minimiser and of the constrained
Green operator of the pulled form read the solutions of `u = s + Θ u`,
`Θ = Pᴴ 𝒲 - 𝒲ᴴ G̃ 𝒲`, with sources at several weights `ℓ^p` of the weighted norms (3.41) (the
columns `𝒲ᴴ H_m e_c` at `ℓ⁻¹`, the source `Aᴴ f - 𝒲ᴴ G̃ f` of a source `f` of one cell at `ℓ¹`).
The class theorems bound these solutions at every weight `ℓ^p` with `|p - 1| ≤ 3`; their forms at
the print's objects existed at `p = -1` only. Here they are at every such `p`.

* `exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette_zpow`,
  `exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_plaquette_zpow` (REDUCTIONS to the numeric
  regime of the class theorems): the value and the covariant differences of the solutions at the
  weight `ℓ^p`, at the print's objects (at `p = -1`:
  `exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette`,
  `exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_plaquette`).
* `exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub_zpow`,
  `exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub_zpow`: the same at every rate `μ ≤ μ₀`, with
  the constants chosen before the plaquette constant and the constant of the current (at `p = -1`:
  `exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub`,
  `exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub`);
  `le_two_mul_of_eq_add_gaugeDefect_sub_zpow_curved_witness`,
  `grad_le_of_eq_add_gaugeDefect_sub_zpow_curved_witness`: their hypotheses and conclusions
  together at a curved background of depth `1`, at every such `p`.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35), with the bound `ε_J ℓ⁻³` of the current; the averages of the `1`-forms are a
READING of `Q_j(U)` of (3.15).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.41), p. 397, (3.47), p. 398, (3.116)–(3.126), pp. 418–420.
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
/-- Said first: a REDUCTION to the numeric regime of the class theorem
`IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows` at the weight
`p` (the regime of `exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette`, the constant of
the smallness of the current with the factor `L^{|p - 1|}`: regime-dependent); the print's averages
(3.15) at the contour family are read as the carrier's tower block-sum averages (a READING of
`Q_j(U)` of T. Bałaban, CMP 99 (1985), 389); all links of the torus stand in the place of a domain
with Dirichlet conditions (p. 417) and the plaquette bound in the place of (3.35); `L ≥ 3`.

**The a priori bound of the solution operator of the pulled form at the print's objects, at every
weight `ℓ^p`, `|p - 1| ≤ 3`**: the statement of
`exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette` with the sources and the solutions
at the weight `ℓ^p` in the place of `ℓ⁻¹` (that theorem is the case `p = -1`): every solution of
`u = s + Θ u` with `‖s(y)‖ ≤ A ℓ(y)^p e^{-(r/32) D(y, c₀)}` has
`‖u(z)‖ ≤ 2 A ℓ(z)^p e^{-(r/32) D(z, c₀)}`; the constants depend on `p` and are bound before the
volume, the depth, the geometry, the separation and the background. Proof: as there, with `p` in the
place of `-1` in the class theorem. -/
theorem exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette_zpow [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∀ p : ℤ, (p - 1).natAbs ≤ 3 →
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
      let CGt : ℝ :=
        (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ +
          2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
              + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (r / 2)) *
          (Fintype.card ι * (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) ^ Fintype.card ι
              * KQ * (L : ℝ) ^ 2 *
            Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                + Fintype.card ι))) *
          (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (r / 4 / 2))) *
          (L : ℝ) ^ (p - 1).natAbs * layerSumConst (Fintype.card ι) L (r / 64)
      r / 32 ≤ lam₀ →
      C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r / 32 + r / 32) * Fintype.card ι) * CGt) ≤ 1 / 2 →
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
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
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
  intro p hp
  have hL2 : 2 ≤ L := by omega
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
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  refine (hΦ.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows b
    (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hCad hρ hL2 ha p
    hp).elim fun K₀ h ↦ h.elim fun c_p h ↦ h.elim fun δ h ↦ h.elim fun c_g h ↦
      h.elim fun c_K h ↦ h.elim fun lam h ↦ h.elim fun lamK h ↦ h.elim fun ϱK h ↦
      h.elim fun εK h ↦ h.elim fun ν₀ h ↦ h.elim fun K₀' h ↦ h.elim fun c_g' h ↦
      h.elim fun c_K' h ↦ h.elim fun lam' h ↦ h.elim fun lamK' h ↦ h.elim fun ϱK' h ↦
      h.elim fun εK' h ↦ h.elim fun C₁ h ↦ h.elim fun C₂ h ↦ h.elim fun lam₀ h ↦
      h.elim fun ϱ₀ h ↦ h.elim fun ε₂ h ↦ h.elim fun ν₁ hTc ↦ ?_
  refine (exists_towerLevelLineSum_rows_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL ha).elim
    fun KQ h ↦ h.elim fun _CΞ hQc ↦ ?_
  have hKQ := hQc.1
  have H7 := hQc.2.2
  refine ⟨4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖, KQ,
    4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))), hCad, hKQ, by positivity,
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
  refine (H7 q₂ hq₂).elim fun α₁ h ↦ h.elim fun ϱ₂ h ↦ h.elim fun ν₂ h7 ↦ ?_
  have hα₁ := h7.1
  have H7q := h7.2
  refine ⟨min (min εK εK') (min ε₂ α₁),
    max (max (max ϱK ϱK') (max ϱ₀ ϱ₂)) (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
      (max (4 * Fintype.card ι * (L : ℝ)) (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
        (2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)))),
    max (max ν₀ ν₁) (max ν₂ (12 * L + 16 * Fintype.card ι + 16)),
    lt_min (lt_min hεK hεK') (lt_min hε₂ hα₁), ?_⟩
  intro N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW ν hν hνl hνK hνl' hνK' hθ hcondν hβe hβe'
    t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁ hδ₂ hδ hcond' cC y₀
    a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64 εJ hεJ hJ r F₀ CGt hrl hθJ Qb hQb
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs
  obtain ⟨⟨⟨hϱK1, hϱK'1⟩, ⟨hϱ₀1, hϱ₂1⟩⟩, hϱA5, hϱA₂, hϱA₃, hϱR⟩ := hϱ
  obtain ⟨⟨hN₀, hN₁⟩, ⟨hN₂, hN12⟩⟩ := hN
  obtain ⟨⟨hεK1, hεK'1⟩, ⟨hε₂1, hα₁1⟩⟩ := hεs
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN12
  have hϱA : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ := by linarith only [hϱA5]
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hα₁1 (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₂1 hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 Qb hQb
  have hR2 : (2 : ℝ) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    have h2 : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
      rw [mul_assoc]
      omega
    exact_mod_cast h2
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
              ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * layerScale L k Ω x.1},
            ‖euclideanField v b'.1‖ := fun v x ↦
    (norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette L k Ω b τ htr hb W
      (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) hε0 (by omega) hgeom.nested hsep h4L hR2
      hW v x).trans_eq (by ring)
  have hT' := HT N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 hN₀ (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK1 hV.2.2.2 hϱK'1 hϱA hϱA₂ hϱA₃ hsep contourFamily
    isContourChoice_contourFamily W ε hε0 hεK1 hεK'1 hW (2 * (Fintype.card ι + 1) * L) hϱR ν hν
    hcondν ν hν hνl hνK hθ hνl' hνK' hcondν Qb q₂ KQ hq₂.le hKQ Hc.1 Hc.2.1 Hc.2.2.1
    (hessianCurlDefect b τ htr hb W) _ he (isHermitian_hessianCurlDefect b τ htr hb W) hE1 hβe
    hβe' t ht.le ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁ hδ₂ hδ
    (t / 2) (half_pos ht) (le_of_eq (by ring)) hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG
    hcondG h3θ h64 hN₁ hϱ₀1 hε₂1 εJ hεJ hJ hrl
  exact fun c₀ ↦ (hT' c₀).2 hθJ

open scoped Matrix.Norms.L2Operator in
/-- Said first: a REDUCTION to the numeric regime of the class theorem
`IsUniformAveragingFrame.exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_rows` at the weight `p`
(the regime of `exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_plaquette`, the constant of the
smallness of the current with the factor `L^{|p - 1|}`: regime-dependent); the print's averages
(3.15) at the contour family are read as the carrier's tower block-sum averages (a READING of
`Q_j(U)` of T. Bałaban, CMP 99 (1985), 389); all links of the torus stand in the place of a domain
with Dirichlet conditions (p. 417) and the plaquette bound in the place of (3.35); `L ≥ 3`.

**The covariant differences of the solutions of `u = s + Θ u` at the print's objects, at every
weight `ℓ^p`, `|p - 1| ≤ 3`**: the statement of
`exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_plaquette` with the weights `ℓ^p` (value) and
`ℓ^{p-1}` (covariant differences) in the place of `ℓ⁻¹` and `ℓ⁻²` (that theorem is the case
`p = -1`): every solution of `u = s + Θ u` with `‖s(y)‖ ≤ A ℓ(y)^p e^{-(r/32) D(y, c₀)}` and
`‖(D s)(y, ξ)‖ ≤ A₁ ℓ(y)^{p-1} e^{-(r/32) D(y, c₀)}` has
`‖(D u)(z, ξ)‖ ≤ (A₁ + A) ℓ(z)^{p-1} e^{-(r/32) D(z, c₀)}`. Proof: as there, the class theorem at
`p` in the place of `-1`. -/
theorem exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_plaquette_zpow [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∀ p : ℤ, (p - 1).natAbs ≤ 3 →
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
      let CGt : ℝ :=
        (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ +
          2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
              + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (r / 2)) *
          (Fintype.card ι * (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) ^ Fintype.card ι
              * KQ * (L : ℝ) ^ 2 *
            Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                + Fintype.card ι))) *
          (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (r / 4 / 2))) *
          (L : ℝ) ^ (p - 1).natAbs * layerSumConst (Fintype.card ι) L (r / 64)
      r / 32 ≤ lam₀ →
      C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r / 32 + r / 32) * Fintype.card ι) * CGt) ≤ 1 / 2 →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ)
          (A' A₁ : ℝ),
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
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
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
        (∀ (y : ι → ZMod (towerSize L N K)) (ξ : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ s) (y, ξ)‖ ≤
            A₁ * layerScale L k Ω y ^ (p - 1) *
            Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ (z : ι → ZMod (towerSize L N K)) (ξ : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ u) (z, ξ)‖ ≤
            (A₁ + A') * layerScale L k Ω z ^ (p - 1) *
            Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  intro p hp
  have hL2 : 2 ≤ L := by omega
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
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  refine (hΦ.exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_rows b
    (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hCad hρ hL2 ha p
    hp).elim fun K₀ h ↦ h.elim fun c_p h ↦ h.elim fun δ h ↦ h.elim fun c_g h ↦
      h.elim fun c_K h ↦ h.elim fun lam h ↦ h.elim fun lamK h ↦ h.elim fun ϱK h ↦
      h.elim fun εK h ↦ h.elim fun ν₀ h ↦ h.elim fun K₀' h ↦ h.elim fun c_g' h ↦
      h.elim fun c_K' h ↦ h.elim fun lam' h ↦ h.elim fun lamK' h ↦ h.elim fun ϱK' h ↦
      h.elim fun εK' h ↦ h.elim fun C₁ h ↦ h.elim fun C₂ h ↦ h.elim fun lam₀ h ↦
      h.elim fun ϱ₀ h ↦ h.elim fun ε₂ h ↦ h.elim fun ν₁ hTc ↦ ?_
  refine (exists_towerLevelLineSum_rows_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL ha).elim
    fun KQ h ↦ h.elim fun _CΞ hQc ↦ ?_
  have hKQ := hQc.1
  have H7 := hQc.2.2
  refine ⟨4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖, KQ,
    4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))), hCad, hKQ, by positivity,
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
  refine (H7 q₂ hq₂).elim fun α₁ h ↦ h.elim fun ϱ₂ h ↦ h.elim fun ν₂ h7 ↦ ?_
  have hα₁ := h7.1
  have H7q := h7.2
  refine ⟨min (min εK εK') (min ε₂ α₁),
    max (max (max ϱK ϱK') (max ϱ₀ ϱ₂)) (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
      (max (4 * Fintype.card ι * (L : ℝ)) (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
        (2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)))),
    max (max ν₀ ν₁) (max ν₂ (12 * L + 16 * Fintype.card ι + 16)),
    lt_min (lt_min hεK hεK') (lt_min hε₂ hα₁), ?_⟩
  intro N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW ν hν hνl hνK hνl' hνK' hθ hcondν hβe hβe'
    t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁ hδ₂ hδ hcond' cC y₀
    a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64 εJ hεJ hJ r F₀ CGt hrl hθJ Qb hQb
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs
  obtain ⟨⟨⟨hϱK1, hϱK'1⟩, ⟨hϱ₀1, hϱ₂1⟩⟩, hϱA5, hϱA₂, hϱA₃, hϱR⟩ := hϱ
  obtain ⟨⟨hN₀, hN₁⟩, ⟨hN₂, hN12⟩⟩ := hN
  obtain ⟨⟨hεK1, hεK'1⟩, ⟨hε₂1, hα₁1⟩⟩ := hεs
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN12
  have hϱA : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ := by linarith only [hϱA5]
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hα₁1 (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₂1 hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 Qb hQb
  have hR2 : (2 : ℝ) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    have h2 : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
      rw [mul_assoc]
      omega
    exact_mod_cast h2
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
              ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * layerScale L k Ω x.1},
            ‖euclideanField v b'.1‖ := fun v x ↦
    (norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette L k Ω b τ htr hb W
      (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) hε0 (by omega) hgeom.nested hsep h4L hR2
      hW v x).trans_eq (by ring)
  have hT' := HT N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 hN₀ (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK1 hV.2.2.2 hϱK'1 hϱA hϱA₂ hϱA₃ hsep contourFamily
    isContourChoice_contourFamily W ε hε0 hεK1 hεK'1 hW (2 * (Fintype.card ι + 1) * L) hϱR ν hν
    hcondν ν hν hνl hνK hθ hνl' hνK' hcondν Qb q₂ KQ hq₂.le hKQ Hc.1 Hc.2.1 Hc.2.2.1
    (hessianCurlDefect b τ htr hb W) _ he (isHermitian_hessianCurlDefect b τ htr hb W) hE1 hβe
    hβe' t ht.le ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁ hδ₂ hδ
    (t / 2) (half_pos ht) (le_of_eq (by ring)) hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG
    hcondG h3θ h64 hN₁ hϱ₀1 hε₂1 εJ hεJ hJ hrl
  exact fun c₀ ↦ (hT' c₀).2 hθJ

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35); `L ≥ 3`; the current is bounded by `ε_J ℓ⁻³` as in the class of rows, with the
same threshold as the plaquette constant.

**The a priori bound of the solution operator of the pulled form at the print's objects, at every
weight `ℓ^p`, with the rate and the constants chosen before the plaquette constant**: for `L ≥ 3`,
`a > 0` and every integer `p` with `|p - 1| ≤ 3` there is `μ₀ > 0` such that for every rate
`0 < μ ≤ μ₀` there are `ε_* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a`, `p`, `μ` and the
colour algebra with `b`, `τ`, `proj`, bound before the volume, the depth, the geometry, the
separation and the background, such that on every multiscale geometry `(k, Ω)` of the tower torus
with `k ≤ K`, `N ≥ ν_*`, separated at `ϱ ≥ ϱ_*`, at every background `W` with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²` and current at most `ε_J ℓ⁻³`, `0 ≤ ε, ε_J ≤ ε_*`, with `Qb` the print's
averages on the bonds of the levels: every solution of `u = s + Θ u` with
`‖s(y)‖ ≤ A ℓ(y)^p e^{-(μ/256) D(y, c₀)}` has `‖u(z)‖ ≤ 2 A ℓ(z)^p e^{-(μ/256) D(z, c₀)}` (at
`p = -1`: `exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub`). Proof: as there,
`exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette_zpow` at `p` with its regime
discharged (one rate `ν`, `q₂` and the budgets, one decay rate `t`, the energy `c(ε) ≤ c_*`,
`μ ≤ 4 t_*`, the bootstrap smallness, the smallness of the current with the factor `L^{|p - 1|}`
and the rate conditions from a large separation). -/
theorem exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub_zpow [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∀ p : ℤ, (p - 1).natAbs ≤ 3 →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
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
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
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
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ z, ‖euclideanField u z‖ ≤ 2 * A' * layerScale L k Ω z ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  intro p hp
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  refine (exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette_zpow b τ htr hb (ι := ι) hL
    ha proj hproj p hp).elim fun Cρ h ↦ h.elim fun KQ h ↦ h.elim fun cH hX ↦ ?_
  have hCρ := hX.1
  have hKQ := hX.2.1
  have hcH := hX.2.2.1
  refine hX.2.2.2.elim fun K₀ h ↦ h.elim fun c_p h ↦ h.elim fun δ h ↦ h.elim fun c_g h ↦
    h.elim fun c_K h ↦ h.elim fun lam h ↦ h.elim fun lamK h ↦ h.elim fun K₀' h ↦
    h.elim fun c_g' h ↦ h.elim fun c_K' h ↦ h.elim fun lam' h ↦ h.elim fun lamK' h ↦
    h.elim fun C₁ h ↦ h.elim fun C₂ h ↦ h.elim fun lam₀ hY ↦ ?_
  have hK₀ := hY.1
  have hcp := hY.2.1
  have hδ := hY.2.2.1
  have hcg := hY.2.2.2.1
  have hcK := hY.2.2.2.2.1
  have hlam := hY.2.2.2.2.2.1
  have hlamK := hY.2.2.2.2.2.2.1
  have hK₀' := hY.2.2.2.2.2.2.2.1
  have hcg' := hY.2.2.2.2.2.2.2.2.1
  have hcK' := hY.2.2.2.2.2.2.2.2.2.1
  have hlam' := hY.2.2.2.2.2.2.2.2.2.2.1
  have hlamK' := hY.2.2.2.2.2.2.2.2.2.2.2.1
  have hC₁ := hY.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC₂ := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlam₀ := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have H := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨ν, ϱν, hν, hνl, hνK, hϱν1, Hν⟩ :=
    exists_rate_forall_log_div_sub_one_le hd hL1 (lt_min hlam hlam') (lt_min hlamK hlamK')
  have hK4 : 0 < min (4 * K₀)⁻¹ (4 * K₀')⁻¹ :=
    lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκν' := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν Cρ
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH (le_refl (0 : ℝ))
    hqr
  refine (H q₂ hq₂).elim fun εP h ↦ h.elim fun ϱP h ↦ h.elim fun νP hZ ↦ ?_
  have hεP := hZ.1
  have H' := hZ.2
  have hεc : 0 < min (min εP ε₃) ε₅ := lt_min (lt_min hεP hε₃) hε₅
  have hYB : 0 ≤ (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hYB' : 0 ≤ (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K' * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hP : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by positivity
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := min ((4 * K₀)⁻¹ / 4) ((4 * K₀')⁻¹ / 4)) (ε₀ := min (min εP ε₃) ε₅)
    (e₀ := cH * min (min εP ε₃) ε₅) (β := 4 * Fintype.card ι * (L : ℝ) ^ 2) (C := Cρ)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
        (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K' * layerSumConst (Fintype.card ι) L ν)))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν
    (lt_min (div_pos (inv_pos.2 (by positivity)) four_pos)
      (div_pos (inv_pos.2 (by positivity)) four_pos))
    hεc.le (mul_nonneg hcH hεc.le) (by positivity) hCρ hP (by positivity) (by positivity)
    (by positivity) hκν
  have hR := HR _ hεc.le (min_le_right _ _)
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCρ ha hq₂.le
    (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hR)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεc.le).2.1.trans_le (Hcs 0 le_rfl hεc.le).2.2
  have hκt := layerSumConst_pos (Fintype.card ι) L (by omega) (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₀0 : 0 < a₀ := by
    rw [ha₀]
    positivity
  have hZ0 : 0 < y₀ ^ 2 * a₀ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  refine ⟨min t (min (δ / 8) (min (ν / 2) (min (4 * min (t / 2 / 2)
      (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀)))) (256 * lam₀)))),
    lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν) (lt_min (by positivity)
      (by positivity)))), fun μ hμ hμ₀ ↦ ?_⟩
  have hμt : μ ≤ t := hμ₀.trans (min_le_left _ _)
  have hμδ : μ ≤ δ / 8 := hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμν : μ ≤ ν / 2 :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμS : μ ≤ 4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hμl : μ ≤ 256 * lam₀ := hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hμ8 : 0 < μ / 8 := div_pos hμ (by norm_num)
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ1 := layerSumConst_nonneg (Fintype.card ι) L μ
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκμ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hA : 0 ≤ 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (1 + √(Fintype.card ι)
      * (2 / (4 * K₀)⁻¹ *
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
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι
              + 2))) := by positivity
  have hU : 0 ≤ (Fintype.card ι * (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)
      + 1) ^ Fintype.card ι
              * KQ * (L : ℝ) ^ 2 *
            Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                + Fintype.card ι))) := by positivity
  have hQ : 0 ≤ KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
      Fintype.card ι)) := mul_nonneg hKQ (Real.exp_pos _).le
  have hLp : 0 ≤ (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| :=
    Real.rpow_nonneg (Nat.cast_nonneg L) _
  have hd1 : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 2) :=
    mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  have hd2 : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 4 / 2) :=
    mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  have hLm : 0 ≤ (L : ℝ) ^ (p - 1).natAbs := pow_nonneg (Nat.cast_nonneg L) _
  obtain ⟨εJs, hεJs, HJ⟩ := exists_pos_currentSmallness_le (layerSumConst (Fintype.card ι) L)
    (e := (Fintype.card ι : ℝ)) (cs := cs) hC₁ hC₂ hA hκμ8 hQ hLp (sq_nonneg (L : ℝ)) hd1 hU hd2
    hLm (layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 64))
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCρ
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH (le_refl (0 : ℝ))
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L + 2 * Fintype.card ι))
  refine ⟨min (min (min εP ε₃) ε₅) (min ε₄ εJs),
    max (max (max ϱP ϱν) (max (1 + 16 * Fintype.card ι * Real.log L / μ)
        (1 + 4 * Fintype.card ι * Real.log L / (μ / 8))))
      (max (max (max (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 2))
          (1 + 4 * Fintype.card ι * Real.log L / (t / 2)))
        (max (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
            min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))))
          (1 + 2 * 8 * Real.log L / (μ / 4))))
        (max (max (1 + 2 * 8 * Real.log L / (μ / 16))
            (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 4 / 2)))
          (max (1 + 2 * 3 * Real.log L / (μ / 8 / 32))
            (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 64))))),
    νP, lt_min hεc (lt_min hε₄ hεJs),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJs' hJ Qb hQb ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨⟨⟨hϱP, hϱν⟩, hϱμ, hϱ8⟩, ⟨⟨hϱH, hϱ'⟩, hϱS, hϱ8θ⟩, ⟨hϱ8G, hϱG⟩, hϱ3, hϱ64⟩ := hϱ
  have hε' : ε ≤ min (min εP ε₃) ε₅ := hεs.trans (min_le_left _ _)
  have hεP' : ε ≤ εP := hε'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₃' : ε ≤ ε₃ := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₄' : ε ≤ ε₄ := hεs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεJ' : εJ ≤ εJs := hεJs'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱ1 : 1 < ϱ := hϱν1.trans_le hϱν
  obtain ⟨hθ, hcondν⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have hcond8 := counting_le_of_one_add_le (Fintype.card ι) hμ8 hϱ8
  have hcH8 := counting_le_of_one_add_le (Fintype.card ι) (half_pos hμ8) hϱH
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱ'
  have hθS := mul_log_div_sub_one_le_half_of_one_add_le htS hϱ1 hϱS
  have h8a : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ four_pos) hϱ1 hϱ8θ).trans_eq
      (by ring)
  have h8G : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 4 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱ8G).trans_eq
      (by ring)
  have hcG := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ8 four_pos) two_pos) hϱG
  have h3 : 3 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 64 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ8 (by norm_num)) hϱ1 hϱ3).trans_eq
      (by ring)
  have hc64 := counting_le_of_one_add_le (Fintype.card ι) (div_pos hμ8 (by norm_num)) hϱ64
  have hHc := Hcs ε hε0 hε'
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ0
  have hμ8C := (show μ / 8 ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * cs * (y₀ ^ 2 * a₀))) / 2 by linarith only [hμS]).trans
    (div_le_div_of_nonneg_right hst (by norm_num))
  have hrH := min_eq_left hμ8C
  have key := H' N K k Ω hgeom hkK hN ϱ hϱP hsep W ε hε0 hεP' hW ν hν
    (hνl.trans (min_le_left _ _)) (hνK.trans (min_le_left _ _)) (hνl.trans (min_le_right _ _))
    (hνK.trans (min_le_right _ _)) hθ hcondν
    (by simpa only [zero_mul, add_zero] using
      (HQ ε 0 hε0 hε₃' le_rfl hB₀.le).trans (min_le_left _ _))
    (by simpa only [zero_mul, add_zero] using
      (HQ ε 0 hε0 hε₃' le_rfl hB₀.le).trans (min_le_right _ _))
    t ht0 ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_right hYB') _)
      (min_le_left _ _) (HB ε (cH * ε) hε0 hε' (mul_nonneg hcH hε0)
        (mul_le_mul_of_nonneg_left hε' hcH)))
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_left hYB) _)
      (min_le_right _ _) (HB ε (cH * ε) hε0 hε' (mul_nonneg hcH hε0)
        (mul_le_mul_of_nonneg_left hε' hcH)))
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ
    (by simpa only [zero_mul, add_zero] using HS ε 0 hε0 hε₄' le_rfl hB₄.le) hcond8
    _ _ rfl rfl hHc.1 hcond' _ y₀ a₀ rfl hy₀ ha₀
    (hθS.trans (div_le_div_of_nonneg_right hst (by norm_num))) (le_min h8a (h8a.trans hμ8C))
    (by rw [hrH]; exact hcH8) (by rw [hrH]; exact h8G) (by rw [hrH]; exact hcG)
    (by rw [hrH]; exact h3) (by rw [hrH]; exact hc64) εJ hεJ0 hJ
    (by rw [hrH]; linarith only [hμl]) (HJ εJ _ _ hεJ0 hεJ' hHc.2.2 hrH) Qb hQb
  exact hrH ▸ key

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35); `L ≥ 3`; the current is bounded by `ε_J ℓ⁻³` as in the class of rows, with the
same threshold as the plaquette constant.

**The covariant differences of the solutions of `u = s + Θ u` at the print's objects, at every
weight `ℓ^p`, with the rate and the constants chosen before the plaquette constant** (the gradient
form of `exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub_zpow`): for `L ≥ 3`, `a > 0` and
every integer `p` with `|p - 1| ≤ 3` there is `μ₀ > 0` such that for every rate `0 < μ ≤ μ₀`
there are `ε_* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a`, `p`, `μ` and the colour algebra
with `b`, `τ`, `proj`, bound before the volume, the depth, the geometry, the separation and the
background, such that at every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²` and current at most
`ε_J ℓ⁻³`, `0 ≤ ε, ε_J ≤ ε_*`: every solution of `u = s + Θ u` with
`‖s(y)‖ ≤ A ℓ(y)^p e^{-(μ/256) D(y, c₀)}` and
`‖(D s)(y, ξ)‖ ≤ A₁ ℓ(y)^{p-1} e^{-(μ/256) D(y, c₀)}` has
`‖(D u)(z, ξ)‖ ≤ (A₁ + A) ℓ(z)^{p-1} e^{-(μ/256) D(z, c₀)}` (at `p = -1`:
`exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub`). Proof: as there,
`exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_plaquette_zpow` at `p` with its regime
discharged. -/
theorem exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub_zpow [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∀ p : ℤ, (p - 1).natAbs ≤ 3 →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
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
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ)
          (A' A₁ : ℝ),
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
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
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
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        (∀ (y : ι → ZMod (towerSize L N K)) (ξ : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ s) (y, ξ)‖ ≤
            A₁ * layerScale L k Ω y ^ (p - 1) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ (z : ι → ZMod (towerSize L N K)) (ξ : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ u) (z, ξ)‖ ≤
            (A₁ + A') * layerScale L k Ω z ^ (p - 1) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  intro p hp
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  refine (exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_plaquette_zpow b τ htr hb (ι := ι) hL
    ha proj hproj p hp).elim fun Cρ h ↦ h.elim fun KQ h ↦ h.elim fun cH hX ↦ ?_
  have hCρ := hX.1
  have hKQ := hX.2.1
  have hcH := hX.2.2.1
  refine hX.2.2.2.elim fun K₀ h ↦ h.elim fun c_p h ↦ h.elim fun δ h ↦ h.elim fun c_g h ↦
    h.elim fun c_K h ↦ h.elim fun lam h ↦ h.elim fun lamK h ↦ h.elim fun K₀' h ↦
    h.elim fun c_g' h ↦ h.elim fun c_K' h ↦ h.elim fun lam' h ↦ h.elim fun lamK' h ↦
    h.elim fun C₁ h ↦ h.elim fun C₂ h ↦ h.elim fun lam₀ hY ↦ ?_
  have hK₀ := hY.1
  have hcp := hY.2.1
  have hδ := hY.2.2.1
  have hcg := hY.2.2.2.1
  have hcK := hY.2.2.2.2.1
  have hlam := hY.2.2.2.2.2.1
  have hlamK := hY.2.2.2.2.2.2.1
  have hK₀' := hY.2.2.2.2.2.2.2.1
  have hcg' := hY.2.2.2.2.2.2.2.2.1
  have hcK' := hY.2.2.2.2.2.2.2.2.2.1
  have hlam' := hY.2.2.2.2.2.2.2.2.2.2.1
  have hlamK' := hY.2.2.2.2.2.2.2.2.2.2.2.1
  have hC₁ := hY.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC₂ := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlam₀ := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have H := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨ν, ϱν, hν, hνl, hνK, hϱν1, Hν⟩ :=
    exists_rate_forall_log_div_sub_one_le hd hL1 (lt_min hlam hlam') (lt_min hlamK hlamK')
  have hK4 : 0 < min (4 * K₀)⁻¹ (4 * K₀')⁻¹ :=
    lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκν' := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν Cρ
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH (le_refl (0 : ℝ))
    hqr
  refine (H q₂ hq₂).elim fun εP h ↦ h.elim fun ϱP h ↦ h.elim fun νP hZ ↦ ?_
  have hεP := hZ.1
  have H' := hZ.2
  have hεc : 0 < min (min εP ε₃) ε₅ := lt_min (lt_min hεP hε₃) hε₅
  have hYB : 0 ≤ (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hYB' : 0 ≤ (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K' * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hP : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by positivity
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := min ((4 * K₀)⁻¹ / 4) ((4 * K₀')⁻¹ / 4)) (ε₀ := min (min εP ε₃) ε₅)
    (e₀ := cH * min (min εP ε₃) ε₅) (β := 4 * Fintype.card ι * (L : ℝ) ^ 2) (C := Cρ)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
        (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K' * layerSumConst (Fintype.card ι) L ν)))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν
    (lt_min (div_pos (inv_pos.2 (by positivity)) four_pos)
      (div_pos (inv_pos.2 (by positivity)) four_pos))
    hεc.le (mul_nonneg hcH hεc.le) (by positivity) hCρ hP (by positivity) (by positivity)
    (by positivity) hκν
  have hR := HR _ hεc.le (min_le_right _ _)
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCρ ha hq₂.le
    (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hR)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεc.le).2.1.trans_le (Hcs 0 le_rfl hεc.le).2.2
  have hκt := layerSumConst_pos (Fintype.card ι) L (by omega) (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₀0 : 0 < a₀ := by
    rw [ha₀]
    positivity
  have hZ0 : 0 < y₀ ^ 2 * a₀ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  refine ⟨min t (min (δ / 8) (min (ν / 2) (min (4 * min (t / 2 / 2)
      (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀)))) (256 * lam₀)))),
    lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν) (lt_min (by positivity)
      (by positivity)))), fun μ hμ hμ₀ ↦ ?_⟩
  have hμt : μ ≤ t := hμ₀.trans (min_le_left _ _)
  have hμδ : μ ≤ δ / 8 := hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμν : μ ≤ ν / 2 :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμS : μ ≤ 4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hμl : μ ≤ 256 * lam₀ := hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hμ8 : 0 < μ / 8 := div_pos hμ (by norm_num)
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ1 := layerSumConst_nonneg (Fintype.card ι) L μ
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκμ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hA : 0 ≤ 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (1 + √(Fintype.card ι)
      * (2 / (4 * K₀)⁻¹ *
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
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι
              + 2))) := by positivity
  have hU : 0 ≤ (Fintype.card ι * (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)
      + 1) ^ Fintype.card ι
              * KQ * (L : ℝ) ^ 2 *
            Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                + Fintype.card ι))) := by positivity
  have hQ : 0 ≤ KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
      Fintype.card ι)) := mul_nonneg hKQ (Real.exp_pos _).le
  have hLp : 0 ≤ (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| :=
    Real.rpow_nonneg (Nat.cast_nonneg L) _
  have hd1 : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 2) :=
    mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  have hd2 : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 4 / 2) :=
    mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  have hLm : 0 ≤ (L : ℝ) ^ (p - 1).natAbs := pow_nonneg (Nat.cast_nonneg L) _
  obtain ⟨εJs, hεJs, HJ⟩ := exists_pos_currentSmallness_le (layerSumConst (Fintype.card ι) L)
    (e := (Fintype.card ι : ℝ)) (cs := cs) hC₁ hC₂ hA hκμ8 hQ hLp (sq_nonneg (L : ℝ)) hd1 hU hd2
    hLm (layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 64))
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCρ
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH (le_refl (0 : ℝ))
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L + 2 * Fintype.card ι))
  refine ⟨min (min (min εP ε₃) ε₅) (min ε₄ εJs),
    max (max (max ϱP ϱν) (max (1 + 16 * Fintype.card ι * Real.log L / μ)
        (1 + 4 * Fintype.card ι * Real.log L / (μ / 8))))
      (max (max (max (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 2))
          (1 + 4 * Fintype.card ι * Real.log L / (t / 2)))
        (max (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
            min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))))
          (1 + 2 * 8 * Real.log L / (μ / 4))))
        (max (max (1 + 2 * 8 * Real.log L / (μ / 16))
            (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 4 / 2)))
          (max (1 + 2 * 3 * Real.log L / (μ / 8 / 32))
            (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 64))))),
    νP, lt_min hεc (lt_min hε₄ hεJs),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJs' hJ Qb hQb ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨⟨⟨hϱP, hϱν⟩, hϱμ, hϱ8⟩, ⟨⟨hϱH, hϱ'⟩, hϱS, hϱ8θ⟩, ⟨hϱ8G, hϱG⟩, hϱ3, hϱ64⟩ := hϱ
  have hε' : ε ≤ min (min εP ε₃) ε₅ := hεs.trans (min_le_left _ _)
  have hεP' : ε ≤ εP := hε'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₃' : ε ≤ ε₃ := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₄' : ε ≤ ε₄ := hεs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεJ' : εJ ≤ εJs := hεJs'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱ1 : 1 < ϱ := hϱν1.trans_le hϱν
  obtain ⟨hθ, hcondν⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have hcond8 := counting_le_of_one_add_le (Fintype.card ι) hμ8 hϱ8
  have hcH8 := counting_le_of_one_add_le (Fintype.card ι) (half_pos hμ8) hϱH
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱ'
  have hθS := mul_log_div_sub_one_le_half_of_one_add_le htS hϱ1 hϱS
  have h8a : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ four_pos) hϱ1 hϱ8θ).trans_eq
      (by ring)
  have h8G : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 4 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱ8G).trans_eq
      (by ring)
  have hcG := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ8 four_pos) two_pos) hϱG
  have h3 : 3 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 64 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ8 (by norm_num)) hϱ1 hϱ3).trans_eq
      (by ring)
  have hc64 := counting_le_of_one_add_le (Fintype.card ι) (div_pos hμ8 (by norm_num)) hϱ64
  have hHc := Hcs ε hε0 hε'
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ0
  have hμ8C := (show μ / 8 ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * cs * (y₀ ^ 2 * a₀))) / 2 by linarith only [hμS]).trans
    (div_le_div_of_nonneg_right hst (by norm_num))
  have hrH := min_eq_left hμ8C
  have key := H' N K k Ω hgeom hkK hN ϱ hϱP hsep W ε hε0 hεP' hW ν hν
    (hνl.trans (min_le_left _ _)) (hνK.trans (min_le_left _ _)) (hνl.trans (min_le_right _ _))
    (hνK.trans (min_le_right _ _)) hθ hcondν
    (by simpa only [zero_mul, add_zero] using
      (HQ ε 0 hε0 hε₃' le_rfl hB₀.le).trans (min_le_left _ _))
    (by simpa only [zero_mul, add_zero] using
      (HQ ε 0 hε0 hε₃' le_rfl hB₀.le).trans (min_le_right _ _))
    t ht0 ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_right hYB') _)
      (min_le_left _ _) (HB ε (cH * ε) hε0 hε' (mul_nonneg hcH hε0)
        (mul_le_mul_of_nonneg_left hε' hcH)))
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_left hYB) _)
      (min_le_right _ _) (HB ε (cH * ε) hε0 hε' (mul_nonneg hcH hε0)
        (mul_le_mul_of_nonneg_left hε' hcH)))
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ
    (by simpa only [zero_mul, add_zero] using HS ε 0 hε0 hε₄' le_rfl hB₄.le) hcond8
    _ _ rfl rfl hHc.1 hcond' _ y₀ a₀ rfl hy₀ ha₀
    (hθS.trans (div_le_div_of_nonneg_right hst (by norm_num))) (le_min h8a (h8a.trans hμ8C))
    (by rw [hrH]; exact hcH8) (by rw [hrH]; exact h8G) (by rw [hrH]; exact hcG)
    (by rw [hrH]; exact h3) (by rw [hrH]; exact hc64) εJ hεJ0 hJ
    (by rw [hrH]; linarith only [hμl]) (HJ εJ _ _ hεJ0 hεJ' hHc.2.2 hrH) Qb hQb
  exact hrH ▸ key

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

/-- Said first: a WITNESS, with the data of `le_two_mul_of_eq_add_gaugeDefect_sub_curved_witness`
(the `2 × 2` matrices, depth `K = k = 1`, the curved background of
`exists_curved_plaquette_current_depth_one` at the theorem's `ε_*`), at the theorem's largest rate
`μ = μ₀`, at every weight `p` with `|p - 1| ≤ 3`.

**The hypotheses of `exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub_zpow` hold together at
a curved background, and its conclusion holds there**: for `L ≥ 3`, directions `μ₀ < ν₀`, `a > 0`
and every such `p` there are a rate `μ > 0` of the theorem, a base `N + 1`, a geometry `Ω` of depth
`1` with a coarse bond, a background `W` of `2 × 2` unitaries whose plaquette in the plane
`(μ₀, ν₀)` is not `1` at any site, `ε > 0` and `ε_J ≥ 0`, the plaquettes within `ε ℓ(p)⁻²` of `1`
and the current at most `ε_J ℓ⁻³`, such that every solution of `u = s + Θ u` with
`‖s(y)‖ ≤ A ℓ(y)^p e^{-(μ/256) D(y, c₀)}` has `‖u(z)‖ ≤ 2 A ℓ(z)^p e^{-(μ/256) D(z, c₀)}`.
The theorem is applied at `N = ν_*`, `ϱ = ϱ_*` and `ε, ε_J ≤ ε_*`; its proof applies
`exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette_zpow` with every numeric hypothesis
discharged, so this is also a joint witness of that reduction.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background; the
theorem's hypotheses are on the objects only, its numeric regime is compiled in its proof;
(iii) non-degeneracy: the curvature, `ε > 0` and a coarse bond are stated in the same example.
Not (ii). NOT shown: `ε_J > 0`, `Θ ≠ 0` at this background, or a solution `u ≠ 0`. -/
theorem le_two_mul_of_eq_add_gaugeDefect_sub_zpow_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) (hp : (p - 1).natAbs ≤ 3) :
    ∃ μ : ℝ, 0 < μ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩,
                p.2) :
              ℝ) : ℂ))) →
      ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1)) (u s : (ι → ZMod (towerSize L (N + 1) 1)) × κ → ℂ)
          (A' : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
          ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c
              z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
                      gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N +
                                          1) 1
                                          contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ ((multiscaleLandauProjection univ L 1 Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                    contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c
              z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
                      gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                    contourFamily 1
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        (N + 1) 1))) κ → _)))
                            * (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                                    contourFamily 1 Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                            contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L (N
                                + 1) 1)) × κ ↦
                  ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1
                      Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)
                          *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L 1 Ω y ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
        ∀ z, ‖euclideanField u z‖ ≤ 2 * A' * layerScale L 1 Ω z ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω z c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub_zpow b τ htr hb (ι := ι) (κ := κ) hL
    ha proj hproj p hp).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun εs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs H.1 proj
  exact ⟨μ, h.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le hεs hW εJ hJ0
      hJs hJ⟩

/-- Said first: a WITNESS, with the data of `grad_le_of_eq_add_gaugeDefect_sub_curved_witness` (the
`2 × 2` matrices, depth `K = k = 1`, the curved background of
`exists_curved_plaquette_current_depth_one` at the theorem's `ε_*`), at the theorem's largest rate
`μ = μ₀`, at every weight `p` with `|p - 1| ≤ 3`.

**The hypotheses of `exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub_zpow` hold together at a
curved background, and its conclusion holds there**: for `L ≥ 3`, directions `μ₀ < ν₀`, `a > 0`
and every such `p` there are a rate `μ > 0` of the theorem, a base `N + 1`, a geometry `Ω` of depth
`1` with a coarse bond, a background `W` of `2 × 2` unitaries whose plaquette in the plane
`(μ₀, ν₀)` is not `1` at any site, `ε > 0` and `ε_J ≥ 0`, the plaquettes within `ε ℓ(p)⁻²` of `1`
and the current at most `ε_J ℓ⁻³`, such that every solution of `u = s + Θ u` with the weighted
bounds of `s` and `D s` at `ℓ^p` and `ℓ^{p-1}` has
`‖(D u)(z, ξ)‖ ≤ (A₁ + A) ℓ(z)^{p-1} e^{-(μ/256) D(z, c₀)}`. The theorem is applied at `N = ν_*`,
`ϱ = ϱ_*` and `ε, ε_J ≤ ε_*`; its proof applies
`exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_plaquette_zpow` with every numeric hypothesis
discharged, so this is also a joint witness of that reduction.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background; the
theorem's hypotheses are on the objects only, its numeric regime is compiled in its proof;
(iii) non-degeneracy: the curvature, `ε > 0` and a coarse bond are stated in the same example.
Not (ii). NOT shown: `ε_J > 0`, `Θ ≠ 0` at this background, or a solution `u ≠ 0`. -/
theorem grad_le_of_eq_add_gaugeDefect_sub_zpow_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) (hp : (p - 1).natAbs ≤ 3) :
    ∃ μ : ℝ, 0 < μ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩,
                p.2) :
              ℝ) : ℂ))) →
      ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1)) (u s : (ι → ZMod (towerSize L (N + 1) 1)) × κ → ℂ)
          (A' A₁ : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
          ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c
              z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
                      gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N +
                                          1) 1
                                          contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ ((multiscaleLandauProjection univ L 1 Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                    contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c
              z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
                      gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                    contourFamily 1
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        (N + 1) 1))) κ → _)))
                            * (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                                    contourFamily 1 Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                            contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L (N
                                + 1) 1)) × κ ↦
                  ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1
                      Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)
                          *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L 1 Ω y ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
        (∀ (y : ι → ZMod (towerSize L (N + 1) 1)) (ξ : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ s) (y, ξ)‖ ≤
            A₁ * layerScale L 1 Ω y ^ (p - 1) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
        ∀ (z : ι → ZMod (towerSize L (N + 1) 1)) (ξ : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ u) (z, ξ)‖ ≤
            (A₁ + A') * layerScale L 1 Ω z ^ (p - 1) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω z c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub_zpow b τ htr hb (ι := ι) (κ := κ) hL
    ha proj hproj p hp).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun εs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs H.1 proj
  exact ⟨μ, h.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le hεs hW εJ hJ0
      hJs hJ⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette_zpow

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_plaquette_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_plaquette_zpow

/-- info:
'LatticeGauge.Multiscale.exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub_zpow

/-- info:
'LatticeGauge.Multiscale.exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub_zpow

/-- info:
'LatticeGauge.Multiscale.le_two_mul_of_eq_add_gaugeDefect_sub_zpow_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.le_two_mul_of_eq_add_gaugeDefect_sub_zpow_curved_witness

/-- info:
'LatticeGauge.Multiscale.grad_le_of_eq_add_gaugeDefect_sub_zpow_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.grad_le_of_eq_add_gaugeDefect_sub_zpow_curved_witness
