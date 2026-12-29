/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverageCoarse
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCellAverageCoercive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCoerciveBackground
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageCellSumComparison
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameCoercive

/-!
# Coercivity of the gauge-fixed form with the Landau projection of the print's average

NO PRINTED COUNTERPART: an internal step toward the coercivity of the operator `Δ_a(U)` of
T. Bałaban, CMP 99 (1985), 389, (3.26), p. 395, with the print's average `Q'_j(U)` of
(3.18)–(3.19), p. 393 (Theorem 3.11, p. 416, states the positivity without a bound). AGAINST THE
PRINT'S SETTING, FIRST: the print's operator is on `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`
((3.26)–(3.27), p. 395), here the first domain is the whole torus; the line sums are the covariant
model of (3.16), p. 393 (`levelLineSumMatrix`), not the print's `Q_j(U)`; the hypothesis on the
background is the plaquettes only, `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, weaker than (3.35); the average is
taken in a unitary representation `ρ` with `‖ρ u - 1‖ ≤ C_ρ ‖u - 1‖`, for every contour family;
the volume hypothesis `4 L^k ≤ L^K N`.

`exists_sum_mul_norm_sq_le_gaugeFixed_gaugeAverage_of_plaquette_map`: the text of
`sum_mul_norm_sq_le_gaugeFixed_of_near_layerCellSum` at the print's average, with every analytic
input of the two averagings discharged and the smallness conditions met by one `ε₁` chosen before
the volume; the instance at the frame `contourFrame` of the tower (0.4), whose kernel is the print's
average (`exists_isUniformAveragingFrame_contourFrame`), of the frame-generic
`IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_gaugeFixed`
(MultiscaleAveragingFrameCoercive.lean), which carries the proof (the kernel's inputs from its
conjunct `IsAveragingKernel`; the covariant
cell sum: `exists_sum_mul_norm_inv_cornerGreenSq_mulVec_sq_le` and
`multiscaleOperatorOn_scale_bounds_le`).
-/

@[expose] public section

open Finset Matrix SimpleGraph Filter
open scoped Topology

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- NO PRINTED COUNTERPART: an internal step toward CMP 99 (1985), 389, (3.26), p. 395, with the
average `Q'_j(U)` of (3.18)–(3.19), p. 393. AGAINST THE PRINT'S SETTING, FIRST: the print's
operator is on `Ω₀` with Dirichlet conditions, here the first domain is the torus; the line sums
are the covariant model of (3.16); the plaquettes only, weaker than (3.35); the average in a
representation `ρ`, every contour family; `4 L^k ≤ L^K N`.

**Coercivity of the gauge-fixed form with the Landau projection of the print's average, uniformly
in the volume, the depth, the domains, the contour family and the background**: for `L ≥ 2` and
`a > 0` there are `K₁ ≥ 0`, `ϱ₀` and `ε₁ > 0`, bound after `ρ`, `C_ρ`, `L` and `a` and before `N`,
`K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U` and `A`, such that on every multiscale geometry of depth
`k ≤ K` on the tower torus with `4 L^k ≤ L^K N`, separated by `ϱ ≥ ϱ₀`, for every contour family
and every `U` with `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²` on every plaquette, with `Q'` the cell matrix of the
print's kernel of `U` in `ρ` and `R'` its Landau projection at the coupling `1`,
`∑_b ℓ_b⁻² ‖A_b‖² ≤ K₁ (‖C(ρ ∘ U) A‖² + ‖R' D* A‖² + lineAverageEnergy (ρ ∘ U) a A)`. -/
theorem exists_sum_mul_norm_sq_le_gaugeFixed_gaugeAverage_of_plaquette_map
    {B : Type*} [CStarAlgebra B] (ρ : unitary B →* unitary (𝔼 →L[ℂ] 𝔼)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary B, ‖(ρ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cρ * ‖(u : B) - 1‖)
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₁ ϱ₀ ε₁ : ℝ, 0 ≤ K₁ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → 4 * L ^ k ≤ towerSize L N K →
      o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary B) : B) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ A : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤ K₁ *
          (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) (ρ ∘ U) *ᵥ A) p‖ ^ 2 +
            ∑ x, ‖(multiscaleLandauProjection univ L k Ω (ρ ∘ U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) 1 *ᵥ
              (((torusDiffMatrix (ρ ∘ U)).submatrix id Subtype.val)ᴴ *ᵥ A)) x‖ ^ 2 +
            lineAverageEnergy univ o L k Ω (ρ ∘ U) a A) := by
  obtain ⟨γ, ε₀, ϱ₁, -, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₁, ϱ₀, ε₁, hK₁, hε₁, H⟩ := hΦ.exists_sum_mul_norm_sq_le_gaugeFixed hε₀ hC hCρ hρ hL ha
  exact ⟨K₁, ϱ₀, ε₁, hK₁, hε₁, fun N K _ k Ω o hgeom hkK h4L ho ho' ϱ hϱ hsep F hF U hU A ↦
    H N K k Ω o hgeom hkK (Nat.zero_le _) h4L ho ho' ϱ hϱ hsep F hF U ε₁ hε₁.le le_rfl hU A⟩

end LatticeGauge.Multiscale
