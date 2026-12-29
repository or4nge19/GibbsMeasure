/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticPerSite
public import GibbsMeasure.Mathlib.Analysis.Calculus.SymmetricSecondDifference

/-!
# The constant-curvature coefficient under a rescaling of the flux

`MagneticKernel.curvatureCoeff Θ h₀ h₁` is the coefficient of `s²` of
`P(s) = perSiteLogDet (s Θ) (h₀ s) (h₁ s)`: the limit of `(P(s) + P(-s) - 2 P(0)) / (2 s²)` along
the quantized fluxes of `Θ`. Rescaling the flux, `Θ ↦ c Θ` with the families read at `c σ`, rescales
the coefficient by `c²`:

* `MagneticKernel.intPhase_smul`, `MagneticKernel.quantizedFluxes_smul`: `intPhase (c Θ) =
  c intPhase Θ`, and `σ` is a quantized flux of `c Θ` iff `c σ` is one of `Θ`, `c ≠ 0`;
* `MagneticKernel.tendsto_secondDiff_smul_iff`: the second difference of the rescaled family tends
  to `c² b` iff that of the family tends to `b` (`tendsto_secondDiff_comp_const_mul_iff`);
* `MagneticKernel.curvatureCoeff_smul`, `MagneticKernel.curvatureCoeff_smul_of_tendsto`:
  `curvatureCoeff (c Θ) (h₀ (c ·)) (h₁ (c ·)) = c² curvatureCoeff Θ h₀ h₁` when the quantized
  fluxes of `Θ` accumulate at `0` and one of the two second differences converges.

Where the quantized fluxes do not accumulate, or the second difference has no limit,
`curvatureCoeff` is a choice and no identity is claimed.
-/

@[expose] public section

open Filter Topology

namespace MagneticKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq ι] in
/-- **The phase of a rescaled form is the rescaled phase**: `intPhase (c Θ) = c intPhase Θ`. -/
theorem intPhase_smul (c : ℝ) (Θ : ι → ι → ℝ) : intPhase (c • Θ) = c • intPhase Θ :=
  AddMonoidHom.ext fun v ↦ AddMonoidHom.ext fun w ↦ by
    simp only [intPhase_apply, Pi.smul_apply, smul_eq_mul, AddMonoidHom.smul_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

omit [DecidableEq ι] in
/-- **The quantized fluxes of a rescaled form**: `σ` is a quantized flux of `c Θ` iff `c σ` is
one of `Θ`, for `c ≠ 0`. -/
theorem quantizedFluxes_smul {c : ℝ} (hc : c ≠ 0) (Θ : ι → ι → ℝ) :
    quantizedFluxes ι (c • Θ) = (c * ·) ⁻¹' quantizedFluxes ι Θ := by
  ext σ
  change (σ ≠ 0 ∧ ∃ N : ℕ, 0 < N ∧ IsTorusQuantized N (σ • intPhase (c • Θ))) ↔
    (c * σ ≠ 0 ∧ ∃ N : ℕ, 0 < N ∧ IsTorusQuantized N ((c * σ) • intPhase Θ))
  rw [intPhase_smul, smul_smul, mul_comm σ c, mul_ne_zero_iff, and_iff_right hc]

/-- **The second symmetric difference of a family with rescaled flux** (at the per-site
log-determinant difference): for `c ≠ 0`, the second difference of
`σ ↦ perSiteLogDet (σ (c Θ)) (h₀ (c σ)) (h₁ (c σ))` tends to `c² b` along the quantized fluxes of
`c Θ` iff the second difference of `s ↦ perSiteLogDet (s Θ) (h₀ s) (h₁ s)` tends to `b` along the
quantized fluxes of `Θ` (`tendsto_secondDiff_comp_const_mul_iff`). -/
theorem tendsto_secondDiff_smul_iff {c b : ℝ} (hc : c ≠ 0) (Θ : ι → ι → ℝ)
    (h₀ h₁ : ℝ → (ι → ℤ) → Matrix n n ℂ) :
    Tendsto (fun σ ↦ (perSiteLogDet (σ • intPhase (c • Θ)) (h₀ (c * σ)) (h₁ (c * σ)) +
          perSiteLogDet ((-σ) • intPhase (c • Θ)) (h₀ (c * -σ)) (h₁ (c * -σ)) -
        2 * perSiteLogDet ((0 : ℝ) • intPhase (c • Θ)) (h₀ (c * 0)) (h₁ (c * 0))) /
          (2 * σ ^ 2))
        (𝓝[quantizedFluxes ι (c • Θ)] 0) (𝓝 (c ^ 2 * b)) ↔
      Tendsto (fun s ↦ (perSiteLogDet (s • intPhase Θ) (h₀ s) (h₁ s) +
          perSiteLogDet ((-s) • intPhase Θ) (h₀ (-s)) (h₁ (-s)) -
        2 * perSiteLogDet ((0 : ℝ) • intPhase Θ) (h₀ 0) (h₁ 0)) / (2 * s ^ 2))
        (𝓝[quantizedFluxes ι Θ] 0) (𝓝 b) := by
  have e : (fun σ ↦ (perSiteLogDet (σ • intPhase (c • Θ)) (h₀ (c * σ)) (h₁ (c * σ)) +
          perSiteLogDet ((-σ) • intPhase (c • Θ)) (h₀ (c * -σ)) (h₁ (c * -σ)) -
        2 * perSiteLogDet ((0 : ℝ) • intPhase (c • Θ)) (h₀ (c * 0)) (h₁ (c * 0))) /
          (2 * σ ^ 2)) = fun σ ↦
        (perSiteLogDet ((c * σ) • intPhase Θ) (h₀ (c * σ)) (h₁ (c * σ)) +
          perSiteLogDet ((-(c * σ)) • intPhase Θ) (h₀ (-(c * σ))) (h₁ (-(c * σ))) -
        2 * perSiteLogDet ((0 : ℝ) • intPhase Θ) (h₀ 0) (h₁ 0)) / (2 * σ ^ 2) := by
    funext σ
    simp only [intPhase_smul, smul_smul, mul_neg, mul_zero, zero_mul, neg_mul, mul_comm σ c]
  rw [e, quantizedFluxes_smul hc]
  exact tendsto_secondDiff_comp_const_mul_iff
    (P := fun s ↦ perSiteLogDet (s • intPhase Θ) (h₀ s) (h₁ s)) hc

/-- **The constant-curvature coefficient scales with the square of the flux**: for `c ≠ 0`, if
the quantized fluxes of `Θ` accumulate at `0` and the second symmetric difference of
`s ↦ perSiteLogDet (s Θ) (h₀ s) (h₁ s)` converges along them, then
`curvatureCoeff (c Θ) (h₀ (c ·)) (h₁ (c ·)) = c² curvatureCoeff Θ h₀ h₁`. Where
the second difference has no limit `curvatureCoeff` is a choice and no identity is claimed. -/
theorem curvatureCoeff_smul {c b : ℝ} (hc : c ≠ 0) {Θ : ι → ι → ℝ}
    {h₀ h₁ : ℝ → (ι → ℤ) → Matrix n n ℂ} [(𝓝[quantizedFluxes ι Θ] (0 : ℝ)).NeBot]
    (h : Tendsto (fun s ↦ (perSiteLogDet (s • intPhase Θ) (h₀ s) (h₁ s) +
          perSiteLogDet ((-s) • intPhase Θ) (h₀ (-s)) (h₁ (-s)) -
        2 * perSiteLogDet ((0 : ℝ) • intPhase Θ) (h₀ 0) (h₁ 0)) / (2 * s ^ 2))
        (𝓝[quantizedFluxes ι Θ] 0) (𝓝 b)) :
    curvatureCoeff (c • Θ) (fun σ ↦ h₀ (c * σ)) (fun σ ↦ h₁ (c * σ)) =
      c ^ 2 * curvatureCoeff Θ h₀ h₁ := by
  have : (𝓝[quantizedFluxes ι (c • Θ)] (0 : ℝ)).NeBot := by
    rw [quantizedFluxes_smul hc]
    exact (nhdsWithin_preimage_const_mul_neBot_iff hc _).2 ‹_›
  have h1 := (tendsto_secondDiff_smul_iff hc Θ h₀ h₁).2 h
  have e1 : curvatureCoeff (c • Θ) (fun σ ↦ h₀ (c * σ)) (fun σ ↦ h₁ (c * σ)) = c ^ 2 * b :=
    h1.limUnder_eq
  have e0 : curvatureCoeff Θ h₀ h₁ = b := h.limUnder_eq
  rw [e1, e0]

/-- `curvatureCoeff_smul` from the convergence of the rescaled family, the form in which the
sector columns of the tower provide it (their jets are jets of `σ ↦ h(s₀ σ)`). -/
theorem curvatureCoeff_smul_of_tendsto {c b : ℝ} (hc : c ≠ 0) {Θ : ι → ι → ℝ}
    {h₀ h₁ : ℝ → (ι → ℤ) → Matrix n n ℂ} [(𝓝[quantizedFluxes ι Θ] (0 : ℝ)).NeBot]
    (h : Tendsto (fun σ ↦ (perSiteLogDet (σ • intPhase (c • Θ)) (h₀ (c * σ)) (h₁ (c * σ)) +
          perSiteLogDet ((-σ) • intPhase (c • Θ)) (h₀ (c * -σ)) (h₁ (c * -σ)) -
        2 * perSiteLogDet ((0 : ℝ) • intPhase (c • Θ)) (h₀ (c * 0)) (h₁ (c * 0))) /
          (2 * σ ^ 2))
        (𝓝[quantizedFluxes ι (c • Θ)] 0) (𝓝 b)) :
    curvatureCoeff (c • Θ) (fun σ ↦ h₀ (c * σ)) (fun σ ↦ h₁ (c * σ)) =
      c ^ 2 * curvatureCoeff Θ h₀ h₁ := by
  have e : c ^ 2 * (b / c ^ 2) = b := by field_simp
  rw [← e] at h
  exact curvatureCoeff_smul hc ((tendsto_secondDiff_smul_iff hc Θ h₀ h₁).1 h)

end MagneticKernel

/-! ### Axiom guards -/

/-- info: 'MagneticKernel.intPhase_smul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.intPhase_smul

/-- info: 'MagneticKernel.quantizedFluxes_smul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.quantizedFluxes_smul

/-- info: 'MagneticKernel.tendsto_secondDiff_smul_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.tendsto_secondDiff_smul_iff

/-- info: 'MagneticKernel.curvatureCoeff_smul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.curvatureCoeff_smul

/-- info: 'MagneticKernel.curvatureCoeff_smul_of_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.curvatureCoeff_smul_of_tendsto
