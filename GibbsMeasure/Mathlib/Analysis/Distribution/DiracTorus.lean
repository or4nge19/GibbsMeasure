/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracKernel
public import GibbsMeasure.Mathlib.Analysis.Fourier.BoxFourier
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.LpDiagonal
public import GibbsMeasure.Mathlib.Analysis.Fourier.PoissonSummation.EuclideanSpace
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.OperatorValuedIntegral
public import GibbsMeasure.Mathlib.Analysis.PSeries.LatticeExp

/-!
# The Dirac resolvent on the antiperiodic torus

On the torus `T_R = ℝ³ / Rℤ³` with spinors antiperiodic in all three directions, the momenta are
`ξ_n = (n + ½) / R`, `n ∈ ℤ³` (`EuclideanSpace.shiftedFreq R halfShift`), and in the momentum
representation `ℓ²(ℤ³; F)`:

* the **torus Dirac resolvent** `S^R` is the multiplier `s(ξ_n)` of the Dirac symbol
  (`MeasureTheory.Lp.diracTorusResolvent`), of norm at most `M⁻¹`;
* for an operator field `A` supported in the box `B = c + [0, R)³`, the **torus vertex** is
  `V^R = ι A ι†` (`MeasureTheory.Lp.diracTorusVertex`), `ι` the antiperiodic box Fourier transform
  (`EuclideanSpace.boxFourier`); its matrix elements are
  `⟪δ_m ⊗ v, V^R (δ_n ⊗ w)⟫ = R⁻³ ⟪v, 𝓕 A (ξ_m - ξ_n) w⟫`
  (`MeasureTheory.Lp.diracTorusVertex_single_apply`), the multiplication by the periodization of
  `A` in the momentum basis;
* the **compressed torus resolvent** `T̃ = ι† S^R ι` on `L²(ℝ³; F)`
  (`MeasureTheory.Lp.diracTorusCompression`) has, between Schwartz functions vanishing off `B`,
  the momentum Riemann sums `⟪φ, T̃ ψ⟫ = R⁻³ ∑_n ⟪𝓕 φ (ξ_n), s(ξ_n) 𝓕 ψ (ξ_n)⟫`
  (`MeasureTheory.Lp.inner_diracTorusCompression_toLp`).

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §1.1 (`𝒫_R`, `S^R`, `a^R`, `b_R(f)`) and §4.
-/

@[expose] public section

open MeasureTheory Real Module Filter Set
open scoped FourierTransform RealInnerProductSpace ComplexInnerProductSpace SchwartzMap ENNReal
  BoundedContinuousFunction

noncomputable section

namespace MeasureTheory.Lp

open ContinuousLinearMap EuclideanSpace

/-- The antiperiodic shift `θ = ½`. -/
abbrev halfShift : Fin 3 → ℝ := fun _ ↦ 1 / 2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {γ : Fin 3 → F →L[ℂ] F}

/-- **The torus Dirac resolvent** `S^R`: the multiplier `s(ξ_n)`, `ξ_n = (n + ½)/R`, on
`ℓ²(ℤ³; F)`. -/
def diracTorusResolvent (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) (R : ℝ) :
    lp (fun _ : Fin 3 → ℤ ↦ F) 2 →L[ℂ] lp (fun _ : Fin 3 → ℤ ↦ F) 2 :=
  lp.diagonal (fun n ↦ diracSymbol γ M (shiftedFreq R halfShift n))
    fun _ ↦ hγ.norm_diracSymbol_le hM _

theorem diracTorusResolvent_apply (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) (R : ℝ)
    (a : lp (fun _ : Fin 3 → ℤ ↦ F) 2) (n : Fin 3 → ℤ) :
    diracTorusResolvent hγ hM R a n = diracSymbol γ M (shiftedFreq R halfShift n) (a n) :=
  lp.diagonal_apply _ _ _ _

theorem norm_diracTorusResolvent_le (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) (R : ℝ) :
    ‖diracTorusResolvent hγ hM R‖ ≤ M⁻¹ :=
  lp.norm_diagonal_le _ _ (inv_nonneg.2 hM.le)

variable [FiniteDimensional ℂ F]

/-- **The torus vertex** `V^R = ι A ι†` of an operator field `A`, `ι` the antiperiodic Fourier
transform of the box `c + [0, R)³`. -/
def diracTorusVertex {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ)
    (A : EuclideanSpace ℝ (Fin 3) →ᵇ (F →L[ℂ] F)) :
    lp (fun _ : Fin 3 → ℤ ↦ F) 2 →L[ℂ] lp (fun _ : Fin 3 → ℤ ↦ F) 2 :=
  boxFourier hR halfShift c ∘L mulL 2 volume A ∘L adjoint (boxFourier hR halfShift c)

/-- **The compressed torus resolvent** `T̃ = ι† S^R ι` on `L²(ℝ³; F)`. -/
def diracTorusCompression (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) {R : ℝ} (hR : 0 < R)
    (c : Fin 3 → ℝ) :
    Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) →L[ℂ]
      Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  adjoint (boxFourier hR halfShift c) ∘L diracTorusResolvent hγ hM R ∘L
    boxFourier hR halfShift c

/-- **Matrix elements of the compressed torus resolvent**:
`⟪φ, T̃ ψ⟫ = ∑_n ⟪c_n(φ), s(ξ_n) c_n(ψ)⟫`. -/
theorem inner_diracTorusCompression (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) {R : ℝ}
    (hR : 0 < R) (c : Fin 3 → ℝ) (φ ψ : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    ⟪φ, diracTorusCompression hγ hM hR c ψ⟫ =
      ∑' n, ⟪boxCoeff R halfShift c φ n,
        diracSymbol γ M (shiftedFreq R halfShift n) (boxCoeff R halfShift c ψ n)⟫ := by
  rw [diracTorusCompression, comp_apply, comp_apply, adjoint_inner_right, lp.inner_eq_tsum]
  rfl

end MeasureTheory.Lp
