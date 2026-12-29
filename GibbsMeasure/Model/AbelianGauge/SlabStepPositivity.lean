/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabChamberFold
public import GibbsMeasure.Model.AbelianGauge.SliceDeterminant

/-!
# The source-free step operator is positive: reflection positivity at a link plane

On the photon lattice `T × Y` with the time step `τ`, a slab of one step between the site planes
`t` and `t + 1` has the link plane `t + 1/2` in its middle. Its reflection-symmetric integrand
without insertions (`chamberSymSlabIntegrand` with `Yu = Yl = 1`) has the matrix part
`N(x')ᴴ u(θ) N(x)` (`chamberSymSlabMatrix_one_one`, `chamberSymSlabIntegrand_one_one_apply`): the
weighted half-slab matrices `N = slabMatrix` of the two mirror slices around the phase characters
`u(θ)` of the charges of the link-plane crossing modes (`prod_slabModePhase_eq_phaseCharacter`).
Summing the electric integers of the closed step and integrating its temporal gauge parameters
turns the electric Gaussian and the phases into the charged electric kernel
(`integral_ite_isStep_gaugeCharacter_mul_exp`), which is the composition of two half kernels
([LP] `eq:slab-electric-square-root`). Hence the slab kernel of the step is the kernel of `X⋆ X`
(`slabKernel_chamberSymSlabIntegrand_one_one`), `X = slabSliceX` the slice operator `K^{1/2} M` of
the weighted half-slab matrices scaled by `√c`, `c = (2π)^{|Y¹|/2} r^{|Y⁰|}` (`stepConst`), and

`𝔖[G♯] = X⋆ X ≥ 0`

(`slabOp_chamberSymSlabIntegrand_one_one`, `slabOp_chamberSymSlabIntegrand_one_one_nonneg`).
This is reflection positivity of the chamber QED step at a link plane at the level of slab
operators: in a reflected fold whose period has a link plane in the middle, the period operator
is `A⋆ 𝔖[G♯] A ≥ 0`, and its traces are Schatten-monotone in the number of periods
(`ContinuousLinearMap.tsum_enorm_inner_pow_mul_apply_le`; [VT] `eq:transfer-fold-trace`,
`eq:transfer-fold-upper` at half-integer cell width).

The operator identities are stated on `L²(G × J)` of the slab operators (slice configurations of
`Configuration e' r 1`); the slice operators of `SliceOperator` are stated for `k + 1`, and their
kernels are transported as functions (`hasL2Kernel_slabSliceX`,
`hasL2Kernel_adjoint_comp_slabSliceX`), not as operators.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §5.1: `eq:slab-slice-determinant`, `eq:slab-electric-operators`,
  `eq:slab-electric-square-root`.
* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`VTM1.tex`), §3.1, `eq:transfer-fold-trace`.
-/

@[expose] public section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra Real
open scoped ENNReal ComplexConjugate

namespace AbelianGauge

/-! ### The electric step: Gaussian, electric integers and gauge parameters -/

section Step

variable {Y : Type*} [AddCommGroup Y] [Fintype Y] {n : ℕ} {e' : Fin n → Y} {r : ℝ}

/-- The electric Gaussian of a step as a fibre sum over its electric integers. -/
theorem tsum_ite_isStep_exp_eq (hr : r ≠ 0) (x x' : Configuration e' r 1)
    (a : CubicalCell Y (Fin n) 0 → ℝ) :
    (∑' k : CubicalCell Y (Fin n) 1 → ℤ, (open Classical in
      if IsStep e' r x x' k then Real.exp (-(∑ b, stepField e' r x x' a k b ^ 2) / 2) else 0)) =
      √(2 * π) ^ Fintype.card (CubicalCell Y (Fin n) 1) *
        heatFibre e' r 1 1 (x' - x - realShift e' r 1 (coboundary e' 0 a)) := by
  classical
  have h := tsum_isStep_eq_fibreDensity hr
    (fun F ↦ ENNReal.ofReal (Real.exp (-(∑ b, (F b + (0 : CubicalCell Y (Fin n) 1 → ℝ) b) ^ 2) /
      2))) x x' a
  have hT := toReal_fibreDensity_shiftedGaussian (e := e') (k := 1) hr 0
    (x' - x - realShift e' r 1 (coboundary e' 0 a))
  rw [← h, ENNReal.tsum_toReal_eq fun k ↦ by split_ifs <;> simp, map_zero, add_zero] at hT
  rw [← hT]
  refine tsum_congr fun k ↦ ?_
  split_ifs
  · simp only [Pi.zero_apply, add_zero]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  · simp

omit [Fintype Y] in
theorem measurable_ite_isStep [Finite Y] (hr : r ≠ 0) (x x' : Configuration e' r 1)
    {f : (CubicalCell Y (Fin n) 0 → ℝ) → (CubicalCell Y (Fin n) 1 → ℝ) → ℂ}
    (hf : Measurable fun q : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℝ) ↦
      f q.1 q.2) :
    Measurable fun u : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) ↦
      (open Classical in if IsStep e' r x x' u.2 then f u.1 (stepField e' r x x' u.1 u.2) else 0)
    := by
  classical
  refine Measurable.ite ?_ (hf.comp (measurable_fst.prodMk ?_)) measurable_const
  · exact (measurableSet_isStep (e' := e') hr).preimage
      (f := fun u : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) ↦
        ((x, x'), u.2)) (by fun_prop)
  · exact (measurable_stepField (e' := e') hr).comp
      (f := fun u : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) ↦ ((x, x'), u))
      (by fun_prop)

/-- **The electric Gaussian of the closed steps has finite integral** over the gauge parameters
and the electric integers. -/
theorem lintegral_ite_isStep_exp_lt_top (hr : 0 < r) (x x' : Configuration e' r 1) :
    ∫⁻ u, (open Classical in if IsStep e' r x x' u.2 then
        ENNReal.ofReal (Real.exp (-(∑ b, stepField e' r x x' u.1 u.2 b ^ 2) / 2)) else 0)
      ∂((Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r).prod Measure.count) < ⊤ := by
  classical
  set h : (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞ :=
    fun v ↦ ENNReal.ofReal (Real.exp (-(∑ b, v b ^ 2) / 2))
  have hh : Measurable h := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((Finset.measurable_sum _ fun b _ ↦ (measurable_pi_apply b).pow_const 2).neg.div_const 2))
  have hF : Measurable fun u : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) ↦
      if IsStep e' r x x' u.2 then h (stepField e' r x x' u.1 u.2) else 0 := by
    refine Measurable.ite ?_ (hh.comp ?_) measurable_const
    · exact (measurableSet_isStep (e' := e') hr.ne').preimage
        (f := fun u : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) ↦
          ((x, x'), u.2)) (by fun_prop)
    · exact (measurable_stepField (e' := e') hr.ne').comp
        (f := fun u : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) ↦
          ((x, x'), u)) (by fun_prop)
  have hvol : (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) Set.univ ≠ ⊤ := by
    rw [Measure.pi_univ]
    exact ENNReal.prod_ne_top fun _ _ ↦ by simp [boxMeasure₁]
  calc ∫⁻ u, (if IsStep e' r x x' u.2 then h (stepField e' r x x' u.1 u.2) else 0)
        ∂((Measure.pi fun _ ↦ boxMeasure₁ r).prod Measure.count)
      = ∫⁻ a, fibreDensity e' r 1 h (x' - x - realShift e' r 1 (coboundary e' 0 a))
          ∂(Measure.pi fun _ ↦ boxMeasure₁ r) := by
        rw [lintegral_prod _ hF.aemeasurable]
        refine lintegral_congr fun a ↦ ?_
        rw [lintegral_count, ← tsum_isStep_eq_fibreDensity hr.ne' h x x' a]
    _ ≤ ∫⁻ _, ENNReal.ofReal (2 + √(π / (1 / 2)) / r) ^
          Fintype.card (CubicalCell Y (Fin n) 1) ∂(Measure.pi fun _ ↦ boxMeasure₁ r) :=
        lintegral_mono fun a ↦ fibreDensity_gaussian_le hr _
    _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hvol.lt_top

/-- **The charged electric step is integrable** over the gauge parameters and the electric
integers: `(a, k) ↦ [closed] χ_ζ(a) e^{-‖F^el‖²/2}`. -/
theorem integrable_ite_isStep_gaugeCharacter_mul_exp (hr : 0 < r) (x x' : Configuration e' r 1)
    (ζ : CubicalCell Y (Fin n) 0 → ℤ) :
    Integrable (fun u : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) ↦
      (open Classical in if IsStep e' r x x' u.2 then gaugeCharacter r ζ u.1 *
        (Real.exp (-(∑ b, stepField e' r x x' u.1 u.2 b ^ 2) / 2) : ℂ) else 0))
      ((Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r).prod Measure.count) := by
  classical
  refine ⟨(measurable_ite_isStep hr.ne' x x' (f := fun a v ↦ gaugeCharacter r ζ a *
    (Real.exp (-(∑ b, v b ^ 2) / 2) : ℂ)) ?_).aestronglyMeasurable,
    (lt_of_le_of_lt (lintegral_mono fun u ↦ ?_) (lintegral_ite_isStep_exp_lt_top hr x x'))⟩
  · exact ((measurable_gaugeCharacter ζ).comp measurable_fst).mul
      (Complex.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum _
        fun b _ ↦ ((measurable_pi_apply b).comp measurable_snd).pow_const 2).neg.div_const 2)))
  · dsimp only
    split_ifs
    · rw [enorm_mul, enorm_gaugeCharacter, one_mul, enorm_complex_ofReal,
        abs_of_nonneg (Real.exp_pos _).le]
    · simp

/-- **The charged electric step** ([LP] `eq:slab-external-trace`, one step): summing the
electric integers of the closed steps and integrating the gauge parameters,
`∫_{(a, k) closed} χ_ζ(a) e^{-‖F^el‖²/2} = (2π)^{|Y¹|/2} r^{|Y⁰|} K_ζ(x' - x)`, `K_ζ` the
electric kernel of the charge `ζ`. -/
theorem integral_ite_isStep_gaugeCharacter_mul_exp (hr : 0 < r) (x x' : Configuration e' r 1)
    (ζ : CubicalCell Y (Fin n) 0 → ℤ) :
    ∫ u, (open Classical in if IsStep e' r x x' u.2 then gaugeCharacter r ζ u.1 *
        (Real.exp (-(∑ b, stepField e' r x x' u.1 u.2 b ^ 2) / 2) : ℂ) else 0)
      ∂((Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r).prod Measure.count) =
      ((√(2 * π) ^ Fintype.card (CubicalCell Y (Fin n) 1) *
        r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
        electricKernel e' r 0 ζ 0 (x' - x) := by
  classical
  have hI := integrable_ite_isStep_gaugeCharacter_mul_exp hr x x' ζ
  rw [integral_prod _ hI]
  have hin : ∀ᵐ a ∂(Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r),
      ∫ k, (if IsStep e' r x x' k then gaugeCharacter r ζ a *
        (Real.exp (-(∑ b, stepField e' r x x' a k b ^ 2) / 2) : ℂ) else 0) ∂Measure.count =
      gaugeCharacter r ζ a * blochFibre e' r 1 1 0
        (x' - x - realShift e' r 1 (coboundary e' 0 a)) *
          ((√(2 * π) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) := by
    filter_upwards [hI.prod_right_ae] with a ha
    rw [integral_countable ha]
    simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    have h1 := tsum_ite_isStep_exp_eq hr.ne' x x' a
    rw [blochFibre_zero hr one_ne_zero, mul_assoc, ← Complex.ofReal_mul,
      mul_comm (heatFibre _ _ _ _ _), ← h1, Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    split_ifs <;> simp
  rw [integral_congr_ae hin, integral_mul_const, integral_gaugeCharacter_mul_blochFibre ζ 0 hr]
  push_cast
  ring

end Step

/-! ### The source-free step integrand -/

section Integrand

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype T] [Fintype Y] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ} {s : Type*} [Fintype s]
  [DecidableEq s] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)]

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The matrix part of the source-free step** is `N(x')ᴴ u(θ) N(x)`: the weighted half-slab
matrices of the two mirror slices around the phases of the link-plane crossing modes. -/
theorem chamberSymSlabMatrix_one_one (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (x' x : Configuration e' r 1) (θ : CubicalCell Y (Fin n) 0 → AddCircle r) :
    chamberSymSlabMatrix τ e' s γ w ρ M ev 1 1 (bgs * linkField x', bgs * linkField x, θ) =
      (slabMatrix τ e' γ w ρ M ev bgs x')ᴴ * fockWeight (fun m ↦ slabModePhase s θ m) *
        slabMatrix τ e' γ w ρ M ev bgs x := by
  have h := conjTranspose_weightedSlabFermionMatrix_exp_mul (linkWeight w ρ ev)
    (siteWeight w ρ ev) (spatialBlock τ e' γ w ρ M (bgs * linkField x')) 1
  simp only [map_one, CliffordAlgebra.reverse.map_one, mul_one] at h
  simp only [chamberSymSlabMatrix, slabMatrix, weightedHalfSlabMatrix, mul_one, h]

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The entries of the source-free step integrand**:
`G♯(D)_{I' I} = e^{-‖F(x')‖²/4} e^{-‖F(x)‖²/4} e^{-‖F^el‖²/2}
  ∑_J conj N(x')_{J I'} χ_{ζ_J}(θ) N(x)_{J I}`. -/
theorem chamberSymSlabIntegrand_one_one_apply (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (D : SlabData e' r 0) (I' I : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs (fun _ ↦ 1) (fun _ ↦ 1) D I' I =
      ((Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 1) q ^ 2) / 4) *
          Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4) *
          Real.exp (-(∑ b, D.2.2 0 b ^ 2) / 2) : ℝ) : ℂ) *
        ∑ J, star (slabMatrix τ e' γ w ρ M ev bgs (D.1 1) J I') *
          phaseCharacter r (slabCharge s J) (D.2.1 0) *
            slabMatrix τ e' γ w ρ M ev bgs (D.1 0) J I := by
  rw [chamberSymSlabIntegrand, Matrix.smul_apply, smul_eq_mul, chamberSymSlabMatrix_one_one,
    Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [fockWeight, Matrix.mul_diagonal, conjTranspose_apply,
    prod_slabModePhase_eq_phaseCharacter]

end Integrand

/-! ### The slab kernel and the slab operator of the source-free step -/

section Operator

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype Y] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ} {s : Type*} [Fintype s]
  [DecidableEq s]

variable (r) in
/-- The constant `(2π)^{|Y¹|/2} r^{|Y⁰|}` of the electric Gaussian and the gauge parameters of one
step. -/
noncomputable abbrev stepConst : ℝ :=
  √(2 * π) ^ Fintype.card (CubicalCell Y (Fin n) 1) * r ^ Fintype.card (CubicalCell Y (Fin n) 0)

/-- **The slab kernel of the source-free step** is the kernel of `X⋆ X`: with the slice operator
`X = K^{1/2} M` of the weighted half-slab matrices scaled by `√c`, `c` the constant of the step
(`stepConst`), `𝔖[G♯]((x', I'), (x, I)) = ∑_J conj w(x')_{J I'} K_{ζ_J}(x' - x) w(x)_{J I}`,
`w(x) = e^{-‖F(x)‖²/4} √c N(x)` ([LP] `eq:slab-electric-square-root`). -/
theorem slabKernel_chamberSymSlabIntegrand_one_one (hr : 0 < r) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) :
    slabKernel (chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs (fun _ ↦ 1) (fun _ ↦ 1)) =
      sliceQKernel e' r 0 (slabCharge s) 0 0 0
        (fun v ↦ ((√(stepConst (Y := Y) (n := n) r) : ℝ) : ℂ) • slabMatrix τ e' γ w ρ M ev bgs v)
        (fun v ↦ ((√(stepConst (Y := Y) (n := n) r) : ℝ) : ℂ) • slabMatrix τ e' γ w ρ M ev bgs v)
        0 := by
  classical
  funext p
  obtain ⟨⟨x', I'⟩, ⟨x, I⟩⟩ := p
  set N := slabMatrix τ e' γ w ρ M ev bgs
  set c := stepConst (Y := Y) (n := n) r
  have hc : 0 ≤ c := by positivity
  set g : Finset (SlabIndex s n Y ×ₗ Fin 2) →
      (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) → ℂ := fun J u ↦
    if IsStep e' r x x' u.2 then gaugeCharacter r (slabCharge s J) u.1 *
      (Real.exp (-(∑ b, stepField e' r x x' u.1 u.2 b ^ 2) / 2) : ℂ) else 0
  set α : Finset (SlabIndex s n Y ×ₗ Fin 2) → ℂ := fun J ↦
    ((Real.exp (-(∑ q, fieldStrength e' r 1 x' q ^ 2) / 4) *
      Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 4) : ℝ) : ℂ) *
      (star (N x' J I') * N x J I)
  have hf : ∀ w' : SlabVar e' r 0, {z | IsClosedSlab e' r x z x'}.indicator
      (fun z ↦ chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs (fun _ ↦ 1) (fun _ ↦ 1)
        (slabData x z x') I' I) w' = ∑ J, α J * g J w'.1 := by
    intro w'
    by_cases hw : IsStep e' r x x' w'.1.2
    · rw [Set.indicator_of_mem (show w' ∈ {z | IsClosedSlab e' r x z x'} from
        (isClosedSlab_zero_iff x w' x').2 hw), chamberSymSlabIntegrand_one_one_apply]
      have h1 : (slabData x w' x').1 1 = x' := rfl
      have h0 : (slabData x w' x').1 0 = x := rfl
      have hθ : (slabData x w' x').2.1 0 = fun v ↦ ((w'.1.1 v : ℝ) : AddCircle r) := rfl
      rw [h1, h0, hθ, slabData_zero_electric, Finset.mul_sum]
      simp only [phaseCharacter_coe]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      simp only [α, g, hw, ite_true]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (show w' ∉ {z | IsClosedSlab e' r x z x'} from
        fun h ↦ hw ((isClosedSlab_zero_iff x w' x').1 h))]
      simp [g, hw]
  have hI : ∀ J, Integrable (g J)
      ((Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r).prod Measure.count) :=
    fun J ↦ integrable_ite_isStep_gaugeCharacter_mul_exp hr x x' (slabCharge s J)
  have := sigmaFinite_timeMeasure (e' := e') hr
  rw [slabKernel]
  simp only [hf]
  rw [slabMeasure, integral_fun_fst (f := fun u ↦ ∑ J, α J * g J u)]
  simp only [Measure.real, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty,
    ENNReal.toReal_one, one_smul]
  rw [integral_finsetSum _ fun J _ ↦ (hI J).const_mul _]
  simp only [integral_const_mul, g, integral_ite_isStep_gaugeCharacter_mul_exp hr x x']
  rw [sliceQKernel]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hx' : (Real.exp (-(∑ q, fieldStrength e' r (0 + 1) x' q ^ 2) / 4) : ℂ) =
      (Real.exp (-(∑ q, fieldStrength e' r 1 x' q ^ 2) / 4) : ℂ) := rfl
  have hx : (Real.exp (-(∑ q, fieldStrength e' r (0 + 1) x q ^ 2) / 4) : ℂ) =
      (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 4) : ℂ) := rfl
  have hcd : ((√(2 * π) ^ Fintype.card (CubicalCell Y (Fin n) 1) *
      r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) = (c : ℂ) := rfl
  have hs : ((√c : ℝ) : ℂ) * ((√c : ℝ) : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  simp only [hcd]
  simp only [α, magneticWeight, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero,
    map_mul, Complex.conj_ofReal, Complex.star_def, hx', hx, Complex.ofReal_mul]
  linear_combination -((Real.exp (-(∑ q, fieldStrength e' r 1 x' q ^ 2) / 4) : ℂ) *
      (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 4) : ℂ) *
      ((starRingEnd ℂ) (N x' J I') * N x J I) * electricKernel e' r 0 (slabCharge s J) 0 (x' - x))
    * hs

/-- The entries of the scaled weighted half-slab matrices are measurable. -/
theorem measurable_stepMatrix_apply (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (i j : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    Measurable fun v : Configuration e' r (0 + 1) ↦
      (((√(stepConst (Y := Y) (n := n) r) : ℝ) : ℂ) • slabMatrix τ e' γ w ρ M ev bgs v) i j := by
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact measurable_const.mul (measurable_slabMatrix_apply τ e' γ w ρ M ev bgs i j)

/-- The scaled weighted half-slab matrices are bounded. -/
theorem exists_norm_stepMatrix_le (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) :
    ∃ C, ∀ (v : Configuration e' r (0 + 1)) i j,
      ‖(((√(stepConst (Y := Y) (n := n) r) : ℝ) : ℂ) • slabMatrix τ e' γ w ρ M ev bgs v) i j‖ ≤
        C := by
  obtain ⟨C, hC⟩ := exists_norm_slabMatrix_le τ e' γ w ρ M ev bgs (r := r)
  refine ⟨√(stepConst (Y := Y) (n := n) r) * C, fun v i j ↦ ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hC v i j) (Real.sqrt_nonneg _)


variable [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
  [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))]

variable (s r) in
/-- **The slice operator of the weighted half-slab matrices** ([LP] `eq:slab-electric-operators`,
`eq:slab-magnetic-multiplier`): `X = K^{1/2} M` on `L²(G × J)`, `G` the configurations of a slice
of `Y` and `J` the link-plane crossing modes, with the charges `slabCharge` of the modes, no
external field, and the weighted half-slab matrices `√c N` (`slabMatrix`) scaled by the square
root of the constant `c` of a step (`stepConst`). The source-free slice operator of a coordinate
torus (`crossX`) is `c^{-1/2} X` for the cross-section and its background. -/
noncomputable def slabSliceX (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) :
    Lp ℂ 2 (sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2))) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2))) :=
  sliceX e' r 0 (slabCharge s) 0 0
    (fun v ↦ ((√(stepConst (Y := Y) (n := n) r) : ℝ) : ℂ) • slabMatrix τ e' γ w ρ M ev bgs v)

/-- The kernel of the slice operator of the scaled weighted half-slab matrices is square
integrable. -/
theorem memLp_halfKernelMul_stepMatrix (hr : 0 < r) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) :
    MemLp (halfKernelMul e' r 0 (slabCharge s) 0 0
        (fun v ↦ ((√(stepConst (Y := Y) (n := n) r) : ℝ) : ℂ) • slabMatrix τ e' γ w ρ M ev bgs v))
      2 ((sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2))).prod
        (sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2)))) :=
  memLp_halfKernelMul hr (slabCharge s) 0 0 (measurable_stepMatrix_apply τ e' γ w ρ M ev bgs)
    (exists_norm_stepMatrix_le τ e' γ w ρ M ev bgs).choose_spec

/-- **The kernel of the slice operator** of the weighted half-slab matrices: `K^{1/2}` times the
magnetic weight of the scaled matrices (`halfKernelMul`). -/
theorem hasL2Kernel_slabSliceX (hr : 0 < r) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) :
    HasL2Kernel (slabSliceX τ e' r s γ w ρ M ev bgs)
      (halfKernelMul e' r 0 (slabCharge s) 0 0
        (fun v ↦ ((√(stepConst (Y := Y) (n := n) r) : ℝ) : ℂ) •
          slabMatrix τ e' γ w ρ M ev bgs v)) := by
  have h := memLp_halfKernelMul_stepMatrix τ e' hr γ w ρ M ev bgs
  unfold slabSliceX
  rw [sliceX_eq h]
  exact hasL2Kernel_integralOperator _ h

/-- **The kernel of `X⋆ X`** for the slice operator of the weighted half-slab matrices: the two
half kernels compose to the electric kernel (`integral_conj_halfKernelMul_mul`, no external
field). -/
theorem hasL2Kernel_adjoint_comp_slabSliceX (hr : 0 < r) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) :
    HasL2Kernel (ContinuousLinearMap.adjoint (slabSliceX τ e' r s γ w ρ M ev bgs) ∘L
        slabSliceX τ e' r s γ w ρ M ev bgs)
      (sliceQKernel e' r 0 (slabCharge s) 0 0 0
        (fun v ↦ ((√(stepConst (Y := Y) (n := n) r) : ℝ) : ℂ) • slabMatrix τ e' γ w ρ M ev bgs v)
        (fun v ↦ ((√(stepConst (Y := Y) (n := n) r) : ℝ) : ℂ) • slabMatrix τ e' γ w ρ M ev bgs v)
        0) := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  have h := memLp_halfKernelMul_stepMatrix τ e' hr γ w ρ M ev bgs
  have hX := hasL2Kernel_slabSliceX τ e' hr γ w ρ M ev bgs
  have hS := hasL2Kernel_integralOperator _ (memLp_adjointKernel h)
  have hXa := HasL2Kernel.congr_op (hX.eq_adjoint hS h) hS
  have hc := HasL2Kernel.comp hX hXa h (memLp_adjointKernel h)
  refine HasL2Kernel.congr_kernel (funext fun p ↦ ?_) hc
  have := integral_conj_halfKernelMul_mul hr (slabCharge s) 0 0 0
    (measurable_stepMatrix_apply τ e' γ w ρ M ev bgs)
    (measurable_stepMatrix_apply τ e' γ w ρ M ev bgs)
    (exists_norm_stepMatrix_le τ e' γ w ρ M ev bgs).choose_spec 0 p
  simpa only [add_zero] using this

/-- **The slab operator of the source-free step is `X⋆ X`** ([LP] `eq:slab-electric-operators`,
`eq:slab-electric-square-root`): `𝔖[G♯] = X⋆ X`, `X` the slice operator of the weighted half-slab
matrices (`slabSliceX`). -/
theorem slabOp_chamberSymSlabIntegrand_one_one (hr : 0 < r) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) :
    slabOp (chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs (fun _ ↦ 1) (fun _ ↦ 1)) =
      ContinuousLinearMap.adjoint (slabSliceX τ e' r s γ w ρ M ev bgs) ∘L
        slabSliceX τ e' r s γ w ρ M ev bgs := by
  have hK := (exists_norm_chamberSymSlabMatrix_le τ e' (r := r) hr γ w ρ M ev
    (1 : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) 1).choose_spec
  have hG := hasL2Kernel_slabOp hr
    (measurable_chamberSymSlabIntegrand_const τ e' γ w ρ M ev bgs
      (1 : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) 1)
    (lintegral_slabAbsKernel_sq_ne_top hr ENNReal.ofReal_ne_top
      (enorm_chamberSymSlabIntegrand_const_le τ e' γ w ρ M ev bgs
        (1 : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) 1 hK))
  rw [slabKernel_chamberSymSlabIntegrand_one_one τ e' hr γ w ρ M ev bgs] at hG
  exact hG.unique (hasL2Kernel_adjoint_comp_slabSliceX τ e' hr γ w ρ M ev bgs)

/-- **Reflection positivity at a link plane, for slab operators**: the slab operator of the
source-free step is positive, `𝔖[G♯] = X⋆ X ≥ 0`. -/
theorem slabOp_chamberSymSlabIntegrand_one_one_nonneg (hr : 0 < r)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ)
    (bgs : CubicalCell Y (Fin n) 1 → Circle) :
    0 ≤ slabOp (chamberSymSlabIntegrand (r := r) τ e' s γ w ρ M ev bgs (fun _ ↦ 1) (fun _ ↦ 1))
    := by
  rw [slabOp_chamberSymSlabIntegrand_one_one τ e' hr, ← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.mul_def]
  exact star_mul_self_nonneg _

end Operator

end AbelianGauge
