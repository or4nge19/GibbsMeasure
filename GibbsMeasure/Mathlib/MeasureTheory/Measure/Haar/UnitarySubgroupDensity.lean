/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.UnitarySubgroup
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.ChartDensity
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.DuhamelFormula

/-!
# The density of Haar measure on a subgroup of the unitary group in exponential coordinates

Let `ι : G →* unitary A` be a topological embedding of a group into the unitary group of a
finite-dimensional C⋆-algebra, with Lie algebra `j : E → 𝔲` and projection `p` (`p ∘ j = id`), as
in `GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.UnitarySubgroup`. The **left-trivialised
derivative of the exponential coordinates** at `x ∈ E`,

`Unitary.expCoordDeriv j p x : V ↦ p (ℜ (-i exp (-i j x) D exp (i j x) (i j V)))`,

with `D exp` the Dyson map (`NormedSpace.expDeriv`, Duhamel's formula), is the identity at `0`
(`Unitary.expCoordDeriv_zero`), and the transition maps `T g x = p (arg (ι g exp (i j x)))` of
the exponential chart satisfy `expCoordDeriv (T g x) ∘ D T g x = expCoordDeriv x`
(`Unitary.expCoordDeriv_comp_fderiv_transition`), from `exp (i j (T g x)) = ι g exp (i j x)`.
Hence `x ↦ |det (expCoordDeriv x)|` is a cocycle of the chart, and by local uniqueness of Haar
measure (`OpenPartialHomeomorph.exists_map_restrict_eq_smul_withDensity`):

* `Unitary.eventually_map_restrict_subgroupExpChart_eq_smul_withDensity`: for all small `r`,
  every left and right invariant finite measure `μ` on `G` positive on open sets (the Haar
  probability of a compact `G`) is, in the exponential chart of radius `r`,
  **`dμ (exp (i j x)) = c |det (expCoordDeriv x)| dx`** on the ball of radius `r`, `0 < c < ∞`.

No Lie-algebra structure on `E` is used: when `ad` preserves `j E`, `expCoordDeriv x` is
`∫₀¹ e^{-t ad x} dt` (rs18 (12.1)).
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory Complex
open scoped Real ENNReal

namespace Unitary

variable {A : Type*} [CStarAlgebra A] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (j : E →ₗᵢ[ℝ] selfAdjoint A) (p : selfAdjoint A →L[ℝ] E)

/-- The generator `x ↦ i j x` of the exponential coordinates, as a real-linear map into `A`. -/
noncomputable def expCoordGen : E →L[ℝ] A :=
  I • ((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).comp j.toContinuousLinearMap

@[simp]
theorem expCoordGen_apply (x : E) : expCoordGen j x = I • (j x : A) := rfl

variable [FiniteDimensional ℂ A]

/-- The projection `a ↦ p (ℜ a)` back to the coordinates. -/
noncomputable def expCoordProj : A →L[ℝ] E :=
  p.comp (LinearMap.toContinuousLinearMap realPart)

@[simp]
theorem expCoordProj_apply (a : A) : expCoordProj p a = p (realPart a) := rfl

variable [Nontrivial A]

/-- **The left-trivialised derivative of the exponential coordinates** at `x`:
`V ↦ p (ℜ (-i exp (-i j x) D exp (i j x) (i j V)))`, `D exp` the Dyson map. -/
noncomputable def expCoordDeriv (x : E) : E →L[ℝ] E :=
  (expCoordProj p).comp ((-I) • (ContinuousLinearMap.mul ℝ A
    (NormedSpace.exp (-expCoordGen j x))).comp
      ((NormedSpace.expDeriv (expCoordGen j x)).comp (expCoordGen j)))

theorem expCoordDeriv_apply (x V : E) :
    expCoordDeriv j p x V = p (realPart (-I • (NormedSpace.exp (-expCoordGen j x) *
      NormedSpace.expDeriv (expCoordGen j x) (expCoordGen j V)))) := by
  simp [expCoordDeriv]

/-- The left-trivialised derivative of the exponential coordinates is the identity at `0`. -/
theorem expCoordDeriv_zero (hp : ∀ x, p (j x) = x) : expCoordDeriv j p 0 = .id ℝ E := by
  ext V
  rw [expCoordDeriv_apply, map_zero, neg_zero, NormedSpace.exp_zero, one_mul,
    NormedSpace.expDeriv_zero_apply, expCoordGen_apply, smul_smul, neg_mul, I_mul_I, neg_neg,
    one_smul, selfAdjoint.realPart_coe, hp, ContinuousLinearMap.id_apply]

/-- The left-trivialised derivative is continuous in the base point, applied to a vector. -/
theorem continuous_expCoordDeriv_apply (V : E) : Continuous fun x ↦ expCoordDeriv j p x V := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  simp only [expCoordDeriv_apply]
  refine p.continuous.comp ((LinearMap.toContinuousLinearMap realPart).continuous.comp
    (continuous_const.smul ?_))
  exact (NormedSpace.exp_continuous.comp (expCoordGen j).continuous.neg).mul
    ((NormedSpace.continuous_expDeriv_apply _).comp (expCoordGen j).continuous)

/-- The determinant of the left-trivialised derivative is continuous. -/
theorem continuous_det_expCoordDeriv [FiniteDimensional ℝ E] :
    Continuous fun x ↦ (expCoordDeriv j p x).det := by
  let b := Module.finBasis ℝ E
  have h (x : E) : (expCoordDeriv j p x).det =
      (LinearMap.toMatrix b b (expCoordDeriv j p x : E →ₗ[ℝ] E)).det :=
    (LinearMap.det_toMatrix b _).symm
  simp only [h]
  refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun k ↦ ?_)
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, ← Module.Basis.coord_apply]
  exact (b.coord i).continuous_of_finiteDimensional.comp (continuous_expCoordDeriv_apply j p _)

section Density

variable {G : Type*} [Group G] [TopologicalSpace G] (ι : G →* unitary A)

omit [FiniteDimensional ℂ A] [Nontrivial A] in
/-- **The exponential conjugates the transition maps of the exponential chart to left
multiplication**: on the domain of the transition map of `g`,
`exp (i j (T g x)) = ι g exp (i j x)`. -/
theorem exp_expCoordGen_transition (hι : Topology.IsEmbedding ι) (hp : ∀ x, p (j x) = x)
    (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range ι) {r : ℝ} (hrπ : r ≤ π)
    (hr : ∀ g : G, ‖(ι g : A) - 1‖ < r → j (p (argSelfAdjoint (ι g))) = argSelfAdjoint (ι g))
    (g : G) {x : E}
    (hx : g * expLift ι j hexp x ∈ (subgroupExpChart ι j p hι hp hexp hrπ hr).source) :
    NormedSpace.exp (expCoordGen j (subgroupExpChart ι j p hι hp hexp hrπ hr
        (g * expLift ι j hexp x))) = (ι g : A) * NormedSpace.exp (expCoordGen j x) := by
  rw [expCoordGen_apply, expCoordGen_apply,
    apply_subgroupExpChart_of_mem_source ι j p hι hp hexp hrπ hr hx, ← selfAdjoint.expUnitary_coe,
    expUnitary_argSelfAdjoint hx.1, map_mul, expLift_spec, Submonoid.coe_mul,
    selfAdjoint.expUnitary_coe]

omit [FiniteDimensional ℂ A] [Nontrivial A] in
/-- The lifted exponential of `0` is `1`. -/
theorem expLift_zero (hι : Topology.IsEmbedding ι)
    (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range ι) : expLift ι j hexp 0 = 1 :=
  hι.injective (by rw [expLift_spec, map_zero, selfAdjoint.expUnitary_zero, map_one])

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Haar measure on a subgroup of the unitary group in exponential coordinates**: for all small
`r`, every left and right invariant finite measure `μ` on `G` positive on open sets (the Haar
probability of a compact `G`) is, in the exponential chart of radius `r`, a constant
`0 < c < ∞` times `|det (expCoordDeriv x)| dx` on the ball of radius `r`. -/
theorem eventually_map_restrict_subgroupExpChart_eq_smul_withDensity
    (hι : Topology.IsEmbedding ι) (hp : ∀ x, p (j x) = x)
    (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range ι) (μ : Measure G)
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]
    (ν : Measure E) [ν.IsAddHaarMeasure] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (hrπ : r ≤ π)
      (hr : ∀ g : G, ‖(ι g : A) - 1‖ < r → j (p (argSelfAdjoint (ι g))) = argSelfAdjoint (ι g)),
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
        (μ.restrict (subgroupExpChart ι j p hι hp hexp hrπ hr).source).map
            (subgroupExpChart ι j p hι hp hexp hrπ hr) =
          c • (ν.restrict (ball 0 r)).withDensity
            fun x ↦ ENNReal.ofReal |(expCoordDeriv j p x).det| := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  filter_upwards [self_mem_nhdsWithin,
    eventually_differentiableOn_subgroupExpChart ι j p hι hp hexp] with r hr0 hdiff
  intro hrπ hr
  set e := subgroupExpChart ι j p hι hp hexp hrπ hr with he
  have hD (g : G) : IsOpen (e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source)) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target
      (e.open_source.preimage (continuous_const.mul continuous_id))
  have hT' (g : G) : ∀ x ∈ e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source),
      HasFDerivAt (fun y ↦ e (g * e.symm y)) (fderiv ℝ (fun y ↦ e (g * e.symm y)) x) x :=
    fun x hx ↦ ((hdiff hrπ hr g x hx).differentiableAt ((hD g).mem_nhds hx)).hasFDerivAt
  have hexpneg (a : A) : NormedSpace.exp (-a) * NormedSpace.exp a = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl a)), neg_add_cancel,
      NormedSpace.exp_zero]
  have hexpneg' (a : A) : NormedSpace.exp a * NormedSpace.exp (-a) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl a)), add_neg_cancel,
      NormedSpace.exp_zero]
  -- the left-trivialised derivative intertwines the transition maps
  have hcomp (g : G) (x : E) (hx : x ∈ e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source)) :
      (expCoordDeriv j p (e (g * e.symm x))).comp (fderiv ℝ (fun y ↦ e (g * e.symm y)) x) =
        expCoordDeriv j p x := by
    have hE (y : E) (hy : y ∈ e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source)) :
        NormedSpace.exp (expCoordGen j (e (g * e.symm y))) =
          (ι g : A) * NormedSpace.exp (expCoordGen j y) :=
      exp_expCoordGen_transition j p ι hι hp hexp hrπ hr g hy.2
    have heq : (fun y ↦ NormedSpace.exp (expCoordGen j (e (g * e.symm y)))) =ᶠ[𝓝 x]
        fun y ↦ (ι g : A) * NormedSpace.exp (expCoordGen j y) := by
      filter_upwards [(hD g).mem_nhds hx] with y hy using hE y hy
    have hL := (NormedSpace.hasFDerivAt_exp_expDeriv (expCoordGen j (e (g * e.symm x)))).comp x
      ((expCoordGen j).hasFDerivAt.comp x (hT' g x hx))
    have hR := ((NormedSpace.hasFDerivAt_exp_expDeriv (expCoordGen j x)).comp x
      (expCoordGen j).hasFDerivAt).const_mul (ι g : A)
    have hU := hL.unique (hR.congr_of_eventuallyEq heq)
    have hinv : NormedSpace.exp (-expCoordGen j (e (g * e.symm x))) * (ι g : A) =
        NormedSpace.exp (-expCoordGen j x) := by
      calc NormedSpace.exp (-expCoordGen j (e (g * e.symm x))) * (ι g : A)
          = NormedSpace.exp (-expCoordGen j (e (g * e.symm x))) * ((ι g : A) *
              (NormedSpace.exp (expCoordGen j x) * NormedSpace.exp (-expCoordGen j x))) := by
            rw [hexpneg', mul_one]
        _ = NormedSpace.exp (-expCoordGen j (e (g * e.symm x))) *
              NormedSpace.exp (expCoordGen j (e (g * e.symm x))) *
                NormedSpace.exp (-expCoordGen j x) := by
            rw [hE x hx]; noncomm_ring
        _ = NormedSpace.exp (-expCoordGen j x) := by rw [hexpneg, one_mul]
    ext W
    have hW := congrArg (fun f : E →L[ℝ] A ↦ f W) hU
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul] at hW
    rw [ContinuousLinearMap.comp_apply, expCoordDeriv_apply, expCoordDeriv_apply, hW, ← mul_assoc,
      hinv]
  have hdet (g : G) (x : E) (hx : x ∈ e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source)) :
      (expCoordDeriv j p x).det =
        (expCoordDeriv j p (e (g * e.symm x))).det *
          (fderiv ℝ (fun y ↦ e (g * e.symm y)) x).det := by
    rw [← hcomp g x hx]
    exact LinearMap.det_comp _ _
  have hcoc (g : G) (x : E) (hx : x ∈ e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source)) :
      ENNReal.ofReal |(fderiv ℝ (fun y ↦ e (g * e.symm y)) x).det| *
          ENNReal.ofReal |(expCoordDeriv j p (e (g * e.symm x))).det| =
        ENNReal.ofReal |(expCoordDeriv j p x).det| := by
    rw [hdet g x hx, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
  -- the density does not vanish on the ball
  have hJ0 : ∀ y ∈ e.target, ENNReal.ofReal |(expCoordDeriv j p y).det| ≠ 0 := by
    intro y hy
    have h0 : (0 : E) ∈ e.target ∩ e.symm ⁻¹' ((e.symm y * ·) ⁻¹' e.source) := by
      refine ⟨mem_ball_self hr0, ?_⟩
      change e.symm y * e.symm 0 ∈ e.source
      rw [he, coe_subgroupExpChart_symm, expLift_zero j ι hι hexp, mul_one]
      exact e.map_target hy
    have hc := hcoc (e.symm y) 0 h0
    have hy' : e (e.symm y * e.symm 0) = y := by
      rw [he, coe_subgroupExpChart_symm, expLift_zero j ι hι hexp, mul_one,
        ← coe_subgroupExpChart_symm]
      exact e.right_inv hy
    rw [hy', expCoordDeriv_zero j p hp] at hc
    intro hzero
    rw [hzero, mul_zero] at hc
    have h1 : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
    rw [h1, abs_one, ENNReal.ofReal_one] at hc
    exact zero_ne_one hc
  exact e.exists_map_restrict_eq_smul_withDensity μ ν ⟨0, mem_ball_self hr0⟩
    (fun g x ↦ fderiv ℝ (fun y ↦ e (g * e.symm y)) x)
    (fun g x hx ↦ (hT' g x hx).hasFDerivWithinAt)
    (ENNReal.continuous_ofReal.comp (continuous_abs.comp
      (continuous_det_expCoordDeriv j p))).measurable hJ0
    (fun _ _ ↦ ENNReal.ofReal_ne_top) hcoc

end Density

end Unitary
