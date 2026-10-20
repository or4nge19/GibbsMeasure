/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Chart
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Haar measure on the unitary group in exponential coordinates

Let `A` be a finite-dimensional C⋆-algebra (for `U(n)`, the `n × n` matrices). Its self-adjoint
elements form a finite-dimensional real vector space (`selfAdjoint.instFiniteDimensional`). The
**exponential chart** `Unitary.expChart r` of the unitary group is `x ↦ exp (i x)` on the
self-adjoint elements of norm `< r`, with inverse the argument `Unitary.argSelfAdjoint`: the
restriction of Mathlib's `Unitary.openPartialHomeomorph`. Its source lies within `r` of `1`
(`Unitary.norm_sub_one_lt_of_mem_expChart_source`).

For all small `r`, the argument is `-i log` near `1`, for the analytic local logarithm
`NormedSpace.exists_localLog`, so the left translations are differentiable in the chart
(`Unitary.eventually_differentiableOn_expChart`). Hence **Haar measure on the unitary group and
Lebesgue measure in exponential coordinates have the same null sets**: for every left-invariant
measure `μ` positive on open sets (a Haar measure) and every Haar measure `ν` of the self-adjoint
elements, a set of unitaries in the source of the chart is `μ`-null if and only if its set of
arguments is `ν`-null (`Unitary.eventually_measure_expChart_source_inter_preimage_eq_zero_iff`);
equivalently, `μ` on the source and the image of `ν` under `x ↦ exp (i x)` are mutually
absolutely continuous (`Unitary.eventually_absolutelyContinuous_expChart`). Near any other
unitary the same holds by left translation
(`OpenPartialHomeomorph.measure_preimage_mul_source_inter_eq_zero_iff`).
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory Complex
open scoped Real

variable {A : Type*} [CStarAlgebra A]

/-- The self-adjoint elements of a finite-dimensional C⋆-algebra form a finite-dimensional real
vector space. -/
instance selfAdjoint.instFiniteDimensional [FiniteDimensional ℂ A] :
    FiniteDimensional ℝ (selfAdjoint A) :=
  let f : selfAdjoint A →ₗ[ℝ] A :=
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  Module.Finite.of_injective f Subtype.val_injective

namespace Unitary

/-- **The exponential chart of the unitary group** on the ball of radius `r`: the argument
`argSelfAdjoint` on the unitaries within `2` of `1` whose argument has norm `< r`, with inverse
`x ↦ exp (i x)` on the self-adjoint elements of norm `< min π r`. -/
noncomputable def expChart (r : ℝ) : OpenPartialHomeomorph (unitary A) (selfAdjoint A) :=
  (Unitary.openPartialHomeomorph.symm.restrOpen (ball 0 r) isOpen_ball).symm

@[simp]
theorem coe_expChart (r : ℝ) : ⇑(expChart (A := A) r) = argSelfAdjoint := rfl

@[simp]
theorem coe_expChart_symm (r : ℝ) : ⇑(expChart (A := A) r).symm = selfAdjoint.expUnitary := rfl

theorem expChart_source (r : ℝ) :
    (expChart (A := A) r).source = ball 1 2 ∩ argSelfAdjoint ⁻¹' ball 0 r := rfl

theorem expChart_target (r : ℝ) : (expChart (A := A) r).target = ball 0 π ∩ ball 0 r := rfl

/-- The source of the exponential chart of radius `r` lies within `r` of `1`:
`‖exp (i x) - 1‖² = 2 (1 - cos ‖x‖) ≤ ‖x‖²`. -/
theorem norm_sub_one_lt_of_mem_expChart_source {r : ℝ} {u : unitary A}
    (hu : u ∈ (expChart (A := A) r).source) : ‖(u : A) - 1‖ < r := by
  obtain ⟨hu₂, hur⟩ := hu
  have hu₂' : ‖(u : A) - 1‖ < 2 := by
    simpa [Subtype.dist_eq, dist_eq_norm] using hu₂
  have hur' : ‖argSelfAdjoint u‖ < r := by simpa using hur
  have hsq : ‖(u : A) - 1‖ ^ 2 ≤ ‖argSelfAdjoint u‖ ^ 2 := by
    rw [← two_mul_one_sub_cos_norm_argSelfAdjoint hu₂']
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := ‖argSelfAdjoint u‖)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq |>.trans_lt hur'

/-- **An analytic logarithm near `1`**: a function of the elements of `A`, differentiable within
`r₀` of `1`, inverse to `exp` on the ball of radius `r₀`. -/
theorem exists_differentiableAt_log : ∃ ℓ : A → A, ∃ r₀ > 0,
    (∀ a : A, ‖a - 1‖ < r₀ → DifferentiableAt ℝ ℓ a) ∧
      ∀ x : A, ‖x‖ < r₀ → ℓ (NormedSpace.exp x) = x := by
  obtain ⟨ℓ, han, -, -, hle, -⟩ := NormedSpace.exists_localLog ℂ A
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.eventually_nhds_iff.1 han.eventually_analyticAt
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.eventually_nhds_iff.1 hle
  refine ⟨ℓ, min ε₁ ε₂, lt_min hε₁ hε₂, fun a ha ↦ ?_, fun x hx ↦ h₂ ?_⟩
  · exact (h₁ (by rw [dist_eq_norm]; exact ha.trans_le (min_le_left _ _))).differentiableAt
      |>.restrictScalars ℝ
  · rw [dist_zero_right]
    exact hx.trans_le (min_le_right _ _)

/-- **The left translations are differentiable in the exponential chart**, for all small `r`:
the transition map `x ↦ arg (g exp (i x))` is `x ↦ ℜ (-i ℓ (g exp (i x)))` for the analytic
logarithm `ℓ` near `1`. -/
theorem eventually_differentiableOn_expChart [FiniteDimensional ℂ A] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ g : unitary A,
      DifferentiableOn ℝ (fun x ↦ expChart r (g * (expChart r).symm x))
        ((expChart r).target ∩ (expChart r).symm ⁻¹' ((g * ·) ⁻¹' (expChart r).source)) := by
  obtain ⟨ℓ, r₀, hr₀, hdiff, hlog⟩ := exists_differentiableAt_log (A := A)
  filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr g
  obtain ⟨-, hr⟩ := hr
  let ι : selfAdjoint A →L[ℝ] A :=
    ⟨{ toFun := Subtype.val
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl }, continuous_subtype_val⟩
  let P : A →L[ℝ] selfAdjoint A := LinearMap.toContinuousLinearMap realPart
  let F : selfAdjoint A → selfAdjoint A :=
    fun x ↦ P (-(I • ℓ ((g : A) * NormedSpace.exp (I • ι x))))
  have hcoe (x : selfAdjoint A) :
      ((g * selfAdjoint.expUnitary x : unitary A) : A) = (g : A) * NormedSpace.exp (I • ι x) := by
    simp [ι, selfAdjoint.expUnitary_coe]
  refine DifferentiableOn.congr (f := F) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · -- `F` is differentiable at the points of the domain
    have hsrc : g * selfAdjoint.expUnitary x ∈ (expChart (A := A) r).source := hx.2
    have hnear : ‖(g : A) * NormedSpace.exp (I • ι x) - 1‖ < r₀ := by
      rw [← hcoe]
      exact (norm_sub_one_lt_of_mem_expChart_source hsrc).trans_le hr
    have hexp : DifferentiableAt ℝ (fun y : A ↦ NormedSpace.exp y) (I • ι x) :=
      ((NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt).restrictScalars ℝ
    have hin : DifferentiableAt ℝ (fun y : selfAdjoint A ↦ (g : A) * NormedSpace.exp (I • ι y))
        x :=
      (hexp.comp x (ι.differentiableAt.const_smul I)).const_mul _
    exact (P.differentiableAt.comp x (((hdiff _ hnear).comp x hin).const_smul I).neg)
      |>.differentiableWithinAt
  · -- on the domain, `F` is the transition map
    have hsrc : g * selfAdjoint.expUnitary x ∈ (expChart (A := A) r).source := hx.2
    set u := g * selfAdjoint.expUnitary x
    have hu₂ : ‖(u : A) - 1‖ < 2 := by
      simpa [Subtype.dist_eq, dist_eq_norm] using hsrc.1
    have hur : ‖argSelfAdjoint u‖ < r := by simpa using hsrc.2
    have hu : (u : A) = NormedSpace.exp (I • (argSelfAdjoint u : A)) := by
      conv_lhs => rw [← expUnitary_argSelfAdjoint hu₂]
      exact selfAdjoint.expUnitary_coe _
    have hℓ : ℓ (u : A) = I • (argSelfAdjoint u : A) := by
      rw [hu]
      refine hlog _ ?_
      rw [norm_smul, norm_I, one_mul]
      exact (show ‖(argSelfAdjoint u : A)‖ < r from hur).trans_le hr
    have hneg : -(I • ℓ (u : A)) = (argSelfAdjoint u : A) := by
      rw [hℓ, smul_smul, I_mul_I, neg_one_smul, neg_neg]
    have hFx : F x = P (-(I • ℓ (u : A))) := by
      simp only [F]
      rw [← hcoe]
    have hsa : star (argSelfAdjoint u : A) = argSelfAdjoint u := (argSelfAdjoint u).2
    change argSelfAdjoint u = F x
    ext
    rw [hFx, hneg, LinearMap.coe_toContinuousLinearMap', realPart_apply_coe, hsa,
      ← two_smul ℝ (argSelfAdjoint u : A), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

variable [FiniteDimensional ℂ A] [MeasurableSpace A] [BorelSpace A] (μ : Measure (unitary A))
  [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (ν : Measure (selfAdjoint A))
  [ν.IsAddHaarMeasure]

/-- **Haar measure on the unitary group and Lebesgue measure in exponential coordinates have the
same null sets**: for all small `r`, a set of unitaries in the source of the exponential chart is
`μ`-null if and only if its set of arguments is `ν`-null. -/
theorem eventually_measure_expChart_source_inter_preimage_eq_zero_iff :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s : Set (selfAdjoint A),
      μ ((expChart r).source ∩ expChart r ⁻¹' s) = 0 ↔ ν ((expChart r).target ∩ s) = 0 := by
  filter_upwards [eventually_differentiableOn_expChart (A := A)] with r hr s
  exact OpenPartialHomeomorph.measure_source_inter_preimage_eq_zero_iff μ ν hr s

/-- **Haar measure and Lebesgue measure in exponential coordinates are mutually absolutely
continuous** on the exponential chart, for all small `r`. -/
theorem eventually_absolutelyContinuous_expChart :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (ν.restrict (expChart r).target).map selfAdjoint.expUnitary ≪ μ ∧
        μ.restrict (expChart r).source ≪
          (ν.restrict (expChart r).target).map selfAdjoint.expUnitary := by
  filter_upwards [eventually_differentiableOn_expChart (A := A)] with r hr
  exact ⟨OpenPartialHomeomorph.map_symm_restrict_absolutelyContinuous μ ν hr,
    OpenPartialHomeomorph.restrict_absolutelyContinuous_map_symm μ ν hr⟩

end Unitary
