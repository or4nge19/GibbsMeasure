/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Chart
public import GibbsMeasure.Mathlib.MeasureTheory.Function.Jacobian
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Basic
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

Near `1` the argument is `-i ℓ` for the analytic local logarithm `ℓ` of
`NormedSpace.exists_localLog` (`Unitary.exists_argSelfAdjoint_eq_log`), so for all small `r` the
left translations are differentiable in the chart
(`Unitary.eventually_differentiableOn_expChart`). Hence **Haar measure on the unitary group and
Lebesgue measure in exponential coordinates have the same null sets**: for every left-invariant
measure `μ` positive on open sets (a Haar measure) and every Haar measure `ν` of the self-adjoint
elements, a set of unitaries in the source of the chart is `μ`-null if and only if its set of
arguments is `ν`-null (`Unitary.eventually_measure_expChart_source_inter_preimage_eq_zero_iff`);
equivalently, `μ` on the source and the image of `ν` under `x ↦ exp (i x)` are mutually
absolutely continuous (`Unitary.eventually_absolutelyContinuous_expChart`). Near any other
unitary the same holds by left translation
(`OpenPartialHomeomorph.measure_preimage_mul_source_inter_eq_zero_iff`).

**Exponential averages pull back null sets.** The exponential average of translates
`Unitary.expAverage A w a b K P : g ↦ exp (i (∑ k, w k arg (a k g b k) + K)) P` is continuous
where the translates are within `2` of `1` (`Unitary.continuousOn_expUnitary_sum`), which holds
near the base when the translates `a k (a k₀)⁻¹` and `(b k₀)⁻¹ b k` are close to `1`
(`Unitary.mapsTo_mul_mul_ball`). For positive weights `w` there is `δ > 0` such that the
exponential average pulls back null sets of a bi-invariant `μ` to null sets on
`{g | ‖a k₀ g b k₀ - 1‖ < δ}`, whenever the `a k (a k₀)⁻¹` and `(b k₀)⁻¹ b k` are within `δ` of
`1` and `‖K‖ < δ` (`Unitary.exists_measure_inter_preimage_expUnitary_sum_eq_zero`); it is then
almost everywhere measurable on the box and pushes `μ` there to a measure absolutely continuous
with respect to `μ` (`Unitary.exists_absolutelyContinuous_map_restrict_expAverage`). In
exponential coordinates at `a k₀ g b k₀` the generator depends analytically on the coordinates
and on the translates; at trivial translates it is `(∑ k, w k) X` near `0`, so its derivative
stays invertible nearby, and the map is a local diffeomorphism between two exponential charts
(`MeasureTheory.addHaar_inter_preimage_eq_zero_of_hasStrictFDerivAt`). This is the one-link step
of the absolute continuity of the block renormalization transformations: a block average depends
on a link occurring once in each of several of its loops through such a map.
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

theorem argSelfAdjoint_one : argSelfAdjoint (1 : unitary A) = 0 := by
  simpa [selfAdjoint.expUnitary_zero] using
    argSelfAdjoint_expUnitary (A := A) (x := 0) (by simpa using Real.pi_pos)

/-- The argument is small near `1`. -/
theorem exists_norm_argSelfAdjoint_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : unitary A, ‖(u : A) - 1‖ < δ → ‖argSelfAdjoint u‖ < ε := by
  have hcont : ContinuousAt (argSelfAdjoint : unitary A → selfAdjoint A) 1 :=
    continuousOn_argSelfAdjoint.continuousAt (isOpen_ball.mem_nhds (mem_ball_self two_pos))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (ball_mem_nhds _ hε))
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  have := h (y := u) (by rwa [Subtype.dist_eq, dist_eq_norm])
  rwa [argSelfAdjoint_one, dist_zero_right] at this

/-- **The argument near `1` is an analytic function of the element**: there are a function `ℓ`
of the elements of `A`, analytic within `r` of `1` and inverse to `exp` on the ball of radius `r`
(the local logarithm `NormedSpace.exists_localLog`), and `arg u = -i ℓ u` for every unitary
within `r` of `1`. -/
theorem exists_argSelfAdjoint_eq_log : ∃ ℓ : A → A, ∃ r > 0,
    (∀ a : A, ‖a - 1‖ < r → AnalyticAt ℂ ℓ a) ∧
      (∀ x : A, ‖x‖ < r → ℓ (NormedSpace.exp x) = x) ∧
        ∀ u : unitary A, ‖(u : A) - 1‖ < r → (argSelfAdjoint u : A) = -(I • ℓ u) := by
  obtain ⟨ℓ, han, -, -, hle, -⟩ := NormedSpace.exists_localLog ℂ A
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.eventually_nhds_iff.1 han.eventually_analyticAt
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.eventually_nhds_iff.1 hle
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_norm_argSelfAdjoint_lt (A := A) hε₂
  refine ⟨ℓ, min (min ε₁ ε₂) (min ε₃ 2), by positivity, fun a ha ↦ h₁ ?_, fun x hx ↦ h₂ ?_,
    fun u hu ↦ ?_⟩
  · rw [dist_eq_norm]
    exact ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  · rw [dist_zero_right]
    exact hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  · have hu₂ : ‖(u : A) - 1‖ < 2 := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have harg : ‖(argSelfAdjoint u : A)‖ < ε₂ :=
      h₃ u (hu.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hℓ : ℓ (u : A) = I • (argSelfAdjoint u : A) := by
      conv_lhs => rw [← expUnitary_argSelfAdjoint hu₂, selfAdjoint.expUnitary_coe]
      refine h₂ ?_
      rw [dist_zero_right, norm_smul, norm_I, one_mul]
      exact harg
    rw [hℓ, smul_smul, I_mul_I, neg_one_smul, neg_neg]

/-- **The left translations are differentiable in the exponential chart**, for all small `r`:
the transition map `x ↦ arg (g exp (i x))` is `x ↦ ℜ (-i ℓ (g exp (i x)))` for the analytic
logarithm `ℓ` near `1` (`exists_argSelfAdjoint_eq_log`). -/
theorem eventually_differentiableOn_expChart [FiniteDimensional ℂ A] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ g : unitary A,
      DifferentiableOn ℝ (fun x ↦ expChart r (g * (expChart r).symm x))
        ((expChart r).target ∩ (expChart r).symm ⁻¹' ((g * ·) ⁻¹' (expChart r).source)) := by
  obtain ⟨ℓ, r₀, hr₀, han, -, harg⟩ := exists_argSelfAdjoint_eq_log (A := A)
  filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr g
  obtain ⟨-, hr⟩ := hr
  let ι : selfAdjoint A →L[ℝ] A := (selfAdjoint.submodule ℝ A).subtypeL
  let P : A →L[ℝ] selfAdjoint A := LinearMap.toContinuousLinearMap realPart
  let F : selfAdjoint A → selfAdjoint A :=
    fun x ↦ P (-(I • ℓ ((g : A) * NormedSpace.exp (I • ι x))))
  have hcoe (x : selfAdjoint A) :
      ((g * selfAdjoint.expUnitary x : unitary A) : A) = (g : A) * NormedSpace.exp (I • ι x) := by
    simp only [Submonoid.coe_mul, selfAdjoint.expUnitary_coe]
    rfl
  refine DifferentiableOn.congr (f := F) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · -- `F` is differentiable at the points of the domain
    have hsrc : g * selfAdjoint.expUnitary x ∈ (expChart (A := A) r).source := hx.2
    have hnear : ‖(g : A) * NormedSpace.exp (I • ι x) - 1‖ < r₀ := by
      rw [← hcoe]
      exact (norm_sub_one_lt_of_mem_expChart_source hsrc).trans_le hr
    have hexp : DifferentiableAt ℝ (fun y : A ↦ NormedSpace.exp y) (I • ι x) :=
      (NormedSpace.exp_analytic (𝕂 := ℝ) _).differentiableAt
    have hin : DifferentiableAt ℝ (fun y : selfAdjoint A ↦ (g : A) * NormedSpace.exp (I • ι y))
        x :=
      (hexp.comp x (ι.differentiableAt.const_smul I)).const_mul _
    exact (P.differentiableAt.comp x
      ((((han _ hnear).differentiableAt.restrictScalars ℝ).comp x hin).const_smul I).neg)
      |>.differentiableWithinAt
  · -- on the domain, `F` is the transition map
    have hsrc : g * selfAdjoint.expUnitary x ∈ (expChart (A := A) r).source := hx.2
    have hn := (norm_sub_one_lt_of_mem_expChart_source hsrc).trans_le hr
    change argSelfAdjoint (g * selfAdjoint.expUnitary x) = F x
    ext
    simp only [F, ← hcoe]
    rw [← harg _ hn, LinearMap.coe_toContinuousLinearMap', selfAdjoint.realPart_coe]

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

variable (A) in
/-- **The exponential average of translates** `g ↦ exp (i (∑ k, w k arg (a k g b k) + K)) P`. -/
noncomputable def expAverage {κ : Type*} [Fintype κ] (w : κ → ℝ) (a b : κ → unitary A)
    (K : selfAdjoint A) (P : unitary A) (g : unitary A) : unitary A :=
  selfAdjoint.expUnitary (∑ k, w k • argSelfAdjoint (a k * g * b k) + K) * P

omit [FiniteDimensional ℂ A] [MeasurableSpace A] [BorelSpace A] in
/-- Near the base, the translates `a k g b k` stay within `2` of `1`: if `a k (a k₀)⁻¹` and
`(b k₀)⁻¹ b k` are within `δ ≤ 1/2` of `1` and `a k₀ g b k₀` is within `δ` of `1`, then
`‖a k g b k - 1‖ < 3 δ < 2`. -/
theorem mapsTo_mul_mul_ball {κ : Type*} (a b : κ → unitary A) (k₀ : κ) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hα : ∀ k, ‖((a k * (a k₀)⁻¹ : unitary A) : A) - 1‖ < δ)
    (hβ : ∀ k, ‖(((b k₀)⁻¹ * b k : unitary A) : A) - 1‖ < δ) (k : κ) :
    MapsTo (fun g ↦ a k * g * b k) {g | ‖((a k₀ * g * b k₀ : unitary A) : A) - 1‖ < δ}
      (ball 1 2) := by
  intro g hg
  have hg' : ‖((a k₀ * g * b k₀ : unitary A) : A) - 1‖ < δ := hg
  have hsplit : a k * g * b k = (a k * (a k₀)⁻¹) * (a k₀ * g * b k₀) * ((b k₀)⁻¹ * b k) := by
    group
  rw [mem_ball, Subtype.dist_eq, dist_eq_norm, OneMemClass.coe_one]
  change ‖((a k * g * b k : unitary A) : A) - 1‖ < 2
  rw [hsplit]
  refine (CStarRing.norm_coe_unitary_mul_mul_sub_one_le _ _ _).trans_lt ?_
  linarith [hα k, hβ k]

omit [FiniteDimensional ℂ A] [MeasurableSpace A] [BorelSpace A] in
/-- **Exponential averages of translates are continuous** where every translate is within `2` of
`1`. -/
theorem continuousOn_expUnitary_sum {κ : Type*} [Fintype κ] (w : κ → ℝ) (a b : κ → unitary A)
    (K : selfAdjoint A) (P : unitary A) {O : Set (unitary A)}
    (hO : ∀ k, MapsTo (fun g ↦ a k * g * b k) O (ball 1 2)) :
    ContinuousOn (expAverage A w a b K P) O := by
  have h1 (k : κ) : ContinuousOn (fun g ↦ argSelfAdjoint (a k * g * b k)) O :=
    continuousOn_argSelfAdjoint.comp
      ((continuous_const.mul continuous_id).mul continuous_const).continuousOn (hO k)
  exact (selfAdjoint.continuous_expUnitary.comp_continuousOn
    ((continuousOn_finsetSum _ fun k _ ↦ (h1 k).const_smul (w k)).add continuousOn_const)).mul
      continuousOn_const

/-- **Exponential averages of translates pull back null sets.** For positive weights `w` on a
finite family there is `δ > 0` such that for all unitaries `a k`, `b k`, `P` and every
self-adjoint `K` with the translates `a k (a k₀)⁻¹`, `(b k₀)⁻¹ b k` within `δ` of `1` and
`‖K‖ < δ`, the map `g ↦ exp (i (∑ k, w k arg (a k g b k) + K)) P` pulls back `μ`-null sets to
`μ`-null sets on `{g | ‖a k₀ g b k₀ - 1‖ < δ}`, for a bi-invariant `μ` positive on open sets. In
the exponential chart at `h = a k₀ g b k₀` the generator is `X ↦ ∑ k, w k arg (α k exp (i X) β k)`
with `α k`, `β k` near `1`; at `α = β = 1` it is `(∑ k, w k) X` near `0`, so its derivative is
invertible near there, and the map is a local diffeomorphism of exponential coordinates. -/
theorem exists_measure_inter_preimage_expUnitary_sum_eq_zero (μ : Measure (unitary A))
    [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]
    {κ : Type*} [Fintype κ] (w : κ → ℝ) (hw : ∀ k, 0 < w k) (k₀ : κ) :
    ∃ δ > 0, ∀ (a b : κ → unitary A) (K : selfAdjoint A) (P : unitary A),
      (∀ k, ‖((a k * (a k₀)⁻¹ : unitary A) : A) - 1‖ < δ) →
      (∀ k, ‖(((b k₀)⁻¹ * b k : unitary A) : A) - 1‖ < δ) → ‖K‖ < δ →
      ∀ N : Set (unitary A), μ N = 0 →
        μ ({g | ‖((a k₀ * g * b k₀ : unitary A) : A) - 1‖ < δ} ∩
          expAverage A w a b K P ⁻¹' N) = 0 := by
  classical
  have : CompleteSpace (selfAdjoint A) := FiniteDimensional.complete ℝ _
  let ν : Measure (selfAdjoint A) := Measure.addHaar
  obtain ⟨ℓ, r, hr, hℓan, hℓexp, harg⟩ := exists_argSelfAdjoint_eq_log (A := A)
  -- a radius of the exponential chart on which the null sets correspond
  obtain ⟨r₂, hchart, hr₂, hr₂π⟩ : ∃ r₂, (∀ s : Set (selfAdjoint A),
      μ ((expChart r₂).source ∩ expChart r₂ ⁻¹' s) = 0 ↔ ν ((expChart r₂).target ∩ s) = 0) ∧
        0 < r₂ ∧ r₂ ≤ π := by
    obtain ⟨r₂, h, h'⟩ := ((eventually_measure_expChart_source_inter_preimage_eq_zero_iff μ ν).and
      (Ioc_mem_nhdsGT Real.pi_pos)).exists
    exact ⟨r₂, h, h'.1, h'.2⟩
  -- the generator in exponential coordinates, with the translates as parameters
  let ι : selfAdjoint A →L[ℝ] A := (selfAdjoint.submodule ℝ A).subtypeL
  let P' : A →L[ℝ] selfAdjoint A := LinearMap.toContinuousLinearMap realPart
  let inner (k : κ) (p : ((κ → A) × (κ → A)) × selfAdjoint A) : A :=
    p.1.1 k * NormedSpace.exp (I • ι p.2) * p.1.2 k
  let Ψ : ((κ → A) × (κ → A)) × selfAdjoint A → selfAdjoint A :=
    fun p ↦ ∑ k, w k • P' (-(I • ℓ (inner k p)))
  let p₀ : ((κ → A) × (κ → A)) × selfAdjoint A := ((1, 1), 0)
  let D : ((κ → A) × (κ → A)) × selfAdjoint A → (selfAdjoint A →L[ℝ] selfAdjoint A) :=
    fun p ↦ (fderiv ℝ Ψ p).comp (ContinuousLinearMap.inr ℝ _ _)
  have hinner_an (k : κ) (p : ((κ → A) × (κ → A)) × selfAdjoint A) :
      AnalyticAt ℝ (inner k) p := by
    let fst₂ : ((κ → A) × (κ → A)) × selfAdjoint A →L[ℝ] (κ → A) × (κ → A) :=
      ContinuousLinearMap.fst ℝ _ _
    have h₁ : AnalyticAt ℝ (fun p : ((κ → A) × (κ → A)) × selfAdjoint A ↦
        NormedSpace.exp (I • ι p.2)) p :=
      (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp
        (((ι.comp (ContinuousLinearMap.snd ℝ _ _)).analyticAt p).fun_const_smul (c := I))
    have ha : AnalyticAt ℝ (fun p : ((κ → A) × (κ → A)) × selfAdjoint A ↦ p.1.1 k) p :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ A) k).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp fst₂)).analyticAt p)
    have hb : AnalyticAt ℝ (fun p : ((κ → A) × (κ → A)) × selfAdjoint A ↦ p.1.2 k) p :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ A) k).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp fst₂)).analyticAt p)
    exact (ha.mul h₁).mul hb
  have hinner0 (k : κ) : inner k p₀ = 1 := by simp [inner, p₀]
  have hΨan (p : ((κ → A) × (κ → A)) × selfAdjoint A) (hp : ∀ k, ‖inner k p - 1‖ < r) :
      AnalyticAt ℝ Ψ p := by
    refine Finset.analyticAt_fun_sum _ fun k _ ↦ ?_
    have h : AnalyticAt ℝ (fun p ↦ ℓ (inner k p)) p :=
      ((hℓan _ (hp k)).restrictScalars (𝕜 := ℝ)).comp (hinner_an k p)
    have h₂ : AnalyticAt ℝ (fun p ↦ P' (-(I • ℓ (inner k p)))) p :=
      (P'.analyticAt _).comp (h.fun_const_smul (c := I)).fun_neg
    exact h₂.fun_const_smul (c := w k)
  set W := ∑ k, w k with hW_def
  have hW : 0 < W := Finset.sum_pos (fun k _ ↦ hw k) ⟨k₀, Finset.mem_univ _⟩
  have hΨ1 (X : selfAdjoint A) (hX : ‖X‖ < r) : Ψ ((1, 1), X) = W • X := by
    have hI : ℓ (NormedSpace.exp (I • ι X)) = I • ι X :=
      hℓexp _ (by rw [norm_smul, norm_I, one_mul]; exact hX)
    have hPX : P' (ι X) = X := selfAdjoint.realPart_coe
    simp only [Ψ, inner, Pi.one_apply, one_mul, mul_one, hI, smul_smul, I_mul_I, neg_one_smul,
      neg_neg, hPX, hW_def, Finset.sum_smul]
  have hΨ0 : Ψ p₀ = 0 := by simpa using hΨ1 0 (by simpa using hr)
  have hΨan0 : AnalyticAt ℝ Ψ p₀ := hΨan p₀ fun k ↦ by simpa [hinner0 k] using hr
  have hD0 : D p₀ = W • ContinuousLinearMap.id ℝ (selfAdjoint A) := by
    have h₁ : HasFDerivAt (fun X ↦ Ψ ((1, 1), X)) (D p₀) 0 :=
      hΨan0.differentiableAt.hasFDerivAt.comp (0 : selfAdjoint A) (hasFDerivAt_prodMk_right _ _)
    have h₂ : HasFDerivAt (fun X ↦ Ψ ((1, 1), X))
        (W • ContinuousLinearMap.id ℝ (selfAdjoint A)) 0 := by
      refine ((ContinuousLinearMap.id ℝ (selfAdjoint A)).hasFDerivAt.const_smul W)
        |>.congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : selfAdjoint A) hr] with X hX
      rw [hΨ1 X (by simpa using hX)]
      rfl
    exact h₁.unique h₂
  have hunit0 : IsUnit (D p₀) := by
    rw [hD0]
    refine ⟨⟨W • ContinuousLinearMap.id ℝ _, W⁻¹ • ContinuousLinearMap.id ℝ _, ?_, ?_⟩, rfl⟩ <;>
      ext x <;> simp [smul_smul, hW.ne']
  have hDcont : ContinuousAt D p₀ :=
    ((hΨan0.contDiffAt (n := 1)).continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  -- near the constant family `1` and `0`: analytic, invertible derivative, small generator
  have hgood : ∀ᶠ p in 𝓝 p₀, (∀ k, ‖inner k p - 1‖ < r) ∧ IsUnit (D p) ∧ ‖Ψ p‖ < r₂ / 2 := by
    refine (eventually_all.2 fun k ↦ ?_).and
      ((hDcont.eventually
        ((Units.isOpen (R := selfAdjoint A →L[ℝ] selfAdjoint A)).mem_nhds hunit0)).and ?_)
    · filter_upwards [(hinner_an k p₀).continuousAt.eventually (ball_mem_nhds _ hr)] with p hp
      rwa [hinner0, dist_eq_norm] at hp
    · filter_upwards [hΨan0.continuousAt.eventually (ball_mem_nhds _ (half_pos hr₂))] with p hp
      rwa [hΨ0, dist_zero_right] at hp
  obtain ⟨ε, hε, hεgood⟩ := Metric.eventually_nhds_iff.1 hgood
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := exists_norm_argSelfAdjoint_lt (A := A) (lt_min hε hr₂)
  refine ⟨min (min ε δ₁) (min (r / 3) (min (r₂ / 2) 2)), by positivity,
    fun a b K P hα hβ hK N hN ↦ ?_⟩
  set δ := min (min ε δ₁) (min (r / 3) (min (r₂ / 2) 2))
  have hδε : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hδδ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδr : δ ≤ r / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hδr₂ : δ ≤ r₂ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ2 : δ ≤ 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the parameters of the generator
  let q : (κ → A) × (κ → A) := (fun k ↦ ((a k * (a k₀)⁻¹ : unitary A) : A),
    fun k ↦ (((b k₀)⁻¹ * b k : unitary A) : A))
  have hq : dist q (1, 1) < ε := by
    rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, dist_pi_lt_iff hε]
    exact ⟨fun k ↦ by simpa [q, dist_eq_norm] using (hα k).trans_le hδε,
      fun k ↦ by simpa [q, dist_eq_norm] using (hβ k).trans_le hδε⟩
  have hgoodX (X : selfAdjoint A) (hX : ‖X‖ < ε) := hεgood (y := (q, X)) (by
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right]
    exact ⟨hq, hX⟩)
  -- the generator is a local diffeomorphism of exponential coordinates
  let Φ : selfAdjoint A → selfAdjoint A := fun X ↦ Ψ (q, X) + K
  let f' : selfAdjoint A → selfAdjoint A ≃L[ℝ] selfAdjoint A := fun X ↦
    if h : IsUnit (D (q, X)) then ContinuousLinearEquiv.unitsEquiv ℝ _ h.unit
    else ContinuousLinearEquiv.refl ℝ _
  have hΦ : ∀ X ∈ ball (0 : selfAdjoint A) ε,
      HasStrictFDerivAt Φ (f' X : selfAdjoint A →L[ℝ] selfAdjoint A) X := by
    intro X hX
    obtain ⟨hin, hu, -⟩ := hgoodX X (by simpa using hX)
    have hf' : (f' X : selfAdjoint A →L[ℝ] selfAdjoint A) = D (q, X) := by
      simp only [f', hu, ↓reduceDIte]
      ext y
      simp [ContinuousLinearEquiv.unitsEquiv_apply]
    rw [hf']
    exact ((hΨan (q, X) hin).hasStrictFDerivAt.comp X
      ((hasStrictFDerivAt_const q X).prodMk (hasStrictFDerivAt_id X))).add_const K
  -- the null sets in exponential coordinates
  let T₂ : Set (selfAdjoint A) :=
    (expChart r₂).target ∩ {Z | selfAdjoint.expUnitary Z * P ∈ N}
  have hT₂ : ν T₂ = 0 := by
    refine (hchart {Z | selfAdjoint.expUnitary Z * P ∈ N}).1
      (measure_mono_null ?_ ((measure_mul_right_null μ P).2 hN))
    rintro u ⟨hu, hus⟩
    have hinv : selfAdjoint.expUnitary (argSelfAdjoint u) = u := (expChart r₂).left_inv hu
    change u * P ∈ N
    rw [← hinv]
    exact hus
  have hΦnull : ν (ball 0 ε ∩ Φ ⁻¹' T₂) = 0 :=
    addHaar_inter_preimage_eq_zero_of_hasStrictFDerivAt ν f' hΦ hT₂
  have hsrc_null :
      μ ((expChart r₂).source ∩ expChart r₂ ⁻¹' (ball 0 ε ∩ Φ ⁻¹' T₂)) = 0 :=
    (hchart _).2 (measure_mono_null inter_subset_right hΦnull)
  -- change variables to `h = a k₀ g b k₀`
  refine measure_mono_null (t := (fun g ↦ a k₀ * g) ⁻¹' ((fun g ↦ g * b k₀) ⁻¹'
    ((expChart r₂).source ∩ expChart r₂ ⁻¹' (ball 0 ε ∩ Φ ⁻¹' T₂)))) ?_ ?_
  swap
  · rw [measure_preimage_mul, measure_preimage_mul_right]
    exact hsrc_null
  rintro g ⟨hg, hgN⟩
  have hg' : ‖((a k₀ * g * b k₀ : unitary A) : A) - 1‖ < δ := hg
  set h := a k₀ * g * b k₀ with hh
  have hh2 : ‖(h : A) - 1‖ < 2 := hg'.trans_le hδ2
  have harg_h : ‖argSelfAdjoint h‖ < min ε r₂ := hδ₁' h (hg'.trans_le hδδ₁)
  have hsrc : h ∈ (expChart r₂).source :=
    ⟨by simpa [Subtype.dist_eq, dist_eq_norm] using hh2, by simpa using (lt_min_iff.1 harg_h).2⟩
  have hexp_h : (h : A) = NormedSpace.exp (I • ι (argSelfAdjoint h)) := by
    conv_lhs => rw [← expUnitary_argSelfAdjoint hh2]
    exact selfAdjoint.expUnitary_coe _
  -- the generator at `g` is `Ψ` at the parameters and the argument of `h`
  have hkey : ∑ k, w k • argSelfAdjoint (a k * g * b k) = Ψ (q, argSelfAdjoint h) := by
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (w k • ·) ?_
    have hsplit : a k * g * b k = (a k * (a k₀)⁻¹) * h * ((b k₀)⁻¹ * b k) := by
      rw [hh]
      group
    have hnear : ‖((a k * g * b k : unitary A) : A) - 1‖ < r := by
      rw [hsplit]
      refine (CStarRing.norm_coe_unitary_mul_mul_sub_one_le _ _ _).trans_lt ?_
      linarith [hα k, hβ k]
    have hinner : inner k (q, argSelfAdjoint h) = ((a k * g * b k : unitary A) : A) := by
      rw [hsplit]
      simp only [inner, q, Submonoid.coe_mul, ← hexp_h]
    ext
    rw [harg _ hnear, hinner, LinearMap.coe_toContinuousLinearMap', ← harg _ hnear,
      selfAdjoint.realPart_coe]
  have hX := hgoodX (argSelfAdjoint h) (lt_min_iff.1 harg_h).1
  have hΦt : ‖Φ (argSelfAdjoint h)‖ < r₂ := by
    calc ‖Φ (argSelfAdjoint h)‖ ≤ ‖Ψ (q, argSelfAdjoint h)‖ + ‖K‖ := norm_add_le _ _
      _ < r₂ / 2 + r₂ / 2 := add_lt_add hX.2.2 (hK.trans_le hδr₂)
      _ = r₂ := add_halves r₂
  refine ⟨hsrc, mem_ball_zero_iff.2 (lt_min_iff.1 harg_h).1, ⟨?_, ?_⟩, ?_⟩
  · simpa using hΦt.trans_le hr₂π
  · simpa using hΦt
  · change selfAdjoint.expUnitary (Φ (argSelfAdjoint h)) * P ∈ N
    simp only [Φ, ← hkey]
    exact hgN

/-- **Exponential averages of translates push the measure on a box to an absolutely continuous
one**: for positive weights there is `δ > 0` such that, when the translates `a k (a k₀)⁻¹`,
`(b k₀)⁻¹ b k` are within `δ` of `1` and `‖K‖ < δ`, the exponential average is almost everywhere
measurable on the box `{g | ‖a k₀ g b k₀ - 1‖ < δ}` and pushes `μ` on it to a measure absolutely
continuous with respect to `μ`. -/
theorem exists_absolutelyContinuous_map_restrict_expAverage (μ : Measure (unitary A))
    [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]
    {κ : Type*} [Fintype κ] (w : κ → ℝ) (hw : ∀ k, 0 < w k) (k₀ : κ) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ (a b : κ → unitary A) (K : selfAdjoint A) (P : unitary A),
      (∀ k, ‖((a k * (a k₀)⁻¹ : unitary A) : A) - 1‖ < δ) →
      (∀ k, ‖(((b k₀)⁻¹ * b k : unitary A) : A) - 1‖ < δ) → ‖K‖ < δ →
        AEMeasurable (expAverage A w a b K P)
          (μ.restrict {g | ‖((a k₀ * g * b k₀ : unitary A) : A) - 1‖ < δ}) ∧
        (μ.restrict {g | ‖((a k₀ * g * b k₀ : unitary A) : A) - 1‖ < δ}).map
          (expAverage A w a b K P) ≪ μ := by
  obtain ⟨δ', hδ', h⟩ := exists_measure_inter_preimage_expUnitary_sum_eq_zero μ w hw k₀
  refine ⟨min δ' (1 / 2), lt_min hδ' (by norm_num), min_le_right _ _,
    fun a b K P hα hβ hK ↦ ?_⟩
  set δ := min δ' (1 / 2)
  have hO : IsOpen {g : unitary A | ‖((a k₀ * g * b k₀ : unitary A) : A) - 1‖ < δ} :=
    isOpen_lt ((continuous_subtype_val.comp ((continuous_const.mul continuous_id).mul
      continuous_const)).sub continuous_const).norm continuous_const
  have hm : AEMeasurable (expAverage A w a b K P)
      (μ.restrict {g | ‖((a k₀ * g * b k₀ : unitary A) : A) - 1‖ < δ}) :=
    (continuousOn_expUnitary_sum w a b K P
      (mapsTo_mul_mul_ball a b k₀ (min_le_right _ _) hα hβ)).aemeasurable hO.measurableSet
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun N hN hN0 ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm hN, Measure.restrict_apply' hO.measurableSet]
  refine measure_mono_null ?_ (h a b K P
    (fun k ↦ (hα k).trans_le (min_le_left _ _)) (fun k ↦ (hβ k).trans_le (min_le_left _ _))
    (hK.trans_le (min_le_left _ _)) N hN0)
  intro g hg
  exact ⟨(show ‖((a k₀ * g * b k₀ : unitary A) : A) - 1‖ < δ from hg.2).trans_le
    (min_le_left _ _), hg.1⟩

end Unitary
