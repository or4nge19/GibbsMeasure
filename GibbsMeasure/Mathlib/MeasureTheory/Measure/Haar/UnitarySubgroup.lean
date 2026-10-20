/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary

/-!
# Haar measure on subgroups of the unitary group in exponential coordinates

Let `ι : G →* unitary A` be a topological embedding of a group into the unitary group of a
finite-dimensional C⋆-algebra, with a **Lie algebra** in the physicists' convention `u = exp (i X)`:
a linear isometry `j : E →ₗᵢ[ℝ] selfAdjoint A` with a continuous linear left inverse `p`, such that
`exp (i j x) ∈ ι G` for every `x` (`hexp`) and `j (p (arg (ι g))) = arg (ι g)` for every `g` with
`ι g` within `r` of `1` (`hr`). For `G = U(n)` this is `ι = id`, `j = id`, `p = id`; for
`G = SU(n)`, `E` is the traceless self-adjoint matrices
(`GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary`).

* `Unitary.subgroupExpChart`: the **exponential chart of `G`** of radius `r ≤ π`,
  `g ↦ p (arg (ι g))`, with inverse the lift `Unitary.expLift` of `x ↦ exp (i j x)` along `ι`.
* `Unitary.eventually_measure_subgroupExpChart_source_inter_preimage_eq_zero_iff`: for all small
  `r`, **Haar measure on `G` and Lebesgue measure in exponential coordinates have the same null
  sets**: the left translations are differentiable in the chart
  (`Unitary.eventually_differentiableOn_subgroupExpChart`, through the analytic logarithm near `1`
  of `Unitary.exists_argSelfAdjoint_eq_log`), and
  `OpenPartialHomeomorph.measure_source_inter_preimage_eq_zero_iff` applies.
* `Unitary.exists_measure_inter_preimage_eq_zero_of_apply_eq_expAverage`: **exponential averages
  of translates pull back null sets** of a bi-invariant `μ` on `G` near the base: every map `ψ` of
  `G` (such as the exponential average in `G`, `Unitary.subgroupExpAverage`, at the elements whose
  translates have arguments in the image of `j`: `Unitary.apply_subgroupExpAverage`) with
  `ι ∘ ψ = Unitary.expAverage A w (ι ∘ a) (ι ∘ b) (j K) (ι P) ∘ ι` on the box
  `{g | ‖ι (a k₀ g b k₀) - 1‖ < δ}`, for translates `a k (a k₀)⁻¹`, `(b k₀)⁻¹ b k` and `K` within
  `δ`, for every `δ` below a radius `δ₀`. In the chart of `G` at `a k₀ g b k₀` the generator
  depends analytically on the coordinates and the translates, and at trivial translates it is
  `(∑ k, w k) X` near `0`, so it is a local diffeomorphism between two exponential charts
  (`MeasureTheory.addHaar_inter_preimage_eq_zero_of_hasStrictFDerivAt`). With the continuity of `ψ`
  on the box (`ι` is an embedding):
  `Unitary.exists_absolutelyContinuous_map_restrict_of_apply_eq_expAverage`.
* For `G = unitary A`: `Unitary.exists_measure_inter_preimage_expUnitary_sum_eq_zero` and
  `Unitary.exists_absolutelyContinuous_map_restrict_expAverage`.

This is the one-link step of the absolute continuity of the block renormalization transformations:
a block average depends on a link occurring once in each of several of its loops through such a
map.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory Complex
open scoped Real

namespace Unitary

variable {A : Type*} [CStarAlgebra A] {G : Type*} [Group G] [TopologicalSpace G]
  (ι : G →* unitary A) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (j : E →ₗᵢ[ℝ] selfAdjoint A) (p : selfAdjoint A →L[ℝ] E)

/-- The exponential `x ↦ exp (i j x)` of an element of the Lie algebra `E`, lifted along `ι`. -/
noncomputable def expLift (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range ι) (x : E) :
    G :=
  (hexp x).choose

omit [TopologicalSpace G] in
theorem expLift_spec (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range ι) (x : E) :
    ι (expLift ι j hexp x) = selfAdjoint.expUnitary (j x) :=
  (hexp x).choose_spec

theorem continuous_expLift (hι : Topology.IsEmbedding ι)
    (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range ι) :
    Continuous (expLift ι j hexp) := by
  refine hι.continuous_iff.2 ?_
  have : (ι ∘ expLift ι j hexp) = fun x : E ↦ selfAdjoint.expUnitary (j x) :=
    funext (expLift_spec ι j hexp)
  rw [this]
  exact selfAdjoint.continuous_expUnitary.comp j.continuous

/-- **The exponential chart of a subgroup** `ι : G →* unitary A` with Lie algebra `j : E → 𝔲`
and projection `p` (`p ∘ j = id`) on the ball of radius `r`: `g ↦ p (arg (ι g))` on the elements
within `2` of `1` with argument of norm `< r`, with inverse the lifted exponential on the ball of
radius `r` of `E`. For `r ≤ π` small enough that the arguments of the elements of `G` near `1`
are in the image of `j`. -/
noncomputable def subgroupExpChart (hι : Topology.IsEmbedding ι) (hp : ∀ x, p (j x) = x)
    (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range ι) {r : ℝ} (hrπ : r ≤ π)
    (hr : ∀ g : G, ‖(ι g : A) - 1‖ < r → j (p (argSelfAdjoint (ι g))) = argSelfAdjoint (ι g)) :
    OpenPartialHomeomorph G E where
  toFun g := p (argSelfAdjoint (ι g))
  invFun := expLift ι j hexp
  source := {g | ‖(ι g : A) - 1‖ < 2 ∧ ‖argSelfAdjoint (ι g)‖ < r}
  target := ball 0 r
  map_source' g hg := by
    have hmem := hr g ((norm_sub_one_le_norm_argSelfAdjoint hg.1).trans_lt hg.2)
    rw [mem_ball_zero_iff, ← j.norm_map, hmem]
    exact hg.2
  map_target' x hx := by
    have hx' : ‖j x‖ < r := by rw [j.norm_map]; exact mem_ball_zero_iff.1 hx
    have hxπ : ‖j x‖ < π := hx'.trans_le hrπ
    have h2 : selfAdjoint.expUnitary (j x) ∈ ball (1 : unitary A) 2 :=
      Unitary.openPartialHomeomorph.map_target (by simpa using hxπ)
    refine ⟨?_, ?_⟩
    · rw [expLift_spec]
      simpa [Subtype.dist_eq, dist_eq_norm] using h2
    · rw [expLift_spec, argSelfAdjoint_expUnitary hxπ]
      exact hx'
  left_inv' g hg := by
    have hmem := hr g ((norm_sub_one_le_norm_argSelfAdjoint hg.1).trans_lt hg.2)
    refine hι.injective ?_
    rw [expLift_spec, hmem, expUnitary_argSelfAdjoint hg.1]
  right_inv' x hx := by
    have hxπ : ‖j x‖ < π := by
      rw [j.norm_map]
      exact (mem_ball_zero_iff.1 hx).trans_le hrπ
    change p (argSelfAdjoint (ι (expLift ι j hexp x))) = x
    rw [expLift_spec, argSelfAdjoint_expUnitary hxπ, hp]
  open_source := by
    have hc : ContinuousOn (fun g : G ↦ argSelfAdjoint (ι g)) {g | ‖(ι g : A) - 1‖ < 2} :=
      continuousOn_argSelfAdjoint.comp hι.continuous.continuousOn fun g hg ↦ by
        simpa [Subtype.dist_eq, dist_eq_norm] using hg
    have ho : IsOpen {g : G | ‖(ι g : A) - 1‖ < 2} :=
      isOpen_lt ((continuous_subtype_val.comp hι.continuous).sub continuous_const).norm
        continuous_const
    exact hc.isOpen_inter_preimage ho (isOpen_lt continuous_norm continuous_const)
  open_target := isOpen_ball
  continuousOn_toFun := by
    refine p.continuous.comp_continuousOn ?_
    exact continuousOn_argSelfAdjoint.comp hι.continuous.continuousOn fun g hg ↦ by
      simpa [Subtype.dist_eq, dist_eq_norm] using hg.1
  continuousOn_invFun := (continuous_expLift ι j hι hexp).continuousOn

section Chart

variable (hι : Topology.IsEmbedding ι) (hp : ∀ x, p (j x) = x)
  (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range ι) {r : ℝ} (hrπ : r ≤ π)
  (hr : ∀ g : G, ‖(ι g : A) - 1‖ < r → j (p (argSelfAdjoint (ι g))) = argSelfAdjoint (ι g))

@[simp]
theorem coe_subgroupExpChart :
    ⇑(subgroupExpChart ι j p hι hp hexp hrπ hr) = fun g ↦ p (argSelfAdjoint (ι g)) := rfl

@[simp]
theorem coe_subgroupExpChart_symm :
    ⇑(subgroupExpChart ι j p hι hp hexp hrπ hr).symm = expLift ι j hexp := rfl

theorem subgroupExpChart_source : (subgroupExpChart ι j p hι hp hexp hrπ hr).source =
    {g | ‖(ι g : A) - 1‖ < 2 ∧ ‖argSelfAdjoint (ι g)‖ < r} := rfl

theorem subgroupExpChart_target : (subgroupExpChart ι j p hι hp hexp hrπ hr).target = ball 0 r :=
  rfl

/-- On the source of the chart, `j` of the chart is the argument. -/
theorem apply_subgroupExpChart_of_mem_source {g : G}
    (hg : g ∈ (subgroupExpChart ι j p hι hp hexp hrπ hr).source) :
    j (subgroupExpChart ι j p hι hp hexp hrπ hr g) = argSelfAdjoint (ι g) :=
  hr g ((norm_sub_one_le_norm_argSelfAdjoint hg.1).trans_lt hg.2)

end Chart

/-- **The exponential average of translates in a subgroup**
`g ↦ exp (i j (∑ k, w k p (arg (a k g b k)) + K)) P`, the exponential lifted along `ι`. -/
noncomputable def subgroupExpAverage (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range ι)
    {κ : Type*} [Fintype κ] (w : κ → ℝ) (a b : κ → G) (K : E) (P : G) (g : G) : G :=
  expLift ι j hexp (∑ k, w k • p (argSelfAdjoint (ι (a k * g * b k))) + K) * P

omit [TopologicalSpace G] in
/-- **The exponential average in a subgroup lifts the exponential average** at the elements whose
translates have arguments in the image of `j`. -/
theorem apply_subgroupExpAverage (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range ι)
    {κ : Type*} [Fintype κ] (w : κ → ℝ) (a b : κ → G) (K : E) (P : G) {g : G}
    (hg : ∀ k, j (p (argSelfAdjoint (ι (a k * g * b k)))) = argSelfAdjoint (ι (a k * g * b k))) :
    ι (subgroupExpAverage ι j p hexp w a b K P g) =
      expAverage A w (ι ∘ a) (ι ∘ b) (j K) (ι P) (ι g) := by
  rw [subgroupExpAverage, map_mul, expLift_spec, expAverage, map_add, map_sum]
  simp only [map_smul, hg]
  simp only [Function.comp_apply, map_mul]

omit [TopologicalSpace G] in
/-- The translates `a k g b k` are within `3 δ` of `1` when `a k (a k₀)⁻¹`, `(b k₀)⁻¹ b k` and
`a k₀ g b k₀` are within `δ`. -/
theorem norm_coe_mul_mul_sub_one_lt {κ : Type*} (a b : κ → G) (k₀ : κ) {δ : ℝ}
    (hα : ∀ k, ‖(ι (a k * (a k₀)⁻¹) : A) - 1‖ < δ) (hβ : ∀ k, ‖(ι ((b k₀)⁻¹ * b k) : A) - 1‖ < δ)
    {g : G} (hg : ‖(ι (a k₀ * g * b k₀) : A) - 1‖ < δ) (k : κ) :
    ‖(ι (a k * g * b k) : A) - 1‖ < 3 * δ := by
  have hsplit : a k * g * b k = (a k * (a k₀)⁻¹) * (a k₀ * g * b k₀) * ((b k₀)⁻¹ * b k) := by
    group
  rw [hsplit, map_mul, map_mul]
  refine (CStarRing.norm_coe_unitary_mul_mul_sub_one_le _ _ _).trans_lt ?_
  linarith [hα k, hβ k]

/-- **The left translations are differentiable in the exponential chart of a subgroup**, for all
small `r`: the transition map `x ↦ p (arg (g exp (i j x)))` is `x ↦ p (ℜ (-i ℓ (g exp (i j x))))`
for the analytic logarithm `ℓ` near `1`. -/
theorem eventually_differentiableOn_subgroupExpChart [FiniteDimensional ℂ A]
    (hι : Topology.IsEmbedding ι) (hp : ∀ x, p (j x) = x)
    (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range ι) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (hrπ : r ≤ π)
      (hr : ∀ g : G, ‖(ι g : A) - 1‖ < r → j (p (argSelfAdjoint (ι g))) = argSelfAdjoint (ι g))
      (g : G),
      DifferentiableOn ℝ (fun x ↦ subgroupExpChart ι j p hι hp hexp hrπ hr
          (g * (subgroupExpChart ι j p hι hp hexp hrπ hr).symm x))
        ((subgroupExpChart ι j p hι hp hexp hrπ hr).target ∩
          (subgroupExpChart ι j p hι hp hexp hrπ hr).symm ⁻¹'
            ((g * ·) ⁻¹' (subgroupExpChart ι j p hι hp hexp hrπ hr).source)) := by
  obtain ⟨ℓ, r₀, hr₀, han, -, harg⟩ := exists_argSelfAdjoint_eq_log (A := A)
  filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr' hrπ hr g
  obtain ⟨-, hr'⟩ := hr'
  set e := subgroupExpChart ι j p hι hp hexp hrπ hr
  let J : E →L[ℝ] A := I • ((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).comp
    j.toContinuousLinearMap
  let P : A →L[ℝ] E := p.comp (LinearMap.toContinuousLinearMap realPart)
  let F : E → E := fun x ↦ P (-(I • ℓ ((ι g : A) * NormedSpace.exp (J x))))
  have hcoe (x : E) : ((ι (g * expLift ι j hexp x) : unitary A) : A) =
      (ι g : A) * NormedSpace.exp (J x) := by
    rw [map_mul, expLift_spec, Submonoid.coe_mul, selfAdjoint.expUnitary_coe]
    rfl
  have hnear (x : E) (hx : g * e.symm x ∈ e.source) :
      ‖((ι (g * expLift ι j hexp x) : unitary A) : A) - 1‖ < r₀ :=
    ((norm_sub_one_le_norm_argSelfAdjoint hx.1).trans_lt hx.2).trans_le hr'
  refine DifferentiableOn.congr (f := F) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hn : ‖(ι g : A) * NormedSpace.exp (J x) - 1‖ < r₀ := by
      rw [← hcoe]
      exact hnear x hx.2
    have hexp' : DifferentiableAt ℝ (fun y : A ↦ NormedSpace.exp y) (J x) :=
      (NormedSpace.exp_analytic (𝕂 := ℝ) _).differentiableAt
    have hin : DifferentiableAt ℝ (fun y : E ↦ (ι g : A) * NormedSpace.exp (J y)) x :=
      (hexp'.comp x J.differentiableAt).const_mul _
    exact (P.differentiableAt.comp x
      ((((han _ hn).differentiableAt.restrictScalars ℝ).comp x hin).const_smul I).neg)
      |>.differentiableWithinAt
  · change p (argSelfAdjoint (ι (g * expLift ι j hexp x))) = F x
    simp only [F, P, ContinuousLinearMap.coe_comp, Function.comp_apply, ← hcoe]
    congr 1
    ext
    rw [harg _ (hnear x hx.2), LinearMap.coe_toContinuousLinearMap', ← harg _ (hnear x hx.2),
      selfAdjoint.realPart_coe]

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Haar measure on a subgroup of the unitary group and Lebesgue measure in exponential
coordinates have the same null sets**: for an embedding `ι : G →* unitary A` with Lie algebra
`j : E → 𝔲` (`exp (i j E) ⊆ ι G`), for all small `r`, every left-invariant `μ` on `G` positive on
open sets and every Haar measure `ν` on `E`. -/
theorem eventually_measure_subgroupExpChart_source_inter_preimage_eq_zero_iff
    [FiniteDimensional ℂ A] (hι : Topology.IsEmbedding ι) (hp : ∀ x, p (j x) = x)
    (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range ι)
    (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (ν : Measure E)
    [ν.IsAddHaarMeasure] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (hrπ : r ≤ π)
      (hr : ∀ g : G, ‖(ι g : A) - 1‖ < r → j (p (argSelfAdjoint (ι g))) = argSelfAdjoint (ι g))
      (s : Set E),
      μ ((subgroupExpChart ι j p hι hp hexp hrπ hr).source ∩
          subgroupExpChart ι j p hι hp hexp hrπ hr ⁻¹' s) = 0 ↔
        ν ((subgroupExpChart ι j p hι hp hexp hrπ hr).target ∩ s) = 0 := by
  filter_upwards [eventually_differentiableOn_subgroupExpChart ι j p hι hp hexp] with r h hrπ hr s
  exact OpenPartialHomeomorph.measure_source_inter_preimage_eq_zero_iff μ ν (h hrπ hr) s

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- **Exponential averages of translates pull back null sets on a subgroup.** For an embedding
`ι : G →* unitary A` with Lie algebra `j : E → 𝔲` (`p ∘ j = id`, `exp (i j E) ⊆ ι G`, and the
arguments of the elements of `G` near `1` in the image of `j`) and positive weights `w` on a
finite family there is `0 < δ₀ ≤ 1 / 2` such that for all `δ ≤ δ₀`, all `a k`, `b k`, `P` in `G`
and `K ∈ E` with the translates `a k (a k₀)⁻¹`, `(b k₀)⁻¹ b k` within `δ` of `1` and `‖K‖ < δ`,
every map `ψ` of `G` lifting the exponential average
`g ↦ exp (i (∑ k, w k arg (a k g b k) + j K)) P` (for instance `Unitary.subgroupExpAverage`)
along `ι` on `{g | ‖a k₀ g b k₀ - 1‖ < δ}` pulls back `μ`-null sets to `μ`-null sets there, for a
bi-invariant `μ` positive on open sets. In the exponential chart of `G` at `h = a k₀ g b k₀` the
generator is `X ↦ ∑ k, w k p (arg (α k exp (i j X) β k))` with `α k`, `β k` near `1`; at
`α = β = 1` it is `(∑ k, w k) X` near `0`, so its derivative is invertible near there, and the
map is a local diffeomorphism of exponential coordinates. -/
theorem exists_measure_inter_preimage_eq_zero_of_apply_eq_expAverage [FiniteDimensional ℂ A]
    (hι : Topology.IsEmbedding ι) (hp : ∀ x, p (j x) = x)
    (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range ι)
    (harg : ∃ r > 0, ∀ g : G, ‖(ι g : A) - 1‖ < r →
      j (p (argSelfAdjoint (ι g))) = argSelfAdjoint (ι g))
    (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    [μ.IsOpenPosMeasure] {κ : Type*} [Fintype κ] (w : κ → ℝ) (hw : ∀ k, 0 < w k) (k₀ : κ) :
    ∃ δ₀ > 0, δ₀ ≤ 1 / 2 ∧ ∀ δ ≤ δ₀, ∀ (a b : κ → G) (K : E) (P : G) (ψ : G → G),
      (∀ k, ‖(ι (a k * (a k₀)⁻¹) : A) - 1‖ < δ) →
      (∀ k, ‖(ι ((b k₀)⁻¹ * b k) : A) - 1‖ < δ) → ‖K‖ < δ →
      (∀ g, ‖(ι (a k₀ * g * b k₀) : A) - 1‖ < δ →
        ι (ψ g) = expAverage A w (ι ∘ a) (ι ∘ b) (j K) (ι P) (ι g)) →
      ∀ N : Set G, μ N = 0 →
        μ ({g | ‖(ι (a k₀ * g * b k₀) : A) - 1‖ < δ} ∩ ψ ⁻¹' N) = 0 := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : FiniteDimensional ℝ E := FiniteDimensional.of_injective j.toLinearMap j.injective
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let ν : Measure E := Measure.addHaar
  obtain ⟨r₁, hr₁, hr₁j⟩ := harg
  obtain ⟨ℓ, r, hr, hℓan, hℓexp, hargℓ⟩ := exists_argSelfAdjoint_eq_log (A := A)
  -- a radius of the exponential chart on which the null sets correspond
  obtain ⟨r₂, hr₂', hr₂, hr₂π⟩ : ∃ r₂, (∀ (hrπ : r₂ ≤ π)
      (hr : ∀ g : G, ‖(ι g : A) - 1‖ < r₂ → j (p (argSelfAdjoint (ι g))) = argSelfAdjoint (ι g))
      (s : Set E),
      μ ((subgroupExpChart ι j p hι hp hexp hrπ hr).source ∩
          subgroupExpChart ι j p hι hp hexp hrπ hr ⁻¹' s) = 0 ↔
        ν ((subgroupExpChart ι j p hι hp hexp hrπ hr).target ∩ s) = 0) ∧
        0 < r₂ ∧ r₂ ≤ min π r₁ := by
    obtain ⟨r₂, h, h'⟩ :=
      ((eventually_measure_subgroupExpChart_source_inter_preimage_eq_zero_iff ι j p hι hp hexp μ
        ν).and (Ioc_mem_nhdsGT (lt_min Real.pi_pos hr₁))).exists
    exact ⟨r₂, h, h'.1, h'.2⟩
  have hr₂π' : r₂ ≤ π := hr₂π.trans (min_le_left _ _)
  have hr₂j : ∀ g : G, ‖(ι g : A) - 1‖ < r₂ →
      j (p (argSelfAdjoint (ι g))) = argSelfAdjoint (ι g) :=
    fun g hg ↦ hr₁j g (hg.trans_le (hr₂π.trans (min_le_right _ _)))
  set e := subgroupExpChart ι j p hι hp hexp hr₂π' hr₂j with he
  have hchart := hr₂' hr₂π' hr₂j
  -- the generator in exponential coordinates, with the translates as parameters
  let J : E →L[ℝ] A := I • ((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).comp
    j.toContinuousLinearMap
  have hJ (X : E) : J X = I • ((j X : selfAdjoint A) : A) := rfl
  have hJn (X : E) : ‖J X‖ = ‖X‖ := by
    rw [hJ, norm_smul, norm_I, one_mul, ← j.norm_map]
    rfl
  let P' : A →L[ℝ] E := p.comp (LinearMap.toContinuousLinearMap realPart)
  have hP' (u : unitary A) (hu : ‖(u : A) - 1‖ < r) :
      P' (-(I • ℓ u)) = p (argSelfAdjoint u) := by
    simp only [P', ContinuousLinearMap.coe_comp, Function.comp_apply]
    congr 1
    ext
    rw [LinearMap.coe_toContinuousLinearMap', ← hargℓ _ hu, selfAdjoint.realPart_coe]
  let inner (k : κ) (q : ((κ → A) × (κ → A)) × E) : A :=
    q.1.1 k * NormedSpace.exp (J q.2) * q.1.2 k
  let Ψ : ((κ → A) × (κ → A)) × E → E := fun q ↦ ∑ k, w k • P' (-(I • ℓ (inner k q)))
  let p₀ : ((κ → A) × (κ → A)) × E := ((1, 1), 0)
  let D : ((κ → A) × (κ → A)) × E → (E →L[ℝ] E) :=
    fun q ↦ (fderiv ℝ Ψ q).comp (ContinuousLinearMap.inr ℝ _ _)
  have hinner_an (k : κ) (q : ((κ → A) × (κ → A)) × E) : AnalyticAt ℝ (inner k) q := by
    let fst₂ : ((κ → A) × (κ → A)) × E →L[ℝ] (κ → A) × (κ → A) :=
      ContinuousLinearMap.fst ℝ _ _
    have h₁ : AnalyticAt ℝ (fun q : ((κ → A) × (κ → A)) × E ↦ NormedSpace.exp (J q.2)) q :=
      (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp
        ((J.comp (ContinuousLinearMap.snd ℝ _ _)).analyticAt q)
    have ha : AnalyticAt ℝ (fun q : ((κ → A) × (κ → A)) × E ↦ q.1.1 k) q :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ A) k).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp fst₂)).analyticAt q)
    have hb : AnalyticAt ℝ (fun q : ((κ → A) × (κ → A)) × E ↦ q.1.2 k) q :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ A) k).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp fst₂)).analyticAt q)
    exact (ha.mul h₁).mul hb
  have hinner0 (k : κ) : inner k p₀ = 1 := by simp [inner, p₀]
  have hΨan (q : ((κ → A) × (κ → A)) × E) (hq : ∀ k, ‖inner k q - 1‖ < r) :
      AnalyticAt ℝ Ψ q := by
    refine Finset.analyticAt_fun_sum _ fun k _ ↦ ?_
    have h : AnalyticAt ℝ (fun q ↦ ℓ (inner k q)) q :=
      ((hℓan _ (hq k)).restrictScalars (𝕜 := ℝ)).comp (hinner_an k q)
    have h₂ : AnalyticAt ℝ (fun q ↦ P' (-(I • ℓ (inner k q)))) q :=
      (P'.analyticAt _).comp (h.fun_const_smul (c := I)).fun_neg
    exact h₂.fun_const_smul (c := w k)
  set W := ∑ k, w k with hW_def
  have hW : 0 < W := Finset.sum_pos (fun k _ ↦ hw k) ⟨k₀, Finset.mem_univ _⟩
  have hΨ1 (X : E) (hX : ‖X‖ < r) : Ψ ((1, 1), X) = W • X := by
    have hI : ℓ (NormedSpace.exp (J X)) = J X := hℓexp _ (by rw [hJn]; exact hX)
    have hPX : P' (-(I • J X)) = X := by
      rw [hJ, smul_smul, I_mul_I, neg_one_smul, neg_neg]
      simp only [P', ContinuousLinearMap.coe_comp, Function.comp_apply,
        LinearMap.coe_toContinuousLinearMap', selfAdjoint.realPart_coe, hp]
    simp only [Ψ, inner, Pi.one_apply, one_mul, mul_one, hI, hPX, hW_def, Finset.sum_smul]
  have hΨ0 : Ψ p₀ = 0 := by simpa using hΨ1 0 (by simpa using hr)
  have hΨan0 : AnalyticAt ℝ Ψ p₀ := hΨan p₀ fun k ↦ by simpa [hinner0 k] using hr
  have hD0 : D p₀ = W • ContinuousLinearMap.id ℝ E := by
    have h₁ : HasFDerivAt (fun X ↦ Ψ ((1, 1), X)) (D p₀) 0 :=
      hΨan0.differentiableAt.hasFDerivAt.comp (0 : E) (hasFDerivAt_prodMk_right _ _)
    have h₂ : HasFDerivAt (fun X ↦ Ψ ((1, 1), X)) (W • ContinuousLinearMap.id ℝ E) 0 := by
      refine ((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul W).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : E) hr] with X hX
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
  have hgood : ∀ᶠ q in 𝓝 p₀, (∀ k, ‖inner k q - 1‖ < r) ∧ IsUnit (D q) ∧ ‖Ψ q‖ < r₂ / 2 := by
    refine (eventually_all.2 fun k ↦ ?_).and
      ((hDcont.eventually ((Units.isOpen (R := E →L[ℝ] E)).mem_nhds hunit0)).and ?_)
    · filter_upwards [(hinner_an k p₀).continuousAt.eventually (ball_mem_nhds _ hr)] with q hq
      rwa [hinner0, dist_eq_norm] at hq
    · filter_upwards [hΨan0.continuousAt.eventually (ball_mem_nhds _ (half_pos hr₂))] with q hq
      rwa [hΨ0, dist_zero_right] at hq
  obtain ⟨ε, hε, hεgood⟩ := Metric.eventually_nhds_iff.1 hgood
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := exists_norm_argSelfAdjoint_lt (A := A) (lt_min hε hr₂)
  refine ⟨min (min ε δ₁) (min (min r r₁ / 3) (min (r₂ / 2) (1 / 2))), by positivity,
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
    fun δ hδ₀ a b K P ψ hα hβ hK hψ N hN ↦ ?_⟩
  have hδε : δ ≤ ε := hδ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδδ₁ : δ ≤ δ₁ := hδ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδr : δ ≤ min r r₁ / 3 := hδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδr₂ : δ ≤ r₂ / 2 :=
    hδ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ2 : δ ≤ 2 := hδ₀.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))))
  -- the parameters of the generator
  let q : (κ → A) × (κ → A) :=
    (fun k ↦ (ι (a k * (a k₀)⁻¹) : A), fun k ↦ (ι ((b k₀)⁻¹ * b k) : A))
  have hq : dist q (1, 1) < ε := by
    rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, dist_pi_lt_iff hε]
    exact ⟨fun k ↦ by simpa [q, dist_eq_norm] using (hα k).trans_le hδε,
      fun k ↦ by simpa [q, dist_eq_norm] using (hβ k).trans_le hδε⟩
  have hgoodX (X : E) (hX : ‖X‖ < ε) := hεgood (y := (q, X)) (by
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right]
    exact ⟨hq, hX⟩)
  -- the generator is a local diffeomorphism of exponential coordinates
  let Φ : E → E := fun X ↦ Ψ (q, X) + K
  let f' : E → E ≃L[ℝ] E := fun X ↦
    if h : IsUnit (D (q, X)) then ContinuousLinearEquiv.unitsEquiv ℝ _ h.unit
    else ContinuousLinearEquiv.refl ℝ _
  have hΦ : ∀ X ∈ ball (0 : E) ε, HasStrictFDerivAt Φ (f' X : E →L[ℝ] E) X := by
    intro X hX
    obtain ⟨hin, hu, -⟩ := hgoodX X (by simpa using hX)
    have hf' : (f' X : E →L[ℝ] E) = D (q, X) := by
      simp only [f', hu, ↓reduceDIte]
      ext y
      simp [ContinuousLinearEquiv.unitsEquiv_apply]
    rw [hf']
    exact ((hΨan (q, X) hin).hasStrictFDerivAt.comp X
      ((hasStrictFDerivAt_const q X).prodMk (hasStrictFDerivAt_id X))).add_const K
  -- the null sets in exponential coordinates
  let T₂ : Set E := e.target ∩ {Z | e.symm Z * P ∈ N}
  have hT₂ : ν T₂ = 0 := by
    refine (hchart {Z | e.symm Z * P ∈ N}).1
      (measure_mono_null ?_ ((measure_mul_right_null μ P).2 hN))
    rintro u ⟨hu, hus⟩
    change u * P ∈ N
    rw [← e.left_inv hu]
    exact hus
  have hΦnull : ν (ball 0 ε ∩ Φ ⁻¹' T₂) = 0 :=
    addHaar_inter_preimage_eq_zero_of_hasStrictFDerivAt ν f' hΦ hT₂
  have hsrc_null : μ (e.source ∩ e ⁻¹' (ball 0 ε ∩ Φ ⁻¹' T₂)) = 0 :=
    (hchart _).2 (measure_mono_null inter_subset_right hΦnull)
  -- change variables to `h = a k₀ g b k₀`
  refine measure_mono_null (t := (fun g ↦ a k₀ * g) ⁻¹' ((fun g ↦ g * b k₀) ⁻¹'
    (e.source ∩ e ⁻¹' (ball 0 ε ∩ Φ ⁻¹' T₂)))) ?_ ?_
  swap
  · rw [measure_preimage_mul, measure_preimage_mul_right]
    exact hsrc_null
  rintro g ⟨hg, hgN⟩
  have hg' : ‖(ι (a k₀ * g * b k₀) : A) - 1‖ < δ := hg
  set h := a k₀ * g * b k₀ with hh
  have hh2 : ‖(ι h : A) - 1‖ < 2 := hg'.trans_le hδ2
  have harg_h : ‖argSelfAdjoint (ι h)‖ < min ε r₂ := hδ₁' (ι h) (hg'.trans_le hδδ₁)
  have hsrc : h ∈ e.source := ⟨hh2, (lt_min_iff.1 harg_h).2⟩
  set X := e h with hX_def
  have hjX : j X = argSelfAdjoint (ι h) := apply_subgroupExpChart_of_mem_source ι j p hι hp hexp
    hr₂π' hr₂j hsrc
  have hXε : ‖X‖ < ε := by
    rw [← j.norm_map, hjX]
    exact (lt_min_iff.1 harg_h).1
  have hexp_h : (ι h : A) = NormedSpace.exp (J X) := by
    conv_lhs => rw [← expUnitary_argSelfAdjoint hh2, ← hjX]
    exact selfAdjoint.expUnitary_coe _
  -- the generator at `g` is `j` of `Ψ` at the parameters and the coordinate of `h`
  have hkey : ∑ k, w k • argSelfAdjoint (ι (a k * g * b k)) = j (Ψ (q, X)) := by
    simp only [Ψ, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (w k • ·) ?_
    have hsplit : a k * g * b k = (a k * (a k₀)⁻¹) * h * ((b k₀)⁻¹ * b k) := by
      rw [hh]
      group
    have hnear : ‖(ι (a k * g * b k) : A) - 1‖ < min r r₁ := by
      rw [hsplit, map_mul, map_mul]
      refine (CStarRing.norm_coe_unitary_mul_mul_sub_one_le _ _ _).trans_lt ?_
      linarith [hα k, hβ k]
    have hinner : inner k (q, X) = (ι (a k * g * b k) : A) := by
      rw [hsplit, map_mul, map_mul]
      simp only [inner, q, Submonoid.coe_mul, ← hexp_h]
    rw [hinner, hP' _ (hnear.trans_le (min_le_left _ _)),
      hr₁j _ (hnear.trans_le (min_le_right _ _))]
  have hgoodq := hgoodX X hXε
  have hΦt : ‖Φ X‖ < r₂ := by
    calc ‖Φ X‖ ≤ ‖Ψ (q, X)‖ + ‖K‖ := norm_add_le _ _
      _ < r₂ / 2 + r₂ / 2 := add_lt_add hgoodq.2.2 (hK.trans_le hδr₂)
      _ = r₂ := add_halves r₂
  have hψg : ψ g = e.symm (Φ X) * P := by
    refine hι.injective ?_
    rw [hψ g hg', map_mul, coe_subgroupExpChart_symm, expLift_spec]
    simp only [expAverage, Function.comp_apply, ← map_mul, hkey, Φ, map_add]
  refine ⟨hsrc, mem_ball_zero_iff.2 hXε, ⟨mem_ball_zero_iff.2 hΦt, ?_⟩⟩
  change e.symm (Φ X) * P ∈ N
  rw [← hψg]
  exact hgN

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- **Exponential averages of translates on a subgroup push the measure on a box to an absolutely
continuous one**: in the setting of
`Unitary.exists_measure_inter_preimage_eq_zero_of_apply_eq_expAverage`, every lift `ψ` of the
exponential average along `ι` on the box `{g | ‖a k₀ g b k₀ - 1‖ < δ}` is almost everywhere
measurable there and pushes `μ` on it to a measure absolutely continuous with respect to `μ`. -/
theorem exists_absolutelyContinuous_map_restrict_of_apply_eq_expAverage [FiniteDimensional ℂ A]
    (hι : Topology.IsEmbedding ι) (hp : ∀ x, p (j x) = x)
    (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range ι)
    (harg : ∃ r > 0, ∀ g : G, ‖(ι g : A) - 1‖ < r →
      j (p (argSelfAdjoint (ι g))) = argSelfAdjoint (ι g))
    (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    [μ.IsOpenPosMeasure] {κ : Type*} [Fintype κ] (w : κ → ℝ) (hw : ∀ k, 0 < w k) (k₀ : κ) :
    ∃ δ₀ > 0, δ₀ ≤ 1 / 2 ∧ ∀ δ ≤ δ₀, ∀ (a b : κ → G) (K : E) (P : G) (ψ : G → G),
      (∀ k, ‖(ι (a k * (a k₀)⁻¹) : A) - 1‖ < δ) →
      (∀ k, ‖(ι ((b k₀)⁻¹ * b k) : A) - 1‖ < δ) → ‖K‖ < δ →
      (∀ g, ‖(ι (a k₀ * g * b k₀) : A) - 1‖ < δ →
        ι (ψ g) = expAverage A w (ι ∘ a) (ι ∘ b) (j K) (ι P) (ι g)) →
        AEMeasurable ψ (μ.restrict {g | ‖(ι (a k₀ * g * b k₀) : A) - 1‖ < δ}) ∧
        (μ.restrict {g | ‖(ι (a k₀ * g * b k₀) : A) - 1‖ < δ}).map ψ ≪ μ := by
  obtain ⟨δ₀, hδ₀, hδ₀2, h⟩ :=
    exists_measure_inter_preimage_eq_zero_of_apply_eq_expAverage ι j p hι hp hexp harg μ w hw k₀
  refine ⟨δ₀, hδ₀, hδ₀2, fun δ hδ a b K P ψ hα hβ hK hψ ↦ ?_⟩
  have hδ2 : δ ≤ 1 / 2 := hδ.trans hδ₀2
  have hO : IsOpen {g : G | ‖(ι (a k₀ * g * b k₀) : A) - 1‖ < δ} :=
    isOpen_lt ((continuous_subtype_val.comp (hι.continuous.comp
      ((continuous_const.mul continuous_id).mul continuous_const))).sub continuous_const).norm
      continuous_const
  have hc : ContinuousOn ψ {g : G | ‖(ι (a k₀ * g * b k₀) : A) - 1‖ < δ} := by
    refine hι.isInducing.continuousOn_iff.2 ?_
    have hmaps := mapsTo_mul_mul_ball (ι ∘ a) (ι ∘ b) k₀ hδ2
      (fun k ↦ by simpa only [Function.comp_apply, map_mul, map_inv] using hα k)
      (fun k ↦ by simpa only [Function.comp_apply, map_mul, map_inv] using hβ k)
    have hc' : ContinuousOn (expAverage A w (ι ∘ a) (ι ∘ b) (j K) (ι P) ∘ ι)
        {g : G | ‖(ι (a k₀ * g * b k₀) : A) - 1‖ < δ} := by
      refine (continuousOn_expUnitary_sum w (ι ∘ a) (ι ∘ b) (j K) (ι P) hmaps).comp
        hι.continuous.continuousOn fun g hg ↦ ?_
      have hg' : ‖(ι (a k₀ * g * b k₀) : A) - 1‖ < δ := hg
      rw [map_mul, map_mul] at hg'
      exact hg'
    refine hc'.congr fun g hg ↦ ?_
    have hg' : ‖(ι (a k₀ * g * b k₀) : A) - 1‖ < δ := hg
    exact hψ g hg'
  have hm : AEMeasurable ψ (μ.restrict {g | ‖(ι (a k₀ * g * b k₀) : A) - 1‖ < δ}) :=
    hc.aemeasurable hO.measurableSet
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun N hN hN0 ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm hN, Measure.restrict_apply' hO.measurableSet]
  rw [inter_comm]
  exact h δ hδ a b K P ψ hα hβ hK hψ N hN0

section UnitaryGroup

variable [MeasurableSpace A] [BorelSpace A]

/-- **Exponential averages of translates pull back null sets** (the unitary group itself): for
positive weights `w` on a finite family there is `δ > 0` such that for all unitaries `a k`, `b k`,
`P` and every self-adjoint `K` with the translates `a k (a k₀)⁻¹`, `(b k₀)⁻¹ b k` within `δ` of
`1` and `‖K‖ < δ`, the map `g ↦ exp (i (∑ k, w k arg (a k g b k) + K)) P` pulls back `μ`-null
sets to `μ`-null sets on `{g | ‖a k₀ g b k₀ - 1‖ < δ}`, for a bi-invariant `μ` positive on open
sets. -/
theorem exists_measure_inter_preimage_expUnitary_sum_eq_zero [FiniteDimensional ℂ A]
    (μ : Measure (unitary A)) [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    [μ.IsOpenPosMeasure] {κ : Type*} [Fintype κ] (w : κ → ℝ) (hw : ∀ k, 0 < w k) (k₀ : κ) :
    ∃ δ > 0, ∀ (a b : κ → unitary A) (K : selfAdjoint A) (P : unitary A),
      (∀ k, ‖((a k * (a k₀)⁻¹ : unitary A) : A) - 1‖ < δ) →
      (∀ k, ‖(((b k₀)⁻¹ * b k : unitary A) : A) - 1‖ < δ) → ‖K‖ < δ →
      ∀ N : Set (unitary A), μ N = 0 →
        μ ({g | ‖((a k₀ * g * b k₀ : unitary A) : A) - 1‖ < δ} ∩
          expAverage A w a b K P ⁻¹' N) = 0 := by
  obtain ⟨δ, hδ, -, h⟩ := exists_measure_inter_preimage_eq_zero_of_apply_eq_expAverage
    (MonoidHom.id (unitary A)) (LinearIsometry.id (R := ℝ) (E := selfAdjoint A))
    (ContinuousLinearMap.id ℝ (selfAdjoint A)) Topology.IsEmbedding.id (fun _ ↦ rfl)
    (fun _ ↦ ⟨_, rfl⟩) ⟨1, one_pos, fun _ _ ↦ rfl⟩ μ w hw k₀
  exact ⟨δ, hδ, fun a b K P hα hβ hK N hN ↦ h δ le_rfl a b K P _ hα hβ hK (fun _ _ ↦ rfl) N hN⟩

/-- **Exponential averages of translates push the measure on a box to an absolutely continuous
one** (the unitary group itself): for positive weights there is `δ > 0` such that, when the
translates `a k (a k₀)⁻¹`, `(b k₀)⁻¹ b k` are within `δ` of `1` and `‖K‖ < δ`, the exponential
average is almost everywhere measurable on the box `{g | ‖a k₀ g b k₀ - 1‖ < δ}` and pushes `μ`
on it to a measure absolutely continuous with respect to `μ`. -/
theorem exists_absolutelyContinuous_map_restrict_expAverage [FiniteDimensional ℂ A]
    (μ : Measure (unitary A)) [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    [μ.IsOpenPosMeasure] {κ : Type*} [Fintype κ] (w : κ → ℝ) (hw : ∀ k, 0 < w k) (k₀ : κ) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ (a b : κ → unitary A) (K : selfAdjoint A) (P : unitary A),
      (∀ k, ‖((a k * (a k₀)⁻¹ : unitary A) : A) - 1‖ < δ) →
      (∀ k, ‖(((b k₀)⁻¹ * b k : unitary A) : A) - 1‖ < δ) → ‖K‖ < δ →
        AEMeasurable (expAverage A w a b K P)
          (μ.restrict {g | ‖((a k₀ * g * b k₀ : unitary A) : A) - 1‖ < δ}) ∧
        (μ.restrict {g | ‖((a k₀ * g * b k₀ : unitary A) : A) - 1‖ < δ}).map
          (expAverage A w a b K P) ≪ μ := by
  obtain ⟨δ, hδ, hδ2, h⟩ := exists_absolutelyContinuous_map_restrict_of_apply_eq_expAverage
    (MonoidHom.id (unitary A)) (LinearIsometry.id (R := ℝ) (E := selfAdjoint A))
    (ContinuousLinearMap.id ℝ (selfAdjoint A)) Topology.IsEmbedding.id (fun _ ↦ rfl)
    (fun _ ↦ ⟨_, rfl⟩) ⟨1, one_pos, fun _ _ ↦ rfl⟩ μ w hw k₀
  exact ⟨δ, hδ, hδ2, fun a b K P hα hβ hK ↦ h δ le_rfl a b K P _ hα hβ hK (fun _ _ ↦ rfl)⟩

end UnitaryGroup

end Unitary
