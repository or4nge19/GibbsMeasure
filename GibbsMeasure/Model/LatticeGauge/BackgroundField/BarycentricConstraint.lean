/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Map
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Translation
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitaryMinimum
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage
public import GibbsMeasure.Model.LatticeGauge.ContourBarycenter
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.Deriv
public import GibbsMeasure.Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The analytic block average (0.12) and its constraint at the flat field

T. Bałaban, CMP 109 (1987), (0.10)–(0.12): the block average with averaged contour variables, in
exponential coordinates `U = exp (i Z)` near the flat field, as an analytic function of the
complexified configuration (the analogue for (0.12) of `blockAverageC`, `coarseLogC` for the
double-contour average (0.4)).

* `contourBarycenterC`: the averaged contour variable (0.10)–(0.11) of `exp (i Z)`, the exponential
  barycenter within `r` of the transports along the contours of `contourFamily n`
  (`NormedSpace.expBarycenter`);
* `barycentricBlockLoopC`, `barycentricBlockAverageC`: the loops
  `𝐔(y, x) U([x, x']) 𝐔(y', x')⁻¹ U(c)⁻¹` and the average `exp (∑ₓ L^{-d} log loopₓ) U(c)` of
  (0.12) (the carrier's unitary `barycentricBlockLoop`, `barycentricBlockAverage`, with the analytic
  local logarithm and the ring inverse);
* `barycentricCoarseLogC`: the constraint `-i log` of (0.12) on every coarse link of the torus,
  read from the centre of its initial block.

**The constraint at the flat field** (`eventually_barycentricCoarseLogC`): for every small radius
`r`, it vanishes at `0`, is analytic there, and its derivative along every line is the linearised
block average `Q = linearAverageC`, the derivative of the double-contour constraint `coarseLogC`
(`hasDerivAt_coarseLogC_smul_zero`): the two block averages agree to first order at the flat
field. The identity behind it (`sum_loopWeight_smul_sum_pathGens_blockLoopWord`): the linearised
double-contour loops average to the linearised loops of (0.12), whose contour parts are the means
of the contour sums (`eventually_contourBarycenterC`, the derivative of the barycenter at the
constant family `1`, `NormedSpace.eventually_hasFDerivAt_expBarycenter_one`).

**The unitary map** (`eventually_barycentricBlockAverageC_eq_barycentricBlockAverage`): for all
small `r`, `ε`, near the flat field, on a Hermitian field `Z` the analytic average is the carrier's
block average (0.12) `barycentricBlockAverage r ε` of the unitary field `exp (i Z)`, and `i` times
its generator is the analytic one (`eventually_sum_localLog_barycentricBlockLoopC`); near `0`,
`exp (i G Z)` is the analytic average (`eventually_exp_barycentricCoarseLogC`), and `G` reads
`exp (i Z)` only (`barycentricCoarseLogC_congr`). On the torus `G Z = arg M(exp (i Z))` for the
carrier's map (0.12) (`eventually_barycentricCoarseLogC_eq_arg`), so `G Z = b` gives
`M(exp (i Z)) = exp (i b)` (`eventually_torusBarycentricBlockAverageMap_unitaryField`).

**`SU(n)`.** For traceless `Z` the averaged contour variables and the loops have determinant `1`
(`eventually_det_contourBarycenterC`, `eventually_det_barycentricBlockLoopC`, from
`Matrix.eventually_isExpBarycenter_det_eq_one`), the analytic generator is traceless
(`eventually_trace_sum_localLog_barycentricBlockLoopC`), so the constraint maps traceless fields
to traceless fields (`eventually_barycentricCoarseLogC_mem_tracelessFields`); on traceless
Hermitian `Z` the generator of (0.12) is traceless
(`eventually_trace_barycentricBlockAverageGenerator_unitaryField`), and the carrier's special
unitary map (0.12) sends `exp (i Z)` to `exp (i b)` when `G Z = b`
(`eventually_torusSpecialUnitaryBarycentricBlockAverageMap_specialUnitaryField`).

**The adjoint field.** `exp (i Z⋆) = (exp (i Z)⁻¹)⋆`, and `(V⁻¹)⋆` is a barycenter of the
`(U j⁻¹)⋆` (`NormedSpace.IsExpBarycenter.star_ringInverse`), so near the flat field the averaged
contour variables, the loops and the average of `Z⋆` are `(·⁻¹)⋆` of those of `Z`
(`eventually_contourBarycenterC_star`, `eventually_barycentricBlockLoopC_star`,
`eventually_barycentricBlockAverageC_star`) and `G (Z⋆) = (G Z)⋆`
(`eventually_barycentricCoarseLogC_star`).

**Constant gauge transformations.** For a bound `C` and every small radius, on every lattice and
for every unit `g` (an element of `G^c`) with `‖g‖ ‖g⁻¹‖ ≤ C` (the `_uniform` forms; for the
unitaries `C = 1`, one radius for all, `eventually_barycentricCoarseLogC_unitary_fieldConj`), near
the flat field the averaged contour variables, the loops and the average
of `g Z g⁻¹` are the `g`-conjugates of those of `Z` (`eventually_contourBarycenterC_fieldConj`,
`eventually_barycentricBlockLoopC_fieldConj`, `eventually_barycentricBlockAverageC_fieldConj`),
and `G (g Z g⁻¹) = g (G Z) g⁻¹` (`eventually_barycentricCoarseLogC_fieldConj`).

**The background-field chart** (`IsBackgroundFieldChart` at `G = barycentricCoarseLogC r`): for
every small radius the chosen background field is a chart of the constrained critical points
(`eventually_isBackgroundFieldChart_backgroundField_barycentric`), Hermitian with real
multiplier on real data with block average `exp (i b)` under the carrier's map (0.12)
(`eventually_backgroundField_barycentric_unitaryField`), and covariant under constant gauge
transformations (`eventually_backgroundField_barycentric_fieldConj`). For `SU(n)`
(`IsSpecialUnitaryBackgroundFieldChart` at `G`): the chosen background field is a chart for every
small radius (`eventually_isSpecialUnitaryBackgroundFieldChart_barycentric`), and on Hermitian
traceless data it solves `G (Z b) = b`, is Hermitian with real multiplier, and `exp (i Z b)` has
block average `exp (i b)` under the carrier's special unitary map (0.12)
(`eventually_specialUnitaryBackgroundField_barycentric_specialUnitaryField`); near the flat field
`exp (i Z)` lies in every small-field set `S_c`
(`eventually_specialUnitaryField_mem_doubleBlockSmallSet`), so at every positive threshold
[CA]'s extended averaging map sends `exp (i Z b)` to `exp (i b)`
(`eventually_specialUnitaryBackgroundField_barycentric_extendedBlockAverageMap`).

**Uniformly in the volume.** Every threshold in `r` (and `ε`) above is that of the exponential
barycenter on the contour families `contourFamily q`, `q ∈ blockOffsets L`, independent of the
lattice: the `_uniform` forms quantify the lattice `X` (`eventually_contourBarycenterC_uniform`, …,
`eventually_trace_sum_localLog_barycentricBlockLoopC_uniform`) or the torus size `N`
(`eventually_barycentricCoarseLogC_uniform`, `eventually_barycentricCoarseLogC_eq_arg_uniform`,
`eventually_barycentricCoarseLogC_star_uniform`,
`eventually_barycentricCoarseLogC_mem_tracelessFields_uniform`,
`eventually_torusSpecialUnitaryBarycentricBlockAverageMap_specialUnitaryField_uniform`) inside
the tolerance filters: one tolerance pair serves every torus.

**Not here.** The gauge-chart form of covariance (`g` near `1`, the (0.12) analogue of
`eventually_coarseLogC_gaugeChart`: `BackgroundField/BarycentricCovariance.lean`); the hypercubic
group (`BackgroundField/BarycentricHypercubic.lean`); the minimum property of the `SU(n)` chart
at (0.12) (the (0.12) axial estimate, DEF-AVERAGE-BRANCH).
-/

@[expose] public section

open Complex Filter Topology NormedSpace

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

section Average

variable [AddCommGroup X] (e : ι → X) [Fintype ι] [DecidableEq ι]

/-- **The analytic averaged contour variable** (CMP 109 (0.10)–(0.11)) of the complexified
configuration `exp (i Z)` from `y` with offset `n`: the exponential barycenter within `r` of the
transports along the contours of `contourFamily n` from `y`. -/
noncomputable def contourBarycenterC (r : ℝ) (Z : LatticeLink X ι → A) (y : X) (n : ι → ℤ) : A :=
  expBarycenter r fun Γ : contourFamily n ↦ ((pathHolonomy e (expField Z) y Γ : Aˣ) : A)

/-- The loop of the analytic block average (0.12) through the site `x = y + ∑ n μ e μ` of the block
of `y`, for the coarse link from `y` to `y' = y + L e μ`: `𝐔(y, x) U([x, x']) 𝐔(y', x')⁻¹ U(c)⁻¹`,
`x' = x + L e μ`, `c` the straight path from `y` to `y'`. -/
noncomputable def barycentricBlockLoopC (r : ℝ) (L : ℕ) (Z : LatticeLink X ι → A) (y : X) (μ : ι)
    (n : ι → ℤ) : A :=
  contourBarycenterC e r Z y n *
    ((pathHolonomy e (expField Z) (y + ∑ ν, n ν • e ν) (List.replicate L (μ, true)) : Aˣ) : A) *
      Ring.inverse (contourBarycenterC e r Z (y + L • e μ) n) *
        (((pathHolonomy e (expField Z) y (List.replicate L (μ, true)))⁻¹ : Aˣ) : A)

/-- **The analytic block average with averaged contour variables** (CMP 109 (0.12)) of the
complexified configuration `exp (i Z)` on the coarse link from `y` along `μ`:
`exp (∑ₓ L^{-d} log loopₓ) U(c)`, the sum over the sites `x` of the block of `y`. -/
noncomputable def barycentricBlockAverageC (r : ℝ) (L : ℕ) (Z : LatticeLink X ι → A) (y : X)
    (μ : ι) : A :=
  exp (∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
      localLog ℂ A (barycentricBlockLoopC e r L Z y μ n)) *
    ((pathHolonomy e (expField Z) y (List.replicate L (μ, true)) : Aˣ) : A)

/-- **The linearised double-contour loop splits** into the contour sums from the two end points:
for contours `Γ`, `Γ'` with offset `n`, the sum along the loop of (0.4) is
`h(Γ from y) + h([x, x']) - h(Γ' from y') - h(c)`. -/
theorem sum_pathGens_blockLoopWord (h : LatticeLink X ι → A) {n : ι → ℤ}
    {Γ Γ' : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n) (hΓ' : Γ' ∈ contourFamily n) (L : ℕ)
    (y : X) (μ : ι) :
    (pathGens e h y (blockLoopWord L μ Γ Γ')).sum =
      (pathGens e h y Γ).sum +
        (pathGens e h (y + ∑ ν, n ν • e ν) (List.replicate L (μ, true))).sum -
          (pathGens e h (y + L • e μ) Γ').sum -
            (pathGens e h y (List.replicate L (μ, true))).sum := by
  have h1 : pathEnd e y Γ = y + ∑ ν, n ν • e ν := pathEnd_of_mem_contourFamily hΓ y
  have e3 : pathEnd e y (Γ ++ List.replicate L (μ, true)) = pathEnd e (y + L • e μ) Γ' := by
    rw [pathEnd_append, h1, pathEnd_replicate, pathEnd_of_mem_contourFamily hΓ']
    abel
  have e4 : pathEnd e y (Γ ++ List.replicate L (μ, true) ++ FreeGroup.invRev Γ') =
      pathEnd e y (List.replicate L (μ, true)) := by
    rw [pathEnd_append, e3, pathEnd_invRev, pathEnd_replicate]
  rw [blockLoopWord, pathGens_append, pathGens_append, pathGens_append, List.sum_append,
    List.sum_append, List.sum_append, e4, e3, h1, sum_pathGens_invRev, sum_pathGens_invRev]
  abel

/-- **The linearised double-contour average is the linearised average (0.12)**: the weighted sum
over the loops of (0.4) of the sums along them is the sum over the offsets `n` of a block, with
weight `L^{-d}`, of the mean contour sum from `y`, the sum along `[x, x']`, minus the mean contour
sum from `y'` and the sum along the coarse link. -/
theorem sum_loopWeight_smul_sum_pathGens_blockLoopWord (h : LatticeLink X ι → A) (L : ℕ) (y : X)
    (μ : ι) :
    ∑ t ∈ loopIndex L, (loopWeight L t : ℂ) • (pathGens e h y (blockLoopWord L μ t.2.1 t.2.2)).sum =
      ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        (((contourFamily n).card : ℂ)⁻¹ • ∑ Γ ∈ contourFamily n, (pathGens e h y Γ).sum +
          (pathGens e h (y + ∑ ν, n ν • e ν) (List.replicate L (μ, true))).sum -
            ((contourFamily n).card : ℂ)⁻¹ •
              ∑ Γ ∈ contourFamily n, (pathGens e h (y + L • e μ) Γ).sum -
                (pathGens e h y (List.replicate L (μ, true))).sum) := by
  rw [loopIndex, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hc : ((contourFamily n).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨_, axialWord_mem_contourFamily n⟩).ne'
  generalize hG : contourFamily n = G at hc ⊢
  have hmem : ∀ Γ ∈ G, Γ ∈ contourFamily n := fun Γ hΓ ↦ hG ▸ hΓ
  generalize hk : ((((L : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) = k
  have hw : ∀ p : List (ι × Bool) × List (ι × Bool),
      (loopWeight L ⟨n, p⟩ : ℂ) = k * ((G.card : ℂ)⁻¹ * (G.card : ℂ)⁻¹) := fun p ↦ by
    rw [← hk, ← hG]
    simp only [loopWeight, ofReal_mul, ofReal_inv, ofReal_natCast]
    ring
  rw [Finset.sum_product]
  rw [Finset.sum_congr rfl fun Γ hΓ ↦ Finset.sum_congr rfl fun Γ' hΓ' ↦ by
    rw [hw, sum_pathGens_blockLoopWord e h (hmem Γ hΓ) (hmem Γ' hΓ')]]
  simp only [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    ← Complex.coe_smul, hk]
  simp only [← Nat.cast_smul_eq_nsmul ℂ]
  match_scalars <;> field_simp

variable [Fintype X]

/-- **The averaged contour variable at the flat field**: for every small radius `r`, at `Z = 0`
it is `1`, it is analytic there, and along every line its derivative is the mean of the contour
sums. The thresholds in `r` are the same on every lattice `X`. -/
theorem eventually_contourBarycenterC_uniform (n : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] [Fintype X] (e : ι → X) (y : X),
      contourBarycenterC e r (0 : LatticeLink X ι → A) y n = 1 ∧
      AnalyticAt ℂ (fun Z : LatticeLink X ι → A ↦ contourBarycenterC e r Z y n) 0 ∧
      ∀ h : LatticeLink X ι → A, HasDerivAt (fun t : ℝ ↦ contourBarycenterC e r (t • h) y n)
        (((contourFamily n).card : ℂ)⁻¹ • ∑ Γ ∈ contourFamily n, (pathGens e h y Γ).sum) 0 := by
  filter_upwards [eventually_expBarycenter_one ℂ (A := A) (ι := contourFamily n),
    eventually_hasFDerivAt_expBarycenter_one ℂ (A := A) (ι := contourFamily n)]
    with r h1 h2 X _ _ e y
  set F : (LatticeLink X ι → A) → (contourFamily n → A) :=
    fun Z Γ ↦ ((pathHolonomy e (expField Z) y Γ : Aˣ) : A) with hF
  have hF0 : F 0 = 1 := funext fun Γ ↦ by simp [F]
  have hFan : AnalyticAt ℂ F 0 :=
    AnalyticAt.pi fun Γ ↦ analyticAt_pathHolonomy_expField e y Γ 0
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · change expBarycenter r (F 0) = 1
    rw [hF0, h1]
  · have han := h2.1
    rw [← hF0] at han
    exact han.comp hFan
  · have hFd : HasDerivAt (fun t : ℝ ↦ F (t • h)) (fun Γ ↦ (pathGens e h y Γ).sum) 0 :=
      hasDerivAt_pi.2 fun Γ ↦ hasDerivAt_pathHolonomy_expField_smul_zero e h y Γ
    have hd := (h2.2.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hFd (by simp [hF0])
    refine hd.congr_deriv ?_
    simp only [ContinuousLinearMap.coe_restrictScalars', FunLike.coe_smul,
      FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, ContinuousLinearMap.proj_apply,
      Fintype.card_coe]
    rw [← Finset.sum_coe_sort (contourFamily n)]

/-- **The averaged contour variable at the flat field**: for every small radius `r`, at `Z = 0`
it is `1`, it is analytic there, and along every line its derivative is the mean of the contour
sums. -/
theorem eventually_contourBarycenterC (n : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y : X, contourBarycenterC e r (0 : LatticeLink X ι → A) y n = 1 ∧
      AnalyticAt ℂ (fun Z : LatticeLink X ι → A ↦ contourBarycenterC e r Z y n) 0 ∧
      ∀ h : LatticeLink X ι → A, HasDerivAt (fun t : ℝ ↦ contourBarycenterC e r (t • h) y n)
        (((contourFamily n).card : ℂ)⁻¹ • ∑ Γ ∈ contourFamily n, (pathGens e h y Γ).sum) 0 :=
  (eventually_contourBarycenterC_uniform (A := A) n).mono fun _ h ↦ h X e

/-- **The loops of (0.12) at the flat field**: for every small radius `r`, at `Z = 0` the loop is
`1`, it is analytic there, and along every line its derivative is the mean contour sum from `y`,
plus the sum along `[x, x']`, minus the mean contour sum from `y'` and the sum along the coarse
link. The thresholds in `r` are the same on every lattice `X`. -/
theorem eventually_barycentricBlockLoopC_uniform (L : ℕ) (μ : ι) (n : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] [Fintype X] (e : ι → X) (y : X),
      barycentricBlockLoopC e r L (0 : LatticeLink X ι → A) y μ n = 1 ∧
      AnalyticAt ℂ (fun Z : LatticeLink X ι → A ↦ barycentricBlockLoopC e r L Z y μ n) 0 ∧
      ∀ h : LatticeLink X ι → A,
        HasDerivAt (fun t : ℝ ↦ barycentricBlockLoopC e r L (t • h) y μ n)
          (((contourFamily n).card : ℂ)⁻¹ • ∑ Γ ∈ contourFamily n, (pathGens e h y Γ).sum +
            (pathGens e h (y + ∑ ν, n ν • e ν) (List.replicate L (μ, true))).sum -
              ((contourFamily n).card : ℂ)⁻¹ •
                ∑ Γ ∈ contourFamily n, (pathGens e h (y + L • e μ) Γ).sum -
                  (pathGens e h y (List.replicate L (μ, true))).sum) 0 := by
  filter_upwards [eventually_contourBarycenterC_uniform (A := A) n] with r hB X _ _ e y
  obtain ⟨h0, han, hd⟩ := hB X e y
  obtain ⟨h0', han', hd'⟩ := hB X e (y + L • e μ)
  have hinv : ∀ (Z : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)),
      (((pathHolonomy e (expField Z) x w)⁻¹ : Aˣ) : A) =
        Ring.inverse ((pathHolonomy e (expField Z) x w : Aˣ) : A) :=
    fun Z x w ↦ (Ring.inverse_unit _).symm
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · simp [barycentricBlockLoopC, h0, h0']
  · simp only [barycentricBlockLoopC, hinv]
    refine ((han.mul (analyticAt_pathHolonomy_expField e _ _ 0)).mul ?_).mul ?_
    · exact (analyticAt_inverse (𝕜 := ℂ) (1 : Aˣ)).comp_of_eq han' (by simp [h0'])
    · exact (analyticAt_inverse (𝕜 := ℂ) (1 : Aˣ)).comp_of_eq
        (analyticAt_pathHolonomy_expField e _ _ 0) (by simp)
  · have h₃ := (hd' h).ringInverse (by simp [h0'])
    have h₄ := (hasDerivAt_pathHolonomy_expField_smul_zero e h y
      (List.replicate L (μ, true))).ringInverse (by simp)
    have h₅ := (((hd h).fun_mul (hasDerivAt_pathHolonomy_expField_smul_zero e h
      (y + ∑ ν, n ν • e ν) (List.replicate L (μ, true)))).fun_mul h₃).fun_mul h₄
    simp only [barycentricBlockLoopC, hinv]
    refine h₅.congr_deriv ?_
    simp only [zero_smul, h0, h0', expField_zero, pathHolonomy_one, Units.val_one,
      Ring.inverse_one, one_mul, mul_one]
    module

/-- **The loops of (0.12) at the flat field**: for every small radius `r`, at `Z = 0` the loop is
`1`, it is analytic there, and along every line its derivative is the mean contour sum from `y`,
plus the sum along `[x, x']`, minus the mean contour sum from `y'` and the sum along the coarse
link. -/
theorem eventually_barycentricBlockLoopC (L : ℕ) (μ : ι) (n : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y : X,
      barycentricBlockLoopC e r L (0 : LatticeLink X ι → A) y μ n = 1 ∧
      AnalyticAt ℂ (fun Z : LatticeLink X ι → A ↦ barycentricBlockLoopC e r L Z y μ n) 0 ∧
      ∀ h : LatticeLink X ι → A,
        HasDerivAt (fun t : ℝ ↦ barycentricBlockLoopC e r L (t • h) y μ n)
          (((contourFamily n).card : ℂ)⁻¹ • ∑ Γ ∈ contourFamily n, (pathGens e h y Γ).sum +
            (pathGens e h (y + ∑ ν, n ν • e ν) (List.replicate L (μ, true))).sum -
              ((contourFamily n).card : ℂ)⁻¹ •
                ∑ Γ ∈ contourFamily n, (pathGens e h (y + L • e μ) Γ).sum -
                  (pathGens e h y (List.replicate L (μ, true))).sum) 0 :=
  (eventually_barycentricBlockLoopC_uniform (A := A) L μ n).mono fun _ h ↦ h X e

/-- **The analytic block average (0.12) at the flat field**: for every small radius `r`, at
`Z = 0` it is `1`, it is analytic there, and along every line its derivative is the derivative
`∑ₜ wₜ h(loopₜ) + h(straight)` of the double-contour average (0.4)
(`hasDerivAt_blockAverageC_smul_zero`). The thresholds in `r` are the same on every lattice `X`. -/
theorem eventually_barycentricBlockAverageC_uniform (L : ℕ) (μ : ι) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] [Fintype X] (e : ι → X) (y : X),
      barycentricBlockAverageC e r L (0 : LatticeLink X ι → A) y μ = 1 ∧
      AnalyticAt ℂ (fun Z : LatticeLink X ι → A ↦ barycentricBlockAverageC e r L Z y μ) 0 ∧
      ∀ h : LatticeLink X ι → A,
        HasDerivAt (fun t : ℝ ↦ barycentricBlockAverageC e r L (t • h) y μ)
          ((∑ t ∈ loopIndex L, (loopWeight L t : ℂ) •
            (pathGens e h y (blockLoopWord L μ t.2.1 t.2.2)).sum) +
              (pathGens e h y (List.replicate L (μ, true))).sum) 0 := by
  filter_upwards [(Filter.eventually_all_finset (blockOffsets L)).2 fun n _ ↦
    eventually_barycentricBlockLoopC_uniform (A := A) L μ n] with r hl X _ _ e y
  have hS0 : ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
      localLog ℂ A (barycentricBlockLoopC e r L (0 : LatticeLink X ι → A) y μ n) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by rw [(hl n hn X e y).1, (localLog_spec ℂ A).2.1, smul_zero]
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · simp [barycentricBlockAverageC, hS0]
  · unfold barycentricBlockAverageC
    refine AnalyticAt.mul ?_ (analyticAt_pathHolonomy_expField e _ _ 0)
    refine (exp_analytic (𝕂 := ℂ) _).comp ?_
    refine Finset.analyticAt_fun_sum _ fun n hn ↦ AnalyticAt.fun_const_smul ?_
    exact (localLog_spec ℂ A).1.comp_of_eq (hl n hn X e y).2.1 (hl n hn X e y).1
  · have hS : HasDerivAt (fun t : ℝ ↦ ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        localLog ℂ A (barycentricBlockLoopC e r L (t • h) y μ n))
        (∑ t ∈ loopIndex L, (loopWeight L t : ℂ) •
          (pathGens e h y (blockLoopWord L μ t.2.1 t.2.2)).sum) 0 := by
      rw [sum_loopWeight_smul_sum_pathGens_blockLoopWord]
      refine HasDerivAt.fun_sum fun n hn ↦ HasDerivAt.const_smul _ ?_
      exact ((localLog_spec ℂ A).2.2.1.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ)
        ((hl n hn X e y).2.2 h) (by simp [(hl n hn X e y).1])
    have h₁ := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)).comp_hasDerivAt_of_eq (0 : ℝ) hS
      (by simp only [zero_smul, hS0])
    rw [one_apply_eq_self] at h₁
    have h₂ := h₁.fun_mul (hasDerivAt_pathHolonomy_expField_smul_zero e h y
      (List.replicate L (μ, true)))
    refine h₂.congr_deriv ?_
    simp only [Function.comp_apply, zero_smul, hS0, NormedSpace.exp_zero, expField_zero,
      pathHolonomy_one, Units.val_one, one_mul, mul_one]

/-- **The analytic block average (0.12) at the flat field**: for every small radius `r`, at
`Z = 0` it is `1`, it is analytic there, and along every line its derivative is the derivative
`∑ₜ wₜ h(loopₜ) + h(straight)` of the double-contour average (0.4)
(`hasDerivAt_blockAverageC_smul_zero`). -/
theorem eventually_barycentricBlockAverageC (L : ℕ) (μ : ι) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y : X,
      barycentricBlockAverageC e r L (0 : LatticeLink X ι → A) y μ = 1 ∧
      AnalyticAt ℂ (fun Z : LatticeLink X ι → A ↦ barycentricBlockAverageC e r L Z y μ) 0 ∧
      ∀ h : LatticeLink X ι → A,
        HasDerivAt (fun t : ℝ ↦ barycentricBlockAverageC e r L (t • h) y μ)
          ((∑ t ∈ loopIndex L, (loopWeight L t : ℂ) •
            (pathGens e h y (blockLoopWord L μ t.2.1 t.2.2)).sum) +
              (pathGens e h y (List.replicate L (μ, true))).sum) 0 :=
  (eventually_barycentricBlockAverageC_uniform (A := A) L μ).mono fun _ h ↦ h X e

/-- **The analytic generator of (0.12) on unitary fields**: for all small `r` and `ε`, near the
flat field, for a Hermitian field `Z` the analytic generator `∑ₓ L^{-d} log loopₓ` of `exp (i Z)`
is `i` times the generator of the carrier's block average (0.12) of the unitary field `exp (i Z)`
(`unitaryField`, `barycentricBlockAverageGenerator`): the contours are within `ε` of each other,
so the averaged contour variables are the barycenters, and on unitaries near `1` the local
logarithm is `i arg` (`NormedSpace.eventually_localLog_coe_unitary`, `cfc_log_coe_unitary`). The
thresholds in `r` and `ε` are the same on every lattice `X`. -/
theorem eventually_sum_localLog_barycentricBlockLoopC_uniform (L : ℕ) (μ : ι) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] [Finite X]
      (e : ι → X) (y : X), ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      ∀ hZ : fieldStar Z = Z, ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ A (barycentricBlockLoopC e r L Z y μ n) =
        I • barycentricBlockAverageGenerator r ε e L (unitaryField Z hZ) y μ := by
  filter_upwards [(Filter.eventually_all_finset (blockOffsets L)).2 fun n _ ↦
    eventually_barycentricBlockLoopC_uniform (A := A) L μ n,
    eventually_eventually_all_finset (blockOffsets L : Finset (ι → ℤ)) fun n _ ↦
      eventually_unitaryExpBarycenter (A := A) (ι := contourFamily n)] with r hl hub
  filter_upwards [hub, self_mem_nhdsWithin] with ε hub hε X _ _ e y
  cases nonempty_fintype X
  have hsmall (y' : X) (n : ι → ℤ) : ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      ∀ Γ ∈ contourFamily n, ∀ Γ' ∈ contourFamily n,
        ‖((pathHolonomy e (expField Z) y' Γ : Aˣ) : A) - pathHolonomy e (expField Z) y' Γ'‖ <
          ε := by
    refine (Filter.eventually_all_finset _).2 fun Γ _ ↦
      (Filter.eventually_all_finset _).2 fun Γ' _ ↦ ?_
    have h : Tendsto (fun Z : LatticeLink X ι → A ↦ ((pathHolonomy e (expField Z) y' Γ : Aˣ) : A) -
        pathHolonomy e (expField Z) y' Γ') (𝓝 0) (𝓝 0) := by
      have h₀ := (analyticAt_pathHolonomy_expField e y' Γ
        (0 : LatticeLink X ι → A)).continuousAt.tendsto.sub
          (analyticAt_pathHolonomy_expField e y' Γ' (0 : LatticeLink X ι → A)).continuousAt.tendsto
      simpa using h₀
    have h' := h.norm
    rw [norm_zero] at h'
    exact h'.eventually (gt_mem_nhds hε)
  have hlog (n : ι → ℤ) (hn : n ∈ blockOffsets L) : ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      ∀ u : unitary A, (u : A) = barycentricBlockLoopC e r L Z y μ n →
        localLog ℂ A (barycentricBlockLoopC e r L Z y μ n) =
          I • (Unitary.argSelfAdjoint u : A) := by
    have h : Tendsto (fun Z : LatticeLink X ι → A ↦ barycentricBlockLoopC e r L Z y μ n) (𝓝 0)
        (𝓝 1) := by
      simpa [(hl n hn X e y).1] using (hl n hn X e y).2.1.continuousAt.tendsto
    filter_upwards [h.eventually (eventually_localLog_coe_unitary A)] with Z hZ
    exact hZ
  filter_upwards [(Filter.eventually_all_finset (blockOffsets L)).2 fun n _ ↦ hsmall y n,
    (Filter.eventually_all_finset (blockOffsets L)).2 fun n _ ↦ hsmall (y + L • e μ) n,
    (Filter.eventually_all_finset (blockOffsets L)).2 hlog] with Z hs₁ hs₂ hlg hZ
  have hRinv (u : unitary A) : Ring.inverse (u : A) = ((u⁻¹ : unitary A) : A) := by
    simpa using Ring.inverse_unit (Unitary.toUnits u)
  have hB (n : ι → ℤ) (hn : n ∈ blockOffsets L) (y' : X)
      (hs : ∀ Γ ∈ contourFamily n, ∀ Γ' ∈ contourFamily n,
        ‖((pathHolonomy e (expField Z) y' Γ : Aˣ) : A) - pathHolonomy e (expField Z) y' Γ'‖ < ε) :
      contourBarycenterC e r Z y' n = (contourBarycenter r ε e (unitaryField Z hZ) y' n : A) := by
    have hU : ∀ j k : contourFamily n,
        ‖((pathHolonomy e (unitaryField Z hZ) y' j : unitary A) : A) -
          pathHolonomy e (unitaryField Z hZ) y' k‖ < ε := fun j k ↦ by
      simpa only [coe_pathHolonomy_unitaryField] using hs j j.2 k k.2
    rw [contourBarycenter, (hub n hn _ _ hU).2.2.2]
    simp only [contourBarycenterC, coe_pathHolonomy_unitaryField]
  have hloop (n : ι → ℤ) (hn : n ∈ blockOffsets L) : barycentricBlockLoopC e r L Z y μ n =
      (barycentricBlockLoop r ε e L (unitaryField Z hZ) y μ n : A) := by
    rw [barycentricBlockLoopC, barycentricBlockLoop, hB n hn y (hs₁ n hn),
      hB n hn (y + L • e μ) (hs₂ n hn)]
    simp only [Submonoid.coe_mul, ← hRinv, coe_pathHolonomy_unitaryField, Ring.inverse_unit]
  rw [barycentricBlockAverageGenerator, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [hlg n hn _ (hloop n hn).symm, neg_I_smul_cfc_log_coe_unitary, smul_comm]

omit [Fintype X] in
/-- **The analytic generator of (0.12) on unitary fields**: for all small `r` and `ε`, near the
flat field, for a Hermitian field `Z` the analytic generator `∑ₓ L^{-d} log loopₓ` of `exp (i Z)`
is `i` times the generator of the carrier's block average (0.12) of the unitary field `exp (i Z)`
(`unitaryField`, `barycentricBlockAverageGenerator`): the contours are within `ε` of each other,
so the averaged contour variables are the barycenters, and on unitaries near `1` the local
logarithm is `i arg` (`NormedSpace.eventually_localLog_coe_unitary`, `cfc_log_coe_unitary`). -/
theorem eventually_sum_localLog_barycentricBlockLoopC [Finite X] (L : ℕ) (y : X) (μ : ι) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      ∀ hZ : fieldStar Z = Z, ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ A (barycentricBlockLoopC e r L Z y μ n) =
        I • barycentricBlockAverageGenerator r ε e L (unitaryField Z hZ) y μ :=
  (eventually_sum_localLog_barycentricBlockLoopC_uniform (A := A) L μ).mono fun _ h ↦
    h.mono fun _ h ↦ h X e y

/-- **The analytic block average (0.12) is the carrier's block average (0.12) on unitary fields**:
for all small `r` and `ε`, near the flat field, for a Hermitian field `Z` the analytic average of
`exp (i Z)` is the block average with averaged contour variables (`barycentricBlockAverage`) of the
unitary field `exp (i Z)` (`unitaryField`; the generators by
`eventually_sum_localLog_barycentricBlockLoopC_uniform`). The thresholds in `r` and `ε` are the same
on every lattice `X`. -/
theorem eventually_barycentricBlockAverageC_eq_barycentricBlockAverage_uniform (L : ℕ) (μ : ι) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] [Finite X]
      (e : ι → X) (y : X), ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      ∀ hZ : fieldStar Z = Z, barycentricBlockAverageC e r L Z y μ =
        (barycentricBlockAverage r ε e L (unitaryField Z hZ) y μ : A) := by
  filter_upwards [eventually_sum_localLog_barycentricBlockLoopC_uniform (A := A) L μ]
    with r hr
  filter_upwards [hr] with ε hε X _ _ e y
  filter_upwards [hε X e y] with Z hZ hZ'
  rw [barycentricBlockAverageC, barycentricBlockAverage, Submonoid.coe_mul,
    selfAdjoint.expUnitary_coe, coe_pathHolonomy_unitaryField, hZ hZ']

omit [Fintype X] in
/-- **The analytic block average (0.12) is the carrier's block average (0.12) on unitary fields**:
for all small `r` and `ε`, near the flat field, for a Hermitian field `Z` the analytic average of
`exp (i Z)` is the block average with averaged contour variables (`barycentricBlockAverage`) of the
unitary field `exp (i Z)` (`unitaryField`; the generators by
`eventually_sum_localLog_barycentricBlockLoopC`). -/
theorem eventually_barycentricBlockAverageC_eq_barycentricBlockAverage [Finite X] (L : ℕ) (y : X)
    (μ : ι) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      ∀ hZ : fieldStar Z = Z, barycentricBlockAverageC e r L Z y μ =
        (barycentricBlockAverage r ε e L (unitaryField Z hZ) y μ : A) :=
  (eventually_barycentricBlockAverageC_eq_barycentricBlockAverage_uniform (A := A) L μ).mono
    fun _ h ↦ h.mono fun _ h ↦ h X e y

/-! ### The adjoint field -/

/-- **The averaged contour variable of the adjoint field** (CMP 109 (0.5) for the complexified
configuration): for every small radius `r`, near the flat field the averaged contour variable of
`Z⋆` is `(𝐔(Z)⁻¹)⋆`, and `𝐔(Z)` is a unit (`exp (i Z⋆) = (exp (i Z)⁻¹)⋆` on every link,
`coe_pathHolonomy_expField_star`; `NormedSpace.IsExpBarycenter.star_ringInverse`). The thresholds in
`r` are the same on every lattice `X`. -/
theorem eventually_contourBarycenterC_star_uniform (q : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] [Finite X] (e : ι → X) (y : X),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      contourBarycenterC e r (fun l ↦ star (Z l)) y q =
        star (Ring.inverse (contourBarycenterC e r Z y q)) ∧
      IsUnit (contourBarycenterC e r Z y q) := by
  filter_upwards [eventually_isExpBarycenter_unique ℂ (A := A) (ι := contourFamily q),
    self_mem_nhdsWithin] with r huniq hr X _ _ e y
  obtain ⟨δ, hδ, hex⟩ := exists_isExpBarycenter ℂ (A := A) (ι := contourFamily q) hr
  filter_upwards [(Filter.eventually_all_finset (contourFamily q)).2 fun Γ _ ↦
    (tendsto_pathHolonomy_expField_zero e y Γ).eventually (Metric.ball_mem_nhds (1 : A) hδ)]
    with Z hZ
  obtain ⟨V, hVu, hV⟩ := hex (fun Γ : contourFamily q ↦
    ((pathHolonomy e (expField Z) y Γ : Aˣ) : A)) 1 fun Γ ↦ by
      simpa [dist_eq_norm] using hZ Γ Γ.2
  have hB : contourBarycenterC e r Z y q = V :=
    hV.expBarycenter_eq fun V' hV' ↦ huniq _ _ _ (fun _ ↦ Units.isUnit _) hV' hV
  have hstar : IsExpBarycenter r (fun Γ : contourFamily q ↦
      ((pathHolonomy e (expField fun l ↦ star (Z l)) y Γ : Aˣ) : A)) (star (Ring.inverse V)) := by
    simpa only [coe_pathHolonomy_expField_star, Ring.inverse_unit] using hV.star_ringInverse hVu
  refine ⟨?_, by rw [hB]; exact hVu⟩
  rw [hB]
  exact hstar.expBarycenter_eq fun V' hV' ↦ huniq _ _ _ (fun _ ↦ Units.isUnit _) hV' hstar

omit [Fintype X] in
/-- **The averaged contour variable of the adjoint field** (CMP 109 (0.5) for the complexified
configuration): for every small radius `r`, near the flat field the averaged contour variable of
`Z⋆` is `(𝐔(Z)⁻¹)⋆`, and `𝐔(Z)` is a unit (`exp (i Z⋆) = (exp (i Z)⁻¹)⋆` on every link,
`coe_pathHolonomy_expField_star`; `NormedSpace.IsExpBarycenter.star_ringInverse`). -/
theorem eventually_contourBarycenterC_star [Finite X] (y : X) (q : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      contourBarycenterC e r (fun l ↦ star (Z l)) y q =
        star (Ring.inverse (contourBarycenterC e r Z y q)) ∧
      IsUnit (contourBarycenterC e r Z y q) :=
  (eventually_contourBarycenterC_star_uniform (A := A) q).mono fun _ h ↦ h X e y

/-- **The loops of (0.12) of the adjoint field**: for every small radius `r`, near the flat field
the loop of `Z⋆` is `(loop(Z)⁻¹)⋆`. The thresholds in `r` are the same on every lattice `X`. -/
theorem eventually_barycentricBlockLoopC_star_uniform (L : ℕ) (μ : ι) (q : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] [Finite X] (e : ι → X) (y : X),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      barycentricBlockLoopC e r L (fun l ↦ star (Z l)) y μ q =
        star (Ring.inverse (barycentricBlockLoopC e r L Z y μ q)) := by
  filter_upwards [eventually_contourBarycenterC_star_uniform (A := A) q] with r h X _ _ e y
  filter_upwards [h X e y, h X e (y + L • e μ)] with Z h₁ h₂
  obtain ⟨b₁, hb₁⟩ := h₁.2
  obtain ⟨b₂, hb₂⟩ := h₂.2
  have hP (x : X) (w : List (ι × Bool)) : pathHolonomy e (expField fun l ↦ star (Z l)) x w =
      star (pathHolonomy e (expField Z) x w)⁻¹ :=
    Units.ext (by rw [coe_pathHolonomy_expField_star, Units.coe_star])
  rw [barycentricBlockLoopC, barycentricBlockLoopC, h₁.1, h₂.1, ← hb₁, ← hb₂, hP, hP]
  simp only [Ring.inverse_unit, ← Units.coe_star, ← Units.val_mul]
  congr 1
  simp only [mul_inv_rev, inv_inv, star_mul, star_inv, mul_assoc]

omit [Fintype X] in
/-- **The loops of (0.12) of the adjoint field**: for every small radius `r`, near the flat field
the loop of `Z⋆` is `(loop(Z)⁻¹)⋆`. -/
theorem eventually_barycentricBlockLoopC_star [Finite X] (L : ℕ) (y : X) (μ : ι) (q : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      barycentricBlockLoopC e r L (fun l ↦ star (Z l)) y μ q =
        star (Ring.inverse (barycentricBlockLoopC e r L Z y μ q)) :=
  (eventually_barycentricBlockLoopC_star_uniform (A := A) L μ q).mono fun _ h ↦ h X e y

/-- **The analytic block average (0.12) of the adjoint field**: for every small radius `r`, near
the flat field the average of `Z⋆` is `(M(Z)⁻¹)⋆` (the loops by
`eventually_barycentricBlockLoopC_star_uniform`; near `1`, `log (a⁻¹)⋆ = -(log a)⋆`). The thresholds
in `r` are the same on every lattice `X`. -/
theorem eventually_barycentricBlockAverageC_star_uniform (L : ℕ) (μ : ι) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] [Finite X] (e : ι → X) (y : X),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      barycentricBlockAverageC e r L (fun l ↦ star (Z l)) y μ =
        star (Ring.inverse (barycentricBlockAverageC e r L Z y μ)) := by
  filter_upwards [(Filter.eventually_all_finset (blockOffsets L)).2 fun q _ ↦
      eventually_barycentricBlockLoopC_star_uniform (A := A) L μ q,
    (Filter.eventually_all_finset (blockOffsets L)).2 fun q _ ↦
      eventually_barycentricBlockLoopC_uniform (A := A) L μ q] with r hs hl X _ _ e y
  cases nonempty_fintype X
  have hM (q : ι → ℤ) (hq : q ∈ blockOffsets L) : Tendsto
      (fun Z : LatticeLink X ι → A ↦ barycentricBlockLoopC e r L Z y μ q) (𝓝 0) (𝓝 1) := by
    simpa [(hl q hq X e y).1] using (hl q hq X e y).2.1.continuousAt.tendsto
  have hMinv (q : ι → ℤ) (hq : q ∈ blockOffsets L) : Tendsto
      (fun Z : LatticeLink X ι → A ↦ Ring.inverse (barycentricBlockLoopC e r L Z y μ q)) (𝓝 0)
        (𝓝 1) := by
    simpa [Function.comp_def] using
      (NormedRing.inverse_continuousAt (1 : Aˣ)).tendsto.comp (hM q hq)
  filter_upwards [(Filter.eventually_all_finset (blockOffsets L)).2 fun q hq ↦ hs q hq X e y,
    (Filter.eventually_all_finset (blockOffsets L)).2 fun q hq ↦
      (hMinv q hq).eventually (eventually_localLog_star ℂ A),
    (Filter.eventually_all_finset (blockOffsets L)).2 fun q hq ↦
      (hM q hq).eventually (eventually_localLog_inv ℂ A),
    (Filter.eventually_all_finset (blockOffsets L)).2 fun q hq ↦
      (hM q hq).eventually (Units.isOpen.mem_nhds isUnit_one)] with Z h₁ h₂ h₃ h₄
  have hlog (q : ι → ℤ) (hq : q ∈ blockOffsets L) :
      localLog ℂ A (barycentricBlockLoopC e r L (fun l ↦ star (Z l)) y μ q) =
        -star (localLog ℂ A (barycentricBlockLoopC e r L Z y μ q)) := by
    obtain ⟨u, hu⟩ := h₄ q hq
    have hinv : Ring.inverse (barycentricBlockLoopC e r L Z y μ q) = ((u⁻¹ : Aˣ) : A) := by
      rw [← hu, Ring.inverse_unit]
    rw [h₁ q hq, h₂ q hq, hinv, h₃ q hq u hu, star_neg]
  have hS : ∑ q ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
      localLog ℂ A (barycentricBlockLoopC e r L (fun l ↦ star (Z l)) y μ q) =
        -star (∑ q ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ A (barycentricBlockLoopC e r L Z y μ q)) := by
    rw [star_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [hlog q hq]
    simp only [star_smul, star_trivial, smul_neg]
  generalize hT : (∑ q ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
    localLog ℂ A (barycentricBlockLoopC e r L Z y μ q)) = T at hS
  rw [barycentricBlockAverageC, barycentricBlockAverageC, hS, hT, coe_pathHolonomy_expField_star,
    ← coe_expUnit T, ← Units.val_mul, Ring.inverse_unit, mul_inv_rev, Units.val_mul, star_mul,
    coe_expUnit_inv, star_exp, star_neg]

omit [Fintype X] in
/-- **The analytic block average (0.12) of the adjoint field**: for every small radius `r`, near
the flat field the average of `Z⋆` is `(M(Z)⁻¹)⋆` (the loops by
`eventually_barycentricBlockLoopC_star`; near `1`, `log (a⁻¹)⋆ = -(log a)⋆`). -/
theorem eventually_barycentricBlockAverageC_star [Finite X] (L : ℕ) (y : X) (μ : ι) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      barycentricBlockAverageC e r L (fun l ↦ star (Z l)) y μ =
        star (Ring.inverse (barycentricBlockAverageC e r L Z y μ)) :=
  (eventually_barycentricBlockAverageC_star_uniform (A := A) L μ).mono fun _ h ↦ h X e y

/-! ### Constant gauge transformations -/

/-- **The averaged contour variable under a constant gauge transformation, uniformly**: for every
bound `C`, for every small radius `r`, on every lattice `X`, near the flat field and for every unit
`g` with `‖g‖ ‖g⁻¹‖ ≤ C` (one neighbourhood for all), `𝐔(g Z g⁻¹) = g 𝐔(Z) g⁻¹`, and `𝐔(Z)` is a
unit. The transports of `g Z g⁻¹` are `g h g⁻¹`, within `C ‖h - 1‖` of `1`; the conjugate of the
barycenter is a barycenter within `(‖g‖ ‖g⁻¹‖ + 1) r ≤ (C + 1) r`
(`NormedSpace.IsExpBarycenter.units_conj`), where barycenters are unique for small `r`. -/
theorem eventually_contourBarycenterC_fieldConj_uniform (q : ι → ℤ) (C : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] [Finite X] (e : ι → X) (y : X),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A), ∀ g : Aˣ, ‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ ≤ C →
      contourBarycenterC e r (fieldConj g Z) y q = g * contourBarycenterC e r Z y q * ↑g⁻¹ ∧
      IsUnit (contourBarycenterC e r Z y q) := by
  have hC1 : 0 < max C 0 + 1 := by positivity
  obtain ⟨r₀, hr₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_isExpBarycenter_unique ℂ (A := A) (ι := contourFamily q))
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr₀ hC1)] with r hr X _ _ e y
  obtain ⟨δ, hδ, hex⟩ := exists_isExpBarycenter ℂ (A := A) (ι := contourFamily q) hr.1
  filter_upwards [(Filter.eventually_all_finset (contourFamily q)).2 fun Γ _ ↦
      (tendsto_pathHolonomy_expField_zero e y Γ).eventually
        (Metric.ball_mem_nhds (1 : A) (div_pos hδ hC1))] with Z hZ g hg
  have hκ1 : 1 ≤ ‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ + 1 := le_add_of_nonneg_left (by positivity)
  have hκ : 0 < ‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ + 1 := zero_lt_one.trans_le hκ1
  have hgC : ‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ ≤ max C 0 + 1 := by linarith [le_max_left C 0]
  have hκr : (‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ + 1) * r ∈ Set.Ioo 0 r₀ := by
    refine ⟨mul_pos hκ hr.1, ?_⟩
    calc (‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ + 1) * r ≤ (max C 0 + 1) * r :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0]) hr.1.le
      _ < r₀ := by rw [mul_comm]; exact (lt_div_iff₀ hC1).1 hr.2
  have hle : r ≤ (‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ + 1) * r := le_mul_of_one_le_left hr.1.le hκ1
  have hrr : r ∈ Set.Ioo 0 r₀ := ⟨hr.1, hle.trans_lt hκr.2⟩
  have hZ₁ (Γ : contourFamily q) :
      ‖((pathHolonomy e (expField Z) y Γ : Aˣ) : A) - 1‖ < δ / (max C 0 + 1) := by
    simpa [dist_eq_norm] using hZ Γ Γ.2
  obtain ⟨V, hVu, hV⟩ := hex (fun Γ : contourFamily q ↦
    ((pathHolonomy e (expField Z) y Γ : Aˣ) : A)) 1 fun Γ ↦ by
      simpa using (hZ₁ Γ).trans_le (div_le_self hδ.le (by linarith [le_max_right C 0]))
  obtain ⟨W, -, hW⟩ := hex (fun Γ : contourFamily q ↦
    ((pathHolonomy e (expField (fieldConj g Z)) y Γ : Aˣ) : A)) 1 fun Γ ↦ by
      simp only [inv_one, Units.val_one, mul_one]
      have hconj : (g : A) * ((pathHolonomy e (expField Z) y Γ : Aˣ) : A) * ↑g⁻¹ - 1 =
          g * (((pathHolonomy e (expField Z) y Γ : Aˣ) : A) - 1) * ↑g⁻¹ := by
        rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
      rw [coe_pathHolonomy_expField_fieldConj, hconj]
      calc ‖(g : A) * (((pathHolonomy e (expField Z) y Γ : Aˣ) : A) - 1) * ↑g⁻¹‖
          ≤ ‖(g : A)‖ * ‖((pathHolonomy e (expField Z) y Γ : Aˣ) : A) - 1‖ *
            ‖((g⁻¹ : Aˣ) : A)‖ := norm_mul₃_le
        _ = ‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ *
            ‖((pathHolonomy e (expField Z) y Γ : Aˣ) : A) - 1‖ := by ring
        _ ≤ (max C 0 + 1) * ‖((pathHolonomy e (expField Z) y Γ : Aˣ) : A) - 1‖ :=
            mul_le_mul_of_nonneg_right hgC (norm_nonneg _)
        _ < (max C 0 + 1) * (δ / (max C 0 + 1)) := mul_lt_mul_of_pos_left (hZ₁ Γ) hC1
        _ = δ := mul_div_cancel₀ δ hC1.ne'
  have hB : contourBarycenterC e r Z y q = V :=
    hV.expBarycenter_eq fun V' hV' ↦ hsub hrr _ _ _ (fun _ ↦ Units.isUnit _) hV' hV
  have hB' : contourBarycenterC e r (fieldConj g Z) y q = W :=
    hW.expBarycenter_eq fun V' hV' ↦ hsub hrr _ _ _ (fun _ ↦ Units.isUnit _) hV' hW
  have hgV : IsExpBarycenter ((‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ + 1) * r)
      (fun Γ : contourFamily q ↦ ((pathHolonomy e (expField (fieldConj g Z)) y Γ : Aˣ) : A))
      (g * V * ↑g⁻¹) := by
    simpa only [coe_pathHolonomy_expField_fieldConj] using hV.units_conj g
  refine ⟨?_, hB ▸ hVu⟩
  rw [hB', hB]
  exact hsub hκr _ _ _ (fun _ ↦ Units.isUnit _) (hW.mono hle) hgV

omit [Fintype X] in
/-- **The averaged contour variable under a constant gauge transformation** `g ∈ G^c`: for every
small radius `r` (depending on `g` through `‖g‖ ‖g⁻¹‖`), near the flat field
`𝐔(g Z g⁻¹) = g 𝐔(Z) g⁻¹`, and `𝐔(Z)` is a unit
(`eventually_contourBarycenterC_fieldConj_uniform`). -/
theorem eventually_contourBarycenterC_fieldConj [Finite X] (g : Aˣ) (y : X) (q : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      contourBarycenterC e r (fieldConj g Z) y q = g * contourBarycenterC e r Z y q * ↑g⁻¹ ∧
      IsUnit (contourBarycenterC e r Z y q) :=
  (eventually_contourBarycenterC_fieldConj_uniform (A := A) q _).mono fun _ h ↦
    (h X e y).mono fun _ h ↦ h g le_rfl

/-- **The loops of (0.12) under a constant gauge transformation, uniformly**: for every bound `C`,
for every small radius `r`, on every lattice and for every unit `g` with `‖g‖ ‖g⁻¹‖ ≤ C`, near the
flat field the loop of `g Z g⁻¹` is `g loop(Z) g⁻¹`. -/
theorem eventually_barycentricBlockLoopC_fieldConj_uniform (L : ℕ) (μ : ι) (q : ι → ℤ) (C : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] [Finite X] (e : ι → X) (y : X)
      (g : Aˣ), ‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ ≤ C → ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      barycentricBlockLoopC e r L (fieldConj g Z) y μ q =
        g * barycentricBlockLoopC e r L Z y μ q * ↑g⁻¹ := by
  filter_upwards [eventually_contourBarycenterC_fieldConj_uniform (A := A) q C] with r h X _ _ e
    y g hg
  filter_upwards [h X e y, h X e (y + L • e μ)] with Z h₁ h₂
  replace h₁ := h₁ g hg
  replace h₂ := h₂ g hg
  obtain ⟨a, ha⟩ := h₁.2
  obtain ⟨b, hb⟩ := h₂.2
  have hP (x : X) (w : List (ι × Bool)) : pathHolonomy e (expField (fieldConj g Z)) x w =
      g * pathHolonomy e (expField Z) x w * g⁻¹ :=
    Units.ext (by rw [coe_pathHolonomy_expField_fieldConj]; simp)
  rw [barycentricBlockLoopC, barycentricBlockLoopC, h₁.1, h₂.1, ← ha, ← hb]
  simp only [hP, ← Units.val_mul, Ring.inverse_unit]
  exact congrArg Units.val (by group)

omit [Fintype X] in
/-- **The loops of (0.12) under a constant gauge transformation**: for every small radius `r`,
near the flat field the loop of `g Z g⁻¹` is `g loop(Z) g⁻¹`. -/
theorem eventually_barycentricBlockLoopC_fieldConj [Finite X] (g : Aˣ) (L : ℕ) (y : X) (μ : ι)
    (q : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      barycentricBlockLoopC e r L (fieldConj g Z) y μ q =
        g * barycentricBlockLoopC e r L Z y μ q * ↑g⁻¹ :=
  (eventually_barycentricBlockLoopC_fieldConj_uniform (A := A) L μ q _).mono fun _ h ↦
    h X e y g le_rfl

/-- **The analytic block average (0.12) under a constant gauge transformation, uniformly**: for
every bound `C`, for every small radius `r`, on every lattice and for every unit `g` with
`‖g‖ ‖g⁻¹‖ ≤ C`, near the flat field `M(g Z g⁻¹) = g M(Z) g⁻¹` (the loops by
`eventually_barycentricBlockLoopC_fieldConj_uniform`; near `1`, `log (g a g⁻¹) = g (log a) g⁻¹`). -/
theorem eventually_barycentricBlockAverageC_fieldConj_uniform (L : ℕ) (μ : ι) (C : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] [Finite X] (e : ι → X) (y : X)
      (g : Aˣ), ‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ ≤ C → ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      barycentricBlockAverageC e r L (fieldConj g Z) y μ =
        g * barycentricBlockAverageC e r L Z y μ * ↑g⁻¹ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  filter_upwards [(Filter.eventually_all_finset (blockOffsets L)).2 fun q _ ↦
      eventually_barycentricBlockLoopC_fieldConj_uniform (A := A) L μ q C,
    (Filter.eventually_all_finset (blockOffsets L)).2 fun q _ ↦
      eventually_barycentricBlockLoopC_uniform (A := A) L μ q] with r hs hl X _ _ e y g hg
  cases nonempty_fintype X
  have hM (q : ι → ℤ) (hq : q ∈ blockOffsets L) : Tendsto
      (fun Z : LatticeLink X ι → A ↦ barycentricBlockLoopC e r L Z y μ q) (𝓝 0) (𝓝 1) := by
    simpa [(hl q hq X e y).1] using (hl q hq X e y).2.1.continuousAt.tendsto
  filter_upwards [(Filter.eventually_all_finset (blockOffsets L)).2 fun q hq ↦ hs q hq X e y g hg,
    (Filter.eventually_all_finset (blockOffsets L)).2 fun q hq ↦
      (hM q hq).eventually (eventually_localLog_units_conj ℂ A g)] with Z h₁ h₂
  have hS : ∑ q ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
      localLog ℂ A (barycentricBlockLoopC e r L (fieldConj g Z) y μ q) =
        g * (∑ q ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ A (barycentricBlockLoopC e r L Z y μ q)) * ↑g⁻¹ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [h₁ q hq, h₂ q hq, mul_smul_comm, smul_mul_assoc]
  rw [barycentricBlockAverageC, barycentricBlockAverageC, hS, exp_units_conj,
    coe_pathHolonomy_expField_fieldConj]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

omit [Fintype X] in
/-- **The analytic block average (0.12) under a constant gauge transformation**: for every small
radius `r`, near the flat field `M(g Z g⁻¹) = g M(Z) g⁻¹`
(`eventually_barycentricBlockAverageC_fieldConj_uniform`). -/
theorem eventually_barycentricBlockAverageC_fieldConj [Finite X] (g : Aˣ) (L : ℕ) (y : X)
    (μ : ι) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      barycentricBlockAverageC e r L (fieldConj g Z) y μ =
        g * barycentricBlockAverageC e r L Z y μ * ↑g⁻¹ :=
  (eventually_barycentricBlockAverageC_fieldConj_uniform (A := A) L μ _).mono fun _ h ↦
    h X e y g le_rfl

end Average

/-! ### Translations -/

section Translation

variable [AddCommGroup X] (e : ι → X) [Fintype ι] [DecidableEq ι]

/-- **The analytic averaged contour variables are translation covariant**: those of `Z(· + t)`
from `y` are those of `Z` from `y + t` (`pathHolonomy_fieldShift`). -/
theorem contourBarycenterC_fieldShift (r : ℝ) (t : X) (Z : LatticeLink X ι → A) (y : X)
    (n : ι → ℤ) :
    contourBarycenterC e r (fieldShift t Z) y n = contourBarycenterC e r Z (y + t) n := by
  simp only [contourBarycenterC, expField_fieldShift, pathHolonomy_fieldShift]

/-- **The loops of (0.12) are translation covariant**: the loop of `Z(· + t)` from `y` is the
loop of `Z` from `y + t`. -/
theorem barycentricBlockLoopC_fieldShift (r : ℝ) (L : ℕ) (t : X) (Z : LatticeLink X ι → A)
    (y : X) (μ : ι) (n : ι → ℤ) :
    barycentricBlockLoopC e r L (fieldShift t Z) y μ n =
      barycentricBlockLoopC e r L Z (y + t) μ n := by
  simp only [barycentricBlockLoopC, contourBarycenterC_fieldShift, expField_fieldShift,
    pathHolonomy_fieldShift]
  rw [add_right_comm y (∑ ν, n ν • e ν) t, add_right_comm y (L • e μ) t]

/-- **The analytic block average (0.12) is translation covariant**: the average of `Z(· + t)` on
the coarse link from `y` is that of `Z` from `y + t` (the (0.12) analogue of
`blockAverageC_fieldShift`). -/
theorem barycentricBlockAverageC_fieldShift (r : ℝ) (L : ℕ) (t : X) (Z : LatticeLink X ι → A)
    (y : X) (μ : ι) :
    barycentricBlockAverageC e r L (fieldShift t Z) y μ =
      barycentricBlockAverageC e r L Z (y + t) μ := by
  simp only [barycentricBlockAverageC, barycentricBlockLoopC_fieldShift, expField_fieldShift,
    pathHolonomy_fieldShift]

end Translation

/-! ### The constraint (0.12) on the torus -/

section Constraint

variable [Fintype ι] [DecidableEq ι] {L N : ℕ}

variable (L N) in
/-- **The constraint of the block average (0.12)**: `-i log` of the analytic block average with
averaged contour variables on every coarse link of the torus `(ℤ/N)^ι`, read from the centre of
its initial block. -/
noncomputable def barycentricCoarseLogC (r : ℝ) (Z : LatticeLink (ι → ZMod (L * N)) ι → A) :
    LatticeLink (ι → ZMod N) ι → A :=
  fun c ↦ -(I • localLog ℂ A
    (barycentricBlockAverageC (Pi.single · 1) r L Z (torusBlockCenter L N c.site) c.dir))

/-- **The constraint (0.12) at the flat field, uniformly in the volume**: for every small radius
`r`, the same on every torus `(ℤ/LN)^ι`, it vanishes at `0`, is analytic there, and its
derivative along every line is the linearised block average `linearAverageC`. -/
theorem eventually_barycentricCoarseLogC_uniform [NeZero L] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N],
      barycentricCoarseLogC (A := A) (ι := ι) L N r 0 = 0 ∧
      AnalyticAt ℂ (barycentricCoarseLogC (A := A) (ι := ι) L N r) 0 ∧
      ∀ h : LatticeLink (ι → ZMod (L * N)) ι → A,
        HasDerivAt (fun t : ℝ ↦ barycentricCoarseLogC L N r (t • h)) (linearAverageC L N h) 0 := by
  filter_upwards [Filter.eventually_all.2 fun μ : ι ↦ eventually_barycentricBlockAverageC_uniform
    (A := A) L μ] with r hav₀ N _
  have hav (μ : ι) := hav₀ μ (ι → ZMod (L * N)) (Pi.single · 1)
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · funext c
    simp [barycentricCoarseLogC, (hav c.dir _).1, (localLog_spec ℂ A).2.1]
  · refine analyticAt_pi_iff.2 fun c ↦ ?_
    exact ((localLog_spec ℂ A).1.comp_of_eq (hav c.dir _).2.1
      (hav c.dir _).1).fun_const_smul.fun_neg
  · refine hasDerivAt_pi.2 fun c ↦ ?_
    have h₁ := ((localLog_spec ℂ A).2.2.1.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ)
      ((hav c.dir (torusBlockCenter L N c.site)).2.2 h) (by simp [(hav c.dir _).1])
    exact (h₁.fun_const_smul I).fun_neg

/-- **The constraint (0.12) at the flat field**: for every small radius `r` it vanishes at `0`, is
analytic there, and its derivative along every line is the linearised block average
`linearAverageC`, the derivative of the double-contour constraint `coarseLogC`
(`hasDerivAt_coarseLogC_smul_zero`). -/
theorem eventually_barycentricCoarseLogC [NeZero L] [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), barycentricCoarseLogC (A := A) (ι := ι) L N r 0 = 0 ∧
      AnalyticAt ℂ (barycentricCoarseLogC (A := A) (ι := ι) L N r) 0 ∧
      ∀ h : LatticeLink (ι → ZMod (L * N)) ι → A,
        HasDerivAt (fun t : ℝ ↦ barycentricCoarseLogC L N r (t • h)) (linearAverageC L N h) 0 :=
  (eventually_barycentricCoarseLogC_uniform (A := A) (ι := ι) (L := L)).mono fun _ h ↦ h N

/-- **The constraint (0.12) reads the configuration only**: `-i log M(exp (i Z))` depends on `Z`
through `exp (i Z)`. -/
theorem barycentricCoarseLogC_congr {r : ℝ} {Z Z' : LatticeLink (ι → ZMod (L * N)) ι → A}
    (h : expField Z = expField Z') :
    barycentricCoarseLogC L N r Z = barycentricCoarseLogC L N r Z' := by
  funext c
  simp only [barycentricCoarseLogC, barycentricBlockAverageC, barycentricBlockLoopC,
    contourBarycenterC, h]

/-- **The constraint (0.12) in the group variables**: for every small radius `r`, near the flat
field `exp (i (-i log M(exp (i Z))))` is the analytic block average (0.12) itself, so
`barycentricCoarseLogC r Z = b` says `M(exp (i Z)) = exp (i b)` on every coarse link. -/
theorem eventually_exp_barycentricCoarseLogC [NeZero L] [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), ∀ c,
      NormedSpace.exp (I • barycentricCoarseLogC L N r Z c) =
        barycentricBlockAverageC (Pi.single · 1) r L Z (torusBlockCenter L N c.site) c.dir := by
  filter_upwards [Filter.eventually_all.2 fun μ : ι ↦ eventually_barycentricBlockAverageC
    (Pi.single · 1) (A := A) (X := ι → ZMod (L * N)) L μ] with r hav
  refine Filter.eventually_all.2 fun c ↦ ?_
  have hM : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
      barycentricBlockAverageC (Pi.single · 1) r L Z (torusBlockCenter L N c.site) c.dir) (𝓝 0)
        (𝓝 1) := by
    simpa [(hav c.dir _).1] using (hav c.dir (torusBlockCenter L N c.site)).2.1.continuousAt.tendsto
  filter_upwards [hM.eventually (localLog_spec ℂ A).2.2.2.2] with Z hZ
  rw [barycentricCoarseLogC, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg, hZ]

/-- **The constraint (0.12) on Hermitian fields is the argument of the coarse field, uniformly in
the volume**: for all small `r` and `ε`, the same on every torus `(ℤ/LN)^ι`, near the flat field,
`-i log M(U) = arg M(U)` on every coarse link for the carrier's map (0.12), and `M(U)` is within
`2` of `1`. -/
theorem eventually_barycentricCoarseLogC_eq_arg_uniform [NeZero L] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N],
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), ∀ hZ : fieldStar Z = Z, ∀ c,
        barycentricCoarseLogC L N r Z c = (Unitary.argSelfAdjoint
          (torusBarycentricBlockAverageMap r ε L N (unitaryField Z hZ) c) : A) ∧
        ‖(torusBarycentricBlockAverageMap r ε L N (unitaryField Z hZ) c : A) - 1‖ < 2 := by
  have h2 : ∀ᶠ a in 𝓝 (1 : A), ‖a - 1‖ < 2 := by
    have h : Tendsto (fun a : A ↦ ‖a - 1‖) (𝓝 1) (𝓝 0) := by
      simpa using ((continuous_id.sub (continuous_const (y := (1 : A)))).norm.tendsto (1 : A))
    exact h.eventually (gt_mem_nhds two_pos)
  filter_upwards [Filter.eventually_all.2 fun μ : ι ↦
      eventually_barycentricBlockAverageC_eq_barycentricBlockAverage_uniform (A := A) L μ,
    Filter.eventually_all.2 fun μ : ι ↦ eventually_barycentricBlockAverageC_uniform (A := A) L μ]
    with r h₀ hav
  filter_upwards [Filter.eventually_all.2 h₀] with ε h₀ N _
  have hc (c : LatticeLink (ι → ZMod N) ι) :
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), ∀ hZ : fieldStar Z = Z,
        barycentricCoarseLogC L N r Z c = (Unitary.argSelfAdjoint
          (torusBarycentricBlockAverageMap r ε L N (unitaryField Z hZ) c) : A) ∧
        ‖(torusBarycentricBlockAverageMap r ε L N (unitaryField Z hZ) c : A) - 1‖ < 2 := by
    have hav' := hav c.dir (ι → ZMod (L * N)) (Pi.single · 1)
    have hM : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        barycentricBlockAverageC (Pi.single · 1) r L Z (torusBlockCenter L N c.site) c.dir)
          (𝓝 0) (𝓝 1) := by
      simpa [(hav' _).1] using (hav' (torusBlockCenter L N c.site)).2.1.continuousAt.tendsto
    filter_upwards [h₀ c.dir (ι → ZMod (L * N)) (Pi.single · 1) (torusBlockCenter L N c.site),
      hM.eventually (eventually_localLog_coe_unitary A), hM.eventually h2]
      with Z h₀ h₁ h₂ hZ
    refine ⟨?_, ?_⟩
    · rw [barycentricCoarseLogC, h₁ _ (h₀ hZ).symm, smul_smul, I_mul_I, neg_one_smul, neg_neg]
      rfl
    · simp only [torusBarycentricBlockAverageMap]
      rw [← h₀ hZ]
      exact h₂
  filter_upwards [Filter.eventually_all.2 hc] with Z hZ hZ' c
  exact hZ c hZ'

/-- **The constraint (0.12) on Hermitian fields is the argument of the coarse field** of the
carrier's block-averaging map (0.12) (`torusBarycentricBlockAverageMap`): for all small `r` and
`ε`, near the flat field, `-i log M(U) = arg M(U)` on every coarse link, and `M(U)` is within `2`
of `1` (the (0.12) analogue of `eventually_coarseLogC_eq_arg`). -/
theorem eventually_barycentricCoarseLogC_eq_arg [NeZero L] [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), ∀ hZ : fieldStar Z = Z, ∀ c,
        barycentricCoarseLogC L N r Z c = (Unitary.argSelfAdjoint
          (torusBarycentricBlockAverageMap r ε L N (unitaryField Z hZ) c) : A) ∧
        ‖(torusBarycentricBlockAverageMap r ε L N (unitaryField Z hZ) c : A) - 1‖ < 2 :=
  (eventually_barycentricCoarseLogC_eq_arg_uniform (A := A) (ι := ι) (L := L)).mono fun _ h ↦
    h.mono fun _ h ↦ h N

/-- **The constraint (0.12) in the carrier's variables, uniformly in the volume**: for all small
`r` and `ε`, the same on every torus, near the flat field, a Hermitian field `Z` with
`-i log M(exp (i Z)) = b` has block average `M(exp (i Z)) = exp (i b)` under the carrier's
block-averaging map (0.12). -/
theorem eventually_torusBarycentricBlockAverageMap_unitaryField_uniform [NeZero L] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N],
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), ∀ hZ : fieldStar Z = Z,
        ∀ b (hb : fieldStar b = b), barycentricCoarseLogC L N r Z = b →
          torusBarycentricBlockAverageMap r ε L N (unitaryField Z hZ) = unitaryField b hb := by
  filter_upwards [eventually_barycentricCoarseLogC_eq_arg_uniform (A := A) (ι := ι) (L := L)]
    with r hr
  filter_upwards [hr] with ε hε N _
  filter_upwards [hε N] with Z h hZ b hb hZb
  funext c
  obtain ⟨h₁, h₂⟩ := h hZ c
  rw [hZb] at h₁
  rw [← expUnitary_argSelfAdjoint h₂]
  congr 1
  exact Subtype.ext h₁.symm

/-- **The constraint (0.12) in the carrier's variables**: for all small `r` and `ε`, near the flat
field, a Hermitian field `Z` with `-i log M(exp (i Z)) = b` has block average
`M(exp (i Z)) = exp (i b)` under the carrier's block-averaging map (0.12)
(`torusBarycentricBlockAverageMap`; the (0.12) analogue of
`eventually_torusBlockAverageMap_unitaryField`). -/
theorem eventually_torusBarycentricBlockAverageMap_unitaryField [NeZero L] [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), ∀ hZ : fieldStar Z = Z,
        ∀ b (hb : fieldStar b = b), barycentricCoarseLogC L N r Z = b →
          torusBarycentricBlockAverageMap r ε L N (unitaryField Z hZ) = unitaryField b hb :=
  (eventually_torusBarycentricBlockAverageMap_unitaryField_uniform (A := A) (ι := ι)
    (L := L)).mono fun _ h ↦ h.mono fun _ h ↦ h N

/-- **The constraint (0.12) of the adjoint field, uniformly in the volume**: for every small
radius, the same on every torus, near the flat field `-i log M(Z⋆) = (-i log M(Z))⋆` on every
coarse link. -/
theorem eventually_barycentricCoarseLogC_star_uniform [NeZero L] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N],
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
        barycentricCoarseLogC L N r (fun l ↦ star (Z l)) =
          fun c ↦ star (barycentricCoarseLogC L N r Z c) := by
  filter_upwards [Filter.eventually_all.2 fun μ : ι ↦
      eventually_barycentricBlockAverageC_star_uniform (A := A) L μ,
    Filter.eventually_all.2 fun μ : ι ↦ eventually_barycentricBlockAverageC_uniform (A := A) L μ]
    with r hs hav N _
  have hc (c : LatticeLink (ι → ZMod N) ι) :
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
        barycentricCoarseLogC L N r (fun l ↦ star (Z l)) c =
          star (barycentricCoarseLogC L N r Z c) := by
    have hav' := hav c.dir (ι → ZMod (L * N)) (Pi.single · 1)
    have hM : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        barycentricBlockAverageC (Pi.single · 1) r L Z (torusBlockCenter L N c.site) c.dir)
          (𝓝 0) (𝓝 1) := by
      simpa [(hav' _).1] using (hav' (torusBlockCenter L N c.site)).2.1.continuousAt.tendsto
    have hMinv : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ Ring.inverse
        (barycentricBlockAverageC (Pi.single · 1) r L Z (torusBlockCenter L N c.site) c.dir))
          (𝓝 0) (𝓝 1) := by
      simpa [Function.comp_def] using (NormedRing.inverse_continuousAt (1 : Aˣ)).tendsto.comp hM
    filter_upwards [hs c.dir (ι → ZMod (L * N)) (Pi.single · 1) (torusBlockCenter L N c.site),
      hMinv.eventually (eventually_localLog_star ℂ A),
      hM.eventually (eventually_localLog_inv ℂ A), hM.eventually (Units.isOpen.mem_nhds isUnit_one)]
      with Z h₁ h₂ h₃ h₄
    obtain ⟨u, hu⟩ := h₄
    have hinv : Ring.inverse (barycentricBlockAverageC (Pi.single · 1) r L Z
        (torusBlockCenter L N c.site) c.dir) = ((u⁻¹ : Aˣ) : A) := by
      rw [← hu, Ring.inverse_unit]
    simp only [barycentricCoarseLogC]
    rw [h₁, h₂, hinv, h₃ u hu]
    simp only [star_neg, star_smul, Complex.star_def, conj_I, smul_neg, neg_smul, neg_neg]
  filter_upwards [Filter.eventually_all.2 hc] with Z hZ
  funext c
  exact hZ c

/-- **The constraint (0.12) of the adjoint field** near the flat field, for every small radius:
`-i log M(Z⋆) = (-i log M(Z))⋆` on every coarse link (the (0.12) analogue of
`eventually_coarseLogC_star`; `eventually_barycentricBlockAverageC_star`). -/
theorem eventually_barycentricCoarseLogC_star [NeZero L] [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      barycentricCoarseLogC L N r (fun l ↦ star (Z l)) =
        fun c ↦ star (barycentricCoarseLogC L N r Z c) :=
  (eventually_barycentricCoarseLogC_star_uniform (A := A) (ι := ι) (L := L)).mono fun _ h ↦ h N

/-- **Covariance of the constraint (0.12) under constant gauge transformations, uniformly**: for
every bound `C`, for every small radius, the same on every torus and for every unit `g` with
`‖g‖ ‖g⁻¹‖ ≤ C`, near the flat field `-i log M(g U g⁻¹) = g (-i log M(U)) g⁻¹`. -/
theorem eventually_barycentricCoarseLogC_fieldConj_uniform [NeZero L] (C : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N] (g : Aˣ), ‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ ≤ C →
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
        barycentricCoarseLogC L N r (fieldConj g Z) =
          fieldConj g (barycentricCoarseLogC L N r Z) := by
  filter_upwards [Filter.eventually_all.2 fun μ : ι ↦
      eventually_barycentricBlockAverageC_fieldConj_uniform (A := A) L μ C,
    Filter.eventually_all.2 fun μ : ι ↦ eventually_barycentricBlockAverageC_uniform (A := A) L μ]
    with r h₀ hav N _ g hg
  have hc (c : LatticeLink (ι → ZMod N) ι) :
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
        barycentricCoarseLogC L N r (fieldConj g Z) c =
          fieldConj g (barycentricCoarseLogC L N r Z) c := by
    have hav' := hav c.dir (ι → ZMod (L * N)) (Pi.single · 1)
    have hM : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        barycentricBlockAverageC (Pi.single · 1) r L Z (torusBlockCenter L N c.site) c.dir)
          (𝓝 0) (𝓝 1) := by
      simpa [(hav' _).1] using (hav' (torusBlockCenter L N c.site)).2.1.continuousAt.tendsto
    filter_upwards [h₀ c.dir (ι → ZMod (L * N)) (Pi.single · 1) (torusBlockCenter L N c.site) g hg,
      hM.eventually (eventually_localLog_units_conj ℂ A g)] with Z h₀ h₁
    simp only [barycentricCoarseLogC, fieldConj_apply]
    rw [h₀, h₁]
    simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
  filter_upwards [Filter.eventually_all.2 hc] with Z hZ
  funext c
  exact hZ c

/-- **Covariance of the constraint (0.12)** under constant gauge transformations near the flat
field, for every small radius (depending on `g` through `‖g‖ ‖g⁻¹‖`):
`-i log M(g U g⁻¹) = g (-i log M(U)) g⁻¹` (the (0.12) analogue of
`eventually_coarseLogC_fieldConj`; `eventually_barycentricCoarseLogC_fieldConj_uniform`). -/
theorem eventually_barycentricCoarseLogC_fieldConj [NeZero L] [NeZero N] (g : Aˣ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      barycentricCoarseLogC L N r (fieldConj g Z) =
        fieldConj g (barycentricCoarseLogC L N r Z) :=
  (eventually_barycentricCoarseLogC_fieldConj_uniform (A := A) (ι := ι) (L := L) _).mono
    fun _ h ↦ h N g le_rfl

/-- **Covariance of the constraint (0.12) under the constant unitary gauge transformations, one
radius for all**: for every small radius `r`, the same on every torus and for every unitary `u`,
near the flat field `-i log M(u U u⋆) = u (-i log M(U)) u⋆` (`‖u‖ ‖u⋆‖ ≤ 1`;
`eventually_barycentricCoarseLogC_fieldConj_uniform`). -/
theorem eventually_barycentricCoarseLogC_unitary_fieldConj [NeZero L] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N] (u : unitary A),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
        barycentricCoarseLogC L N r (fieldConj (Unitary.toUnits u) Z) =
          fieldConj (Unitary.toUnits u) (barycentricCoarseLogC L N r Z) := by
  filter_upwards [eventually_barycentricCoarseLogC_fieldConj_uniform (A := A) (ι := ι) (L := L) 1]
    with r h N _ u
  refine h N _ ?_
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim ((Unitary.toUnits u : Aˣ) : A) 0, norm_zero, zero_mul]
    exact zero_le_one
  · simp only [Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply,
      CStarRing.norm_coe_unitary, one_mul, le_refl]

/-- **The constraint (0.12) is translation covariant** for every radius `r`:
`-i log M(exp (i Z(· + L s))) = (-i log M(exp (i Z)))(· + s)` (the (0.12) analogue of
`coarseLogC_fieldShift`; `barycentricBlockAverageC_fieldShift`,
`torusBlockCenter_add_fineShift`). -/
theorem barycentricCoarseLogC_fieldShift [NeZero N] (r : ℝ)
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (s : ι → ZMod N) :
    barycentricCoarseLogC L N r (fieldShift (fineShift L N s) Z) =
      fieldShift s (barycentricCoarseLogC L N r Z) := by
  funext c
  simp only [barycentricCoarseLogC, fieldShift_apply, barycentricBlockAverageC_fieldShift,
    torusBlockCenter_add_fineShift]

end Constraint

/-! ### `SU(n)`: the constraint (0.12) of a traceless field -/

section SpecialUnitary

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

section Average

variable [AddCommGroup X] (e : ι → X) [Fintype ι] [DecidableEq ι] [Finite X]

/-- **(0.9) for the analytic averaged contour variables**: for every small radius `r`, near the
flat field the averaged contour variable of a traceless field has determinant `1`. Its transports
have determinant `1` (`det_pathHolonomy_expField`), near the constant family `1` they have a
barycenter within `r` (`NormedSpace.exists_isExpBarycenter`), and a barycenter within a small
radius of matrices of determinant `1` has determinant `1`
(`Matrix.eventually_isExpBarycenter_det_eq_one`). The thresholds in `r` are the same on every
lattice `X`. -/
theorem eventually_det_contourBarycenterC_uniform (q : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] [Finite X] (e : ι → X) (y : X),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink X ι) → (contourBarycenterC e r Z y q).det = 1 := by
  filter_upwards [Matrix.eventually_isExpBarycenter_det_eq_one (n := n) (ι := contourFamily q),
    self_mem_nhdsWithin] with r hdet hr X _ _ e y
  obtain ⟨δ, hδ, hex⟩ := exists_isExpBarycenter ℂ (A := Matrix n n ℂ) (ι := contourFamily q) hr
  filter_upwards [(Filter.eventually_all_finset (contourFamily q)).2 fun Γ _ ↦
    (tendsto_pathHolonomy_expField_zero e y Γ).eventually
      (Metric.ball_mem_nhds (1 : Matrix n n ℂ) hδ)] with Z hZ htr
  have hb := isExpBarycenter_expBarycenter ((hex (fun Γ : contourFamily q ↦
    ((pathHolonomy e (expField Z) y Γ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) 1 fun Γ ↦ by
      simpa [dist_eq_norm] using hZ Γ Γ.2).imp fun _ h ↦ h.2)
  exact hdet _ _ (fun Γ ↦ det_pathHolonomy_expField e htr y Γ) hb

/-- **(0.9) for the analytic averaged contour variables**: for every small radius `r`, near the
flat field the averaged contour variable of a traceless field has determinant `1`. Its transports
have determinant `1` (`det_pathHolonomy_expField`), near the constant family `1` they have a
barycenter within `r` (`NormedSpace.exists_isExpBarycenter`), and a barycenter within a small
radius of matrices of determinant `1` has determinant `1`
(`Matrix.eventually_isExpBarycenter_det_eq_one`). -/
theorem eventually_det_contourBarycenterC (y : X) (q : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink X ι) → (contourBarycenterC e r Z y q).det = 1 :=
  (eventually_det_contourBarycenterC_uniform (n := n) q).mono fun _ h ↦ h X e y

/-- **The loops of (0.12) of a traceless field have determinant `1`** near the flat field, for
every small radius. The thresholds in `r` are the same on every lattice `X`. -/
theorem eventually_det_barycentricBlockLoopC_uniform (L : ℕ) (μ : ι) (q : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] [Finite X] (e : ι → X) (y : X),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink X ι) → (barycentricBlockLoopC e r L Z y μ q).det = 1 := by
  filter_upwards [eventually_det_contourBarycenterC_uniform (n := n) q] with r h X _ _ e y
  filter_upwards [h X e y, h X e (y + L • e μ)] with Z h₁ h₂ htr
  have hinv (u : (Matrix n n ℂ)ˣ) (hu : (u : Matrix n n ℂ).det = 1) :
      ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
    have h := congrArg Matrix.det u.inv_mul
    rwa [Matrix.det_mul, hu, mul_one, Matrix.det_one] at h
  rw [barycentricBlockLoopC, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, h₁ htr,
    det_pathHolonomy_expField e htr, ← Matrix.nonsing_inv_eq_ringInverse, Matrix.det_nonsing_inv,
    h₂ htr, hinv _ (det_pathHolonomy_expField e htr _ _)]
  simp

/-- **The loops of (0.12) of a traceless field have determinant `1`** near the flat field, for
every small radius. -/
theorem eventually_det_barycentricBlockLoopC (L : ℕ) (y : X) (μ : ι) (q : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink X ι) → (barycentricBlockLoopC e r L Z y μ q).det = 1 :=
  (eventually_det_barycentricBlockLoopC_uniform (n := n) L μ q).mono fun _ h ↦ h X e y

/-- **The analytic generator of (0.12) of a traceless field is traceless** near the flat field,
for every small radius: each loop has determinant `1` near `1`, so its local logarithm is
traceless (`eventually_trace_localLog_eq_zero`). The thresholds in `r` are the same on every lattice
`X`. -/
theorem eventually_trace_sum_localLog_barycentricBlockLoopC_uniform (L : ℕ) (μ : ι) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] [Finite X] (e : ι → X) (y : X),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink X ι) →
        (∑ q ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ (Matrix n n ℂ) (barycentricBlockLoopC e r L Z y μ q)).trace = 0 := by
  filter_upwards [(Filter.eventually_all_finset (blockOffsets L)).2 fun q _ ↦
      eventually_barycentricBlockLoopC_uniform (A := Matrix n n ℂ) L μ q,
    (Filter.eventually_all_finset (blockOffsets L)).2 fun q _ ↦
      eventually_det_barycentricBlockLoopC_uniform (n := n) L μ q] with r hl hdet X _ _ e y
  cases nonempty_fintype X
  have hM (q : ι → ℤ) (hq : q ∈ blockOffsets L) : Tendsto
      (fun Z : LatticeLink X ι → Matrix n n ℂ ↦ barycentricBlockLoopC e r L Z y μ q) (𝓝 0)
        (𝓝 1) := by
    simpa [(hl q hq X e y).1] using (hl q hq X e y).2.1.continuousAt.tendsto
  filter_upwards [(Filter.eventually_all_finset (blockOffsets L)).2 fun q hq ↦
      (hM q hq).eventually eventually_trace_localLog_eq_zero,
    (Filter.eventually_all_finset (blockOffsets L)).2 fun q hq ↦ hdet q hq X e y]
    with Z h₁ h₂ htr
  rw [Matrix.trace_sum]
  exact Finset.sum_eq_zero fun q hq ↦ by
    rw [Matrix.trace_smul, h₁ q hq (h₂ q hq htr), smul_zero]

/-- **The analytic generator of (0.12) of a traceless field is traceless** near the flat field,
for every small radius: each loop has determinant `1` near `1`, so its local logarithm is
traceless (`eventually_trace_localLog_eq_zero`). -/
theorem eventually_trace_sum_localLog_barycentricBlockLoopC (L : ℕ) (y : X) (μ : ι) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink X ι) →
        (∑ q ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ (Matrix n n ℂ) (barycentricBlockLoopC e r L Z y μ q)).trace = 0 :=
  (eventually_trace_sum_localLog_barycentricBlockLoopC_uniform (n := n) L μ).mono fun _ h ↦
    h X e y

end Average

variable [Fintype ι] [DecidableEq ι] {L N : ℕ}

/-- **Near the flat field the constraint (0.12) maps traceless fields to traceless fields,
uniformly in the volume**: for every small radius, the same on every torus. -/
theorem eventually_barycentricCoarseLogC_mem_tracelessFields_uniform [NeZero L] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N],
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
          barycentricCoarseLogC L N r Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι) := by
  filter_upwards [Filter.eventually_all.2 fun μ : ι ↦
      eventually_trace_sum_localLog_barycentricBlockLoopC_uniform (n := n) L μ,
    Filter.eventually_all.2 fun μ : ι ↦
      eventually_barycentricBlockAverageC_uniform (A := Matrix n n ℂ) L μ] with r htr hav N _
  have hc (c : LatticeLink (ι → ZMod N) ι) :
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
          (barycentricCoarseLogC L N r Z c).trace = 0 := by
    have hav' := hav c.dir (ι → ZMod (L * N)) (Pi.single · 1)
    have hM : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
        barycentricBlockAverageC (Pi.single · 1) r L Z (torusBlockCenter L N c.site) c.dir)
          (𝓝 0) (𝓝 1) := by
      simpa [(hav' _).1] using (hav' (torusBlockCenter L N c.site)).2.1.continuousAt.tendsto
    filter_upwards [htr c.dir (ι → ZMod (L * N)) (Pi.single · 1) (torusBlockCenter L N c.site),
      hM.eventually eventually_trace_localLog_eq_zero] with Z h₁ h₂ hZ
    have hdet : (barycentricBlockAverageC (Pi.single · 1) r L Z (torusBlockCenter L N c.site)
        c.dir).det = 1 := by
      rw [barycentricBlockAverageC, Matrix.det_mul, Matrix.det_exp, h₁ hZ,
        det_pathHolonomy_expField _ hZ, NormedSpace.exp_zero, one_mul]
    rw [barycentricCoarseLogC, Matrix.trace_neg, Matrix.trace_smul, h₂ hdet, smul_zero,
      neg_zero]
  filter_upwards [Filter.eventually_all.2 hc] with Z hZ htr c
  exact hZ c htr

/-- **Near the flat field the constraint (0.12) maps traceless fields to traceless fields**, for
every small radius: `M(exp (i Z))` has determinant `exp (tr ∑ₓ L^{-d} log loopₓ) = 1`, so its
logarithm is traceless (the (0.12) analogue of `eventually_coarseLogC_mem_tracelessFields`). -/
theorem eventually_barycentricCoarseLogC_mem_tracelessFields [NeZero L] [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        barycentricCoarseLogC L N r Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι) :=
  (eventually_barycentricCoarseLogC_mem_tracelessFields_uniform (n := n) (ι := ι)
    (L := L)).mono fun _ h ↦ h N

/-- **The generator of (0.12) of a traceless Hermitian field is traceless, uniformly in the
volume**: for all small `r` and `ε`, the same on every torus, near the flat field. -/
theorem eventually_trace_barycentricBlockAverageGenerator_unitaryField_uniform [NeZero L] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N],
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        Z ∈ tracelessFields n _ → ∀ hZ : fieldStar Z = Z, ∀ c : LatticeLink (ι → ZMod N) ι,
          (barycentricBlockAverageGenerator r ε (Pi.single · 1) L (unitaryField Z hZ)
            (torusBlockCenter L N c.site) c.dir).trace = 0 := by
  filter_upwards [Filter.eventually_all.2 fun μ : ι ↦
      eventually_sum_localLog_barycentricBlockLoopC_uniform (A := Matrix n n ℂ) L μ,
    Filter.eventually_all.2 fun μ : ι ↦
      eventually_trace_sum_localLog_barycentricBlockLoopC_uniform (n := n) L μ] with r hs htr
  filter_upwards [Filter.eventually_all.2 hs] with ε hs N _
  have hc (c : LatticeLink (ι → ZMod N) ι) :
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        Z ∈ tracelessFields n _ → ∀ hZ : fieldStar Z = Z,
          (barycentricBlockAverageGenerator r ε (Pi.single · 1) L (unitaryField Z hZ)
            (torusBlockCenter L N c.site) c.dir).trace = 0 := by
    filter_upwards [hs c.dir (ι → ZMod (L * N)) (Pi.single · 1) (torusBlockCenter L N c.site),
      htr c.dir (ι → ZMod (L * N)) (Pi.single · 1) (torusBlockCenter L N c.site)]
      with Z hs htr hZt hZ
    have h := htr hZt
    rw [hs hZ, Matrix.trace_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left I_ne_zero
  filter_upwards [Filter.eventually_all.2 hc] with Z hZ hZt hZ' c
  exact hZ c hZt hZ'

/-- **The generator of (0.12) of a traceless Hermitian field is traceless** near the flat field,
for all small `r` and `ε`: `i` times it is the analytic generator
(`eventually_sum_localLog_barycentricBlockLoopC`), traceless
(`eventually_trace_sum_localLog_barycentricBlockLoopC`). -/
theorem eventually_trace_barycentricBlockAverageGenerator_unitaryField [NeZero L] [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        Z ∈ tracelessFields n _ → ∀ hZ : fieldStar Z = Z, ∀ c : LatticeLink (ι → ZMod N) ι,
          (barycentricBlockAverageGenerator r ε (Pi.single · 1) L (unitaryField Z hZ)
            (torusBlockCenter L N c.site) c.dir).trace = 0 :=
  (eventually_trace_barycentricBlockAverageGenerator_unitaryField_uniform (n := n) (ι := ι)
    (L := L)).mono fun _ h ↦ h.mono fun _ h ↦ h N

/-- **The block average (0.12) in `SU(n)`, uniformly in the volume**: for all small `r` and `ε`,
the same on every torus, near the flat field, for a traceless Hermitian field `Z` with
`-i log M(exp (i Z)) = b`, the carrier's block-averaging map (0.12) for special unitary fields
sends `exp (i Z)` to `exp (i b)`. -/
theorem eventually_torusSpecialUnitaryBarycentricBlockAverageMap_specialUnitaryField_uniform
    [NeZero L] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N],
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
            barycentricCoarseLogC L N r Z = b →
              torusSpecialUnitaryBarycentricBlockAverageMap r ε L N
                (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr := by
  filter_upwards [eventually_torusBarycentricBlockAverageMap_unitaryField_uniform
      (A := Matrix n n ℂ) (ι := ι) (L := L),
    eventually_trace_barycentricBlockAverageGenerator_unitaryField_uniform (n := n) (ι := ι)
      (L := L)] with r hM hgen
  filter_upwards [hM, hgen] with ε hM hgen N _
  filter_upwards [hM N, hgen N] with Z hM hgen hZ htr b hb hbtr hZb
  funext c
  apply Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective
  rw [toUnitary_torusSpecialUnitaryBarycentricBlockAverageMap_of_trace_eq_zero _ _ _ c
    (by rw [coe_torusSpecialUnitaryBarycentricBlockGenerator, toUnitaryField_specialUnitaryField]
        exact hgen htr hZ c),
    toUnitaryField_specialUnitaryField, hM hZ b hb hZb, toUnitary_specialUnitaryField]

/-- **The block average (0.12) in `SU(n)`**: for all small `r` and `ε`, near the flat field, for a
traceless Hermitian field `Z` with `-i log M(exp (i Z)) = b`, the carrier's block-averaging map
(0.12) for special unitary fields (`torusSpecialUnitaryBarycentricBlockAverageMap`) sends
`exp (i Z)` to `exp (i b)`: its generator is traceless, so no traceless projection occurs (the
(0.12) analogue of `eventually_torusSpecialUnitaryBlockAverageMap_specialUnitaryField`). -/
theorem eventually_torusSpecialUnitaryBarycentricBlockAverageMap_specialUnitaryField [NeZero L]
    [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
            barycentricCoarseLogC L N r Z = b →
              torusSpecialUnitaryBarycentricBlockAverageMap r ε L N
                (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr :=
  (eventually_torusSpecialUnitaryBarycentricBlockAverageMap_specialUnitaryField_uniform (n := n)
    (ι := ι) (L := L)).mono fun _ h ↦ h.mono fun _ h ↦ h N

end SpecialUnitary

/-! ### The background-field chart of the constraint (0.12) -/

section Chart

open scoped ComplexOrder

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

/-- **The background field of the constraint (0.12) is a chart of the constrained critical
points** for every small radius `r` (the instance `G = barycentricCoarseLogC r` of
`isBackgroundFieldChart_backgroundField`; its hypotheses on `G` are
`eventually_barycentricCoarseLogC`): for a faithful positive trace on a finite-dimensional
C⋆-algebra and an ordering of all the directions, `ψ = backgroundField A L N o τ G` satisfies
`G (Z b) = b` and is critical with multiplier near `0`, uniquely near `(0, 0, 0)`. One averaging
step on the torus, volume-dependent neighbourhoods: NOT the source statement of [CA] I:L828–842
or CMP 102. -/
theorem eventually_isBackgroundFieldChart_backgroundField_barycentric [FiniteDimensional ℂ A]
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (a * star a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsBackgroundFieldChart A L N o τ
      (backgroundField A L N o τ (barycentricCoarseLogC L N r)) (barycentricCoarseLogC L N r) := by
  filter_upwards [eventually_barycentricCoarseLogC (A := A) (ι := ι) (L := L) (N := N)] with r hr
  exact isBackgroundFieldChart_backgroundField ho ho' τ hτ hpos hfaith hr

/-- **Real data at the constraint (0.12)**: for every small radius `r` and every small `ε`, for
Hermitian coarse data `b` near `0` the background field `Z b` of the constraint (0.12) is
Hermitian, the multiplier is real, and the unitary field `exp (i Z b)` has block average
`exp (i b)` under the carrier's block-averaging map (0.12) (`torusBarycentricBlockAverageMap`);
the (0.12) analogue of the real-data clause of `exists_backgroundField`. -/
theorem eventually_backgroundField_barycentric_unitaryField [FiniteDimensional ℂ A]
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (a * star a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ b in 𝓝 0, ∀ hb : fieldStar b = b,
      ∃ hZ : fieldStar ((backgroundField A L N o τ (barycentricCoarseLogC L N r) b).1 :
          LatticeLink (ι → ZMod (L * N)) ι → A) =
            (backgroundField A L N o τ (barycentricCoarseLogC L N r) b).1,
        conjDual (backgroundField A L N o τ (barycentricCoarseLogC L N r) b).2 =
            (backgroundField A L N o τ (barycentricCoarseLogC L N r) b).2 ∧
          torusBarycentricBlockAverageMap r ε L N (unitaryField _ hZ) = unitaryField b hb := by
  filter_upwards [eventually_isBackgroundFieldChart_backgroundField_barycentric (L := L)
      (N := N) ho ho' τ hτ hpos hfaith,
    eventually_barycentricCoarseLogC (A := A) (ι := ι) (L := L) (N := N),
    eventually_barycentricCoarseLogC_star (A := A) (ι := ι) (L := L) (N := N),
    eventually_torusBarycentricBlockAverageMap_unitaryField (A := A) (ι := ι) (L := L) (N := N)]
    with r hψ hr hs hM
  filter_upwards [hM] with ε hMε
  have hZ0 : Tendsto (fun b ↦ ((backgroundField A L N o τ (barycentricCoarseLogC L N r) b).1 :
      LatticeLink (ι → ZMod (L * N)) ι → A)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_subtype_val.tendsto _).comp hψ.tendsto_fst
  filter_upwards [hψ.eventually_axialStar (map_star_of_forall_mul_star_nonneg τ hpos) hr.2.1 hs,
    hψ.2.2.1, hZ0.eventually hMε] with b hherm hb hMb hbs
  obtain ⟨h₁, h₂⟩ := hherm hbs
  have hZ : fieldStar ((backgroundField A L N o τ (barycentricCoarseLogC L N r) b).1 :
      LatticeLink (ι → ZMod (L * N)) ι → A) =
        (backgroundField A L N o τ (barycentricCoarseLogC L N r) b).1 :=
    congrArg Subtype.val h₁
  exact ⟨hZ, h₂, hMb hZ b hbs hb.1⟩

/-- **Covariance of the background field of the constraint (0.12)** under a constant gauge
transformation `g`: for every small radius (depending on `g`) and coarse data `b` near `0`,
`Z (g b g⁻¹) = g (Z b) g⁻¹` and `λ (g b g⁻¹) = λ b ∘ (g⁻¹ · g)` (`IsBackgroundFieldChart.
eventually_axialConj` at `eventually_barycentricCoarseLogC_fieldConj`). -/
theorem eventually_backgroundField_barycentric_fieldConj [FiniteDimensional ℂ A]
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (a * star a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    (g : Aˣ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ b in 𝓝 0,
      backgroundField A L N o τ (barycentricCoarseLogC L N r) (fieldConj g b) =
        (axialConj o g (backgroundField A L N o τ (barycentricCoarseLogC L N r) b).1,
          (backgroundField A L N o τ (barycentricCoarseLogC L N r) b).2 ∘L fieldConj g⁻¹) := by
  filter_upwards [eventually_isBackgroundFieldChart_backgroundField_barycentric (L := L)
      (N := N) ho ho' τ hτ hpos hfaith,
    eventually_barycentricCoarseLogC (A := A) (ι := ι) (L := L) (N := N),
    eventually_barycentricCoarseLogC_fieldConj (A := A) (ι := ι) (L := L) (N := N) g]
    with r hψ hr hc
  exact hψ.eventually_axialConj hτ g hr.2.1 hc

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The `SU(n)` background field of the constraint (0.12) is a chart** of the constrained
critical points of the `SU(n)` problem for every small radius `r` (the instance
`G = barycentricCoarseLogC r` of
`isSpecialUnitaryBackgroundFieldChart_specialUnitaryBackgroundField`; its hypotheses on `G` are
`eventually_barycentricCoarseLogC`). One averaging step on the torus, volume-dependent
neighbourhoods: NOT the source statement of [CA] I:L828–842 or CMP 102. -/
theorem eventually_isSpecialUnitaryBackgroundFieldChart_barycentric (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsSpecialUnitaryBackgroundFieldChart n L N o
      (specialUnitaryBackgroundField n L N o (barycentricCoarseLogC L N r))
        (barycentricCoarseLogC L N r) := by
  filter_upwards [eventually_barycentricCoarseLogC (A := Matrix n n ℂ) (ι := ι) (L := L) (N := N)]
    with r hr
  exact isSpecialUnitaryBackgroundFieldChart_specialUnitaryBackgroundField ho ho' hr

/-- **The `SU(n)` background field of the constraint (0.12) on real data**: for every small radius
`r` and every small `ε`, for Hermitian traceless coarse data `b` near `0` the background field
`Z b` satisfies `G (Z b) = b` (no traceless projection), is Hermitian with real multiplier, and
the special unitary field `exp (i Z b)` has block average `exp (i b)` under the carrier's special
unitary map (0.12) (`torusSpecialUnitaryBarycentricBlockAverageMap`); the (0.12) analogue of the
real-data clauses of `exists_backgroundField_specialUnitary`. -/
theorem eventually_specialUnitaryBackgroundField_barycentric_specialUnitaryField (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᶠ (b : tracelessFields n (LatticeLink (ι → ZMod N) ι)) in 𝓝 0,
        ∀ hb : fieldStar (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = b,
        ∃ hZ : fieldStar ((specialUnitaryBackgroundField n L N o (barycentricCoarseLogC L N r)
            b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
              (specialUnitaryBackgroundField n L N o (barycentricCoarseLogC L N r) b).1,
          barycentricCoarseLogC L N r
              ((specialUnitaryBackgroundField n L N o (barycentricCoarseLogC L N r) b).1 :
                LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
            (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) ∧
            tracelessConjDual n _
                (specialUnitaryBackgroundField n L N o (barycentricCoarseLogC L N r) b).2 =
              (specialUnitaryBackgroundField n L N o (barycentricCoarseLogC L N r) b).2 ∧
            torusSpecialUnitaryBarycentricBlockAverageMap r ε L N (specialUnitaryField _ hZ
              (coe_mem_tracelessFields o
                (specialUnitaryBackgroundField n L N o (barycentricCoarseLogC L N r) b).1)) =
              specialUnitaryField _ hb b.2 := by
  filter_upwards [eventually_isSpecialUnitaryBackgroundFieldChart_barycentric (n := n) (L := L)
      (N := N) ho ho', eventually_barycentricCoarseLogC (A := Matrix n n ℂ) (ι := ι) (L := L)
      (N := N), eventually_barycentricCoarseLogC_star (A := Matrix n n ℂ) (ι := ι) (L := L)
      (N := N), eventually_barycentricCoarseLogC_mem_tracelessFields (n := n) (ι := ι) (L := L)
      (N := N), eventually_torusSpecialUnitaryBarycentricBlockAverageMap_specialUnitaryField
      (n := n) (ι := ι) (L := L) (N := N)] with r hψ hr hs ht hM
  filter_upwards [hM] with ε hMε
  filter_upwards [hψ.eventually_tracelessAxialStar hr.2.1 hs, hψ.eventually_coarseLogC_eq ht,
    hψ.tendsto_coe_fst.eventually hMε] with b hherm hlog hMb hbs
  obtain ⟨h₁, h₂⟩ := hherm (Subtype.ext hbs)
  have hZ : fieldStar ((specialUnitaryBackgroundField n L N o (barycentricCoarseLogC L N r)
      b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
        (specialUnitaryBackgroundField n L N o (barycentricCoarseLogC L N r) b).1 :=
    congrArg Subtype.val h₁
  exact ⟨hZ, hlog, h₂, hMb hZ _ b hbs b.2 hlog⟩

/-- **Near the flat field `exp (i Z)` lies in every small-field set** `S_c` at a positive
threshold (`doubleBlockSmallSet`, [CA] I:L815–817): `S_c` is open (`isOpen_doubleBlockSmallSet`)
and contains the flat field, and `Z ↦ exp (i Z)` is continuous. -/
theorem eventually_specialUnitaryField_mem_doubleBlockSmallSet {ω : ℝ} (hω : 0 < ω) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (c : LatticeLink (ι → ZMod N) ι),
        specialUnitaryField Z hZ htr ∈ doubleBlockSmallSet n L N ω c := by
  have hind : Topology.IsInducing (Pi.map fun (_ : LatticeLink (ι → ZMod (L * N)) ι)
      (u : Matrix.specialUnitaryGroup n ℂ) ↦ (u : Matrix n n ℂ)) :=
    Topology.IsInducing.piMap fun _ ↦ Topology.IsInducing.subtypeVal
  have hE : Continuous fun Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
      fun l ↦ NormedSpace.exp (I • Z l) :=
    continuous_pi fun l ↦ (continuous_exp_cstar (A := Matrix n n ℂ)).comp
      ((continuous_apply l).const_smul I)
  have hc (c : LatticeLink (ι → ZMod N) ι) :
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
          specialUnitaryField Z hZ htr ∈ doubleBlockSmallSet n L N ω c := by
    obtain ⟨V, hVo, hV⟩ := hind.isOpen_iff.1 (isOpen_doubleBlockSmallSet (n := n) ω c)
    have h1 : (fun l ↦ NormedSpace.exp (I • (0 : LatticeLink (ι → ZMod (L * N)) ι →
        Matrix n n ℂ) l)) ∈ V := by
      have h1S : (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) ∈
          doubleBlockSmallSet n L N ω c := fun p _ ↦ by
        simp [plaquetteHolonomy, squareHolonomy, hω]
      rw [← hV, Set.mem_preimage] at h1S
      convert h1S using 1
      funext l
      simp [Pi.map]
    filter_upwards [hE.continuousAt.preimage_mem_nhds (hVo.mem_nhds h1)] with Z hZ hZs htr
    rw [← hV]
    exact hZ
  filter_upwards [Filter.eventually_all.2 hc] with Z hZ hZs htr c
  exact hZ c hZs htr

/-- **The `SU(n)` background field of the constraint (0.12) at [CA]'s averaging map**: for every
positive threshold `ω`, every small radius `r` and every small `ε`, for Hermitian traceless
coarse data `b` near `0` the special unitary field `exp (i Z b)` lies in every small-field set
`S_c` and its extended block average ([CA] I:L828–842,
`torusSpecialUnitaryExtendedBlockAverageMap`) is `exp (i b)`. -/
theorem eventually_specialUnitaryBackgroundField_barycentric_extendedBlockAverageMap
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ω : ℝ} (hω : 0 < ω) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᶠ (b : tracelessFields n (LatticeLink (ι → ZMod N) ι)) in 𝓝 0,
        ∀ hb : fieldStar (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = b,
        ∃ hZ : fieldStar ((specialUnitaryBackgroundField n L N o (barycentricCoarseLogC L N r)
            b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
              (specialUnitaryBackgroundField n L N o (barycentricCoarseLogC L N r) b).1,
          torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N (specialUnitaryField _ hZ
              (coe_mem_tracelessFields o
                (specialUnitaryBackgroundField n L N o (barycentricCoarseLogC L N r) b).1)) =
            specialUnitaryField _ hb b.2 := by
  filter_upwards [eventually_specialUnitaryBackgroundField_barycentric_specialUnitaryField
      (n := n) (L := L) (N := N) ho ho', eventually_isSpecialUnitaryBackgroundFieldChart_barycentric
      (n := n) (L := L) (N := N) ho ho'] with r hr hψ
  filter_upwards [hr] with ε hε
  filter_upwards [hε, hψ.tendsto_coe_fst.eventually
    (eventually_specialUnitaryField_mem_doubleBlockSmallSet (n := n) (L := L) (N := N) hω)]
    with b hb hS hbs
  obtain ⟨hZ, -, -, hM⟩ := hb hbs
  refine ⟨hZ, funext fun c ↦ ?_⟩
  rw [torusSpecialUnitaryExtendedBlockAverageMap_of_mem (hS hZ _ c)]
  exact congrFun hM c

end Chart

end LatticeGauge
