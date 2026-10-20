/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Renormalization
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter

/-!
# The averaged contour variables and gauge fixing with them

**Averaged contour variables** (T. Bałaban, CMP 109 (1987), (0.11)). For a site `y` and an offset
`n`, the contour family `contourFamily n` consists of the axial contours from `y` to
`x = y + ∑ n μ e μ`, one for each ordering of the directions. The averaged contour variable
`𝐔(y, x)` (`contourBarycenter r ε e U y n`) is the exponential barycenter within `r` of the
transports `U(Γ)`, `Γ ∈ contourFamily n`, when they are within `ε` of each other
(`NormedSpace.unitaryExpBarycenter`), and the transport along the axial contour in the order of
`Finset.univ.toList` otherwise; it is invariant under permutations of the contours, since the
barycenter is.

For all small `r` and `ε`, uniformly over the offsets in a finite set:
* `eventually_contourBarycenter_gaugeTransform`: gauge covariance,
  `𝐔(y, x)(u • U) = u(y) 𝐔(y, x)(U) u(x)⁻¹`, from the two-sided covariance (0.6) of the
  barycenter; the default is covariant too, so this holds for every field;
* `eventually_measurable_contourBarycenter`: `𝐔(y, x)` is a measurable function of the field.

**Gauge fixing with averaged contour variables** (CMP 109 (0.15)–(0.16)).
`eventually_torusBlockTransform_prod_contourBarycenter_mul`: inserting the normalised product
`∏_x f (𝐔(y, x)) / z` over the sites `x` that are not block centres, `y` the centre of the block
of `x`, does not change the renormalization transformation `Tρ` of a density `ρ` invariant under
the gauge transformations equal to `1` at the centres. The gauge-fixing function `f` of (0.15),
`exp (-(1 - Re tr g) / α) χ(|g - 1| < ε₀)`, carries the restriction `|𝐔(y, x) - 1| < ε₀` of the
small-field indicator `χ_k` (0.16)–(0.17); its normalisation `z` is positive
(`integral_indicator_norm_sub_one_lt_pos`).

**The block average with averaged contour variables** (CMP 109 (0.12),
`barycentricBlockAverage`): on the coarse link `c` from `y` to `y' = y + L e μ`,
`exp (i ∑ₓ L^{-d} (1/i) log 𝐔(y, x) U([x, x']) 𝐔(y', x')⁻¹ U(c)⁻¹) U(c)`, the sum over the sites
`x` of the block of `y`, `x' = x + L e μ`. For all small `r` and `ε` it is gauge covariant like the
double-contour average (0.4) (`eventually_barycentricBlockAverage_gaugeTransform`,
`eventually_torusBarycentricBlockAverageMap_gaugeTransform`): each loop is conjugated by the frame
at `y`, because the averaged contour variables are covariant.
-/

@[expose] public section

open MeasureTheory Function Filter Topology NormedSpace
open scoped ENNReal

namespace LatticeGauge

variable {X ι A : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra A]

theorem axialWord_mem_contourFamily (n : ι → ℤ) :
    axialWord (Finset.univ : Finset ι).toList n ∈ contourFamily n :=
  mem_contourFamily.2 ⟨_, Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ),
    rfl⟩

instance (n : ι → ℤ) : Nonempty (contourFamily n) :=
  ⟨⟨_, axialWord_mem_contourFamily n⟩⟩

/-- **The averaged contour variable** `𝐔(y, y + ∑ n μ e μ)` (CMP 109 (0.11)): the barycenter within
`r` of the transports along the contours of `contourFamily n` from `y` when they are within `ε` of
each other, and the transport along the axial contour in the order of `Finset.univ.toList`
otherwise. -/
noncomputable def contourBarycenter [AddGroup X] (r ε : ℝ) (e : ι → X)
    (U : LatticeLink X ι → unitary A) (y : X) (n : ι → ℤ) : unitary A :=
  unitaryExpBarycenter r ε (fun Γ : contourFamily n ↦ pathHolonomy e U y Γ)
    (pathHolonomy e U y (axialWord (Finset.univ : Finset ι).toList n))

/-- Combine `∀ᶠ r, ∀ᶠ ε` statements over the members of a finite set. -/
theorem eventually_eventually_all_finset {κ : Type*} (s : Finset κ) {p : κ → ℝ → ℝ → Prop}
    (h : ∀ n ∈ s, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), p n r ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ s, p n r ε := by
  filter_upwards [(eventually_all_finset s).2 h] with r hr
  exact (eventually_all_finset s).2 hr

/-- **Gauge covariance of the averaged contour variables**: for all small `r` and `ε` and the
offsets `n` of a finite set, `𝐔(y, x)(u • U) = u(y) 𝐔(y, x)(U) u(x)⁻¹` for every field. -/
theorem eventually_contourBarycenter_gaugeTransform [AddCommGroup X] (e : ι → X)
    (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ s, ∀ (u : X → unitary A)
      (U : LatticeLink X ι → unitary A) (y : X),
        contourBarycenter r ε e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y n =
          u y * contourBarycenter r ε e U y n * (u (y + ∑ μ, n μ • e μ))⁻¹ := by
  refine eventually_eventually_all_finset s fun n _ ↦ ?_
  filter_upwards [eventually_unitaryExpBarycenter_mul_mul (A := A) (ι := contourFamily n)]
    with r hr
  filter_upwards [hr] with ε hε u U y
  have hfam : (fun Γ : contourFamily n ↦
      pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y Γ) =
        fun Γ : contourFamily n ↦ u y * pathHolonomy e U y Γ * (u (y + ∑ μ, n μ • e μ))⁻¹ :=
    funext fun Γ ↦ by rw [pathHolonomy_gaugeTransform, pathEnd_of_mem_contourFamily Γ.2]
  have hdef : pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y
      (axialWord (Finset.univ : Finset ι).toList n) =
        u y * pathHolonomy e U y (axialWord (Finset.univ : Finset ι).toList n) *
          (u (y + ∑ μ, n μ • e μ))⁻¹ := by
    rw [pathHolonomy_gaugeTransform, pathEnd_of_mem_contourFamily (axialWord_mem_contourFamily n)]
  rw [contourBarycenter, hfam, hdef, hε]
  rfl

/-- **Measurability of the averaged contour variables**: for all small `r` and `ε` and the offsets
of a finite set, `𝐔(y, x)` is a measurable function of the field. -/
theorem eventually_measurable_contourBarycenter [AddGroup X] [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology A] (e : ι → X) (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ s, ∀ y : X,
      Measurable fun U : LatticeLink X ι → unitary A ↦ contourBarycenter r ε e U y n := by
  refine eventually_eventually_all_finset s fun n _ ↦ ?_
  filter_upwards [eventually_measurable_unitaryExpBarycenter (A := A) (ι := contourFamily n)]
    with r hr
  filter_upwards [hr] with ε hε y
  have hfam : Measurable fun U : LatticeLink X ι → unitary A ↦
      fun Γ : contourFamily n ↦ pathHolonomy e U y Γ :=
    measurable_pi_iff.2 fun Γ ↦ measurable_pathHolonomy _ _
  exact (hε (fun V ↦ V ⟨_, axialWord_mem_contourFamily n⟩) (measurable_pi_apply _)).comp hfam

section Torus

variable [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] {L N : ℕ}
  [NeZero L] [NeZero N]

omit [NeZero N] in
theorem torusBlockOffset_mem_blockOffsets (x : ι → ZMod (L * N)) :
    torusBlockOffset L N x ∈ blockOffsets L :=
  mem_blockOffsets.2 (torusBlockOffset_mem_box x)

/-- **Gauge fixing with the averaged contour variables inside the renormalization transformation**
(CMP 109 (0.15)–(0.16)). For all small `r` and `ε`: for a left- and right-invariant probability
`ν`, `f ≥ 0` with `z = ∫ f dν ≠ 0` and `ρ` invariant under the gauge transformations equal to `1`
at the block centres, multiplying `ρ` by `∏_x f (𝐔(y, x)) / z` over the sites `x` that are not
centres, `y` the centre of the block of `x`, does not change `Tρ`. -/
theorem eventually_torusBlockTransform_prod_contourBarycenter_mul (ν : Measure (unitary A))
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {f : unitary A → ℝ}, Measurable f →
      (∀ g, 0 ≤ f g) → ∫ g, f g ∂ν ≠ 0 →
      ∀ {ρ : (LatticeLink (ι → ZMod (L * N)) ι → unitary A) → ℝ≥0∞}, Measurable ρ →
      (∀ u : (ι → ZMod (L * N)) → unitary A, (∀ z, u (torusBlockCenter L N z) = 1) → ∀ U,
        ρ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = ρ U) →
      torusBlockTransform ν L N (fun U ↦ ENNReal.ofReal
          (∏ x ∈ (Finset.univ.image (torusBlockCenter L N))ᶜ,
            f (contourBarycenter r ε (Pi.single · (1 : ZMod (L * N))) U
              (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x)) /
                ∫ g, f g ∂ν) * ρ U) =
        torusBlockTransform ν L N ρ := by
  have hc := eventually_contourBarycenter_gaugeTransform (A := A)
    (Pi.single · (1 : ZMod (L * N))) (blockOffsets L : Finset (ι → ℤ))
  have hm := eventually_measurable_contourBarycenter (A := A)
    (Pi.single · (1 : ZMod (L * N))) (blockOffsets L : Finset (ι → ℤ))
  filter_upwards [hc, hm] with r hc hm
  filter_upwards [hc, hm] with ε hc hm f hf hf₀ hz ρ hρ hρu
  refine torusBlockTransform_prod_mul_of_covariant ν _
    (fun x ↦ hm _ (torusBlockOffset_mem_blockOffsets x) _) (fun u hu x _ U ↦ ?_) hf hf₀ hz hρ hρu
  rw [hc _ (torusBlockOffset_mem_blockOffsets x), hu, one_mul, sum_zsmul_single_one,
    torusBlockCenter_torusBlockIndex_add_torusBlockOffset]

end Torus

/-- **Positive normalisation of the gauge-fixing function** (CMP 109 (0.15)): for a finite
measure `ν` positive on open sets and a continuous weight `0 < w ≤ C` (for instance
`exp (-(1 - Re tr g) / α)`), the weight restricted to `‖g - 1‖ < ε₀` has positive integral. -/
theorem integral_indicator_norm_sub_one_lt_pos [MeasurableSpace A] [BorelSpace A]
    (ν : Measure (unitary A)) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] {w : unitary A → ℝ}
    (hw : Continuous w) (hw₀ : ∀ g, 0 < w g) {C : ℝ} (hwC : ∀ g, w g ≤ C) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) :
    0 < ∫ g, {g : unitary A | ‖(g : A) - 1‖ < ε₀}.indicator w g ∂ν := by
  set O := {g : unitary A | ‖(g : A) - 1‖ < ε₀}
  have hO : IsOpen O := isOpen_lt (continuous_subtype_val.sub continuous_const).norm
    continuous_const
  have hO₁ : (1 : unitary A) ∈ O := by simp [O, hε₀]
  have hint : Integrable (O.indicator w) ν :=
    (Integrable.of_bound hw.aestronglyMeasurable C
      (Eventually.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (hw₀ g).le]; exact hwC g)).indicator hO.measurableSet
  rw [integral_pos_iff_support_of_nonneg (fun g ↦ Set.indicator_nonneg (fun g _ ↦ (hw₀ g).le) g)
    hint]
  have hsupp : Function.support (O.indicator w) = O := by
    rw [Set.support_indicator, Function.support_eq_univ fun g ↦ (hw₀ g).ne',
      Set.inter_univ]
  rw [hsupp]
  exact hO.measure_pos ν ⟨1, hO₁⟩

/-! ### The block average with averaged contour variables (0.12) -/

section Barycentric

variable [AddCommGroup X]

/-- The loop of the block average (0.12) through the site `x = y + ∑ n μ e μ` of the block of `y`,
for the coarse link from `y` to `y' = y + L e μ`: `𝐔(y, x) U([x, x']) 𝐔(y', x')⁻¹ U(c)⁻¹`, with
`x' = x + L e μ` and `c` the straight path from `y` to `y'`. (For all small `r` and `ε`,
`𝐔(y', x')⁻¹` is the barycenter `𝐔(x', y')` of the reversed contours, by (0.5).) -/
noncomputable def barycentricBlockLoop (r ε : ℝ) (e : ι → X) (L : ℕ)
    (U : LatticeLink X ι → unitary A) (y : X) (μ : ι) (n : ι → ℤ) : unitary A :=
  contourBarycenter r ε e U y n *
    pathHolonomy e U (y + ∑ ν, n ν • e ν) (List.replicate L (μ, true)) *
      (contourBarycenter r ε e U (y + L • e μ) n)⁻¹ *
        (pathHolonomy e U y (List.replicate L (μ, true)))⁻¹

/-- The generator `∑ₙ L^{-d} (1/i) log` of the loops of the block average (0.12). -/
noncomputable def barycentricBlockAverageGenerator (r ε : ℝ) (e : ι → X) (L : ℕ)
    (U : LatticeLink X ι → unitary A) (y : X) (μ : ι) : A :=
  ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
    -(Complex.I • cfc Complex.log ((barycentricBlockLoop r ε e L U y μ n : unitary A) : A))

theorem barycentricBlockAverageGenerator_mem_selfAdjoint (r ε : ℝ) (e : ι → X) (L : ℕ)
    (U : LatticeLink X ι → unitary A) (y : X) (μ : ι) :
    barycentricBlockAverageGenerator r ε e L U y μ ∈ selfAdjoint A := by
  have hlog (a : unitary A) : -(Complex.I • cfc Complex.log (a : A)) ∈ selfAdjoint A := by
    have h := skewAdjoint.mem_iff.1 (CStarAlgebra.cfc_log_mem_skewAdjoint a.prop)
    rw [selfAdjoint.mem_iff, star_neg, star_smul, h, Complex.star_def, Complex.conj_I, smul_neg,
      neg_smul, neg_neg]
  exact sum_mem fun n _ ↦ (IsSelfAdjoint.all _).smul (hlog _)

/-- **The block average with averaged contour variables** (CMP 109 (0.12)) on the coarse link from
`y` in the direction `μ`: `exp (i Y) U(c)`, `Y` the average over the sites of the block of
`(1/i) log` of the loops `𝐔(c₋, x) U([x, x']) 𝐔(x', c₊) U(c)⁻¹`. -/
noncomputable def barycentricBlockAverage (r ε : ℝ) (e : ι → X) (L : ℕ)
    (U : LatticeLink X ι → unitary A) (y : X) (μ : ι) : unitary A :=
  selfAdjoint.expUnitary
      ⟨_, barycentricBlockAverageGenerator_mem_selfAdjoint r ε e L U y μ⟩ *
    pathHolonomy e U y (List.replicate L (μ, true))

/-- **Gauge covariance of the block average (0.12)**: for all small `r` and `ε`, transforming the
fine field by `u` transforms the block average on the coarse link from `y` to `y + L e μ` by the
frames at its ends. -/
theorem eventually_barycentricBlockAverage_gaugeTransform (e : ι → X) (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (u : X → unitary A)
      (U : LatticeLink X ι → unitary A) (y : X) (μ : ι),
        barycentricBlockAverage r ε e L
            (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y μ =
          u y * barycentricBlockAverage r ε e L U y μ * (u (y + L • e μ))⁻¹ := by
  filter_upwards [eventually_contourBarycenter_gaugeTransform (A := A) e
    (blockOffsets L : Finset (ι → ℤ))] with r hr
  filter_upwards [hr] with ε hc u U y μ
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hloop (n : ι → ℤ) (hn : n ∈ blockOffsets L) :
      barycentricBlockLoop r ε e L (gaugeTransform LatticeLink.site (LatticeLink.target e) u U)
        y μ n = u y * barycentricBlockLoop r ε e L U y μ n * (u y)⁻¹ := by
    simp only [barycentricBlockLoop, hc n hn, pathHolonomy_gaugeTransform, pathEnd_replicate]
    rw [show y + ∑ ν, n ν • e ν + L • e μ = y + L • e μ + ∑ ν, n ν • e ν by abel]
    group
  have hgen : barycentricBlockAverageGenerator r ε e L
      (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y μ =
        (u y : A) * barycentricBlockAverageGenerator r ε e L U y μ * star (u y : A) := by
    simp only [barycentricBlockAverageGenerator, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
    refine Finset.sum_congr rfl fun n hn ↦ congrArg _ ?_
    rw [hloop n hn, ← Unitary.star_eq_inv, Submonoid.coe_mul, Submonoid.coe_mul, Unitary.coe_star,
      CStarAlgebra.cfc_unitary_conj, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
  have hexp : selfAdjoint.expUnitary ⟨_, barycentricBlockAverageGenerator_mem_selfAdjoint r ε e L
      (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y μ⟩ =
        u y * selfAdjoint.expUnitary
          ⟨_, barycentricBlockAverageGenerator_mem_selfAdjoint r ε e L U y μ⟩ * (u y)⁻¹ := by
    ext
    simp only [selfAdjoint.expUnitary_coe, hgen, Submonoid.coe_mul, ← Unitary.star_eq_inv,
      Unitary.coe_star]
    rw [show Complex.I • ((u y : A) * barycentricBlockAverageGenerator r ε e L U y μ *
        star (u y : A)) = (u y : A) * (Complex.I • barycentricBlockAverageGenerator r ε e L U y μ) *
          star (u y : A) by rw [mul_smul_comm, smul_mul_assoc]]
    exact NormedSpace.exp_units_conj (Unitary.toUnits (u y)) _
  rw [barycentricBlockAverage, barycentricBlockAverage, hexp, pathHolonomy_gaugeTransform,
    pathEnd_replicate]
  group

/-- **The block-averaging map (0.12) of the torus** `(ℤ/LN)^ι → (ℤ/N)^ι`: the block average with
averaged contour variables on every coarse link, read from the centre of its initial block. -/
noncomputable def torusBarycentricBlockAverageMap (r ε : ℝ) (L N : ℕ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) : LatticeLink (ι → ZMod N) ι → unitary A :=
  fun c ↦ barycentricBlockAverage r ε (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir

/-- **Gauge covariance of the block-averaging map (0.12)**: for all small `r` and `ε`, transforming
the fine field by `u` transforms the coarse field by the restriction of `u` to the block
centres. -/
theorem eventually_torusBarycentricBlockAverageMap_gaugeTransform (L N : ℕ) [NeZero L]
    [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (u : (ι → ZMod (L * N)) → unitary A)
      (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A),
        torusBarycentricBlockAverageMap r ε L N
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (u ∘ torusBlockCenter L N) (torusBarycentricBlockAverageMap r ε L N U) := by
  filter_upwards [eventually_barycentricBlockAverage_gaugeTransform (A := A) (ι := ι)
    (Pi.single · (1 : ZMod (L * N))) L] with r hr
  filter_upwards [hr] with ε hε u U
  ext1 c
  simp only [torusBarycentricBlockAverageMap, hε, gaugeTransform_apply, LatticeLink.target,
    comp_apply, torusBlockCenter_add_single]

end Barycentric

end LatticeGauge
