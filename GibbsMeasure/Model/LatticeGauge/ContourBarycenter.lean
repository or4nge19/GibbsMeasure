/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Renormalization
public import GibbsMeasure.Model.LatticeGauge.SmallField
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter
import Mathlib.Topology.Semicontinuity.Hemicontinuity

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
* `eventually_measurable_contourBarycenter`: `𝐔(y, x)` is a measurable function of the field;
* the thresholds are those of the barycenter on the contour families, independent of the lattice
  (`eventually_contourBarycenter_gaugeTransform_uniform`,
  `eventually_measurable_contourBarycenter_uniform`);
* `eventually_contourBarycenter_neg`: `𝐔(x, y) = 𝐔(y, x)⁻¹` when the contours from `y` carry
  transports within `ε` of each other (0.5): the contours with offset `-n` are the reversed ones
  (`invRev_mem_contourFamily_iff`, from `invRev_axialWord`).

**Gauge fixing with averaged contour variables** (CMP 109 (0.15)–(0.16)).
`eventually_torusBlockTransform_prod_contourBarycenter_mul`: inserting the normalised product
`∏_x f (𝐔(y, x)) / z` over the sites `x` that are not block centres, `y` the centre of the block
of `x`, does not change the renormalization transformation `Tρ` of a density `ρ` invariant under
the gauge transformations equal to `1` at the centres. The gauge-fixing function `f` of (0.15),
`exp (-(1 - Re tr g) / α) χ(|g - 1| < ε₀)`, carries the restriction `|𝐔(y, x) - 1| < ε₀` of the
small-field indicator `χ_k` (0.16)–(0.17) (`GaugeFixingWeight.lean`).

**The block average with averaged contour variables** (CMP 109 (0.12),
`barycentricBlockAverage`): on the coarse link `c` from `y` to `y' = y + L e μ`,
`exp (i ∑ₓ L^{-d} (1/i) log 𝐔(y, x) U([x, x']) 𝐔(y', x')⁻¹ U(c)⁻¹) U(c)`, the sum over the sites
`x` of the block of `y`, `x' = x + L e μ`. For all small `r` and `ε` it is gauge covariant like the
double-contour average (0.4) (`eventually_barycentricBlockAverage_gaugeTransform`,
`eventually_torusBarycentricBlockAverageMap_gaugeTransform`): each loop is conjugated by the frame
at `y`, because the averaged contour variables are covariant. In Bałaban's form
`𝐔(c₋, x) U([x, x']) 𝐔(x', c₊) U(-c)` the loops are `eventually_barycentricBlockLoop_eq`, and on
small plaquettes `eventually_barycentricBlockLoop_eq_of_mem_smallPlaquetteSet`.

**The renormalization transformation with the block average (0.12)**. For all small `r` and `ε`
the block average (0.12) is continuous on its domain `barycentricBlockAverageDomain` (contours
within `ε` of each other, loops with spectrum in the slit plane: `smallContourSet`,
`eventually_continuousOn_barycentricBlockAverage`), which is open and gauge invariant. On the
torus the block-averaging map is then almost everywhere measurable on its domain, and
`torusBarycentricBlockTransform` is the push-forward `blockTransform` with it: (0.13)
(`eventually_lintegral_torusBarycentricBlockTransform`), coarse gauge invariance
(`eventually_map_gaugeTransform_torusBarycentricBlockTransform`) and (0.16) with the averaged
contour variables (`eventually_torusBarycentricBlockTransform_prod_contourBarycenter_mul`). For
`(d L)² δ < ε` and `((d + 1) L)² δ < 1 / 2`, every field with plaquette holonomies within `δ` of
`1` lies in the domain (`eventually_smallPlaquetteSet_subset_barycentricBlockAverageDomain`,
`eventually_smallPlaquetteSet_subset_torusBarycentricBlockAverageDomain`).

**Independence of the tolerances.** On a set of pairs `(r, ε)` containing, for all small `r`, all
small `ε`, any two pairs give the same averaged contour variables where the contours are close at
both (`exists_contourBarycenter_eq`), and the same generator and block average (0.12) on the
domains at both (`exists_barycentricBlockAverageGenerator_eq`,
`exists_barycentricBlockAverage_eq`).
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

/-- **Gauge covariance of the averaged contour variables, uniformly in the lattice**: for all
small `r` and `ε` and the offsets `n` of a finite set, on every lattice `X` with unit vectors `e`,
`𝐔(y, x)(u • U) = u(y) 𝐔(y, x)(U) u(x)⁻¹` for every field. The thresholds are those of the
barycenter (0.6) on the contour families, independent of the lattice. -/
theorem eventually_contourBarycenter_gaugeTransform_uniform (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ s, ∀ (X : Type*) [AddCommGroup X]
      (e : ι → X) (u : X → unitary A) (U : LatticeLink X ι → unitary A) (y : X),
        contourBarycenter r ε e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y n =
          u y * contourBarycenter r ε e U y n * (u (y + ∑ μ, n μ • e μ))⁻¹ := by
  refine eventually_eventually_all_finset s fun n _ ↦ ?_
  filter_upwards [eventually_unitaryExpBarycenter_mul_mul (A := A) (ι := contourFamily n)]
    with r hr
  filter_upwards [hr] with ε hε X _ e u U y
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

/-- **Gauge covariance of the averaged contour variables**: for all small `r` and `ε` and the
offsets `n` of a finite set, `𝐔(y, x)(u • U) = u(y) 𝐔(y, x)(U) u(x)⁻¹` for every field. -/
theorem eventually_contourBarycenter_gaugeTransform [AddCommGroup X] (e : ι → X)
    (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ s, ∀ (u : X → unitary A)
      (U : LatticeLink X ι → unitary A) (y : X),
        contourBarycenter r ε e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y n =
          u y * contourBarycenter r ε e U y n * (u (y + ∑ μ, n μ • e μ))⁻¹ :=
  (eventually_contourBarycenter_gaugeTransform_uniform (A := A) s).mono fun _ h ↦
    h.mono fun _ h n hn ↦ h n hn X e

/-- **Measurability of the averaged contour variables, uniformly in the lattice**: for all small
`r` and `ε` and the offsets of a finite set, on every lattice, `𝐔(y, x)` is a measurable function
of the field. -/
theorem eventually_measurable_contourBarycenter_uniform [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology A] (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ s, ∀ (X : Type*) [AddGroup X]
      (e : ι → X) (y : X),
      Measurable fun U : LatticeLink X ι → unitary A ↦ contourBarycenter r ε e U y n := by
  refine eventually_eventually_all_finset s fun n _ ↦ ?_
  filter_upwards [eventually_measurable_unitaryExpBarycenter (A := A) (ι := contourFamily n)]
    with r hr
  filter_upwards [hr] with ε hε X _ e y
  have hfam : Measurable fun U : LatticeLink X ι → unitary A ↦
      fun Γ : contourFamily n ↦ pathHolonomy e U y Γ :=
    measurable_pi_iff.2 fun Γ ↦ measurable_pathHolonomy _ _
  exact (hε (fun V ↦ V ⟨_, axialWord_mem_contourFamily n⟩) (measurable_pi_apply _)).comp hfam

/-- **Measurability of the averaged contour variables**: for all small `r` and `ε` and the offsets
of a finite set, `𝐔(y, x)` is a measurable function of the field. -/
theorem eventually_measurable_contourBarycenter [AddGroup X] [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology A] (e : ι → X) (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ s, ∀ y : X,
      Measurable fun U : LatticeLink X ι → unitary A ↦ contourBarycenter r ε e U y n :=
  (eventually_measurable_contourBarycenter_uniform (A := A) s).mono fun _ h ↦
    h.mono fun _ h n hn ↦ h n hn X e

/-- The reversed contours with offset `-n` are the reversals of the contours with offset `n`. -/
theorem invRev_mem_contourFamily_iff {n : ι → ℤ} {Γ : List (ι × Bool)} :
    FreeGroup.invRev Γ ∈ contourFamily (-n) ↔ Γ ∈ contourFamily n := by
  constructor
  · intro h
    obtain ⟨o, ho, ho', hΓ⟩ := mem_contourFamily.1 h
    refine mem_contourFamily.2 ⟨o.reverse, List.nodup_reverse.2 ho,
      fun μ ↦ List.mem_reverse.2 (ho' μ), ?_⟩
    rw [← FreeGroup.invRev_invRev (L₁ := Γ), ← hΓ, invRev_axialWord, neg_neg]
  · intro h
    obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 h
    exact mem_contourFamily.2 ⟨o.reverse, List.nodup_reverse.2 ho,
      fun μ ↦ List.mem_reverse.2 (ho' μ), (invRev_axialWord o n).symm⟩

/-- **The reversed averaged contour variable is the inverse** (0.5): for all small `r` and `ε`
and the offsets of a finite set, if the transports along the contours from `y` with offset `n`
are within `ε` of each other, then `𝐔(x, y) = 𝐔(y, x)⁻¹`, `x = y + ∑ n μ e μ`: the contours
from `x` with offset `-n` are the reversed ones, and the barycenter commutes with inverses. -/
theorem eventually_contourBarycenter_neg [AddCommGroup X] (e : ι → X) (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ s, ∀ (U : LatticeLink X ι → unitary A)
      (y : X), (∀ Γ ∈ contourFamily n, ∀ Γ' ∈ contourFamily n,
        ‖((pathHolonomy e U y Γ : unitary A) : A) - pathHolonomy e U y Γ'‖ < ε) →
      contourBarycenter r ε e U (y + ∑ μ, n μ • e μ) (-n) = (contourBarycenter r ε e U y n)⁻¹ := by
  refine eventually_eventually_all_finset s fun n _ ↦ ?_
  filter_upwards [eventually_unitaryExpBarycenter_star (A := A) (ι := contourFamily n),
    eventually_unitaryExpBarycenter_default (A := A) (ι := contourFamily n)] with r hstar hdef
  filter_upwards [hstar, hdef] with ε hstar hdef U y hdiam
  let σ : contourFamily n ≃ contourFamily (-n) :=
    { toFun := fun Γ ↦ ⟨FreeGroup.invRev Γ, invRev_mem_contourFamily_iff.2 Γ.2⟩
      invFun := fun Γ ↦ ⟨FreeGroup.invRev Γ,
        invRev_mem_contourFamily_iff.1 (by rw [FreeGroup.invRev_invRev]; exact Γ.2)⟩
      left_inv := fun Γ ↦ Subtype.ext FreeGroup.invRev_invRev
      right_inv := fun Γ ↦ Subtype.ext FreeGroup.invRev_invRev }
  have hfam : (fun Γ : contourFamily (-n) ↦ pathHolonomy e U (y + ∑ μ, n μ • e μ) Γ) ∘ σ =
      fun Γ : contourFamily n ↦ star (pathHolonomy e U y Γ) := by
    ext1 Γ
    simp only [Function.comp_apply, σ, Equiv.coe_fn_mk, Unitary.star_eq_inv]
    rw [← pathEnd_of_mem_contourFamily Γ.2 y, pathHolonomy_invRev]
  have hdiam' (j k : contourFamily n) :
      ‖((star (pathHolonomy e U y j) : unitary A) : A) -
        ((star (pathHolonomy e U y k) : unitary A) : A)‖ < ε := by
    rw [Unitary.coe_star, Unitary.coe_star, ← star_sub, norm_star]
    exact hdiam j j.2 k k.2
  rw [contourBarycenter, ← unitaryExpBarycenter_comp_equiv σ, hfam,
    hdef _ _ (star (pathHolonomy e U y (axialWord (Finset.univ : Finset ι).toList n))) hdiam',
    hstar, Unitary.star_eq_inv]
  rfl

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

/-- **The loops of (0.12) in Bałaban's form** `𝐔(c₋, x) U([x, x']) 𝐔(x', c₊) U(-c)`: for all small
`r` and `ε`, if the contours with offset `n` from `y' = y + L e μ` carry transports within `ε` of
each other, then `𝐔(y', x')⁻¹` is the averaged contour variable `𝐔(x', y')` of the contours from
`x'` to `y'`. -/
theorem eventually_barycentricBlockLoop_eq (e : ι → X) (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (U : LatticeLink X ι → unitary A) (y : X)
      (μ : ι), ∀ n ∈ blockOffsets L, (∀ Γ ∈ contourFamily n, ∀ Γ' ∈ contourFamily n,
        ‖((pathHolonomy e U (y + L • e μ) Γ : unitary A) : A) -
          pathHolonomy e U (y + L • e μ) Γ'‖ < ε) →
      barycentricBlockLoop r ε e L U y μ n =
        contourBarycenter r ε e U y n *
          pathHolonomy e U (y + ∑ ν, n ν • e ν) (List.replicate L (μ, true)) *
            contourBarycenter r ε e U (y + ∑ ν, n ν • e ν + L • e μ) (-n) *
              (pathHolonomy e U y (List.replicate L (μ, true)))⁻¹ := by
  filter_upwards [eventually_contourBarycenter_neg (A := A) e
    (blockOffsets L : Finset (ι → ℤ))] with r hr
  filter_upwards [hr] with ε hneg U y μ n hn hdiam
  rw [barycentricBlockLoop,
    show y + ∑ ν, n ν • e ν + L • e μ = y + L • e μ + ∑ ν, n ν • e ν by abel,
    hneg n hn U _ hdiam]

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

/-- **Gauge covariance of the loops of (0.12)**: for all small `r` and `ε`, transforming the fine
field by `u` conjugates every loop on the coarse link from `y` by the frame at `y`. -/
theorem eventually_barycentricBlockLoop_gaugeTransform (e : ι → X) (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (u : X → unitary A)
      (U : LatticeLink X ι → unitary A) (y : X) (μ : ι), ∀ n ∈ blockOffsets L,
        barycentricBlockLoop r ε e L (gaugeTransform LatticeLink.site (LatticeLink.target e) u U)
          y μ n = u y * barycentricBlockLoop r ε e L U y μ n * (u y)⁻¹ := by
  filter_upwards [eventually_contourBarycenter_gaugeTransform (A := A) e
    (blockOffsets L : Finset (ι → ℤ))] with r hr
  filter_upwards [hr] with ε hc u U y μ n hn
  simp only [barycentricBlockLoop, hc n hn, pathHolonomy_gaugeTransform, pathEnd_replicate]
  rw [show y + ∑ ν, n ν • e ν + L • e μ = y + L • e μ + ∑ ν, n ν • e ν by abel]
  group

/-- **Gauge covariance of the generator of (0.12)**: for all small `r` and `ε`, transforming the
fine field by `u` conjugates the generator on the coarse link from `y` by the frame at `y`. -/
theorem eventually_barycentricBlockAverageGenerator_gaugeTransform (e : ι → X) (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (u : X → unitary A)
      (U : LatticeLink X ι → unitary A) (y : X) (μ : ι),
        barycentricBlockAverageGenerator r ε e L
            (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y μ =
          (u y : A) * barycentricBlockAverageGenerator r ε e L U y μ * star (u y : A) := by
  filter_upwards [eventually_barycentricBlockLoop_gaugeTransform (A := A) e L] with r hr
  filter_upwards [hr] with ε hloop u U y μ
  simp only [barycentricBlockAverageGenerator, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc]
  refine Finset.sum_congr rfl fun n hn ↦ congrArg _ ?_
  rw [hloop u U y μ n hn, ← Unitary.star_eq_inv, Submonoid.coe_mul, Submonoid.coe_mul,
    Unitary.coe_star, CStarAlgebra.cfc_unitary_conj, mul_neg, neg_mul, mul_smul_comm,
    smul_mul_assoc]

/-- **Gauge covariance of the block average (0.12)**: for all small `r` and `ε`, transforming the
fine field by `u` transforms the block average on the coarse link from `y` to `y + L e μ` by the
frames at its ends. -/
theorem eventually_barycentricBlockAverage_gaugeTransform (e : ι → X) (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (u : X → unitary A)
      (U : LatticeLink X ι → unitary A) (y : X) (μ : ι),
        barycentricBlockAverage r ε e L
            (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y μ =
          u y * barycentricBlockAverage r ε e L U y μ * (u (y + L • e μ))⁻¹ := by
  filter_upwards [eventually_barycentricBlockAverageGenerator_gaugeTransform (A := A) e L]
    with r hr
  filter_upwards [hr] with ε hgen u U y μ
  have hexp := selfAdjoint.expUnitary_eq_mul_mul_inv
    (x := ⟨_, barycentricBlockAverageGenerator_mem_selfAdjoint r ε e L U y μ⟩)
    (y := ⟨_, barycentricBlockAverageGenerator_mem_selfAdjoint r ε e L
      (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y μ⟩) (u y) (hgen u U y μ)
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

/-! ### Continuity of the block average (0.12) -/

section BarycentricDomain

variable [AddCommGroup X]

/-- The fields whose transports along the contours with offset `n` from `y` are within `ε` of
each other: there the averaged contour variable `𝐔(y, y + ∑ n μ e μ)` is the barycenter. -/
def smallContourSet (ε : ℝ) (e : ι → X) (y : X) (n : ι → ℤ) :
    Set (LatticeLink X ι → unitary A) :=
  {U | ∀ Γ ∈ contourFamily n, ∀ Γ' ∈ contourFamily n,
    ‖((pathHolonomy e U y Γ : unitary A) : A) - pathHolonomy e U y Γ'‖ < ε}

theorem isOpen_smallContourSet (ε : ℝ) (e : ι → X) (y : X) (n : ι → ℤ) :
    IsOpen (smallContourSet (A := A) ε e y n) := by
  simp only [smallContourSet, Set.ofPred_forall]
  exact isOpen_biInter_finset fun Γ _ ↦ isOpen_biInter_finset fun Γ' _ ↦ isOpen_lt
    ((continuous_subtype_val.comp (continuous_pathHolonomy (e := e) y Γ)).sub
      (continuous_subtype_val.comp (continuous_pathHolonomy (e := e) y Γ'))).norm
    continuous_const

theorem gaugeTransform_mem_smallContourSet_iff {ε : ℝ} {e : ι → X} {y : X} {n : ι → ℤ}
    (u : X → unitary A) (U : LatticeLink X ι → unitary A) :
    gaugeTransform LatticeLink.site (LatticeLink.target e) u U ∈ smallContourSet ε e y n ↔
      U ∈ smallContourSet ε e y n := by
  have h (Γ Γ' : List (ι × Bool)) (hΓ : Γ ∈ contourFamily n) (hΓ' : Γ' ∈ contourFamily n) :
      ‖((pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y Γ :
        unitary A) : A) - pathHolonomy e (gaugeTransform LatticeLink.site
          (LatticeLink.target e) u U) y Γ'‖ =
        ‖((pathHolonomy e U y Γ : unitary A) : A) - pathHolonomy e U y Γ'‖ := by
    rw [pathHolonomy_gaugeTransform, pathHolonomy_gaugeTransform,
      pathEnd_of_mem_contourFamily hΓ, pathEnd_of_mem_contourFamily hΓ',
      CStarRing.norm_coe_unitary_mul_mul_sub]
  simp only [smallContourSet, Set.mem_ofPred_eq]
  exact ⟨fun hU Γ hΓ Γ' hΓ' ↦ h Γ Γ' hΓ hΓ' ▸ hU Γ hΓ Γ' hΓ',
    fun hU Γ hΓ Γ' hΓ' ↦ (h Γ Γ' hΓ hΓ').symm ▸ hU Γ hΓ Γ' hΓ'⟩

/-- **Continuity of the averaged contour variables, uniformly in the lattice**: for all small `r`
and `ε` and the offsets of a finite set, on every lattice `X` with unit vectors `e`, `𝐔(y, x)` is
continuous on the fields whose contours carry transports within `ε` of each other. The thresholds
are those of the barycenter (0.6) on the contour families, independent of the lattice. -/
theorem eventually_continuousOn_contourBarycenter_uniform (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ s, ∀ (X : Type*) [AddCommGroup X]
      (e : ι → X) (y : X),
      ContinuousOn (fun U : LatticeLink X ι → unitary A ↦ contourBarycenter r ε e U y n)
        (smallContourSet ε e y n) := by
  refine eventually_eventually_all_finset s fun n _ ↦ ?_
  filter_upwards [eventually_continuousOn_unitaryExpBarycenter (A := A)
    (ι := contourFamily n)] with r hr
  filter_upwards [hr] with ε hε X _ e y
  have hF : Continuous fun U : LatticeLink X ι → unitary A ↦
      fun Γ : contourFamily n ↦ pathHolonomy e U y Γ :=
    continuous_pi fun Γ ↦ continuous_pathHolonomy _ _
  exact (hε fun V ↦ V ⟨_, axialWord_mem_contourFamily n⟩).comp hF.continuousOn
    fun U hU j k ↦ hU j j.2 k k.2

/-- **Continuity of the averaged contour variables**: for all small `r` and `ε` and the offsets
of a finite set, `𝐔(y, x)` is continuous on the fields whose contours carry transports within
`ε` of each other. -/
theorem eventually_continuousOn_contourBarycenter (e : ι → X) (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ s, ∀ y : X,
      ContinuousOn (fun U : LatticeLink X ι → unitary A ↦ contourBarycenter r ε e U y n)
        (smallContourSet ε e y n) :=
  (eventually_continuousOn_contourBarycenter_uniform (A := A) s).mono fun _ h ↦
    h.mono fun _ h n hn ↦ h n hn X e

/-- **The domain of the block average (0.12)** on the coarse link from `y` in the direction `μ`:
for every offset `n` of the block, the contours from `y` and from `y + L e μ` carry transports
within `ε` of each other, and the loop of (0.12) through `y + n` has spectrum in the slit
plane. -/
def barycentricBlockAverageDomain (r ε : ℝ) (e : ι → X) (L : ℕ) (y : X) (μ : ι) :
    Set (LatticeLink X ι → unitary A) :=
  {U | ∀ n ∈ blockOffsets L, U ∈ smallContourSet ε e y n ∧
    U ∈ smallContourSet ε e (y + L • e μ) n ∧
      spectrum ℂ ((barycentricBlockLoop r ε e L U y μ n : unitary A) : A) ⊆ Complex.slitPlane}

/-- For all small `r` and `ε`, on every lattice, the loops of (0.12) are continuous where the
contours are close (the thresholds independent of the lattice). -/
theorem eventually_continuousOn_barycentricBlockLoop_uniform (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] (e : ι → X)
      (y : X) (μ : ι), ∀ n ∈ blockOffsets L,
      ContinuousOn (fun U : LatticeLink X ι → unitary A ↦ barycentricBlockLoop r ε e L U y μ n)
        (smallContourSet ε e y n ∩ smallContourSet ε e (y + L • e μ) n) := by
  filter_upwards [eventually_continuousOn_contourBarycenter_uniform (A := A)
    (blockOffsets L : Finset (ι → ℤ))] with r hr
  filter_upwards [hr] with ε hc X _ e y μ n hn
  exact ((((hc n hn X e y).mono Set.inter_subset_left).mul
    (continuous_pathHolonomy _ _).continuousOn).mul
      ((hc n hn X e _).mono Set.inter_subset_right).inv).mul
    (continuous_pathHolonomy _ _).inv.continuousOn

/-- For all small `r` and `ε`, the loops of (0.12) are continuous where the contours are close. -/
theorem eventually_continuousOn_barycentricBlockLoop (e : ι → X) (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (y : X) (μ : ι), ∀ n ∈ blockOffsets L,
      ContinuousOn (fun U : LatticeLink X ι → unitary A ↦ barycentricBlockLoop r ε e L U y μ n)
        (smallContourSet ε e y n ∩ smallContourSet ε e (y + L • e μ) n) :=
  (eventually_continuousOn_barycentricBlockLoop_uniform (A := A) (ι := ι) L).mono fun _ h ↦
    h.mono fun _ h ↦ h X e

/-- For all small `r` and `ε`, the domain of the block average (0.12) is open. -/
theorem eventually_isOpen_barycentricBlockAverageDomain (e : ι → X) (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (y : X) (μ : ι),
      IsOpen (barycentricBlockAverageDomain (A := A) r ε e L y μ) := by
  filter_upwards [eventually_continuousOn_barycentricBlockLoop (A := A) e L] with r hr
  filter_upwards [hr] with ε hl y μ
  have hV : IsOpen {g : unitary A | spectrum ℂ (g : A) ⊆ Complex.slitPlane} :=
    (upperHemicontinuous_iff_isOpen_preimage_Iic.1 (upperHemicontinuous_spectrum ℂ A) _
      Complex.isOpen_slitPlane).preimage continuous_subtype_val
  have hD : barycentricBlockAverageDomain (A := A) r ε e L y μ =
      ⋂ n ∈ blockOffsets L, (smallContourSet ε e y n ∩ smallContourSet ε e (y + L • e μ) n) ∩
        (fun U ↦ barycentricBlockLoop r ε e L U y μ n) ⁻¹'
          {g : unitary A | spectrum ℂ (g : A) ⊆ Complex.slitPlane} := by
    ext U
    simp [barycentricBlockAverageDomain, and_assoc]
  rw [hD]
  exact isOpen_biInter_finset fun n hn ↦ (hl y μ n hn).isOpen_inter_preimage
    ((isOpen_smallContourSet _ _ _ _).inter (isOpen_smallContourSet _ _ _ _)) hV

/-- **The generator of (0.12) is continuous on its domain**, for all small `r` and `ε`, on every
lattice (the thresholds independent of the lattice). -/
theorem eventually_continuousOn_barycentricBlockAverageGenerator_uniform (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] (e : ι → X)
      (y : X) (μ : ι),
      ContinuousOn (fun U ↦ barycentricBlockAverageGenerator (A := A) r ε e L U y μ)
        (barycentricBlockAverageDomain r ε e L y μ) := by
  filter_upwards [eventually_continuousOn_barycentricBlockLoop_uniform (A := A) (ι := ι) L]
    with r hr
  filter_upwards [hr] with ε hl X _ e y μ
  replace hl := hl X e
  set D := barycentricBlockAverageDomain (A := A) r ε e L y μ
  have hlog : ContinuousOn Complex.log Complex.slitPlane := fun z hz ↦
    (_root_.continuousAt_clog hz).continuousWithinAt
  have hloop {n : ι → ℤ} (hn : n ∈ blockOffsets L) :
      ContinuousOn (fun U ↦ cfc Complex.log
        ((barycentricBlockLoop r ε e L U y μ n : unitary A) : A)) D :=
    ContinuousOn.cfc_of_mem_nhdsSet Complex.log
      (Complex.isOpen_slitPlane.mem_nhdsSet.2 (Set.iUnion₂_subset fun U hU ↦ (hU n hn).2.2))
      (continuous_subtype_val.comp_continuousOn ((hl y μ n hn).mono fun U hU ↦
        ⟨(hU n hn).1, (hU n hn).2.1⟩))
      (fun U _ ↦ Unitary.coe_isStarNormal _) hlog
  exact continuousOn_finsetSum _ fun n hn ↦ (((hloop hn).const_smul Complex.I).neg).const_smul _

/-- **The generator of (0.12) is continuous on its domain**, for all small `r` and `ε`. -/
theorem eventually_continuousOn_barycentricBlockAverageGenerator (e : ι → X) (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (y : X) (μ : ι),
      ContinuousOn (fun U ↦ barycentricBlockAverageGenerator (A := A) r ε e L U y μ)
        (barycentricBlockAverageDomain r ε e L y μ) :=
  (eventually_continuousOn_barycentricBlockAverageGenerator_uniform (A := A) (ι := ι)
    L).mono fun _ h ↦ h.mono fun _ h ↦ h X e

/-- **The block average (0.12) is continuous on its domain**, for all small `r` and `ε`. -/
theorem eventually_continuousOn_barycentricBlockAverage (e : ι → X) (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (y : X) (μ : ι),
      ContinuousOn (fun U ↦ barycentricBlockAverage (A := A) r ε e L U y μ)
        (barycentricBlockAverageDomain r ε e L y μ) := by
  filter_upwards [eventually_continuousOn_barycentricBlockAverageGenerator (A := A) e L] with r hr
  filter_upwards [hr] with ε hY y μ
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  refine ((NormedSpace.exp_continuous.comp_continuousOn ((hY y μ).const_smul Complex.I)).mul
    (continuous_subtype_val.comp (continuous_pathHolonomy (e := e) y
      (List.replicate L (μ, true)))).continuousOn).congr fun U _ ↦ ?_
  simp [barycentricBlockAverage, selfAdjoint.expUnitary_coe]

/-- **The domain of the block average (0.12) is gauge invariant**, for all small `r` and `ε`. -/
theorem eventually_gaugeTransform_mem_barycentricBlockAverageDomain_iff (e : ι → X) (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (u : X → unitary A)
      (U : LatticeLink X ι → unitary A) (y : X) (μ : ι),
        gaugeTransform LatticeLink.site (LatticeLink.target e) u U ∈
            barycentricBlockAverageDomain r ε e L y μ ↔
          U ∈ barycentricBlockAverageDomain r ε e L y μ := by
  filter_upwards [eventually_barycentricBlockLoop_gaugeTransform (A := A) e L] with r hr
  filter_upwards [hr] with ε hl u U y μ
  have hspec (n : ι → ℤ) (hn : n ∈ blockOffsets L) :
      spectrum ℂ ((barycentricBlockLoop r ε e L
        (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y μ n : unitary A) : A) =
          spectrum ℂ ((barycentricBlockLoop r ε e L U y μ n : unitary A) : A) := by
    rw [hl u U y μ n hn]
    exact spectrum.units_conjugate (u := Unitary.toUnits (u y))
  simp only [barycentricBlockAverageDomain, Set.mem_ofPred_eq,
    gaugeTransform_mem_smallContourSet_iff]
  exact ⟨fun h n hn ↦ ⟨(h n hn).1, (h n hn).2.1, hspec n hn ▸ (h n hn).2.2⟩,
    fun h n hn ↦ ⟨(h n hn).1, (h n hn).2.1, (hspec n hn).symm ▸ (h n hn).2.2⟩⟩

/-! ### Independence of the tolerances -/

/-- **The averaged contour variables do not depend on the tolerances**, uniformly in the lattice:
there is a set `G` of pairs `(r, ε)` containing, for all small `r`, all small `ε`
(`Filter.mem_curry_iff`), such that for any two pairs `(r, ε)`, `(r', ε')` of `G`, every offset
`n` of a finite set and every field whose contours with offset `n` from `y` carry transports
within `ε` and within `ε'` of each other, `𝐔(y, y + n)` is the same at both pairs
(`NormedSpace.exists_unitaryExpBarycenter_eq`). -/
theorem exists_contourBarycenter_eq (s : Finset (ι → ℤ)) :
    ∃ G ∈ (𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℝ)), ∀ p ∈ G, ∀ p' ∈ G, ∀ n ∈ s,
      ∀ (X : Type*) [AddCommGroup X] (e : ι → X) (U : LatticeLink X ι → unitary A) (y : X),
        U ∈ smallContourSet p.2 e y n → U ∈ smallContourSet p'.2 e y n →
          contourBarycenter p.1 p.2 e U y n = contourBarycenter p'.1 p'.2 e U y n := by
  choose G hG hGeq using fun n : ι → ℤ ↦
    exists_unitaryExpBarycenter_eq (A := A) (ι := contourFamily n)
  refine ⟨⋂ n ∈ s, G n, (Filter.biInter_finset_mem s).2 fun n _ ↦ hG n,
    fun p hp p' hp' n hn X _ e U y hU hU' ↦ ?_⟩
  exact hGeq n p (Set.mem_iInter₂.1 hp n hn) p' (Set.mem_iInter₂.1 hp' n hn) _ _ _
    (fun j k ↦ hU j j.2 k k.2) fun j k ↦ hU' j j.2 k k.2

/-- **The generator of the block average (0.12) does not depend on the tolerances** on its
domain, uniformly in the lattice: there is a set `G` of pairs `(r, ε)` containing, for all small
`r`, all small `ε`, such that for any two pairs of `G` and every field in the domain of (0.12) at
both, the generators agree. The loops of (0.12) read the averaged contour variables only
(`exists_contourBarycenter_eq`). -/
theorem exists_barycentricBlockAverageGenerator_eq (L : ℕ) :
    ∃ G ∈ (𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℝ)), ∀ p ∈ G, ∀ p' ∈ G,
      ∀ (X : Type*) [AddCommGroup X] (e : ι → X) (U : LatticeLink X ι → unitary A) (y : X)
        (μ : ι), U ∈ barycentricBlockAverageDomain p.1 p.2 e L y μ →
          U ∈ barycentricBlockAverageDomain p'.1 p'.2 e L y μ →
            barycentricBlockAverageGenerator p.1 p.2 e L U y μ =
              barycentricBlockAverageGenerator p'.1 p'.2 e L U y μ := by
  obtain ⟨G, hG, hGeq⟩ := exists_contourBarycenter_eq (A := A) (blockOffsets L : Finset (ι → ℤ))
  refine ⟨G, hG, fun p hp p' hp' X _ e U y μ hU hU' ↦ Finset.sum_congr rfl fun n hn ↦ ?_⟩
  rw [barycentricBlockLoop, barycentricBlockLoop,
    hGeq p hp p' hp' n hn X e U y (hU n hn).1 (hU' n hn).1,
    hGeq p hp p' hp' n hn X e U (y + L • e μ) (hU n hn).2.1 (hU' n hn).2.1]

/-- **The block average (0.12) does not depend on the tolerances** on its domain, uniformly in
the lattice (`exists_barycentricBlockAverageGenerator_eq`). -/
theorem exists_barycentricBlockAverage_eq (L : ℕ) :
    ∃ G ∈ (𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℝ)), ∀ p ∈ G, ∀ p' ∈ G,
      ∀ (X : Type*) [AddCommGroup X] (e : ι → X) (U : LatticeLink X ι → unitary A) (y : X)
        (μ : ι), U ∈ barycentricBlockAverageDomain p.1 p.2 e L y μ →
          U ∈ barycentricBlockAverageDomain p'.1 p'.2 e L y μ →
            barycentricBlockAverage p.1 p.2 e L U y μ =
              barycentricBlockAverage p'.1 p'.2 e L U y μ := by
  obtain ⟨G, hG, hGeq⟩ := exists_barycentricBlockAverageGenerator_eq (A := A) (ι := ι) L
  refine ⟨G, hG, fun p hp p' hp' X _ e U y μ hU hU' ↦ ?_⟩
  exact congrArg (· * pathHolonomy e U y (List.replicate L (μ, true)))
    (congrArg selfAdjoint.expUnitary (Subtype.ext (hGeq p hp p' hp' X e U y μ hU hU')))

end BarycentricDomain

/-! ### The renormalization transformation with the block average (0.12) -/

section BarycentricTransform

variable {L N : ℕ}

/-- **The domain of the block-averaging map (0.12) of the torus**: the domains of the block
averages of all coarse links. -/
def torusBarycentricBlockAverageDomain (r ε : ℝ) (L N : ℕ) :
    Set (LatticeLink (ι → ZMod (L * N)) ι → unitary A) :=
  ⋂ c : LatticeLink (ι → ZMod N) ι, barycentricBlockAverageDomain r ε (Pi.single · 1) L
    (torusBlockCenter L N c.site) c.dir

theorem eventually_isOpen_torusBarycentricBlockAverageDomain [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsOpen (torusBarycentricBlockAverageDomain (ι := ι) (A := A) r ε L N) := by
  filter_upwards [eventually_isOpen_barycentricBlockAverageDomain (A := A) (ι := ι)
    (Pi.single · (1 : ZMod (L * N))) L] with r hr
  filter_upwards [hr] with ε h
  exact isOpen_iInter_of_finite fun _ ↦ h _ _

/-- **The block-averaging map (0.12) of the torus is continuous on its domain**, for all small
`r` and `ε`. -/
theorem eventually_continuousOn_torusBarycentricBlockAverageMap :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ContinuousOn (torusBarycentricBlockAverageMap (ι := ι) (A := A) r ε L N)
        (torusBarycentricBlockAverageDomain r ε L N) := by
  filter_upwards [eventually_continuousOn_barycentricBlockAverage (A := A) (ι := ι)
    (Pi.single · (1 : ZMod (L * N))) L] with r hr
  filter_upwards [hr] with ε h
  exact continuousOn_pi.2 fun c ↦ (h _ _).mono (Set.iInter_subset _ c)

theorem eventually_gaugeTransform_mem_torusBarycentricBlockAverageDomain_iff :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (u : (ι → ZMod (L * N)) → unitary A)
      (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A),
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈
            torusBarycentricBlockAverageDomain r ε L N ↔
          U ∈ torusBarycentricBlockAverageDomain r ε L N := by
  filter_upwards [eventually_gaugeTransform_mem_barycentricBlockAverageDomain_iff (A := A)
    (ι := ι) (Pi.single · (1 : ZMod (L * N))) L] with r hr
  filter_upwards [hr] with ε h u U
  simp only [torusBarycentricBlockAverageDomain, Set.mem_iInter, h]

variable [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [NeZero L] [NeZero N]

/-- For all small `r` and `ε`, the domain of the block-averaging map (0.12) is measurable and the
map is almost everywhere measurable for every measure restricted to it. -/
theorem eventually_aemeasurable_torusBarycentricBlockAverageMap :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      MeasurableSet (torusBarycentricBlockAverageDomain (ι := ι) (A := A) r ε L N) ∧
        ∀ μ : Measure (LatticeLink (ι → ZMod (L * N)) ι → unitary A),
          AEMeasurable (torusBarycentricBlockAverageMap r ε L N)
            (μ.restrict (torusBarycentricBlockAverageDomain r ε L N)) := by
  filter_upwards [eventually_isOpen_torusBarycentricBlockAverageDomain (A := A) (ι := ι)
    (L := L) (N := N), eventually_continuousOn_torusBarycentricBlockAverageMap (A := A)
      (ι := ι) (L := L) (N := N)] with r ho hc
  filter_upwards [ho, hc] with ε ho hc
  exact ⟨ho.measurableSet, fun μ ↦ hc.aemeasurable ho.measurableSet⟩

/-- **The renormalization transformation with the block average (0.12)**: the image under the
block-averaging map (0.12) of the measure with density `ρ` with respect to `ν^L` on its domain
(`blockTransform`). -/
noncomputable def torusBarycentricBlockTransform (r ε : ℝ) (ν : Measure (unitary A)) (L N : ℕ)
    [NeZero L] [NeZero N] (ρ : (LatticeLink (ι → ZMod (L * N)) ι → unitary A) → ℝ≥0∞) :
    Measure (LatticeLink (ι → ZMod N) ι → unitary A) :=
  blockTransform ν (torusBarycentricBlockAverageDomain r ε L N)
    (torusBarycentricBlockAverageMap r ε L N) ρ

variable (ν : Measure (unitary A))

/-- **Expectations under the transformed measure** (0.13) with the block average (0.12): for all
small `r` and `ε`, `∫ F d(T^𝐔ρ) = ∫_D ρ (F ∘ M^𝐔) dν^L`. -/
theorem eventually_lintegral_torusBarycentricBlockTransform :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ {ρ : (LatticeLink (ι → ZMod (L * N)) ι → unitary A) → ℝ≥0∞}, Measurable ρ →
      ∀ {F : (LatticeLink (ι → ZMod N) ι → unitary A) → ℝ≥0∞}, Measurable F →
        ∫⁻ V, F V ∂torusBarycentricBlockTransform r ε ν L N ρ =
          ∫⁻ U in torusBarycentricBlockAverageDomain r ε L N,
            ρ U * F (torusBarycentricBlockAverageMap r ε L N U) ∂Measure.pi fun _ ↦ ν := by
  filter_upwards [eventually_aemeasurable_torusBarycentricBlockAverageMap (A := A) (ι := ι)
    (L := L) (N := N)] with r hr
  filter_upwards [hr] with ε h ρ hρ F hF
  exact lintegral_blockTransform ν (h.2 _) hρ hF

/-- **Gauge invariance of the renormalization transformation with the block average (0.12)**:
for all small `r` and `ε`, a left- and right-invariant `ν` and a gauge-invariant `ρ`, `T^𝐔ρ` is
invariant under every gauge transformation of the coarse torus. -/
theorem eventually_map_gaugeTransform_torusBarycentricBlockTransform [SigmaFinite ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ {ρ : (LatticeLink (ι → ZMod (L * N)) ι → unitary A) → ℝ≥0∞}, Measurable ρ →
      (∀ u U, ρ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        ρ U) → ∀ v : (ι → ZMod N) → unitary A,
        (torusBarycentricBlockTransform r ε ν L N ρ).map
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v) =
          torusBarycentricBlockTransform r ε ν L N ρ := by
  filter_upwards [eventually_aemeasurable_torusBarycentricBlockAverageMap (A := A) (ι := ι)
    (L := L) (N := N), eventually_gaugeTransform_mem_torusBarycentricBlockAverageDomain_iff
      (A := A) (ι := ι) (L := L) (N := N),
    eventually_torusBarycentricBlockAverageMap_gaugeTransform (A := A) (ι := ι) L N]
    with r hm hd hM
  filter_upwards [hm, hd, hM] with ε hm hd hM ρ hρ hρu v
  exact map_gaugeTransform_blockTransform ν (MonoidHom.id _) hm.1 (hm.2 _) hd hM hρ hρu v

/-- **Gauge fixing with averaged contour variables inside the renormalization transformation with
the block average (0.12)** (CMP 109 (0.12), (0.15)–(0.16)): for all small `r` and `ε`, a left-
and right-invariant probability `ν`, `f ≥ 0` with `z = ∫ f dν ≠ 0` and `ρ` invariant under the
gauge transformations equal to `1` at the block centres, multiplying `ρ` by `∏_x f (𝐔(y, x)) / z`
does not change `T^𝐔ρ`. -/
theorem eventually_torusBarycentricBlockTransform_prod_contourBarycenter_mul
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {f : unitary A → ℝ}, Measurable f →
      (∀ g, 0 ≤ f g) → ∫ g, f g ∂ν ≠ 0 →
      ∀ {ρ : (LatticeLink (ι → ZMod (L * N)) ι → unitary A) → ℝ≥0∞}, Measurable ρ →
      (∀ u : (ι → ZMod (L * N)) → unitary A, (∀ z, u (torusBlockCenter L N z) = 1) → ∀ U,
        ρ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = ρ U) →
      torusBarycentricBlockTransform r ε ν L N (fun U ↦ ENNReal.ofReal
          (∏ x ∈ (Finset.univ.image (torusBlockCenter L N))ᶜ,
            f (contourBarycenter r ε (Pi.single · (1 : ZMod (L * N))) U
              (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x)) /
                ∫ g, f g ∂ν) * ρ U) =
        torusBarycentricBlockTransform r ε ν L N ρ := by
  have hc := eventually_contourBarycenter_gaugeTransform (A := A)
    (Pi.single · (1 : ZMod (L * N))) (blockOffsets L : Finset (ι → ℤ))
  have hw := eventually_measurable_contourBarycenter (A := A)
    (Pi.single · (1 : ZMod (L * N))) (blockOffsets L : Finset (ι → ℤ))
  filter_upwards [hc, hw, eventually_aemeasurable_torusBarycentricBlockAverageMap (A := A)
    (ι := ι) (L := L) (N := N), eventually_gaugeTransform_mem_torusBarycentricBlockAverageDomain_iff
      (A := A) (ι := ι) (L := L) (N := N),
    eventually_torusBarycentricBlockAverageMap_gaugeTransform (A := A) (ι := ι) L N]
    with r hc hw hm hd hM
  filter_upwards [hc, hw, hm, hd, hM] with ε hc hw hm hd hM f hf hf₀ hz ρ hρ hρu
  refine blockTransform_prod_mul_of_covariant ν (MonoidHom.id _) hm.1 (hm.2 _) hd hM _
    (fun x ↦ hw _ (torusBlockOffset_mem_blockOffsets x) _) (fun u hu x _ U ↦ ?_) hf hf₀ hz hρ hρu
  rw [hc _ (torusBlockOffset_mem_blockOffsets x), hu, one_mul, sum_zsmul_single_one,
    torusBlockCenter_torusBlockIndex_add_torusBlockOffset]

end BarycentricTransform

end LatticeGauge

/-! ### Small plaquettes -/

namespace LatticeGauge

variable {X ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- **(0.12) in Bałaban's form on small plaquettes**: for all small `r` and `ε`, if every
plaquette holonomy is within `δ` of `1` and `(d L)² δ < ε`, every loop of (0.12) is
`𝐔(c₋, x) U([x, x']) 𝐔(x', c₊) U(-c)`. -/
theorem eventually_barycentricBlockLoop_eq_of_mem_smallPlaquetteSet [AddCommGroup X]
    (e : ι → X) (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ →
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ < ε → ∀ U ∈ smallPlaquetteSet (A := A) e δ,
        ∀ (y : X) (μ : ι), ∀ n ∈ blockOffsets L,
          barycentricBlockLoop r ε e L U y μ n =
            contourBarycenter r ε e U y n *
              pathHolonomy e U (y + ∑ ν, n ν • e ν) (List.replicate L (μ, true)) *
                contourBarycenter r ε e U (y + ∑ ν, n ν • e ν + L • e μ) (-n) *
                  (pathHolonomy e U y (List.replicate L (μ, true)))⁻¹ := by
  filter_upwards [eventually_barycentricBlockLoop_eq (A := A) e L] with r hr
  filter_upwards [hr] with ε h δ hδ hδε U hU y μ n hn
  exact h U y μ n hn fun Γ hΓ Γ' hΓ' ↦
    (norm_pathHolonomy_sub_le_of_mem_contourFamily (fun p ↦ (hU p).le) hδ hn hΓ hΓ' _).trans_lt
      hδε

/-- **Small plaquettes lie in the domain of the block average (0.12), uniformly in the lattice**:
for all small `r` and `ε`, if every plaquette holonomy is within `δ` of `1`, `(d L)² δ < ε` and
`((d + 1) L)² δ < 1 / 2`, the contours with each offset carry transports within `ε` of each other
and every loop of (0.12) is within `1` of the unit. The averaged contour variables are within
`1 / 4` of the transports along the contours (for small `r`), and the double-contour loop through
the same contour is within `((d + 1) L)² δ` of `1` (`norm_pathHolonomy_sub_le_of_perm`). The
thresholds are those of the barycenter (0.6) on the contour families and of `exp` near `0`, the
same on every lattice `X`. -/
theorem eventually_smallPlaquetteSet_subset_barycentricBlockAverageDomain_uniform (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ →
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ < ε →
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ < 1 / 2 → ∀ (X : Type*) [AddCommGroup X]
        (e : ι → X) (y : X) (μ : ι),
        smallPlaquetteSet (A := A) e δ ⊆ barycentricBlockAverageDomain r ε e L y μ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hexp : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ Z : A, ‖Z‖ < r → ‖NormedSpace.exp Z - 1‖ < 1 / 4 := by
    have h : Tendsto (fun Z : A ↦ NormedSpace.exp Z) (𝓝 0) (𝓝 1) := by
      simpa using (NormedSpace.exp_continuous (𝔸 := A)).tendsto 0
    obtain ⟨r₀, hr₀, hr⟩ := Metric.eventually_nhds_iff.1
      (h.eventually (Metric.ball_mem_nhds (1 : A) (by norm_num : (0 : ℝ) < 1 / 4)))
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr' Z hZ
    simpa [dist_eq_norm] using hr (y := Z) (by simpa using hZ.trans hr'.2)
  have hb : ∀ n ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (V : contourFamily n → unitary A) (d : unitary A),
        (∀ j k, ‖(V j : A) - V k‖ < ε) →
          IsExpBarycenter r (fun j ↦ (V j : A)) (unitaryExpBarycenter r ε V d) := fun n _ ↦ by
    filter_upwards [eventually_unitaryExpBarycenter (A := A) (ι := contourFamily n)] with r h
    filter_upwards [h] with ε h V d hV
    exact (h V d hV).1
  filter_upwards [hexp, eventually_eventually_all_finset _ hb] with r hexp hb
  filter_upwards [hb] with ε hb δ hδ hδε hδ2 X _ e y μ U hU n hn
  have hU' : ∀ p : LatticePlaquette X ι,
      ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ := fun p ↦ (hU p).le
  have hsmall (z : X) : U ∈ smallContourSet ε e z n := fun Γ hΓ Γ' hΓ' ↦
    (norm_pathHolonomy_sub_le_of_mem_contourFamily hU' hδ hn hΓ hΓ' z).trans_lt hδε
  refine ⟨hsmall y, hsmall _, spectrum_subset_slitPlane_of_norm_sub_one_lt ?_⟩
  set Γ₀ := axialWord (Finset.univ : Finset ι).toList n
  have hΓ₀ : Γ₀ ∈ contourFamily n := axialWord_mem_contourFamily n
  have hclose (z : X) : ‖((contourBarycenter r ε e U z n : unitary A) : A) -
      pathHolonomy e U z Γ₀‖ < 1 / 4 := by
    obtain ⟨Z, hZ, hUZ, -⟩ := hb n hn (fun Γ : contourFamily n ↦ pathHolonomy e U z Γ)
      (pathHolonomy e U z Γ₀) fun j k ↦ hsmall z j j.2 k k.2
    have h : ((pathHolonomy e U z Γ₀ : unitary A) : A) =
        NormedSpace.exp (Z ⟨Γ₀, hΓ₀⟩) * (contourBarycenter r ε e U z n : A) :=
      hUZ ⟨Γ₀, hΓ₀⟩
    rw [norm_sub_rev, h, show NormedSpace.exp (Z ⟨Γ₀, hΓ₀⟩) * (contourBarycenter r ε e U z n : A) -
      (contourBarycenter r ε e U z n : A) = (NormedSpace.exp (Z ⟨Γ₀, hΓ₀⟩) - 1) *
        (contourBarycenter r ε e U z n : A) by rw [sub_mul, one_mul],
      CStarRing.norm_mul_coe_unitary]
    exact hexp _ (hZ _)
  set B₁ := contourBarycenter r ε e U y n
  set B₂ := contourBarycenter r ε e U (y + L • e μ) n
  set a := pathHolonomy e U y Γ₀
  set b := pathHolonomy e U (y + L • e μ) Γ₀
  set h := pathHolonomy e U (y + ∑ ν, n ν • e ν) (List.replicate L (μ, true))
  set c := pathHolonomy e U y (List.replicate L (μ, true))
  have h₁ : ‖((B₁ * h * B₂⁻¹ * c⁻¹ : unitary A) : A) - ((a * h * B₂⁻¹ * c⁻¹ : unitary A) : A)‖ =
      ‖(B₁ : A) - a‖ := by
    have := CStarRing.norm_coe_unitary_mul_mul_sub 1 (h * B₂⁻¹ * c⁻¹) B₁ a
    simpa [mul_assoc] using this
  have h₂ : ‖((a * h * B₂⁻¹ * c⁻¹ : unitary A) : A) - ((a * h * b⁻¹ * c⁻¹ : unitary A) : A)‖ =
      ‖(b : A) - B₂‖ := by
    have := CStarRing.norm_coe_unitary_mul_mul_sub (a * h) c⁻¹ B₂⁻¹ b⁻¹
    rw [CStarRing.norm_coe_unitary_inv_sub_inv] at this
    rw [norm_sub_rev (b : A)]
    simpa [mul_assoc] using this
  have hlen : ((Γ₀ ++ List.replicate L (μ, true)).length : ℝ) ≤
      ((Fintype.card ι + 1) * L : ℕ) := by
    have := length_le_of_mem_contourFamily hn hΓ₀
    simp only [List.length_append, List.length_replicate]
    exact_mod_cast (by nlinarith : Γ₀.length + L ≤ (Fintype.card ι + 1) * L)
  have h₃ : ‖((a * h * b⁻¹ * c⁻¹ : unitary A) : A) - 1‖ ≤
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ := by
    have hah : a * h = pathHolonomy e U y (Γ₀ ++ List.replicate L (μ, true)) := by
      rw [pathHolonomy_append, pathEnd_of_mem_contourFamily hΓ₀]
    have hcb : c * b = pathHolonomy e U y (List.replicate L (μ, true) ++ Γ₀) := by
      rw [pathHolonomy_append, pathEnd_replicate]
    rw [show a * h * b⁻¹ * c⁻¹ = (a * h) * (c * b)⁻¹ by group, ← CStarRing.norm_coe_unitary_sub,
      hah, hcb]
    refine (norm_pathHolonomy_sub_le_of_perm hU' hδ List.perm_append_comm y).trans ?_
    gcongr
  have hc₁ := hclose y
  have hc₂ := hclose (y + L • e μ)
  rw [norm_sub_rev] at hc₂
  change ‖((B₁ * h * B₂⁻¹ * c⁻¹ : unitary A) : A) - 1‖ < 1
  calc ‖((B₁ * h * B₂⁻¹ * c⁻¹ : unitary A) : A) - 1‖
      ≤ ‖((B₁ * h * B₂⁻¹ * c⁻¹ : unitary A) : A) - ((a * h * B₂⁻¹ * c⁻¹ : unitary A) : A)‖ +
        (‖((a * h * B₂⁻¹ * c⁻¹ : unitary A) : A) - ((a * h * b⁻¹ * c⁻¹ : unitary A) : A)‖ +
          ‖((a * h * b⁻¹ * c⁻¹ : unitary A) : A) - 1‖) :=
        (norm_sub_le_norm_sub_add_norm_sub _ ((a * h * B₂⁻¹ * c⁻¹ : unitary A) : A) _).trans
          (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
    _ < 1 / 4 + (1 / 4 + 1 / 2) := by
        rw [h₁, h₂]
        gcongr
        exact h₃.trans_lt hδ2
    _ = 1 := by norm_num

/-- **Small plaquettes lie in the domain of the block average (0.12)**: for all small `r` and
`ε`, if every plaquette holonomy is within `δ` of `1`, `(d L)² δ < ε` and
`((d + 1) L)² δ < 1 / 2`, the field lies in the domain of every coarse link
(`eventually_smallPlaquetteSet_subset_barycentricBlockAverageDomain_uniform`). -/
theorem eventually_smallPlaquetteSet_subset_barycentricBlockAverageDomain [AddCommGroup X]
    (e : ι → X) (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ →
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ < ε →
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ < 1 / 2 → ∀ (y : X) (μ : ι),
        smallPlaquetteSet (A := A) e δ ⊆ barycentricBlockAverageDomain r ε e L y μ :=
  (eventually_smallPlaquetteSet_subset_barycentricBlockAverageDomain_uniform (A := A) (ι := ι)
    L).mono fun _ h ↦ h.mono fun _ h δ hδ hδε hδ2 ↦ h δ hδ hδε hδ2 X e

/-- **Small plaquettes lie in the domain of the block-averaging map (0.12) of the torus, uniformly
in the volume**: for all small `r` and `ε` (the same for every `N`). -/
theorem eventually_smallPlaquetteSet_subset_torusBarycentricBlockAverageDomain_uniform (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ →
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ < ε →
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ < 1 / 2 → ∀ N : ℕ,
        smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N)) : ι → ι → ZMod (L * N)) δ ⊆
          torusBarycentricBlockAverageDomain r ε L N := by
  filter_upwards [eventually_smallPlaquetteSet_subset_barycentricBlockAverageDomain_uniform
    (A := A) (ι := ι) L] with r hr
  filter_upwards [hr] with ε h δ hδ hδε hδ2 N U hU
  exact Set.mem_iInter.2 fun _ ↦
    h δ hδ hδε hδ2 (ι → ZMod (L * N)) (Pi.single · (1 : ZMod (L * N))) _ _ hU

/-- **Small plaquettes lie in the domain of the block-averaging map (0.12) of the torus**, for
all small `r` and `ε`. -/
theorem eventually_smallPlaquetteSet_subset_torusBarycentricBlockAverageDomain (L N : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ →
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ < ε →
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ < 1 / 2 →
        smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N)) : ι → ι → ZMod (L * N)) δ ⊆
          torusBarycentricBlockAverageDomain r ε L N :=
  (eventually_smallPlaquetteSet_subset_torusBarycentricBlockAverageDomain_uniform (A := A)
    (ι := ι) L).mono fun _ h ↦ h.mono fun _ h δ hδ hδε hδ2 ↦ h δ hδ hδε hδ2 N

end LatticeGauge
