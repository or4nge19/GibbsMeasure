/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartRadius
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningCovariance

/-!
# The pivot chart at a unitary gauge of the chart field

YM3_main.tex (upstream `5d883a6`), L38824–38843: "if `V` on a double block `𝖣_c` has a unitary
gauge `V^h = e^{iã}` with `sup |ã| ≤ ς_{0,c}`, the functions `f_V(B)` […] are holomorphic and
bounded by `1` for `sup |B| < r₁`, and vanish at `B = 0`", and the coefficient bounds of
II-41-50. PivotChartRadius proves them at `h = 1`; here at every unitary gauge `h` of the fine
sites, through the covariance of the complex branch under unitary gauges (W118's
`complexBlockAverage_gaugeTransform_unitary`, YM3 I-3-55) and the adjoint action `tracelessConj`
on `𝔰𝔩(n, ℂ)`.

* `mem_complexBlockAverageDomain_gaugeTransform_iff`: the domain `𝒪'_c` is invariant under unitary
  gauges, both ways.
* `oneStepConstraint_gaugeTransform`: **the chart is gauge covariant**,
  `f_{V^h}(Ad(h) B)(c) = Ad(h(c₋)) f_V(B)(c)` where `V` and `e^{iB} V` lie in `𝒪'_c`.
* `norm_tracelessConj_unitary`, `tracelessConj_star_tracelessConj`, `norm_tracelessConj_form`,
  `norm_toContinuousLinearMap_tracelessConj_le`: `Ad` of a unitary is an isometry of
  `𝔰𝔩(n, ℂ)` and of the forms, with inverse `Ad` of the adjoint.
* `oneStepConstraint_apply_of_gaugeTransform_eq_on`: **the chart where `V` has a unitary gauge
  `V^h = e^{iã}` on the double block `𝖣_c`** (L38826: "if `V` on a double block `𝖣_c` has a unitary
  gauge"): `f_V(B)(c) = Ad(h(c₋)⋆) f_{e^{iã}}(Ad(h) B)(c)` for `sup |ã|, sup |B| ≤ r_*` (the chart
  at `c` reads only `𝖣_c`).
* The hypotheses of II-41-50 at such a `V` (one gauge `h_c` and one `ã_c` per double block, with
  `sup |ã_c| ≤ ς_{0,c}`): `analyticOnNhd_oneStepConstraint_of_gaugeTransform`,
  `norm_oneStepConstraint_le_of_gaugeTransform` (`f_V` holomorphic and bounded by `1` on
  `sup |B| < r₁`), `pivotCoefficient_of_gaugeTransform_eq_on`
  (`m_c(V) = Ad(h(c₋)⋆) m_c(e^{iã}) Ad(h(b₀(c)₋))`),
  `isUnit_pivotCoefficient_and_norm_pivotInverse_le_of_gaugeTransform` (`L m_c(V)` invertible,
  `|H_V| ≤ 2L^{d-1}`), `oneStepDerivative_comp_pivotRightInverse_of_gaugeTransform`
  (`ℓ_V 𝗁_V = 1`).
* `pivotValue_pivotJacobian_bounds_of_gaugeTransform`: **(eq:potential-pivot-bounds) at the
  source's radius `r₁ = r_*/40` for every such `V`** (odd `L`, coarse side `≥ 3`, `d = 3`,
  `C_Q ≥ 1`). Witness of the gauge hypothesis: `exists_gaugeTransform_expField` (`V = e^{iã}`,
  `h = 1`, PivotChartRadius's case).

The block field of a configuration in `𝒬_{k+1}(Y; a_P°, a_P°, a_P°)` has such a gauge through the
comb gauge (II-41-62, L38926–38939): from the display (II-41-62) this is
`exists_gaugeTransform_expField_of_combGauge` (PivotChartComb); the display itself (I-27-82 on the
endpoint double-block towers) is owed (lgt Divergences YM3-STEP-PROGRAMME, R15-2).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric NormedSpace

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- **The domain `𝒪'_c` is invariant under unitary gauges** (YM3 I-3-55, L1139–1141), both ways
(`complexBlockAverage_gaugeTransform_unitary` at `h` and at `h⁻¹`). -/
theorem mem_complexBlockAverageDomain_gaugeTransform_iff
    (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {U : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {c : LatticeLink (ι → ZMod N) ι} :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
        U ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c ↔
      U ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c := by
  refine ⟨fun hU ↦ ?_, fun hU ↦ (complexBlockAverage_gaugeTransform_unitary h hU).1⟩
  have h1 := (complexBlockAverage_gaugeTransform_unitary h⁻¹ hU).1
  have e : (Unitary.toUnits ∘ h⁻¹ : (ι → ZMod (L * N)) → (Matrix n n ℂ)ˣ) =
      (Unitary.toUnits ∘ h)⁻¹ := funext fun x ↦ map_inv Unitary.toUnits (h x)
  rwa [e, gaugeTransform_inv_gaugeTransform] at h1

omit [NeZero L] [NeZero N] in
/-- **The one-step chart is gauge covariant** (YM3 I-3-55 at the relative average,
L31347–31349): for a unitary gauge `h` of the fine sites, if `V` and `e^{iB} V` lie in `𝒪'_c`,
`f_{V^h}(Ad(h) B)(c) = Ad(h(c₋)) f_V(B)(c)`, `(Ad(h) B)(l) = Ad(h(l₋)) B(l)`, `c₋` the centre of
the block of `c`. -/
theorem oneStepConstraint_gaugeTransform (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {B : Form ι n (ι → ZMod (L * N))}
    {c : LatticeLink (ι → ZMod N) ι} (hV : V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (hBV : expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
      complexBlockAverageDomain (Matrix n n ℂ) L N c) :
    oneStepConstraint L N (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V)
        (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (B l)) c =
      tracelessConj n (h (torusBlockCenter L N c.site) : Matrix n n ℂ)
        (oneStepConstraint L N V B c) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hf : (fun l ↦ expUnit (Complex.I • ((tracelessConj n (h l.site : Matrix n n ℂ) (B l) :
        tracelessSubmodule n) : Matrix n n ℂ)) * gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V l) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
        (expField (fun l ↦ (B l : Matrix n n ℂ)) * V) :=
    expField_tracelessConj_mul_gaugeTransform L h V B
  have hBV' := (complexBlockAverage_gaugeTransform_unitary h hBV).2
  have hV' := (complexBlockAverage_gaugeTransform_unitary h hV).2
  set gm := (Unitary.toUnits ∘ h) (torusBlockCenter L N c.site)
  set gp := (Unitary.toUnits ∘ h) (torusBlockCenter L N c.site +
    L • (Pi.single c.dir 1 : ι → ZMod (L * N)))
  have hratio : complexBlockAverage L N (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
          (expField (fun l ↦ (B l : Matrix n n ℂ)) * V)) c *
      (complexBlockAverage L N (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V) c)⁻¹ =
      gm * (complexBlockAverage L N (expField (fun l ↦ (B l : Matrix n n ℂ)) * V) c *
        (complexBlockAverage L N V c)⁻¹) * gm⁻¹ := by
    rw [hBV', hV']
    group
  have hv (B' : Form ι n (ι → ZMod (L * N))) (W : LatticeLink (ι → ZMod (L * N)) ι →
      (Matrix n n ℂ)ˣ) : (fun l ↦ expUnit (Complex.I • (B' l : Matrix n n ℂ)) * W l) =
        expField (fun l ↦ (B' l : Matrix n n ℂ)) * W := rfl
  rw [oneStepConstraint, oneStepConstraint, hf, hratio, hv, Units.val_mul, Units.val_mul,
    seriesLog_units_conj, ← smul_mul_assoc, ← mul_smul_comm, toTraceless_units_conj]
  rfl

/-! ### The adjoint action of a unitary on `𝔰𝔩(n, ℂ)` -/

omit [Fintype ι] [LinearOrder ι] [Nonempty n] [NeZero L] [NeZero N] in
/-- The native inverse of a unitary matrix is its adjoint (W118's `FlatAveragingRows` states the
same lemma at the same name, not yet in the carrier). -/
theorem ring_inverse_coe_unitary (u : unitary (Matrix n n ℂ)) :
    Ring.inverse (u : Matrix n n ℂ) = star (u : Matrix n n ℂ) := by
  have e : ((Unitary.toUnits u : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = u := rfl
  rw [← e, Ring.inverse_unit]
  rfl

omit [Fintype ι] [LinearOrder ι] [Nonempty n] [NeZero L] [NeZero N] in
/-- **The adjoint action of a unitary is an isometry** of `𝔰𝔩(n, ℂ)` (operator norm). -/
theorem norm_tracelessConj_unitary (u : unitary (Matrix n n ℂ)) (X : tracelessSubmodule n) :
    ‖tracelessConj n (u : Matrix n n ℂ) X‖ = ‖X‖ := by
  change ‖((tracelessConj n (u : Matrix n n ℂ) X : tracelessSubmodule n) : Matrix n n ℂ)‖ =
    ‖(X : Matrix n n ℂ)‖
  rw [coe_tracelessConj_apply, ring_inverse_coe_unitary, ← Unitary.coe_star,
    CStarRing.norm_coe_unitary_mul, CStarRing.norm_mul_coe_unitary]

omit [Fintype ι] [LinearOrder ι] [Nonempty n] [NeZero L] [NeZero N] in
/-- `Ad(u⋆) Ad(u) = 1` on `𝔰𝔩(n, ℂ)`. -/
theorem tracelessConj_star_tracelessConj (u : unitary (Matrix n n ℂ))
    (X : tracelessSubmodule n) :
    tracelessConj n (star (u : Matrix n n ℂ)) (tracelessConj n (u : Matrix n n ℂ) X) = X := by
  have hs : Ring.inverse (star (u : Matrix n n ℂ)) = (u : Matrix n n ℂ) := by
    have := ring_inverse_coe_unitary (star u)
    rwa [Unitary.coe_star, star_star] at this
  apply Subtype.ext
  rw [coe_tracelessConj_apply, coe_tracelessConj_apply, hs, ring_inverse_coe_unitary]
  simp only [← Matrix.mul_assoc, Unitary.star_mul_self_of_mem u.2, Matrix.one_mul]
  rw [Matrix.mul_assoc, Unitary.star_mul_self_of_mem u.2, Matrix.mul_one]

omit [Fintype ι] [LinearOrder ι] [Nonempty n] [NeZero L] [NeZero N] in
/-- `Ad(u) Ad(u⋆) = 1` on `𝔰𝔩(n, ℂ)`. -/
theorem tracelessConj_tracelessConj_star (u : unitary (Matrix n n ℂ)) (X : tracelessSubmodule n) :
    tracelessConj n (u : Matrix n n ℂ) (tracelessConj n (star (u : Matrix n n ℂ)) X) = X := by
  simpa using tracelessConj_star_tracelessConj (star u) X

omit [Fintype ι] [LinearOrder ι] [Nonempty n] [NeZero L] [NeZero N] in
/-- **The frame conjugation of a form is an isometry**: `sup |Ad(h) B| = sup |B|`. -/
theorem norm_tracelessConj_form {X : Type*} (h : X → unitary (Matrix n n ℂ))
    [Fintype (LatticeLink X ι)] (B : Form ι n X) :
    ‖(fun l : LatticeLink X ι ↦ tracelessConj n (h l.site : Matrix n n ℂ) (B l))‖ = ‖B‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun l ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l ↦ ?_)
  · rw [norm_tracelessConj_unitary]
    exact norm_le_pi_norm B l
  · have := norm_le_pi_norm (fun l : LatticeLink X ι ↦
      tracelessConj n (h l.site : Matrix n n ℂ) (B l)) l
    rwa [norm_tracelessConj_unitary] at this

/-! ### The chart at a unitary gauge of `e^{iã}` -/

/-- **The chart at a field gauge equivalent to `e^{iã}`** (L38826–38831): if `V^h = e^{iã}` with
`sup |ã| ≤ r_*` and `sup |B| ≤ r_*`, then `Ad(h(c₋)) f_V(B)(c) = f_{e^{iã}}(Ad(h) B)(c)`. -/
theorem tracelessConj_oneStepConstraint_of_gaugeTransform_eq
    (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {ã B : Form ι n (ι → ZMod (L * N))}
    (hVh : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Unitary.toUnits ∘ h) V = expField fun l ↦ (ã l : Matrix n n ℂ))
    (hã : ‖ã‖ ≤ averageLogRadius (Fintype.card ι) L)
    (hB : ‖B‖ ≤ averageLogRadius (Fintype.card ι) L) (c : LatticeLink (ι → ZMod N) ι) :
    tracelessConj n (h (torusBlockCenter L N c.site) : Matrix n n ℂ)
        (oneStepConstraint L N V B c) =
      oneStepConstraint L N (expField fun l ↦ (ã l : Matrix n n ℂ))
        (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (B l)) c := by
  have hB' : ‖(fun l : LatticeLink (ι → ZMod (L * N)) ι ↦
      tracelessConj n (h l.site : Matrix n n ℂ) (B l))‖ ≤ averageLogRadius (Fintype.card ι) L := by
    rwa [norm_tracelessConj_form]
  obtain ⟨hBE, hE, -, -⟩ := oneStepChart_bounds hã hB' c
  have hV : V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c := by
    rw [← mem_complexBlockAverageDomain_gaugeTransform_iff h, hVh]
    exact hE
  have hBV : expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
      complexBlockAverageDomain (Matrix n n ℂ) L N c := by
    rw [← mem_complexBlockAverageDomain_gaugeTransform_iff h,
      ← expField_tracelessConj_mul_gaugeTransform, hVh]
    exact hBE
  rw [← oneStepConstraint_gaugeTransform h hV hBV, hVh]

/-- **The chart on a double block where `V` is gauge equivalent to `e^{iã}`** (L38826–38831: "if
`V` on a double block `𝖣_c` has a unitary gauge `V^h = e^{iã}`"): if `V^h = e^{iã}` on the links
of `𝖣_c`, `sup |ã| ≤ r_*` and `sup |B| ≤ r_*`, then `f_V(B)(c) = Ad(h(c₋)⋆) f_{e^{iã}}(Ad(h) B)(c)`
(the chart at `c` reads only `𝖣_c`, `complexBlockAverage_congr`). -/
theorem oneStepConstraint_apply_of_gaugeTransform_eq_on
    (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {ã B : Form ι n (ι → ZMod (L * N))}
    {c : LatticeLink (ι → ZMod N) ι}
    (hVh : ∀ l ∈ doubleBlockLinks L N c, gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V l =
        expField (fun l ↦ (ã l : Matrix n n ℂ)) l)
    (hã : ‖ã‖ ≤ averageLogRadius (Fintype.card ι) L)
    (hB : ‖B‖ ≤ averageLogRadius (Fintype.card ι) L) :
    oneStepConstraint L N V B c =
      tracelessConj n (star (h (torusBlockCenter L N c.site) : Matrix n n ℂ))
        (oneStepConstraint L N (expField fun l ↦ (ã l : Matrix n n ℂ))
          (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (B l)) c) := by
  set V' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
    (Unitary.toUnits ∘ h)⁻¹ (expField fun l ↦ (ã l : Matrix n n ℂ)) with hV'
  have hV'h : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Unitary.toUnits ∘ h) V' = expField fun l ↦ (ã l : Matrix n n ℂ) := by
    have := gaugeTransform_inv_gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)⁻¹
        (expField fun l ↦ (ã l : Matrix n n ℂ))
    rwa [inv_inv] at this
  have hVV' : ∀ l ∈ doubleBlockLinks L N c, V l = V' l := fun l hl ↦ by
    have e := hVh l hl
    rw [gaugeTransform_apply] at e
    rw [hV', gaugeTransform_apply, ← e]
    simp only [Pi.inv_apply]
    group
  have hcongr : oneStepConstraint L N V B c = oneStepConstraint L N V' B c := by
    have e1 : complexBlockAverage L N
        (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) c =
        complexBlockAverage L N (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V' l) c :=
      complexBlockAverage_congr fun l h₁ h₂ ↦ by
        rw [hVV' l (mem_doubleBlockLinks.2 ⟨h₁, h₂⟩)]
    have e2 : complexBlockAverage L N V c = complexBlockAverage L N V' c :=
      complexBlockAverage_congr fun l h₁ h₂ ↦ hVV' l (mem_doubleBlockLinks.2 ⟨h₁, h₂⟩)
    simp only [oneStepConstraint]
    rw [e1, e2]
  rw [hcongr, ← tracelessConj_oneStepConstraint_of_gaugeTransform_eq h hV'h hã hB c,
    tracelessConj_star_tracelessConj]

/-! ### The hypotheses of II-41-50 at a gauged chart field -/

section Chart

variable {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {ρ : ℝ}

/-- **`f_V` is bounded by `1/20` on `sup |B| ≤ r_*`** if on every double block `V` has a unitary
gauge `V^h = e^{iã}` with `sup |ã| ≤ ρ ≤ r_*`. -/
theorem norm_oneStepConstraint_le_of_gaugeTransform
    (hloc : ∀ c : LatticeLink (ι → ZMod N) ι, ∃ (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
      (ã : Form ι n (ι → ZMod (L * N))), ‖ã‖ ≤ ρ ∧ ∀ l ∈ doubleBlockLinks L N c,
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
          V l = expField (fun l ↦ (ã l : Matrix n n ℂ)) l)
    (hρ : ρ ≤ averageLogRadius (Fintype.card ι) L) {B : Form ι n (ι → ZMod (L * N))}
    (hB : ‖B‖ ≤ averageLogRadius (Fintype.card ι) L) :
    ‖oneStepConstraint L N V B‖ ≤ 1 / 20 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun c ↦ ?_
  obtain ⟨h, ã, hã, hVh⟩ := hloc c
  have hã' := hã.trans hρ
  rw [oneStepConstraint_apply_of_gaugeTransform_eq_on h hVh hã' hB, ← Unitary.coe_star,
    norm_tracelessConj_unitary]
  refine (norm_le_pi_norm _ c).trans (norm_oneStepConstraint_expField_le hã' ?_)
  rwa [norm_tracelessConj_form]

/-- **`f_V` is holomorphic on `sup |B| < r₁`** (L38826–38829) for every `r₁ ≤ r_*` if on every
double block `V` has a unitary gauge `V^h = e^{iã}` with `sup |ã| ≤ ρ ≤ r_*`. -/
theorem analyticOnNhd_oneStepConstraint_of_gaugeTransform
    (hloc : ∀ c : LatticeLink (ι → ZMod N) ι, ∃ (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
      (ã : Form ι n (ι → ZMod (L * N))), ‖ã‖ ≤ ρ ∧ ∀ l ∈ doubleBlockLinks L N c,
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
          V l = expField (fun l ↦ (ã l : Matrix n n ℂ)) l)
    (hρ : ρ ≤ averageLogRadius (Fintype.card ι) L) {r₁ : ℝ}
    (hr₁ : r₁ ≤ averageLogRadius (Fintype.card ι) L) :
    AnalyticOnNhd ℂ (oneStepConstraint L N V) (ball 0 r₁) := by
  intro B₀ hB₀
  refine analyticAt_pi_iff.2 fun c ↦ ?_
  obtain ⟨h, ã, hã, hVh⟩ := hloc c
  have hã' := hã.trans hρ
  let Ψ : Form ι n (ι → ZMod (L * N)) →L[ℂ] Form ι n (ι → ZMod (L * N)) :=
    ContinuousLinearMap.pi fun l ↦ (LinearMap.toContinuousLinearMap
      (tracelessConj n (h l.site : Matrix n n ℂ))).comp (ContinuousLinearMap.proj l)
  have hΨ (B : Form ι n (ι → ZMod (L * N))) :
      Ψ B = fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (B l) := rfl
  let T : tracelessSubmodule n →L[ℂ] tracelessSubmodule n := LinearMap.toContinuousLinearMap
    (tracelessConj n (star (h (torusBlockCenter L N c.site) : Matrix n n ℂ)))
  have hB₀' : Ψ B₀ ∈ ball (0 : Form ι n (ι → ZMod (L * N))) r₁ := by
    rw [mem_ball_zero_iff, hΨ, norm_tracelessConj_form]
    exact mem_ball_zero_iff.1 hB₀
  have hE : AnalyticAt ℂ (fun B ↦ oneStepConstraint L N
      (expField fun l ↦ (ã l : Matrix n n ℂ)) B c) (Ψ B₀) :=
    analyticAt_pi_iff.1 (analyticOnNhd_oneStepConstraint_expField_ball hã' hr₁ _ hB₀') c
  have hg : AnalyticAt ℂ (fun B ↦ T (oneStepConstraint L N
      (expField fun l ↦ (ã l : Matrix n n ℂ)) (Ψ B) c)) B₀ :=
    (T.analyticAt _).comp (hE.comp (Ψ.analyticAt B₀))
  refine hg.congr ?_
  filter_upwards [isOpen_ball.mem_nhds hB₀] with B hB
  exact (oneStepConstraint_apply_of_gaugeTransform_eq_on h hVh hã'
    ((mem_ball_zero_iff.1 hB).le.trans hr₁)).symm

/-- **The pivot coefficient at a gauged chart field** (L38837): if `V^h = e^{iã}` on `𝖣_c` and
`sup |ã| ≤ r_*`, then `m_c(V) = Ad(h(c₋)⋆) m_c(e^{iã}) Ad(h(b₀(c)₋))`. Only the double block of
`c` enters: near `0` the `c`-component of `f_V` is `Ad(h(c₋)⋆) f_{e^{iã}}(Ad(h) ·)(c)`. -/
theorem pivotCoefficient_of_gaugeTransform_eq_on
    (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ)) {ã : Form ι n (ι → ZMod (L * N))}
    {c : LatticeLink (ι → ZMod N) ι}
    (hVh : ∀ l ∈ doubleBlockLinks L N c, gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V l =
        expField (fun l ↦ (ã l : Matrix n n ℂ)) l)
    (hã : ‖ã‖ ≤ averageLogRadius (Fintype.card ι) L) (D : tracelessSubmodule n) :
    pivotCoefficient L N V c D =
      tracelessConj n (star (h (torusBlockCenter L N c.site) : Matrix n n ℂ))
        (pivotCoefficient L N (expField fun l ↦ (ã l : Matrix n n ℂ)) c
          (tracelessConj n (h (pivotLink L N c).site : Matrix n n ℂ) D)) := by
  have hr0 := averageLogRadius_pos (Fintype.card ι) L
  let Ψ : Form ι n (ι → ZMod (L * N)) →L[ℂ] Form ι n (ι → ZMod (L * N)) :=
    ContinuousLinearMap.pi fun l ↦ (LinearMap.toContinuousLinearMap
      (tracelessConj n (h l.site : Matrix n n ℂ))).comp (ContinuousLinearMap.proj l)
  have hΨ (B : Form ι n (ι → ZMod (L * N))) :
      Ψ B = fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (B l) := rfl
  let T : tracelessSubmodule n →L[ℂ] tracelessSubmodule n := LinearMap.toContinuousLinearMap
    (tracelessConj n (star (h (torusBlockCenter L N c.site) : Matrix n n ℂ)))
  let pc : Form ι n (ι → ZMod N) →L[ℂ] tracelessSubmodule n :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
      tracelessSubmodule n) c
  set E := expField fun l ↦ (ã l : Matrix n n ℂ) with hEdef
  have hEd : HasFDerivAt (oneStepConstraint L N E) (oneStepDerivative L N E) (Ψ 0) := by
    rw [map_zero]
    exact hasFDerivAt_oneStepConstraint E ((analyticOnNhd_oneStepConstraint_expField_ball hã le_rfl)
      0 (mem_ball_self hr0)).differentiableAt
  have hg : HasFDerivAt (fun B ↦ T (pc (oneStepConstraint L N E (Ψ B))))
      (T.comp (pc.comp ((oneStepDerivative L N E).comp Ψ))) 0 :=
    T.hasFDerivAt.comp 0 (pc.hasFDerivAt.comp 0 (hEd.comp 0 Ψ.hasFDerivAt))
  have hgV : HasFDerivAt (fun B ↦ pc (oneStepConstraint L N V B))
      (T.comp (pc.comp ((oneStepDerivative L N E).comp Ψ))) 0 := by
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr0)] with B hB
    exact oneStepConstraint_apply_of_gaugeTransform_eq_on h hVh hã
      (mem_ball_zero_iff.1 hB).le
  have hV' : HasFDerivAt (fun B ↦ pc (oneStepConstraint L N V B))
      (pc.comp (oneStepDerivative L N V)) 0 :=
    hasFDerivAt_oneStepConstraint_apply V hgV.differentiableAt
  have heq := hV'.unique hgV
  have hsingle : Ψ (Pi.single (pivotLink L N c) D) =
      Pi.single (pivotLink L N c)
        (tracelessConj n (h (pivotLink L N c).site : Matrix n n ℂ) D) := by
    rw [hΨ]
    funext l
    by_cases hl : l = pivotLink L N c
    · subst hl
      simp
    · simp [Pi.single_eq_of_ne hl]
  have e1 := congrArg (fun F : Form ι n (ι → ZMod (L * N)) →L[ℂ] tracelessSubmodule n ↦
    F (Pi.single (pivotLink L N c) D)) heq
  simp only [ContinuousLinearMap.comp_apply, hsingle] at e1
  simp only [pivotCoefficient, oneStepLinearAverage, ContinuousLinearMap.comp_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.single_apply]
  change (L : ℂ)⁻¹ • pc (oneStepDerivative L N V (Pi.single (pivotLink L N c) D)) = _
  rw [e1, ← map_smul]
  rfl


omit [Fintype ι] [LinearOrder ι] [Nonempty n] [NeZero L] [NeZero N] in
/-- The adjoint action of a unitary has operator norm at most `1` on `𝔰𝔩(n, ℂ)`. -/
theorem norm_toContinuousLinearMap_tracelessConj_le (u : unitary (Matrix n n ℂ)) :
    ‖LinearMap.toContinuousLinearMap (tracelessConj n (u : Matrix n n ℂ))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ by
    rw [one_mul, LinearMap.coe_toContinuousLinearMap', norm_tracelessConj_unitary]

/-- **The coefficient bounds of II-41-50 at a gauged chart field** (L38837–38843): if on the
double block `𝖣_c` the field `V` has a unitary gauge `V^h = e^{iã}` with `sup |ã| ≤ ς_{0,c}`, then
for odd `L`, `L m_c(V)` is invertible and `|H_V| ≤ 2 L^{d-1}` (the printed `2L²` at `d = 3`):
`m_c(V)` is `m_c(e^{iã})` between two unitary adjoint actions
(`pivotCoefficient_of_gaugeTransform_eq_on`). -/
theorem isUnit_pivotCoefficient_and_norm_pivotInverse_le_of_gaugeTransform (hL : Odd L)
    (c : LatticeLink (ι → ZMod N) ι)
    (hloc : ∃ (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
      (ã : Form ι n (ι → ZMod (L * N))), ‖ã‖ ≤ pivotChartRadius (Fintype.card ι) L ∧
        ∀ l ∈ doubleBlockLinks L N c, gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V l =
            expField (fun l ↦ (ã l : Matrix n n ℂ)) l) :
    IsUnit ((L : ℂ) • pivotCoefficient L N V c) ∧
      ‖pivotInverse L N V c‖ ≤ 2 * ((L : ℝ) ^ Fintype.card ι / L) := by
  have hr0 := averageLogRadius_pos (Fintype.card ι) L
  have hςr : pivotChartRadius (Fintype.card ι) L ≤ averageLogRadius (Fintype.card ι) L :=
    (pivotChartRadius_le _ L).trans (by linarith)
  obtain ⟨h, ã, hã, hVh⟩ := hloc
  obtain ⟨⟨w, hw⟩, hn⟩ := isUnit_pivotCoefficient_and_norm_pivotInverse_le hL c hã
  set u₁ := h (torusBlockCenter L N c.site)
  set u₂ := h (pivotLink L N c).site
  let T := LinearMap.toContinuousLinearMap
    (tracelessConj n (star (u₁ : Matrix n n ℂ)))
  let T' := LinearMap.toContinuousLinearMap (tracelessConj n (u₁ : Matrix n n ℂ))
  let A := LinearMap.toContinuousLinearMap (tracelessConj n (u₂ : Matrix n n ℂ))
  let A' := LinearMap.toContinuousLinearMap
    (tracelessConj n (star (u₂ : Matrix n n ℂ)))
  let uT : (tracelessSubmodule n →L[ℂ] tracelessSubmodule n)ˣ :=
    ⟨T, T', ContinuousLinearMap.ext fun X ↦ tracelessConj_star_tracelessConj u₁ X,
      ContinuousLinearMap.ext fun X ↦ tracelessConj_tracelessConj_star u₁ X⟩
  let uA : (tracelessSubmodule n →L[ℂ] tracelessSubmodule n)ˣ :=
    ⟨A, A', ContinuousLinearMap.ext fun X ↦ tracelessConj_tracelessConj_star u₂ X,
      ContinuousLinearMap.ext fun X ↦ tracelessConj_star_tracelessConj u₂ X⟩
  have hm : (L : ℂ) • pivotCoefficient L N V c = ↑(uT * w * uA) := by
    refine ContinuousLinearMap.ext fun D ↦ ?_
    have hwD : (w : tracelessSubmodule n →L[ℂ] tracelessSubmodule n) (A D) =
        ((L : ℂ) • pivotCoefficient L N (expField fun l ↦ (ã l : Matrix n n ℂ)) c) (A D) := by
      rw [hw]
    change ((L : ℂ) • pivotCoefficient L N V c) D =
      T ((w : tracelessSubmodule n →L[ℂ] tracelessSubmodule n) (A D))
    rw [hwD, _root_.smul_apply, _root_.smul_apply,
      pivotCoefficient_of_gaugeTransform_eq_on h hVh (hã.trans hςr), ← map_smul]
    rfl
  refine ⟨hm ▸ (uT * w * uA).isUnit, ?_⟩
  have hinvE : pivotInverse L N (expField fun l ↦ (ã l : Matrix n n ℂ)) c = ↑w⁻¹ := by
    rw [pivotInverse, ← hw, Ring.inverse_unit]
  rw [pivotInverse, hm, Ring.inverse_unit, mul_inv_rev, mul_inv_rev, Units.val_mul,
    Units.val_mul]
  have hA' : ‖((uA⁻¹ : (tracelessSubmodule n →L[ℂ] tracelessSubmodule n)ˣ) :
      tracelessSubmodule n →L[ℂ] tracelessSubmodule n)‖ ≤ 1 :=
    norm_toContinuousLinearMap_tracelessConj_le (star u₂)
  have hT' : ‖((uT⁻¹ : (tracelessSubmodule n →L[ℂ] tracelessSubmodule n)ˣ) :
      tracelessSubmodule n →L[ℂ] tracelessSubmodule n)‖ ≤ 1 :=
    norm_toContinuousLinearMap_tracelessConj_le u₁
  rw [hinvE] at hn
  calc ‖((uA⁻¹ : (tracelessSubmodule n →L[ℂ] tracelessSubmodule n)ˣ) :
          tracelessSubmodule n →L[ℂ] tracelessSubmodule n) * (↑w⁻¹ * ↑uT⁻¹)‖
      ≤ ‖((uA⁻¹ : (tracelessSubmodule n →L[ℂ] tracelessSubmodule n)ˣ) :
          tracelessSubmodule n →L[ℂ] tracelessSubmodule n)‖ * (‖(↑w⁻¹ :
          tracelessSubmodule n →L[ℂ] tracelessSubmodule n)‖ * ‖((uT⁻¹ :
          (tracelessSubmodule n →L[ℂ] tracelessSubmodule n)ˣ) :
          tracelessSubmodule n →L[ℂ] tracelessSubmodule n)‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (2 * ((L : ℝ) ^ Fintype.card ι / L) * 1) := by
        gcongr
    _ = 2 * ((L : ℝ) ^ Fintype.card ι / L) := by ring


/-- **`ℓ_V 𝗁_V = 1` at a gauged chart field** (II-41-50, L38842): if on every double block `V`
has a unitary gauge `V^h = e^{iã}` with `sup |ã| ≤ ς_{0,c}`, odd `L` and coarse side `≥ 3`. -/
theorem oneStepDerivative_comp_pivotRightInverse_of_gaugeTransform (hL : Odd L) (hN : 3 ≤ N)
    (hloc : ∀ c : LatticeLink (ι → ZMod N) ι, ∃ (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
      (ã : Form ι n (ι → ZMod (L * N))), ‖ã‖ ≤ pivotChartRadius (Fintype.card ι) L ∧
        ∀ l ∈ doubleBlockLinks L N c, gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V l =
            expField (fun l ↦ (ã l : Matrix n n ℂ)) l) :
    (oneStepDerivative L N V).comp (pivotRightInverse L N V) = ContinuousLinearMap.id ℂ _ :=
  oneStepDerivative_comp_pivotRightInverse hL hN V
    fun c ↦ (isUnit_pivotCoefficient_and_norm_pivotInverse_le_of_gaugeTransform hL c (hloc c)).1

/-- **(eq:potential-pivot-bounds) at the source's radius for a gauged chart field**
(L38947–38956, `r₁ = r_*/40`, L38824; `C_P = max{C_Q, 2L²/r₁}`, `r_P° = r₃/(2C_P)`, II-41-44):
if on every double block `𝖣_c` the field `V` has a unitary gauge `V^h = e^{iã}` with
`sup |ã| ≤ ς_{0,c}` (L38826–38829), odd `L`, coarse side `≥ 3`, `d = 3` and `C_Q ≥ 1`, then
`α = sup |𝒜| < r_P°` gives `|β_c| ≤ 2C_Pα ≤ 1` and `|𝖩𝖻_c| ≤ α/(4r_P°) < 1/4`. Every hypothesis of
II-41-50 is discharged (`analyticOnNhd_oneStepConstraint_of_gaugeTransform`,
`norm_oneStepConstraint_le_of_gaugeTransform`,
`isUnit_pivotCoefficient_and_norm_pivotInverse_le_of_gaugeTransform`). -/
theorem pivotValue_pivotJacobian_bounds_of_gaugeTransform (hL : Odd L) (hN : 3 ≤ N)
    (hd : Fintype.card ι = 3)
    (hloc : ∀ c : LatticeLink (ι → ZMod N) ι, ∃ (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
      (ã : Form ι n (ι → ZMod (L * N))), ‖ã‖ ≤ pivotChartRadius (Fintype.card ι) L ∧
        ∀ l ∈ doubleBlockLinks L N c, gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V l =
            expField (fun l ↦ (ã l : Matrix n n ℂ)) l)
    {r₁ s₃ ρ₃ CQ CP rP : ℝ} (hr₁ : r₁ = averageLogRadius (Fintype.card ι) L / 40)
    (hs₃ : s₃ = r₁ ^ 2 / (32 * (L : ℝ) ^ 2)) (hρ₃ : ρ₃ = s₃ / (4 * (L : ℝ) ^ 2))
    (hCP : CP = max CQ (2 * (L : ℝ) ^ 2 / r₁)) (hrP : rP = s₃ / 2 / (2 * CP)) (hCQ : 1 ≤ CQ)
    {𝒜 : NonpivotField ι n L N} (h𝒜 : ‖𝒜‖ < rP) (c : LatticeLink (ι → ZMod N) ι) :
    ‖pivotValue L N V 𝒜 c‖ ≤ 2 * CP * ‖𝒜‖ ∧ 2 * CP * ‖𝒜‖ ≤ 1 ∧
      ‖pivotJacobian L N V 𝒜 c‖ ≤ ‖𝒜‖ / (4 * rP) ∧ ‖𝒜‖ / (4 * rP) < 1 / 4 := by
  have hr0 := averageLogRadius_pos (Fintype.card ι) L
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hςr : pivotChartRadius (Fintype.card ι) L ≤ averageLogRadius (Fintype.card ι) L :=
    (pivotChartRadius_le _ L).trans (by linarith)
  have hr₁le : r₁ ≤ averageLogRadius (Fintype.card ι) L := by rw [hr₁]; linarith
  have hL3 : 2 * ((L : ℝ) ^ Fintype.card ι / L) = 2 * (L : ℝ) ^ 2 := by
    rw [hd, pow_succ, mul_div_assoc, div_self hL0.ne', mul_one]
  exact pivotValue_pivotJacobian_bounds_averageLogRadius hL hN V hr₁ hs₃ hρ₃ hCP hrP
    (analyticOnNhd_oneStepConstraint_of_gaugeTransform hloc hςr hr₁le)
    (fun B hB ↦ (norm_oneStepConstraint_le_of_gaugeTransform hloc hςr
      ((mem_ball_zero_iff.1 hB).le.trans hr₁le)).trans (by norm_num))
    (fun c ↦ (isUnit_pivotCoefficient_and_norm_pivotInverse_le_of_gaugeTransform hL c
      (hloc c)).1)
    (fun c ↦ (isUnit_pivotCoefficient_and_norm_pivotInverse_le_of_gaugeTransform hL c
      (hloc c)).2.trans hL3.le)
    hCQ h𝒜 c


omit [Nonempty n] in
/-- **Witness of the gauge hypothesis**: a field `e^{iã}` with `sup |ã| ≤ ρ` has on every double
block the unitary gauge `h = 1` to itself. -/
theorem exists_gaugeTransform_expField {ρ : ℝ} {ã : Form ι n (ι → ZMod (L * N))} (hã : ‖ã‖ ≤ ρ)
    (c : LatticeLink (ι → ZMod N) ι) :
    ∃ (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ)) (ã' : Form ι n (ι → ZMod (L * N))),
      ‖ã'‖ ≤ ρ ∧ ∀ l ∈ doubleBlockLinks L N c, gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
          (expField fun l ↦ (ã l : Matrix n n ℂ)) l = expField (fun l ↦ (ã' l : Matrix n n ℂ)) l :=
  ⟨1, ã, hã, fun l _ ↦ by
    have e : (Unitary.toUnits ∘ (1 : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))) = 1 :=
      funext fun _ ↦ map_one _
    rw [e, gaugeTransform_one]⟩

end Chart

end LatticeGauge.LargeField
