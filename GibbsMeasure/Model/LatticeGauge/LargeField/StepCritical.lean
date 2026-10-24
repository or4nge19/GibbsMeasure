/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldStep
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageChart

/-!
# The critical configurations of the first step

The window `smallFieldWindow` of the small-field step (CMP 109 (2.9)) reads the critical
configurations `crit` (CMP 109 (2.2)–(2.3), `IsStepCritical`): for every coarse field with a
minimal configuration, the image under `M^k` of one, in the contour gauge (all averaged contour
variables `1`). `IsStepCritical` asks no measurability, and does not say which minimiser. This file
identifies `crit` at the first step `k = 0` near the flat field (research note RS12, leaf J2).

* **The contour gauge** (`contourGauge`, `contourGaugeFix`): the transformation equal to the
  averaged contour variable `𝐔(y, x)(U)` off the block centres and `1` at them. It keeps the block
  average, the Wilson action and the small-field set; after it every averaged contour variable is
  `1` (`eventually_contourBarycenter_contourGaugeFix`); it is measurable
  (`eventually_measurable_contourGaugeFix`); a gauge transform of `B`, `1` at the centres, in the
  contour gauge is the contour gauge of `B` (`eventually_eq_contourGaugeFix`). All for small
  tolerances `r`, `ε` of the barycenter.
* **The selected background** (`selectedBackground`): `exp (i Z(X))` linkwise, `Z(X)` the
  axial-gauge background field of the coarse `𝔰𝔲(n)` field `X` (`chartBackground`, as in the local
  fibre chart `BlockAverageChart.lean`). Near the flat field it minimises the Wilson action among
  the fields with small plaquettes and block average `exp (i X)`, every minimiser being a gauge
  transform of it (`eventually_selectedBackground_isMin`, CMP 102 Theorem 1 for `SU(n)`, the
  carrier's `IsSpecialUnitaryBackgroundFieldChart.eventually_isMinOn_gaugeTransform`).
* **Critical configurations exist at every step** (`eventually_exists_isStepCritical`): the
  contour gauge of `M^k U` for a minimal `U` is `M^k` of a minimal configuration, by gauge
  invariance of the Wilson action and of the small-field set of every level
  (`levelWilsonAction_gaugeTransform`, `gaugeTransform_mem_levelSmallFieldSet_iff`) and gauge
  covariance of `M^k` along the iterated block centres (`levelAverage_gaugeTransform`,
  `levelCenter`, lifted by `levelIndex`). The choice off the flat field is `Classical.choose`.
* **The first step** (`eventually_isMinimalConfiguration_iff`): for `2 (d + 1)² ε₀ < 1`, near the
  flat field a field is a minimal configuration of `exp (i X)` on the small-field set (1.2) at
  spacing `L⁻¹`, in the contour gauge, iff it is the contour gauge of the selected background.
  On a level of the tower (`isMinimalConfiguration_levelAverage_zero_iff`: the normalised Wilson
  action is `n⁻¹` times the plaquette action) this gives **J2 at `k = 0`**
  (`eventually_isStepCritical_zero`): critical configurations exist, and on the open
  neighbourhood `A = {exp (i X) : ‖X‖ < δ}` of the flat coarse field every choice of them equals
  the measurable map `crit₀` (the contour gauge of the selected background read through a
  measurable logarithm, `eventually_exists_measurable_log`). The window is therefore Borel on
  `M⁻¹(A)`, whatever `crit` is chosen.

**Not here.** For `k ≥ 1` the identification of `crit W = M^k(U_{k+1}(W))` near the flat field
needs the minimiser on `k + 1` levels, the multi-step background field (CMP 102b), which is not in
the carrier; only existence is proved. Off `A` (large coarse fields, or
coarse fields with non-trivial holonomies) the minimisers are not identified; a Borel totalisation
there needs a measurable selection theorem, not in Mathlib.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### The flat field and the normalised Wilson action -/

/-- **The flat field is small**: for `0 < ε₀` and `0 < η` the field `1` lies in the small-field
set. -/
theorem one_mem_smallFieldSet {X ι A : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] (e : ι → X) (proj : A →L[ℂ] A) {ε₀ η : ℝ} (hε₀ : 0 < ε₀) (hη : 0 < η) :
    (1 : LatticeLink X ι → unitary A) ∈ smallFieldSet e proj ε₀ η := by
  have h0 : imaginaryPart (1 : A) = 0 := imaginaryPart_eq_zero_iff.2 (IsSelfAdjoint.one A)
  refine ⟨fun q ↦ ?_, fun l ↦ ?_⟩
  · simp only [plaquetteHolonomy_eq_pathHolonomy, pathHolonomy_one, OneMemClass.coe_one,
      sub_self, norm_zero]
    positivity
  · simp [current, pathHolonomy_one, h0, hε₀]

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The Wilson action with the normalised trace** (CMP 109 (0.2)) of a level is `n⁻¹` times the
plaquette action `∑_p Re Tr (1 - U(∂p))`. -/
theorem levelWilsonAction_eq [Nonempty n] {m : ℕ} (U : LevelField ι n L N m) :
    levelWilsonAction U = (Fintype.card n : ℝ)⁻¹ * plaquetteAction (Pi.single · 1)
      (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ (toUnitaryLevelField U) := by
  rw [levelWilsonAction, EffectiveActionData.plaquetteAction, plaquetteAction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [normalizedWilsonEnergy_eq]
  congr 1
  have h1 : wilsonEnergy (ContinuousMonoidHom.id (Matrix.unitaryGroup n ℂ))
      (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p) = (Fintype.card n : ℝ) -
        (((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ).trace).re := rfl
  rw [h1]
  simp [traceCLM, Matrix.trace_sub, Matrix.trace_one]

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- The image in `U(n)` of a gauge transform of a field of a level. -/
theorem toUnitaryLevelField_gaugeTransform {j : ℕ}
    (u : (ι → ZMod (towerSize L N j)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N j) :
    toUnitaryLevelField (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Matrix.specialUnitaryGroup.toUnitary ∘ u) (toUnitaryLevelField U) := by
  funext l
  simp [toUnitaryLevelField, gaugeTransform_apply, map_mul, map_inv]

omit [NeZero L] [NeZero N] in
/-- **The small-field set of a level is gauge invariant.** -/
theorem gaugeTransform_mem_levelSmallFieldSet_iff {ε₀ : ℝ} {p j : ℕ}
    (u : (ι → ZMod (towerSize L N j)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N j) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈
        levelSmallFieldSet L N ε₀ p ↔ U ∈ levelSmallFieldSet L N ε₀ p := by
  simp only [levelSmallFieldSet, Set.mem_preimage, toUnitaryLevelField_gaugeTransform]
  exact gaugeTransform_mem_smallFieldSet_iff Matrix.tracelessPartCLM_unitary_conj _ _

/-- **The Wilson action of a level is gauge invariant.** -/
theorem levelWilsonAction_gaugeTransform {j : ℕ}
    (u : (ι → ZMod (towerSize L N j)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N j) :
    levelWilsonAction (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      levelWilsonAction U := by
  simp only [levelWilsonAction, EffectiveActionData.plaquetteAction,
    toUnitaryLevelField_gaugeTransform, plaquetteHolonomy_gaugeTransform]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [normalizedWilsonEnergy, Submonoid.coe_mul, Function.comp_apply]
  rw [Matrix.trace_mul_comm, ← mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel,
    OneMemClass.coe_one, one_mul]

end LatticeGauge

namespace LatticeGauge.LargeField

section ContourGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

open Classical in
variable (L N) in
/-- **The contour gauge transformation** of a special unitary field `U`: at a site `x` which is
not a block centre the averaged contour variable `𝐔(y, x)(U)` from the centre `y` of its block,
`1` at the block centres. -/
noncomputable def contourGauge (r ε : ℝ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ :=
  fun x ↦ if x ∈ Set.range (torusBlockCenter L N) then 1 else
    specialUnitaryContourBarycenter r ε U (torusBlockCenter L N (torusBlockIndex L N x))
      (torusBlockOffset L N x)

variable (L N) in
/-- **The contour gauge** (CMP 109 (2.3), `G = 0`) of a special unitary field: its transform by
`contourGauge`, `1` at the block centres. -/
noncomputable def contourGaugeFix (r ε : ℝ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ :=
  gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (contourGauge L N r ε U) U

omit [NeZero L] in
@[simp]
theorem contourGauge_torusBlockCenter (r ε : ℝ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) (z : ι → ZMod N) :
    contourGauge L N r ε U (torusBlockCenter L N z) = 1 := by
  simp [contourGauge]

omit [NeZero L] in
theorem contourGauge_of_not_mem (r ε : ℝ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    {x : ι → ZMod (L * N)} (hx : x ∉ Set.range (torusBlockCenter L N)) :
    contourGauge L N r ε U x = specialUnitaryContourBarycenter r ε U
      (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) := by
  simp [contourGauge, hx]

/-- **The contour gauge keeps the block average.** -/
theorem torusSpecialUnitaryBlockAverageMap_contourGaugeFix (r ε : ℝ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    torusSpecialUnitaryBlockAverageMap L N (contourGaugeFix L N r ε U) =
      torusSpecialUnitaryBlockAverageMap L N U := by
  rw [contourGaugeFix, torusSpecialUnitaryBlockAverageMap_gaugeTransform]
  funext c
  simp

/-- **The contour gauge keeps the Wilson action.** -/
theorem plaquetteAction_contourGaugeFix (r ε : ℝ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
        Finset.univ (toUnitaryField (contourGaugeFix L N r ε U)) =
      plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
        Finset.univ (toUnitaryField U) :=
  plaquetteAction_toUnitaryField_gaugeTransform _ U

/-- A site is the centre of its block plus the offset, as a sum of multiples of the unit
vectors. -/
theorem torusBlockCenter_add_sum_zsmul (x : ι → ZMod (L * N)) :
    torusBlockCenter L N (torusBlockIndex L N x) +
      ∑ μ, torusBlockOffset L N x μ • (Pi.single μ 1 : ι → ZMod (L * N)) = x := by
  rw [sum_zsmul_single_one]
  exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x

/-- **The averaged contour variables in the contour gauge are `1`** (CMP 109 (2.3)), for all
small `r`, `ε`: off the block centres, `𝐔(y, x)(u U) = 𝐔(y, x)(U) 𝐔(y, x)(U)⁻¹`. -/
theorem eventually_contourBarycenter_contourGaugeFix :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
        (x : ι → ZMod (L * N)), x ∉ Set.range (torusBlockCenter L N) →
        specialUnitaryContourBarycenter r ε (contourGaugeFix L N r ε U)
          (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) = 1 := by
  filter_upwards [eventually_specialUnitaryContourBarycenter_gaugeTransform (ι := ι) (n := n)
    (L := L) (N := N) (Finset.univ.image (torusBlockOffset L N))] with r hr
  filter_upwards [hr] with ε hε U x hx
  rw [contourGaugeFix, hε _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)),
    torusBlockCenter_add_sum_zsmul, contourGauge_torusBlockCenter,
    contourGauge_of_not_mem r ε U hx]
  simp

/-- **A gauge transform of `B` in the contour gauge is the contour gauge of `B`**, for all small
`r`, `ε`: a transformation equal to `1` at the block centres after which the averaged contour
variables are `1` is `contourGauge`. -/
theorem eventually_eq_contourGaugeFix :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (B : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
        (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ),
        (∀ z, u (torusBlockCenter L N z) = 1) →
        (∀ x ∉ Set.range (torusBlockCenter L N), specialUnitaryContourBarycenter r ε
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u B)
            (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) = 1) →
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u B =
          contourGaugeFix L N r ε B := by
  filter_upwards [eventually_specialUnitaryContourBarycenter_gaugeTransform (ι := ι) (n := n)
    (L := L) (N := N) (Finset.univ.image (torusBlockOffset L N))] with r hr
  filter_upwards [hr] with ε hε B u hu hc
  have hu' : u = contourGauge L N r ε B := by
    funext x
    by_cases hx : x ∈ Set.range (torusBlockCenter L N)
    · obtain ⟨z, rfl⟩ := hx
      rw [hu, contourGauge_torusBlockCenter]
    · have h := hc x hx
      rw [hε _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)), torusBlockCenter_add_sum_zsmul, hu,
        one_mul, mul_inv_eq_one] at h
      rw [contourGauge_of_not_mem r ε B hx]
      exact h.symm
  rw [hu', contourGaugeFix]

/-- **The contour gauge is measurable**, for all small `r`, `ε`. -/
theorem eventually_measurable_contourGaugeFix :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Measurable (contourGaugeFix (ι := ι) (n := n) L N r ε) := by
  filter_upwards [eventually_measurable_specialUnitaryContourBarycenter (ι := ι) (n := n)
    (L := L) (N := N) (Finset.univ.image (torusBlockOffset L N))] with r hr
  filter_upwards [hr] with ε hε
  have hu (x : ι → ZMod (L * N)) : Measurable fun U : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ ↦ contourGauge L N r ε U x := by
    by_cases hx : x ∈ Set.range (torusBlockCenter L N)
    · simp only [contourGauge, hx, ↓reduceIte]
      exact measurable_const
    · simp only [contourGauge, hx, ↓reduceIte]
      exact hε _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)) _
  refine measurable_pi_iff.2 fun l ↦ ?_
  simp only [contourGaugeFix, gaugeTransform_apply]
  exact ((hu _).mul (measurable_pi_apply l)).mul (hu _).inv

end ContourGauge

/-! ### The selected background -/

section Background

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

open Matrix.specialUnitaryGroup

variable (n L N o) in
/-- **The selected background** of an `𝔰𝔲(n)`-valued coarse field `X`: linkwise `exp (i Z)`, `Z`
the `𝔰𝔲(n)` part of the axial-gauge background field of `X` (`chartBackground`). -/
noncomputable def selectedBackground
    (X : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n) :
    LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ :=
  fun l ↦ expI (lieProj n _ (chartBackground n L N o (lieIncl n _ X)) l)

theorem continuousAt_selectedBackground (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ContinuousAt (selectedBackground n L N o) 0 :=
  continuousAt_pi.2 fun l ↦ continuous_expI.continuousAt.comp
    ((continuous_apply l).continuousAt.comp ((lieProj n _).continuous.continuousAt.comp
      ((analyticAt_chartBackground ho ho').continuousAt.comp_of_eq
        (lieIncl n _).continuous.continuousAt (map_zero _))))

theorem selectedBackground_zero (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    selectedBackground n L N o 0 = 1 := by
  funext l
  apply Subtype.ext
  simp [selectedBackground, chartBackground_zero ho ho']

/-- **The selected background is the minimiser up to gauge** (CMP 102, Theorem 1 for `SU(n)`,
`IsSpecialUnitaryBackgroundFieldChart.eventually_isMinOn_gaugeTransform`): for `X` near `0` its
block average is `exp (i X)`, and among the special unitary fields with every plaquette within
`ε` of `1` and block average `exp (i X)` it minimises the Wilson action, every minimiser being a
gauge transform of it by a transformation equal to `1` at the block centres. -/
theorem eventually_selectedBackground_isMin (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ε : ℝ}
    (hε : 0 < ε) (hεL : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * ε) < 1) :
    ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n),
      torusSpecialUnitaryBlockAverageMap L N (selectedBackground n L N o X) =
        (fun c ↦ expI (X c)) ∧
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ ε) →
        torusSpecialUnitaryBlockAverageMap L N U = (fun c ↦ expI (X c)) →
        plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
            Finset.univ (toUnitaryField (selectedBackground n L N o X)) ≤
          plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
            Finset.univ (toUnitaryField U) ∧
        (plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
            Finset.univ (toUnitaryField U) =
          plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
            Finset.univ (toUnitaryField (selectedBackground n L N o X)) →
          ∃ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
            (∀ z, u (torusBlockCenter L N z) = 1) ∧
            U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
              (selectedBackground n L N o X)) := by
  have hψ := isSpecialUnitaryBackgroundFieldChart_specialUnitaryBackgroundField (n := n)
    (L := L) (N := N) ho ho'
  have hφ : Tendsto (fun X : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n ↦
      tracelessProj n _ (lieIncl n _ X)) (𝓝 0) (𝓝 0) := by
    have h := ((tracelessProj n (LatticeLink (ι → ZMod N) ι)).continuous.comp
      (lieIncl n (LatticeLink (ι → ZMod N) ι)).continuous).tendsto 0
    simpa [Function.comp_def] using h
  filter_upwards [hφ.eventually (hψ.eventually_isMinOn ho ho' hε hεL),
    hφ.eventually (hψ.eventually_isMinOn_gaugeTransform ho ho' hε hεL)] with X h1 h2
  have hmem := lieIncl_mem_tracelessFields X
  have hb : tracelessProj n _ (lieIncl n _ X) = ⟨_, hmem⟩ := tracelessProj_of_mem hmem
  have hbs : fieldStar ((tracelessProj n _ (lieIncl n _ X) :
      tracelessFields n (LatticeLink (ι → ZMod N) ι)) : LatticeLink (ι → ZMod N) ι →
        Matrix n n ℂ) = tracelessProj n _ (lieIncl n _ X) := by
    rw [hb]
    exact fieldStar_lieIncl X
  obtain ⟨hZ, hBK, -⟩ := h1 hbs
  obtain ⟨_, hmin⟩ := h2 hbs
  have hW : specialUnitaryField _ hbs (tracelessProj n _ (lieIncl n _ X)).2 =
      fun c ↦ expI (X c) := by
    funext c
    apply Subtype.ext
    simp [hb]
  have hB : specialUnitaryField _ hZ (coe_mem_tracelessFields o _) =
      selectedBackground n L N o X := by
    funext l
    apply Subtype.ext
    have h := congrFun (lieIncl_lieProj hZ (coe_mem_tracelessFields o _)) l
    simp only [coe_specialUnitaryField, selectedBackground, coe_expI]
    rw [← lieIncl_apply]
    exact congrArg (fun a : Matrix n n ℂ ↦ NormedSpace.exp (Complex.I • a)) h.symm
  refine ⟨hB ▸ hW ▸ hBK.2.2, fun U hU hMU ↦ ?_⟩
  rw [← hW] at hMU
  rw [← hB]
  exact hmin U hU hMU

end Background



/-! ### Critical configurations exist at every step -/

section Tower

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The iterated block centre** from level `m` to level `m + k`. -/
def levelCenter (m : ℕ) :
    (k : ℕ) → (ι → ZMod (towerSize L N m)) → ι → ZMod (towerSize L N (m + k))
  | 0 => id
  | k + 1 => fun z ↦ torusBlockCenter L (towerSize L N (m + k)) (levelCenter m k z)

variable (L N) in
/-- **The iterated block index** from level `m + k` to level `m`. -/
def levelIndex (m : ℕ) :
    (k : ℕ) → (ι → ZMod (towerSize L N (m + k))) → ι → ZMod (towerSize L N m)
  | 0 => id
  | k + 1 => fun x ↦ levelIndex m k (torusBlockIndex L (towerSize L N (m + k)) x)

omit [Fintype ι] [LinearOrder ι] in
theorem levelIndex_levelCenter (m k : ℕ) (z : ι → ZMod (towerSize L N m)) :
    levelIndex L N m k (levelCenter L N m k z) = z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change levelIndex L N m k (torusBlockIndex L (towerSize L N (m + k))
      (torusBlockCenter L (towerSize L N (m + k)) (levelCenter L N m k z))) = z
    rw [torusBlockIndex_torusBlockCenter, ih]

/-- **Gauge covariance of the iterated block average**. -/
theorem levelAverage_gaugeTransform (m k : ℕ)
    (u : (ι → ZMod (towerSize L N (m + k))) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N (m + k)) :
    levelAverage L N m k
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ levelCenter L N m k) (levelAverage L N m k U) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := torusSpecialUnitaryBlockAverageMap_gaugeTransform (L := L)
      (N := towerSize L N (m + k)) u U
    change levelAverage L N m k (torusSpecialUnitaryBlockAverageMap L (towerSize L N (m + k))
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)) = _
    rw [h, ih]
    rfl

/-- **Critical configurations exist** (CMP 109 (2.2)–(2.3)) at every step `k`, for all small `r`,
`ε`: whenever a coarse field has a minimal configuration `U`, the contour gauge of `M^k U` is
`M^k` of the minimal configuration `w U`, `w` the contour gauge transformation of `M^k U` lifted
along the block indices (`levelIndex`), by gauge invariance of the action and of the small-field
set and gauge covariance of `M^k` (`levelAverage_gaugeTransform`). -/
theorem eventually_exists_isStepCritical (ε₀ : ℝ) (m k : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ crit : LevelField ι n L N m → LevelField ι n L N (m + 1),
        IsStepCritical L N r ε ε₀ m k crit := by
  filter_upwards [eventually_contourBarycenter_contourGaugeFix (ι := ι) (n := n) (L := L)
    (N := towerSize L N m)] with r hr
  filter_upwards [hr] with ε hc
  classical
  refine ⟨fun W ↦ if h : ∃ U : LevelField ι n L N (m + 1 + k),
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k U))
        (levelSmallFieldSet L N ε₀ (k + 1)) W U
    then contourGaugeFix L (towerSize L N m) r ε (levelAverage L N (m + 1) k h.choose) else 1,
    fun W hW ↦ ?_⟩
  obtain ⟨hUR, hUM, hUmin⟩ := hW.choose_spec
  have hav : levelAverage L N (m + 1) k
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (contourGauge L (towerSize L N m) r ε (levelAverage L N (m + 1) k hW.choose) ∘
          levelIndex L N (m + 1) k) hW.choose) =
      contourGaugeFix L (towerSize L N m) r ε (levelAverage L N (m + 1) k hW.choose) := by
    rw [levelAverage_gaugeTransform]
    congr 1
    funext z
    exact congrArg (contourGauge L (towerSize L N m) r ε (levelAverage L N (m + 1) k hW.choose))
      (levelIndex_levelCenter (L := L) (N := N) (m + 1) k z)
  refine ⟨gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (contourGauge L (towerSize L N m) r ε (levelAverage L N (m + 1) k hW.choose) ∘
        levelIndex L N (m + 1) k) hW.choose,
    ⟨(gaugeTransform_mem_levelSmallFieldSet_iff _ _).2 hUR, ?_, fun U' hU' hM' ↦ ?_⟩, ?_, ?_⟩
  · beta_reduce
    rw [hav]
    exact (torusSpecialUnitaryBlockAverageMap_contourGaugeFix r ε _).trans hUM
  · rw [levelWilsonAction_gaugeTransform]
    exact hUmin U' hU' hM'
  · exact hav.trans (dite_eq_left (t := fun h ↦ contourGaugeFix L (towerSize L N m) r ε
      (levelAverage L N (m + 1) k h.choose))
      (e := fun _ ↦ (1 : LevelField ι n L N (m + 1))) hW).symm
  · intro x hx
    exact (congrArg (fun V : LevelField ι n L N (m + 1) ↦ levelContourVariable L N r ε m V x = 1)
      (dite_eq_left hW)).mpr (hc _ x hx)

end Tower

/-! ### The first step -/

section StepZero

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

open Matrix.specialUnitaryGroup

omit [LinearOrder ι] in
/-- The competitor bound `((d + 1) L)² · 2 ε₀ L⁻² < 1` from `2 (d + 1)² ε₀ < 1`. -/
theorem competitorBound_of_lt {ε₀ : ℝ}
    (hε₀' : 2 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1) :
    (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * (ε₀ * levelSpacing L 1 ^ 2)) < 1 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have h : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * (ε₀ * levelSpacing L 1 ^ 2)) =
      2 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ := by
    simp only [levelSpacing, pow_one]
    push_cast
    field_simp
  rw [h]
  exact hε₀'

/-- **The minimal configurations of the first step in the contour gauge** (CMP 109 (2.2)–(2.3),
`k = 0`, on the torus `(ℤ/LN)^ι` over `(ℤ/N)^ι`): for all small `r`, `ε`, near the flat field, a
field is a minimal configuration of the coarse field `exp (i X)` for the Wilson action
`∑_p Re Tr (1 - U(∂p))` on the small-field set (1.2) at spacing `L⁻¹`, in the contour gauge, iff
it is the contour gauge of the selected background. -/
theorem eventually_isMinimalConfiguration_iff (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₀' : 2 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ δ > 0,
      ∀ X : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n, ‖X‖ < δ →
        ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
          (IsMinimalConfiguration (fun V ↦ plaquetteAction (Pi.single · 1)
                (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ (toUnitaryField V))
              (torusSpecialUnitaryBlockAverageMap L N)
              (toUnitaryField ⁻¹' smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀
                (levelSpacing L 1))
              (fun c ↦ expI (X c)) U ∧
            ∀ x ∉ Set.range (torusBlockCenter L N), specialUnitaryContourBarycenter r ε U
              (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) = 1) ↔
          U = contourGaugeFix L N r ε (selectedBackground n L N o X) := by
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  have hpos : 0 < ε₀ * levelSpacing L 1 ^ 2 := by positivity
  filter_upwards [eventually_contourBarycenter_contourGaugeFix (ι := ι) (n := n) (L := L) (N := N),
    eventually_eq_contourGaugeFix (ι := ι) (n := n) (L := L) (N := N)] with r h1 h2
  filter_upwards [h1, h2] with ε hc heq
  have hR : ∀ᶠ X in 𝓝 0, toUnitaryField (selectedBackground n L N o X) ∈
      smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀ (levelSpacing L 1) := by
    have h0 : toUnitaryField (selectedBackground n L N o 0) ∈
        smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀ (levelSpacing L 1) := by
      rw [selectedBackground_zero ho ho']
      have h1 : toUnitaryField (1 : LatticeLink (ι → ZMod (L * N)) ι →
          Matrix.specialUnitaryGroup n ℂ) = 1 := funext fun l ↦ map_one _
      rw [h1]
      exact one_mem_smallFieldSet _ _ hε₀ hη
    exact (continuous_toUnitaryField.continuousAt.comp
      (continuousAt_selectedBackground ho ho')).preimage_mem_nhds
        ((isOpen_smallFieldSet _ _).mem_nhds h0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hR.and (eventually_selectedBackground_isMin ho ho' hpos (competitorBound_of_lt hε₀')))
  refine ⟨δ, hδ, fun X hX U ↦ ?_⟩
  obtain ⟨hBR, hBM, hmin⟩ := hball (by rwa [dist_zero_right])
  have hplaq {V : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
      (hV : toUnitaryField V ∈
        smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀ (levelSpacing L 1))
      (q : LatticePlaquette (ι → ZMod (L * N)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ ε₀ * levelSpacing L 1 ^ 2 := by
    have h := hV.1 q
    rw [coe_plaquetteHolonomy_toUnitaryField] at h
    exact h.le
  constructor
  · rintro ⟨⟨hUR, hUM, hUmin⟩, hUc⟩
    obtain ⟨hle, hS⟩ := hmin U (hplaq hUR) hUM
    obtain ⟨u, hu1, rfl⟩ := hS (le_antisymm (hUmin _ hBR hBM) hle)
    exact heq _ u hu1 hUc
  · rintro rfl
    refine ⟨⟨?_, ?_, fun U' hU' hM' ↦ ?_⟩, hc _⟩
    · rw [Set.mem_preimage, contourGaugeFix, toUnitaryField_gaugeTransform]
      exact (gaugeTransform_mem_smallFieldSet_iff Matrix.tracelessPartCLM_unitary_conj _ _).2 hBR
    · rw [torusSpecialUnitaryBlockAverageMap_contourGaugeFix]
      exact hBM
    · beta_reduce
      rw [plaquetteAction_contourGaugeFix]
      exact (hmin U' (hplaq hU') hM').1

/-- The Wilson action of a level `m + 1` with the normalised trace is `n⁻¹` times the plaquette
action `∑_p Re Tr (1 - U(∂p))` of the fields of the torus over level `m`. -/
theorem levelWilsonAction_succ_eq [Nonempty n] {m : ℕ} (U : LevelField ι n L N (m + 1 + 0)) :
    levelWilsonAction U = (Fintype.card n : ℝ)⁻¹ * plaquetteAction (Pi.single · 1)
      (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ
        (toUnitaryField (L := L) (N := towerSize L N m) U) :=
  levelWilsonAction_eq U

/-- **The minimal configurations of the first step of a level** (CMP 109 (2.2), `k = 0`) are the
minimal configurations for the plaquette action `∑_p Re Tr (1 - U(∂p))` on the torus over the
level: the normalised Wilson action is a positive multiple of it. -/
theorem isMinimalConfiguration_levelAverage_zero_iff [Nonempty n] {ε₀ : ℝ} {m : ℕ}
    (W : LevelField ι n L N m) (U : LevelField ι n L N (m + 1 + 0)) :
    IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) 0 U))
        (levelSmallFieldSet L N ε₀ (0 + 1)) W U ↔
      IsMinimalConfiguration (fun V ↦ plaquetteAction (Pi.single · 1)
          (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ
            (toUnitaryField (L := L) (N := towerSize L N m) V))
        (torusSpecialUnitaryBlockAverageMap L (towerSize L N m))
        (toUnitaryField ⁻¹' smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀
          (levelSpacing L 1)) W U := by
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ)⁻¹ := by positivity
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun U' ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_))
  rw [levelWilsonAction_succ_eq, levelWilsonAction_succ_eq]
  exact mul_le_mul_iff_right₀ hcard

/-- **The critical configurations of the first step near the flat field** (J2 at `k = 0`): for
all small `r`, `ε`, every choice of critical configurations (CMP 109 (2.2)–(2.3)) is, at the
coarse fields `exp (i X)` near `1`, the contour gauge of the selected background. -/
theorem eventually_isStepCritical_zero_eq [Nonempty n] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀' : 2 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1) (m : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ δ > 0,
      ∀ crit : LevelField ι n L N m → LevelField ι n L N (m + 1),
        IsStepCritical L N r ε ε₀ m 0 crit →
        ∀ X : LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix.tracelessSelfAdjoint n,
          ‖X‖ < δ → crit (fun c ↦ expI (X c)) = contourGaugeFix L (towerSize L N m) r ε
            (selectedBackground n L (towerSize L N m) o X) := by
  filter_upwards [eventually_isMinimalConfiguration_iff (ι := ι) (n := n) (L := L)
    (N := towerSize L N m) ho ho' hε₀ hε₀'] with r hr
  filter_upwards [hr] with ε ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, fun crit hcrit X hX ↦ ?_⟩
  have hB := (h X hX (contourGaugeFix L (towerSize L N m) r ε
    (selectedBackground n L (towerSize L N m) o X))).2 rfl
  obtain ⟨U, hU, hUc, hc⟩ := hcrit (fun c ↦ expI (X c))
    ⟨_, (isMinimalConfiguration_levelAverage_zero_iff _ _).2 hB.1⟩
  rw [levelAverage_zero] at hUc
  subst hUc
  exact (h X hX _).1 ⟨(isMinimalConfiguration_levelAverage_zero_iff _ _).1 hU, hc⟩

/-- **The selected background is continuous near the flat field.** -/
theorem exists_isOpen_continuousOn_selectedBackground (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∃ s : Set (LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n), IsOpen s ∧ 0 ∈ s ∧
      ContinuousOn (selectedBackground n L N o) s := by
  have hI : Tendsto (lieIncl n (LatticeLink (ι → ZMod N) ι)) (𝓝 0) (𝓝 0) := by
    simpa using (lieIncl n (LatticeLink (ι → ZMod N) ι)).continuous.tendsto 0
  have h : ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n),
      ContinuousAt (selectedBackground n L N o) X := by
    filter_upwards [hI.eventually
      (analyticAt_chartBackground (n := n) (L := L) (N := N) ho ho').eventually_analyticAt]
      with X hX
    exact continuousAt_pi.2 fun l ↦ continuous_expI.continuousAt.comp
      ((continuous_apply l).continuousAt.comp ((lieProj n _).continuous.continuousAt.comp
        (hX.continuousAt.comp (lieIncl n _).continuous.continuousAt)))
  exact ⟨interior {X | ContinuousAt (selectedBackground n L N o) X}, isOpen_interior,
    mem_interior_iff_mem_nhds.2 h,
    fun X hX ↦ (interior_subset hX : ContinuousAt _ X).continuousWithinAt⟩

/-- **A Borel selection of the contour gauge of the selected background**: for all small `r`,
`ε`, `δ`, a measurable map from the coarse fields to the fine fields equal to the contour gauge of
the selected background at the coarse fields `exp (i X)`, `‖X‖ < δ`, which form an open and
measurable set (through the measurable logarithm `eventually_exists_measurable_log`). -/
theorem eventually_exists_measurable_contourGaugeFix_selectedBackground (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∃ crit₀ : (LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ) →
          LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        Measurable crit₀ ∧
        IsOpen ((fun X c ↦ expI (X c)) '' Set.pi univ fun _ : LatticeLink (ι → ZMod N) ι ↦
          ball (0 : Matrix.tracelessSelfAdjoint n) δ) ∧
        MeasurableSet ((fun X c ↦ expI (X c)) '' Set.pi univ fun _ : LatticeLink (ι → ZMod N) ι ↦
          ball (0 : Matrix.tracelessSelfAdjoint n) δ) ∧
        ∀ X : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n, ‖X‖ < δ →
          crit₀ (fun c ↦ expI (X c)) = contourGaugeFix L N r ε (selectedBackground n L N o X) := by
  obtain ⟨s, hs, hs0, hcont⟩ := exists_isOpen_continuousOn_selectedBackground (n := n) (L := L)
    (N := N) ho ho'
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.1 hs 0 hs0
  filter_upwards [eventually_measurable_contourGaugeFix (ι := ι) (n := n) (L := L) (N := N)]
    with r hr
  filter_upwards [hr] with ε hε
  filter_upwards [eventually_exists_measurable_log (n := n) (ι := LatticeLink (ι → ZMod N) ι),
    Ioo_mem_nhdsGT hδ₁] with δ hlog hδ
  obtain ⟨lg, hlg, hexp, hopen, himg⟩ := hlog
  classical
  have hF : Measurable (s.piecewise (selectedBackground n L N o) fun _ ↦ 1) := by
    refine measurable_pi_iff.2 fun l ↦ ?_
    have h : (fun X ↦ s.piecewise (selectedBackground n L N o) (fun _ ↦ 1) X l) =
        s.piecewise (fun X ↦ selectedBackground n L N o X l) fun _ ↦ 1 := by
      funext X
      by_cases hX : X ∈ s <;> simp [Set.piecewise, hX]
    rw [h]
    exact ContinuousOn.measurable_piecewise ((continuous_apply l).comp_continuousOn hcont)
      continuousOn_const hs.measurableSet
  refine ⟨contourGaugeFix L N r ε ∘ s.piecewise (selectedBackground n L N o) (fun _ ↦ 1) ∘ lg,
    hε.comp (hF.comp hlg), hopen, himg, fun X hX ↦ ?_⟩
  have hXpi : X ∈ Set.pi univ fun _ : LatticeLink (ι → ZMod N) ι ↦
      ball (0 : Matrix.tracelessSelfAdjoint n) δ :=
    fun l _ ↦ mem_ball_zero_iff.2 ((norm_le_pi_norm X l).trans_lt hX)
  have hXs : X ∈ s := hball (mem_ball_zero_iff.2 (hX.trans hδ.2))
  rw [Function.comp_apply, Function.comp_apply, hexp X hXpi, Set.piecewise_eq_of_mem _ _ _ hXs]

/-- **The critical configurations of the first step** (J2 at `k = 0`, CMP 109 (2.2)–(2.3)), for
`2 (d + 1)² ε₀ < 1`, for all small `r`, `ε`: there is `δ > 0` and a measurable map `crit₀` equal
to the contour gauge of the selected background at the coarse fields `exp (i X)`, `‖X‖ < δ`, which
form an open measurable set `A`; critical configurations exist, and every choice of them equals
`crit₀` on `A`. -/
theorem eventually_isStepCritical_zero [Nonempty n] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀' : 2 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1) (m : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ δ > 0,
      ∃ crit₀ : LevelField ι n L N m → LevelField ι n L N (m + 1), Measurable crit₀ ∧
        IsOpen ((fun X c ↦ expI (X c)) '' Set.pi univ fun _ ↦
          ball (0 : Matrix.tracelessSelfAdjoint n) δ : Set (LevelField ι n L N m)) ∧
        MeasurableSet ((fun X c ↦ expI (X c)) '' Set.pi univ fun _ ↦
          ball (0 : Matrix.tracelessSelfAdjoint n) δ : Set (LevelField ι n L N m)) ∧
        (∀ X : LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix.tracelessSelfAdjoint n,
          ‖X‖ < δ → crit₀ (fun c ↦ expI (X c)) = contourGaugeFix L (towerSize L N m) r ε
            (selectedBackground n L (towerSize L N m) o X)) ∧
        (∃ crit : LevelField ι n L N m → LevelField ι n L N (m + 1),
          IsStepCritical L N r ε ε₀ m 0 crit) ∧
        ∀ crit : LevelField ι n L N m → LevelField ι n L N (m + 1),
          IsStepCritical L N r ε ε₀ m 0 crit → Set.EqOn crit crit₀
          ((fun X c ↦ expI (X c)) '' Set.pi univ fun _ ↦
            ball (0 : Matrix.tracelessSelfAdjoint n) δ : Set (LevelField ι n L N m)) := by
  filter_upwards [eventually_isStepCritical_zero_eq (n := n) (L := L) (N := N) ho ho' hε₀ hε₀' m,
    eventually_exists_isStepCritical (ι := ι) (n := n) (L := L) (N := N) ε₀ m 0,
    eventually_exists_measurable_contourGaugeFix_selectedBackground (ι := ι) (n := n) (L := L)
      (N := towerSize L N m) ho ho'] with r h1 h2 h3
  filter_upwards [h1, h2, h3] with ε ⟨δ₁, hδ₁, hu⟩ hex hm
  obtain ⟨δ, ⟨crit₀, hmeas, hopen, himg, heq⟩, hδ⟩ := (hm.and (Ioo_mem_nhdsGT hδ₁)).exists
  refine ⟨δ, hδ.1, crit₀, hmeas, hopen, himg, heq, hex, fun crit hcrit W hW ↦ ?_⟩
  obtain ⟨X, hX, rfl⟩ := hW
  have hXδ : ‖X‖ < δ := (pi_norm_lt_iff hδ.1).2 fun l ↦ mem_ball_zero_iff.1 (hX l trivial)
  rw [hu crit hcrit X (hXδ.trans hδ.2), heq X hXδ]

end StepZero

end LatticeGauge.LargeField
