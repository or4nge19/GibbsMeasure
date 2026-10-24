/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.ChartDensity
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.Unitary

/-!
# Haar measure on `SU(n)^ι` in exponential coordinates, as a density

For a finite index type `ι` (the links of a lattice), Haar measure on the fields
`ι → SU(n)` restricted to the exponential image of a small polydisc of `ι → 𝔰𝔲(n)` is the image
of Lebesgue measure with a density `ρ`, `0 < ρ < ∞` a.e.
(`Matrix.specialUnitaryGroup.eventually_exists_pi_density`): the null-set equivalence of a single
factor (`Matrix.specialUnitaryGroup.eventually_exists_expChart`) gives a Radon–Nikodym density
(`OpenPartialHomeomorph.exists_restrict_source_eq_map_symm_withDensity`), and the product density
(`MeasureTheory.Measure.restrict_pi_eq_map_withDensity`). The exponential is
`expI X = exp (i X)` (`Matrix.specialUnitaryGroup.expI`), with a measurable left inverse on the
polydisc, whose image is an open neighbourhood of `1` (`eventually_exists_measurable_log`).
-/

@[expose] public section

open MeasureTheory Measure Set Filter Topology Metric Complex
open scoped ENNReal Matrix.Norms.L2Operator

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The exponential** `X ↦ exp (i X)` of `𝔰𝔲(n)` (traceless Hermitian matrices) into
`SU(n)`. -/
noncomputable def expI (X : tracelessSelfAdjoint n) : specialUnitaryGroup n ℂ :=
  ⟨NormedSpace.exp (I • (X : Matrix n n ℂ)), exp_I_smul_mem_specialUnitaryGroup X.2.1 X.2.2⟩

@[simp]
theorem coe_expI (X : tracelessSelfAdjoint n) :
    (expI X : Matrix n n ℂ) = NormedSpace.exp (I • (X : Matrix n n ℂ)) :=
  rfl

theorem continuous_expI : Continuous (expI (n := n)) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  exact NormedSpace.exp_continuous.comp (continuous_subtype_val.const_smul I)

/-- The exponential image of the polydisc `ball 0 r ^ ι` is the product of the sources of an
exponential chart with target `ball 0 r`. -/
theorem image_pi_ball_eq_pi_source {ι : Type*} {r : ℝ}
    {e : OpenPartialHomeomorph (specialUnitaryGroup n ℂ) (tracelessSelfAdjoint n)}
    (hes : (e.symm : tracelessSelfAdjoint n → specialUnitaryGroup n ℂ) = expI)
    (htgt : e.target = ball 0 r) :
    (fun x i ↦ expI (x i)) '' Set.pi univ (fun _ : ι ↦ ball 0 r) =
      Set.pi univ fun _ ↦ e.source := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩ i -
    rw [← hes]
    exact e.map_target (htgt ▸ hx i trivial)
  · intro hu
    refine ⟨fun i ↦ e (u i), fun i _ ↦ htgt ▸ e.map_source (hu i trivial), funext fun i ↦ ?_⟩
    rw [← hes]
    exact e.left_inv (hu i trivial)

/-- **Haar measure on `SU(n)^ι` in exponential coordinates**: for all small `r`, on the image of
the polydisc `ball 0 r ^ ι` under `x ↦ (exp (i x_i))_i`, Haar measure is the image of Lebesgue
measure with a density `0 < ρ < ∞` a.e., and the exponential has a measurable left inverse
there, and the image is measurable. -/
theorem eventually_exists_pi_density {ι : Type*} [Fintype ι]
    (μ : Measure (specialUnitaryGroup n ℂ)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure]
    (ν : Measure (tracelessSelfAdjoint n)) [ν.IsAddHaarMeasure] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ (ρ : (ι → tracelessSelfAdjoint n) → ℝ≥0∞)
      (lg : (ι → specialUnitaryGroup n ℂ) → ι → tracelessSelfAdjoint n), Measurable ρ ∧
      (∀ᵐ x ∂(Measure.pi fun _ : ι ↦ ν).restrict (Set.pi univ fun _ ↦ ball 0 r),
        ρ x ≠ 0 ∧ ρ x ≠ ∞) ∧ Measurable lg ∧
      (∀ x ∈ Set.pi univ (fun _ : ι ↦ ball (0 : tracelessSelfAdjoint n) r),
        lg (fun i ↦ expI (x i)) = x) ∧
      MeasurableSet ((fun x i ↦ expI (x i)) '' Set.pi univ fun _ : ι ↦
        ball (0 : tracelessSelfAdjoint n) r) ∧
      (Measure.pi fun _ : ι ↦ μ).restrict
          ((fun x i ↦ expI (x i)) '' Set.pi univ fun _ ↦ ball 0 r) =
        (((Measure.pi fun _ : ι ↦ ν).restrict (Set.pi univ fun _ ↦ ball 0 r)).withDensity
          ρ).map fun x i ↦ expI (x i) := by
  filter_upwards [eventually_exists_expChart μ ν] with r hr
  obtain ⟨e, -, htgt, -, hsymm, hnull⟩ := hr
  have hes : (e.symm : tracelessSelfAdjoint n → specialUnitaryGroup n ℂ) = expI :=
    funext fun X ↦ Subtype.ext (hsymm X)
  have hmeas : Measurable e.symm := hes ▸ continuous_expI.measurable
  have : IsFiniteMeasure (ν.restrict e.target) := by
    rw [htgt]
    exact isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨ρ, hρ, hρ0, hμ⟩ := e.exists_restrict_source_eq_map_symm_withDensity hmeas hnull
  have hpi := Measure.restrict_pi_eq_map_withDensity (ι := ι) hmeas hρ hμ
  rw [hes, htgt] at hpi
  have himage := image_pi_ball_eq_pi_source (ι := ι) hes htgt
  classical
  refine ⟨fun x ↦ ∏ i, ρ (x i), fun u i ↦ e.source.piecewise e 0 (u i),
    Finset.measurable_prod _ fun i _ ↦ hρ.comp (measurable_pi_apply i), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Measure.restrict_pi_pi]
    rw [htgt] at hρ0 this
    exact Measure.ae_pi_prod_ne_zero_ne_top hρ0
  · refine Measurable.of_eval fun i ↦ ?_
    exact (e.continuousOn.measurable_piecewise continuousOn_const
      e.open_source.measurableSet).comp (measurable_pi_apply i)
  · intro x hx
    funext i
    have hxi : x i ∈ e.target := htgt ▸ hx i trivial
    have hsrc : expI (x i) ∈ e.source := hes ▸ e.map_target hxi
    change e.source.piecewise e 0 (expI (x i)) = x i
    rw [Set.piecewise_eq_of_mem _ _ _ hsrc, ← hes]
    exact e.right_inv hxi
  · rw [himage]
    exact MeasurableSet.univ_pi fun _ ↦ e.open_source.measurableSet
  · rw [himage]
    exact hpi

/-- **A measurable logarithm on an open neighbourhood of `1`**: for all small `r`, the exponential
image of the polydisc `ball 0 r ^ ι` is open and measurable, and `x ↦ (exp (i x_i))_i` has a
measurable left inverse on the polydisc. -/
theorem eventually_exists_measurable_log {ι : Type*} [Finite ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ lg : (ι → specialUnitaryGroup n ℂ) → ι → tracelessSelfAdjoint n,
      Measurable lg ∧
      (∀ x ∈ Set.pi univ (fun _ : ι ↦ ball (0 : tracelessSelfAdjoint n) r),
        lg (fun i ↦ expI (x i)) = x) ∧
      IsOpen ((fun x i ↦ expI (x i)) '' Set.pi univ fun _ : ι ↦
        ball (0 : tracelessSelfAdjoint n) r) ∧
      MeasurableSet ((fun x i ↦ expI (x i)) '' Set.pi univ fun _ : ι ↦
        ball (0 : tracelessSelfAdjoint n) r) := by
  have := Fintype.ofFinite ι
  filter_upwards [eventually_exists_pi_density (ι := ι)
      (Measure.haar : Measure (specialUnitaryGroup n ℂ))
      (Measure.addHaar : Measure (tracelessSelfAdjoint n)),
    eventually_exists_expChart (Measure.haar : Measure (specialUnitaryGroup n ℂ))
      (Measure.addHaar : Measure (tracelessSelfAdjoint n))] with r h1 h2
  obtain ⟨_, lg, -, -, hlg, hexp, himg, -⟩ := h1
  obtain ⟨e, -, htgt, -, hsymm, -⟩ := h2
  have hes : (e.symm : tracelessSelfAdjoint n → specialUnitaryGroup n ℂ) = expI :=
    funext fun X ↦ Subtype.ext (hsymm X)
  refine ⟨lg, hlg, hexp, ?_, himg⟩
  rw [image_pi_ball_eq_pi_source hes htgt]
  exact isOpen_set_pi finite_univ fun _ _ ↦ e.open_source

end Matrix.specialUnitaryGroup
