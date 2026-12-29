/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Potential.WeakGibbsLimits
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Gibbs lower tangent of a perturbed boundary condition

YM4/LP Lemma `lem:lp-lower-tangent` (`YM4/LP/YM4_LP.tex` L587–626, upstream `58f1e2e`), its
comparison and Jensen steps (L605–618), at the generality of absolutely summable potentials. If
the Hamiltonians of two potentials `Φ`, `Φ'` in `Λ` differ by at most `D` everywhere, the Gibbs
kernels compare as measures, `e^{−2|β|D} γ^Φ_Λ(·|η) ≤ γ^{Φ'}_Λ(·|η)`
(`Potential.smul_le_gibbsSpecification_of_abs_hamiltonian_sub_le`). For a Gibbs measure `ν` of `Φ`
the DLR equation then gives, for every bounded measurable `F` and real `t`,

  `t ν(F) − 2|β|D ≤ log ∫ e^{tF} d(ν γ^{Φ'}_Λ)`

(`Potential.sub_le_log_integral_exp_bindPM`: the comparison, then Jensen's inequality for `ν`).
For the periodic modification `Φ̃^Δ` of a `Φ ∈ ℬ` invariant under a group of periods acting
freely, `D = 2 · tail(Δ, Δ)` (Georgii (4.20)(2), `abs_hamiltonian_periodicModification_sub_le_of_
map_actionShift`), so `ν γ^{Φ̃^Δ}_Δ` — the periodic-boundary law, on the cubic Wilson tori the
lifted torus law (`LatticeGauge.gibbsSpecification_periodicModification_wilsonPotential_apply`) —
satisfies `t ν(F) − 4|β| tail(Δ, Δ) ≤ log ∫ e^{tF} d(ν γ^{Φ̃^Δ}_Δ)`
(`Potential.sub_le_log_integral_exp_periodicModification`). This is LP's
`log γ_{𝓛_i}(e^{tW_i})(η) ≥ t γ_{𝓛_i}W_i(η)` with the torus/open comparison "away from a collar of
fixed thickness … the same order of error for the logarithmic ratios, uniformly in `η`", integrated
against `ν` by the DLR equation, with a uniform explicit error.

The counting and the Van Hove limit for the Wilson potential on the cubic bond boxes, at anchors
of a sublattice of the period group, are carried out where LP uses them, for L803
(`LatticeGauge.card_mul_integral_le_tail`, `LatticeGauge.tail_wilsonPotential_linkBox_le`,
`LatticeGauge.integral_transportedPair_le_zero`, Model/LatticeGauge/TransferPerturbation).
NOT done here (owed, Divergences GIBBS-PERIODIC-LP): the lemma at LP's generality — the
`κ V_i + O(|∂_R D_i|)` source copies for a general finite-index `Q` and the Van Hove limits for
the rectangular (and tilted rectangular) boxes, giving
`V_i⁻¹ log (Z_i(t)/Z_i(0)) ≥ tκν(A) − o(1)` uniformly in `ν` as printed.
-/

@[expose] public section

open Filter Set MeasureTheory MeasureTheory.GibbsMeasure
open scoped ENNReal

noncomputable section

namespace Potential

section Comparison

variable {S E : Type*} [Countable S] [MeasurableSpace E] {Φ Φ' : Potential S E} [IsPotential Φ]
  [IsAbsolutelySummable Φ] [IsPotential Φ'] [IsAbsolutelySummable Φ']
  (ν : Measure E) [IsProbabilityMeasure ν] (β : ℝ)

/-- **Comparison of two Gibbs kernels with close Hamiltonians**: if
`|H^{Φ'}_Λ − H^Φ_Λ| ≤ D` everywhere, then `e^{−2|β|D} γ^Φ_Λ(·|η) ≤ γ^{Φ'}_Λ(·|η)` as measures (the
Boltzmann factors differ by at most `e^{|β|D}`, and so do the partition functions). -/
theorem smul_le_gibbsSpecification_of_abs_hamiltonian_sub_le {Λ : Finset S} {D : ℝ}
    (hD : ∀ η, |Φ'.hamiltonian Λ η - Φ.hamiltonian Λ η| ≤ D) (η : S → E) :
    ENNReal.ofReal (Real.exp (-(2 * |β| * D))) •
        gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β Λ η ≤
      gibbsSpecificationOfAbsolutelySummable (Φ := Φ') ν β Λ η := by
  set a := ENNReal.ofReal (Real.exp (-(|β| * D))) with ha
  set b := ENNReal.ofReal (Real.exp (|β| * D)) with hb
  have hβD : ∀ x, |β * (Φ'.hamiltonian Λ x - Φ.hamiltonian Λ x)| ≤ |β| * D := fun x ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hD x) (abs_nonneg β)
  -- the Boltzmann factors
  have hbf : ∀ x, a * Φ.boltzmannFactor β Λ x ≤ Φ'.boltzmannFactor β Λ x := fun x ↦ by
    rw [ha, boltzmannFactor, boltzmannFactor, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := hβD x
    rw [abs_le] at this
    linarith [this.1, this.2]
  have hbf' : ∀ x, Φ'.boltzmannFactor β Λ x ≤ b * Φ.boltzmannFactor β Λ x := fun x ↦ by
    rw [hb, boltzmannFactor, boltzmannFactor, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := hβD x
    rw [abs_le] at this
    linarith [this.1, this.2]
  -- the partition functions
  have hZ : ∀ ω, Specification.premodifierZ (S := S) (E := E) ν (Φ'.boltzmannFactor β) Λ ω ≤
      b * Specification.premodifierZ (S := S) (E := E) ν (Φ.boltzmannFactor β) Λ ω := fun ω ↦ by
    change ∫⁻ x, Φ'.boltzmannFactor β Λ x ∂(Specification.isssd (S := S) (E := E) ν Λ ω) ≤
      b * ∫⁻ x, Φ.boltzmannFactor β Λ x ∂(Specification.isssd (S := S) (E := E) ν Λ ω)
    rw [← lintegral_const_mul _ (measurable_boltzmannFactor (Φ := Φ) β Λ)]
    exact lintegral_mono hbf'
  have hab : ENNReal.ofReal (Real.exp (-(2 * |β| * D))) * b = a := by
    rw [ha, hb, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  -- the normalised densities
  have hρ : ∀ ω, ENNReal.ofReal (Real.exp (-(2 * |β| * D))) *
      Specification.premodifierNorm (S := S) (E := E) ν (Φ.boltzmannFactor β) Λ ω ≤
      Specification.premodifierNorm (S := S) (E := E) ν (Φ'.boltzmannFactor β) Λ ω := by
    intro ω
    have hZ0 := premodifierZ_boltzmannFactor_pos ν (Φ := Φ) β Λ ω
    have hZt := premodifierZ_boltzmannFactor_ne_top ν (Φ := Φ) β Λ ω
    have hZ'0 := premodifierZ_boltzmannFactor_pos ν (Φ := Φ') β Λ ω
    have hZ't := premodifierZ_boltzmannFactor_ne_top ν (Φ := Φ') β Λ ω
    change ENNReal.ofReal (Real.exp (-(2 * |β| * D))) *
        (Φ.boltzmannFactor β Λ ω /
          Specification.premodifierZ (S := S) (E := E) ν (Φ.boltzmannFactor β) Λ ω) ≤
      Φ'.boltzmannFactor β Λ ω /
        Specification.premodifierZ (S := S) (E := E) ν (Φ'.boltzmannFactor β) Λ ω
    rw [ENNReal.le_div_iff_mul_le (Or.inl hZ'0.ne') (Or.inl hZ't)]
    calc ENNReal.ofReal (Real.exp (-(2 * |β| * D))) *
          (Φ.boltzmannFactor β Λ ω /
            Specification.premodifierZ (S := S) (E := E) ν (Φ.boltzmannFactor β) Λ ω) *
          Specification.premodifierZ (S := S) (E := E) ν (Φ'.boltzmannFactor β) Λ ω
        ≤ ENNReal.ofReal (Real.exp (-(2 * |β| * D))) *
          (Φ.boltzmannFactor β Λ ω /
            Specification.premodifierZ (S := S) (E := E) ν (Φ.boltzmannFactor β) Λ ω) *
          (b * Specification.premodifierZ (S := S) (E := E) ν (Φ.boltzmannFactor β) Λ ω) :=
        mul_le_mul_right (hZ ω) _
      _ = (ENNReal.ofReal (Real.exp (-(2 * |β| * D))) * b) *
          (Φ.boltzmannFactor β Λ ω /
            Specification.premodifierZ (S := S) (E := E) ν (Φ.boltzmannFactor β) Λ ω *
            Specification.premodifierZ (S := S) (E := E) ν (Φ.boltzmannFactor β) Λ ω) := by
        ring
      _ = a * Φ.boltzmannFactor β Λ ω := by
        rw [hab, ENNReal.div_mul_cancel hZ0.ne' hZt]
      _ ≤ Φ'.boltzmannFactor β Λ ω := hbf ω
  refine Measure.le_iff.2 fun A hA ↦ ?_
  change ENNReal.ofReal (Real.exp (-(2 * |β| * D))) *
      ((Specification.isssd (S := S) (E := E) ν Λ η).withDensity
        (Specification.premodifierNorm (S := S) (E := E) ν (Φ.boltzmannFactor β) Λ)) A ≤
    ((Specification.isssd (S := S) (E := E) ν Λ η).withDensity
      (Specification.premodifierNorm (S := S) (E := E) ν (Φ'.boltzmannFactor β) Λ)) A
  rw [withDensity_apply _ hA, withDensity_apply _ hA,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun ω ↦ hρ ω

/-- **The comparison integrated by the DLR equation**: for a Gibbs measure `μ` of `Φ` and
`|H^{Φ'}_Λ − H^Φ_Λ| ≤ D`, `e^{−2|β|D} ∫⁻ g dμ ≤ ∫⁻ g d(μ γ^{Φ'}_Λ)` for every measurable
`g ≥ 0`. -/
theorem smul_lintegral_le_lintegral_bindPM {Λ : Finset S} {D : ℝ}
    (hD : ∀ η, |Φ'.hamiltonian Λ η - Φ.hamiltonian Λ η| ≤ D) {μ : ProbabilityMeasure (S → E)}
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β))
    {g : (S → E) → ℝ≥0∞} (hg : Measurable g) :
    ENNReal.ofReal (Real.exp (-(2 * |β| * D))) * ∫⁻ x, g x ∂(μ : Measure (S → E)) ≤
      ∫⁻ x, g x ∂(((gibbsSpecificationOfAbsolutelySummable (Φ := Φ') ν β).bindPM Λ μ :
        ProbabilityMeasure (S → E)) : Measure (S → E)) := by
  set γ := gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β
  set γ' := gibbsSpecificationOfAbsolutelySummable (Φ := Φ') ν β
  have hfix : (μ : Measure (S → E)).bind (γ Λ) = (μ : Measure (S → E)) := by
    have := congrArg (fun ν' : ProbabilityMeasure (S → E) ↦ (ν' : Measure (S → E)))
      ((mem_GP_iff_forall_bindPM_eq μ).1 hμ Λ)
    simpa [Specification.coe_bindPM] using this
  rw [Specification.coe_bindPM,
    Measure.lintegral_bind (γ'.measurable_kernel_toMeasure Λ).aemeasurable hg.aemeasurable]
  conv_lhs => rw [← hfix, Measure.lintegral_bind (γ.measurable_kernel_toMeasure Λ).aemeasurable
    hg.aemeasurable]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun η ↦ ?_
  rw [← smul_eq_mul, ← lintegral_smul_measure]
  exact lintegral_mono' (smul_le_gibbsSpecification_of_abs_hamiltonian_sub_le ν β hD η) le_rfl

/-- **The Gibbs lower tangent with a uniform error** (LP L605–618): for a Gibbs measure `μ` of
`Φ`, `|H^{Φ'}_Λ − H^Φ_Λ| ≤ D`, a bounded measurable `F` and real `t`,
`t μ(F) − 2|β|D ≤ log ∫ e^{tF} d(μ γ^{Φ'}_Λ)`: the comparison, then Jensen's inequality
`e^{t μ(F)} ≤ μ(e^{tF})`. -/
theorem sub_le_log_integral_exp_bindPM {Λ : Finset S} {D : ℝ}
    (hD : ∀ η, |Φ'.hamiltonian Λ η - Φ.hamiltonian Λ η| ≤ D) {μ : ProbabilityMeasure (S → E)}
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β))
    {F : (S → E) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) (t : ℝ) :
    t * ∫ x, F x ∂(μ : Measure (S → E)) - 2 * |β| * D ≤
      Real.log (∫ x, Real.exp (t * F x) ∂(((gibbsSpecificationOfAbsolutelySummable
        (Φ := Φ') ν β).bindPM Λ μ : ProbabilityMeasure (S → E)) : Measure (S → E))) := by
  set μ' := (((gibbsSpecificationOfAbsolutelySummable (Φ := Φ') ν β).bindPM Λ μ :
    ProbabilityMeasure (S → E)) : Measure (S → E))
  have hm : Measurable fun x ↦ Real.exp (t * F x) := (hF.const_mul t).exp
  have hbd : ∀ x, ‖Real.exp (t * F x)‖ ≤ Real.exp (|t| * C) := fun x ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg t)
  have hint : ∀ ρ : Measure (S → E), IsFiniteMeasure ρ →
      Integrable (fun x ↦ Real.exp (t * F x)) ρ := fun ρ _ ↦
    Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hbd)
  have hFi : Integrable F (μ : Measure (S → E)) :=
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hC x)
  -- Jensen: `e^{t μ(F)} ≤ μ(e^{tF})`
  have hJ : Real.exp (t * ∫ x, F x ∂(μ : Measure (S → E))) ≤
      ∫ x, Real.exp (t * F x) ∂(μ : Measure (S → E)) := by
    have h := convexOn_exp.map_integral_le (μ := (μ : Measure (S → E)))
      (f := fun x ↦ t * F x) Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) (hFi.const_mul t) (hint _ inferInstance)
    simpa [integral_const_mul] using h
  -- the comparison, in real integrals
  have hcmp := smul_lintegral_le_lintegral_bindPM ν β hD hμ
    (g := fun x ↦ ENNReal.ofReal (Real.exp (t * F x))) hm.ennreal_ofReal
  rw [← ofReal_integral_eq_lintegral_ofReal (hint _ inferInstance)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal (hint _ inferInstance)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hcmp
  have hcmp' := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)).1
    hcmp
  have hpos : 0 < Real.exp (-(2 * |β| * D)) * ∫ x, Real.exp (t * F x) ∂(μ : Measure (S → E)) :=
    mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_le hJ)
  calc t * ∫ x, F x ∂(μ : Measure (S → E)) - 2 * |β| * D
      = Real.log (Real.exp (-(2 * |β| * D)) * Real.exp (t * ∫ x, F x ∂(μ : Measure (S → E)))) := by
        rw [← Real.exp_add, Real.log_exp]
        ring
    _ ≤ Real.log (Real.exp (-(2 * |β| * D)) * ∫ x, Real.exp (t * F x) ∂(μ : Measure (S → E))) :=
        Real.log_le_log (mul_pos (Real.exp_pos _) (Real.exp_pos _))
          (mul_le_mul_of_nonneg_left hJ (Real.exp_pos _).le)
    _ ≤ Real.log (∫ x, Real.exp (t * F x) ∂μ') := Real.log_le_log hpos hcmp'

end Comparison

/-! ### The periodic-boundary laws -/

section Periodic

variable {P S E : Type*} [Countable S] [MeasurableSpace E] [AddGroup P] [AddAction P S]
  [DecidableEq S] {Φ : Potential S E} [IsPotential Φ] [IsAbsolutelySummable Φ]
  {G : AddSubgroup P} {Δ : Finset S} {π : S → S} {anchor : Finset S → S}
  (ν : Measure E) [IsProbabilityMeasure ν] (β : ℝ)

/-- **The Gibbs lower tangent of the periodic-boundary law** (YM4/LP Lemma `lem:lp-lower-tangent`,
the comparison and Jensen steps L605–618, with the uniform error `4|β| tail(Δ, Δ)`): for a
`Φ ∈ ℬ` invariant under a group of periods acting freely, a torus reduction `(G, Δ, π)`, a Gibbs
measure `μ` of `Φ`, a bounded measurable `F` and real `t`,
`t μ(F) − 4|β| tail(Δ, Δ) ≤ log ∫ e^{tF} d(μ γ^{Φ̃^Δ}_Δ)`. -/
theorem sub_le_log_integral_exp_periodicModification (hπ : IsTorusReduction G Δ π)
    (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) {μ : ProbabilityMeasure (S → E)}
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β))
    {F : (S → E) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) (t : ℝ) :
    haveI := isPotential_periodicModification_of_map_actionShift (Φ := Φ) hπ ha hΦ
    haveI := isAbsolutelySummable_periodicModification_of_map_actionShift (Φ := Φ) hπ ha hΦ
    t * ∫ x, F x ∂(μ : Measure (S → E)) - 4 * |β| * Φ.tail Δ Δ ≤
      Real.log (∫ x, Real.exp (t * F x) ∂(((gibbsSpecificationOfAbsolutelySummable
        (Φ := periodicModification Φ Δ π anchor) ν β).bindPM Δ μ :
          ProbabilityMeasure (S → E)) : Measure (S → E))) := by
  have := isPotential_periodicModification_of_map_actionShift (Φ := Φ) hπ ha hΦ
  have := isAbsolutelySummable_periodicModification_of_map_actionShift (Φ := Φ) hπ ha hΦ
  have h := sub_le_log_integral_exp_bindPM ν β (Φ := Φ) (Φ' := periodicModification Φ Δ π anchor)
    (D := 2 * Φ.tail Δ Δ) (fun η ↦
      abs_hamiltonian_periodicModification_sub_le_of_map_actionShift hπ ha hΦ Δ η) hμ hF hC t
  calc t * ∫ x, F x ∂(μ : Measure (S → E)) - 4 * |β| * Φ.tail Δ Δ
      = t * ∫ x, F x ∂(μ : Measure (S → E)) - 2 * |β| * (2 * Φ.tail Δ Δ) := by ring
    _ ≤ _ := h

end Periodic

end Potential
