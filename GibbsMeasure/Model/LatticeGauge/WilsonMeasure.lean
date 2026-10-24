/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The Gibbs measure of a plaquette action on a finite lattice

On a lattice with finitely many links (sites `X`, directions `ι`, unit steps `e : ι → X`), a finite
set `P` of plaquettes and a plaquette action `φ : G → ℝ`, the gauge field `U : LatticeLink X ι → G`
has the weight `e^{-∑_{p ∈ P} φ(U_p)}` (`wilsonWeight`), `U_p` the holonomy of `p`; normalised
against the product of a prior `ν` on the links it is a probability (`wilsonMeasure`,
`isProbabilityMeasure_wilsonMeasure`) when `φ` is measurable and bounded. The Wilson action is
`φ = β (n - Re tr ρ)`; the sites may be any lattice with finitely many links, the `Fintype`
instance on the links being arbitrary (the cubic tori `(ℤ/N)ᵈ`, `(ℤ/2N)^{d+1}`), and `P` any set of
plaquettes (all of them, or those of a region).

* `wilsonMeasure_add_const`: an additive constant in `φ` does not change the measure, so
  `e^{-β ∑ (n - Re tr ρ)}` and `e^{β ∑ Re tr ρ}` define the same measure.
* `integral_wilsonMeasure`: integrals are weighted integrals against the product prior.
* `integral_comp_wilsonMeasure`: a measure-preserving map of the product prior that keeps the
  action keeps the measure.

The Wilson measure of the torus `(ℤ/2N)^{d+1}` with all its plaquettes is the instance
`LatticeGauge.wilsonTorusMeasure_eq_wilsonMeasure` (`SmearedAction.lean`). LGT's `ymMeasure μ n d N
β plaq` has this form on `(ℤ/N)ᵈ` with `φ = β (n - Re tr)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LatticeGauge

variable {X ι G : Type*} [Add X] [LT ι] [Group G]

/-- **The weight of a plaquette action** `e^{-∑_{p ∈ P} φ(U_p)}`. -/
def wilsonWeight (e : ι → X) (φ : G → ℝ) (P : Finset (LatticePlaquette X ι))
    (U : LatticeLink X ι → G) : ℝ :=
  Real.exp (-∑ p ∈ P, φ (plaquetteHolonomy e U p))

theorem wilsonWeight_pos (e : ι → X) (φ : G → ℝ) (P : Finset (LatticePlaquette X ι))
    (U : LatticeLink X ι → G) : 0 < wilsonWeight e φ P U :=
  Real.exp_pos _

/-- The weight is at most `e^{|P| c}` for an action bounded by `c`. -/
theorem wilsonWeight_le (e : ι → X) {φ : G → ℝ} {c : ℝ} (hφ : ∀ g, |φ g| ≤ c)
    (P : Finset (LatticePlaquette X ι)) (U : LatticeLink X ι → G) :
    wilsonWeight e φ P U ≤ Real.exp (P.card * c) := by
  refine Real.exp_le_exp.2 ((neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  calc ∑ p ∈ P, |φ (plaquetteHolonomy e U p)| ≤ ∑ _p ∈ P, c :=
        Finset.sum_le_sum fun p _ ↦ hφ _
    _ = P.card * c := by rw [Finset.sum_const, nsmul_eq_mul]

/-- An additive constant in the action multiplies the weight by `e^{-|P| c}`. -/
theorem wilsonWeight_add_const (e : ι → X) (φ : G → ℝ) (c : ℝ)
    (P : Finset (LatticePlaquette X ι)) (U : LatticeLink X ι → G) :
    wilsonWeight e (fun g ↦ φ g + c) P U = Real.exp (-(P.card * c)) * wilsonWeight e φ P U := by
  rw [wilsonWeight, wilsonWeight, ← Real.exp_add, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul]
  ring_nf

theorem measurable_wilsonWeight [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (e : ι → X) {φ : G → ℝ} (hφ : Measurable φ) (P : Finset (LatticePlaquette X ι)) :
    Measurable (wilsonWeight e φ P) :=
  Real.measurable_exp.comp (Finset.measurable_sum _ fun p _ ↦
    hφ.comp (measurable_plaquetteHolonomy e p)).neg

variable [Fintype (LatticeLink X ι)] [MeasurableSpace G]

/-- **The partition function** `Z = ∫ e^{-∑_{p ∈ P} φ(U_p)}` against the product prior. -/
def wilsonPartition (ν : Measure G) (e : ι → X) (φ : G → ℝ)
    (P : Finset (LatticePlaquette X ι)) : ℝ :=
  ∫ U, wilsonWeight e φ P U ∂Measure.pi fun _ : LatticeLink X ι ↦ ν

/-- **The Gibbs measure of a plaquette action** `Z⁻¹ e^{-∑_{p ∈ P} φ(U_p)}` against the product
of `ν` on the links: the Wilson measure for `φ = β (n - Re tr ρ)`. -/
def wilsonMeasure (ν : Measure G) (e : ι → X) (φ : G → ℝ) (P : Finset (LatticePlaquette X ι)) :
    Measure (LatticeLink X ι → G) :=
  (Measure.pi fun _ ↦ ν).withDensity fun U ↦
    ENNReal.ofReal (wilsonWeight e φ P U / wilsonPartition ν e φ P)

/-- **An additive constant in the action does not change the measure**. -/
theorem wilsonMeasure_add_const (ν : Measure G) (e : ι → X) (φ : G → ℝ) (c : ℝ)
    (P : Finset (LatticePlaquette X ι)) :
    wilsonMeasure ν e (fun g ↦ φ g + c) P = wilsonMeasure ν e φ P := by
  have hZ : wilsonPartition ν e (fun g ↦ φ g + c) P =
      Real.exp (-(P.card * c)) * wilsonPartition ν e φ P := by
    rw [wilsonPartition, wilsonPartition, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ wilsonWeight_add_const e φ c P U)
  unfold wilsonMeasure
  congr 1
  funext U
  rw [hZ, wilsonWeight_add_const, mul_div_mul_left _ _ (Real.exp_pos _).ne']

variable [MeasurableMul₂ G] [MeasurableInv G] {ν : Measure G} {e : ι → X} {φ : G → ℝ}
  {P : Finset (LatticePlaquette X ι)}

theorem integrable_wilsonWeight [IsFiniteMeasure ν] (hφ : Measurable φ) {c : ℝ}
    (hc : ∀ g, |φ g| ≤ c) :
    Integrable (wilsonWeight e φ P) (Measure.pi fun _ : LatticeLink X ι ↦ ν) :=
  Integrable.of_bound (measurable_wilsonWeight e hφ P).aestronglyMeasurable _
    (Filter.Eventually.of_forall fun U ↦ by
      rw [Real.norm_of_nonneg (wilsonWeight_pos e φ P U).le]
      exact wilsonWeight_le e hc P U)

theorem wilsonPartition_pos [IsProbabilityMeasure ν] (hφ : Measurable φ) {c : ℝ}
    (hc : ∀ g, |φ g| ≤ c) : 0 < wilsonPartition ν e φ P :=
  integral_exp_pos (integrable_wilsonWeight hφ hc)

theorem isProbabilityMeasure_wilsonMeasure [IsProbabilityMeasure ν] (hφ : Measurable φ) {c : ℝ}
    (hc : ∀ g, |φ g| ≤ c) : IsProbabilityMeasure (wilsonMeasure ν e φ P) := by
  have hZ := wilsonPartition_pos (ν := ν) (e := e) (P := P) hφ hc
  constructor
  rw [wilsonMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_wilsonWeight hφ hc).div_const _)
      (Filter.Eventually.of_forall fun U ↦ div_nonneg (wilsonWeight_pos e φ P U).le hZ.le),
    integral_div, ← wilsonPartition, div_self hZ.ne', ENNReal.ofReal_one]

/-- Integrals against the Gibbs measure are weighted integrals against the product prior. -/
theorem integral_wilsonMeasure [IsProbabilityMeasure ν] (hφ : Measurable φ) {c : ℝ}
    (hc : ∀ g, |φ g| ≤ c) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (LatticeLink X ι → G) → E) :
    ∫ U, g U ∂wilsonMeasure ν e φ P =
      ∫ U, (wilsonWeight e φ P U / wilsonPartition ν e φ P) • g U ∂Measure.pi fun _ ↦ ν := by
  have hZ := wilsonPartition_pos (ν := ν) (e := e) (P := P) hφ hc
  rw [wilsonMeasure, integral_withDensity_eq_integral_toReal_smul
    (f := fun U ↦ ENNReal.ofReal (wilsonWeight e φ P U / wilsonPartition ν e φ P))
    (ENNReal.measurable_ofReal.comp ((measurable_wilsonWeight e hφ P).div_const _))
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (wilsonWeight_pos e φ P U).le hZ.le)]

/-- **Symmetries of the Gibbs measure**: a map of the gauge fields preserving the product prior and
the action `∑_{p ∈ P} φ(U_p)` preserves the Gibbs measure. -/
theorem integral_comp_wilsonMeasure [IsProbabilityMeasure ν] (hφ : Measurable φ) {c : ℝ}
    (hc : ∀ g, |φ g| ≤ c) {T : (LatticeLink X ι → G) → LatticeLink X ι → G}
    (hT : MeasurePreserving T (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν))
    (hS : ∀ U, ∑ p ∈ P, φ (plaquetteHolonomy e (T U) p) = ∑ p ∈ P, φ (plaquetteHolonomy e U p))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : (LatticeLink X ι → G) → E}
    (hg : AEStronglyMeasurable g (Measure.pi fun _ ↦ ν)) :
    ∫ U, g (T U) ∂wilsonMeasure ν e φ P = ∫ U, g U ∂wilsonMeasure ν e φ P := by
  rw [integral_wilsonMeasure hφ hc, integral_wilsonMeasure hφ hc]
  have hw : ∀ U, wilsonWeight e φ P (T U) = wilsonWeight e φ P U := fun U ↦ by
    rw [wilsonWeight, wilsonWeight, hS]
  set Z := wilsonPartition ν e φ P
  have hh : AEStronglyMeasurable (fun V ↦ (wilsonWeight e φ P V / Z) • g V)
      (Measure.map T (Measure.pi fun _ ↦ ν)) := by
    rw [hT.map_eq]
    exact (((measurable_wilsonWeight e hφ P).div_const Z).aestronglyMeasurable).smul hg
  calc ∫ U, (wilsonWeight e φ P U / Z) • g (T U) ∂(Measure.pi fun _ ↦ ν)
      = ∫ U, (fun V ↦ (wilsonWeight e φ P V / Z) • g V) (T U) ∂(Measure.pi fun _ ↦ ν) := by
        simp only [hw]
    _ = ∫ V, (wilsonWeight e φ P V / Z) • g V ∂(Measure.map T (Measure.pi fun _ ↦ ν)) :=
        (integral_map hT.measurable.aemeasurable hh).symm
    _ = _ := by rw [hT.map_eq]

end LatticeGauge
