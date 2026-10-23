/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.SourceShift
public import GibbsMeasure.Model.AbelianGauge.FluxSector
public import GibbsMeasure.Model.AbelianGauge.Measure
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# Sectorwise source shifts for abelian gauge configurations

The quotient measure on abelian gauge configurations is translation invariant.  Translating a
configuration by a real potential `a` preserves its integer flux sector, adds `d a` to its field
strength, and therefore completes the Maxwell square.

`AbelianGauge.integral_indicator_fluxSector_exp_pairing_eq_shift` is the real-source identity in
[RR1, Proposition 3.2 `prop:external-shift`, lines 1333--1348], before specializing the remaining
weight to the chamber determinant and analytically continuing the source.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain Set
open scoped Pointwise

namespace AbelianGauge

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  {e : ι → X} {r : ℝ} {k : ℕ}

omit [Fintype X] in
/-- Translation on real cochains times integer cocycles is measurable. -/
theorem measurable_add_right_configurationRepresentative
    (p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :
    Measurable fun q : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦ q + p := by
  have hz : Measurable fun q :
      (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦ q.2 + p.2 := by
    apply Measurable.subtype_mk
    change Measurable fun q :
      (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦
        (q.2 : CubicalCell X ι (k + 1) → ℤ) + p.2
    fun_prop
  exact (measurable_fst.add measurable_const).prodMk hz

omit [Fintype X] in
/-- Translation by a configuration with a chosen representative is measurable. -/
theorem measurable_add_mk
    (p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :
    Measurable fun c : Configuration e r k ↦ c + (p : Configuration e r k) := by
  refine measurable_from_quotient.2 ?_
  change Measurable fun q : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦
    ((q + p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) : Configuration e r k)
  exact measurable_mk.comp (measurable_add_right_configurationRepresentative p)

omit [Fintype X] in
/-- Translation by a configuration with a chosen representative as a measurable equivalence. -/
def addMkMeasurableEquiv
    (p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :
    Configuration e r k ≃ᵐ Configuration e r k where
  toFun c := c + (p : Configuration e r k)
  invFun c := c + ((-p :
    (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) : Configuration e r k)
  left_inv c := by simp
  right_inv c := by simp
  measurable_toFun := measurable_add_mk p
  measurable_invFun := measurable_add_mk (-p)

/-- The quotient measure on gauge configurations is translation invariant when the period is
positive. -/
theorem configuration_volume_isAddRightInvariant (hr : 0 < r) :
    (volume : Measure (Configuration e r k)).IsAddRightInvariant := by
  let ν := (volume : Measure (CubicalCell X ι k → ℝ)).prod
    (Measure.count : Measure (cocycles ℤ e (k + 1)))
  letI : ν.IsAddRightInvariant := Measure.prod.instIsAddRightInvariant
  letI : ν.IsAddLeftInvariant := ⟨fun p ↦ by
      simpa only [add_comm] using
        (Measure.IsAddRightInvariant.map_add_right_eq_self (μ := ν) p)⟩
  let t : Set ((CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :=
    (univ.pi fun _ ↦ Ico 0 r) ×ˢ univ
  refine ⟨fun c ↦ ?_⟩
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    let τ : ((CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) ≃ᵐ
        ((CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :=
      { toFun := fun q ↦ q + p
        invFun := fun q ↦ q + -p
        left_inv := fun q ↦ by simp
        right_inv := fun q ↦ by simp
        measurable_toFun := measurable_add_right_configurationRepresentative p
        measurable_invFun := measurable_add_right_configurationRepresentative (-p) }
    have hν : ν.map τ = ν :=
      Measure.IsAddRightInvariant.map_add_right_eq_self p
    have hτt : (ν.restrict t).map τ = ν.restrict (τ '' t) := by
      have h := τ.restrict_map ν (τ '' t)
      rw [hν, τ.injective.preimage_image] at h
      exact h.symm
    have ht := isAddFundamentalDomain (e := e) (k := k) hr
    have hpt := ht.vadd_of_comm p
    have hτt_eq : τ '' t = p +ᵥ t := by
      change (fun q ↦ q + p) '' t = (fun q ↦ p + q) '' t
      congr 1
      funext q
      exact add_comm q p
    have hpt' : IsAddFundamentalDomain (integerShift e r k).range.op (τ '' t) ν := by
      rw [hτt_eq]
      exact hpt
    calc
      Measure.map (· + ((p : Configuration e r k)))
          (volume : Measure (Configuration e r k)) =
          Measure.map (· + ((p : Configuration e r k)))
            ((ν.restrict t).map QuotientAddGroup.mk) := by
              rw [← volume_eq_map_restrict hr ht]
      _ = (ν.restrict t).map
          ((· + ((p : Configuration e r k))) ∘ QuotientAddGroup.mk) := by
            rw [Measure.map_map]
            · exact measurable_add_mk p
            · exact measurable_mk
      _ = (ν.restrict t).map (QuotientAddGroup.mk ∘ τ) := by
            congr 1
      _ = ((ν.restrict t).map τ).map QuotientAddGroup.mk := by
            rw [Measure.map_map]
            · exact measurable_mk
            · fun_prop
      _ = (ν.restrict (τ '' t)).map QuotientAddGroup.mk := by rw [hτt]
      _ = volume := by
            rw [volume_eq_map_restrict hr hpt']

section ProductTorus

variable {n : ι → ℕ} [∀ i, NeZero (n i)]

/-- **Sectorwise real source shift** ([RR1, Proposition 3.2, lines 1333--1348]).  For an arbitrary
complex weight `W`, translating by the configuration represented by `(a, 0)` preserves the flux
sector and gives the bilinear Gaussian factor `exp (⟨d a, d a⟩ / 2)`.

Specializing `W` to the zero-source chamber determinant makes `W (c + (a, 0))` the determinant in
the external connection `a`. -/
theorem integral_indicator_fluxSector_exp_pairing_eq_shift (hr : 0 < r)
    (w : Set.powersetCard ι (k + 1) → ℤ) (a : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ)
    (W : Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k → ℂ) :
    ∫ c, {c | fluxSector n r k c = w}.indicator (fun c ↦
        (Real.exp ((∑ p, coboundary (R := ℝ) (fun i : ι ↦
            (Pi.single i 1 : ∀ i, ZMod (n i))) k a p * fieldStrength _ r k c p) -
          (∑ p, fieldStrength _ r k c p ^ 2) / 2) : ℂ) * W c) c =
      (Real.exp ((∑ p, coboundary (R := ℝ) (fun i : ι ↦
          (Pi.single i 1 : ∀ i, ZMod (n i))) k a p ^ 2) / 2) : ℂ) *
        ∫ c, {c | fluxSector n r k c = w}.indicator (fun c ↦
          (Real.exp (-((∑ p, fieldStrength _ r k c p ^ 2) / 2)) : ℂ) *
            W (c + ((a, (0 : cocycles ℤ (fun i : ι ↦
              (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1))) :
                Configuration _ r k))) c := by
  letI : (volume : Measure (Configuration
      (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k)).IsAddRightInvariant :=
    configuration_volume_isAddRightInvariant hr
  let s : Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k :=
    (a, (0 : cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1)))
  have hs : fluxSector n r k s = 0 := by
    simp [s]
  have hFs : fieldStrength
      (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k s =
        coboundary (R := ℝ) (fun i : ι ↦
          (Pi.single i 1 : ∀ i, ZMod (n i))) k a := by
    ext p
    simp [s]
  have hsector (c : Configuration
      (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k) :
      c + s ∈ {c | fluxSector n r k c = w} ↔ c ∈ {c | fluxSector n r k c = w} := by
    simp only [mem_ofPred_eq, map_add, hs, add_zero]
  have h := integral_exp_sum_mul_sub_sum_sq_div_two_mul_eq_shift
    (fieldStrength (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k) s
    ({c | fluxSector n r k c = w}.indicator W)
    (addMkMeasurableEquiv
      (a, (0 : cocycles ℤ (fun i : ι ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1)))).measurableEmbedding
  rw [hFs] at h
  simpa only [s, indicator_apply, hsector, ite_mul, mul_ite, ite_apply, zero_mul, mul_zero]
    using h

end ProductTorus

end AbelianGauge
