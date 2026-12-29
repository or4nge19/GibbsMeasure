/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.TracelessDiagonal
public import GibbsMeasure.Model.LatticeGauge.SingleLink
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricMinimum
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCritical

/-!
# Curved backgrounds from a one-link coarse field

Formula (A1) of rs123 is the existing selected analytic background evaluated at
a traceless diagonal field supported on one coarse link. The configuration
uses the native constrained-critical chart, independently of its minimum property.
-/

@[expose] public section

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

open Matrix.specialUnitaryGroup Matrix.tracelessSelfAdjoint

/-- The analytic background of `diag(t, -t, 0, …)` on the coarse link `(0, μ)`. -/
noncomputable def singleLinkBackground (L N : ℕ) [NeZero L] [NeZero N] (o : List ι)
    (i j : n) (μ : ι) (r t : ℝ) :
    LatticeLink (ι → ZMod (L * N)) ι → specialUnitaryGroup n ℂ :=
  selectedBackground n L N o (barycentricCoarseLogC L N r)
    (Pi.single ⟨0, μ⟩ (diagonalSub i j t))

omit [NeZero L] [NeZero N] in
/-- The coarse exponential input is exactly a one-link special unitary field. -/
theorem expI_single_diagonalSub (i j : n) (μ : ι) (t : ℝ) :
    (fun c : LatticeLink (ι → ZMod N) ι ↦
      expI ((Pi.single ⟨0, μ⟩ (diagonalSub i j t) :
        LatticeLink (ι → ZMod N) ι → tracelessSelfAdjoint n) c)) =
        Pi.mulSingle ⟨0, μ⟩ (expI (diagonalSub i j t)) := by
  funext c
  by_cases hc : c = ⟨0, μ⟩
  · simp [hc]
  · simp [Pi.single_apply, hc, expI]

omit [NeZero L] [NeZero N] in
/-- The one-link Lie input depends continuously on its angle. -/
theorem continuous_single_diagonalSub (i j : n) (μ : ι) :
    Continuous fun t : ℝ ↦
      (Pi.single ⟨0, μ⟩ (diagonalSub i j t) :
        LatticeLink (ι → ZMod N) ι → tracelessSelfAdjoint n) := by
  exact continuous_pi fun c ↦ by
    by_cases hc : c = ⟨0, μ⟩
    · simpa [hc] using continuous_diagonalSub i j
    · simpa [Pi.single_apply, hc] using
        (continuous_const : Continuous fun _ : ℝ ↦ (0 : tracelessSelfAdjoint n))

/-- Formula (A1) passes through the flat field at angle zero. -/
theorem singleLinkBackground_zero (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (i j : n) (μ : ι)
    {r : ℝ}
    (hG : barycentricCoarseLogC (A := Matrix n n ℂ) (ι := ι) L N r 0 = 0 ∧
      AnalyticAt ℂ (barycentricCoarseLogC (A := Matrix n n ℂ) (ι := ι) L N r) 0 ∧
      ∀ h : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ,
        HasDerivAt (fun t : ℝ ↦ barycentricCoarseLogC L N r (t • h))
        (linearAverageC L N h) 0) :
    singleLinkBackground L N o i j μ r 0 = 1 := by
  simp only [singleLinkBackground, diagonalSub_zero, Pi.single_zero]
  exact selectedBackground_zero ho ho' hG

/-- Formula (A1) is continuous at the flat field. -/
theorem continuousAt_singleLinkBackground (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (i j : n) (μ : ι) {r : ℝ}
    (hG : barycentricCoarseLogC (A := Matrix n n ℂ) (ι := ι) L N r 0 = 0 ∧
      AnalyticAt ℂ (barycentricCoarseLogC (A := Matrix n n ℂ) (ι := ι) L N r) 0 ∧
      ∀ h : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ,
        HasDerivAt (fun t : ℝ ↦ barycentricCoarseLogC L N r (t • h))
        (linearAverageC L N h) 0) :
    ContinuousAt (singleLinkBackground L N o i j μ r) 0 := by
  exact (continuousAt_selectedBackground ho ho' hG).comp_of_eq
    (continuous_single_diagonalSub i j μ).continuousAt (by simp)

omit [NeZero L] [NeZero N] in
/-- Every coarse plaquette defect of the input of (A1) is at most the angle. -/
theorem norm_plaquetteHolonomy_single_diagonalSub_sub_one_le (hN : 2 ≤ N)
    (i j : n) (μ : ι) (t : ℝ) (p : LatticePlaquette (ι → ZMod N) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1)
        (Pi.mulSingle (⟨0, μ⟩ : LatticeLink (ι → ZMod N) ι)
          (expI (diagonalSub i j t))) p : specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      |t| := by
  rcases plaquetteHolonomy_mulSingle_eq_one_or_eq_or_eq_inv (Pi.single · 1)
    (pi_single_ne_zero hN) (⟨0, μ⟩ : LatticeLink (ι → ZMod N) ι)
    (expI (diagonalSub i j t)) p with h | h | h
  · simp [h]
  · rw [h]
    exact norm_expI_diagonalSub_sub_one_le i j t
  · rw [h]
    change ‖(((toUnitary (expI (diagonalSub i j t)))⁻¹ :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ |t|
    rw [CStarRing.norm_coe_unitary_inv_sub_one]
    exact norm_expI_diagonalSub_sub_one_le i j t

omit [NeZero L] [NeZero N] in
/-- The retained plaquette at the exceptional link is the displayed diagonal exponential. -/
theorem plaquetteHolonomy_single_diagonalSub_base (hN : 2 ≤ N)
    (i j : n) {μ ν : ι} (hμν : μ < ν) (t : ℝ) :
    ((plaquetteHolonomy (Pi.single · 1)
      (Pi.mulSingle (⟨0, μ⟩ : LatticeLink (ι → ZMod N) ι)
        (expI (diagonalSub i j t))) ⟨0, μ, ν, hμν⟩ : specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) =
      diagonal fun k ↦ Complex.exp
        (Complex.I * ((Pi.single i t - Pi.single j t : n → ℝ) k : ℂ)) := by
  rw [plaquetteHolonomy_mulSingle_base (Pi.single · 1) hμν
    (pi_single_ne_zero hN ν)]
  exact coe_expI_diagonalSub i j t

end LatticeGauge.LargeField
