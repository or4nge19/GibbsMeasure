/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SpecialUnitary
public import Mathlib.Probability.Kernel.Basic

/-!
# The constraint kernel of the block average is Markov

The constraint `δ(M(U) V⁻¹)` of the renormalisation operations, integrated in the **output**
variable `V`, has total mass one at every fine field `U` ([CA] Thm `4.33:thm-stability`, (h7)).
This is the Markov property of `U ↦ δ_{M̂(U)}` for the block average `M̂` made total by the value
`1` off its domain (`totalBlockAverageMap`, research note RS12 `notes_measure_bridge.md` (5.1)):
`M̂` is measurable (`measurable_totalBlockAverageMap`) since the domain is open
(`measurableSet_torusSpecialUnitaryBlockAverageDomain`) and the average is continuous on it
(`continuousOn_torusSpecialUnitaryBlockAverageMap`), and the kernel `blockAverageKernel` is Markov
(`blockAverageKernel_apply_univ`). It is not a statement about the inverse fibres of `M` and needs
neither a common-fibre chart nor reverse absolute continuity (RS12 §5.4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {L N : ℕ}

variable (ι n L N) in
/-- **The total block average** `M̂` (RS12 `notes_measure_bridge.md` (5.1)): the block average on
its domain and `1` off it. -/
noncomputable def totalBlockAverageMap :
    (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ := by
  classical
  exact (torusSpecialUnitaryBlockAverageDomain L N).piecewise
    (torusSpecialUnitaryBlockAverageMap L N) 1

theorem totalBlockAverageMap_of_mem
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : U ∈ torusSpecialUnitaryBlockAverageDomain L N) :
    totalBlockAverageMap ι n L N U = torusSpecialUnitaryBlockAverageMap L N U := by
  classical
  simp only [totalBlockAverageMap]
  convert Set.piecewise_eq_of_mem _ _ _ hU

variable [NeZero L] [NeZero N]

/-- **The total block average is measurable.** -/
theorem measurable_totalBlockAverageMap : Measurable (totalBlockAverageMap ι n L N) := by
  classical
  simp only [totalBlockAverageMap]
  convert (continuousOn_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n) (L := L)
    (N := N)).measurable_piecewise continuousOn_const
    measurableSet_torusSpecialUnitaryBlockAverageDomain

variable (ι n L N) in
/-- **The constraint kernel** `U ↦ δ_{M̂(U)}` of the block average. -/
noncomputable def blockAverageKernel :
    Kernel (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
      (LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ) :=
  Kernel.deterministic (totalBlockAverageMap ι n L N) measurable_totalBlockAverageMap

instance isMarkovKernel_blockAverageKernel : IsMarkovKernel (blockAverageKernel ι n L N) := by
  unfold blockAverageKernel
  infer_instance

/-- **Unit mass in the output variable** ([CA] Thm `4.33:thm-stability`, (h7)): at every fine
field, `∫ dV δ(M̂(U) V⁻¹) = 1`. -/
theorem blockAverageKernel_apply_univ
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    blockAverageKernel ι n L N U univ = 1 :=
  measure_univ

/-- **On its domain the kernel is the Dirac mass at the block average.** -/
theorem blockAverageKernel_apply_of_mem
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : U ∈ torusSpecialUnitaryBlockAverageDomain L N) :
    blockAverageKernel ι n L N U = Measure.dirac (torusSpecialUnitaryBlockAverageMap L N U) := by
  rw [blockAverageKernel, Kernel.deterministic_apply, totalBlockAverageMap_of_mem hU]

end LatticeGauge
