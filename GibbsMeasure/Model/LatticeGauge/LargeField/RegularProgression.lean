/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepInterface

/-!
# The prescribed-prefix progression of a step

`YM3/YM3_main.tex` @5d883a6 (YM3), the real progression (eq:real-progression-recursion,
L43784–43798; Proposition II-147-20; rs113 (6.8)): for a prescribed prefix `x₀, …, x_j`, starting
with the empty array, at height `h` the actual step at `t = x = x_h` is applied to the earlier
families and increments `(E^{(i)}, b_i)_{i ≤ h}`, `b_i = L⁻¹ x_{i-1} - x_i`, with empty last slot:
`E^{(h+1)} = 𝐍^{(h+1)} + 𝐅[x_h, x_h; (E^{(i)}, b_i)_{i ≤ h}]`. A prefix is prescribed, so its
increments need not be coefficients previously extracted (L43784–43787, rs113 §6.4).

* `emptyArray`: the empty array of earlier families (height `0`): no family, no increment.
* `prescribedProgression L step j p`: the families `E^{(1)}, …, E^{(j+1)}` (slots `1, …, j + 1` of
  one `Pointed`), by structural recursion on the length of the prefix: slot `h + 1` is the output
  of `step h x_h` (the step at `t = x = x_h`, the real diagonal `τ = 1`) at the array of the slots
  `≤ h` of the restricted prefix, its increments (the `Fin h` slot `i` is `b_{i+1}`) and the zero
  unpointed families (the real progression). The step reads one real coupling: the real
  progression only evaluates the step at `t = x` (L43795–43798).
* `prescribedProgression_succ_last`, `prescribedProgression_succ_of_ne`: the new slot is the step
  output; every other slot is that of the restricted prefix.

The step is the actual step of the construction (II-53-25, rs113 (6.7), `actualStep` in
`RegularCoefficient.lean`): `realStepOutput` (`RealStep.lean`, `𝐍^{(k+1)} + 𝐅[𝕍′]` at `τ = 1`) at
the actual shift and the fourth potential `𝕍′[𝔤]` of the earlier array (II-52-78). The regular
finite families (`regularFinite`) are this progression at that step, zero off the admitted
prefixes.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {L N K M : ℕ}

variable (ι n L N K M) in
/-- **The empty array of earlier families** (L43793: "Starting with the empty array"): height `0`,
the zero pointed and unpointed families and no increment. -/
def emptyArray : EarlierArray ι n L N K M 0 :=
  (0, Fin.elim0, 0)

variable (L) in
/-- **The prescribed-prefix progression** of a step operation (eq:real-progression-recursion,
L43788–43798; rs113 (6.8)): at the prefix `p = (x₀, …, x_j)`, the families `E^{(1)}, …, E^{(j+1)}`
in the slots `1, …, j + 1`. For `j = 0` it is `step 0 x₀` at the empty array; for `j + 1` the
slots `≤ j + 1` are those of the restricted prefix `(x₀, …, x_j)` (`Fin.init`), and slot `j + 2` is
`step (j + 1) x_{j+1}` at the array of these slots, the increments
`b_{i+1} = L⁻¹ x_i - x_{i+1}` and the zero unpointed families. -/
def prescribedProgression
    (step : (h : ℕ) → ℝ → EarlierArray ι n L N K M h → Pointed ι n L N K M) :
    (j : ℕ) → Prefix j → Pointed ι n L N K M
  | 0 => fun p ↦ step 0 (p 0) (emptyArray ι n L N K M)
  | j + 1 => fun p ↦ fun i ↦
      if i = j + 2 then
        step (j + 1) (p (Fin.last _))
          (prescribedProgression step j (Fin.init p),
            fun l ↦ (L : ℝ)⁻¹ * p l.castSucc - p l.succ, 0) i
      else prescribedProgression step j (Fin.init p) i

/-- **The new slot is the step output** (L43795–43797). -/
theorem prescribedProgression_succ_last
    (step : (h : ℕ) → ℝ → EarlierArray ι n L N K M h → Pointed ι n L N K M) (j : ℕ)
    (p : Prefix (j + 1)) :
    prescribedProgression L step (j + 1) p (j + 2) =
      step (j + 1) (p (Fin.last _))
        (prescribedProgression L step j (Fin.init p),
          fun l ↦ (L : ℝ)⁻¹ * p l.castSucc - p l.succ, 0) (j + 2) := by
  simp only [prescribedProgression, ↓reduceIte]

/-- **The earlier slots are those of the restricted prefix.** -/
theorem prescribedProgression_succ_of_ne
    (step : (h : ℕ) → ℝ → EarlierArray ι n L N K M h → Pointed ι n L N K M) (j : ℕ)
    (p : Prefix (j + 1)) {i : ℕ} (hi : i ≠ j + 2) :
    prescribedProgression L step (j + 1) p i = prescribedProgression L step j (Fin.init p) i := by
  simp only [prescribedProgression, hi, ↓reduceIte]

end LatticeGauge.LargeField
