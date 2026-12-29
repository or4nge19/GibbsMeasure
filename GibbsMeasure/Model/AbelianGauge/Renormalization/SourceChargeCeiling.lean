/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.OrderedChoice

/-!
# Choosing the source terminal ceiling below an additional construction bound

QED3.tex l.21143–21149 allows any positive running ceiling below `exp(-V₀)`.
The terminal ceiling remains the defined half-supremum, l.21214–21226, at the
calibrated terminal constant. An additional positive bound fixed before the physical
parameters can therefore be met by the same construction.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- The source's defined terminal ceiling is below its running ceiling. -/
theorem terminalChargeCeiling_le_running {eBar0 ε : ℝ} {L : ℕ}
    {M C0 cKappa CSigma gammaSigma x : ℝ}
    (hx : x ∈ terminalCeilingSet eBar0 ε L M C0 cKappa CSigma gammaSigma) :
    terminalChargeCeiling eBar0 ε L M C0 cKappa CSigma gammaSigma ≤ eBar0 :=
  (terminalChargeCeiling_mem hx).2.2.1.trans (min_le_left _ _)

/-- A source-permitted running ceiling makes the defined half-supremum terminal ceiling
meet any additional positive bound fixed before the physical parameters. The terminal
constant is exactly the calibrated `C₀`; its inventory and geometric conditions are retained. -/
theorem exists_runningChargeCeiling_terminalChargeCeiling_le {ε : ℝ}
    (hε : 0 < ε) (hεmax : ε ≤ orderedEpsilon) {L : ℕ} (hL : 2 ≤ L)
    {M : ℝ} (hM : 1 ≤ M) (a' κ' CPph γP γF cKappa CSigma gammaSigma V₀ U : ℝ)
    (hγF : 0 < γF) (hγS : 0 < gammaSigma) (hU : 0 < U) :
    ∃ eBar0 : ℝ, 0 < eBar0 ∧ eBar0 < Real.exp (-V₀) ∧
      let C0 := terminalCalibConst CPph γP (fermionCalibConst L a' κ' M) γF
      let eBar1 := terminalChargeCeiling eBar0 ε L M C0 cKappa CSigma gammaSigma
      0 < eBar1 ∧
      eBar1 ∈ terminalCeilingSet eBar0 ε L M C0 cKappa CSigma gammaSigma ∧
      eBar1 ≤ U := by
  let eBar0 := min U (Real.exp (-V₀)) / 2
  have h0 : 0 < eBar0 := half_pos (lt_min hU (Real.exp_pos _))
  have hU0 : eBar0 ≤ U :=
    (half_le_self (le_of_lt (lt_min hU (Real.exp_pos _)))).trans (min_le_left _ _)
  have hV : eBar0 < Real.exp (-V₀) :=
    (half_lt_self (lt_min hU (Real.exp_pos _))).trans_le (min_le_right _ _)
  obtain ⟨V₁, -, hx⟩ := exists_min_mem_terminalCeilingSet hε hεmax hL hM a' κ' CPph γP
    hγF cKappa CSigma hγS h0
  obtain ⟨he1, hmem⟩ := terminalChargeCeiling_mem hx
  exact ⟨eBar0, h0, hV, he1, hmem, (terminalChargeCeiling_le_running hx).trans hU0⟩

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.terminalChargeCeiling_le_running'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.terminalChargeCeiling_le_running

/-- info:
'AbelianGauge.exists_runningChargeCeiling_terminalChargeCeiling_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_runningChargeCeiling_terminalChargeCeiling_le
