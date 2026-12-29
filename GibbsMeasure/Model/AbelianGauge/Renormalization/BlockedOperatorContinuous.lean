/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensity

/-!
# The blocked operator depends continuously on the connection data

The blocked operator `F_∞ = D_B + μ + b Q♯ Q` at a complex connection is a polynomial in the
link phases, their inverses and the block phases. On a topological parameter space it is
continuous wherever the link phases are continuous and do not vanish and the block phases are
continuous: no invertibility is needed (the coarse operator needs `det F_∞ ≠ 0`,
`AffineSignedPerm.continuousOn_coarseOperatorC`). This file owns:

* `ChamberDirac.continuousOn_terminalFineMaps`: the penalized fine operator `R + b Q' Q` is
  continuous where `R`, `Q`, `Q'` are;
* `AffineSignedPerm.continuousOn_blockedOperatorC`: the blocked operator is continuous in the
  connection data.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace ChamberDirac

/-- **The penalized fine operator `R + b Q' Q` is continuous** where the fine operator and the
two block maps are. -/
theorem continuousOn_terminalFineMaps {ι κ : Type*} [Fintype κ] {Θ : Type*}
    [TopologicalSpace Θ] {S : Set Θ} {R : Θ → Matrix ι ι ℂ} {Q : Θ → Matrix κ ι ℂ}
    {Q' : Θ → Matrix ι κ ℂ} (b : ℝ) (hR : ContinuousOn R S) (hQ : ContinuousOn Q S)
    (hQ' : ContinuousOn Q' S) :
    ContinuousOn (fun θ ↦ terminalFineMaps (R θ) (Q θ) (Q' θ) b) S := by
  rw [continuousOn_iff_continuous_domRestrict] at hR hQ hQ' ⊢
  have h : Continuous fun θ : S ↦ terminalFineMaps (R θ) (Q θ) (Q' θ) b :=
    hR.add ((hQ'.matrix_mul hQ).const_smul (b : ℂ))
  exact h

end ChamberDirac

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) {Θ : Type*} [TopologicalSpace Θ] {S : Set Θ}

/-- **The blocked operator is continuous in the connection data**: where the link phases are
continuous and do not vanish and the block phases are continuous. No invertibility is needed. -/
theorem continuousOn_blockedOperatorC {z : Θ → CubicalCell X (Fin (n + 1)) 1 → ℂ}
    {ψ : Θ → X → ℂˣ} (hz : ∀ l, ContinuousOn (fun θ ↦ z θ l) S)
    (hz0 : ∀ θ ∈ S, ∀ l, z θ l ≠ 0) (hψ : ∀ x, ContinuousOn (fun θ ↦ (ψ θ x : ℂ)) S) :
    ContinuousOn (fun θ ↦ blockedOperatorC p γ w ρ β η b μ (z θ) (ψ θ)) S := by
  obtain ⟨hQ, hQ'⟩ := continuousOn_blockAverageUnits_blockLiftUnits (s := s) (n := n) β hψ
  exact ChamberDirac.continuousOn_terminalFineMaps b
    (continuousOn_chamberDiracC_sum p γ w ρ η μ hz hz0) hQ hQ'

end AffineSignedPerm

/-! ### Axiom guards -/

/-- info:
'ChamberDirac.continuousOn_terminalFineMaps'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.continuousOn_terminalFineMaps

/-- info:
'AffineSignedPerm.continuousOn_blockedOperatorC'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.continuousOn_blockedOperatorC
