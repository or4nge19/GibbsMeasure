/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairProducedMasses
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ForwardTrajectory

/-!
# The produced pairs of the flow are a forward trajectory

QED3.tex 31a47c5 l.13520–13540: the produced masses and activities of the pair trajectory,
`AbelianGauge.chamberFlowPairProduced` (with the truncated step maps and the real part of the
extracted mass), are the forward trajectory `AbelianGauge.forwardTrajectory` of the coupling
recursion at the extracted mass `E ↦ Re m(E)` (`chamberFlowPairMassExtraction`) and the step
maps `chamberFlowPairStep`. This file owns that identification,
`AbelianGauge.chamberFlowPairProduced_eq_forwardTrajectory`.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer SimpleGraph

variable (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]

/-- **The produced pairs are the forward trajectory** (QED3.tex 31a47c5 l.13520–13540):
`chamberFlowPairProduced` from `m_in` is `forwardTrajectory` from `m_in`, with `L` read in `ℝ`,
the extracted mass `Re m(𝓔_j)` of `chamberFlowPairMassExtraction` and the pair step maps
`chamberFlowPairStep`, at every level. -/
theorem chamberFlowPairProduced_eq_forwardTrajectory (min : ℝ) (j : ℕ) :
    chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 min j =
      forwardTrajectory (L : ℝ)
        (fun i E ↦ (chamberFlowPairMassExtraction L m T K vK ε α κ i E).re)
        (chamberFlowPairStep ρ L m T K vK ε α κ bE mbar p0) min j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [forwardTrajectory_succ, ← ih]
    rfl

end AbelianGauge
