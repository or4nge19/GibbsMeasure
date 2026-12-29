/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvatureOf

/-!
# (7) on the plaquettes where the print defines `(∂V)(p′)`: the predicate alone

T. Bałaban, CMP 102 (1985), 277–309; (7) on p. 278 (Introduction). The predicate
`MixedCurvatureSmallOnDefinedOf` and the implication from the full condition, moved verbatim from
`MixedCurvatureOnDefined` (which imports this module) into a module that imports only
`MixedCurvatureOf`: the owed lgt leaf
`exists_minimalOrbit_and_unique_criticalOrbit_of_torusConfiguration` names the predicate, and its
statement needs neither the counterexamples nor the action of `MixedCurvatureOnDefined`.

* `MixedCurvatureSmallOnDefinedOf`: (7) on every plaquette of `Λ_j`, `j ≥ 1`, and on the
  plaquettes of `Λ_0` whose four bonds belong to `Λ_0` (a READING of (7) at `j = 0`);
* `MixedCurvatureSmallOf.mixedCurvatureSmallOnDefinedOf`: the full condition implies it.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

variable (Ω) in
/-- **The curvature of the mixed data is small on the plaquettes where it is defined**, for the
one-step maps `A` (CMP 102b (1985) (7), with its explanation, Introduction p. 278): on every
plaquette of `Λ_j`, `j = K - i ≥ 1`, whose bonds off the data read the average `V̄_b` of the data
of `Λ_{j-1}` ("then it means that `y, z ∈ Λ_{j−1}`"), and on the plaquettes of `Λ_0` all four of
whose bonds belong to `Λ_0` (`retainedBonds` at the finest level), where `(∂V)(p′) = V(∂p′)`. On a
plaquette of `Λ_0` with a bond outside `Λ_0` (a bond with no end point in `Ω₀`, on the outer
boundary of `Ω₀`) the print defines nothing: there is no `Λ_{-1}`, and `V` is given on `𝔅_k` only.
The full condition `MixedCurvatureSmallOf` reads `1` there.

A READING of CMP 102b (7) at `j = 0`. The print (p. 278) defines `(∂V)(p′) = V(∂p′)` explicitly
only when the four vertices of `p′` are in `Λ_j`; plaquettes of `Λ_0` with three, or two
opposite, corners in `Ω₀` are admitted here because their four bonds are bonds of `Λ_0` under the
convention of p. 277 (CMP 99a p. 77) and no bond is to be replaced. For `j ≥ 1` the clause is the
print's on a domain sequence of separation `ϱ ≥ 2dL` (`mem_retainedBonds_succ_of_isMixedPlaquette`);
at smaller separations a bond off the data reads `1` where its cone leaves the data. This
condition does not make the class `domainRegularSet … (Ω 0)` (CMP 99a (1.7): configurations on
`T_η`, plaquettes with a corner in `Ω₀`) non-empty on the fibre of the data, and is not by itself
the premise of a Theorem 1 with that class. -/
def MixedCurvatureSmallOnDefinedOf (ε₁ : ℝ) (Φ : MixedField ι n L N K Ω)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) : Prop :=
  ∀ (i : Fin (K + 1)) (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι),
    IsMixedPlaquette Ω i p →
      ((i : ℕ) < K ∨ ∀ b ∈ p.links (Pi.single · 1), b ∈ retainedBonds L N K Ω i) →
        ‖((mixedHolonomyOf Ω Φ A i p : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ε₁

/-- **The full condition implies the condition on the defined plaquettes.** -/
theorem MixedCurvatureSmallOf.mixedCurvatureSmallOnDefinedOf {ε₁ : ℝ}
    {Φ : MixedField ι n L N K Ω}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (h : MixedCurvatureSmallOf Ω ε₁ Φ A) : MixedCurvatureSmallOnDefinedOf Ω ε₁ Φ A :=
  fun i p hp _ ↦ h i p hp

end LatticeGauge.LargeField
