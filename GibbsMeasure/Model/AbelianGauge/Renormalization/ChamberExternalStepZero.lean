/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepReblock

/-!
# The external scalar map at the zero external connection

QED3.tex 31a47c5 eq:rgnl-external-scalar-map (l.12659–12663):
`𝔓_{k+1}(Y, 𝒞') = ∑_{X̄^L = LY} (𝔓_k(X, 𝒞'_L) + E_k^det(X, 𝒞'_L))` with
`E_k^det(X, 𝒞) = E^d_k(X, 𝒞) - E^d_k(X, 0)` (l.12643–12644). At `𝒞' = 0` the determinant part
vanishes and the scaled connection is zero, so the total external scalar of the outgoing polymers
is the total of the incoming ones. Along the trajectory the print records `𝔓_j(X, 0) = 0`
(prop:rgfl-continuation, l.13612–13613); this file states the step of that clause and the
equality of the two external sums that the side change of the step's output reads (the premise of
`exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_chamberFlowPairActivity_of_rate`).

* `AbelianGauge.sum_chamberExternalStep_connectedPolymers_zero`:
  `∑_Y 𝔓_{k+1}(Y, 0) = ∑_X 𝔓_k(X, 0)` over the connected polymers.
* `AbelianGauge.chamberExternalStep_apply_zero_of_forall`: `𝔓_k(·, 0) = 0` gives
  `𝔓_{k+1}(·, 0) = 0`.
* `AbelianGauge.sum_eq_sum_chamberExternalStep_zero_iff`: an external sum equals the outgoing one
  at `0` iff it equals the incoming one.
* `AbelianGauge.sum_eq_sum_chamberExternalStep_zero_of_forall`: the equality of the sums for two
  families vanishing at `0`.

## References

* QED3.tex 31a47c5: l.12643–12644, l.12659–12663, l.13612–13613, l.14080–14081.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open Extraction

section ExternalZero

variable {ρ : ℝ} {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **At the zero external connection the external scalar map keeps the total external scalar**
(QED3.tex 31a47c5 eq:rgnl-external-scalar-map l.12659–12663 at `𝒞' = 0`, with
`E_k^det(X, 0) = 0`, l.12643–12644): over the outgoing polymers `𝒫_{k+1} = connectedPolymers K'`
and the incoming `𝒫_k = connectedPolymers (L K')`, `∑_Y 𝔓_{k+1}(Y, 0) = ∑_X 𝔓_k(X, 0)`, for every
family `𝔓_k`. -/
theorem sum_chamberExternalStep_connectedPolymers_zero (k : ℕ) (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ) :
    ∑ Y ∈ connectedPolymers K',
        chamberExternalStep ρ L M K' k m q αχ (connectedPolymers (L * K')) 𝔓 Y 0 =
      ∑ X ∈ connectedPolymers (L * K'), 𝔓 X 0 := by
  have hs : (connectionScale L (L ^ k) (M * K')
      ((0 : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ), 0)).1 = 0 := by
    funext l
    simp only [connectionScale, Pi.zero_apply, mul_zero]
  rw [sum_chamberExternalStep_connectedPolymers, hs]
  simp only [externalDeterminant, sub_self, sum_const_zero, add_zero]

/-- **The clause `𝔓_j(X, 0) = 0` passes through the external scalar map** (QED3.tex 31a47c5
prop:rgfl-continuation l.13612–13613, one level of the induction, by
eq:rgnl-external-scalar-map l.12659–12663 and `E_k^det(X, 0) = 0`): if the incoming family
vanishes at the zero connection, so does the outgoing one, on every polymer `Y`. -/
theorem chamberExternalStep_apply_zero_of_forall (k : ℕ) (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    {𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ}
    (h𝔓 : ∀ X, 𝔓 X 0 = 0) (Y : Finset (Fin 3 → ZMod K')) :
    chamberExternalStep ρ L M K' k m q αχ 𝒳 𝔓 Y 0 = 0 := by
  rw [chamberExternalStep_zero]
  exact sum_eq_zero fun X _ ↦ h𝔓 X

/-- **The external sums read by the side change of the step's output** (QED3.tex 31a47c5 proof of
thm:term-density l.14182–14186, the premise `∑_X 𝔓'(X, 0) = ∑_Y 𝔓_{k+1}(Y, 0)` of
`exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_chamberFlowPairActivity_of_rate`
at the outgoing family of the step): for any family `𝔓'` on any polymer set, its total at the zero
connection equals the outgoing total of the step iff it equals the incoming total
`∑_{X ∈ connectedPolymers (L K')} 𝔓_k(X, 0)`. -/
theorem sum_eq_sum_chamberExternalStep_zero_iff (k : ℕ) (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    {Cb : Type*} {T' : ℕ} (Pol' : Finset (Finset Cb))
    (𝔓' : Finset Cb → (LatticeLink (Fin 3 → ZMod T') (Fin 3) → ℂ) → ℂ) :
    ∑ X ∈ Pol', 𝔓' X 0 = ∑ Y ∈ connectedPolymers K',
        chamberExternalStep ρ L M K' k m q αχ (connectedPolymers (L * K')) 𝔓 Y 0 ↔
      ∑ X ∈ Pol', 𝔓' X 0 = ∑ X ∈ connectedPolymers (L * K'), 𝔓 X 0 := by
  rw [sum_chamberExternalStep_connectedPolymers_zero]

/-- **The external sums agree for families vanishing at the zero connection** (QED3.tex 31a47c5
l.13612–13613, `𝔓_j(X, 0) = 0`, as a HYPOTHESIS on the two families; l.14182–14186): if the
incoming family `𝔓_k` of the step and a family `𝔓'` vanish at `0`, then
`∑_{X ∈ Pol'} 𝔓'(X, 0) = ∑_{Y ∈ connectedPolymers K'} 𝔓_{k+1}(Y, 0)`, the premise of
`exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_chamberFlowPairActivity_of_rate` at the
outgoing family of the step. -/
theorem sum_eq_sum_chamberExternalStep_zero_of_forall (k : ℕ) (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    {𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ}
    (h𝔓 : ∀ X, 𝔓 X 0 = 0) {Cb : Type*} {T' : ℕ} (Pol' : Finset (Finset Cb))
    {𝔓' : Finset Cb → (LatticeLink (Fin 3 → ZMod T') (Fin 3) → ℂ) → ℂ}
    (h𝔓' : ∀ X, 𝔓' X 0 = 0) :
    ∑ X ∈ Pol', 𝔓' X 0 = ∑ Y ∈ connectedPolymers K',
        chamberExternalStep ρ L M K' k m q αχ (connectedPolymers (L * K')) 𝔓 Y 0 := by
  rw [sum_chamberExternalStep_connectedPolymers_zero]
  simp only [h𝔓, h𝔓', sum_const_zero]

end ExternalZero

end AbelianGauge
