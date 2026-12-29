/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Activity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffRestrict

/-!
# The charge-conjugation requirement of an activity family

The charge-conjugation requirement of [RN1, §2.2] on an activity family:
`Cg 𝓔(X; -𝒜, -𝒞) = 𝓔(X; 𝒜, 𝒞)`, where `Cg` is the algebra map of a linear map `cg` of the
generators (`ψ ↦ 𝖢 ψ̄`, `ψ̄ ↦ -𝖢 ψ` and the same rule on the Hölder generators).

* `IsChargeConjugate` and the submodule `chargeConjugate` of the families satisfying it.
* `IsChargeConjugate.repr_empty_neg`: the vacuum kernel is even in the connection,
  `𝓔_∅(X; -ζ) = 𝓔_∅(X; ζ)`. A substitution of the generators fixes the constant coefficient
  (`ExteriorAlgebra.algebraMapInv_map`). This is the premise `hCg` of the contraction of a
  small polymer (`weightedCoeffNorm_map_le_of_smallPolymer`).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.2 (eq:rg-activity-symmetries) and the proof of Proposition 6.1.
-/

@[expose] public section

noncomputable section

open ExteriorAlgebra

namespace AbelianGauge.Extraction

variable {C D G : Type*} [Finite G] [LinearOrder G] [AddCommGroup D]

/-- **The charge-conjugation requirement** ([RN1, §2.2]): `Cg 𝓔(X; -ζ) = 𝓔(X; ζ)` for every
polymer and every connection pair `ζ` of the domain, `Cg = map cg`. -/
def IsChargeConjugate (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (dom : Set D)
    (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)) : Prop :=
  ∀ X, ∀ ζ ∈ dom, map cg (E X (-ζ)) = E X ζ

/-- **The charge-conjugate families**, a submodule: the requirement is linear in the family. -/
def chargeConjugate (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (dom : Set D) :
    Submodule ℂ (Finset C → D → ExteriorAlgebra ℂ (G → ℂ)) where
  carrier := {E | IsChargeConjugate cg dom E}
  add_mem' {E E'} hE hE' X ζ hζ := by
    simp only [Pi.add_apply, map_add, hE X ζ hζ, hE' X ζ hζ]
  zero_mem' X ζ _ := by simp
  smul_mem' c {E} hE X ζ hζ := by
    simp only [Pi.smul_apply, map_smul, hE X ζ hζ]

omit [Finite G] [LinearOrder G] in
theorem mem_chargeConjugate {cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {dom : Set D}
    {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)} :
    E ∈ chargeConjugate cg dom ↔ IsChargeConjugate cg dom E :=
  Iff.rfl

/-- **The vacuum kernel of a charge-conjugate family is even** in the connection
([RN1, proof of prop:rg-activity-contraction]: charge conjugation fixes a scalar kernel and
reverses both connections). -/
theorem IsChargeConjugate.repr_empty_neg {cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {dom : Set D}
    {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)} (h : IsChargeConjugate cg dom E)
    (X : Finset C) {ζ : D} (hζ : ζ ∈ dom) :
    (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (-ζ)) ∅ =
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X ζ) ∅ := by
  rw [← h X ζ hζ, repr_empty_eq_algebraMapInv, repr_empty_eq_algebraMapInv,
    algebraMapInv_map]

end AbelianGauge.Extraction
