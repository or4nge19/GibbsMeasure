/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedPrimitives
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FiniteActivity

/-!
# The Dirac part of the first contour evaluation on the weakened primitives

[NL1, eq:rgnl-first-contour-evaluation]: the first family is
`G₁(1, X) = C_{r₁} ⟨Ψ̄, M_k(X, B + t Z) Ψ⟩ = ⟨Ψ̄, M_k(X, B + Z) Ψ⟩ - ⟨Ψ̄, M_k(X, B) Ψ⟩`, and its
sum over the polymers is the Dirac difference `-⟨Ψ̄, D_k(B + Z) Ψ⟩ + ⟨Ψ̄, D_k(B) Ψ⟩`. This file
instantiates `AbelianGauge.sum_gaussianForm_sub_gaussianForm_eq` with:
* the local Dirac primitives `M_k(X) = b² 𝒬 S_∞^{sy}(X) 𝒬♯` (`weakenedDiracPrimitive`);
* their sum `∑_X M_k(X) = b - D_k` (`sum_weakenedDiracPrimitive_one`), at the two connections.

The premises are the exact values at `t = 1` that `exists_weakenedFamiliesC_spec` provides.

## Where the remaining premise enters

[NL1, §9] needs four premises; three of them are now discharged for the weakened families:
* the component restriction of the first localization: the rows of `H_k(s'', B)`,
  `interpolate_weakenedMeanField_apply_eq_zero`, which feeds `h𝒴` of
  `AbelianGauge.map_sum_finiteActivity_eq` through `J_k^#`;
* the recovery `ev_1 sub_{Y,B} = ev_f` (`ExteriorAlgebra.map_pairMap_comp_map_pairMap_substRows`
  with `T_k H_k = 1`);
* the Dirac sum (this file).

The component restriction of the second localization, `h𝒴₂`, is
`AbelianGauge.interpolate_secondFamily_weakened_eq_zero` (SecondLocalization, from W111's
`weakenedMeanField_apply_congr` and `weakenedCovariance_apply_congr`); its instance at the concrete
fluctuation field `weakenedFluctuationField` is owed: AUDIT-2 M3.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §5.2 (eq:rgnl-G1,
  prop:rgnl-finite-locality) and §9 (eq:rgnl-first-contour-evaluation).
* FBM1, eq:coarse-dirac-definition (`M_k = b_k - D_k`).
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (m : ℝ) (sc : ℕ)
  (Γ : Matrix s s ℂ) {κ' : Type*}
  [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (b : ℝ) (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)

include hw in
/-- **The Dirac part of the first contour evaluation on the weakened primitives**
([NL1, eq:rgnl-first-contour-evaluation]). Suppose the local Dirac primitives at the two
connections `(z₀, ψ₀)` (`B`) and `(z₁, ψ₁)` (`B + Z`) have their exact sums at `t = 1`. Then
`∑_X (⟨Ψ̄, M_k(X, B + Z) Ψ⟩ - ⟨Ψ̄, M_k(X, B) Ψ⟩) = -⟨Ψ̄, D_k(B + Z) Ψ⟩ + ⟨Ψ̄, D_k(B) Ψ⟩`,
with `gaussianForm D = -⟨Ψ̄, D Ψ⟩`. -/
theorem sum_gaussianForm_weakenedDiracPrimitive_sub_eq [LinearOrder (B₁ × s)]
    (z₀ z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₀ ψ₁ : (Fin (n + 1) → ZMod N) → ℂˣ)
    (h₀ : ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X'
        π ψL 1 b z₀ (fun v ↦ ψ₀ v.1) Z =
      ((1 * b ^ 2 : ℝ) : ℂ) • (blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₀ v.1) *
        (penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z₀
          (fun v ↦ ψ₀ v.1) fun _ ↦ ((1 * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₀ v.1)))
    (h₁ : ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X'
        π ψL 1 b z₁ (fun v ↦ ψ₁ v.1) Z =
      ((1 * b ^ 2 : ℝ) : ℂ) • (blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₁ v.1) *
        (penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z₁
          (fun v ↦ ψ₁ v.1) fun _ ↦ ((1 * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₁ v.1))) :
    ∑ Z, (ExteriorAlgebra.gaussianForm (weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁
        (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL 1 b z₀ (fun v ↦ ψ₀ v.1) Z) -
      ExteriorAlgebra.gaussianForm (weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i)
        sc Γ X' π ψL 1 b z₁ (fun v ↦ ψ₁ v.1) Z)) =
      ExteriorAlgebra.gaussianForm (coarseOperatorC p γ w ρ β₁ 1 b m z₁ ψ₁) -
        ExteriorAlgebra.gaussianForm (coarseOperatorC p γ w ρ β₁ 1 b m z₀ ψ₀) :=
  AbelianGauge.sum_gaussianForm_sub_gaussianForm_eq univ _ _
    (sum_weakenedDiracPrimitive_one γ w ρ p L ℓ₁ β₁ m sc Γ X' π ψL b z₀ ψ₀ hw h₀)
    (sum_weakenedDiracPrimitive_one γ w ρ p L ℓ₁ β₁ m sc Γ X' π ψL b z₁ ψ₁ hw h₁)

end AffineSignedPerm
