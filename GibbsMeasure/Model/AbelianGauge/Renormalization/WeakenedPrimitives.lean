/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CoarseCovarianceComplex
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionScaling

/-!
# The weakened fermion primitives at parameter value one

NLM1 §5.3 takes the weakened fermion primitives of FBM1 (eq:local-coarse-families):
`H_k(s'', B)` (`weakenedMeanField`), `Γ_k(s'', B)` (`weakenedCovariance`) and the local Dirac
primitives `M_k(X, B)` (`weakenedDiracPrimitive`). At `s'' = 1` these are the exact operators of
the step: the mean-field map `H_k = b F_∞⁻¹ 𝒬♯` (`meanFieldC`), the coarse operator
`D_k = b - b² 𝒬 F_∞⁻¹ 𝒬♯` (`coarseOperatorC`, so `∑_X M_k(X) = b - D_k`) and
`Γ_k = (D_k + b_L P_L)⁻¹`. This file proves these identifications, at unit mesh and for block
phases of the sites, `ψ_{(x, g)} = ψ_x`, from the exact values at `t = 1` that
`exists_weakenedFamiliesC_spec` provides.

* `sum_penaltyPiece`: the four penalty pieces add up to the fine mean `Π₁`.
* `penalizedOperatorC_const_eq_blockedOperatorC`: with a constant penalty coefficient `b`, FBM1's
  penalized operator is RN1's blocked operator `D_B + μ + b 𝒬♯ 𝒬` (`blockedOperatorC`).
* `weakenedMeanField_one_eq_meanFieldC`: `H(1) = H_k` at the penalty `a b`.
* `smul_sum_weakenedDiracPrimitive_eq_sub_coarseOperatorC`: `a ∑_X M(X) = a b - D_k` at the
  penalty `a b`; at FBM1's normalization `a = 1`, `∑_X M_k(X) = b_k - D_k`.
* `sum_weakenedDiracPrimitive_one`: at `a = 1`, `∑_X M_k(X) = b_k - D_k`.
* `weakenedCovariance_one_eq_inv`: at `a = 1`, `Γ(1) = (D_k + b_L P_L)⁻¹`.

The hypotheses of these identities are the values at `t = 1` of `exists_weakenedFamiliesC_spec`
(they need the invertibility and the convergence of the walk expansions that it proves). The
weakened families are entire in `t` (`differentiable_weakenedMeanField_apply`,
`differentiable_weakenedCovariance_apply`), hence holomorphic on the open polydisc and continuous
on its closure; `M_k(X)` does not depend on `t`.

## References

* FBM1: *Chamber fermion locality and local integration*, §4.2 (eq:coarse-dirac-definition) and
  §4.3 (eq:local-coarse-families: "At `s = 1` these are the exact operators; also
  `∑_X M_k(X, A) = M_k(A)`").
* NLM1: *The exact nonlinear renormalization step for lattice QED in three dimensions*, §5.3.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Kronecker


namespace AffineSignedPerm

section Penalty

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The penalty pieces add up to the fine mean**: `∑_{σ, c} E_σ Π_{σ c} = Π₁`. -/
theorem sum_penaltyPiece (S P₁ P_L : Matrix ι ι ℂ) : ∑ a, penaltyPiece S P₁ P_L a = P₁ := by
  simp only [penaltyPiece, Fintype.sum_prod_type, Fintype.sum_bool, ite_true,
    Bool.false_eq_true, ite_false]
  rw [← Matrix.mul_add, ← Matrix.mul_add, add_sub_cancel, ← Matrix.add_mul]
  convert Matrix.one_mul P₁ using 2
  module

end Penalty

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (m : ℝ) (sc : ℕ)
  (Γ : Matrix s s ℂ) {κ' : Type*}
  [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ₀ : (Fin (n + 1) → ZMod N) → ℂˣ) (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)

include hw in
/-- **FBM1's `F_∞` is RN1's blocked operator**: with a constant penalty coefficient `b` and the
block phases of the sites, `D_z + μ + b ∑ E_σ Π = D_B + μ + b 𝒬♯ 𝒬` at unit mesh. -/
theorem penalizedOperatorC_const_eq_blockedOperatorC :
    penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z (fun v ↦ ψ₀ v.1)
        (fun _ ↦ (b : ℂ)) =
      blockedOperatorC p γ w ρ β₁ 1 b m z ψ₀ := by
  rw [penalizedOperatorC, blockedChamberDiracC, blockedOperatorC, ChamberDirac.terminalFineMaps,
    add_comm m, chamberDiracC_eq_sum_bondDifferenceC_add_mass p γ w ρ m z hw, ← Finset.smul_sum,
    sum_penaltyPiece, Complex.ofReal_one, inv_one, one_smul]

include hw in
/-- **`H(1) = H_k`** (FBM1 eq:local-coarse-families at `s = 1`): the weakened mean field at
parameter value one is RN1's mean-field map at the penalty `a b`, given its exact value
`H(1) = a b F_∞⁻¹ 𝒬♯` (`exists_weakenedFamiliesC_spec`). -/
theorem weakenedMeanField_one_eq_meanFieldC
    (h : weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a b z
        (fun v ↦ ψ₀ v.1) 1 =
      ((a * b : ℝ) : ℂ) • ((penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z
        (fun v ↦ ψ₀ v.1) fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₀ v.1))) :
    weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a b z
        (fun v ↦ ψ₀ v.1) 1 =
      meanFieldC p γ w ρ β₁ 1 (a * b) m z ψ₀ := by
  rw [h, penalizedOperatorC_const_eq_blockedOperatorC γ w ρ p β₁ m Γ π ψL (a * b) z ψ₀ hw]
  rfl

include hw in
/-- **`a ∑_X M(X) = a b - D_k`** (FBM1 eq:coarse-dirac-definition, `M_k = b_k - D_k`): given
`∑_X M(X) = a b² 𝒬 F_∞⁻¹ 𝒬♯` (`exists_weakenedFamiliesC_spec`), with RN1's coarse operator
`D_k = b' - b'² 𝒬 F_∞⁻¹ 𝒬♯` at the penalty `b' = a b`. -/
theorem smul_sum_weakenedDiracPrimitive_eq_sub_coarseOperatorC
    (h : ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
        ψL a b z (fun v ↦ ψ₀ v.1) Z =
      ((a * b ^ 2 : ℝ) : ℂ) • (blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₀ v.1) *
        (penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z
          (fun v ↦ ψ₀ v.1) fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₀ v.1))) :
    (a : ℂ) • ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a b z
      (fun v ↦ ψ₀ v.1) Z =
      ((a * b : ℝ) : ℂ) • 1 - coarseOperatorC p γ w ρ β₁ 1 (a * b) m z ψ₀ := by
  rw [h, penalizedOperatorC_const_eq_blockedOperatorC γ w ρ p β₁ m Γ π ψL (a * b) z ψ₀ hw,
    coarseOperatorC, ChamberDirac.terminalCoarseMaps_eq, sub_sub_cancel, smul_smul]
  congr 1
  push_cast
  ring

include hw in
/-- **`∑_X M_k(X) = b_k - D_k`** (FBM1 eq:coarse-dirac-definition at its normalization `a = 1`):
given `∑_X M(X) = b² 𝒬 F_∞⁻¹ 𝒬♯` (`exists_weakenedFamiliesC_spec`). -/
theorem sum_weakenedDiracPrimitive_one
    (h : ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
        ψL 1 b z (fun v ↦ ψ₀ v.1) Z =
      ((1 * b ^ 2 : ℝ) : ℂ) • (blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₀ v.1) *
        (penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z
          (fun v ↦ ψ₀ v.1) fun _ ↦ ((1 * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₀ v.1))) :
    ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL 1
        b z (fun v ↦ ψ₀ v.1) Z =
      (b : ℂ) • 1 - coarseOperatorC p γ w ρ β₁ 1 b m z ψ₀ := by
  have hM := smul_sum_weakenedDiracPrimitive_eq_sub_coarseOperatorC γ w ρ p L ℓ₁ β₁ m sc Γ X' π ψL 1
    b z ψ₀ hw h
  rwa [Complex.ofReal_one, one_smul, one_mul] at hM

include hw in
/-- **`Γ(1) = (D_k + b_L P_L)⁻¹`** (FBM1 eq:local-coarse-families at `s = 1` and
Proposition 4.2) at FBM1's normalization `a = 1`: given `Γ(1) = (b + b_L P_L - ∑_X M(X))⁻¹` and
`∑_X M(X) = b² 𝒬 F_∞⁻¹ 𝒬♯` (`exists_weakenedFamiliesC_spec`). -/
theorem weakenedCovariance_one_eq_inv
    (hG : weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL 1 b c
        z (fun v ↦ ψ₀ v.1) 1 =
      ((b : ℂ) • 1 + (c : ℂ) • blockMeanUnits (s := s) π ψL -
        ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X'
          π ψL 1 b z (fun v ↦ ψ₀ v.1) Z)⁻¹)
    (h : ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
        ψL 1 b z (fun v ↦ ψ₀ v.1) Z =
      ((1 * b ^ 2 : ℝ) : ℂ) • (blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₀ v.1) *
        (penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z
          (fun v ↦ ψ₀ v.1) fun _ ↦ ((1 * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₀ v.1))) :
    weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL 1 b c z
        (fun v ↦ ψ₀ v.1) 1 =
      (coarseOperatorC p γ w ρ β₁ 1 b m z ψ₀ + (c : ℂ) • blockMeanUnits (s := s) π ψL)⁻¹ := by
  have hM := smul_sum_weakenedDiracPrimitive_eq_sub_coarseOperatorC γ w ρ p L ℓ₁ β₁ m sc Γ X' π ψL 1
    b z ψ₀ hw h
  rw [Complex.ofReal_one, one_smul, one_mul] at hM
  rw [hG, hM]
  congr 1
  abel

end AffineSignedPerm
