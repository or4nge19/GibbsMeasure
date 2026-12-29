/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.MeanFieldRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DensityIdentity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionTranspose

/-!
# The barred field map at complex connections

FBM1's barred field map `H̄_k = 𝖢⁻¹ H_k(-A) 𝖢` (§4.3) in the transpose form of the carrier: the
barred field map `barMeanFieldC` of the transposed fine operator with the reversed phases is the
field map `meanFieldC` of the transposed spin representation `-γᵀ` at the reversed connection
`z⁻¹` and phases `ψ⁻¹` (`barMeanFieldC_eq_meanFieldC`, from `transpose_chamberDiracC`).
`-γᵀ` is again a Hermitian Clifford family (`isHermitian_neg_transpose`,
`neg_transpose_mul_add_mul`). So the row and Hölder-row bounds of FBM1 Propositions 4.1 and 4.3
for `H̄_k` at a complex connection are `exists_sum_norm_meanFieldC_le` for the family `-γᵀ` at the
reversed data `z⁻¹`, `ψ⁻¹`, rewritten by `barMeanFieldC_eq_meanFieldC`.

## References

* FBM1: *Chamber fermion locality and local integration*, §4.3 (the barred field map) and
  Propositions 4.1, 4.3.
* NLM1: *The exact nonlinear renormalization step for lattice QED in three dimensions*, §5.3
  (`H_k^#`, `H̄_k^#`).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix Metric ChamberDirac
open scoped Kronecker NNReal

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)

/-- **The barred field map is the field map of the transposed representation** at the reversed
connection and phases: `H̄_k(γ; z, ψ) = H_k(-γᵀ; z⁻¹, ψ⁻¹)` (FBM1's `H̄_k = 𝖢⁻¹ H_k(-A) 𝖢` in
transpose form). -/
theorem barMeanFieldC_eq_meanFieldC (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) :
    barMeanFieldC p γ w ρ β η b μ z ψ = meanFieldC p (fun ν ↦ -(γ ν)ᵀ) w ρ β η b μ z⁻¹ ψ⁻¹ := by
  have hR : ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1)ᵀ =
      (η : ℂ)⁻¹ • ∑ i, bondDifferenceC p (fun ν ↦ -(γ ν)ᵀ) w ρ z⁻¹ i + (μ : ℂ) • 1 := by
    rw [← chamberDiracC_eq_sum_bondDifferenceC p γ w ρ hw,
      ← chamberDiracC_eq_sum_bondDifferenceC p _ w ρ hw, transpose_add, transpose_smul,
      transpose_smul, transpose_one, transpose_chamberDiracC]
  rw [barMeanFieldC, meanFieldC, hR]
  rfl

omit [DecidableEq s] [Fintype s] in
/-- The transposed and negated representation of a Hermitian family is Hermitian. -/
theorem isHermitian_neg_transpose {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) (μ : Fin (n + 1)) : (-(γ μ)ᵀ).IsHermitian := by
  have h := (hγ μ).transpose
  exact h.neg

omit [DecidableEq X] [Fintype X] in
/-- The transposed and negated representation of a Clifford family is a Clifford family. -/
theorem neg_transpose_mul_add_mul {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (μ ν : Fin (n + 1)) :
    -(γ μ)ᵀ * -(γ ν)ᵀ + -(γ ν)ᵀ * -(γ μ)ᵀ = if μ = ν then 2 else 0 := by
  rw [neg_mul_neg, neg_mul_neg, ← transpose_mul, ← transpose_mul, ← transpose_add, add_comm,
    hγγ μ ν]
  split_ifs <;> simp

end AffineSignedPerm
