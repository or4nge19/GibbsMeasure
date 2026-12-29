/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroReality

/-!
# Charge conjugation of the level-zero covariance

The transpose identity of NLM1's fermion kernels at the first level `k = 0` (QED3.tex 31a47c5,
proof of prop:rgnl-symmetries, l.12461–12464: "The transpose identities for the fermion kernels
give `𝒢_U(-B)ᵀ = -𝖢⁻¹ 𝒢_U(B) 𝖢⁻¹`"), for the level-zero covariance `Γ_0(s, A) = S_0^{sy}(s, A)`
of eq:local-level-zero-families (l.7757–7767, `levelZeroCovariance`): the weakened sum of the
symmetrized polymer propagators of `F_y(A) = D_A + b_L Π_L(A) + i y γ₅` (eq:blocked-zero-operator,
l.6903–6907, at a connection by l.7124–7126) at `y = 0`.

The source derives it from `F_y(A)ᵀ = 𝖢⁻¹ F_{-y}(-A) 𝖢` (l.7607–7608) and eq:weakened-transpose
(l.7609–7611): "at `y = 0` for `k = 0`, the symmetrized family has the same transpose covariance
as the exact inverse" (l.7612–7614, l.7884–7887). Here transposition carries the operator of the
spin matrices `γ_μ`, `Γ` to the one of `-γ_μᵀ`, `Γᵀ` (`transpose_levelZeroDiracAt`), and the spin
conjugation by `𝖢⁻¹` returns `-γ_μᵀ` to `γ_μ` but `Γᵀ = γ₅ᵀ` only to `-γ₅`. The sign is removed
by a stronger fact: the matrix `Γ` enters the level-zero operator only through `i y Γ`, so at
`y = 0` no layer of the walk expansion depends on it, and neither does `Γ_0`.

* `levelZeroDiracAt_zero_gammaFive_congr`, `levelZeroReference_zero_gammaFive_congr`,
  `levelZeroLocalOperator_zero_gammaFive_congr`, `levelZeroPiece_zero_gammaFive_congr`,
  `levelZeroDefect_zero_gammaFive_congr`, `levelZeroPolymerKernel_zero_gammaFive_congr`,
  `levelZeroPolymerKernelLeft_zero_gammaFive_congr` (through
  `levelZeroPolymerKernelLeft_eq_transpose`), `levelZeroPolymerKernelSym_zero_gammaFive_congr`,
  `levelZeroCovariance_gammaFive_congr`: at `y = 0` the families of `Γ` and of `Γ'` agree, for
  any two spin matrices.
* `transpose_levelZeroPolymerKernelSym`, `transpose_levelZeroCovariance`: the symmetrized family
  and `Γ_0` of `(γ, Γ; z, φ_L)` transpose to those of `(-γᵀ, Γᵀ; z⁻¹, φ_L⁻¹)`.
* `transpose_levelZeroCovariance_inv`: for `V V' = 1` and `V (-γ_μᵀ) V' = γ_μ`, and EVERY `Γ`,
  `Γ_0(t; z⁻¹, φ_L⁻¹)ᵀ = (1 ⊗ V') Γ_0(t; z, φ_L) (1 ⊗ V)`.
* `transpose_levelZeroCovariance_neg_chamber`: the printed identity
  `Γ_0(t, -B)ᵀ = 𝖢⁻¹ Γ_0(t, B) 𝖢` at the three-dimensional chamber spinors, NLM1's `𝖢 = iγ₂`,
  `𝖢⁻¹ = -𝖢` (`chamberChargeConj_spec`), the link field `e^{iqB}` and the phases `e^{iqτB}` of a
  linear `τ`, every weakening parameter `t` and every `Γ` (in particular `γ₅`); no hypothesis.

## References

* QED3.tex (31a47c5): NLM1 prop:rgnl-symmetries, proof (l.12450–12474); FBM1 §4.3
  (l.7594–7614), eq:local-level-zero-families (l.7757–7767), l.7884–7887.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ChamberDirac
open scoped Kronecker

namespace AffineSignedPerm

/-! ### At `y = 0` the level-zero families do not see `Γ` -/

section Operator

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (q : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

omit [Fintype X] [Fintype s] in
/-- **At `y = 0` the level-zero operator does not see `Γ`**: `F_0(γ, Γ; z, P) = F_0(γ, Γ'; z, P)`
(the matrix `Γ` enters `F_y = D_z + b_L P + i y Γ` only through `i y Γ`). -/
theorem levelZeroDiracAt_zero_gammaFive_congr (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (Γ Γ' : Matrix s s ℂ)
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (bL : ℝ) :
    levelZeroDiracAt q γ w ρ M z Γ P bL 0 = levelZeroDiracAt q γ w ρ M z Γ' P bL 0 := by
  simp only [levelZeroDiracAt, Complex.ofReal_zero, zero_mul, zero_smul, add_zero]

end Operator

section Walk

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*}
  [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (M : ℝ)
  (Γ Γ' : Matrix s s ℂ) (bL : ℝ) (J sc : ℕ)
  (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

omit [NeZero N] [Fintype s] in
/-- **At `y = 0` the reference of a corner does not see `Γ`.** -/
theorem levelZeroReference_zero_gammaFive_congr (k : Fin (n + 1) → ZMod K) :
    levelZeroReference γ w ρ ℓ M Γ bL J sc u φL 0 k =
      levelZeroReference γ w ρ ℓ M Γ' bL J sc u φL 0 k := by
  rw [levelZeroReference, levelZeroReference,
    levelZeroDiracAt_zero_gammaFive_congr (Γ := Γ) (Γ' := Γ')]

/-- **At `y = 0` the right local operator of a corner does not see `Γ`.** -/
theorem levelZeroLocalOperator_zero_gammaFive_congr (k : Fin (n + 1) → ZMod K) :
    levelZeroLocalOperator γ w ρ p β ℓ M Γ bL J sc u φL 0 k =
      levelZeroLocalOperator γ w ρ p β ℓ M Γ' bL J sc u φL 0 k := by
  rw [levelZeroLocalOperator, levelZeroLocalOperator,
    levelZeroDiracAt_zero_gammaFive_congr (Γ := Γ) (Γ' := Γ'),
    levelZeroReference_zero_gammaFive_congr γ w ρ ℓ M Γ Γ' bL J sc u φL k]

/-- **At `y = 0` a right piece does not see `Γ`.** -/
theorem levelZeroPiece_zero_gammaFive_congr (k : Fin (n + 1) → ZMod K) :
    levelZeroPiece γ w ρ p β ℓ M Γ bL sc u φL 0 k =
      levelZeroPiece γ w ρ p β ℓ M Γ' bL sc u φL 0 k := by
  rw [levelZeroPiece, levelZeroPiece,
    levelZeroLocalOperator_zero_gammaFive_congr γ w ρ p β ℓ M Γ Γ' bL _ sc u φL k]

/-- **At `y = 0` a right defect does not see `Γ`.** -/
theorem levelZeroDefect_zero_gammaFive_congr (k : Fin (n + 1) → ZMod K) :
    levelZeroDefect γ w ρ p β ℓ M Γ bL sc u φL 0 k =
      levelZeroDefect γ w ρ p β ℓ M Γ' bL sc u φL 0 k := by
  rw [levelZeroDefect, levelZeroDefect,
    levelZeroLocalOperator_zero_gammaFive_congr γ w ρ p β ℓ M Γ Γ' bL _ sc u φL k,
    levelZeroDiracAt_zero_gammaFive_congr (Γ := Γ) (Γ' := Γ')]

variable [NeZero K] {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')

/-- **At `y = 0` the right polymer propagators do not see `Γ`.** -/
theorem levelZeroPolymerKernel_zero_gammaFive_congr (Z : Finset κ') :
    levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc u φL X' Z 0 =
      levelZeroPolymerKernel γ w ρ p β ℓ M Γ' bL sc u φL X' Z 0 := by
  have hP : levelZeroPiece γ w ρ p β ℓ M Γ bL sc u φL 0 =
      levelZeroPiece (K := K) γ w ρ p β ℓ M Γ' bL sc u φL 0 :=
    funext fun k ↦ levelZeroPiece_zero_gammaFive_congr γ w ρ p β ℓ M Γ Γ' bL sc u φL k
  have hT : levelZeroDefect γ w ρ p β ℓ M Γ bL sc u φL 0 =
      levelZeroDefect (K := K) γ w ρ p β ℓ M Γ' bL sc u φL 0 :=
    funext fun k ↦ levelZeroDefect_zero_gammaFive_congr γ w ρ p β ℓ M Γ Γ' bL sc u φL k
  rw [levelZeroPolymerKernel, levelZeroPolymerKernel, hP, hT]

/-- **At `y = 0` the left polymer propagators do not see `Γ`**, through
`levelZeroPolymerKernelLeft_eq_transpose` and the right propagators of the transposed data. -/
theorem levelZeroPolymerKernelLeft_zero_gammaFive_congr (Z : Finset κ') :
    levelZeroPolymerKernelLeft γ w ρ p β ℓ M Γ bL sc u φL X' Z 0 =
      levelZeroPolymerKernelLeft γ w ρ p β ℓ M Γ' bL sc u φL X' Z 0 := by
  rw [levelZeroPolymerKernelLeft_eq_transpose, levelZeroPolymerKernelLeft_eq_transpose,
    levelZeroPolymerKernel_zero_gammaFive_congr (fun μ ↦ -(γ μ)ᵀ) w ρ p β ℓ M Γᵀ Γ'ᵀ bL sc u⁻¹
      (fun v ↦ (φL v)⁻¹) X' Z]

/-- **At `y = 0` the symmetrized polymer propagators do not see `Γ`.** -/
theorem levelZeroPolymerKernelSym_zero_gammaFive_congr (Z : Finset κ') :
    levelZeroPolymerKernelSym γ w ρ p β ℓ M Γ bL sc u φL X' Z 0 =
      levelZeroPolymerKernelSym γ w ρ p β ℓ M Γ' bL sc u φL X' Z 0 := by
  rw [levelZeroPolymerKernelSym, levelZeroPolymerKernelSym,
    levelZeroPolymerKernel_zero_gammaFive_congr γ w ρ p β ℓ M Γ Γ' bL sc u φL X' Z,
    levelZeroPolymerKernelLeft_zero_gammaFive_congr γ w ρ p β ℓ M Γ Γ' bL sc u φL X' Z]

/-- **The level-zero covariance does not see `Γ`**: `Γ_0(t; γ, Γ) = Γ_0(t; γ, Γ')` for any two
spin matrices, since `Γ_0 = ∑_Z t^Z S_{0,0}^{sy}(Z)` is taken at `y = 0`
(eq:local-level-zero-families, QED3.tex 31a47c5 l.7764), where the term `i γ₅ y` of `F_y`
(eq:blocked-zero-operator, l.6906) vanishes. -/
theorem levelZeroCovariance_gammaFive_congr [Fintype κ'] (t : κ' → ℂ) :
    levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL X' t =
      levelZeroCovariance γ w ρ p β ℓ M Γ' bL sc u φL X' t := by
  rw [levelZeroCovariance, levelZeroCovariance]
  exact congrArg (weakenedSum · t) (funext fun Z ↦
    levelZeroPolymerKernelSym_zero_gammaFive_congr γ w ρ p β ℓ M Γ Γ' bL sc u φL X' Z)

/-! ### Transposition -/

/-- **The transpose of the symmetrized polymer propagator** is the symmetrized propagator of the
transposed data: `S_{0,y}^{sy}(Z; γ, Γ, z, φ_L)ᵀ = S_{0,y}^{sy}(Z; -γᵀ, Γᵀ, z⁻¹, φ_L⁻¹)`
(`transpose_levelZeroPolymerKernel`, `levelZeroPolymerKernelLeft_eq_transpose`). -/
theorem transpose_levelZeroPolymerKernelSym (Z : Finset κ') (y : ℝ) :
    (levelZeroPolymerKernelSym γ w ρ p β ℓ M Γ bL sc u φL X' Z y)ᵀ =
      levelZeroPolymerKernelSym (fun μ ↦ -(γ μ)ᵀ) w ρ p β ℓ M Γᵀ bL sc u⁻¹ (fun v ↦ (φL v)⁻¹)
        X' Z y := by
  rw [levelZeroPolymerKernelSym, levelZeroPolymerKernelSym,
    levelZeroPolymerKernelLeft_eq_transpose γ w ρ p β ℓ M Γ bL sc u φL X' Z y, transpose_smul,
    transpose_add, transpose_transpose, transpose_levelZeroPolymerKernel]
  exact congrArg ((1 / 2 : ℂ) • ·) (add_comm _ _)

/-- **The transpose of the level-zero covariance** is the covariance of the transposed data:
`Γ_0(t; γ, Γ, z, φ_L)ᵀ = Γ_0(t; -γᵀ, Γᵀ, z⁻¹, φ_L⁻¹)` (`transpose_weakenedSum`). -/
theorem transpose_levelZeroCovariance [Fintype κ'] (t : κ' → ℂ) :
    (levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL X' t)ᵀ =
      levelZeroCovariance (fun μ ↦ -(γ μ)ᵀ) w ρ p β ℓ M Γᵀ bL sc u⁻¹ (fun v ↦ (φL v)⁻¹) X' t := by
  rw [levelZeroCovariance, levelZeroCovariance, transpose_weakenedSum]
  exact congrArg (weakenedSum · t) (funext fun Z ↦
    transpose_levelZeroPolymerKernelSym γ w ρ p β ℓ M Γ bL sc u φL X' Z 0)

/-- **The transpose identity of the level-zero covariance** (NLM1's "transpose identities for the
fermion kernels", QED3.tex 31a47c5 l.12461–12464, at `k = 0`; FBM1 eq:weakened-transpose at
`y = 0`, l.7607–7614): for a charge conjugation matrix `𝖢 = V` with `V V' = 1` and
`V (-γ_μᵀ) V' = γ_μ`, and for EVERY spin matrix `Γ` (no condition `V Γᵀ V' = ±Γ`: at `y = 0`
the covariance does not see `Γ`, `levelZeroCovariance_gammaFive_congr`),
`Γ_0(t; z⁻¹, φ_L⁻¹)ᵀ = (1 ⊗ V') Γ_0(t; z, φ_L) (1 ⊗ V)` (`transpose_levelZeroCovariance`,
`spinConj_levelZeroCovariance`). -/
theorem transpose_levelZeroCovariance_inv [Fintype κ'] {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ) (t : κ' → ℂ) :
    (levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u⁻¹ (fun v ↦ (φL v)⁻¹) X' t)ᵀ =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') *
        levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL X' t *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) := by
  have hV' : V' * V = 1 := mul_eq_one_comm.1 hV
  have hback : ∀ A : Matrix s s ℂ, V' * (V * A * V') * V = A := fun A ↦ by
    simp only [← Matrix.mul_assoc, hV', Matrix.one_mul]
    simp only [Matrix.mul_assoc, hV', Matrix.mul_one]
  have hγ : (fun μ ↦ V' * γ μ * V) = fun μ ↦ -(γ μ)ᵀ := funext fun μ ↦ by
    conv_lhs => rw [← hγV μ]
    exact hback _
  rw [transpose_levelZeroCovariance]
  simp only [inv_inv]
  rw [levelZeroCovariance_gammaFive_congr (fun μ ↦ -(γ μ)ᵀ) w ρ p β ℓ M Γᵀ (V' * Γ * V) bL sc u
      φL X' t, ← hγ]
  exact spinConj_levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL X' hV' t

end Walk

/-! ### The three-dimensional chamber spinors -/

section Chamber

variable (w : Fin 4 → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N] [NeZero K]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod N) → B)
  (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ) (sc : ℕ)
  {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ')

/-- **The transpose identity of the level-zero covariance of the three-dimensional chamber
spinors** `Γ_0(t, -B)ᵀ = 𝖢⁻¹ Γ_0(t, B) 𝖢` (NLM1's transpose identities for the fermion kernels,
QED3.tex 31a47c5 l.12461–12464, at `k = 0`): with `γ_μ = diag(σ_μ, -σ_μ)`, NLM1's
`𝖢 = iγ₂ = diag(iσ₂, -iσ₂)` and `𝖢⁻¹ = -𝖢` (`chamberChargeConj_spec`), at the link field
`e^{iqB}` and the phases `e^{iqτB}` of a linear phase map `τ` (`-B` gives the inverse link field
and phases, `expLinkC_neg`, `expPhaseC_neg`), for every weakening parameter `t`, every block map
and every spin matrix `Γ` in the slot of `γ₅` (in particular `γ₅ = [[0, 1], [1, 0]]`); no
hypothesis. -/
theorem transpose_levelZeroCovariance_neg_chamber (q : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
    (A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) (t : κ' → ℂ) :
    (levelZeroCovariance (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ p β ℓ M Γ bL sc
        (expLinkC q (-A)) (expPhaseC q τ (-A)) X' t)ᵀ =
      ((1 : Matrix ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) ((Fin 3 → ZMod N) × SignedPerm (Fin 3))
          ℂ) ⊗ₖ (-fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1))) *
        levelZeroCovariance (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ p β ℓ M Γ bL sc
          (expLinkC q A) (expPhaseC q τ A) X' t *
        ((1 : Matrix ((Fin 3 → ZMod N) × SignedPerm (Fin 3))
          ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) ℂ) ⊗ₖ
          fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1)) := by
  obtain ⟨-, -, -, -, -, -, hCC, -, hγC, -, -⟩ := chamberChargeConj_spec
  rw [expLinkC_neg, expPhaseC_neg]
  exact transpose_levelZeroCovariance_inv _ w ρ p β ℓ M Γ bL sc _ _ X' hCC hγC t

end Chamber

end AffineSignedPerm
