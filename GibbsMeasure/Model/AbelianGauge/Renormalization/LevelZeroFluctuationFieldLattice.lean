/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityLatticeSymmetry
public import GibbsMeasure.Model.ChamberDirac.LevelZeroCovarianceChargeConjugation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationPairKernel

/-!
# Lattice covariance of the level-zero families `Γ_0`, `H_0` (the first step of the clause `Lat`
of `E_0^* ∈ K_1^{x,ℂ}`)

The kernel half of the lattice line of [NL1, prop:rgnl-symmetries] at `k = 0`
(eq:rgnl-lattice-symmetry, QED3.tex 31a47c5 l.12258–12259; proof l.12302–12309: "covariance of the
kernel families gives `Γ_k(g̃ s'', g̃ B) g̃ = g̃ Γ_k(s'', B)`"), for FBM1's level-zero covariance
`Γ_0(s, A) = ∑_Z s^Z S_{0,0}^{sy}(Z, A)` (eq:local-level-zero-families, l.7764). The right polymer
propagators are covariant (`submatrix_levelZeroPolymerKernel_blockSymm_smul`); this file carries the
covariance to the left and symmetrized propagators and to `Γ_0`.

* `bondHopping_neg_transpose_mul_eq`: a spin intertwiner `(S, S')` of the hopping blocks of `γ`
  gives the intertwiner `(S'ᵀ, Sᵀ)` of the hopping blocks of `-γᵀ` (`transpose_bondHopping`).
* `submatrix_levelZeroPolymerKernelLeft_blockSymm_smul`: the left propagators, through the
  transpose (`levelZeroPolymerKernelLeft_eq_transpose`) and the right propagators of the transposed
  data at `-A` and `φ_L⁻¹` (`expLinkC_neg`).
* `submatrix_levelZeroPolymerKernelSym_blockSymm_smul`: the symmetrized propagators.
* `submatrix_levelZeroCovariance_blockSymm_smul_of_mul_eq`: `Γ_0` with the parameters relabelled
  (`weakenedSum_comp_image`), for an intertwiner fixing `Γ`.
* `submatrix_levelZeroCovariance_blockSymm_smul`: the same with NO condition on `Γ`: `Γ_0` does not
  see `Γ` (`levelZeroCovariance_gammaFive_congr`), so the condition `S' Γ S = Γ` is not needed —
  RN1's spin group contains intertwiners anticommuting with `γ₅`.
* `levelZeroCubes_blockSymm_smul`, `submatrix_levelZeroDiagonal_blockSymm_smul`: the cubes
  meeting `K_c` move with the cubes, so `H_0(s)` is covariant with the parameters relabelled.
* `submatrix_levelZeroDiagonal_mul_levelZeroCovariance_blockSymm_smul`: the row covariance of
  `H_0(s) Γ_0(s)` (the unevaluated rows of `W_0^#`) at the cube neighbours, every `Γ`.
* `exists_levelZeroCovarianceLatticeData`: witness of the hypothesis set at the source's
  level-zero data (`L = 5`, `M = 25`, `K' = 13`) with the spin lift `S = S' = γ₁` of the rotation
  by `π` about the first axis (which does not fix `γ₅`) and the cube neighbours.

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), prop:rgnl-symmetries.
* [FBM1] *Fermion block analysis*, eq:local-level-zero-families (QED3.tex l.7757–7767).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix CubicalCochain ChamberDirac
open scoped Kronecker

namespace AffineSignedPerm

section Kernel

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

open ZMod

/-- **The transposed hopping blocks are intertwined by the transposed spin matrices**: if
`w(r r', i) = S w(r', i) S'` for the hopping blocks of `γ`, then the hopping blocks of `-γᵀ`
satisfy `w(r r', i) = S'ᵀ w(r', i) Sᵀ` (`transpose_bondHopping` at the reversed bond). -/
theorem bondHopping_neg_transpose_mul_eq {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ}
    {ρ : ℝ} {r : SignedPerm (Fin (n + 1))} {S S' : Matrix s s ℂ}
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (r' : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondHopping (fun μ ↦ -(γ μ)ᵀ) w ρ (r * r') i =
      S'ᵀ * bondHopping (fun μ ↦ -(γ μ)ᵀ) w ρ r' i * Sᵀ := by
  rw [← transpose_bondHopping, ← transpose_bondHopping, mul_assoc r r', hB, transpose_mul,
    transpose_mul, Matrix.mul_assoc]

/-- **Covariance of FBM1's level-zero left polymer propagators** `S'_{0,y}(Z, A)` under the block
symmetries, in the setting of `submatrix_levelZeroPolymerKernel_blockSymm_smul`: the left
propagator of `σ Z` at `e^{i q A}`, `φ_L`, at the chamber lifts of `g`, is
`(1 ⊗ S) S'_{0,y}(Z) (1 ⊗ S')` at `e^{i q φ_g* A}`, `φ_L ∘ Φ`. The left propagator is the
transpose of the right propagator of `(-γᵀ, Γᵀ, e^{-i q A}, φ_L⁻¹)`
(`levelZeroPolymerKernelLeft_eq_transpose`), covariant with the intertwiners `(S'ᵀ, Sᵀ)`
(`bondHopping_neg_transpose_mul_eq`). -/
theorem submatrix_levelZeroPolymerKernelLeft_blockSymm_smul {N K ℓ sc : ℕ} [NeZero N] [NeZero K]
    [NeZero ℓ] {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : IsTorusBlocks ℓ β) (hNK : sc * K = N) (hℓ : Odd ℓ) (hdvd : ℓ ∣ sc)
    (hodd : Odd (sc / ℓ)) (hN : chartWidth ℓ (3 * (sc / ℓ) / 2) ≤ N)
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M q : ℝ)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {Γ : Matrix s s ℂ} (hΓ : S' * Γ * S = Γ) (bL : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ : κ' ≃ κ')
    (hX : ∀ c, X' (blockSymm 1 r b • c) = (X' c).image σ) (Z : Finset κ') (y : ℝ) :
    (levelZeroPolymerKernelLeft γ w ρ (torusCast N) β ℓ M Γ bL sc (expLinkC q A) φL X'
        (Z.image σ) y).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        levelZeroPolymerKernelLeft γ w ρ (torusCast N) β ℓ M Γ bL sc
          (expLinkC q (pullback ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).toFun
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).dirs
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).sign
            (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A))
          (φL ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r) X' Z y *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') := by
  have hST : S'ᵀ * Sᵀ = 1 := by rw [← transpose_mul, hS, transpose_one]
  have hΓT : Sᵀ * Γᵀ * S'ᵀ = Γᵀ := by
    rw [← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc, hΓ]
  have key := submatrix_levelZeroPolymerKernel_blockSymm_smul hβ hNK hℓ hdvd hodd hN M q r b hST
    (bondHopping_neg_transpose_mul_eq hB) hΓT bL (-A) (fun v ↦ (φL v)⁻¹) X' σ hX Z y
  rw [expLinkC_neg, map_neg, expLinkC_neg] at key
  refine transpose_injective ?_
  rw [transpose_submatrix, transpose_one_kronecker_mul_mul, levelZeroPolymerKernelLeft_eq_transpose,
    levelZeroPolymerKernelLeft_eq_transpose, transpose_transpose, transpose_transpose]
  exact key

/-- **Covariance of FBM1's level-zero symmetrized polymer propagators**
`S_{0,y}^{sy}(Z) = (S_{0,y}(Z) + S'_{0,y}(Z)) / 2`, in the setting of
`submatrix_levelZeroPolymerKernel_blockSymm_smul`. -/
theorem submatrix_levelZeroPolymerKernelSym_blockSymm_smul {N K ℓ sc : ℕ} [NeZero N] [NeZero K]
    [NeZero ℓ] {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : IsTorusBlocks ℓ β) (hNK : sc * K = N) (hℓ : Odd ℓ) (hdvd : ℓ ∣ sc)
    (hodd : Odd (sc / ℓ)) (hN : chartWidth ℓ (3 * (sc / ℓ) / 2) ≤ N)
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M q : ℝ)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {Γ : Matrix s s ℂ} (hΓ : S' * Γ * S = Γ) (bL : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ : κ' ≃ κ')
    (hX : ∀ c, X' (blockSymm 1 r b • c) = (X' c).image σ) (Z : Finset κ') (y : ℝ) :
    (levelZeroPolymerKernelSym γ w ρ (torusCast N) β ℓ M Γ bL sc (expLinkC q A) φL X'
        (Z.image σ) y).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        levelZeroPolymerKernelSym γ w ρ (torusCast N) β ℓ M Γ bL sc
          (expLinkC q (pullback ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).toFun
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).dirs
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).sign
            (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A))
          (φL ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r) X' Z y *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') := by
  rw [levelZeroPolymerKernelSym, levelZeroPolymerKernelSym, submatrix_smul, Pi.smul_apply,
    Pi.smul_apply, submatrix_add, Pi.add_apply, Pi.add_apply,
    submatrix_levelZeroPolymerKernel_blockSymm_smul hβ hNK hℓ hdvd hodd hN M q r b hS hB hΓ bL A
      φL X' σ hX Z y,
    submatrix_levelZeroPolymerKernelLeft_blockSymm_smul hβ hNK hℓ hdvd hodd hN M q r b hS hB hΓ bL
      A φL X' σ hX Z y,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

/-- **Covariance of FBM1's level-zero covariance** `Γ_0(t, A) = ∑_Z t^Z S_{0,0}^{sy}(Z, A)` under
the block symmetries, for an intertwiner fixing `Γ`: the covariance at `e^{i q A}`, `φ_L` and the
parameters `t`, at the chamber lifts of `g`, is `(1 ⊗ S) Γ_0(t ∘ σ, e^{i q φ_g* A}, φ_L ∘ Φ)
(1 ⊗ S')` (`weakenedSum_comp_image`: the parameters move with the cubes). -/
theorem submatrix_levelZeroCovariance_blockSymm_smul_of_mul_eq {N K ℓ sc : ℕ} [NeZero N]
    [NeZero K] [NeZero ℓ] {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : IsTorusBlocks ℓ β) (hNK : sc * K = N) (hℓ : Odd ℓ) (hdvd : ℓ ∣ sc)
    (hodd : Odd (sc / ℓ)) (hN : chartWidth ℓ (3 * (sc / ℓ) / 2) ≤ N)
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M q : ℝ)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {Γ : Matrix s s ℂ} (hΓ : S' * Γ * S = Γ) (bL : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {κ' : Type*} [Fintype κ']
    [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ : κ' ≃ κ')
    (hX : ∀ c, X' (blockSymm 1 r b • c) = (X' c).image σ) (t : κ' → ℂ) :
    (levelZeroCovariance γ w ρ (torusCast N) β ℓ M Γ bL sc (expLinkC q A) φL X' t).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        levelZeroCovariance γ w ρ (torusCast N) β ℓ M Γ bL sc
          (expLinkC q (pullback ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).toFun
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).dirs
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).sign
            (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A))
          (φL ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r) X' (t ∘ σ) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') := by
  have ht : (t ∘ σ) ∘ σ.symm = t := funext fun c ↦ congrArg t (σ.apply_symm_apply c)
  have h1 := weakenedSum_comp_image σ
    (fun Z ↦ levelZeroPolymerKernelSym γ w ρ (torusCast N) β ℓ M Γ bL sc (expLinkC q A) φL X' Z 0)
    (t ∘ σ)
  rw [ht] at h1
  unfold levelZeroCovariance
  rw [← h1, submatrix_weakenedSum]
  exact weakenedSum_eq_mul_mul_of_eq (fun Z ↦ submatrix_levelZeroPolymerKernelSym_blockSymm_smul
    hβ hNK hℓ hdvd hodd hN M q r b hS hB hΓ bL A φL X' σ hX Z 0) (t ∘ σ)

/-- **Covariance of FBM1's level-zero covariance under the block symmetries, with no condition on
`Γ`** (the kernel half of the lattice line of NL1's eq:rgnl-lattice-symmetry at `k = 0`,
QED3.tex 31a47c5 l.12302–12309, "`Γ_k(g̃ s'', g̃ B) g̃ = g̃ Γ_k(s'', B)`"): for aligned blocks of
odd side `ℓ` in cubes of side `s` with `s / ℓ` odd and FBM1's window, any signed permutation `r`,
translation `b`, spin intertwiner `S S' = 1` of the hopping blocks and relabelling `σ` of the
parameters moving with the cubes, `Γ_0(t)` at `e^{i q A}`, `φ_L`, read at the chamber lifts of `g`,
is `(1 ⊗ S) Γ_0(t ∘ σ) (1 ⊗ S')` at `e^{i q φ_g* A}`, `φ_L ∘ Φ`, for EVERY `Γ`: `Γ_0` is taken at
`y = 0` and does not see `Γ` (`levelZeroCovariance_gammaFive_congr`), so
`submatrix_levelZeroCovariance_blockSymm_smul_of_mul_eq` applies at `Γ = 0`. RN1's spin group
contains intertwiners anticommuting with `γ₅` (the rotation by `π` about an axis), for which the
condition `S' γ₅ S = γ₅` of the kernel lemmas fails. -/
theorem submatrix_levelZeroCovariance_blockSymm_smul {N K ℓ sc : ℕ} [NeZero N]
    [NeZero K] [NeZero ℓ] {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : IsTorusBlocks ℓ β) (hNK : sc * K = N) (hℓ : Odd ℓ) (hdvd : ℓ ∣ sc)
    (hodd : Odd (sc / ℓ)) (hN : chartWidth ℓ (3 * (sc / ℓ) / 2) ≤ N)
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M q : ℝ)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {κ' : Type*} [Fintype κ']
    [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ : κ' ≃ κ')
    (hX : ∀ c, X' (blockSymm 1 r b • c) = (X' c).image σ) (t : κ' → ℂ) :
    (levelZeroCovariance γ w ρ (torusCast N) β ℓ M Γ bL sc (expLinkC q A) φL X' t).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        levelZeroCovariance γ w ρ (torusCast N) β ℓ M Γ bL sc
          (expLinkC q (pullback ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).toFun
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).dirs
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).sign
            (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A))
          (φL ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r) X' (t ∘ σ) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') := by
  rw [levelZeroCovariance_gammaFive_congr γ w ρ (torusCast N) β ℓ M Γ 0 bL sc (expLinkC q A) φL
      X' t,
    levelZeroCovariance_gammaFive_congr γ w ρ (torusCast N) β ℓ M Γ 0 bL sc _
      (φL ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r) X' (t ∘ σ)]
  exact submatrix_levelZeroCovariance_blockSymm_smul_of_mul_eq hβ hNK hℓ hdvd hodd hN M q r b hS hB
    (by rw [Matrix.mul_zero, Matrix.zero_mul]) bL A φL X' σ hX t

/-- **The cubes meeting `K_c` move with the cubes**: for odd `s` and `s K = N`,
`Cub(g c) = g_K Cub(c)` for `g = blockSymm s r b` on the sites and `g_K = blockSymm 1 r b` on the
cubes (`cubeIndex_blockSymm_smul`; `g` preserves the torus distance, `torusSupDist_smul`). -/
theorem levelZeroCubes_blockSymm_smul {N K sc : ℕ} [NeZero N] [NeZero K] [NeZero sc]
    (hsc : Odd sc) (hNK : sc * K = N) (L : ℕ) (r : SignedPerm (Fin (n + 1)))
    (b : Fin (n + 1) → ℤ) (c : Fin (n + 1) → ZMod N) :
    levelZeroCubes sc K L (blockSymm sc r b • c) =
      (levelZeroCubes sc K L c).image (MulAction.toPerm (blockSymm 1 r b)) := by
  ext a
  simp only [mem_levelZeroCubes, Finset.mem_image, MulAction.toPerm_apply]
  constructor
  · rintro ⟨c', hc', rfl⟩
    refine ⟨cubeIndex sc K ((blockSymm sc r b)⁻¹ • c'),
      ⟨(blockSymm sc r b)⁻¹ • c', ?_, rfl⟩, ?_⟩
    · rw [← torusSupDist_smul (blockSymm sc r b), smul_inv_smul]
      exact hc'
    · rw [← cubeIndex_blockSymm_smul hsc hNK, smul_inv_smul]
  · rintro ⟨a', ⟨c', hc', rfl⟩, rfl⟩
    exact ⟨blockSymm sc r b • c', by rw [torusSupDist_smul]; exact hc',
      cubeIndex_blockSymm_smul hsc hNK r b c'⟩

omit [Fintype s] in
/-- **Covariance of FBM1's level-zero diagonal family** `H_0(s)` (eq:local-level-zero-families,
QED3.tex 31a47c5 l.7760–7763) under the block symmetries: read at the chamber lifts of
`g = blockSymm s r b`, `H_0(t)` is `H_0(t ∘ g_K)` (`levelZeroCubes_blockSymm_smul`). -/
theorem submatrix_levelZeroDiagonal_blockSymm_smul {N K sc : ℕ} [NeZero N] [NeZero K]
    [NeZero sc] (hsc : Odd sc) (hNK : sc * K = N) (L : ℕ) (r : SignedPerm (Fin (n + 1)))
    (b : Fin (n + 1) → ℤ) (t : (Fin (n + 1) → ZMod K) → ℂ) :
    (levelZeroDiagonal (N := N) (s := s) sc K L t).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      levelZeroDiagonal (N := N) (s := s) sc K L (t ∘ MulAction.toPerm (blockSymm 1 r b)) := by
  rw [levelZeroDiagonal, levelZeroDiagonal, submatrix_diagonal_equiv]
  refine congrArg diagonal (funext fun x ↦ ?_)
  change ∏ a ∈ levelZeroCubes sc K L (blockSymm sc r b • x.1.1), t a =
    ∏ a ∈ levelZeroCubes sc K L x.1.1, t (MulAction.toPerm (blockSymm 1 r b) a)
  rw [levelZeroCubes_blockSymm_smul hsc hNK, Finset.prod_image fun _ _ _ _ h ↦
    (MulAction.toPerm (blockSymm 1 r b)).injective h]

/-- **The row covariance of `H_0(s) Γ_0(s)`** (the unevaluated rows of `W_0^# = H_0^# Γ_0`,
QED3.tex 31a47c5 l.11370–11393 at `k = 0`; NL1's "covariance of the kernel families",
l.12302–12309): in the setting of `submatrix_levelZeroCovariance_blockSymm_smul` at FBM1's cube
neighbours (`cubeNeighbours_smul`) and every `Γ`, `H_0(t) Γ_0(t)` at `e^{i q A}`, `φ_L`, read at
the chamber lifts of `g`, is `(1 ⊗ S) H_0(t ∘ g_K) Γ_0(t ∘ g_K) (1 ⊗ S')` at `e^{i q φ_g* A}`,
`φ_L ∘ Φ` (`H_0` is spin-scalar, `levelZeroDiagonal_mul_one_kronecker`). -/
theorem submatrix_levelZeroDiagonal_mul_levelZeroCovariance_blockSymm_smul {N K ℓ sc : ℕ}
    [NeZero N] [NeZero K] [NeZero ℓ] {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : IsTorusBlocks ℓ β) (hNK : sc * K = N) (hℓ : Odd ℓ) (hdvd : ℓ ∣ sc)
    (hodd : Odd (sc / ℓ)) (hN : chartWidth ℓ (3 * (sc / ℓ) / 2) ≤ N)
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M q : ℝ)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ) (L : ℕ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (t : (Fin (n + 1) → ZMod K) → ℂ) :
    (levelZeroDiagonal (s := s) sc K L t *
        levelZeroCovariance γ w ρ (torusCast N) β ℓ M Γ bL sc (expLinkC q A) φL cubeNeighbours
          t).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        (levelZeroDiagonal (s := s) sc K L (t ∘ MulAction.toPerm (blockSymm 1 r b)) *
          levelZeroCovariance γ w ρ (torusCast N) β ℓ M Γ bL sc
            (expLinkC q (pullback ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).toFun
              ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).dirs
              ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).sign
              (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A))
            (φL ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r) cubeNeighbours
            (t ∘ MulAction.toPerm (blockSymm 1 r b))) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') := by
  have hsc : Odd sc := Nat.mul_div_cancel' hdvd ▸ hℓ.mul hodd
  have : NeZero sc := ⟨hsc.pos.ne'⟩
  rw [← submatrix_mul_equiv _ _ _
      ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) _,
    submatrix_levelZeroDiagonal_blockSymm_smul hsc hNK,
    submatrix_levelZeroCovariance_blockSymm_smul hβ hNK hℓ hdvd hodd hN M q r b hS hB Γ bL A φL
      cubeNeighbours (MulAction.toPerm (blockSymm 1 r b)) (fun c ↦ cubeNeighbours_smul _ c) t]
  simp only [← Matrix.mul_assoc, levelZeroDiagonal_mul_one_kronecker]

end Kernel

end AffineSignedPerm

namespace AbelianGauge.Extraction

section Witness

open AffineSignedPerm EuclideanSpace

/-- **Witness of the hypothesis set of `submatrix_levelZeroCovariance_blockSymm_smul`** at the
source's level-zero data (`L = 5`, `M = 25`, `K' = 13`: aligned `L`-blocks of the step,
`s K = N` with `s = 25`, `K = 65`, odd `ℓ = 5` dividing `s` with `s / ℓ` odd, FBM1's chart window),
the chamber spin matrices and a NON-trivial element of RN1's group: the rotation by `π` about the
first axis, `r = (1, -1, -1)` with `r.right = 1`, `r ≠ 1`, its spin lift `S = S' = γ₁`
(`S S' = 1`, `S γ_μ S' = r_μ γ_μ`, hence the hopping intertwiner `hB` at every weight and `ρ`),
which does NOT fix `γ₅` (`γ₁ γ₅ γ₁ = -γ₅ ≠ γ₅`: the condition `S' Γ S = Γ` of the kernel lemmas
fails at `Γ = γ₅`), and the cube neighbours moving with the cubes (`cubeNeighbours_smul`) at
every translation `b`. -/
theorem exists_levelZeroCovarianceLatticeData :
    ∃ r : SignedPerm (Fin 3), r.right = 1 ∧ r ≠ 1 ∧
      chamberGamma 0 * chamberGamma 0 = 1 ∧
      (∀ (w : Fin 4 → ℝ) (ρ : ℝ) (r' : SignedPerm (Fin 3)) (i : Fin 4),
        bondHopping chamberGamma w ρ (r * r') i =
          chamberGamma 0 * bondHopping chamberGamma w ρ r' i * chamberGamma 0) ∧
      chamberGamma 0 * chamberGammaFive * chamberGamma 0 ≠ chamberGammaFive ∧
      IsTorusBlocks 5 (fun x : Fin 3 → ZMod (5 ^ 0 * (5 * (25 * 13))) ↦
        torusCoarse 5 (25 * 13) (torusCoarse (5 ^ 0) (5 * (25 * 13)) x)) ∧
      25 * (5 * 13) = 5 ^ 0 * (5 * (25 * 13)) ∧ Odd 5 ∧ 5 ∣ 25 ∧ Odd (25 / 5) ∧
      chartWidth 5 (3 * (25 / 5) / 2) ≤ 5 ^ 0 * (5 * (25 * 13)) ∧
      ∀ (b : Fin 3 → ℤ) (c : Fin 3 → ZMod (5 * 13)),
        cubeNeighbours (blockSymm 1 r b • c) =
          (cubeNeighbours c).image (MulAction.toPerm (blockSymm 1 r b)) := by
  let r : SignedPerm (Fin 3) := ⟨fun μ ↦ if μ = 0 then 1 else -1, 1⟩
  have hr : r.right = 1 := rfl
  have hSr : ∀ μ, chamberGamma 0 * chamberGamma μ * chamberGamma 0 =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ := by
    intro μ
    by_cases h : μ = 0
    · subst h
      simp [r, chamberGamma_mul_self]
    · have h' : (0 : Fin 3) ≠ μ := fun h0 ↦ h h0.symm
      rw [chamberGamma_mul_chamberGamma_of_ne h', Matrix.neg_mul, Matrix.mul_assoc,
        chamberGamma_mul_self, Matrix.mul_one]
      simp [r, h]
  have hB := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin 3) (5 ^ 0) 5 (25 * 13)
  rw [show 5 * 5 ^ 0 = 5 by norm_num] at hB
  refine ⟨r, hr, fun h ↦ ?_, chamberGamma_mul_self 0,
    fun w ρ r' i ↦ bondHopping_mul_eq_of_conj_eq hr hSr (chamberGamma_mul_self 0) w ρ r' i,
    fun h ↦ ?_, hB, by norm_num, ⟨2, by norm_num⟩, ⟨5, by norm_num⟩, ⟨2, by norm_num⟩,
    by norm_num [chartWidth], fun b c ↦ cubeNeighbours_smul _ c⟩
  · have h1 := congrArg (fun g : SignedPerm (Fin 3) ↦ g.left 1) h
    simp only [r, SemidirectProduct.one_left, Pi.one_apply] at h1
    exact absurd h1 (by decide)
  · rw [Matrix.mul_assoc, chamberGammaFive_mul_chamberGamma, Matrix.mul_neg, ← Matrix.mul_assoc,
      chamberGamma_mul_self, Matrix.one_mul] at h
    have h1 := congrArg (fun A ↦ A * chamberGammaFive) h
    simp only [Matrix.neg_mul, chamberGammaFive_mul_self] at h1
    have h2 := congrFun (congrFun h1 (Sum.inl 0)) (Sum.inl 0)
    norm_num at h2

end Witness

end AbelianGauge.Extraction
