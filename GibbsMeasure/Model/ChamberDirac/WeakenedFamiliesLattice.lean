/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LocalInverseCovariance
public import GibbsMeasure.Model.ChamberDirac.WeakenedFamiliesGauge
public import GibbsMeasure.Model.ChamberDirac.CharacterDeterminant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverDeterminant

/-!
# Lattice covariance of the weakened coarse families

FBM1 Proposition 6.1 (`prop:local-determinant-expansion`, the covariance of the local terms under
the lattice step group) for the weakened coarse families of FBM1 eq:local-coarse-families at
complex connections (`Model/ChamberDirac/CoarseCovarianceComplex`), the families that NLM1's first
families read (`H_k(s'', B)`, `Γ_k(s'', B)`, `M_k(X, B)`; QED3.tex 31a47c5 l.7618–7657). This is
the lattice half of the row covariances in the proof of `eq:rgnl-lattice-symmetry`
(QED3.tex 31a47c5 l.12249–12260); the gauge half is `Model/ChamberDirac/WeakenedFamiliesGauge`.

* `transpose_one_kronecker_mul_mul`: `((1 ⊗ V) A (1 ⊗ V'))ᵀ = (1 ⊗ V'ᵀ) Aᵀ (1 ⊗ Vᵀ)`.
* `submatrix_perturbedPolymerKernelLeft_blockSymm_smul`,
  `submatrix_perturbedPolymerKernelSym_blockSymm_smul`: the left and symmetrized polymer
  propagators of a perturbation are covariant when the auxiliary operators and the perturbation
  are, as the right ones (`submatrix_perturbedPolymerKernel_blockSymm_smul`): the left kernel is
  the transpose of the right kernel of the transposes (`transpose_perturbedPolymerKernelLeft`),
  and transposition turns the spin intertwiners `S, S'` (`S S' = 1`) into `S'ᵀ, Sᵀ`.
* `perturbedPolymerKernelSym_blockedChamberDiracC_pullback_blockSymm`: for FBM1's aligned windows,
  `g = blockSymm s r t`, an even spin intertwiner `S S' = 1` of `r` fixing `Γ` and fine means
  carried by `g` (`(1 ⊗ S') P(Φ ·, Φ ·) (1 ⊗ S) = P₂`), the symmetrized polymer propagators of the
  blocked chamber operator at `e^{i q φ_g* A}` with any penalty coefficients `c` are
  `(1 ⊗ S') S^{sy}(σ Z, A)(Φ ·, Φ ·) (1 ⊗ S)` (`blockedPropagatorC_pullback_blockSymm` is the
  right kernel at `c = blockPenaltyCoeffs a b b_L y`).
* `one_kronecker_mul_blockLiftUnits_mul_blockAverageUnits_mul_one_kronecker`,
  `one_kronecker_mul_blockLiftUnits_mul_blockMeanUnits_mul_mul_one_kronecker`: the fine means of
  the complex block maps `𝒬♯ 𝒬`, `𝒬♯ P_L 𝒬` are carried by every relabelling `(Φ, g_B)` with
  `β₁ ∘ g = g_B ∘ β₁` that moves the coarse mean as `P_L(ψ_L₂) = P_L(ψ_L)(g_B ·, g_B ·)`: the fine
  phases of the moved data are `ψ ∘ Φ`.
* **`weakenedDiracPrimitive_pullback_blockSymm`**: the local Dirac primitives
  `M(Z) = a b² 𝒬 S_∞^{sy}(Z) 𝒬♯` satisfy
  `M(Z; e^{i q φ_g* A}, ψ ∘ Φ, ψ_L₂) = (1 ⊗ S') M(σ Z; e^{i q A}, ψ, ψ_L)(g_B ·, g_B ·) (1 ⊗ S)`.
* `weakenedCovariance_pullback_blockSymm`: the weakened coarse covariance
  `Γ(t) = 𝓑 + a b² 𝓑 𝒬 S_0^{sy}(t) 𝒬♯ 𝓑` satisfies
  `Γ(t; e^{i q φ_g* A}, ψ ∘ Φ, ψ_L₂) = (1 ⊗ S') Γ(t ∘ σ⁻¹; e^{i q A}, ψ, ψ_L)(g_B ·, g_B ·) (1 ⊗ S)`
  (the coarse penalty inverse moves with the coarse means,
  `coarsePenaltyInverse_blockMeanUnits_submatrix`).
* `weakenedDiracPrimitive_chamber_pullback_blockSymm`,
  `weakenedMeanField_chamber_pullback_blockSymm`, `weakenedCovariance_chamber_pullback_blockSymm`:
  the instances at NLM1's data (cubes of side
  `L^k M`, `M = L^{i+1}`, unit blocks of side `L^k`, fine phases `e^{i q τ_k B}`, coarse transports
  `e^{i q τ(z', z) B}`) for `g = blockSymm (L^k M) r t`, with
  `g_B = blockSymm L r (L^i t + c - r c)` on the unit blocks.
* `weakenedDiracPrimitive_chamber_add_pullback_seam`, `weakenedMeanField_chamber_add_pullback_seam`,
  `weakenedCovariance_chamber_add_pullback_seam`: the `±1` twist of the antiperiodic fermions,
  `M(Z; B + φ_g* A_χ) = diag(ε) M(Z; B + A_χ) diag(ε)`,
  `H(t; B + φ_g* A_χ) = diag(ε_g) H(t; B + A_χ) diag(ε)` and
  `Γ(t; B + φ_g* A_χ) = diag(ε) Γ(t; B + A_χ) diag(ε)` for `g = blockSymm (L^{k+1}) r t`
  (the link fields differ by the real gauge `ε_g`; the phases see neither seam).
* `weakenedDiracPrimitive_chamber_pullback_blockSymm_add_seam`,
  `weakenedMeanField_chamber_pullback_blockSymm_add_seam`,
  `weakenedCovariance_chamber_pullback_blockSymm_add_seam`: the two combined, the lattice line at
  the source's seam-shifted connection,
  `M(Z; φ_g* B + A_χ) = diag(ε) (1 ⊗ S') M(σ Z; B + A_χ)(g_B ·, g_B ·) (1 ⊗ S) diag(ε)`.
* `weakenedFamilies_spin_eq`: at `y = 0` the families do not see the spin involution `Γ`
  (chirality-blind coefficients), so the covariances above hold for every spin intertwiner of `r`,
  including those anticommuting with `γ₅`.

These are reductions, NOT the source statement: the spin intertwiner `(S, S')` of `r` and the cube
relabelling `σ` are premises, and the covariance of the first families `G₁`, `J^#`, `G₂`, `G₃` and
of `W^#` is owed (Divergences NLM1-8.1-M′ (d4), (d5)).

## References

* FBM1: *Chamber fermion locality and local integration*, §4.3 (eq:local-coarse-families), §6
  (Proposition 6.1).
* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), prop:rgnl-symmetries,
  eq:rgnl-lattice-symmetry.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell CubicalCochain Parametrix ChamberDirac
  AbelianGauge.OddCover
open scoped Kronecker

namespace Parametrix

/-- **Weakened sums of restricted kernels**:
`(∑_Z t^Z S(Z))(e₁ ·, e₂ ·) = ∑_Z t^Z S(Z)(e₁ ·, e₂ ·)`. -/
theorem submatrix_weakenedSum {κ m n l o : Type*} [Fintype κ] (S : Finset κ → Matrix m n ℂ)
    (t : κ → ℂ) (e₁ : l → m) (e₂ : o → n) :
    (weakenedSum S t).submatrix e₁ e₂ = weakenedSum (fun Z ↦ (S Z).submatrix e₁ e₂) t := by
  ext i j
  simp only [weakenedSum, submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]

/-- **Weakened sums along relabelled polymers**: for a relabelling `σ` of the cubes,
`∑_Z t^Z S(σ Z) = ∑_Z (t ∘ σ⁻¹)^Z S(Z)`. -/
theorem weakenedSum_comp_image {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommMonoid M]
    [SMul ℂ M] (σ : κ ≃ κ) (S : Finset κ → M) (t : κ → ℂ) :
    weakenedSum (fun Z ↦ S (Z.image σ)) t = weakenedSum S (t ∘ σ.symm) := by
  unfold weakenedSum
  refine Fintype.sum_equiv σ.finsetCongr _ _ fun Z ↦ ?_
  rw [Equiv.finsetCongr_apply, Finset.prod_map, Finset.map_eq_image]
  simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]

end Parametrix

namespace AffineSignedPerm

/-! ### The left and symmetrized polymer propagators -/

section Kernel

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

omit [DecidableEq s] in
/-- **The transpose of a spin conjugation**: `((1 ⊗ V) A (1 ⊗ V'))ᵀ = (1 ⊗ V'ᵀ) Aᵀ (1 ⊗ Vᵀ)`. -/
theorem transpose_one_kronecker_mul_mul {m : Type*} [Fintype m] [DecidableEq m]
    (V V' : Matrix s s ℂ) (A : Matrix (m × s) (m × s) ℂ) :
    (((1 : Matrix m m ℂ) ⊗ₖ V) * A * ((1 : Matrix m m ℂ) ⊗ₖ V'))ᵀ =
      ((1 : Matrix m m ℂ) ⊗ₖ V'ᵀ) * Aᵀ * ((1 : Matrix m m ℂ) ⊗ₖ Vᵀ) := by
  rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, ← kroneckerMap_transpose,
    transpose_one, Matrix.mul_assoc]

/-- **Covariance of the left polymer propagators** `S'_L(Z)` (`perturbedPolymerKernelLeft`): in
the setting of `submatrix_perturbedPolymerKernel_blockSymm_smul`, the left polymer propagator of
`σ Z` at the chamber lifts of `g` is `(1 ⊗ S) S'_L(Z) (1 ⊗ S')` for `R'`, `F'`
(`transpose_perturbedPolymerKernelLeft`: the right kernel of the transposes, covariant with the
spin intertwiners `S'ᵀ Sᵀ = 1`). -/
theorem submatrix_perturbedPolymerKernelLeft_blockSymm_smul {N K L ℓ₁ J sc : ℕ} [NeZero N]
    [NeZero K] [NeZero L] [NeZero ℓ₁] (hNK : sc * K = N) (ha : Odd (L * ℓ₁))
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hN : chartWidth (L * ℓ₁) J ≤ N)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (R R' : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ : κ' ≃ κ')
    (hX : ∀ k, X' (blockSymm 1 r b • k) = (X' k).image σ)
    (hR : ∀ k, (R (blockSymm 1 r b • k)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S) * R' k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S'))
    (hF : F.submatrix ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
          (Equiv.refl s)) ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) * F' *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S'))
    (Z : Finset κ') :
    (perturbedPolymerKernelLeft L ℓ₁ J sc R F X' (Z.image σ)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        perturbedPolymerKernelLeft L ℓ₁ J sc R' F' X' Z *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') := by
  have hST : S'ᵀ * Sᵀ = 1 := by rw [← transpose_mul, hS, transpose_one]
  refine transpose_injective ?_
  rw [transpose_submatrix, transpose_perturbedPolymerKernelLeft, transpose_one_kronecker_mul_mul,
    transpose_perturbedPolymerKernelLeft]
  refine submatrix_perturbedPolymerKernel_blockSymm_smul hNK ha hdvd hodd hN r b hST
    (fun k ↦ (R k)ᵀ) (fun k ↦ (R' k)ᵀ) Fᵀ F'ᵀ X' σ hX (fun k ↦ ?_) ?_ Z
  · have h := congrArg transpose (hR k)
    rw [transpose_submatrix, transpose_one_kronecker_mul_mul] at h
    exact h
  · have h := congrArg transpose hF
    rw [transpose_submatrix, transpose_one_kronecker_mul_mul] at h
    exact h

/-- **Covariance of the symmetrized polymer propagators** `S'^{sy}(Z) = (S'(Z) + S'_L(Z)) / 2`
(`perturbedPolymerKernelSym`), in the setting of
`submatrix_perturbedPolymerKernel_blockSymm_smul`. -/
theorem submatrix_perturbedPolymerKernelSym_blockSymm_smul {N K L ℓ₁ J sc : ℕ} [NeZero N]
    [NeZero K] [NeZero L] [NeZero ℓ₁] (hNK : sc * K = N) (ha : Odd (L * ℓ₁))
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hN : chartWidth (L * ℓ₁) J ≤ N)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (R R' : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ : κ' ≃ κ')
    (hX : ∀ k, X' (blockSymm 1 r b • k) = (X' k).image σ)
    (hR : ∀ k, (R (blockSymm 1 r b • k)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S) * R' k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S'))
    (hF : F.submatrix ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
          (Equiv.refl s)) ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) * F' *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S'))
    (Z : Finset κ') :
    (perturbedPolymerKernelSym L ℓ₁ J sc R F X' (Z.image σ)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        perturbedPolymerKernelSym L ℓ₁ J sc R' F' X' Z *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') := by
  rw [perturbedPolymerKernelSym, perturbedPolymerKernelSym, submatrix_smul, Pi.smul_apply,
    Pi.smul_apply, submatrix_add, Pi.add_apply, Pi.add_apply,
    submatrix_perturbedPolymerKernel_blockSymm_smul hNK ha hdvd hodd hN r b hS R R' F F' X' σ hX
      hR hF Z,
    submatrix_perturbedPolymerKernelLeft_blockSymm_smul hNK ha hdvd hodd hN r b hS R R' F F' X'
      σ hX hR hF Z,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

end Kernel

/-! ### Chirality-blind penalties

FBM1's weakened families use the coarse penalty at `y = 0` (`𝓑_{k,0}`, `blockPenaltyCoeffs a b c 0`)
and the constant coefficients `a b`: the coefficients of the pieces `E_σ Π` do not depend on the
chirality `σ`, so the families do not see the spin involution `Γ` (`E_+ + E_- = 1`). Hence their
lattice covariance needs no condition `S' Γ S = Γ` on the spin intertwiner: RN1's spin group
contains intertwiners anticommuting with `γ₅` (e.g. `γ₁` for the rotation by `π` about the first
axis). -/

section Chirality

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

omit [DecidableEq s] [Fintype s] in
/-- `E_+ Π + E_- Π = Π` for the two chiralities of a penalty piece. -/
theorem penaltyPiece_true_add_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S P₁ P_L : Matrix ι ι ℂ) (x : Bool) :
    penaltyPiece S P₁ P_L (true, x) + penaltyPiece S P₁ P_L (false, x) =
      if x then P_L else P₁ - P_L := by
  have h : ∀ T : Matrix ι ι ℂ, (1 / 2 : ℂ) • (1 + (1 : ℂ) • S) * T +
      (1 / 2 : ℂ) • (1 + (-1 : ℂ) • S) * T = T := fun T ↦ by
    rw [← Matrix.add_mul, ← smul_add,
      show (1 + (1 : ℂ) • S) + (1 + (-1 : ℂ) • S) = (2 : ℂ) • 1 by module, smul_smul]
    norm_num
  simpa [penaltyPiece] using h (if x then P_L else P₁ - P_L)

omit [DecidableEq s] [Fintype s] in
/-- **Chirality-blind penalty sums**: if `c_{(+, x)} = c_{(-, x)}` for both kinds `x`, then
`∑_a c_a E_a(S) Π_a` does not depend on the involution `S`. -/
theorem sum_smul_penaltyPiece_eq_of_forall_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S S' P₁ P_L : Matrix ι ι ℂ) {c : Bool × Bool → ℂ} (hc : ∀ x, c (true, x) = c (false, x)) :
    ∑ a, c a • penaltyPiece S P₁ P_L a = ∑ a, c a • penaltyPiece S' P₁ P_L a := by
  have h : ∀ T : Matrix ι ι ℂ, ∑ a, c a • penaltyPiece T P₁ P_L a =
      c (false, true) • P_L + c (false, false) • (P₁ - P_L) := fun T ↦ by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, hc, hc,
      add_add_add_comm, ← smul_add, ← smul_add, penaltyPiece_true_add_false,
      penaltyPiece_true_add_false]
    simp
  rw [h, h]

/-- **FBM1's penalty coefficients at `y = 0` are chirality-blind.** -/
theorem blockPenaltyCoeffs_zero_true (a b c : ℝ) (x : Bool) :
    blockPenaltyCoeffs a b c 0 (true, x) = blockPenaltyCoeffs a b c 0 (false, x) := by
  simp [blockPenaltyCoeffs]

/-- **Chirality-blind blocked operators**: at coefficients with `c_{(+, x)} = c_{(-, x)}` the
blocked chamber operator does not depend on the spin involution. -/
theorem blockedChamberDiracC_eq_of_forall_eq {X : Type*} [AddCommGroup X] [DecidableEq X]
    [Fintype X] (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    (p : (Fin (n + 1) → ℤ) →+ X) (M : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (S S' P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s)
      ((X × SignedPerm (Fin (n + 1))) × s) ℂ) {c : Bool × Bool → ℂ}
    (hc : ∀ x, c (true, x) = c (false, x)) :
    blockedChamberDiracC γ w ρ p M z S P₁ P_L c = blockedChamberDiracC γ w ρ p M z S' P₁ P_L c := by
  rw [blockedChamberDiracC, blockedChamberDiracC,
    sum_smul_penaltyPiece_eq_of_forall_eq S S' P₁ P_L hc]

/-- **FBM1's weakened families do not see the spin involution** (`𝓑_{k,0}`,
`coarsePenaltyInverse_zero`, and the chirality-blind coefficients `a b`,
`blockPenaltyCoeffs a b c 0`): `M(Z)`, `H(t)` and `Γ(t)` at `Γ` equal those at any `Γ'`. -/
theorem weakenedFamilies_spin_eq (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ : ℝ) {N K : ℕ} [NeZero N] [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
    {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L]
    [NeZero ℓ₁] (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (sc : ℕ) (Γ Γ' : Matrix s s ℂ)
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
    (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) :
    (∀ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ Z =
      weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ' X' π ψL a b z ψ Z) ∧
    (∀ [Fintype κ'] (t : κ' → ℂ),
      weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ t =
        weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ' X' π ψL a b z ψ t) ∧
    ∀ [Fintype κ'] (t : κ' → ℂ),
      weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ t =
        weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ' X' π ψL a b c z ψ t := by
  have hP : ∀ {cf : Bool × Bool → ℂ}, (∀ x, cf (true, x) = cf (false, x)) →
      penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ cf =
        penalizedOperatorC γ w ρ p β₁ M Γ' π ψL z ψ cf := fun hc ↦
    blockedChamberDiracC_eq_of_forall_eq γ w ρ p M z _ _ _ _ hc
  have hC : ∀ {cf : Bool × Bool → ℂ}, (∀ x, cf (true, x) = cf (false, x)) →
      chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ
        cf = chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ'
          π ψL z ψ cf := fun hc ↦
    funext fun _ ↦ blockedChamberDiracC_eq_of_forall_eq γ w ρ _ M _ _ _ _ _ hc
  refine ⟨fun Z ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · unfold weakenedDiracPrimitive
    rw [hP fun _ ↦ rfl, hC fun _ ↦ rfl]
  · unfold weakenedMeanField
    rw [hP fun _ ↦ rfl, hC fun _ ↦ rfl]
  · unfold weakenedCovariance
    rw [hP (blockPenaltyCoeffs_zero_true a b c), hC (blockPenaltyCoeffs_zero_true a b c),
      coarsePenaltyInverse_zero, coarsePenaltyInverse_zero]

end Chirality

/-! ### The penalized operators and the local Dirac primitives -/

section Primitive

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

omit [DecidableEq s] [Fintype s] in
/-- Matrices intertwined with the outer factors move through a triple product:
`P (D₁ T D₂) P' = D₁' (P T P') D₂'` when `P D₁ = D₁' P` and `D₂ P' = P' D₂'` (the rectangular
form of `mul_mul_mul_mul_eq_of_commute`). -/
theorem mul_mul_mul_mul_eq_of_mul_eq {U V W X : Type*} [Fintype U] [Fintype V] [Fintype W]
    [Fintype X] {P : Matrix U V ℂ} {D₁ : Matrix V V ℂ} {D₁' : Matrix U U ℂ}
    {P' : Matrix W X ℂ} {D₂ : Matrix W W ℂ} {D₂' : Matrix X X ℂ} (T : Matrix V W ℂ)
    (h₁ : P * D₁ = D₁' * P) (h₂ : D₂ * P' = P' * D₂') :
    P * (D₁ * T * D₂) * P' = D₁' * (P * T * P') * D₂' := by
  calc P * (D₁ * T * D₂) * P' = (P * D₁) * T * (D₂ * P') := by simp only [Matrix.mul_assoc]
    _ = (D₁' * P) * T * (P' * D₂') := by rw [h₁, h₂]
    _ = D₁' * (P * T * P') * D₂' := by simp only [Matrix.mul_assoc]

/-- A spin conjugation `(1 ⊗ S') A (1 ⊗ S)`, `S' S = 1`, fixes every `A` commuting with
`1 ⊗ S'`. -/
theorem one_kronecker_mul_mul_one_kronecker_eq_of_commute {m : Type*} [Fintype m]
    [DecidableEq m] {S S' : Matrix s s ℂ} (hS : S' * S = 1) {A : Matrix (m × s) (m × s) ℂ}
    (hA : ((1 : Matrix m m ℂ) ⊗ₖ S') * A = A * ((1 : Matrix m m ℂ) ⊗ₖ S')) :
    ((1 : Matrix m m ℂ) ⊗ₖ S') * A * ((1 : Matrix m m ℂ) ⊗ₖ S) = A := by
  rw [hA, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one,
    Matrix.mul_one]

/-- `(1 ⊗ S') ((1 ⊗ S) A (1 ⊗ S')) (1 ⊗ S) = A` for `S' S = 1`. -/
theorem one_kronecker_mul_one_kronecker_mul_mul_mul_one_kronecker {m : Type*} [Fintype m]
    [DecidableEq m] {S S' : Matrix s s ℂ} (hS : S' * S = 1) (A : Matrix (m × s) (m × s) ℂ) :
    ((1 : Matrix m m ℂ) ⊗ₖ S') *
        (((1 : Matrix m m ℂ) ⊗ₖ S) * A * ((1 : Matrix m m ℂ) ⊗ₖ S')) *
        ((1 : Matrix m m ℂ) ⊗ₖ S) = A := by
  simp only [← Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one, Matrix.one_mul,
    Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one, Matrix.mul_one]

/-- **The fine mean `𝒬♯ 𝒬` of the complex block maps is carried by relabellings**: for chamber
relabellings `Φ` of the sites and `g_B` of the blocks with `β ∘ Φ = g_B ∘ β` and `S' S = 1`,
`(1 ⊗ S') (𝒬♯_ψ 𝒬_ψ)(Φ ·, Φ ·) (1 ⊗ S) = 𝒬♯_{ψ ∘ Φ} 𝒬_{ψ ∘ Φ}`. -/
theorem one_kronecker_mul_blockLiftUnits_mul_blockAverageUnits_mul_one_kronecker {X B : Type*}
    [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (Φ : X × SignedPerm (Fin (n + 1)) ≃ X × SignedPerm (Fin (n + 1))) (gB : B ≃ B)
    {β : X → B} (hβ : ∀ v, β (Φ v).1 = gB (β v.1)) (ψ : X × SignedPerm (Fin (n + 1)) → ℂˣ)
    {S S' : Matrix s s ℂ} (hS : S' * S = 1) :
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) ψ *
          blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) ψ).submatrix
          (Φ.prodCongr (Equiv.refl s)) (Φ.prodCongr (Equiv.refl s)) *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) =
      blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (ψ ∘ Φ) *
        blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (ψ ∘ Φ) := by
  rw [← submatrix_mul_equiv _ _ _ (gB.prodCongr (Equiv.refl s)) _,
    submatrix_blockAverageUnits Φ gB (β := fun v ↦ β v.1) hβ ψ,
    submatrix_blockLiftUnits Φ gB (β := fun v ↦ β v.1) hβ ψ]
  refine one_kronecker_mul_mul_one_kronecker_eq_of_commute hS ?_
  rw [← Matrix.mul_assoc, kronecker_one_mul_blockLiftUnits, Matrix.mul_assoc,
    ← blockAverageUnits_mul_kronecker_one]
  exact (Matrix.mul_assoc _ _ _).symm

/-- **The coarse mean `𝒬♯ P_L 𝒬` of the complex block maps is carried by relabellings**: in the
setting of `one_kronecker_mul_blockLiftUnits_mul_blockAverageUnits_mul_one_kronecker`, if the
coarse mean of `ψ_L'` is that of `ψ_L` at `(g_B ·, g_B ·)`,
`(1 ⊗ S') (𝒬♯_ψ P_L(ψ_L) 𝒬_ψ)(Φ ·, Φ ·) (1 ⊗ S) = 𝒬♯_{ψ ∘ Φ} P_L(ψ_L') 𝒬_{ψ ∘ Φ}`. -/
theorem one_kronecker_mul_blockLiftUnits_mul_blockMeanUnits_mul_mul_one_kronecker {X B Bc : Type*}
    [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] [DecidableEq Bc]
    (Φ : X × SignedPerm (Fin (n + 1)) ≃ X × SignedPerm (Fin (n + 1))) (gB : B ≃ B)
    {β : X → B} (hβ : ∀ v, β (Φ v).1 = gB (β v.1)) (ψ : X × SignedPerm (Fin (n + 1)) → ℂˣ)
    (π : B → Bc) {ψL ψL' : B → ℂˣ}
    (hP : blockMeanUnits (s := s) π ψL' = (blockMeanUnits (s := s) π ψL).submatrix
      (gB.prodCongr (Equiv.refl s)) (gB.prodCongr (Equiv.refl s)))
    {S S' : Matrix s s ℂ} (hS : S' * S = 1) :
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) ψ *
          blockMeanUnits (s := s) π ψL *
          blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) ψ).submatrix
          (Φ.prodCongr (Equiv.refl s)) (Φ.prodCongr (Equiv.refl s)) *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) =
      blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (ψ ∘ Φ) *
        blockMeanUnits (s := s) π ψL' *
        blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (ψ ∘ Φ) := by
  rw [← submatrix_mul_equiv _ _ _ (gB.prodCongr (Equiv.refl s)) _,
    ← submatrix_mul_equiv _ _ _ (gB.prodCongr (Equiv.refl s)) _,
    submatrix_blockAverageUnits Φ gB (β := fun v ↦ β v.1) hβ ψ,
    submatrix_blockLiftUnits Φ gB (β := fun v ↦ β v.1) hβ ψ, ← hP]
  exact one_kronecker_mul_mul_one_kronecker_eq_of_commute hS
    (kronecker_one_mul_blockLiftUnits_mul_mul_blockAverageUnits (β := β)
      (P₀ := blockMeanUnits (s := s) π ψL') (ψ ∘ Φ) (kronecker_one_mul_blockMeanUnits π ψL' S'))

/-- **Covariance of the symmetrized polymer propagators of FBM1's blocked operators at complex
connections** (FBM1 Proposition 6.1 for `S^{sy}`, any penalty coefficients `c`): for FBM1's
aligned windows (`L ℓ₁ ∣ s`, `L ℓ₁` and `s / (L ℓ₁)` odd, `s K = N`), `g = blockSymm s r t`,
`g_K = blockSymm 1 r t`, `Φ` the chamber lift of `g`, an even spin intertwiner `S S' = 1` of `r`
with `S' Γ S = Γ`, fine means with `(1 ⊗ S') P(Φ ·, Φ ·) (1 ⊗ S) = P'` and supports with
`X' (g_K k) = σ (X' k)`, the symmetrized propagator of `Z` at `e^{i q φ_g* A}` and `P'` is
`(1 ⊗ S') S^{sy}(σ Z)(Φ ·, Φ ·) (1 ⊗ S)` of `e^{i q A}` and `P`
(`blockedPropagatorC_pullback_blockSymm` is the right propagator at FBM1's coefficients). -/
theorem perturbedPolymerKernelSym_blockedChamberDiracC_pullback_blockSymm {N K L ℓ₁ J sc : ℕ}
    [NeZero N] [NeZero K] [NeZero L] [NeZero ℓ₁] (hNK : sc * K = N) (ha : Odd (L * ℓ₁))
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hN : chartWidth (L * ℓ₁) J ≤ N)
    (M q : ℝ) (Γ : Matrix s s ℂ) (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (hΓ : S' * Γ * S = Γ)
    {P₁ P_L P₁' P_L' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (h₁ : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
        P₁.submatrix
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) = P₁')
    (h₂ : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
        P_L.submatrix
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) = P_L')
    (c : Bool × Bool → ℂ) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (σ : κ' ≃ κ') (hX : ∀ k, X' (blockSymm 1 r t • k) = (X' k).image σ) (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) :
    perturbedPolymerKernelSym L ℓ₁ J sc
        (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k
          (expLinkC q (pullback ((blockSymm sc r t).toLatticeIsometry
              (ZMod.torusCast_single N)).toFun
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
            (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A)) Γ P₁' P_L' c)
        (blockedChamberDiracC γ w ρ (ZMod.torusCast N) M
          (expLinkC q (pullback ((blockSymm sc r t).toLatticeIsometry
              (ZMod.torusCast_single N)).toFun
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
            (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A))
          ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
            ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) P₁' P_L' c) X' Z =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
        (perturbedPolymerKernelSym L ℓ₁ J sc
          (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k (expLinkC q A) Γ P₁ P_L c)
          (blockedChamberDiracC γ w ρ (ZMod.torusCast N) M (expLinkC q A)
            ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
              ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) P₁ P_L c) X'
          (Z.image σ)).submatrix
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) := by
  have hS' : S' * S = 1 := mul_eq_one_comm.1 hS
  have hp := ZMod.torusCast_single (ι := Fin (n + 1)) N
  have hRr := signedPerm_toLatticeIsometry (blockSymm sc r t) hp
  have hφ : ∀ x v, MulAction.toPerm (blockSymm sc r t) (x + ZMod.torusCast N v) =
      MulAction.toPerm (blockSymm sc r t) x + ZMod.torusCast N (r • v) := fun x v ↦ by
    have h := ((blockSymm sc r t).toLatticeIsometry hp).toFun_add x v
    rw [hRr] at h
    exact h
  have hz : ∀ x i, bondPhaseC (ZMod.torusCast N) (expLinkC q A)
      (chamberMap (MulAction.toPerm (blockSymm sc r t)) r x) i =
      bondPhaseC (ZMod.torusCast N) (expLinkC q (pullback
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).toFun
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
          (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A)) x i := fun x i ↦ by
    have h := bondPhaseC_expLinkC_pullback ((blockSymm sc r t).toLatticeIsometry hp) q A x i
    rw [hRr] at h
    exact h
  have hSu :
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)) *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) := by
    rw [show ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr
        (Equiv.refl s) : _ → _) =
        Prod.map (chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) id from rfl,
      ← kroneckerMap_submatrix_submatrix, submatrix_one_equiv, submatrix_id_id,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hΓ]
  have hF := submatrix_prodCongr_blockedChamberDiracC_eq_mul_mul M hφ hz hS hB
    ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) P₁ P_L c
  rw [hSu, h₁, h₂] at hF
  have hR := fun k ↦ submatrix_prodCongr_chartBlockedChamberDiracC_expLinkC_pullback
      (J := J) hNK ha hdvd hodd M q r t hS hB k A Γ P₁ P_L c
  simp only [hΓ, h₁, h₂] at hR
  have key := submatrix_perturbedPolymerKernelSym_blockSymm_smul hNK ha hdvd hodd hN r t hS
    (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k (expLinkC q A) Γ P₁ P_L c)
    (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k
      (expLinkC q (pullback ((blockSymm sc r t).toLatticeIsometry
          (ZMod.torusCast_single N)).toFun
        ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
        ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
        (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A)) Γ P₁' P_L' c) _ _ X' σ hX hR hF Z
  rw [key]
  exact (one_kronecker_mul_one_kronecker_mul_mul_mul_one_kronecker hS' _).symm

/-- **Covariance of the symmetrized polymer propagators of FBM1's penalized operators**
(`penalizedOperatorC`, `chartPenalizedOperatorC`, any coefficients `c`): in the setting of
`perturbedPolymerKernelSym_blockedChamberDiracC_pullback_blockSymm`, for unit blocks moved by
`g_B` (`β₁ ∘ g = g_B ∘ β₁`) and coarse phases with `P_L(ψ_L') = P_L(ψ_L)(g_B ·, g_B ·)`, the
symmetrized propagator of `Z` at `e^{i q φ_g* A}`, the fine phases `ψ ∘ Φ` and `ψ_L'` is
`(1 ⊗ S') S^{sy}(σ Z)(Φ ·, Φ ·) (1 ⊗ S)` of `e^{i q A}`, `ψ`, `ψ_L`. -/
theorem perturbedPolymerKernelSym_penalizedOperatorC_pullback_blockSymm {N K L ℓ₁ J sc : ℕ}
    [NeZero N] [NeZero K] [NeZero L] [NeZero ℓ₁] (hNK : sc * K = N) (ha : Odd (L * ℓ₁))
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hN : chartWidth (L * ℓ₁) J ≤ N)
    {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
    (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M q : ℝ) (Γ : Matrix s s ℂ) (π : B₁ → Bc)
    (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (hΓ : S' * Γ * S = Γ) (gB : B₁ ≃ B₁)
    (hβ : ∀ x, β₁ (MulAction.toPerm (blockSymm sc r t) x) = gB (β₁ x))
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {ψL ψL' : B₁ → ℂˣ}
    (hP : blockMeanUnits (s := s) π ψL' = (blockMeanUnits (s := s) π ψL).submatrix
      (gB.prodCongr (Equiv.refl s)) (gB.prodCongr (Equiv.refl s)))
    (c : Bool × Bool → ℂ) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (σ : κ' ≃ κ') (hX : ∀ k, X' (blockSymm 1 r t • k) = (X' k).image σ) (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) :
    perturbedPolymerKernelSym L ℓ₁ J sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL'
          (expLinkC q (pullback ((blockSymm sc r t).toLatticeIsometry
              (ZMod.torusCast_single N)).toFun
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
            (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A))
          (ψ ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) c)
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL'
          (expLinkC q (pullback ((blockSymm sc r t).toLatticeIsometry
              (ZMod.torusCast_single N)).toFun
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
            (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A))
          (ψ ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) c) X' Z =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
        (perturbedPolymerKernelSym L ℓ₁ J sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL (expLinkC q A) ψ c)
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL (expLinkC q A) ψ c) X'
          (Z.image σ)).submatrix
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) := by
  have hS' : S' * S = 1 := mul_eq_one_comm.1 hS
  have hβ' : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      β₁ (chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r v).1 = gB (β₁ v.1) :=
    fun v ↦ hβ v.1
  exact perturbedPolymerKernelSym_blockedChamberDiracC_pullback_blockSymm γ w ρ hNK ha hdvd hodd hN
    M q Γ r t hS hB hΓ
    (one_kronecker_mul_blockLiftUnits_mul_blockAverageUnits_mul_one_kronecker _ gB hβ' ψ hS')
    (one_kronecker_mul_blockLiftUnits_mul_blockMeanUnits_mul_mul_one_kronecker _ gB hβ' ψ π hP hS')
    c X' σ hX Z A

/-- **Covariance of the polymer propagators of FBM1's blocked operators at complex connections**
(FBM1 Proposition 6.1 for the right propagators `S(Z)`, any penalty coefficients `c`): for FBM1's
aligned windows (`L ℓ₁ ∣ s`, `L ℓ₁` and `s / (L ℓ₁)` odd, `s K = N`), `g = blockSymm s r t`,
`g_K = blockSymm 1 r t`, `Φ` the chamber lift of `g`, an even spin intertwiner `S S' = 1` of `r`
with `S' Γ S = Γ`, fine means with `(1 ⊗ S') P(Φ ·, Φ ·) (1 ⊗ S) = P'` and supports with
`X' (g_K k) = σ (X' k)`, the propagator of `Z` at `e^{i q φ_g* A}` and `P'` is
`(1 ⊗ S') S(σ Z)(Φ ·, Φ ·) (1 ⊗ S)` of `e^{i q A}` and `P` (`blockedPropagatorC_pullback_blockSymm`
is the case of FBM1's coefficients `blockPenaltyCoeffs a b b_L y`). -/
theorem perturbedPolymerKernel_blockedChamberDiracC_pullback_blockSymm {N K L ℓ₁ J sc : ℕ}
    [NeZero N] [NeZero K] [NeZero L] [NeZero ℓ₁] (hNK : sc * K = N) (ha : Odd (L * ℓ₁))
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hN : chartWidth (L * ℓ₁) J ≤ N)
    (M q : ℝ) (Γ : Matrix s s ℂ) (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (hΓ : S' * Γ * S = Γ)
    {P₁ P_L P₁' P_L' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (h₁ : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
        P₁.submatrix
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) = P₁')
    (h₂ : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
        P_L.submatrix
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) = P_L')
    (c : Bool × Bool → ℂ) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (σ : κ' ≃ κ') (hX : ∀ k, X' (blockSymm 1 r t • k) = (X' k).image σ) (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) :
    perturbedPolymerKernel L ℓ₁ J sc
        (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k
          (expLinkC q (pullback ((blockSymm sc r t).toLatticeIsometry
              (ZMod.torusCast_single N)).toFun
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
            (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A)) Γ P₁' P_L' c)
        (blockedChamberDiracC γ w ρ (ZMod.torusCast N) M
          (expLinkC q (pullback ((blockSymm sc r t).toLatticeIsometry
              (ZMod.torusCast_single N)).toFun
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
            (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A))
          ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
            ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) P₁' P_L' c) X' Z =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
        (perturbedPolymerKernel L ℓ₁ J sc
          (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k (expLinkC q A) Γ P₁ P_L c)
          (blockedChamberDiracC γ w ρ (ZMod.torusCast N) M (expLinkC q A)
            ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
              ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) P₁ P_L c) X'
          (Z.image σ)).submatrix
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) := by
  have hS' : S' * S = 1 := mul_eq_one_comm.1 hS
  have hp := ZMod.torusCast_single (ι := Fin (n + 1)) N
  have hRr := signedPerm_toLatticeIsometry (blockSymm sc r t) hp
  have hφ : ∀ x v, MulAction.toPerm (blockSymm sc r t) (x + ZMod.torusCast N v) =
      MulAction.toPerm (blockSymm sc r t) x + ZMod.torusCast N (r • v) := fun x v ↦ by
    have h := ((blockSymm sc r t).toLatticeIsometry hp).toFun_add x v
    rw [hRr] at h
    exact h
  have hz : ∀ x i, bondPhaseC (ZMod.torusCast N) (expLinkC q A)
      (chamberMap (MulAction.toPerm (blockSymm sc r t)) r x) i =
      bondPhaseC (ZMod.torusCast N) (expLinkC q (pullback
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).toFun
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
          (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A)) x i := fun x i ↦ by
    have h := bondPhaseC_expLinkC_pullback ((blockSymm sc r t).toLatticeIsometry hp) q A x i
    rw [hRr] at h
    exact h
  have hSu :
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)) *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) := by
    rw [show ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr
        (Equiv.refl s) : _ → _) =
        Prod.map (chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) id from rfl,
      ← kroneckerMap_submatrix_submatrix, submatrix_one_equiv, submatrix_id_id,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hΓ]
  have hF := submatrix_prodCongr_blockedChamberDiracC_eq_mul_mul M hφ hz hS hB
    ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) P₁ P_L c
  rw [hSu, h₁, h₂] at hF
  have hR := fun k ↦ submatrix_prodCongr_chartBlockedChamberDiracC_expLinkC_pullback
      (J := J) hNK ha hdvd hodd M q r t hS hB k A Γ P₁ P_L c
  simp only [hΓ, h₁, h₂] at hR
  have key := submatrix_perturbedPolymerKernel_blockSymm_smul hNK ha hdvd hodd hN r t hS
    (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k (expLinkC q A) Γ P₁ P_L c)
    (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k
      (expLinkC q (pullback ((blockSymm sc r t).toLatticeIsometry
          (ZMod.torusCast_single N)).toFun
        ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
        ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
        (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A)) Γ P₁' P_L' c) _ _ X' σ hX hR hF Z
  rw [key]
  exact (one_kronecker_mul_one_kronecker_mul_mul_mul_one_kronecker hS' _).symm

/-- **Covariance of the polymer propagators of FBM1's penalized operators**
(`penalizedOperatorC`, `chartPenalizedOperatorC`, any coefficients `c`): in the setting of
`perturbedPolymerKernel_blockedChamberDiracC_pullback_blockSymm`, for unit blocks moved by
`g_B` (`β₁ ∘ g = g_B ∘ β₁`) and coarse phases with `P_L(ψ_L') = P_L(ψ_L)(g_B ·, g_B ·)`, the
right propagator of `Z` at `e^{i q φ_g* A}`, the fine phases `ψ ∘ Φ` and `ψ_L'` is
`(1 ⊗ S') S(σ Z)(Φ ·, Φ ·) (1 ⊗ S)` of `e^{i q A}`, `ψ`, `ψ_L`. -/
theorem perturbedPolymerKernel_penalizedOperatorC_pullback_blockSymm {N K L ℓ₁ J sc : ℕ}
    [NeZero N] [NeZero K] [NeZero L] [NeZero ℓ₁] (hNK : sc * K = N) (ha : Odd (L * ℓ₁))
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hN : chartWidth (L * ℓ₁) J ≤ N)
    {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
    (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M q : ℝ) (Γ : Matrix s s ℂ) (π : B₁ → Bc)
    (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (hΓ : S' * Γ * S = Γ) (gB : B₁ ≃ B₁)
    (hβ : ∀ x, β₁ (MulAction.toPerm (blockSymm sc r t) x) = gB (β₁ x))
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {ψL ψL' : B₁ → ℂˣ}
    (hP : blockMeanUnits (s := s) π ψL' = (blockMeanUnits (s := s) π ψL).submatrix
      (gB.prodCongr (Equiv.refl s)) (gB.prodCongr (Equiv.refl s)))
    (c : Bool × Bool → ℂ) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (σ : κ' ≃ κ') (hX : ∀ k, X' (blockSymm 1 r t • k) = (X' k).image σ) (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) :
    perturbedPolymerKernel L ℓ₁ J sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL'
          (expLinkC q (pullback ((blockSymm sc r t).toLatticeIsometry
              (ZMod.torusCast_single N)).toFun
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
            (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A))
          (ψ ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) c)
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL'
          (expLinkC q (pullback ((blockSymm sc r t).toLatticeIsometry
              (ZMod.torusCast_single N)).toFun
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
            (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A))
          (ψ ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) c) X' Z =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
        (perturbedPolymerKernel L ℓ₁ J sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL (expLinkC q A) ψ c)
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL (expLinkC q A) ψ c) X'
          (Z.image σ)).submatrix
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) := by
  have hS' : S' * S = 1 := mul_eq_one_comm.1 hS
  have hβ' : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      β₁ (chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r v).1 = gB (β₁ v.1) :=
    fun v ↦ hβ v.1
  exact perturbedPolymerKernel_blockedChamberDiracC_pullback_blockSymm γ w ρ hNK ha hdvd hodd hN
    M q Γ r t hS hB hΓ
    (one_kronecker_mul_blockLiftUnits_mul_blockAverageUnits_mul_one_kronecker _ gB hβ' ψ hS')
    (one_kronecker_mul_blockLiftUnits_mul_blockMeanUnits_mul_mul_one_kronecker _ gB hβ' ψ π hP hS')
    c X' σ hX Z A

/-- **Covariance of FBM1's local Dirac primitives** `M(Z) = a b² 𝒬 S_∞^{sy}(Z) 𝒬♯`
(`weakenedDiracPrimitive`, NLM1's `M_k(X, B)`) under the block symmetries: in the setting of
`perturbedPolymerKernelSym_penalizedOperatorC_pullback_blockSymm` (FBM1's chart side
`J = 3 (s / (L ℓ₁)) / 2`) with no condition on `Γ` (the family is chirality-blind,
`weakenedFamilies_spin_eq`),
`M(Z; e^{i q φ_g* A}, ψ ∘ Φ, ψ_L') = (1 ⊗ S') M(σ Z; e^{i q A}, ψ, ψ_L)(g_B ·, g_B ·) (1 ⊗ S)`
on the unit labels (`𝒬_{ψ ∘ Φ} = 𝒬_ψ(g_B ·, Φ ·)`, `𝒬♯_{ψ ∘ Φ} = 𝒬♯_ψ(Φ ·, g_B ·)`, and the block
maps commute with the spin matrices). -/
theorem weakenedDiracPrimitive_pullback_blockSymm {N K L ℓ₁ sc : ℕ} [NeZero N] [NeZero K]
    [NeZero L] [NeZero ℓ₁] (hNK : sc * K = N) (ha : Odd (L * ℓ₁)) (hdvd : L * ℓ₁ ∣ sc)
    (hodd : Odd (sc / (L * ℓ₁))) (hN : chartWidth (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) ≤ N)
    {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
    (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M q : ℝ) (Γ : Matrix s s ℂ) (π : B₁ → Bc) (a b : ℝ)
    (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (gB : B₁ ≃ B₁)
    (hβ : ∀ x, β₁ (MulAction.toPerm (blockSymm sc r t) x) = gB (β₁ x))
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {ψL ψL' : B₁ → ℂˣ}
    (hP : blockMeanUnits (s := s) π ψL' = (blockMeanUnits (s := s) π ψL).submatrix
      (gB.prodCongr (Equiv.refl s)) (gB.prodCongr (Equiv.refl s)))
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (σ : κ' ≃ κ') (hX : ∀ k, X' (blockSymm 1 r t • k) = (X' k).image σ) (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) :
    weakenedDiracPrimitive γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X' π ψL' a b
        (expLinkC q (pullback ((blockSymm sc r t).toLatticeIsometry
            (ZMod.torusCast_single N)).toFun
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
          (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A))
        (ψ ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) Z =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S') *
        (weakenedDiracPrimitive γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X' π ψL a b
          (expLinkC q A) ψ (Z.image σ)).submatrix (gB.prodCongr (Equiv.refl s))
          (gB.prodCongr (Equiv.refl s)) *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S) := by
  have h0 : S' * (0 : Matrix s s ℂ) * S = 0 := by rw [Matrix.mul_zero, Matrix.zero_mul]
  rw [(weakenedFamilies_spin_eq γ w ρ _ L ℓ₁ β₁ M sc Γ 0 X' π _ a b 0 _ _).1,
    (weakenedFamilies_spin_eq γ w ρ _ L ℓ₁ β₁ M sc Γ 0 X' π _ a b 0 _ _).1]
  have hβ' : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      β₁ (chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r v).1 = gB (β₁ v.1) :=
    fun v ↦ hβ v.1
  have key := perturbedPolymerKernelSym_penalizedOperatorC_pullback_blockSymm γ w ρ hNK ha hdvd
    hodd hN β₁ M q 0 π r t hS hB h0 gB hβ ψ hP (fun _ ↦ ((a * b : ℝ) : ℂ)) X' σ hX Z A
  have hQ := submatrix_blockAverageUnits (s := s)
    (chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) gB (β := fun v ↦ β₁ v.1) hβ' ψ
  have hQ' := submatrix_blockLiftUnits (s := s)
    (chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) gB (β := fun v ↦ β₁ v.1) hβ' ψ
  unfold weakenedDiracPrimitive
  rw [key, mul_mul_mul_mul_eq_of_mul_eq _
      (blockAverageUnits_mul_kronecker_one (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) S')
      (kronecker_one_mul_blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) S),
    ← hQ, ← hQ', submatrix_mul_equiv,
    submatrix_mul_equiv, submatrix_smul, Pi.smul_apply, Pi.smul_apply, Matrix.mul_smul,
    Matrix.smul_mul]

/-- **Covariance of FBM1's weakened mean field** `H(t) = a b S_∞(t) 𝒬♯` (`weakenedMeanField`,
NLM1's `H_k(s'', B)`) under the block symmetries: in the setting of
`weakenedDiracPrimitive_pullback_blockSymm`,
`H(t; e^{i q φ_g* A}, ψ ∘ Φ, ψ_L') = (1 ⊗ S') H(t ∘ σ⁻¹; e^{i q A}, ψ, ψ_L)(Φ ·, g_B ·) (1 ⊗ S)`:
the weakening parameters move with the polymer cubes (`weakenedSum_comp_image`). -/
theorem weakenedMeanField_pullback_blockSymm {N K L ℓ₁ sc : ℕ} [NeZero N] [NeZero K]
    [NeZero L] [NeZero ℓ₁] (hNK : sc * K = N) (ha : Odd (L * ℓ₁)) (hdvd : L * ℓ₁ ∣ sc)
    (hodd : Odd (sc / (L * ℓ₁))) (hN : chartWidth (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) ≤ N)
    {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
    (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M q : ℝ) (Γ : Matrix s s ℂ) (π : B₁ → Bc) (a b : ℝ)
    (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (gB : B₁ ≃ B₁)
    (hβ : ∀ x, β₁ (MulAction.toPerm (blockSymm sc r t) x) = gB (β₁ x))
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {ψL ψL' : B₁ → ℂˣ}
    (hP : blockMeanUnits (s := s) π ψL' = (blockMeanUnits (s := s) π ψL).submatrix
      (gB.prodCongr (Equiv.refl s)) (gB.prodCongr (Equiv.refl s)))
    {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (σ : κ' ≃ κ') (hX : ∀ k, X' (blockSymm 1 r t • k) = (X' k).image σ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (s'' : κ' → ℂ) :
    weakenedMeanField γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X' π ψL' a b
        (expLinkC q (pullback ((blockSymm sc r t).toLatticeIsometry
            (ZMod.torusCast_single N)).toFun
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
          (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A))
        (ψ ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) s'' =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
        (weakenedMeanField γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X' π ψL a b
          (expLinkC q A) ψ (s'' ∘ σ.symm)).submatrix
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
          (gB.prodCongr (Equiv.refl s)) *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S) := by
  have h0 : S' * (0 : Matrix s s ℂ) * S = 0 := by rw [Matrix.mul_zero, Matrix.zero_mul]
  rw [(weakenedFamilies_spin_eq γ w ρ _ L ℓ₁ β₁ M sc Γ 0 X' π _ a b 0 _ _).2.1,
    (weakenedFamilies_spin_eq γ w ρ _ L ℓ₁ β₁ M sc Γ 0 X' π _ a b 0 _ _).2.1]
  have hβ' : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      β₁ (chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r v).1 = gB (β₁ v.1) :=
    fun v ↦ hβ v.1
  have hQ' := submatrix_blockLiftUnits (s := s)
    (chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) gB (β := fun v ↦ β₁ v.1) hβ' ψ
  have key := fun Z ↦ perturbedPolymerKernel_penalizedOperatorC_pullback_blockSymm γ w ρ hNK ha
    hdvd hodd hN β₁ M q 0 π r t hS hB h0 gB hβ ψ hP (fun _ ↦ ((a * b : ℝ) : ℂ)) X' σ hX Z A
  unfold weakenedMeanField
  rw [weakenedSum_eq_mul_mul_of_eq key, ← submatrix_weakenedSum, weakenedSum_comp_image,
    Matrix.mul_assoc _ ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S),
    kronecker_one_mul_blockLiftUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (ψ ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) S,
    ← hQ', ← Matrix.mul_assoc,
    Matrix.mul_assoc ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S'),
    submatrix_mul_equiv, submatrix_smul, Pi.smul_apply, Pi.smul_apply, Matrix.mul_smul,
    Matrix.smul_mul]

/-- **FBM1's coarse penalty inverse under a block relabelling and a spin intertwiner**: for
`S S' = 1` with `S' Γ S = Γ` and a relabelling `g_B` of the unit blocks moving the coarse means,
`P_L(ψ_L') = P_L(ψ_L)(g_B ·, g_B ·)`,
`𝓑(1 ⊗ Γ, P_L(ψ_L')) = (1 ⊗ S') 𝓑(1 ⊗ Γ, P_L(ψ_L))(g_B ·, g_B ·) (1 ⊗ S)`
(`submatrix_coarsePenaltyInverse` at an equivalence, `coarsePenaltyInverse_conj_of_mul_eq_one`;
the coarse means commute with the spin matrices, `kronecker_one_mul_blockMeanUnits`). -/
theorem coarsePenaltyInverse_blockMeanUnits_submatrix {B₁ Bc : Type*} [Fintype B₁]
    [DecidableEq B₁] [DecidableEq Bc] (Γ : Matrix s s ℂ) (π : B₁ → Bc) {S S' : Matrix s s ℂ}
    (hS : S * S' = 1) (hΓ : S' * Γ * S = Γ) (gB : B₁ ≃ B₁) {ψL ψL' : B₁ → ℂˣ}
    (hP : blockMeanUnits (s := s) π ψL' = (blockMeanUnits (s := s) π ψL).submatrix
      (gB.prodCongr (Equiv.refl s)) (gB.prodCongr (Equiv.refl s))) (b c y : ℝ) :
    coarsePenaltyInverse ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL') b c y =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S') *
        (coarsePenaltyInverse ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c
          y).submatrix (gB.prodCongr (Equiv.refl s)) (gB.prodCongr (Equiv.refl s)) *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S) := by
  have hS' : S' * S = 1 := mul_eq_one_comm.1 hS
  have hU : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S') * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hS', one_kronecker_one]
  have hU' : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S) * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one]
  have hG : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S') * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) *
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S) = (1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hΓ]
  have hGe : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ).submatrix (gB.prodCongr (Equiv.refl s))
      (gB.prodCongr (Equiv.refl s)) = (1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ := by
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
      kroneckerMap_apply, Matrix.one_apply, gB.injective.eq_iff]
  have hPc := one_kronecker_mul_mul_one_kronecker_eq_of_commute hS'
    (kronecker_one_mul_blockMeanUnits π ψL' S')
  rw [submatrix_coarsePenaltyInverse (gB.prodCongr (Equiv.refl s)).injective
      (fun _ j _ ↦ (gB.prodCongr (Equiv.refl s)).surjective j) b c y, hGe, ← hP,
    ← coarsePenaltyInverse_conj_of_mul_eq_one hU hU', hG, hPc]

omit [DecidableEq s] [Fintype s] in
/-- **The algebra of FBM1's weakened coarse covariance `𝓑 + 𝓑 𝒬 W (x • 𝒬♯) 𝓑` under a
relabelling and a conjugation**: if `𝓑' = U' 𝓑(e ·, e ·) U`, `𝒬' = 𝒬(e ·, e' ·)`,
`𝒬♯' = 𝒬♯(e' ·, e ·)`, `W' = V' W(e' ·, e' ·) V`, `𝒬' V' = U' 𝒬'`, `V 𝒬♯' = 𝒬♯' U` and
`U U' = 1`, then `𝓑' + 𝓑' 𝒬' W' (x • 𝒬♯') 𝓑' = U' (𝓑 + 𝓑 𝒬 W (x • 𝒬♯) 𝓑)(e ·, e ·) U`. -/
theorem add_mul_mul_mul_smul_mul_eq_submatrix {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J]
    {𝓑 𝓑' U U' : Matrix I I ℂ} {Q Q' : Matrix I J ℂ} {W W' V V' : Matrix J J ℂ}
    {Q₂ Q₂' : Matrix J I ℂ} (e : I ≃ I) (e' : J ≃ J) (x : ℂ)
    (h𝓑 : 𝓑' = U' * 𝓑.submatrix e e * U) (hQ : Q' = Q.submatrix e e')
    (hQ₂ : Q₂' = Q₂.submatrix e' e) (hW : W' = V' * W.submatrix e' e' * V)
    (hQV : Q' * V' = U' * Q') (hVQ : V * Q₂' = Q₂' * U) (hU : U * U' = 1) :
    𝓑' + 𝓑' * Q' * W' * (x • Q₂') * 𝓑' =
      U' * (𝓑 + 𝓑 * Q * W * (x • Q₂) * 𝓑).submatrix e e * U := by
  subst h𝓑 hQ hQ₂ hW
  have h1 : ∀ R : Matrix J I ℂ, U * (Q.submatrix e e' * (V' * R)) = Q.submatrix e e' * R :=
    fun R ↦ by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc U, hQV,
      ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have h2 : ∀ R : Matrix I I ℂ, V * (x • Q₂.submatrix e' e * (U' * R)) =
      x • Q₂.submatrix e' e * R := fun R ↦ by
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [← Matrix.mul_assoc V, hVQ, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul]
  have hsub : (𝓑 * Q * W * (x • Q₂) * 𝓑).submatrix e e = 𝓑.submatrix e e * Q.submatrix e e' *
      W.submatrix e' e' * (x • Q₂.submatrix e' e) * 𝓑.submatrix e e := by
    rw [submatrix_mul_equiv _ _ _ e _, submatrix_mul_equiv _ _ _ e' _,
      show x • Q₂.submatrix e' e = (x • Q₂).submatrix e' e from rfl,
      submatrix_mul_equiv _ _ _ e' _, submatrix_mul_equiv _ _ _ e _]
  rw [show ∀ A B : Matrix I I ℂ, (A + B).submatrix e e = A.submatrix e e + B.submatrix e e from
      fun _ _ ↦ rfl, hsub, Matrix.mul_add, Matrix.add_mul]
  congr 1
  simp only [Matrix.mul_assoc, h1, h2]

/-- **Covariance of FBM1's weakened coarse covariance**
`Γ(t) = 𝓑 + a b² 𝓑 𝒬 S_0^{sy}(t) 𝒬♯ 𝓑` (`weakenedCovariance`, NLM1's `Γ_k(s'', B)`) under the
block symmetries: in the setting of `weakenedDiracPrimitive_pullback_blockSymm` (any coarse
penalty `b_L = c`),
`Γ(t; e^{i q φ_g* A}, ψ ∘ Φ, ψ_L') = (1 ⊗ S') Γ(t ∘ σ⁻¹; e^{i q A}, ψ, ψ_L)(g_B ·, g_B ·) (1 ⊗ S)`:
the coarse penalty inverse moves with the coarse means
(`coarsePenaltyInverse_blockMeanUnits_submatrix`), the symmetrized propagators at FBM1's
coefficients `blockPenaltyCoeffs a b c 0` with the fine sites
(`perturbedPolymerKernelSym_penalizedOperatorC_pullback_blockSymm`) and the weakening
parameters with the polymer cubes (`weakenedSum_comp_image`). -/
theorem weakenedCovariance_pullback_blockSymm {N K L ℓ₁ sc : ℕ} [NeZero N] [NeZero K]
    [NeZero L] [NeZero ℓ₁] (hNK : sc * K = N) (ha : Odd (L * ℓ₁)) (hdvd : L * ℓ₁ ∣ sc)
    (hodd : Odd (sc / (L * ℓ₁))) (hN : chartWidth (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) ≤ N)
    {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
    (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M q : ℝ) (Γ : Matrix s s ℂ) (π : B₁ → Bc) (a b c : ℝ)
    (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (gB : B₁ ≃ B₁)
    (hβ : ∀ x, β₁ (MulAction.toPerm (blockSymm sc r t) x) = gB (β₁ x))
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {ψL ψL' : B₁ → ℂˣ}
    (hP : blockMeanUnits (s := s) π ψL' = (blockMeanUnits (s := s) π ψL).submatrix
      (gB.prodCongr (Equiv.refl s)) (gB.prodCongr (Equiv.refl s)))
    {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (σ : κ' ≃ κ') (hX : ∀ k, X' (blockSymm 1 r t • k) = (X' k).image σ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (s'' : κ' → ℂ) :
    weakenedCovariance γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X' π ψL' a b c
        (expLinkC q (pullback ((blockSymm sc r t).toLatticeIsometry
            (ZMod.torusCast_single N)).toFun
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
          (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A))
        (ψ ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) s'' =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S') *
        (weakenedCovariance γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X' π ψL a b c
          (expLinkC q A) ψ (s'' ∘ σ.symm)).submatrix (gB.prodCongr (Equiv.refl s))
          (gB.prodCongr (Equiv.refl s)) *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S) := by
  have h0 : S' * (0 : Matrix s s ℂ) * S = 0 := by rw [Matrix.mul_zero, Matrix.zero_mul]
  rw [(weakenedFamilies_spin_eq γ w ρ _ L ℓ₁ β₁ M sc Γ 0 X' π _ a b c _ _).2.2,
    (weakenedFamilies_spin_eq γ w ρ _ L ℓ₁ β₁ M sc Γ 0 X' π _ a b c _ _).2.2]
  have hβ' : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      β₁ (chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r v).1 = gB (β₁ v.1) :=
    fun v ↦ hβ v.1
  have hQ := submatrix_blockAverageUnits (s := s)
    (chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) gB (β := fun v ↦ β₁ v.1) hβ' ψ
  have hQ' := submatrix_blockLiftUnits (s := s)
    (chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) gB (β := fun v ↦ β₁ v.1) hβ' ψ
  have key := fun Z ↦ perturbedPolymerKernelSym_penalizedOperatorC_pullback_blockSymm γ w ρ hNK
    ha hdvd hodd hN β₁ M q 0 π r t hS hB h0 gB hβ ψ hP (blockPenaltyCoeffs a b c 0) X' σ hX Z A
  have hW := (weakenedSum_eq_mul_mul_of_eq key s'').trans (by
    rw [← submatrix_weakenedSum, weakenedSum_comp_image])
  have hU : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S) * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one]
  unfold weakenedCovariance
  exact add_mul_mul_mul_smul_mul_eq_submatrix _ _ _
    (coarsePenaltyInverse_blockMeanUnits_submatrix 0 π hS h0 gB hP b c 0) hQ.symm hQ'.symm hW
    (blockAverageUnits_mul_kronecker_one (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (ψ ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) S')
    (kronecker_one_mul_blockLiftUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (ψ ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) S) hU

end Primitive

/-! ### At the chamber data of the step

The instances of `weakenedDiracPrimitive_pullback_blockSymm`, `weakenedMeanField_pullback_blockSymm`
at NLM1's data (QED3.tex 31a47c5 l.7618–7657, the source frame of the chain): cubes of side
`L^k M`, `M = L^{i+1}`, the unit blocks `torusBlockIndex (L^k)`, the coarse blocks of side `L`, the
fine phases `e^{i q τ_k B}` and the coarse transports `e^{i q τ(z', z) B}`, for a symmetry
`g = blockSymm (L^k M) r t` of the cubes. One affine map acts at the three block scales
(`blockSymm_pow_mul_pow_succ_eq`, `blockSymm_pow_succ_eq_pow`): on the unit blocks as
`g_B = blockSymm L r t''` (`t'' = L^i t + c - r c`), which is also the motion of the coarse
means (`blockMeanUnits_coarseTransportMap_pullback_blockSymm`); the fine phases move with the
chamber lift of `g` (`expPhaseC_nestedPhaseMap_pullback_blockSymm`). -/

section ChamberData

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **A symmetry of the `L^k M`-cubes at the scale `L^{k+1}`** (`M = L^{i+1}`, odd `L`):
`blockSymm (L^k M) r t = blockSymm (L^{k+1}) r (L^i t + c - r c)`, `c = ⌊L^i / 2⌋`
(`blockSymm_mul_eq`). -/
theorem blockSymm_pow_mul_pow_succ_eq {ι : Type*} {L : ℕ} (hL : Odd L) (k i : ℕ)
    (r : SignedPerm ι) (t : ι → ℤ) :
    blockSymm (L ^ k * L ^ (i + 1)) r t = blockSymm (L ^ (k + 1)) r
      (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) :
      ℤ))) := by
  rw [show L ^ k * L ^ (i + 1) = L ^ i * L ^ (k + 1) by ring]
  exact blockSymm_mul_eq hL.pow hL.pow r t

/-- **A symmetry of the blocks of side `L^{k+1}` at the scale `L^k`** (odd `L`):
`blockSymm (L^{k+1}) r t = blockSymm (L^k) r (L t + c - r c)`, `c = ⌊L / 2⌋`. -/
theorem blockSymm_pow_succ_eq_pow {ι : Type*} {L : ℕ} (hL : Odd L) (k : ℕ) (r : SignedPerm ι)
    (t : ι → ℤ) :
    blockSymm (L ^ (k + 1)) r t = blockSymm (L ^ k) r
      ((L : ℤ) • t + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L / 2 : ℕ) : ℤ))) := by
  rw [pow_succ']
  exact blockSymm_mul_eq hL.pow hL r t

/-- **The chart side conditions of the step** at `ℓ₁ = L^k`, `sc = L^k M`, `M = L^{i+1}`,
`ℓ = L M K'`, `K' ≥ 13`: `L ℓ₁ ∣ sc`, `sc / (L ℓ₁) = L^i` is odd, and FBM1's chart of half-width
`3 (sc / (L ℓ₁)) / 2` fits in the torus. -/
theorem chamberChart_conditions {L : ℕ} (hL : Odd L) (k i : ℕ) {K' : ℕ} (hK' : 13 ≤ K') :
    L * L ^ k ∣ L ^ k * L ^ (i + 1) ∧ Odd (L ^ k * L ^ (i + 1) / (L * L ^ k)) ∧
      chartWidth (L * L ^ k) (3 * (L ^ k * L ^ (i + 1) / (L * L ^ k)) / 2) ≤
        L ^ k * (L * (L ^ (i + 1) * K')) := by
  have hL0 : 0 < L := hL.pos
  have hdiv : L ^ k * L ^ (i + 1) / (L * L ^ k) = L ^ i := by
    rw [show L ^ k * L ^ (i + 1) = L * L ^ k * L ^ i by ring,
      Nat.mul_div_cancel_left _ (Nat.mul_pos hL0 (Nat.pow_pos hL0))]
  refine ⟨⟨L ^ i, by ring⟩, hdiv ▸ hL.pow, ?_⟩
  rw [hdiv, chartWidth]
  have hd : 1 ≤ L ^ i := Nat.one_le_pow _ _ hL0
  have hLK : 13 ≤ L * K' := le_trans hK' (Nat.le_mul_of_pos_left _ hL0)
  have h13 : 13 * L ^ i ≤ L ^ i * (L * K') := by
    rw [mul_comm (L ^ i)]
    exact Nat.mul_le_mul_right _ hLK
  have h1 : 2 * (3 * L ^ i / 2) + 1 ≤ L ^ i * (L * K') := by
    generalize L ^ i * (L * K') = P at h13 ⊢
    generalize L ^ i = d at hd h13 ⊢
    omega
  calc L * L ^ k * (2 * (3 * L ^ i / 2) + 1) ≤ L * L ^ k * (L ^ i * (L * K')) :=
        Nat.mul_le_mul_left _ h1
    _ = L ^ k * (L * (L ^ (i + 1) * K')) := by ring

/-- **The unit blocks under a symmetry of the cubes** (odd `L`, `M = L^{i+1}`): the block of side
`L^k` of `g x`, `g = blockSymm (L^k M) r t`, is `blockSymm L r t''` of the block of `x`,
`t'' = L^i t + c - r c` (`cubeIndex_blockSymm_smul`, `blockSymm_one_fineTranslation`). -/
theorem torusBlockIndex_blockSymm_pow_mul_pow_succ {L k i N' : ℕ} [NeZero L] [NeZero N']
    (hL : Odd L) (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ)
    (x : Fin (n + 1) → ZMod (L ^ k * N')) :
    torusBlockIndex (L ^ k) N' (MulAction.toPerm (blockSymm (L ^ k * L ^ (i + 1)) r t) x) =
      MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r •
      (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)))) (torusBlockIndex (L ^ k) N' x) := by
  rw [MulAction.toPerm_apply, MulAction.toPerm_apply, blockSymm_pow_mul_pow_succ_eq hL,
    blockSymm_pow_succ_eq_pow hL, ← blockSymm_one_fineTranslation L r]
  exact cubeIndex_blockSymm_smul hL.pow rfl r _ x

/-- **NLM1's `M_k(X, B)` under the lattice symmetries, at the chamber data** (reduction of the
lattice line of the row covariances of eq:rgnl-lattice-symmetry, QED3.tex 31a47c5 l.12249–12260,
to the spin intertwiner; NOT the source statement: at the seam-shifted connection `B + A_χ` of
the antiperiodic fermions it composes with the `±1` twist
`weakenedDiracPrimitive_chamber_add_pullback_seam`, and the first families are owed, Divergences
NLM1-8.1-M′ (d4)): for odd `L`,
`M = L^{i+1}`, `K' ≥ 13`, a symmetry `g = blockSymm (L^k M) r t` of the cubes, an even spin
intertwiner `S S' = 1` of `r` (no condition on `Γ`) and a relabelling `σ` of the polymer cubes along
`blockSymm 1 r t`, at the fine phases `e^{i q τ_k B}` and the coarse transports
`e^{i q τ(z', z) B}`:
`M(Z; φ_g* B) = (1 ⊗ S') M(σ Z; B)(g_B ·, g_B ·) (1 ⊗ S)`, `g_B = blockSymm L r t''`. -/
theorem weakenedDiracPrimitive_chamber_pullback_blockSymm
    {L k i K' : ℕ} [NeZero L] [NeZero K'] (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ)
    (Γ : Matrix s s ℂ) (a b : ℝ) (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod (L * K')) → Finset κ')
    (σ : κ' ≃ κ') (hX : ∀ c, X' (blockSymm 1 r t • c) = (X' c).image σ) (Z : Finset κ')
    (B : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin (n + 1)) 1 → ℂ) :
    weakenedDiracPrimitive γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (L ^ k)
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m (L ^ k * L ^ (i + 1)) Γ X'
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L
        * (L ^ (i + 1) * K')))
          (pullback ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).toFun
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B)) a b
        (expLinkC q (pullback ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).toFun
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
        ZMod.torusLift)
          (pullback ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).toFun
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B)) Z =
      ((1 : Matrix (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K')))
          (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K'))) ℂ) ⊗ₖ S') *
        (weakenedDiracPrimitive γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (L ^ k)
          (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m (L ^ k * L ^ (i + 1)) Γ X'
          (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L
          ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K'))) B) a b
          (expLinkC q B) (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) *
          K')))) L k ZMod.torusLift) B) (Z.image σ)).submatrix
          ((MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))
          - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))).prodCongr (Equiv.refl s))
          ((MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))
          - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))).prodCongr (Equiv.refl s)) *
        ((1 : Matrix (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K')))
          (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K'))) ℂ) ⊗ₖ S) := by
  obtain ⟨hdvd, hodd, hN⟩ := chamberChart_conditions hL k i hK'
  have hψ : expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
  ZMod.torusLift)
      (pullback ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).toFun
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B) =
      expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
      ZMod.torusLift) B ∘
        chamberEquiv (MulAction.toPerm (blockSymm (L ^ k * L ^ (i + 1)) r t)) r := by
    rw [blockSymm_pow_mul_pow_succ_eq hL, blockSymm_pow_succ_eq_pow hL]
    exact expPhaseC_nestedPhaseMap_pullback_blockSymm hL q r _ B
  have hP := blockMeanUnits_coarseTransportMap_pullback_blockSymm (s := s) (N' := L ^ (i + 1) * K')
    hL k q r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 :
    ℕ) : ℤ))) B
  rw [← blockSymm_pow_mul_pow_succ_eq hL] at hP
  rw [hψ]
  exact weakenedDiracPrimitive_pullback_blockSymm γ w ρ (by ring) (hL.mul hL.pow) hdvd hodd hN
    (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m q Γ (torusBlockIndex L (L ^ (i + 1) * K'))
    a b r t hS hB _ (torusBlockIndex_blockSymm_pow_mul_pow_succ hL r t) _ hP X' σ hX Z B

/-- **NLM1's `H_k(s'', B)` under the lattice symmetries, at the chamber data** (reduction, NOT the
source statement, as `weakenedDiracPrimitive_chamber_pullback_blockSymm`):
`H(t; φ_g* B) = (1 ⊗ S') H(t ∘ σ⁻¹; B)(Φ ·, g_B ·) (1 ⊗ S)`, `Φ` the chamber lift of
`g = blockSymm (L^k M) r t`, `g_B = blockSymm L r t''`. -/
theorem weakenedMeanField_chamber_pullback_blockSymm
    {L k i K' : ℕ} [NeZero L] [NeZero K'] (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ)
    (Γ : Matrix s s ℂ) (a b : ℝ) (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod (L * K')) → Finset κ')
    (σ : κ' ≃ κ') (hX : ∀ c, X' (blockSymm 1 r t • c) = (X' c).image σ) (s'' : κ' → ℂ)
    (B : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin (n + 1)) 1 → ℂ) :
    weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (L ^ k)
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m (L ^ k * L ^ (i + 1)) Γ X'
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L
        * (L ^ (i + 1) * K')))
          (pullback ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).toFun
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B)) a b
        (expLinkC q (pullback ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).toFun
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
        ZMod.torusLift)
          (pullback ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).toFun
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B)) s'' =
      ((1 : Matrix ((Fin (n + 1) → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) × SignedPerm (Fin (n +
      1)))
          ((Fin (n + 1) → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
          S') *
        (weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (L ^ k)
          (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m (L ^ k * L ^ (i + 1)) Γ X'
          (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L
          ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K'))) B) a b
          (expLinkC q B) (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) *
          K')))) L k ZMod.torusLift) B) (s'' ∘ σ.symm)).submatrix
          ((chamberEquiv (MulAction.toPerm (blockSymm (L ^ k * L ^ (i + 1)) r t)) r).prodCongr
            (Equiv.refl s))
          ((MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))
          - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))).prodCongr (Equiv.refl s)) *
        ((1 : Matrix (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K')))
          (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K'))) ℂ) ⊗ₖ S) := by
  obtain ⟨hdvd, hodd, hN⟩ := chamberChart_conditions hL k i hK'
  have hψ : expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
  ZMod.torusLift)
      (pullback ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).toFun
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B) =
      expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
      ZMod.torusLift) B ∘
        chamberEquiv (MulAction.toPerm (blockSymm (L ^ k * L ^ (i + 1)) r t)) r := by
    rw [blockSymm_pow_mul_pow_succ_eq hL, blockSymm_pow_succ_eq_pow hL]
    exact expPhaseC_nestedPhaseMap_pullback_blockSymm hL q r _ B
  have hP := blockMeanUnits_coarseTransportMap_pullback_blockSymm (s := s) (N' := L ^ (i + 1) * K')
    hL k q r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 :
    ℕ) : ℤ))) B
  rw [← blockSymm_pow_mul_pow_succ_eq hL] at hP
  rw [hψ]
  exact weakenedMeanField_pullback_blockSymm γ w ρ (by ring) (hL.mul hL.pow) hdvd hodd hN
    (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m q Γ (torusBlockIndex L (L ^ (i + 1) * K'))
    a b r t hS hB _ (torusBlockIndex_blockSymm_pow_mul_pow_succ hL r t) _ hP X' σ hX B s''

/-- **NLM1's `Γ_k(s'', B)` under the lattice symmetries, at the chamber data** (reduction, NOT the
source statement, as `weakenedDiracPrimitive_chamber_pullback_blockSymm`; at the seam-shifted
connection `B + A_χ` it composes with the `±1` twist
`weakenedCovariance_chamber_add_pullback_seam`):
`Γ(t; φ_g* B) = (1 ⊗ S') Γ(t ∘ σ⁻¹; B)(g_B ·, g_B ·) (1 ⊗ S)`, `g = blockSymm (L^k M) r t`,
`g_B = blockSymm L r t''`, any coarse penalty `b_L = c` (FBM1's `𝓑_{k,0}` of the coarse means
`e^{i q τ(z', z) B}`). -/
theorem weakenedCovariance_chamber_pullback_blockSymm
    {L k i K' : ℕ} [NeZero L] [NeZero K'] (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ)
    (Γ : Matrix s s ℂ) (a b c : ℝ) (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod (L * K')) → Finset κ')
    (σ : κ' ≃ κ') (hX : ∀ c, X' (blockSymm 1 r t • c) = (X' c).image σ) (s'' : κ' → ℂ)
    (B : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin (n + 1)) 1 → ℂ) :
    weakenedCovariance γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (L ^ k)
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m (L ^ k * L ^ (i + 1)) Γ X'
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L
        * (L ^ (i + 1) * K')))
          (pullback ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).toFun
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B)) a b c
        (expLinkC q (pullback ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).toFun
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
        ZMod.torusLift)
          (pullback ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).toFun
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B)) s'' =
      ((1 : Matrix (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K')))
          (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K'))) ℂ) ⊗ₖ S') *
        (weakenedCovariance γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (L ^ k)
          (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m (L ^ k * L ^ (i + 1)) Γ X'
          (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L
          ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K'))) B) a b c
          (expLinkC q B) (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) *
          K')))) L k ZMod.torusLift) B) (s'' ∘ σ.symm)).submatrix
          ((MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))
          - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))).prodCongr (Equiv.refl s))
          ((MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))
          - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))).prodCongr (Equiv.refl s)) *
        ((1 : Matrix (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K')))
          (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K'))) ℂ) ⊗ₖ S) := by
  obtain ⟨hdvd, hodd, hN⟩ := chamberChart_conditions hL k i hK'
  have hψ : expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
  ZMod.torusLift)
      (pullback ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).toFun
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs
          ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
            (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B) =
      expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
      ZMod.torusLift) B ∘
        chamberEquiv (MulAction.toPerm (blockSymm (L ^ k * L ^ (i + 1)) r t)) r := by
    rw [blockSymm_pow_mul_pow_succ_eq hL, blockSymm_pow_succ_eq_pow hL]
    exact expPhaseC_nestedPhaseMap_pullback_blockSymm hL q r _ B
  have hP := blockMeanUnits_coarseTransportMap_pullback_blockSymm (s := s) (N' := L ^ (i + 1) * K')
    hL k q r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 :
    ℕ) : ℤ))) B
  rw [← blockSymm_pow_mul_pow_succ_eq hL] at hP
  rw [hψ]
  exact weakenedCovariance_pullback_blockSymm γ w ρ (by ring) (hL.mul hL.pow) hdvd hodd hN
    (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m q Γ (torusBlockIndex L (L ^ (i + 1) * K'))
    a b c r t hS hB _ (torusBlockIndex_blockSymm_pow_mul_pow_succ hL r t) _ hP X' σ hX B s''

/-- **The antiperiodic signs are unimodular**: `‖ε_g(x)‖ = 1` (`ε_g² = 1`). -/
theorem _root_.AbelianGauge.OddCover.norm_latticeSymmetrySign {ι : Type*} [Fintype ι] (N : ℕ)
    (g : AffineSignedPerm ι) (x : ι → ZMod N) : ‖latticeSymmetrySign N g x‖ = 1 := by
  have h := congrArg norm (latticeSymmetrySign_mul_self N g x)
  rw [norm_mul, norm_one] at h
  exact (mul_self_eq_one_iff.1 h).resolve_right
    (ne_of_gt (neg_one_lt_zero.trans_le (norm_nonneg _)))

/-- **The antiperiodic signs of a lattice symmetry as a real gauge**: `ε_g` (`latticeSymmetrySign`,
values `±1`) as a field `(ℤ/N)^ι → Circle`, the gauge of `weakenedDiracPrimitive_gauge`. -/
def _root_.AbelianGauge.OddCover.latticeSymmetryGauge {ι : Type*} [Fintype ι] (N : ℕ)
    (g : AffineSignedPerm ι) (x : ι → ZMod N) : Circle :=
  ⟨latticeSymmetrySign N g x, mem_sphere_zero_iff_norm.2 (norm_latticeSymmetrySign N g x)⟩

@[simp]
theorem _root_.AbelianGauge.OddCover.coe_latticeSymmetryGauge {ι : Type*} [Fintype ι] (N : ℕ)
    (g : AffineSignedPerm ι) (x : ι → ZMod N) :
    (latticeSymmetryGauge N g x : ℂ) = latticeSymmetrySign N g x :=
  rfl

/-- The gauge `ε_g` is its own inverse. -/
theorem _root_.AbelianGauge.OddCover.inv_latticeSymmetryGauge {ι : Type*} [Fintype ι] (N : ℕ)
    (g : AffineSignedPerm ι) (x : ι → ZMod N) :
    (latticeSymmetryGauge N g x)⁻¹ = latticeSymmetryGauge N g x :=
  Circle.coe_injective (by
    rw [Circle.coe_inv, coe_latticeSymmetryGauge,
      inv_eq_of_mul_eq_one_right (latticeSymmetrySign_mul_self N g x)])

/-- **The pulled-back seam is the seam gauged by `ε_g`** (the antiperiodic character,
`e^{i q α {ν}} = -1`; `expLinkC_pullback_seam_linkEquiv`):
`e^{i q (B + φ_g* A_χ)} = e^{i q (B + A_χ)} · dε_g` for every lattice symmetry `g`. -/
theorem expLinkC_add_pullback_seam {K : ℕ} [NeZero K] (g : AffineSignedPerm (Fin (n + 1)))
    {q : ℝ} {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    (B : CubicalCell (Fin (n + 1) → ZMod K) (Fin (n + 1)) 1 → ℂ) :
    expLinkC q (B + pullback (g.toLatticeIsometry (ZMod.torusCast_single (K))).toFun
        (g.toLatticeIsometry (ZMod.torusCast_single (K))).dirs
        (g.toLatticeIsometry (ZMod.torusCast_single (K))).sign
        (fun μ ↦ ZMod.torusCast (K) (Pi.single μ 1)) 1
        (fun b ↦ ((seam (n := fun _ ↦ K) α b : ℝ) : ℂ))) =
      expLinkC q (B + (fun b ↦ ((seam (n := fun _ ↦ K) α b : ℝ) : ℂ))) *
        fun l ↦ (gaugeLinkField (ZMod.torusCast K) (latticeSymmetryGauge K g) l : ℂ) := by
  funext l
  obtain ⟨⟨y, ν⟩, rfl⟩ := linkEquiv.surjective l
  have h := expLinkC_pullback_seam_linkEquiv g hχ y ν
  rw [Pi.mul_apply, gaugeLinkField_linkEquiv, Circle.coe_mul, inv_latticeSymmetryGauge,
    coe_latticeSymmetryGauge, coe_latticeSymmetryGauge, ZMod.torusCast_single]
  simp only [expLinkC, Pi.add_apply, mul_add, Complex.exp_add] at h ⊢
  rw [h]
  ring

/-- **The gauge `ε_g` of `g = blockSymm (L^{k+1}) r t` is constant on the blocks of side
`L^{k+1}`** (odd `L`; `latticeSymmetrySign_blockSymm` at the sides `L^k` and `L`): it is the sign
`ε_{g_c}` of the block, `g_c = blockSymm 1 r t`. -/
theorem toUnits_latticeSymmetryGauge_blockSymm_pow_succ {L k N' : ℕ} [NeZero L] [NeZero N']
    (hL : Odd L) (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ) (x : (Fin (n + 1) → ZMod (L ^
        k * (L * N')))) :
    Circle.toUnits (latticeSymmetryGauge (L ^ k * (L * N')) (blockSymm (L ^ (k + 1)) r t) x) =
      Units.mkOfMulEqOne _ _ (latticeSymmetrySign_mul_self N' (blockSymm 1 r t)
        (torusBlockIndex L N' (torusBlockIndex (L ^ k) (L * N') x))) := by
  have hg1 := blockSymm_pow_succ_eq_pow (ι := Fin (n + 1)) hL 0 r t
  simp only [zero_add, pow_one, pow_zero] at hg1
  refine Units.ext ?_
  rw [Circle.toUnits_apply, Units.val_mk0, coe_latticeSymmetryGauge, blockSymm_pow_succ_eq_pow hL k
      r t,
    latticeSymmetrySign_blockSymm hL.pow r _ x, ← hg1, latticeSymmetrySign_blockSymm hL r t]
  rfl

/-- **FBM1's fine phases do not see the pulled-back seam** at the chamber data (odd `L`,
`g = blockSymm (L^{k+1}) r t`; `nestedPhase_add_pullback_seam_eq`, `nestedPhase_add_seam_eq`):
`e^{i q τ_k (B + φ_g* A_χ)} = e^{i q τ_k (B + A_χ)}`. -/
theorem expPhaseC_nestedPhaseMap_add_pullback_seam {L k N' : ℕ} [NeZero L] [NeZero N'] (hL : Odd L)
    (q : ℝ) (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ)
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ)
    (B : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N'))) L k ZMod.torusLift) (B +
        pullback ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L
        * N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))) =
      expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N'))) L k ZMod.torusLift) (B + (fun
          b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))) := by
  funext v
  rw [expPhaseC_nestedPhaseMap_eq, expPhaseC_nestedPhaseMap_eq]
  beta_reduce
  rw [blockSymm_pow_succ_eq_pow hL k r t, nestedPhase_add_pullback_seam_eq hL,
    nestedPhase_add_seam_eq hL]

/-- **FBM1's coarse transports do not see the pulled-back seam** at the chamber data (odd `L`,
`g = blockSymm (L^{k+1}) r t`; `coarseTransportMap_pullback_blockSymm`,
`coarseTransportMap_seam_eq_zero`): `e^{i q τ(B + φ_g* A_χ)(z', z)} = e^{i q τ(B + A_χ)(z', z)}`. -/
theorem expPhaseC_coarseTransportMap_add_pullback_seam {L k N' : ℕ} [NeZero L] [NeZero N'] (hL : Odd
    L)
    (q : ℝ) (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ)
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ)
    (B : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N'))) L k (L * N')) (B + pullback
        ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
        N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))) =
      expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N'))) L k (L * N')) (B + (fun b
          ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))) := by
  have hτ0 : (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N'))) L k (L * N')) (fun b ↦ ((seam
      (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ)) = 0 :=
    coarseTransportMap_seam_eq_zero k α
  have hτ : (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N'))) L k (L * N')) (pullback
      ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
      N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))) = 0 := by
    funext z
    rw [coarseTransportMap_pullback_blockSymm hL k r t, hτ0]
    rfl
  funext e
  refine Units.ext ?_
  simp only [coe_expPhaseC, map_add, hτ, hτ0]

/-- **NLM1's `M_k(X, B)` at the pulled-back seam** (the `±1` twist of the antiperiodic fermions,
`e^{i q α {ν}} = -1`, QED3.tex 31a47c5 l.948–949; Divergences NLM1-8.1-M′ (d4)): for odd `L` and
a block symmetry `g = blockSymm (L^{k+1}) r t` of the torus `(ℤ/L^k L N')^(n+1)`, the primitive
at `B + φ_g* A_χ` is the primitive at `B + A_χ` conjugated by the antiperiodic signs
`ε(e) = ε_{g_c}(π e)` of the blocks of side `L^{k+1}`, `g_c = blockSymm 1 r t`:
`M(Z; B + φ_g* A_χ) = diag(ε) M(Z; B + A_χ) diag(ε)`. The link fields differ by the real gauge
`ε_g` (`expLinkC_add_pullback_seam`), constant on those blocks
(`toUnits_latticeSymmetryGauge_blockSymm_pow_succ`), and the phases see neither seam
(`expPhaseC_nestedPhaseMap_add_pullback_seam`, `expPhaseC_coarseTransportMap_add_pullback_seam`);
`weakenedDiracPrimitive_gauge`. -/
theorem weakenedDiracPrimitive_chamber_add_pullback_seam {L k N' : ℕ} [NeZero L] [NeZero N']
    (hL : Odd L) (m q : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) (a b : ℝ) (r : SignedPerm (Fin (n + 1)))
    (t : Fin (n + 1) → ℤ) {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    {K : ℕ} [NeZero K] {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (B : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    weakenedDiracPrimitive γ w ρ (ZMod.torusCast (L ^ k * (L * N'))) L (L ^ k)
        (torusBlockIndex (L ^ k) (L * N')) m sc Γ X' (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N'))) L k (L * N'))
          (B + pullback ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^
              k * (L * N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ)))) a b (expLinkC q (B +
              pullback ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^
              k * (L * N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N'))) L k ZMod.torusLift)
          (B + pullback ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^
              k * (L * N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ)))) Z =
      diagonal (fun e : (Fin (n + 1) → ZMod (L * N')) × s ↦ latticeSymmetrySign N' (blockSymm 1 r t)
          (torusBlockIndex L N' e.1)) *
        (weakenedDiracPrimitive γ w ρ (ZMod.torusCast (L ^ k * (L * N'))) L (L ^ k)
        (torusBlockIndex (L ^ k) (L * N')) m sc Γ X' (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N'))) L k (L * N'))
          (B + (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ)))) a b (expLinkC q (B +
              (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N'))) L k ZMod.torusLift)
          (B + (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ)))) Z) *
        diagonal (fun e : (Fin (n + 1) → ZMod (L * N')) × s ↦ latticeSymmetrySign N' (blockSymm 1 r
            t) (torusBlockIndex L N' e.1)) := by
  have hψ : expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N'))) L k ZMod.torusLift) (B +
      pullback ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
      N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))) = fun v ↦
      expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N'))) L k ZMod.torusLift) (B + (fun
          b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))) v *
        Circle.toUnits (latticeSymmetryGauge (L ^ k * (L * N')) (blockSymm (L ^ (k + 1)) r t) v.1) *
        ((fun c ↦ Units.mkOfMulEqOne _ _ (latticeSymmetrySign_mul_self N' (blockSymm 1 r t) c))
            (torusBlockIndex L N' (torusBlockIndex (L ^ k) (L * N') v.1)))⁻¹ := by
    rw [expPhaseC_nestedPhaseMap_add_pullback_seam hL]
    funext v
    rw [toUnits_latticeSymmetryGauge_blockSymm_pow_succ hL, mul_inv_cancel_right]
  have hψL : expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N'))) L k (L * N')) (B +
      pullback ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
      N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))) = fun e ↦
      expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N'))) L k (L * N')) (B + (fun b
          ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))) e *
        (fun c ↦ Units.mkOfMulEqOne _ _ (latticeSymmetrySign_mul_self N' (blockSymm 1 r t) c))
            (torusBlockIndex L N' e) * ((fun c ↦ Units.mkOfMulEqOne _ _
            (latticeSymmetrySign_mul_self N' (blockSymm 1 r t) c)) (torusBlockIndex L N' e))⁻¹ := by
    rw [expPhaseC_coarseTransportMap_add_pullback_seam hL]
    funext e
    rw [mul_inv_cancel_right]
  rw [expLinkC_add_pullback_seam _ hχ, hψ, hψL]
  exact weakenedDiracPrimitive_gauge (N := L ^ k * (L * N')) (K := K) (L := L) (ℓ₁ := L ^ k)
    (h := latticeSymmetryGauge (L ^ k * (L * N')) (blockSymm (L ^ (k + 1)) r t))
    (κ := fun e ↦ (fun c ↦ Units.mkOfMulEqOne _ _ (latticeSymmetrySign_mul_self N' (blockSymm 1 r t)
        c)) (torusBlockIndex L N' e)) (χ := (fun c ↦ Units.mkOfMulEqOne _ _
        (latticeSymmetrySign_mul_self N' (blockSymm 1 r t) c)))
    (hp := fun μ ↦ ZMod.torusCast_single _ μ) (Z := Z) ..

/-- **NLM1's `H_k(s'', B)` at the pulled-back seam** (as
`weakenedDiracPrimitive_chamber_add_pullback_seam`; `weakenedMeanField_gauge`): the mean field at
`B + φ_g* A_χ` is the mean field at `B + A_χ` between the antiperiodic signs `ε_g` of the fine
sites and `ε(e) = ε_{g_c}(π e)` of the unit blocks:
`H(t; B + φ_g* A_χ) = diag(ε_g) H(t; B + A_χ) diag(ε)`. -/
theorem weakenedMeanField_chamber_add_pullback_seam {L k N' : ℕ} [NeZero L] [NeZero N']
    (hL : Odd L) (m q : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) (a b : ℝ) (r : SignedPerm (Fin (n + 1)))
    (t : Fin (n + 1) → ℤ) {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    {K : ℕ} [NeZero K] {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (s'' : κ' → ℂ) (B : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * (L * N'))) L (L ^ k)
        (torusBlockIndex (L ^ k) (L * N')) m sc Γ X' (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N'))) L k (L * N'))
          (B + pullback ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^
              k * (L * N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ)))) a b (expLinkC q (B +
              pullback ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^
              k * (L * N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N'))) L k ZMod.torusLift)
          (B + pullback ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^
              k * (L * N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ)))) s'' =
      diagonal (fun v : ((Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1))) × s ↦
          latticeSymmetrySign (L ^ k * (L * N')) (blockSymm (L ^ (k + 1)) r t) v.1.1) *
        (weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * (L * N'))) L (L ^ k)
        (torusBlockIndex (L ^ k) (L * N')) m sc Γ X' (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N'))) L k (L * N'))
          (B + (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ)))) a b (expLinkC q (B +
              (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N'))) L k ZMod.torusLift)
          (B + (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ)))) s'') *
        diagonal (fun e : (Fin (n + 1) → ZMod (L * N')) × s ↦ latticeSymmetrySign N' (blockSymm 1 r
            t) (torusBlockIndex L N' e.1)) := by
  have hψ : expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N'))) L k ZMod.torusLift) (B +
      pullback ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
      N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))) = fun v ↦
      expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N'))) L k ZMod.torusLift) (B + (fun
          b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))) v *
        Circle.toUnits (latticeSymmetryGauge (L ^ k * (L * N')) (blockSymm (L ^ (k + 1)) r t) v.1) *
        ((fun c ↦ Units.mkOfMulEqOne _ _ (latticeSymmetrySign_mul_self N' (blockSymm 1 r t) c))
            (torusBlockIndex L N' (torusBlockIndex (L ^ k) (L * N') v.1)))⁻¹ := by
    rw [expPhaseC_nestedPhaseMap_add_pullback_seam hL]
    funext v
    rw [toUnits_latticeSymmetryGauge_blockSymm_pow_succ hL, mul_inv_cancel_right]
  have hψL : expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N'))) L k (L * N')) (B +
      pullback ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
      N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))) = fun e ↦
      expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N'))) L k (L * N')) (B + (fun b
          ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))) e *
        (fun c ↦ Units.mkOfMulEqOne _ _ (latticeSymmetrySign_mul_self N' (blockSymm 1 r t) c))
            (torusBlockIndex L N' e) * ((fun c ↦ Units.mkOfMulEqOne _ _
            (latticeSymmetrySign_mul_self N' (blockSymm 1 r t) c)) (torusBlockIndex L N' e))⁻¹ := by
    rw [expPhaseC_coarseTransportMap_add_pullback_seam hL]
    funext e
    rw [mul_inv_cancel_right]
  rw [expLinkC_add_pullback_seam _ hχ, hψ, hψL]
  rw [weakenedMeanField_gauge (N := L ^ k * (L * N')) (K := K) (L := L) (ℓ₁ := L ^ k)
    (h := latticeSymmetryGauge (L ^ k * (L * N')) (blockSymm (L ^ (k + 1)) r t))
    (κ := fun e ↦ (fun c ↦ Units.mkOfMulEqOne _ _ (latticeSymmetrySign_mul_self N' (blockSymm 1 r t)
        c)) (torusBlockIndex L N' e)) (χ := (fun c ↦ Units.mkOfMulEqOne _ _
        (latticeSymmetrySign_mul_self N' (blockSymm 1 r t) c)))
    (hp := fun μ ↦ ZMod.torusCast_single _ μ)]
  congr 2
  rw [diagonal_conjTranspose]
  congr 1
  funext v
  rw [Pi.star_apply, RCLike.star_def, ← Circle.coe_inv_eq_conj, inv_latticeSymmetryGauge,
    coe_latticeSymmetryGauge]

/-- **NLM1's `Γ_k(s'', B)` at the pulled-back seam** (the `±1` twist of the antiperiodic
fermions, `e^{i q α {ν}} = -1`, QED3.tex 31a47c5 l.948–949; Divergences NLM1-8.1-M′ (d4); as
`weakenedDiracPrimitive_chamber_add_pullback_seam`, by `weakenedCovariance_gauge`): for odd `L`
and `g = blockSymm (L^{k+1}) r t`, `Γ(t; B + φ_g* A_χ) = diag(ε) Γ(t; B + A_χ) diag(ε)`,
`ε(e) = ε_{g_c}(π e)` the sign of the block of side `L^{k+1}`, `g_c = blockSymm 1 r t`; the coarse
penalty inverse of the twisted coarse means is the conjugated one. -/
theorem weakenedCovariance_chamber_add_pullback_seam {L k N' : ℕ} [NeZero L] [NeZero N']
    (hL : Odd L) (m q : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) (a b c : ℝ) (r : SignedPerm (Fin (n + 1)))
    (t : Fin (n + 1) → ℤ) {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    {K : ℕ} [NeZero K] {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (s'' : κ' → ℂ)
    (B : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    weakenedCovariance γ w ρ (ZMod.torusCast (L ^ k * (L * N'))) L (L ^ k)
        (torusBlockIndex (L ^ k) (L * N')) m sc Γ X' (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N'))) L k (L * N'))
          (B + pullback ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^
              k * (L * N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ)))) a b c (expLinkC q (B +
              pullback ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^
              k * (L * N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N'))) L k ZMod.torusLift)
          (B + pullback ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^
              k * (L * N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ)))) s'' =
      diagonal (fun e : (Fin (n + 1) → ZMod (L * N')) × s ↦ latticeSymmetrySign N' (blockSymm 1 r t)
          (torusBlockIndex L N' e.1)) *
        (weakenedCovariance γ w ρ (ZMod.torusCast (L ^ k * (L * N'))) L (L ^ k)
        (torusBlockIndex (L ^ k) (L * N')) m sc Γ X' (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N'))) L k (L * N'))
          (B + (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ)))) a b c
        (expLinkC q (B + (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N'))) L k ZMod.torusLift)
          (B + (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ)))) s'') *
        diagonal (fun e : (Fin (n + 1) → ZMod (L * N')) × s ↦ latticeSymmetrySign N' (blockSymm 1 r
            t) (torusBlockIndex L N' e.1)) := by
  have hψ : expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N'))) L k ZMod.torusLift) (B +
      pullback ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
      N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))) = fun v ↦
      expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N'))) L k ZMod.torusLift) (B + (fun
          b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))) v *
        Circle.toUnits (latticeSymmetryGauge (L ^ k * (L * N')) (blockSymm (L ^ (k + 1)) r t) v.1) *
        ((fun c ↦ Units.mkOfMulEqOne _ _ (latticeSymmetrySign_mul_self N' (blockSymm 1 r t) c))
            (torusBlockIndex L N' (torusBlockIndex (L ^ k) (L * N') v.1)))⁻¹ := by
    rw [expPhaseC_nestedPhaseMap_add_pullback_seam hL]
    funext v
    rw [toUnits_latticeSymmetryGauge_blockSymm_pow_succ hL, mul_inv_cancel_right]
  have hψL : expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N'))) L k (L * N')) (B +
      pullback ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
      N')))).toFun
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).dirs
          ((blockSymm (L ^ (k + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
              N')))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))) = fun e ↦
      expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N'))) L k (L * N')) (B + (fun b
          ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ))) e *
        (fun c ↦ Units.mkOfMulEqOne _ _ (latticeSymmetrySign_mul_self N' (blockSymm 1 r t) c))
            (torusBlockIndex L N' e) * ((fun c ↦ Units.mkOfMulEqOne _ _
            (latticeSymmetrySign_mul_self N' (blockSymm 1 r t) c)) (torusBlockIndex L N' e))⁻¹ := by
    rw [expPhaseC_coarseTransportMap_add_pullback_seam hL]
    funext e
    rw [mul_inv_cancel_right]
  rw [expLinkC_add_pullback_seam _ hχ, hψ, hψL]
  exact weakenedCovariance_gauge (N := L ^ k * (L * N')) (K := K) (L := L) (ℓ₁ := L ^ k)
    (h := latticeSymmetryGauge (L ^ k * (L * N')) (blockSymm (L ^ (k + 1)) r t))
    (κ := fun e ↦ (fun c ↦ Units.mkOfMulEqOne _ _ (latticeSymmetrySign_mul_self N' (blockSymm 1 r t)
        c)) (torusBlockIndex L N' e)) (χ := (fun c ↦ Units.mkOfMulEqOne _ _
        (latticeSymmetrySign_mul_self N' (blockSymm 1 r t) c)))
    (hp := fun μ ↦ ZMod.torusCast_single _ μ) (t := s'') ..

/-- `D (D Y D') D' = Y` for diagonal involutions `D`, `D'`. -/
theorem diagonal_mul_mul_diagonal_cancel' {m o : Type*} [Fintype m] [DecidableEq m] [Fintype o]
    [DecidableEq o] (f : m → ℂ) (f' : o → ℂ) (hf : ∀ x, f x * f x = 1) (hf' : ∀ x, f' x * f' x = 1)
    {Y : Matrix m o ℂ} :
    diagonal f * (diagonal f * Y * diagonal f') * diagonal f' = Y := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, diagonal_mul_diagonal,
    show (fun x ↦ f x * f x) = fun _ ↦ 1 from funext hf, diagonal_one, Matrix.one_mul,
    Matrix.mul_assoc, diagonal_mul_diagonal,
    show (fun x ↦ f' x * f' x) = fun _ ↦ 1 from funext hf', diagonal_one, Matrix.mul_one]

/-- `D (D Y D) D = Y` for a diagonal involution `D`. -/
theorem diagonal_mul_mul_diagonal_cancel {m : Type*} [Fintype m] [DecidableEq m] (f : m → ℂ)
    (Y : Matrix m m ℂ) (hf : ∀ x, f x * f x = 1) :
    diagonal f * (diagonal f * Y * diagonal f) * diagonal f = Y :=
  diagonal_mul_mul_diagonal_cancel' f f hf hf

/-- **NLM1's `M_k(X, B)` under the lattice symmetries at the seam-shifted connection** (the
lattice line of the row covariances of eq:rgnl-lattice-symmetry, QED3.tex 31a47c5 l.12249–12260;
reduction, NOT the source statement: the spin intertwiner `(S, S')` of `r` and the cube
relabelling `σ` are premises, RN1's spin data; Divergences NLM1-8.1-M′ (d4)): for odd `L`,
`M = L^{i+1}`, `K' ≥ 13`, a symmetry `g = blockSymm (L^k M) r t` of the cubes, at the antiperiodic
character `e^{i q α {ν}} = -1` (QED3.tex 31a47c5 l.948–949), `g_B = blockSymm L r t''` and
`ε(e) = ε_{g_c}(π e)` the antiperiodic sign of the block of side `L^{k+1}`,
`g_c = blockSymm 1 r t''`:
`M(Z; φ_g* B + A_χ) = diag(ε) (1 ⊗ S') M(σ Z; B + A_χ)(g_B ·, g_B ·) (1 ⊗ S) diag(ε)`
(`weakenedDiracPrimitive_chamber_pullback_blockSymm` at `B + A_χ` and the `±1` twist
`weakenedDiracPrimitive_chamber_add_pullback_seam` at `φ_g* B`). -/
theorem weakenedDiracPrimitive_chamber_pullback_blockSymm_add_seam
    {L k i K' : ℕ} [NeZero L] [NeZero K'] (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ)
    (Γ : Matrix s s ℂ) (a b : ℝ) (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod (L * K')) → Finset κ')
    (σ : κ' ≃ κ') (hX : ∀ c, X' (blockSymm 1 r t • c) = (X' c).image σ) (Z : Finset κ')
    (B : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin (n + 1)) 1 → ℂ) :
    weakenedDiracPrimitive γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (L ^ k)
      (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m (L ^ k * L ^ (i + 1)) Γ X'
      (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k
      * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K'))) ((pullback ((blockSymm (L ^ k * L ^
      (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) *
      K'))))).toFun ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single
      (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs ((blockSymm (L ^ k * L ^ (i + 1)) r
      t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign (fun μ ↦
      ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B) + (fun b ↦ ((seam (n
      := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α b : ℝ) : ℂ)))) a b (expLinkC q ((pullback
      ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
      (L ^ (i + 1) * K'))))).toFun ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
      (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs ((blockSymm (L ^ k * L ^ (i +
      1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign
      (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B) + (fun b ↦
      ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α b : ℝ) : ℂ)))) (expPhaseC q
      (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
      ((pullback ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L
      ^ k * (L * (L ^ (i + 1) * K'))))).toFun ((blockSymm (L ^ k * L ^ (i + 1)) r
      t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs
      ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
      (L ^ (i + 1) * K'))))).sign (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))
      (Pi.single μ 1)) 1 B) + (fun b ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α b
      : ℝ) : ℂ)))) Z =
      diagonal (fun e : (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K'))) × s ↦ latticeSymmetrySign (L ^
        (i + 1) * K') (blockSymm 1 r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r •
        (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)))) (torusBlockIndex L (L ^ (i + 1) * K') e.1)) * ((1 : Matrix
        (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K'))) (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K')))
        ℂ) ⊗ₖ S' * (weakenedDiracPrimitive γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))))
        L (L ^ k) (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m (L ^ k * L ^ (i + 1)) Γ X'
        (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^
        k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K'))) (B + (fun b ↦ ((seam (n := fun
        _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α b : ℝ) : ℂ)))) a b (expLinkC q (B + (fun b ↦
        ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α b : ℝ) : ℂ)))) (expPhaseC q
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) (B +
        (fun b ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α b : ℝ) : ℂ)))) (Z.image
        σ)).submatrix ((MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i /
        2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))).prodCongr (Equiv.refl s))
        ((MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) -
        r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))).prodCongr (Equiv.refl s)) * (1 : Matrix (Fin (n + 1)
        → ZMod (L * (L ^ (i + 1) * K'))) (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K'))) ℂ) ⊗ₖ S) *
        diagonal (fun e : (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K'))) × s ↦ latticeSymmetrySign (L
        ^ (i + 1) * K') (blockSymm 1 r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r
        • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)))) (torusBlockIndex L (L ^ (i + 1) * K') e.1)) := by
  have hT := weakenedDiracPrimitive_chamber_add_pullback_seam γ w ρ (N' := L ^ (i + 1) * K') hL m q
    (L ^ k * L ^ (i + 1)) Γ a b r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r •
      (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))) hχ X' Z (pullback ((blockSymm (L ^ k * L ^ (i + 1)) r
      t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).toFun
      ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
      (L ^ (i + 1) * K'))))).dirs ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
      (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign (fun μ ↦ ZMod.torusCast (L ^
      k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B)
  rw [← blockSymm_pow_mul_pow_succ_eq hL, ← map_add,
    weakenedDiracPrimitive_chamber_pullback_blockSymm γ w ρ hL hK' m q Γ a b r t hS hB X' σ hX Z]
    at hT
  rw [hT]
  exact (diagonal_mul_mul_diagonal_cancel _ _ fun e ↦ latticeSymmetrySign_mul_self _ _ _).symm

/-- **NLM1's `H_k(s'', B)` under the lattice symmetries at the seam-shifted connection** (as
`weakenedDiracPrimitive_chamber_pullback_blockSymm_add_seam`; reduction, NOT the source statement:
  the spin intertwiner `(S, S')` of `r` and the cube
relabelling `σ` are premises, RN1's spin data; Divergences NLM1-8.1-M′ (d4)): for odd `L`,
`M = L^{i+1}`, `K' ≥ 13`, a symmetry `g = blockSymm (L^k M) r t` of the cubes, at the antiperiodic
character `e^{i q α {ν}} = -1` (QED3.tex 31a47c5 l.948–949), `g_B = blockSymm L r t''` and
`ε(e) = ε_{g_c}(π e)` the antiperiodic sign of the block of side `L^{k+1}`,
`g_c = blockSymm 1 r t''`,
`ε_g` the antiperiodic signs of `g` on the fine sites, `Φ` the chamber lift of `g`):
`H(t; φ_g* B + A_χ) = diag(ε_g) (1 ⊗ S') H(t ∘ σ⁻¹; B + A_χ)(Φ ·, g_B ·) (1 ⊗ S) diag(ε)`. -/
theorem weakenedMeanField_chamber_pullback_blockSymm_add_seam
    {L k i K' : ℕ} [NeZero L] [NeZero K'] (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ)
    (Γ : Matrix s s ℂ) (a b : ℝ) (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod (L * K')) → Finset κ')
    (σ : κ' ≃ κ') (hX : ∀ c, X' (blockSymm 1 r t • c) = (X' c).image σ) (s'' : κ' → ℂ)
    (B : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin (n + 1)) 1 → ℂ) :
    weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (L ^ k)
      (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m (L ^ k * L ^ (i + 1)) Γ X'
      (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k
      * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K'))) ((pullback ((blockSymm (L ^ k * L ^
      (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) *
      K'))))).toFun ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single
      (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs ((blockSymm (L ^ k * L ^ (i + 1)) r
      t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign (fun μ ↦
      ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B) + (fun b ↦ ((seam (n
      := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α b : ℝ) : ℂ)))) a b (expLinkC q ((pullback
      ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
      (L ^ (i + 1) * K'))))).toFun ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
      (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs ((blockSymm (L ^ k * L ^ (i +
      1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign
      (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B) + (fun b ↦
      ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α b : ℝ) : ℂ)))) (expPhaseC q
      (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
      ((pullback ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L
      ^ k * (L * (L ^ (i + 1) * K'))))).toFun ((blockSymm (L ^ k * L ^ (i + 1)) r
      t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs
      ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
      (L ^ (i + 1) * K'))))).sign (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))
      (Pi.single μ 1)) 1 B) + (fun b ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α b
      : ℝ) : ℂ)))) s'' =
      diagonal (fun v : ((Fin (n + 1) → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) × SignedPerm (Fin
        (n + 1))) × s ↦ latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) (blockSymm (L ^ k * L
        ^ (i + 1)) r t) v.1.1) * ((1 : Matrix ((Fin (n + 1) → ZMod (L ^ k * (L * (L ^ (i + 1) *
        K')))) × SignedPerm (Fin (n + 1))) ((Fin (n + 1) → ZMod (L ^ k * (L * (L ^ (i + 1) * K'))))
        × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S' * (weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * (L
        * (L ^ (i + 1) * K')))) L (L ^ k) (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m (L ^
        k * L ^ (i + 1)) Γ X' (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q
        (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i +
        1) * K'))) (B + (fun b ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α b : ℝ) :
        ℂ)))) a b (expLinkC q (B + (fun b ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K'))))
        α b : ℝ) : ℂ)))) (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) *
        K')))) L k ZMod.torusLift) (B + (fun b ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) *
        K')))) α b : ℝ) : ℂ)))) (s'' ∘ σ.symm)).submatrix ((chamberEquiv (MulAction.toPerm
        (blockSymm (L ^ k * L ^ (i + 1)) r t)) r).prodCongr (Equiv.refl s)) ((MulAction.toPerm
        (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^
        i / 2 : ℕ) : ℤ))))).prodCongr (Equiv.refl s)) * (1 : Matrix (Fin (n + 1) → ZMod (L * (L ^ (i
        + 1) * K'))) (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K'))) ℂ) ⊗ₖ S) * diagonal (fun e : (Fin
        (n + 1) → ZMod (L * (L ^ (i + 1) * K'))) × s ↦ latticeSymmetrySign (L ^ (i + 1) * K')
        (blockSymm 1 r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^
        i / 2 : ℕ) : ℤ)))) (torusBlockIndex L (L ^ (i + 1) * K') e.1)) := by
  have hT := weakenedMeanField_chamber_add_pullback_seam γ w ρ (N' := L ^ (i + 1) * K') hL m q
    (L ^ k * L ^ (i + 1)) Γ a b r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r •
      (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))) hχ X' s'' (pullback ((blockSymm (L ^ k * L ^ (i + 1)) r
      t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).toFun
      ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
      (L ^ (i + 1) * K'))))).dirs ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
      (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign (fun μ ↦ ZMod.torusCast (L ^
      k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B)
  rw [← blockSymm_pow_mul_pow_succ_eq hL, ← map_add,
    weakenedMeanField_chamber_pullback_blockSymm γ w ρ hL hK' m q Γ a b r t hS hB X' σ hX s''] at hT
  rw [hT]
  exact (diagonal_mul_mul_diagonal_cancel' _ _ (fun v ↦ latticeSymmetrySign_mul_self _ _ _)
    fun e ↦ latticeSymmetrySign_mul_self _ _ _).symm

/-- **NLM1's `Γ_k(s'', B)` under the lattice symmetries at the seam-shifted connection** (as
`weakenedDiracPrimitive_chamber_pullback_blockSymm_add_seam`, any coarse penalty `b_L = c`;
reduction, NOT the source statement: the spin intertwiner `(S, S')` of `r` and the cube
relabelling `σ` are premises, RN1's spin data; Divergences NLM1-8.1-M′ (d4)): for odd `L`,
`M = L^{i+1}`, `K' ≥ 13`, a symmetry `g = blockSymm (L^k M) r t` of the cubes, at the antiperiodic
character `e^{i q α {ν}} = -1` (QED3.tex 31a47c5 l.948–949), `g_B = blockSymm L r t''` and
`ε(e) = ε_{g_c}(π e)` the antiperiodic sign of the block of side `L^{k+1}`,
`g_c = blockSymm 1 r t''`:
`Γ(t; φ_g* B + A_χ) = diag(ε) (1 ⊗ S') Γ(t ∘ σ⁻¹; B + A_χ)(g_B ·, g_B ·) (1 ⊗ S) diag(ε)`. -/
theorem weakenedCovariance_chamber_pullback_blockSymm_add_seam
    {L k i K' : ℕ} [NeZero L] [NeZero K'] (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ)
    (Γ : Matrix s s ℂ) (a b c : ℝ) (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod (L * K')) → Finset κ')
    (σ : κ' ≃ κ') (hX : ∀ c, X' (blockSymm 1 r t • c) = (X' c).image σ) (s'' : κ' → ℂ)
    (B : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin (n + 1)) 1 → ℂ) :
    weakenedCovariance γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (L ^ k)
      (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m (L ^ k * L ^ (i + 1)) Γ X'
      (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k
      * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K'))) ((pullback ((blockSymm (L ^ k * L ^
      (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) *
      K'))))).toFun ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single
      (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs ((blockSymm (L ^ k * L ^ (i + 1)) r
      t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign (fun μ ↦
      ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B) + (fun b ↦ ((seam (n
      := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α b : ℝ) : ℂ)))) a b c (expLinkC q ((pullback
      ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
      (L ^ (i + 1) * K'))))).toFun ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
      (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs ((blockSymm (L ^ k * L ^ (i +
      1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign
      (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B) + (fun b ↦
      ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α b : ℝ) : ℂ)))) (expPhaseC q
      (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
      ((pullback ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L
      ^ k * (L * (L ^ (i + 1) * K'))))).toFun ((blockSymm (L ^ k * L ^ (i + 1)) r
      t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs
      ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
      (L ^ (i + 1) * K'))))).sign (fun μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))
      (Pi.single μ 1)) 1 B) + (fun b ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α b
      : ℝ) : ℂ)))) s'' =
      diagonal (fun e : (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K'))) × s ↦ latticeSymmetrySign (L ^
        (i + 1) * K') (blockSymm 1 r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r •
        (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)))) (torusBlockIndex L (L ^ (i + 1) * K') e.1)) * ((1 : Matrix
        (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K'))) (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K')))
        ℂ) ⊗ₖ S' * (weakenedCovariance γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L
        (L ^ k) (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m (L ^ k * L ^ (i + 1)) Γ X'
        (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^
        k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K'))) (B + (fun b ↦ ((seam (n := fun
        _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α b : ℝ) : ℂ)))) a b c (expLinkC q (B + (fun b ↦
        ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α b : ℝ) : ℂ)))) (expPhaseC q
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) (B +
        (fun b ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α b : ℝ) : ℂ)))) (s'' ∘
        σ.symm)).submatrix ((MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^
        i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))).prodCongr (Equiv.refl s))
        ((MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) -
        r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))).prodCongr (Equiv.refl s)) * (1 : Matrix (Fin (n + 1)
        → ZMod (L * (L ^ (i + 1) * K'))) (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K'))) ℂ) ⊗ₖ S) *
        diagonal (fun e : (Fin (n + 1) → ZMod (L * (L ^ (i + 1) * K'))) × s ↦ latticeSymmetrySign (L
        ^ (i + 1) * K') (blockSymm 1 r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r
        • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)))) (torusBlockIndex L (L ^ (i + 1) * K') e.1)) := by
  have hT := weakenedCovariance_chamber_add_pullback_seam γ w ρ (N' := L ^ (i + 1) * K') hL m q
    (L ^ k * L ^ (i + 1)) Γ a b c r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r •
      (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))) hχ X' s'' (pullback ((blockSymm (L ^ k * L ^ (i + 1)) r
      t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).toFun
      ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L *
      (L ^ (i + 1) * K'))))).dirs ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
      (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign (fun μ ↦ ZMod.torusCast (L ^
      k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 B)
  rw [← blockSymm_pow_mul_pow_succ_eq hL, ← map_add,
    weakenedCovariance_chamber_pullback_blockSymm γ w ρ hL hK' m q Γ a b c r t hS hB X' σ hX s'']
    at hT
  rw [hT]
  exact (diagonal_mul_mul_diagonal_cancel _ _ fun e ↦ latticeSymmetrySign_mul_self _ _ _).symm

end ChamberData

end AffineSignedPerm
