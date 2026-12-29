/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.WeakenedCovarianceChargeConjugation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DeterminantSymmetry

/-!
# Complex conjugation of the weakened coarse families

NLM1 §7, the reality part of the proof of `prop:rgnl-symmetries` (QED3.tex 31a47c5
l.12358–12372): "The fermion identities are `conj H_k(s̄'', -B̄) = ϰ⁻¹ H_k(s'', B) ϰ`,
`conj Γ_k(s̄'', -B̄) = ϰ⁻¹ Γ_k(s'', B) ϰ`", and "the kernel `M_k(X, B)` obeys the corresponding
identity" (l.12378–12379), for the weakened coarse families of FBM1 eq:local-coarse-families
(`weakenedMeanField`, `weakenedCovariance`, `weakenedDiracPrimitive`). The entrywise conjugation
is a continuous ring automorphism of the matrices; it fixes the real objects of the walk expansion
(cutoffs, charts, the real coefficients `a b`, FBM1's coefficients at `y = 0`) and carries the
complex data to their conjugates; the spin conjugation by `ϰ` (`spinConj_weakenedMeanField`)
then restores the spin matrices.

* `Matrix.map_conj_rowRestrict`, `map_conj_colRestrict`, `map_conj_localOfRef`,
  `map_conj_localOfRefCol`, `map_conj_ringInverse`, `map_conj_toMatrix`, `map_conj_chartInverse`,
  `Matrix.map_conj_lie`: the operations of the walk expansion commute with the conjugation.
* `Parametrix.map_walkProd`, `map_walkProdLeft` (monoid homomorphisms), `map_conj_polymerPart`
  (the series), `map_conj_weakenedSum`, `Matrix.map_conj_polymerKernel`,
  `map_conj_polymerKernelLeft`.
* `AffineSignedPerm.map_conj_perturbedPolymerKernel`, `…Left`, `…Sym`: the polymer propagators of
  a perturbation at the conjugate operators.
* `map_conj_chartFoldLinkField`, `map_conj_blockPullback`, `map_conj_chartBlockedChamberDiracC`,
  `map_conj_penalizedOperatorC`, `map_conj_chartPenalizedOperatorC`: the operators at the
  conjugate data (`map_conj_blockedChamberDiracC`).
* `map_conj_weakenedMeanField`, `map_conj_coarsePenaltyInverse_zero`, `map_conj_weakenedCovariance`,
  `map_conj_weakenedDiracPrimitive`: the families at the conjugate data.
* `spinConj_map_conj_weakenedMeanField`, `spinConj_map_conj_weakenedCovariance`,
  `spinConj_map_conj_weakenedDiracPrimitive`: for a reality matrix `ϰ = W`, `W W' = 1`,
  `W γ̄_μ W' = γ_μ` and `W Γ̄ W' = ±Γ` (NLM1's `ϰ = γ₅ 𝖢` has `-`, `chamberChargeConj_spec`),
  `(1 ⊗ W) conj H(s''; z, ψ, ψ_L) (1 ⊗ W') = H(s̄''; z̄, ψ̄, ψ̄_L)` and likewise for `Γ_k`, `M_k`.
  These are reductions of the printed identities to the data maps: at the source data the
  conjugate data of `-B̄` are those of `B` (`expLinkC_star`, `coe_expPhaseC_star`).

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), prop:rgnl-symmetries.
* FBM1: *Chamber fermion locality and local integration*, §4.3 (eq:local-coarse-families).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ChamberDirac
open scoped Kronecker

namespace Matrix

variable {m n' : Type*}

/-- **Row restrictions commute with the entrywise conjugation.** -/
theorem map_conj_rowRestrict [DecidableEq m] (S : Finset m) (A : Matrix m n' ℂ) :
    (rowRestrict S A).map (starRingEnd ℂ) = rowRestrict S (A.map (starRingEnd ℂ)) := by
  ext i j
  simp only [map_apply, rowRestrict_apply]
  split_ifs <;> simp

/-- **Column restrictions commute with the entrywise conjugation.** -/
theorem map_conj_colRestrict [DecidableEq n'] (S : Finset n') (A : Matrix m n' ℂ) :
    (colRestrict S A).map (starRingEnd ℂ) = colRestrict S (A.map (starRingEnd ℂ)) := by
  ext i j
  simp only [map_apply, colRestrict_apply]
  split_ifs <;> simp

/-- **The entrywise conjugation of a partial bijection matrix** is itself (entries `0`, `1`). -/
theorem map_conj_toMatrix [DecidableEq n'] (π : m ≃. n') :
    (π.toMatrix : Matrix m n' ℂ).map (starRingEnd ℂ) = π.toMatrix := by
  ext i j
  simp only [map_apply, PEquiv.toMatrix_apply]
  split_ifs <;> simp

/-- **The conjugate of a real multiple** is the real multiple of the conjugate. -/
theorem map_conj_ofReal_smul (r : ℝ) (A : Matrix m n' ℂ) :
    ((r : ℂ) • A).map (starRingEnd ℂ) = (r : ℂ) • A.map (starRingEnd ℂ) := by
  ext i j
  simp

/-- **The conjugate of a site-diagonal spin matrix** `1 ⊗ Γ` is `1 ⊗ Γ̄` (home: next to
`AffineSignedPerm.map_conj_one_kronecker` of `ChamberDirac/DeterminantSymmetry`, its instance at
the chamber sites; here at any index type, e.g. the unit blocks). -/
theorem map_conj_one_kronecker_of {s : Type*} [DecidableEq m] (Γ : Matrix s s ℂ) :
    ((1 : Matrix m m ℂ) ⊗ₖ Γ).map (starRingEnd ℂ) =
      (1 : Matrix m m ℂ) ⊗ₖ Γ.map (starRingEnd ℂ) := by
  ext a b
  simp only [map_apply, kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- **The conjugate of a commutator** is the commutator of the conjugates. -/
theorem map_conj_lie [Fintype m] (A B : Matrix m m ℂ) :
    ⁅A, B⁆.map (starRingEnd ℂ) = ⁅A.map (starRingEnd ℂ), B.map (starRingEnd ℂ)⁆ := by
  rw [Ring.lie_def, Ring.lie_def, Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]

variable [DecidableEq m]

/-- **The local operator of a reference at the conjugates.** -/
theorem map_conj_localOfRef (S : Finset m) (A R : Matrix m m ℂ) :
    (localOfRef S A R).map (starRingEnd ℂ) =
      localOfRef S (A.map (starRingEnd ℂ)) (R.map (starRingEnd ℂ)) := by
  rw [localOfRef, localOfRef, Matrix.map_add _ (map_add _), map_conj_rowRestrict,
    Matrix.map_sub _ (map_sub _)]

/-- **The column-local operator of a reference at the conjugates.** -/
theorem map_conj_localOfRefCol (S : Finset m) (A R : Matrix m m ℂ) :
    (localOfRefCol S A R).map (starRingEnd ℂ) =
      localOfRefCol S (A.map (starRingEnd ℂ)) (R.map (starRingEnd ℂ)) := by
  rw [localOfRefCol, localOfRefCol, Matrix.map_add _ (map_add _), map_conj_colRestrict,
    Matrix.map_sub _ (map_sub _)]

/-- **The inverse of the conjugate** is the conjugate of the inverse (Mathlib's matrix inverse,
`0` when `A` is singular): `conj A = (Aᴴ)ᵀ` and both operations commute with the inverse. -/
theorem map_conj_ringInverse [Fintype m] (A : Matrix m m ℂ) :
    (Ring.inverse A).map (starRingEnd ℂ) = Ring.inverse (A.map (starRingEnd ℂ)) := by
  have h : ∀ B : Matrix m m ℂ, B.map (starRingEnd ℂ) = Bᴴᵀ := fun B ↦ by
    ext i j
    simp [conjTranspose_apply]
  rw [← nonsing_inv_eq_ringInverse, ← nonsing_inv_eq_ringInverse, h, h, conjTranspose_nonsing_inv,
    transpose_nonsing_inv]

/-- **The local inverse on a chart at the conjugate operator.** -/
theorem map_conj_chartInverse {m' : Type*} [Fintype m'] [DecidableEq m'] (π : m' ≃. m)
    (A' : Matrix m' m' ℂ) :
    (chartInverse π A').map (starRingEnd ℂ) = chartInverse π (A'.map (starRingEnd ℂ)) := by
  rw [chartInverse, chartInverse, Matrix.map_mul, Matrix.map_mul, map_conj_toMatrix,
    map_conj_toMatrix, map_conj_ringInverse]

end Matrix

namespace Parametrix

variable {ι 𝒜 𝒜' F : Type*} [Monoid 𝒜] [Monoid 𝒜'] [FunLike F 𝒜 𝒜'] [MonoidHomClass F 𝒜 𝒜']

/-- **Monoid homomorphisms commute with the walk products** (home: `Parametrix`, after
`walkProd_cons`). -/
theorem map_walkProd (f : F) (P T : ι → 𝒜) {n : ℕ} (ω : Fin (n + 1) → ι) :
    f (walkProd P T ω) = walkProd (fun i ↦ f (P i)) (fun i ↦ f (T i)) ω := by
  simp only [walkProd, map_mul, map_list_prod, List.map_ofFn]
  rfl

/-- **Monoid homomorphisms commute with the left walk products** (home: `Parametrix/Left`, after
`walkProdLeft_cons`). -/
theorem map_walkProdLeft (f : F) (P T : ι → 𝒜) {n : ℕ} (ω : Fin (n + 1) → ι) :
    f (walkProdLeft P T ω) = walkProdLeft (fun i ↦ f (P i)) (fun i ↦ f (T i)) ω := by
  simp only [walkProdLeft, map_mul, map_list_prod, List.map_reverse, List.map_ofFn]
  rfl

variable {α κ m n' : Type*} [DecidableEq κ]

/-- **The polymer part of the conjugates** is the conjugate of the polymer part: the entrywise
conjugation is an additive involutive homeomorphism, so it commutes with the series
(`Function.LeftInverse.map_tsum`). -/
theorem map_conj_polymerPart (supp : α → Finset κ) (G : α → Matrix m n' ℂ) (Z : Finset κ) :
    (polymerPart supp G Z).map (starRingEnd ℂ) =
      polymerPart supp (fun ω ↦ (G ω).map (starRingEnd ℂ)) Z := by
  have hc : Continuous fun A : Matrix m n' ℂ ↦ A.map (starRingEnd ℂ) :=
    continuous_id.matrix_map (Complex.continuous_conj)
  have hinv : LeftInverse (fun A : Matrix m n' ℂ ↦ A.map (starRingEnd ℂ))
      ((starRingEnd ℂ).toAddMonoidHom.mapMatrix) := fun A ↦ by
    ext i j
    simp
  have key := Function.LeftInverse.map_tsum (L := SummationFilter.unconditional α)
    (g := (starRingEnd ℂ).toAddMonoidHom.mapMatrix) (fun ω ↦ if supp ω = Z then G ω else 0)
    hc hc hinv
  simp only [AddMonoidHom.mapMatrix_apply, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe] at key
  rw [polymerPart, polymerPart, key]
  refine tsum_congr fun ω ↦ ?_
  split_ifs
  · rfl
  · exact Matrix.map_zero _ (map_zero _)

omit [DecidableEq κ] in
/-- **The weakened sum of the conjugates** at the conjugate parameters. -/
theorem map_conj_weakenedSum [Fintype κ] (S : Finset κ → Matrix m n' ℂ) (t : κ → ℂ) :
    (weakenedSum S t).map (starRingEnd ℂ) =
      weakenedSum (fun Z ↦ (S Z).map (starRingEnd ℂ)) fun c ↦ starRingEnd ℂ (t c) := by
  ext i j
  simp only [weakenedSum, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_prod]

end Parametrix

namespace Matrix

variable {ι κ X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq κ]

/-- **The polymer kernel of the conjugate pieces** is the conjugate of the polymer kernel. -/
theorem map_conj_polymerKernel (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ)
    (D : Matrix Y X ℂ) (P T : ι → Matrix X X ℂ) (Z : Finset κ) :
    (polymerKernel supp D P T Z).map (starRingEnd ℂ) =
      polymerKernel supp (D.map (starRingEnd ℂ)) (fun i ↦ (P i).map (starRingEnd ℂ))
        (fun i ↦ (T i).map (starRingEnd ℂ)) Z := by
  rw [polymerKernel, polymerKernel, map_conj_polymerPart]
  congr 1
  funext ω
  rw [Matrix.map_mul, ← RingHom.mapMatrix_apply, map_walkProd]
  rfl

/-- **The left polymer kernel of the conjugate pieces** is the conjugate of the left kernel. -/
theorem map_conj_polymerKernelLeft (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ)
    (P T : ι → Matrix X X ℂ) (Z : Finset κ) :
    (polymerKernelLeft supp P T Z).map (starRingEnd ℂ) =
      polymerKernelLeft supp (fun i ↦ (P i).map (starRingEnd ℂ))
        (fun i ↦ (T i).map (starRingEnd ℂ)) Z := by
  rw [polymerKernelLeft, polymerKernelLeft, map_conj_polymerPart]
  congr 1
  funext ω
  rw [← RingHom.mapMatrix_apply, map_walkProdLeft]
  rfl

end Matrix

namespace AffineSignedPerm

/-! ### The polymer propagators of a perturbation at the conjugate operators -/

section Kernel

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {N K : ℕ} [NeZero N]
  (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (J sc : ℕ)
  (R : (Fin (n + 1) → ZMod K) →
    Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
  (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)

omit [Fintype s] [NeZero N] in
/-- **The cutoffs are real.** -/
theorem map_conj_cutoffMatrix (k : Fin (n + 1) → ZMod K) :
    (cutoffMatrix (s := s) (N := N) sc k).map (starRingEnd ℂ) = cutoffMatrix sc k := by
  rw [cutoffMatrix, diagonal_map (map_zero _)]
  simp only [Complex.conj_ofReal]

/-- **The local operator of a perturbation at the conjugates.** -/
theorem map_conj_perturbedLocalOperator (k : Fin (n + 1) → ZMod K) :
    (perturbedLocalOperator L ℓ₁ J sc R F' k).map (starRingEnd ℂ) =
      perturbedLocalOperator L ℓ₁ J sc (fun k ↦ (R k).map (starRingEnd ℂ))
        (F'.map (starRingEnd ℂ)) k := by
  rw [perturbedLocalOperator, perturbedLocalOperator, map_conj_localOfRef, Matrix.map_mul,
    Matrix.map_mul, map_conj_toMatrix, map_conj_toMatrix]

/-- **The left local operator of a perturbation at the conjugates.** -/
theorem map_conj_perturbedLocalOperatorLeft (k : Fin (n + 1) → ZMod K) :
    (perturbedLocalOperatorLeft L ℓ₁ J sc R F' k).map (starRingEnd ℂ) =
      perturbedLocalOperatorLeft L ℓ₁ J sc (fun k ↦ (R k).map (starRingEnd ℂ))
        (F'.map (starRingEnd ℂ)) k := by
  rw [perturbedLocalOperatorLeft, perturbedLocalOperatorLeft, map_conj_localOfRefCol,
    Matrix.map_mul, Matrix.map_mul, map_conj_toMatrix, map_conj_toMatrix]

/-- **The local piece of a perturbation at the conjugates.** -/
theorem map_conj_perturbedParametrixPiece (k : Fin (n + 1) → ZMod K) :
    (perturbedParametrixPiece L ℓ₁ J sc R F' k).map (starRingEnd ℂ) =
      perturbedParametrixPiece L ℓ₁ J sc (fun k ↦ (R k).map (starRingEnd ℂ))
        (F'.map (starRingEnd ℂ)) k := by
  rw [perturbedParametrixPiece, perturbedParametrixPiece, Matrix.map_mul, Matrix.map_mul,
    map_conj_cutoffMatrix, map_conj_chartInverse, map_conj_perturbedLocalOperator]

/-- **The defect of a perturbation at the conjugates.** -/
theorem map_conj_perturbedParametrixDefect (k : Fin (n + 1) → ZMod K) :
    (perturbedParametrixDefect L ℓ₁ J sc R F' k).map (starRingEnd ℂ) =
      perturbedParametrixDefect L ℓ₁ J sc (fun k ↦ (R k).map (starRingEnd ℂ))
        (F'.map (starRingEnd ℂ)) k := by
  rw [perturbedParametrixDefect, perturbedParametrixDefect, Matrix.map_mul, Matrix.map_mul,
    map_conj_lie, map_conj_cutoffMatrix, map_conj_chartInverse, map_conj_perturbedLocalOperator]

/-- **The left local piece of a perturbation at the conjugates.** -/
theorem map_conj_perturbedParametrixPieceLeft (k : Fin (n + 1) → ZMod K) :
    (perturbedParametrixPieceLeft L ℓ₁ J sc R F' k).map (starRingEnd ℂ) =
      perturbedParametrixPieceLeft L ℓ₁ J sc (fun k ↦ (R k).map (starRingEnd ℂ))
        (F'.map (starRingEnd ℂ)) k := by
  rw [perturbedParametrixPieceLeft, perturbedParametrixPieceLeft, Matrix.map_mul, Matrix.map_mul,
    map_conj_cutoffMatrix, map_conj_chartInverse, map_conj_perturbedLocalOperatorLeft]

/-- **The left defect of a perturbation at the conjugates.** -/
theorem map_conj_perturbedParametrixDefectLeft (k : Fin (n + 1) → ZMod K) :
    (perturbedParametrixDefectLeft L ℓ₁ J sc R F' k).map (starRingEnd ℂ) =
      perturbedParametrixDefectLeft L ℓ₁ J sc (fun k ↦ (R k).map (starRingEnd ℂ))
        (F'.map (starRingEnd ℂ)) k := by
  rw [perturbedParametrixDefectLeft, perturbedParametrixDefectLeft, Matrix.map_mul,
    Matrix.map_mul, map_conj_lie, map_conj_cutoffMatrix, map_conj_chartInverse,
    map_conj_perturbedLocalOperatorLeft]

variable [NeZero K] {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')

/-- **The polymer propagators of a perturbation at the conjugate operators** are the conjugate
propagators. -/
theorem map_conj_perturbedPolymerKernel (Z : Finset κ') :
    (perturbedPolymerKernel L ℓ₁ J sc R F' X' Z).map (starRingEnd ℂ) =
      perturbedPolymerKernel L ℓ₁ J sc (fun k ↦ (R k).map (starRingEnd ℂ))
        (F'.map (starRingEnd ℂ)) X' Z := by
  have hP : (fun k ↦ (perturbedParametrixPiece L ℓ₁ J sc R F' k).map (starRingEnd ℂ)) =
      perturbedParametrixPiece L ℓ₁ J sc (fun k ↦ (R k).map (starRingEnd ℂ))
        (F'.map (starRingEnd ℂ)) :=
    funext fun k ↦ map_conj_perturbedParametrixPiece L ℓ₁ J sc R F' k
  have hT : (fun k ↦ (perturbedParametrixDefect L ℓ₁ J sc R F' k).map (starRingEnd ℂ)) =
      perturbedParametrixDefect L ℓ₁ J sc (fun k ↦ (R k).map (starRingEnd ℂ))
        (F'.map (starRingEnd ℂ)) :=
    funext fun k ↦ map_conj_perturbedParametrixDefect L ℓ₁ J sc R F' k
  rw [perturbedPolymerKernel, perturbedPolymerKernel, map_conj_polymerKernel,
    Matrix.map_one _ (map_zero _) (map_one _), hP, hT]

/-- **The left polymer propagators of a perturbation at the conjugate operators.** -/
theorem map_conj_perturbedPolymerKernelLeft (Z : Finset κ') :
    (perturbedPolymerKernelLeft L ℓ₁ J sc R F' X' Z).map (starRingEnd ℂ) =
      perturbedPolymerKernelLeft L ℓ₁ J sc (fun k ↦ (R k).map (starRingEnd ℂ))
        (F'.map (starRingEnd ℂ)) X' Z := by
  have hP : (fun k ↦ (perturbedParametrixPieceLeft L ℓ₁ J sc R F' k).map (starRingEnd ℂ)) =
      perturbedParametrixPieceLeft L ℓ₁ J sc (fun k ↦ (R k).map (starRingEnd ℂ))
        (F'.map (starRingEnd ℂ)) :=
    funext fun k ↦ map_conj_perturbedParametrixPieceLeft L ℓ₁ J sc R F' k
  have hT : (fun k ↦ (perturbedParametrixDefectLeft L ℓ₁ J sc R F' k).map (starRingEnd ℂ)) =
      perturbedParametrixDefectLeft L ℓ₁ J sc (fun k ↦ (R k).map (starRingEnd ℂ))
        (F'.map (starRingEnd ℂ)) :=
    funext fun k ↦ map_conj_perturbedParametrixDefectLeft L ℓ₁ J sc R F' k
  rw [perturbedPolymerKernelLeft, perturbedPolymerKernelLeft, map_conj_polymerKernelLeft, hP, hT]

/-- **The symmetrized polymer propagators of a perturbation at the conjugate operators.** -/
theorem map_conj_perturbedPolymerKernelSym (Z : Finset κ') :
    (perturbedPolymerKernelSym L ℓ₁ J sc R F' X' Z).map (starRingEnd ℂ) =
      perturbedPolymerKernelSym L ℓ₁ J sc (fun k ↦ (R k).map (starRingEnd ℂ))
        (F'.map (starRingEnd ℂ)) X' Z := by
  have hs : ∀ A B : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ,
      ((1 / 2 : ℂ) • (A + B)).map (starRingEnd ℂ) =
        (1 / 2 : ℂ) • (A.map (starRingEnd ℂ) + B.map (starRingEnd ℂ)) := fun A B ↦ by
    ext i j
    simp only [map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add,
      map_div₀, map_one, map_ofNat]
  rw [perturbedPolymerKernelSym, perturbedPolymerKernelSym, hs, map_conj_perturbedPolymerKernel,
    map_conj_perturbedPolymerKernelLeft]

end Kernel

/-! ### The operators at the conjugate data -/

section Operators

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (J sc : ℕ) (Γ : Matrix s s ℂ) {κ' : Type*}
  [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
  {ψL₂ : B₁ → ℂˣ} {z₂ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
  {ψ₂ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}

omit [DecidableEq s] [Fintype s] [NeZero N] [NeZero K] in
/-- **The fold of the conjugate link field** is the conjugate of the fold. -/
theorem map_conj_chartFoldLinkField {X : Type*} [AddCommGroup X] (q : (Fin (n + 1) → ℤ) →+ X)
    (a' J' sc' : ℕ) (k : Fin (n + 1) → ZMod K) (u : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    (fun b ↦ starRingEnd ℂ (chartFoldLinkField q a' J' sc' k u b)) =
      chartFoldLinkField q a' J' sc' k fun l ↦ starRingEnd ℂ (u l) := by
  funext b
  simp only [chartFoldLinkField]
  split_ifs <;> simp [map_inv₀]

omit [DecidableEq s] [Fintype s] in
/-- **The block pullback of the conjugate** is the conjugate of the block pullback. -/
theorem map_conj_blockPullback {X Y B : Type*} [DecidableEq B] (e : Y → X) (β : Y → B)
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    (blockPullback e β P).map (starRingEnd ℂ) = blockPullback e β (P.map (starRingEnd ℂ)) := by
  ext i j
  simp only [map_apply, blockPullback_apply]
  split_ifs <;> simp

omit [NeZero N] [NeZero K] [Fintype B₁] in
/-- **Complex conjugation of the complex local operator of a corner**: `conj F_y` is the local
operator of the conjugate spin matrices, link field, means and coefficients. -/
theorem map_conj_chartBlockedChamberDiracC (k : Fin (n + 1) → ZMod K)
    (P₁ P_L : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (cf : Bool × Bool → ℂ) :
    (chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z Γ P₁ P_L cf).map (starRingEnd ℂ) =
      chartBlockedChamberDiracC (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ L ℓ₁ M J sc k
        (fun l ↦ starRingEnd ℂ (z l)) (Γ.map (starRingEnd ℂ)) (P₁.map (starRingEnd ℂ))
        (P_L.map (starRingEnd ℂ)) fun x ↦ starRingEnd ℂ (cf x) := by
  rw [chartBlockedChamberDiracC, chartBlockedChamberDiracC, map_conj_blockedChamberDiracC,
    map_conj_one_kronecker, map_conj_blockPullback, map_conj_blockPullback,
    map_conj_chartFoldLinkField]

omit [NeZero K] in
/-- **The fine means of the conjugate phases**: `conj (𝒬♯ 𝒬) = 𝒬♯ 𝒬` and
`conj (𝒬♯ P_L 𝒬) = 𝒬♯ P_L 𝒬` at the conjugate phases `ψ₂ = ψ̄`, `ψ_{L,2} = ψ̄_L`. -/
theorem map_conj_fineMeans (hψ : ∀ v, (ψ₂ v : ℂ) = starRingEnd ℂ (ψ v))
    (hψL : ∀ v, (ψL₂ v : ℂ) = starRingEnd ℂ (ψL v)) :
    (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
        blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ).map
          (starRingEnd ℂ) =
      blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₂ *
        blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          ψ₂ ∧
    (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
        blockMeanUnits (s := s) π ψL *
        blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          ψ).map (starRingEnd ℂ) =
      blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₂ *
        blockMeanUnits (s := s) π ψL₂ *
        blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          ψ₂ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.map_mul, map_conj_blockLiftUnits _ hψ, map_conj_blockAverageUnits _ hψ]
  · rw [Matrix.map_mul, Matrix.map_mul, map_conj_blockLiftUnits _ hψ,
      map_conj_blockAverageUnits _ hψ, map_conj_blockMeanUnits π ψL ψL₂ hψL]

omit [NeZero K] in
/-- **Complex conjugation of the penalized operator**: `conj F(γ, Γ; z, ψ, ψ_L, c)` is the
penalized operator of the conjugate spin matrices at the conjugate data `z₂ = z̄`, `ψ₂ = ψ̄`,
`ψ_{L,2} = ψ̄_L` and coefficients `c̄`. -/
theorem map_conj_penalizedOperatorC (hz : ∀ l, z₂ l = starRingEnd ℂ (z l))
    (hψ : ∀ v, (ψ₂ v : ℂ) = starRingEnd ℂ (ψ v))
    (hψL : ∀ v, (ψL₂ v : ℂ) = starRingEnd ℂ (ψL v)) (cf : Bool × Bool → ℂ) :
    (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ cf).map (starRingEnd ℂ) =
      penalizedOperatorC (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p β₁ M (Γ.map (starRingEnd ℂ))
        π ψL₂ z₂ ψ₂ fun x ↦ starRingEnd ℂ (cf x) := by
  have hz' : (fun l ↦ starRingEnd ℂ (z l)) = z₂ := funext fun l ↦ (hz l).symm
  have hm := map_conj_fineMeans (s := s) β₁ π ψL ψ hψ hψL
  rw [penalizedOperatorC, penalizedOperatorC, map_conj_blockedChamberDiracC,
    map_conj_one_kronecker, hz', hm.1, hm.2]

omit [NeZero K] in
/-- **Complex conjugation of the local operators of the penalized operator.** -/
theorem map_conj_chartPenalizedOperatorC (hz : ∀ l, z₂ l = starRingEnd ℂ (z l))
    (hψ : ∀ v, (ψ₂ v : ℂ) = starRingEnd ℂ (ψ v))
    (hψL : ∀ v, (ψL₂ v : ℂ) = starRingEnd ℂ (ψL v)) (cf : Bool × Bool → ℂ)
    (k : Fin (n + 1) → ZMod K) :
    (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z ψ cf k).map (starRingEnd ℂ) =
      chartPenalizedOperatorC (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ L ℓ₁ β₁ M J sc
        (Γ.map (starRingEnd ℂ)) π ψL₂ z₂ ψ₂ (fun x ↦ starRingEnd ℂ (cf x)) k := by
  have hz' : (fun l ↦ starRingEnd ℂ (z l)) = z₂ := funext fun l ↦ (hz l).symm
  have hm := map_conj_fineMeans (s := s) β₁ π ψL ψ hψ hψL
  rw [chartPenalizedOperatorC, chartPenalizedOperatorC, map_conj_chartBlockedChamberDiracC, hz',
    hm.1, hm.2]

/-- **Complex conjugation of the weakened mean field** (NLM1's `H_k(s'', B)`): `conj H(t)` is the
weakened mean field of the conjugate spin matrices at the conjugate data and parameters (the
coefficients `a b` are real). -/
theorem map_conj_weakenedMeanField (hz : ∀ l, z₂ l = starRingEnd ℂ (z l))
    (hψ : ∀ v, (ψ₂ v : ℂ) = starRingEnd ℂ (ψ v))
    (hψL : ∀ v, (ψL₂ v : ℂ) = starRingEnd ℂ (ψL v)) (t : κ' → ℂ) {t₂ : κ' → ℂ}
    (ht : ∀ c, t₂ c = starRingEnd ℂ (t c)) :
    (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ t).map (starRingEnd ℂ) =
      weakenedMeanField (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p L ℓ₁ β₁ M sc
        (Γ.map (starRingEnd ℂ)) X' π ψL₂ a b z₂ ψ₂ t₂ := by
  have hc : (fun x : Bool × Bool ↦ starRingEnd ℂ ((fun _ ↦ ((a * b : ℝ) : ℂ)) x)) =
      fun _ ↦ ((a * b : ℝ) : ℂ) := funext fun _ ↦ Complex.conj_ofReal _
  have hR : (fun k ↦ (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π
      ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (starRingEnd ℂ)) =
      chartPenalizedOperatorC (K := K) (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ L ℓ₁ β₁ M
        (3 * (sc / (L * ℓ₁)) / 2) sc (Γ.map (starRingEnd ℂ)) π ψL₂ z₂ ψ₂
        (fun _ ↦ ((a * b : ℝ) : ℂ)) := funext fun k ↦ by
    rw [map_conj_chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M _ sc Γ π ψL z ψ hz hψ hψL, hc]
  have hK : (fun Z ↦ (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
      (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ fun _ ↦
        ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ fun _ ↦ ((a * b : ℝ) : ℂ)) X' Z).map
        (starRingEnd ℂ)) =
      perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ L ℓ₁ β₁ M
          (3 * (sc / (L * ℓ₁)) / 2) sc (Γ.map (starRingEnd ℂ)) π ψL₂ z₂ ψ₂ fun _ ↦
            ((a * b : ℝ) : ℂ))
        (penalizedOperatorC (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p β₁ M
          (Γ.map (starRingEnd ℂ)) π ψL₂ z₂ ψ₂ fun _ ↦ ((a * b : ℝ) : ℂ)) X' := funext fun Z ↦ by
    rw [map_conj_perturbedPolymerKernel, hR, map_conj_penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ
      hz hψ hψL, hc]
  have ht' : (fun c ↦ starRingEnd ℂ (t c)) = t₂ := funext fun c ↦ (ht c).symm
  rw [weakenedMeanField, weakenedMeanField, map_conj_ofReal_smul, Matrix.map_mul,
    map_conj_weakenedSum, hK, ht', map_conj_blockLiftUnits _ hψ]

omit [Fintype s] [DecidableEq s] in
/-- **FBM1's coarse penalty inverse at `y = 0` of the conjugates**: its coefficients
`(b + b_L [σ = 1])⁻¹` are real. -/
theorem map_conj_coarsePenaltyInverse_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S P : Matrix ι ι ℂ) (b' c' : ℝ) :
    (coarsePenaltyInverse S P b' c' 0).map (starRingEnd ℂ) =
      coarsePenaltyInverse (S.map (starRingEnd ℂ)) (P.map (starRingEnd ℂ)) b' c' 0 := by
  have h1 : ∀ x, starRingEnd ℂ (coarsePenaltyCoeff b' c' 0 x)⁻¹ =
      (coarsePenaltyCoeff b' c' 0 x)⁻¹ := fun x ↦ by
      rw [map_inv₀]
      congr 1
      simp only [coarsePenaltyCoeff, neg_zero, ite_self, Complex.ofReal_zero, zero_mul, add_zero,
        map_add, Complex.conj_ofReal]
      split_ifs <;> simp
  rw [coarsePenaltyInverse, coarsePenaltyInverse]
  ext i j
  simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hp := congrFun (congrFun (map_conj_penaltyPiece S 1 P x) i) j
  rw [map_apply, Matrix.map_one _ (map_zero _) (map_one _)] at hp
  rw [hp, h1]

/-- **Complex conjugation of the weakened coarse covariance** (NLM1's `Γ_k(s'', B)`): `conj Γ(t)`
is the weakened coarse covariance of the conjugate spin matrices at the conjugate data and
parameters (FBM1's coefficients at `y = 0` are real, `conj_blockPenaltyCoeffs_zero`). -/
theorem map_conj_weakenedCovariance (hz : ∀ l, z₂ l = starRingEnd ℂ (z l))
    (hψ : ∀ v, (ψ₂ v : ℂ) = starRingEnd ℂ (ψ v))
    (hψL : ∀ v, (ψL₂ v : ℂ) = starRingEnd ℂ (ψL v)) (t : κ' → ℂ) {t₂ : κ' → ℂ}
    (ht : ∀ c, t₂ c = starRingEnd ℂ (t c)) :
    (weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ t).map (starRingEnd ℂ) =
      weakenedCovariance (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p L ℓ₁ β₁ M sc
        (Γ.map (starRingEnd ℂ)) X' π ψL₂ a b c z₂ ψ₂ t₂ := by
  have hc : (fun x : Bool × Bool ↦ starRingEnd ℂ (blockPenaltyCoeffs a b c 0 x)) =
      blockPenaltyCoeffs a b c 0 := funext (conj_blockPenaltyCoeffs_zero a b c)
  have hB : (coarsePenaltyInverse ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c
      0).map (starRingEnd ℂ) = coarsePenaltyInverse ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ
        Γ.map (starRingEnd ℂ)) (blockMeanUnits (s := s) π ψL₂) b c 0 := by
    rw [map_conj_coarsePenaltyInverse_zero, map_conj_one_kronecker_of,
      map_conj_blockMeanUnits π ψL ψL₂ hψL]
  have hR : (fun k ↦ (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π
      ψL z ψ (blockPenaltyCoeffs a b c 0) k).map (starRingEnd ℂ)) =
      chartPenalizedOperatorC (K := K) (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ L ℓ₁ β₁ M
        (3 * (sc / (L * ℓ₁)) / 2) sc (Γ.map (starRingEnd ℂ)) π ψL₂ z₂ ψ₂
        (blockPenaltyCoeffs a b c 0) := funext fun k ↦ by
    rw [map_conj_chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M _ sc Γ π ψL z ψ hz hψ hψL, hc]
  have hK : (fun Z ↦ (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
      (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ
        (blockPenaltyCoeffs a b c 0))
      (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (blockPenaltyCoeffs a b c 0)) X' Z).map
        (starRingEnd ℂ)) =
      perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ L ℓ₁ β₁ M
          (3 * (sc / (L * ℓ₁)) / 2) sc (Γ.map (starRingEnd ℂ)) π ψL₂ z₂ ψ₂
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p β₁ M
          (Γ.map (starRingEnd ℂ)) π ψL₂ z₂ ψ₂ (blockPenaltyCoeffs a b c 0)) X' :=
    funext fun Z ↦ by
      rw [map_conj_perturbedPolymerKernelSym, hR, map_conj_penalizedOperatorC γ w ρ p β₁ M Γ π ψL
        z ψ hz hψ hψL, hc]
  have ht' : (fun c ↦ starRingEnd ℂ (t c)) = t₂ := funext fun c ↦ (ht c).symm
  rw [weakenedCovariance, weakenedCovariance, Matrix.map_add _ (map_add _)]
  simp only [Matrix.map_mul]
  rw [hB, map_conj_blockAverageUnits _ hψ, map_conj_weakenedSum, hK, ht', map_conj_ofReal_smul,
    map_conj_blockLiftUnits _ hψ]

omit [Fintype κ'] in
/-- **Complex conjugation of the local Dirac primitives** (NLM1's `M_k(X, B)`): `conj M(Z)` is
the primitive of the conjugate spin matrices at the conjugate data. -/
theorem map_conj_weakenedDiracPrimitive (hz : ∀ l, z₂ l = starRingEnd ℂ (z l))
    (hψ : ∀ v, (ψ₂ v : ℂ) = starRingEnd ℂ (ψ v))
    (hψL : ∀ v, (ψL₂ v : ℂ) = starRingEnd ℂ (ψL v)) (Z : Finset κ') :
    (weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ Z).map (starRingEnd ℂ) =
      weakenedDiracPrimitive (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p L ℓ₁ β₁ M sc
        (Γ.map (starRingEnd ℂ)) X' π ψL₂ a b z₂ ψ₂ Z := by
  have hc : (fun x : Bool × Bool ↦ starRingEnd ℂ ((fun _ ↦ ((a * b : ℝ) : ℂ)) x)) =
      fun _ ↦ ((a * b : ℝ) : ℂ) := funext fun _ ↦ Complex.conj_ofReal _
  have hR : (fun k ↦ (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π
      ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (starRingEnd ℂ)) =
      chartPenalizedOperatorC (K := K) (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ L ℓ₁ β₁ M
        (3 * (sc / (L * ℓ₁)) / 2) sc (Γ.map (starRingEnd ℂ)) π ψL₂ z₂ ψ₂
        (fun _ ↦ ((a * b : ℝ) : ℂ)) := funext fun k ↦ by
    rw [map_conj_chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M _ sc Γ π ψL z ψ hz hψ hψL, hc]
  rw [weakenedDiracPrimitive, weakenedDiracPrimitive, map_conj_ofReal_smul, Matrix.map_mul,
    Matrix.map_mul, map_conj_blockAverageUnits _ hψ, map_conj_perturbedPolymerKernelSym, hR,
    map_conj_penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ hz hψ hψL, hc,
    map_conj_blockLiftUnits _ hψ]

/-! ### The reality identities of the families -/

variable {W W' : Matrix s s ℂ}

/-- **The reality identity of the weakened mean field** (reduction of NLM1's
`conj H_k(s̄'', -B̄) = ϰ⁻¹ H_k(s'', B) ϰ`, QED3.tex 31a47c5 l.12366–12370, to the data maps, NOT
the source statement: the identification of the conjugate data of `-B̄` with the data of `B` is
the chamber instance): for a reality matrix `ϰ = W` (`W W' = 1`,
`W γ̄_μ W' = γ_μ`, `W Γ̄ W' = -Γ`, the properties of NLM1's `ϰ = γ₅ 𝖢`, `chamberChargeConj_spec`),
`(1 ⊗ W) conj H(t; z, ψ, ψ_L) (1 ⊗ W') = H(t̄; z̄, ψ̄, ψ̄_L)` (`map_conj_weakenedMeanField`,
`spinConj_weakenedMeanField`, `weakenedMeanField_neg`). -/
theorem spinConj_map_conj_weakenedMeanField (hW : W * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hz : ∀ l, z₂ l = starRingEnd ℂ (z l))
    (hψ : ∀ v, (ψ₂ v : ℂ) = starRingEnd ℂ (ψ v))
    (hψL : ∀ v, (ψL₂ v : ℂ) = starRingEnd ℂ (ψL v)) (t : κ' → ℂ) {t₂ : κ' → ℂ}
    (ht : ∀ c, t₂ c = starRingEnd ℂ (t c)) :
    ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W) *
        (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ t).map (starRingEnd ℂ) *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W') =
      weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL₂ a b z₂ ψ₂ t₂ := by
  have hγ' : (fun μ ↦ W * (γ μ).map (starRingEnd ℂ) * W') = γ := funext hγ
  rw [map_conj_weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ hz hψ hψL t ht,
    spinConj_weakenedMeanField _ w ρ p L ℓ₁ β₁ M sc _ X' π ψL₂ a b z₂ ψ₂ hW t₂, hγ', hΓ,
    weakenedMeanField_neg]

/-- **The reality identity of the weakened coarse covariance** (reduction of NLM1's
`conj Γ_k(s̄'', -B̄) = ϰ⁻¹ Γ_k(s'', B) ϰ`, QED3.tex 31a47c5 l.12371–12372, to the data maps):
under the hypotheses of `spinConj_map_conj_weakenedMeanField`,
`(1 ⊗ W) conj Γ(t; z, ψ, ψ_L) (1 ⊗ W') = Γ(t̄; z̄, ψ̄, ψ̄_L)`. -/
theorem spinConj_map_conj_weakenedCovariance (hW : W * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hz : ∀ l, z₂ l = starRingEnd ℂ (z l))
    (hψ : ∀ v, (ψ₂ v : ℂ) = starRingEnd ℂ (ψ v))
    (hψL : ∀ v, (ψL₂ v : ℂ) = starRingEnd ℂ (ψL v)) (t : κ' → ℂ) {t₂ : κ' → ℂ}
    (ht : ∀ c, t₂ c = starRingEnd ℂ (t c)) :
    ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W) *
        (weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ t).map (starRingEnd ℂ) *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W') =
      weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL₂ a b c z₂ ψ₂ t₂ := by
  have hγ' : (fun μ ↦ W * (γ μ).map (starRingEnd ℂ) * W') = γ := funext hγ
  rw [map_conj_weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ hz hψ hψL t ht,
    spinConj_weakenedCovariance _ w ρ p L ℓ₁ β₁ M sc _ X' π ψL₂ a b c z₂ ψ₂ hW t₂, hγ', hΓ,
    weakenedCovariance_neg]

omit [Fintype κ'] in
/-- **The reality identity of the local Dirac primitives** (reduction of NLM1's "the kernel
`M_k(X, B)` obeys the corresponding identity", QED3.tex 31a47c5 l.12378–12379, to the data
maps): under the hypotheses of `spinConj_map_conj_weakenedMeanField`,
`(1 ⊗ W) conj M(Z; z, ψ, ψ_L) (1 ⊗ W') = M(Z; z̄, ψ̄, ψ̄_L)`. -/
theorem spinConj_map_conj_weakenedDiracPrimitive (hW : W * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hz : ∀ l, z₂ l = starRingEnd ℂ (z l))
    (hψ : ∀ v, (ψ₂ v : ℂ) = starRingEnd ℂ (ψ v))
    (hψL : ∀ v, (ψL₂ v : ℂ) = starRingEnd ℂ (ψL v)) (Z : Finset κ') :
    ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W) *
        (weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ Z).map (starRingEnd ℂ) *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W') =
      weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL₂ a b z₂ ψ₂ Z := by
  have hγ' : (fun μ ↦ W * (γ μ).map (starRingEnd ℂ) * W') = γ := funext hγ
  rw [map_conj_weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ hz hψ hψL Z,
    spinConj_weakenedDiracPrimitive _ w ρ p L ℓ₁ β₁ M sc _ X' π ψL₂ a b z₂ ψ₂ hW Z, hγ', hΓ,
    weakenedDiracPrimitive_neg]

end Operators

end AffineSignedPerm
