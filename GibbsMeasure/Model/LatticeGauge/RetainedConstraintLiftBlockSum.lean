/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintLift

/-!
# The rows of the averages on a lift, in the block-sum form, at every background

T. Bałaban, CMP 102 (1985), 277, (45), p. 285, first clause (`L^{j'} η Q_{j'} H B = B` on the
retained rows), read in the block-sum form of the carrier: the row `(j, c)` of a field `X` is
`Q^B_j(U)(ℜ X)(c) + i Q^B_j(U)(ℑ X)(c)` (`towerBlockSumAverage`, a READING of `Q_j(U)` of
T. Bałaban, CMP 99 (1985), 389, (3.15), p. 393). At EVERY background `U` (no hypothesis on `U`):

* `toLin_retainedRowMatrix_apply`: `Matrix.toLin` of the rows `Q̂(U) = retainedRowMatrix b F U R`
  in the complex bases `levelComplexBasis b K`, `retainedRowBasis b R` is the block-sum form;
* `towerBlockSumAverage_retainedLift_add_I_smul_eq`: for every right inverse `H₀` of `Q̂(U)`,
  the lift `retainedLift S b R H₀` satisfies the block-sum form of the first clause of (45):
  `Q^B_j(U)(ℜ (H w))(c) + i Q^B_j(U)(ℑ (H w))(c) = w(j, c)` on every scaled space `ScaledSup S`.

The derivative form `Φ′_U(0) (H w) = w` is `exists_fderiv_structureNewCoordC_retainedLift`, at
the backgrounds of `TowerLoopsNear` only; the block-sum form needs no hypothesis on `U`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.14)–(3.15), p. 393.
* T. Bałaban, *The variational problem and background fields in renormalization group method
  for lattice gauge theories*, Comm. Math. Phys. 102 (1985), 277–309, (44)–(46), p. 285.
-/

@[expose] public section

open scoped Matrix

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqRetainedRows

/-- **The rows `Q̂(U)` read a field through the block-sum averages of its real and imaginary
parts**, at every background `U`: for every family `R` of links of the levels and every field `X`
of the finest torus, the row `(j, c)` of
`Matrix.toLin (levelComplexBasis b K) (retainedRowBasis b R) (retainedRowMatrix b F U R) X` is
`Q^B_j(U)(ℜ X)(c) + i Q^B_j(U)(ℑ X)(c)`. Proof: in the coordinates of
`Module.Basis.ofSelfAdjoint b` (`x ↦ b.repr (ℜ x) + i b.repr (ℑ x)`) both sides are the real
matrix of `Q^B_j(U)` in the bases `levelBasis b K`, `levelBasis b j` applied to the coordinates of
`ℜ X` plus `i` times the same at `ℑ X` (`LinearMap.toMatrix_mulVec_repr`). -/
theorem toLin_retainedRowMatrix_apply (b : Module.Basis κ ℝ (selfAdjoint A))
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {N K : ℕ} [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (j : Fin (K + 1)) (c : R j) :
    Matrix.toLin (levelComplexBasis b K) (retainedRowBasis b R) (retainedRowMatrix b F U R) X j c =
      ((towerBlockSumAverage F U j (fun l ↦ realPart (X l)) c.1 : selfAdjoint A) : A) +
        Complex.I • ((towerBlockSumAverage F U j (fun l ↦ imaginaryPart (X l)) c.1 :
          selfAdjoint A) : A) := by
  refine b.ofSelfAdjoint.repr.injective (Finsupp.ext fun a ↦ ?_)
  have h1 := LinearMap.toMatrix_mulVec_repr (levelComplexBasis b K) (retainedRowBasis b R)
    (Matrix.toLin (levelComplexBasis b K) (retainedRowBasis b R) (retainedRowMatrix b F U R)) X
  rw [LinearMap.toMatrix_toLin] at h1
  have hL : b.ofSelfAdjoint.repr (Matrix.toLin (levelComplexBasis b K) (retainedRowBasis b R)
      (retainedRowMatrix b F U R) X j c) a =
      (retainedRowMatrix b F U R *ᵥ ⇑((levelComplexBasis b K).repr X)) (⟨j, c⟩, a) := by
    rw [h1]
    exact (retainedRowBasis_repr_apply b R _ (⟨j, c⟩, a)).symm
  have hr := congrFun (LinearMap.toMatrix_mulVec_repr (levelBasis b K) (levelBasis b j)
    (towerBlockSumAverage F U j) (fun l ↦ realPart (X l))) (c.1, a)
  have hi := congrFun (LinearMap.toMatrix_mulVec_repr (levelBasis b K) (levelBasis b j)
    (towerBlockSumAverage F U j) (fun l ↦ imaginaryPart (X l))) (c.1, a)
  simp only [levelBasis_repr_apply] at hr hi
  rw [hL, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Module.Basis.ofSelfAdjoint_repr_coe, Module.Basis.ofSelfAdjoint_repr_coe, ← hr, ← hi]
  simp only [Matrix.mulVec, dotProduct, retainedRowMatrix_apply, levelComplexBasis_repr_apply,
    Module.Basis.ofSelfAdjoint_repr_apply, levelBasis_repr_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  ring

/-- **The first clause of (45) in the block-sum form for the lift of a right inverse of `Q̂(U)`**
(T. Bałaban, CMP 102 (1985), 277, (45), p. 285, `L^{j'} η Q_{j'} H B = B` on the retained rows,
in the variable `Z = η A`; the averages the carrier's block-sum averages, a READING of `Q_j(U)` of
CMP 99 (1985), 389, (3.15)), at EVERY background `U`: for every family `R` of rows, every scaling
`S` of the fields and every matrix `H₀` with `retainedRowMatrix b F U R * H₀ = 1`, the lift
`H = retainedLift S b R H₀` has `Q^B_j(U)(ℜ (H w))(c) + i Q^B_j(U)(ℑ (H w))(c) = w(j, c)` for
every datum `w` and row `(j, c)`. Proof: `toLin_retainedRowMatrix_apply`, `Matrix.toLin_mul_apply`,
`Matrix.toLin_one`. -/
theorem towerBlockSumAverage_retainedLift_add_I_smul_eq [FiniteDimensional ℂ A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (F : (ι → ℤ) → Finset (List (ι × Bool))) {N K : ℕ}
    [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
    (H₀ : Matrix (levelCoordIndex ι κ L N K) ((Σ j : Fin (K + 1), R j) × κ) ℂ)
    (hQH : retainedRowMatrix b F U R * H₀ = 1) (w : (j : Fin (K + 1)) → R j → A)
    (j : Fin (K + 1)) (c : R j) :
    ((towerBlockSumAverage F U j
        (fun l ↦ realPart (ScaledSup.toFun (retainedLift S b R H₀ w) l)) c.1 : selfAdjoint A) :
          A) +
      Complex.I • ((towerBlockSumAverage F U j
        (fun l ↦ imaginaryPart (ScaledSup.toFun (retainedLift S b R H₀ w) l)) c.1 :
          selfAdjoint A) : A) = w j c := by
  refine (toLin_retainedRowMatrix_apply b F U R (ScaledSup.toFun (retainedLift S b R H₀ w)) j
    c).symm.trans ?_
  change Matrix.toLin (levelComplexBasis b K) (retainedRowBasis b R) (retainedRowMatrix b F U R)
    (Matrix.toLin (retainedRowBasis b R) (levelComplexBasis b K) H₀ w) j c = w j c
  rw [← Matrix.toLin_mul_apply, hQH, Matrix.toLin_one, LinearMap.id_apply]

end LatticeGauge

/-- info:
'LatticeGauge.toLin_retainedRowMatrix_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toLin_retainedRowMatrix_apply

/-- info:
'LatticeGauge.towerBlockSumAverage_retainedLift_add_I_smul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerBlockSumAverage_retainedLift_add_I_smul_eq
