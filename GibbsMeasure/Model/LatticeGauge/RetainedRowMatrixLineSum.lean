/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintLift
public import GibbsMeasure.Model.LatticeGauge.TowerLineLift

/-!
# The retained rows at the trivial field as rows of the line-sum matrix

On the finest torus of the tower (the print's operators are on `Ω₀` with Dirichlet conditions,
T. Bałaban, CMP 99 (1985), 389, p. 417), at `U = 1` only: the matrix `Q̂(1)` of the block-sum
averages on the retained rows (`retainedRowMatrix`), its row of level `j` multiplied by
`L^{d (K - j)}`, is the submatrix of the line sums `levelLineSumMatrix univ o L K Ω 1` (CMP 99
(3.15)–(3.16), p. 393, at `U = 1`) on the rows `retainedLevelBond` (the corner bond
`(K - j, towerCorner b, μ)` of the retained row `b`) and the columns `(l, a) ↦ ((l₋, μ), a)`.

* `pow_mul_retainedRowMatrix_one_apply`: the entry form, from
  `toMatrix_towerBlockSumAverage_one_mulVec_levelBond` at the bond `retainedLevelBond hΩ j b`,
  whose level `K - (K - j)` is `j` only propositionally (`Nat.sub_sub_self`): the entry is
  transported to the level `j` and the link `towerIndex j (towerCorner j b₋) = b₋`
  (`towerIndex_towerCorner`);
* `diagonal_mul_retainedRowMatrix_one_eq_submatrix`: the matrix form,
  `diag(L^{d (K - j)}) Q̂(1) = 𝒬.submatrix (retainedLevelBond) (l ↦ (l₋, μ))`.

At a background `U ≠ 1` no such identification is made: the line sums `levelLineSumMatrix … U`
are another operator there.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.15)–(3.16), p. 393.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqRetainedRows

/-- **The retained rows at the trivial field are rows of the line sums, entry by entry** (on the
finest torus; the print's operators are on `Ω₀` with Dirichlet conditions; at `U = 1` only;
T. Bałaban, CMP 99 (1985), 389, (3.15)–(3.16), p. 393): on a domain sequence, for every real
basis `b` of `selfAdjoint A`, every axial order `o`, every retained row `q = ((j, b′), a)` and
every column `(l, a′)`, `L^{d (K - j)}` times the entry of `Q̂(1) = retainedRowMatrix b
contourFamily 1 (retainedBonds L N K Ω)` is the entry `((retainedLevelBond hΩ j b′, a),
((l₋, μ), a′))` of `levelLineSumMatrix univ o L K Ω 1`. The level `K - (K - j)` of
`toMatrix_towerBlockSumAverage_one_mulVec_levelBond` at that bond is transported to `j`. -/
theorem pow_mul_retainedRowMatrix_one_apply {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (b : Module.Basis κ ℝ (selfAdjoint A)) (o : List ι)
    (q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) (c : levelCoordIndex ι κ L N K) :
    (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))) *
        retainedRowMatrix b contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (retainedBonds L N K Ω) q c =
      Multiscale.levelLineSumMatrix univ o L K Ω 1 (retainedLevelBond hΩ q.1.1 q.1.2, q.2)
        ((c.1.site, c.1.dir), c.2) := by
  obtain ⟨⟨j, s⟩, a⟩ := q
  have hj : (j : ℕ) ≤ K := Nat.le_of_lt_succ j.2
  have hv : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      (((Pi.single c 1 : levelCoordIndex ι κ L N K → ℝ) (⟨r.1.1, r.1.2⟩, r.2) : ℝ) : ℂ)) =
      Pi.single ((c.1.site, c.1.dir), c.2) 1 := by
    funext r
    by_cases hr : r = ((c.1.site, c.1.dir), c.2)
    · subst hr
      simp
    · have hr' : ((⟨r.1.1, r.1.2⟩, r.2) : levelCoordIndex ι κ L N K) ≠ c := by
        rintro rfl
        exact hr rfl
      simp [hr, hr']
  have h := toMatrix_towerBlockSumAverage_one_mulVec_levelBond b o le_rfl Ω univ (Pi.single c 1)
    (retainedLevelBond hΩ j s) a
  rw [hv, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
  let f (i : ℕ) : ℂ :=
    ((((L : ℝ) ^ (Fintype.card ι * (K - (j : ℕ)))) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
        (towerBlockSumAverage contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i)
        (⟨towerIndex L N K i (towerCorner L N K j s.1.site), s.1.dir⟩, a) c : ℝ) : ℂ)
  have hf : f (K - (K - j)) = f j := congrArg f (Nat.sub_sub_self hj)
  simpa only [f, towerIndex_towerCorner hj, retainedLevelBond, retainedRowMatrix_apply,
    Matrix.col_apply, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast] using
    hf.symm.trans h

/-- **The retained rows at the trivial field are rows of the line sums, as matrices** (on the
finest torus; the print's operators are on `Ω₀` with Dirichlet conditions; at `U = 1` only;
T. Bałaban, CMP 99 (1985), 389, (3.15)–(3.16), p. 393): on a domain sequence, for every real
basis `b` and axial order `o`, `diag(L^{d (K - j)}) Q̂(1)` is the submatrix of
`levelLineSumMatrix univ o L K Ω 1` on the rows `((j, b′), a) ↦ (retainedLevelBond hΩ j b′, a)`
and the columns `(l, a′) ↦ ((l₋, μ), a′)` (`pow_mul_retainedRowMatrix_one_apply`). -/
theorem diagonal_mul_retainedRowMatrix_one_eq_submatrix {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (b : Module.Basis κ ℝ (selfAdjoint A)) (o : List ι) :
    Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) *
        retainedRowMatrix b contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (retainedBonds L N K Ω) =
      (Multiscale.levelLineSumMatrix univ o L K Ω 1).submatrix
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2))
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) := by
  ext q c
  rw [Matrix.diagonal_mul, Matrix.submatrix_apply]
  exact pow_mul_retainedRowMatrix_one_apply hΩ b o q c

end LatticeGauge
