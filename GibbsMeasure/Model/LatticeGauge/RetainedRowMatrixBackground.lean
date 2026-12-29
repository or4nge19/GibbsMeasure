/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedRowMatrixLineSum
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormPointwise

/-!
# The retained rows at a background as rows of the print's line sums, and the print's `H` on them

On the finest torus of the tower (the print's operators are on `Ω₀` with Dirichlet conditions,
T. Bałaban, CMP 99 (1985), 389, p. 417), at EVERY background `U`: the matrix `Q̂(U)` of the
block-sum averages on the retained rows (`retainedRowMatrix`), its row of level `j` multiplied by
`L^{d (K - j)}`, is the submatrix of the matrix `Q` of the line sums on the bonds of the levels
given by its entries (`L^{d j'} Q^B_{K-j'}(U)` at the bond `(j', y, μ)`, a READING of `Q_j(U)` of
(3.15), p. 393) on the rows `retainedLevelBond` and the columns `(l, a) ↦ ((l₋, μ), a)`. Hence a
right inverse `H` of `Q` on the `1`-forms of the torus (the print's `H` of (3.126), p. 420, is one
when `Q G Qᴴ` is invertible) gives the right inverse `H₀` of `Q̂(U)`: `H` read on the columns of
the retained rows and the rows of the links, times `diag(L^{d (K - j)})`. This is the bridge from
the print's constrained minimiser on the `1`-forms of the torus (at the depth `k = K`) to the
lift `retainedLift` of the chart.

* `pow_mul_retainedRowMatrix_apply`: the entry form; the level `K - (K - j)` of the bond
  `retainedLevelBond hΩ j b` is transported to `j` (`Nat.sub_sub_self`) and the link
  `towerIndex j (towerCorner j b₋)` is `b₋` (`towerIndex_towerCorner`);
* `diagonal_mul_retainedRowMatrix_eq_submatrix`: the matrix form;
* `retainedRowMatrix_mul_eq_one_of_mul_eq_one`: `Q H = 1` on the `1`-forms of the torus gives
  `Q̂(U) (H.submatrix g f · diag(L^{d (K - j)})) = 1`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.15)–(3.16), p. 393, (3.126), p. 420.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqRetainedRows Multiscale.instDecidableEqLevelBondRows

/-- **The retained rows at a background are rows of the print's line sums, entry by entry** (on
the finest torus; the print's operators are on `Ω₀` with Dirichlet conditions; T. Bałaban,
CMP 99 (1985), 389, (3.15)–(3.16), p. 393, the line sums the carrier's block-sum averages, a
READING of `Q_j(U)`): on a domain sequence, for every real basis `b` of `selfAdjoint A`, every
background `U`, the matrix `Q` of the line sums on the bonds of the levels of depth `K` given by
its entries, every retained row `q = ((j, b′), a)` and every column `(l, a′)`, `L^{d (K - j)}` times
the entry of `Q̂(U) = retainedRowMatrix b contourFamily U (retainedBonds L N K Ω)` is the entry
`((retainedLevelBond hΩ j b′, a), ((l₋, μ), a′))` of `Q`. -/
theorem pow_mul_retainedRowMatrix_apply {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Q : Matrix (Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)))
    (q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) (c : levelCoordIndex ι κ L N K) :
    (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))) *
        retainedRowMatrix b contourFamily U (retainedBonds L N K Ω) q c =
      Q (retainedLevelBond hΩ q.1.1 q.1.2, q.2) ((c.1.site, c.1.dir), c.2) := by
  subst hQ
  obtain ⟨⟨j, s⟩, a⟩ := q
  have hj : (j : ℕ) ≤ K := Nat.le_of_lt_succ j.2
  let f (i : ℕ) : ℂ :=
    ((((L : ℝ) ^ (Fintype.card ι * (K - (j : ℕ)))) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
        (towerBlockSumAverage contourFamily U i)
        (⟨towerIndex L N K i (towerCorner L N K j s.1.site), s.1.dir⟩, a) c : ℝ) : ℂ)
  have hf : f (K - (K - j)) = f j := congrArg f (Nat.sub_sub_self hj)
  simpa only [f, towerIndex_towerCorner hj, retainedLevelBond, retainedRowMatrix_apply,
    Matrix.of_apply, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast] using
    hf.symm

/-- **The retained rows at a background are rows of the print's line sums, as matrices** (on
the finest torus; the print's operators are on `Ω₀` with Dirichlet conditions; T. Bałaban,
CMP 99 (1985), 389, (3.15)–(3.16), p. 393): on a domain sequence, for every real basis `b`, every
background `U` and the matrix `Q` of the line sums given by its entries,
`diag(L^{d (K - j)}) Q̂(U)` is the submatrix of `Q` on the rows
`((j, b′), a) ↦ (retainedLevelBond hΩ j b′, a)` and the columns `(l, a′) ↦ ((l₋, μ), a′)`
(`pow_mul_retainedRowMatrix_apply`). -/
theorem diagonal_mul_retainedRowMatrix_eq_submatrix {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Q : Matrix (Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) :
    Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) *
        retainedRowMatrix b contourFamily U (retainedBonds L N K Ω) =
      Q.submatrix
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2))
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) := by
  ext q c
  rw [Matrix.diagonal_mul, Matrix.submatrix_apply]
  exact pow_mul_retainedRowMatrix_apply hΩ b U Q hQ q c

/-- **A right inverse of the print's line sums on the `1`-forms of the torus gives a right inverse
of the retained rows** (on the finest torus; the print's operators are on `Ω₀` with Dirichlet
conditions; at every background `U`; T. Bałaban, CMP 99 (1985), 389, (3.15), p. 393, (3.126),
p. 420): on a domain sequence, for the matrix `Q` of the line sums given by its entries and every
`H` on the `1`-forms of the torus with `Q H = 1` (the print's `H = G Qᴴ (Q G Qᴴ)⁻¹` when `Q G Qᴴ`
is invertible), the matrix `H₀ = H.submatrix g f * diag(L^{d (K - j)})`, `g` the link of a
column and `f = retainedLevelBond` on the rows, is a right inverse of
`Q̂(U) = retainedRowMatrix b contourFamily U (retainedBonds L N K Ω)`. -/
theorem retainedRowMatrix_mul_eq_one_of_mul_eq_one {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Q : Matrix (Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)))
    (H : Matrix (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
      (Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ)
    (hH : Q.submatrix id (Subtype.val : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N
      K))) κ → _) * H = 1) :
    retainedRowMatrix b contourFamily U (retainedBonds L N K Ω) *
      (H.submatrix
        (fun c : levelCoordIndex ι κ L N K ↦
          (⟨((c.1.site, c.1.dir), c.2), Or.inl (mem_univ _)⟩ :
            Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ))
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))) = 1 := by
  let e : levelCoordIndex ι κ L N K ≃
      Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ :=
    { toFun := fun c ↦ ⟨((c.1.site, c.1.dir), c.2), Or.inl (mem_univ _)⟩
      invFun := fun p ↦ (⟨p.1.1.1, p.1.1.2⟩, p.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hf : Function.Injective (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
      (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) := by
    intro q q' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (retainedLevelBond_injective hΩ h.1) h.2
  have h1 : Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) *
      (retainedRowMatrix b contourFamily U (retainedBonds L N K Ω) *
        H.submatrix e (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2))) = 1 := by
    rw [← Matrix.mul_assoc, diagonal_mul_retainedRowMatrix_eq_submatrix hΩ b U Q hQ]
    have hs : Q.submatrix
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2))
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) =
        (Q.submatrix id (Subtype.val : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N
          K))) κ → _)).submatrix
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) e := rfl
    rw [hs, ← Matrix.submatrix_mul _ _ _ e _ e.bijective, hH, Matrix.submatrix_one _ hf]
  rw [← Matrix.mul_assoc]
  exact mul_eq_one_comm.1 h1

end LatticeGauge
