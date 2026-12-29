/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityRecursion

/-!
# The link fluctuations of basis coordinates at one more level of the photon tower

The basis coordinates `z` of a tower of `k + 1` levels above `(ℤ/N)^ι` are those of its top
level, `z₀`, and those of the tower of `k` levels above `(ℤ/L N)^ι`, `z'`
(`towerBasisIndexSuccEquiv`). The carrier states the corresponding splitting for the tower FIELD
(`towerFieldOfBasis_succ`). This file states it for the link FLUCTUATIONS `E z`
(`towerFluctOfBasis`), as a tower fluctuation `i ↦ l ↦ (E z)(i, l)`, the argument of the
operators of the tower:

* `LatticeGauge.Abelian.head_towerFluctOfBasis_succ`: its top step is the top slice `E₀ z₀`
  (`sliceBasis N b *ᵥ z₀`);
* `LatticeGauge.Abelian.tail_towerFluctOfBasis_succ`: the steps below are the link fluctuations
  of `z'` on the tower above `(ℤ/L N)^ι`;
* `LatticeGauge.Abelian.towerFieldOfBasis_succ_of_head_tail`: the splitting of the tower field
  read through the two.

## References

* [TP1] *Terminal measure and pressure* (`TPM1.tex` of the paper host), §3.1,
  eq:term-downward-recursion.
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge LatticeGauge.Abelian

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ]
  (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))

/-- **The top step of the link fluctuations of basis coordinates**: if `z` has the top
coordinates `z₀`, the top step of `E z` is the top slice `E₀ z₀` on the links of
`(ℤ/L N)^ι`. -/
theorem head_towerFluctOfBasis_succ (k N : ℕ) [NeZero N]
    (z : TowerBasisIndex ι L κ N (k + 1) → ℝ)
    (z₀ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℝ)
    (h₀ : ∀ c, z (towerBasisIndexSuccEquiv ι L κ k N (.inl c)) = z₀ c) :
    TowerFluct.head (fun i l ↦ towerFluctOfBasis ι L b (k + 1) N z ⟨i, l⟩ :
        TowerFluct ι L N (k + 1)) = sliceBasis N b *ᵥ z₀ := by
  funext l
  simp only [TowerFluct.head, towerFluctOfBasis]
  congr 1
  funext c
  exact h₀ c

/-- **The steps below the top of the link fluctuations of basis coordinates**: if `z` has the
coordinates `z'` below its top level, the steps of `E z` below the top are the link fluctuations
`E z'` of the tower of `k` levels above `(ℤ/L N)^ι`, relabelled. -/
theorem tail_towerFluctOfBasis_succ (k N : ℕ) [NeZero N]
    (z : TowerBasisIndex ι L κ N (k + 1) → ℝ) (z' : TowerBasisIndex ι L κ (L * N) k → ℝ)
    (h₁ : ∀ d, z (towerBasisIndexSuccEquiv ι L κ k N (.inr d)) = z' d) :
    TowerFluct.tail (fun i l ↦ towerFluctOfBasis ι L b (k + 1) N z ⟨i, l⟩ :
        TowerFluct ι L N (k + 1)) =
      fun i l ↦ towerFluctOfBasis ι L b k (L * N) z' ⟨i, l⟩ := by
  funext i l
  simp only [TowerFluct.tail, towerFluctOfBasis]
  have key := linkTransport_sliceBasis_mulVec b (towerSize_succ' (L := L) (N := N) i)
    (towerSize_succ' (L := L) (N := N) (i + 1)) (fun c ↦ z ⟨i.succ, c⟩)
  refine (congrFun key l).trans ?_
  congr 1
  funext c
  exact h₁ ⟨i, c⟩

/-- **The splitting of the tower field, read through the head and the tail of the link
fluctuations**: `A_0^↓(A, E z)` is the tower field of `k` levels above `(ℤ/L N)^ι` at the
terminal field `A^min(A) + Sq (E z)_head` and the fluctuations `(E z)_tail`, relabelled; with
`head_towerFluctOfBasis_succ` and `tail_towerFluctOfBasis_succ` this is
`towerFieldOfBasis_succ`. -/
theorem towerFieldOfBasis_succ_of_head_tail (k N : ℕ) [NeZero N]
    (A : LatticeLink (ι → ZMod N) ι → ℝ) (z : TowerBasisIndex ι L κ N (k + 1) → ℝ) :
    towerFieldOfBasis ι L b (k + 1) N A z =
      linkTransport (towerSize_succ' k).symm (towerField ι L k (L * N)
        (blockMinimizer L N k A + sliceSqrt ι L N k *ᵥ TowerFluct.head
          (fun i l ↦ towerFluctOfBasis ι L b (k + 1) N z ⟨i, l⟩ : TowerFluct ι L N (k + 1)))
        (TowerFluct.tail
          (fun i l ↦ towerFluctOfBasis ι L b (k + 1) N z ⟨i, l⟩ : TowerFluct ι L N (k + 1)))) :=
  rfl

end LatticeGauge.Abelian

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Abelian.head_towerFluctOfBasis_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.head_towerFluctOfBasis_succ

/-- info:
'LatticeGauge.Abelian.tail_towerFluctOfBasis_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.tail_towerFluctOfBasis_succ

/-- info:
'LatticeGauge.Abelian.towerFieldOfBasis_succ_of_head_tail'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.towerFieldOfBasis_succ_of_head_tail
