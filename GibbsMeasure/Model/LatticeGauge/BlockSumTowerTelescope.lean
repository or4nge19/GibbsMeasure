/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumAverage
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionKernel

/-!
# The tower of block-sum averages through an intermediate level, and CMP 99b (3.80)

Said first: the objects are the carrier's block-sum averages `towerBlockSumAverage F U i` along
the tower of tori (a READING of `Q_j(U)` of T. Bałaban, CMP 99b (1985), (3.15) and the product
(3.78), extract B.md:315, over the block average (0.4) of CMP 109, at any contour choice `F`), on
Hermitian fields. The identities are exact; no smallness is assumed. Indices are the carrier's:
the level `i` counts from the coarsest torus, `j = K - i` blockings; the step from level `n + 1`
to level `n` is taken at the averaged field `Ū^{n+1}` (`levelFieldN`), the print's `Ū^{K-n-1}`.

* `levelFieldN_levelFieldN`: the averaged fields of the tower rooted at the averaged field of
  level `t` are the averaged fields of the levels `j ≤ t`;
* `towerBlockSumAverage_eq_comp`: `Q_i(U) = Q^{(t)}_i(Ū^t) ∘ Q_t(U)` for `i ≤ t ≤ K`, the product
  (3.78) cut at an intermediate level;
* `towerBlockSumAverage_sub_apply_eq_sum`: CMP 99b (3.80) (extract B.md:333) as an identity at
  two fine fields `U₀` (the print's `U`) and `U₁` (the print's `U' U`):
  `Q_i(U₁) Y - Q_i(U₀) Y = ∑_{n=i}^{K-1} Q^{(n)}_i(Ū₀^n) (D_n (Q_{n+1}(U₁) Y))`,
  `D_n = Q^B(Ū₁^{n+1}) - Q^B(Ū₀^{n+1})`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N : ℕ}

/-- Said first: a fact of the carrier's averaged fields `levelFieldN` (the block average (0.4) of
CMP 109 iterated, a READING of the print's `Ū^n` over CMP 98 (42)); no printed counterpart.

**The averaged fields of a tower rooted at an averaged field**, at depth `t + n`: the averaged
fields of levels `j ≤ t` of the tower of depth `t` rooted at `Ū^t(U)` are those of `U`. -/
theorem levelFieldN_levelFieldN_add (t n : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (t + n))) ι → unitary A) {j : ℕ} (hj : j ≤ t) :
    levelFieldN A L N t (levelFieldN A L N (t + n) U t) j = levelFieldN A L N (t + n) U j := by
  induction n with
  | zero =>
    change levelFieldN A L N t (levelFieldN A L N t U t) j = levelFieldN A L N t U j
    rw [levelFieldN_self]
  | succ n ih =>
    change levelFieldN A L N t (levelFieldN A L N (t + n + 1) U t) j =
      levelFieldN A L N (t + n + 1) U j
    rw [levelFieldN_succ_of_le (t + n) U (show t ≤ t + n by omega),
      levelFieldN_succ_of_le (t + n) U (show j ≤ t + n by omega)]
    exact ih _

/-- Said first: a fact of the carrier's averaged fields `levelFieldN` (a READING of the print's
`Ū^n`); no printed counterpart.

**The averaged fields of a tower rooted at an averaged field**: for `j ≤ t ≤ K`, the averaged
field of level `j` of the tower of depth `t` rooted at `Ū^t(U)` is `Ū^j(U)`. -/
theorem levelFieldN_levelFieldN {K t : ℕ} (htK : t ≤ K)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ} (hj : j ≤ t) :
    levelFieldN A L N t (levelFieldN A L N K U t) j = levelFieldN A L N K U j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le htK
  exact levelFieldN_levelFieldN_add t n U hj

variable [NeZero L] [NeZero N] (F : (ι → ℤ) → Finset (List (ι × Bool)))

/-- Said first: about the carrier's block-sum averages along the tower (a READING of the print's
`Q_j(U)` and of the product (3.78), CMP 99b extract B.md:315), at any contour choice; exact.

**The tower through an intermediate level**: for `i ≤ t ≤ K`, the block-sum average of level `i`
is the average of level `i` of the tower of depth `t` rooted at the averaged field `Ū^t(U)`,
composed with the block-sum average of level `t`: `Q_i(U) = Q^{(t)}_i(Ū^t) ∘ Q_t(U)`. -/
theorem towerBlockSumAverage_eq_comp {K t : ℕ} (htK : t ≤ K)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hit : i ≤ t) :
    towerBlockSumAverage F U i =
      towerBlockSumAverage F (levelFieldN A L N K U t) i ∘ₗ towerBlockSumAverage F U t := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hit
  induction d generalizing i with
  | zero =>
    have h : t = i := by omega
    subst h
    rw [towerBlockSumAverage_self, LinearMap.id_comp]
  | succ d ih =>
    have hit' : i < t := by omega
    have hiK : i < K := by omega
    have hih := ih (i := i + 1) (by omega) (by omega)
    rw [towerBlockSumAverage_of_lt F U hiK,
      towerBlockSumAverage_of_lt F (levelFieldN A L N K U t) hit', hih,
      levelFieldN_levelFieldN htK U (show i + 1 ≤ t by omega)]
    rfl

/-- Said first: about the carrier's block-sum averages along the tower (a READING of the print's
`Q_j(U)` over the block average (0.4) of CMP 109), at any contour choice, on Hermitian fields; an
exact identity at two fine fields, with no smallness; the print's `U` is `U₀`, its `U' U` is `U₁`,
and its `F₂(B_n) = Q(Ū'^n Ū^n) - Q(Ū^n)` is the difference of the one-step averages at the
averaged fields of `U₁` and `U₀`.

**CMP 99b (3.80), the telescoping of the tower** (extract B.md:333): for `i ≤ K` and every fine
field `Y`, `Q_i(U₁) Y - Q_i(U₀) Y` is the sum over the levels `i ≤ n < K` of
`Q^{(n)}_i(Ū₀^n) ((Q^B(Ū₁^{n+1}) - Q^B(Ū₀^{n+1})) (Q_{n+1}(U₁) Y))`, the average of level `i` of
the tower rooted at `Ū₀^n` applied to the difference of the steps at level `n`. -/
theorem towerBlockSumAverage_sub_apply_eq_sum {K : ℕ}
    (U₀ U₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hiK : i ≤ K)
    (Y : FineField ι A L N K) :
    towerBlockSumAverage F U₁ i Y - towerBlockSumAverage F U₀ i Y =
      ∑ n ∈ Finset.Ico i K, towerBlockSumAverage F (levelFieldN A L N K U₀ n) i
        (stepBlockSumAverage (L := L) (M := towerSize L N n) F (levelFieldN A L N K U₁ (n + 1))
            (towerBlockSumAverage F U₁ (n + 1) Y) -
          stepBlockSumAverage (L := L) (M := towerSize L N n) F (levelFieldN A L N K U₀ (n + 1))
            (towerBlockSumAverage F U₁ (n + 1) Y)) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hiK
  induction d generalizing i with
  | zero =>
    have h : K = i := by omega
    subst h
    rw [towerBlockSumAverage_self, towerBlockSumAverage_self, sub_self, Finset.Ico_self,
      Finset.sum_empty]
  | succ d ih =>
    have hiK' : i < K := by omega
    have hih := ih (i := i + 1) (by omega) (by omega)
    rw [Finset.sum_eq_sum_Ico_succ_bot hiK', towerBlockSumAverage_apply_of_lt F U₁ hiK',
      towerBlockSumAverage_apply_of_lt F U₀ hiK', towerBlockSumAverage_self, LinearMap.id_apply]
    have hsum : ∑ n ∈ Finset.Ico (i + 1) K, towerBlockSumAverage F (levelFieldN A L N K U₀ n) i
        (stepBlockSumAverage (L := L) (M := towerSize L N n) F (levelFieldN A L N K U₁ (n + 1))
            (towerBlockSumAverage F U₁ (n + 1) Y) -
          stepBlockSumAverage (L := L) (M := towerSize L N n) F (levelFieldN A L N K U₀ (n + 1))
            (towerBlockSumAverage F U₁ (n + 1) Y)) =
        stepBlockSumAverage (L := L) (M := towerSize L N i) F (levelFieldN A L N K U₀ (i + 1))
          (towerBlockSumAverage F U₁ (i + 1) Y - towerBlockSumAverage F U₀ (i + 1) Y) := by
      rw [hih]
      refine (Finset.sum_congr rfl fun n hn ↦ ?_).trans (map_sum (stepBlockSumAverage (L := L)
        (M := towerSize L N i) F (levelFieldN A L N K U₀ (i + 1))) _ _).symm
      have hin : i < n := by
        have := (Finset.mem_Ico.1 hn).1
        omega
      have hnK : n ≤ K := (Finset.mem_Ico.1 hn).2.le
      rw [towerBlockSumAverage_apply_of_lt F (levelFieldN A L N K U₀ n) hin,
        levelFieldN_levelFieldN hnK U₀ (show i + 1 ≤ n by omega)]
    have hm : stepBlockSumAverage (L := L) (M := towerSize L N i) F (levelFieldN A L N K U₀ (i + 1))
        (towerBlockSumAverage F U₁ (i + 1) Y - towerBlockSumAverage F U₀ (i + 1) Y) =
        stepBlockSumAverage (L := L) (M := towerSize L N i) F (levelFieldN A L N K U₀ (i + 1))
            (towerBlockSumAverage F U₁ (i + 1) Y) -
          stepBlockSumAverage (L := L) (M := towerSize L N i) F (levelFieldN A L N K U₀ (i + 1))
            (towerBlockSumAverage F U₀ (i + 1) Y) := map_sub _ _ _
    rw [hsum, hm]
    abel

end LatticeGauge
