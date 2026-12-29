/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumCompare

/-!
# Locality of the block-sum averages in the background

Said first: about the carrier's one-step block-sum average `Q^B(V) = q(V) - D(V̄) Λ(V)` (a READING
of the linear part of the new average of T. Bałaban, CMP 98 (1985), 17, (89), over the block
average (0.4) of CMP 109), on HERMITIAN fields. The print states the support of (124) in the field
(`stepBlockSumAverage_congr`).

RV152-d. The support in the background is printed for the average itself (CMP 98 p. 34:
"involves only the gauge fields U_{1,b}, U_{0,b} at bonds b ⊂ B^k(c₋) ∪ B^k(c₊)") and was on the
carrier before this round for the continued chart at every depth
(towerNewCoordC_apply_congr_of_towerIndex). New here: the same for the linear operator Q^B, with no
regularity of the background, for one step and for the tower at depth one. The form at every
depth for the linear operator is not stated.

* `pathHolonomyDeriv_congr_background`: the linearised transport reads the background only on the
  links of its path;
* `stepContourPotential_congr_background`: the contour potential of a block reads the background
  only on the links with both ends in the block;
* `stepBlockSumAverage_apply_congr_background`: **the row `c` of one step reads the background
  only on the links with both ends in the two blocks of `c`**;
* `towerBlockSumAverage_apply_congr_background_of_succ`: the same for the rows of the level one
  blocking below the finest one (depth one), where the tower is one step at the fine field
  (`towerBlockSumAverage_apply_eq_stepBlockSumAverage_of_succ`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Path

variable {X : Type*} [AddGroup X] (e : ι → X)

omit [Fintype ι] [LinearOrder ι] in
/-- **Locality of the linearised transport in the background**: `h_w(Y)` at the background `W`
depends only on `W` on the links of the path. -/
theorem pathHolonomyDeriv_congr_background (Y : LatticeLink X ι → selfAdjoint A)
    {W W' : LatticeLink X ι → unitary A} {x : X} {w : List (ι × Bool)}
    (h : ∀ l ∈ pathLinks e x w, W l = W' l) :
    pathHolonomyDeriv W e Y x w = pathHolonomyDeriv W' e Y x w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    simp only [pathLinks_cons, List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨h1, h2⟩ := h
    rw [pathHolonomyDeriv, pathHolonomyDeriv, ih h2]
    clear ih h2
    obtain ⟨μ, _ | _⟩ := s <;> simp_all [stepTransportDeriv, stepTransport, stepLink]

end Path

section Torus

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- **Locality of the contour potential in the background**: `Λ(V) Y (z)` depends only on `V` on
the links with both ends in the block `z` (the contours from its centre stay in it). -/
theorem stepContourPotential_congr_background {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) {V V' : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) {z : ι → ZMod M}
    (h : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z → V l = V' l) :
    stepContourPotential F L M V Y z = stepContourPotential F L M V' Y z := by
  ext
  simp only [stepContourPotential, LinearMap.coe_mk, AddHom.coe_mk, contourAverage]
  refine sum_congr rfl fun n hn ↦ congrArg _ (sum_congr rfl fun Γ hΓ ↦ congrArg _ ?_)
  refine pathHolonomyDeriv_congr_background _ _ fun l hl ↦ ?_
  obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 ((hF n).2 hΓ)
  obtain ⟨h1, h2⟩ := torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hl
  exact h l h1 h2

/-- **Locality of one step of the block-sum average in the background** (the support of CMP 98
(124), read in the background): at every field `Y`, `Q^B(V) Y (c)` depends only on `V` on the
links with both ends in the two blocks of `c`. The coordinate of `c` reads the block average of
`c` (`torusBlockAverageMap_congr`); the gauge direction at `c` reads `V̄(c)` and the contour
potentials of the two blocks (`stepContourPotential_congr_background`). -/
theorem stepBlockSumAverage_apply_congr_background {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) {V V' : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    {c : LatticeLink (ι → ZMod M) ι}
    (h : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → V l = V' l)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) :
    stepBlockSumAverage F V Y c = stepBlockSumAverage F V' Y c := by
  have hM0 : torusBlockAverageMap L M V c = torusBlockAverageMap L M V' c :=
    torusBlockAverageMap_congr h
  have hcoord : (fun Y' ↦ stepCoord L M V Y' c) = fun Y' ↦ stepCoord L M V' Y' c := by
    funext Y'
    have hM : torusBlockAverageMap L M (twistField V Y') c =
        torusBlockAverageMap L M (twistField V' Y') c :=
      torusBlockAverageMap_congr fun l h1 h2 ↦ by simp only [twistField, h l h1 h2]
    simp only [stepCoord, hM, hM0]
  have hq : stepAverageDeriv L M V Y c = stepAverageDeriv L M V' Y c := by
    rw [stepAverageDeriv_apply_eq_fderiv_apply, stepAverageDeriv_apply_eq_fderiv_apply, hcoord]
  have hΛ : ∀ z ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _),
      stepContourPotential F L M V Y z = stepContourPotential F L M V' Y z :=
    fun z hz ↦ stepContourPotential_congr_background hF Y fun l h1 h2 ↦
      h l (h1 ▸ hz) (h2 ▸ hz)
  have hD : gaugeDirection (Pi.single · 1) (torusBlockAverageMap L M V)
      (stepContourPotential F L M V Y) c = gaugeDirection (Pi.single · 1)
        (torusBlockAverageMap L M V') (stepContourPotential F L M V' Y) c := by
    apply Subtype.ext
    rw [coe_gaugeDirection_apply, coe_gaugeDirection_apply, hM0,
      hΛ c.site (mem_insert_self _ _),
      hΛ (c.target (Pi.single · 1)) (mem_insert_of_mem (mem_singleton_self _))]
  rw [stepBlockSumAverage_apply, stepBlockSumAverage_apply, Pi.sub_apply, Pi.sub_apply, hq, hD]

end Torus

section Tower

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The tower one blocking below the finest level is one step at the fine field**: at depth one,
`Q^B_i(U) Y (c) = Q^B(U) Y (c)` (`towerBlockSumAverage_apply_of_lt`, `levelFieldN_self`,
`towerBlockSumAverage_self`). -/
theorem towerBlockSumAverage_apply_eq_stepBlockSumAverage_of_succ
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {i : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → unitary A)
    (Y : FineField ι A L N (i + 1)) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    towerBlockSumAverage F U i Y c =
      stepBlockSumAverage (L := L) (M := towerSize L N i) F U Y c := by
  rw [towerBlockSumAverage_apply_of_lt F U (Nat.lt_succ_self i), towerBlockSumAverage_self,
    levelFieldN_self, LinearMap.id_apply]

/-- **The rows one blocking below the finest level read the background only on the links of
their two blocks**: at depth one the tower is one step at the fine field itself
(`towerBlockSumAverage_apply_of_lt`, `levelFieldN_self`, `towerBlockSumAverage_self`), and one
step reads the background only there (`stepBlockSumAverage_apply_congr_background`). -/
theorem towerBlockSumAverage_apply_congr_background_of_succ
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {i : ℕ}
    {U U' : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → unitary A}
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      towerIndex L N (i + 1) i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N (i + 1) i (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → U l = U' l)
    (Y : FineField ι A L N (i + 1)) :
    towerBlockSumAverage F U i Y c = towerBlockSumAverage F U' i Y c := by
  rw [towerBlockSumAverage_apply_of_lt F U (Nat.lt_succ_self i),
    towerBlockSumAverage_apply_of_lt F U' (Nat.lt_succ_self i), towerBlockSumAverage_self,
    towerBlockSumAverage_self, levelFieldN_self, levelFieldN_self, LinearMap.id_apply]
  refine stepBlockSumAverage_apply_congr_background hF (fun l h1 h2 ↦ h l ?_ ?_) Y
  · rw [towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl, towerIndex_self]
    exact h1
  · rw [towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl, towerIndex_self]
    exact h2

end Tower

end LatticeGauge
