/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerStep
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TowerNormaliser

/-!
# The Gaussian tower of a background in real coordinates

The Gaussian tower of `Matrix.towerLogNormaliser_eq_regulated` counts its levels from the finest
(`Y 0`) and its steps `q_j : Y j → Y (j + 1)`; the averaging tower of the torus counts its levels
from the coarsest (`towerSize L N 0 = N`) and its steps from level `i + 1` to level `i`. Depth `j`
of the Gaussian tower is level `K - j` of the averaging tower, and the step of depth `j` is the
step from level `K - (j + 1) + 1` to `K - (j + 1)`, where `K - j = K - (j + 1) + 1` holds only
propositionally (for `j < K`). This file is the reindexing layer:

* `levelBasis b i`: the real basis of the fields of level `i` from a real basis `b` of the
  Lie algebra `selfAdjoint A`, indexed by `levelCoordIndex = links × κ`;
* `levelCast h`: the transport of the fields along an equality of levels;
* `gaussianStepMatrix b U j`: the matrix of the one-step linearised average
  `q(Ū^{K-j}(U)) ∘ levelCast` from depth `j` to depth `j + 1` (`0` for `j ≥ K`);
* `exists_towerConstraint_gaussianStepMatrix` (`_uniform`: one radius for all volumes): **the
  composed constraint of the Gaussian tower is the matrix of the linearised average**: at every
  background whose loops of every level are near `1`,
  `Matrix.towerConstraint (gaussianStepMatrix b U) k` is the matrix of `Q_{K-k}(U)` for every
  `k ≤ K` (the chain rule `exists_towerAverageDeriv_eq_comp_uniform`);
* `exists_towerConstraint_mulVec_repr_gaugeDirection`: **the gauge directions fixing the roots
  are in its kernel** (the vector form of the hypothesis `hQD` of
  `Matrix.towerLogNormaliser_eq_regulated`, from leaf (ii)).
-/

@[expose] public section

namespace LatticeGauge

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A))

variable (ι κ L N) in
/-- **The real coordinates of the fields of level `i`**: a link of level `i` and an index of the
basis of `selfAdjoint A`. -/
abbrev levelCoordIndex (i : ℕ) : Type _ := LatticeLink (ι → ZMod (towerSize L N i)) ι × κ

/-- **The real basis of the fields of level `i`** from a real basis of `selfAdjoint A`. -/
noncomputable def levelBasis (i : ℕ) : Module.Basis (levelCoordIndex ι κ L N i) ℝ
    (LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A) :=
  (Pi.basis fun _ ↦ b).reindex (Equiv.sigmaEquivProd _ _)

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
variable (ι A L N) in
/-- **The transport of the fields along an equality of levels.** -/
noncomputable def levelCast {m n : ℕ} (h : m = n) :
    (LatticeLink (ι → ZMod (towerSize L N m)) ι → selfAdjoint A) ≃ₗ[ℝ]
      (LatticeLink (ι → ZMod (towerSize L N n)) ι → selfAdjoint A) := by
  subst h
  exact LinearEquiv.refl ℝ _

variable (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)

/-- **The step matrices of the Gaussian tower of the background `U`**: for `j < K`, the matrix of
the one-step linearised average `q(Ū^{K-j}(U))` (`stepAverageDeriv`) from depth `j` (level
`K - j`) to depth `j + 1` (level `K - (j + 1)`), through `levelCast`; `0` for `j ≥ K`. -/
noncomputable def gaussianStepMatrix (j : ℕ) :
    Matrix (levelCoordIndex ι κ L N (K - (j + 1))) (levelCoordIndex ι κ L N (K - j)) ℝ :=
  if h : j < K then
    LinearMap.toMatrix (levelBasis b (K - j)) (levelBasis b (K - (j + 1)))
      ((stepAverageDeriv L (towerSize L N (K - (j + 1)))
        (levelFieldN A L N K U (K - (j + 1) + 1))).toLinearMap ∘ₗ
          (levelCast ι A L N (by omega : K - j = K - (j + 1) + 1)).toLinearMap)
  else 0

omit [NeZero L] [NeZero N] in
/-- The chain rule through `levelCast`: `q(Ū^{n+1}(U)) ∘ levelCast ∘ Q_m(U) = Q_n(U)` for
`m = n + 1`. -/
theorem stepAverageDeriv_comp_levelCast_comp {r : ℝ}
    (H : ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      TowerLoopsNear A L N K r U → ∀ {i : ℕ}, i < K →
        towerAverageDeriv U i =
          (stepAverageDeriv L (towerSize L N i) (levelFieldN A L N K U (i + 1))).comp
            (towerAverageDeriv U (i + 1)))
    (hU : TowerLoopsNear A L N K r U) {n m : ℕ} (h : m = n + 1) (hn : n < K) :
    ((stepAverageDeriv L (towerSize L N n) (levelFieldN A L N K U (n + 1))).toLinearMap ∘ₗ
        (levelCast ι A L N h).toLinearMap) ∘ₗ (towerAverageDeriv U m).toLinearMap =
      (towerAverageDeriv U n).toLinearMap := by
  subst h
  rw [H U hU hn]
  rfl

/-- **The composed constraint of the Gaussian tower of a background is the matrix of its
linearised average**, uniformly in the volume: there is `r > 0` such that on every tower, at every
background `U` whose loops of every level are within `r` of `1`, for every `k ≤ K`,
`Matrix.towerConstraint (gaussianStepMatrix b U) k` is the matrix of `Q_{K-k}(U)` in the bases
`levelBasis b`. -/
theorem exists_towerConstraint_gaussianStepMatrix_uniform : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A),
      TowerLoopsNear A L N K r U →
      ∀ k ≤ K, Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U) k =
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
          (towerAverageDeriv U (K - k)).toLinearMap := by
  obtain ⟨r, hr, H⟩ := exists_towerAverageDeriv_eq_comp_uniform (ι := ι) (A := A) (L := L)
  refine ⟨r, hr, fun N K _ U hU k hk ↦ ?_⟩
  induction k with
  | zero =>
    rw [Matrix.towerConstraint_zero]
    change (1 : Matrix (levelCoordIndex ι κ L N K) (levelCoordIndex ι κ L N K) ℝ) =
      LinearMap.toMatrix (levelBasis b K) (levelBasis b K) (towerAverageDeriv U K).toLinearMap
    rw [towerAverageDeriv_self, ContinuousLinearMap.coe_id, LinearMap.toMatrix_id]
  | succ k ih =>
    rw [Matrix.towerConstraint_succ', ih (by omega), gaussianStepMatrix,
      dite_eq_left_of_eq_true (eq_true (show k < K by omega)),
      ← LinearMap.toMatrix_comp]
    congr 1
    exact stepAverageDeriv_comp_levelCast_comp U (H N K) hU _ (by omega)

/-- **The composed constraint of the Gaussian tower of a background is the matrix of its
linearised average**: `exists_towerConstraint_gaussianStepMatrix_uniform` on one tower. -/
theorem exists_towerConstraint_gaussianStepMatrix : ∃ r > 0,
    ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, TowerLoopsNear A L N K r U →
      ∀ k ≤ K, Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U) k =
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
          (towerAverageDeriv U (K - k)).toLinearMap := by
  obtain ⟨r, hr, H⟩ := exists_towerConstraint_gaussianStepMatrix_uniform (ι := ι) (L := L) b
  exact ⟨r, hr, H N K⟩

open Matrix in
/-- **The gauge directions fixing the roots are in the kernel of the composed constraint**: there
is `r > 0` such that at every background `U` whose loops of every level are within `r` of `1`,
for every `k ≤ K` and every generator `ω` vanishing at the roots of depth `k`, the coordinates of
`D(U) ω` are in the kernel of `Matrix.towerConstraint (gaussianStepMatrix b U) k`. -/
theorem exists_towerConstraint_mulVec_repr_gaugeDirection : ∃ r > 0,
    ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, TowerLoopsNear A L N K r U →
      ∀ k ≤ K, ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
        (∀ x ∈ towerRoots L N K k, ω x = 0) →
        Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
            (gaussianStepMatrix b U) k *ᵥ
          ⇑((levelBasis b K).repr (gaugeDirection (Pi.single · 1) U ω)) = 0 := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_towerConstraint_gaussianStepMatrix (ι := ι) (L := L) (N := N)
    (K := K) b
  obtain ⟨r₂, hr₂, H₂⟩ := exists_towerAverageDeriv_gaugeDirection_and_contourSliceDeriv
    (ι := ι) (A := A) (L := L) (N := N) (K := K)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun U hU k hk ω hω ↦ ?_⟩
  have hU₁ : TowerLoopsNear A L N K r₁ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le (min_le_left _ _)
  have hU₂ : TowerLoopsNear A L N K r₂ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le (min_le_right _ _)
  rw [H₁ U hU₁ k hk, LinearMap.toMatrix_mulVec_repr]
  change ⇑((levelBasis b (K - k)).repr
    (towerAverageDeriv U (K - k) (gaugeDirection (Pi.single · 1) U ω))) = 0
  rw [(H₂ U hU₂ hk ω hω).1, map_zero]
  rfl

end LatticeGauge
