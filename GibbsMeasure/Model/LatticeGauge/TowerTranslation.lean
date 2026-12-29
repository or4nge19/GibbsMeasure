/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Translation
public import GibbsMeasure.Model.LatticeGauge.TowerAxialSlice
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.Equiv
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaussianTowerSubmatrix

/-!
# The tower maps at a translated background

The translations of the finest torus `(ℤ/L^K N)^ι` act on the fields on the links by
`fieldShift t U (l) = U (l + t)`. This file transports the one-step translation facts of
`BackgroundField/Translation` (stated there for the analytic average `blockAverageC`) to the
unitary block average and to maps of the tower of a background `U`:

* `blockAverageGenerator_fieldShift`, `blockAverage_fieldShift`,
  `torusBlockAverageMap_fieldShift`: the block average of the fine field translated by `L s`
  (`fineShift`) is the block average translated by `s`;
* `levelShift L N i j s`: the translation `L^{j-i} s` of level `j` of a translation `s` of level
  `i ≤ j` (`levelShift_succ`: one more level is `fineShift`); `levelFieldN_fieldShift`: **the
  averaged fields of the levels `i ≤ j ≤ K` of the fine field translated by `L^{K-i} s` are the
  averaged fields translated by `L^{j-i} s`**;
* `exists_continuousLinearEquiv_fieldShift`, `fieldShift_single`: translation is a continuous
  linear equivalence of the fields and permutes the elementary fields;
* `stepCoord_fieldShift`, `stepAverageDeriv_fieldShift`: **the one-step linearised average is
  covariant**, `q(W(· + L s)) (Y(· + L s)) = (q(W) Y)(· + s)`, with no differentiability
  hypothesis;
* `plaquetteAction_univ_fieldShift`, `towerLagrangian_fieldShift`,
  `towerHessianMatrix_fieldShift`: **the Hessian matrix of the plaquette action over all
  plaquettes, with zero multipliers, is covariant under every translation `t` of the finest
  torus**: `H(U(· + t))_{(l, a), (l', a')} = H(U)_{(l + t, a), (l' + t, a')}`
  (`fderiv_fderiv_comp_equiv_of_eventuallyEq`);
* `levelShift_eq_of_eq_succ`, `toMatrix_stepAverageDeriv_comp_levelCast_fieldShift`,
  `gaussianStepMatrix_fieldShift`: **the step matrices of the Gaussian tower are covariant**: for
  `j < K` and a translation `s` of a level `i ≤ K - (j + 1)`, the step matrix `j` at the
  background translated by `L^{K-i} s` is the step matrix at the background with the row
  translated by `L^{K-(j+1)-i} s` and the column by `L^{K-j-i} s`;
* `towerConstraint_gaussianStepMatrix_fieldShift`: **the composed constraint `Q_k` of the step
  matrices is covariant** under the translations of the levels `i ≤ K - k`
  (`Matrix.towerConstraint_submatrix`);
* `levelEmbedN_add_levelShift`, `towerIndex_add_levelShift`,
  `mem_towerRoots_add_levelShift_iff`, `levelAxialLink_add_levelShift`,
  `exists_equiv_towerDepthSites_add_levelShift`: the embeddings of the levels, the sites of the
  coarser levels, the roots, the axial trees and the sites of every depth under the translations
  of the levels;
* `levelAxialSlice_submatrix`, `exists_towerSlice_gaussianStepMatrix_fieldShift`: **the axial
  slices are invariant and the composed slice `σ_tot` is covariant** under the translations of
  the levels `i ≤ K - k`, up to a permutation of the gauge directions that moves their sites
  (`Matrix.towerSlice_submatrix`);
* `fromBlocks_towerHessianMatrix_add_fieldShift`: **the saddle matrix
  `[[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]` of the tower is covariant** under the translations of
  the levels `i ≤ K - k`: at the translated background it is the saddle matrix with the field
  indices and the multiplier indices translated.

All statements are for a general background `U`; no gauge covariance is used in the proofs.
-/

@[expose] public section

namespace LatticeGauge

/-! ### The block average of a translated field -/

section Average

variable {X ι A : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra A] [AddCommGroup X]
  (e : ι → X)

/-- The generator of the block average is translation covariant. -/
theorem blockAverageGenerator_fieldShift (L : ℕ) (t : X) (U : LatticeLink X ι → unitary A)
    (y : X) (μ : ι) :
    blockAverageGenerator e L (fieldShift t U) y μ = blockAverageGenerator e L U (y + t) μ := by
  simp only [blockAverageGenerator, pathHolonomy_fieldShift]


/-- **The block average is translation covariant**: the block average of `U(· + t)` on the coarse
link from `y` is that of `U` on the coarse link from `y + t`. -/
theorem blockAverage_fieldShift (L : ℕ) (t : X) (U : LatticeLink X ι → unitary A) (y : X)
    (μ : ι) : blockAverage e L (fieldShift t U) y μ = blockAverage e L U (y + t) μ := by
  simp only [blockAverage, blockAverageGenerator_fieldShift, pathHolonomy_fieldShift]

end Average

/-! ### The averaged fields of a translated field -/

section Step

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra A] {L N : ℕ} [NeZero N]

/-- **The block-averaging map of the torus is translation covariant**: the average of the fine
field translated by `L s` (`fineShift`) is the average translated by `s`. -/
theorem torusBlockAverageMap_fieldShift (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (s : ι → ZMod N) :
    torusBlockAverageMap L N (fieldShift (fineShift L N s) U) =
      fieldShift s (torusBlockAverageMap L N U) := by
  funext c
  simp only [torusBlockAverageMap, fieldShift_apply, blockAverage_fieldShift,
    torusBlockCenter_add_fineShift]

end Step

/-! ### Translation as a continuous linear equivalence -/

section Equiv

variable {X ι : Type*} [AddCommGroup X]

/-- **The translation of the fields on the links is a continuous linear equivalence**: for every
translation `t` and every topological module `E`, `Z ↦ Z(· + t)` is a continuous linear
equivalence of the `E`-valued fields, with inverse the translation by `-t`. -/
theorem exists_continuousLinearEquiv_fieldShift (𝕜 : Type*) [Semiring 𝕜] (E : Type*)
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] (t : X) :
    ∃ T : (LatticeLink X ι → E) ≃L[𝕜] (LatticeLink X ι → E),
      (∀ Z, T Z = fieldShift t Z) ∧ ∀ Z, T.symm Z = fieldShift (-t) Z :=
  ⟨{  toFun := fieldShift t
      invFun := fieldShift (-t)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun Z ↦ by rw [fieldShift_fieldShift, neg_add_cancel, fieldShift_zero]
      right_inv := fun Z ↦ by rw [fieldShift_fieldShift, add_neg_cancel, fieldShift_zero]
      continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
      continuous_invFun := continuous_pi fun _ ↦ continuous_apply _ },
    fun _ ↦ rfl, fun _ ↦ rfl⟩


/-- The translate of an elementary field: `(δ_{l + t} v)(· + t) = δ_l v`. -/
theorem fieldShift_single {E : Type*} [Zero E] [DecidableEq (LatticeLink X ι)] (t : X)
    (l : LatticeLink X ι) (v : E) :
    fieldShift t (Pi.single (⟨l.site + t, l.dir⟩ : LatticeLink X ι) v) = Pi.single l v := by
  funext l'
  rw [fieldShift_apply]
  by_cases h : l' = l
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne]
    intro h'
    obtain ⟨hs, hd⟩ := LatticeLink.mk.inj h'
    exact h (LatticeLink.ext (add_right_cancel hs) hd)

end Equiv

/-! ### The plaquette action of a translated field -/

section Action

variable {X ι A : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι]
  [CStarAlgebra A] (e : ι → X)

/-- **The plaquette action over all plaquettes is translation invariant**
(`plaquetteHolonomy_fieldShift`: the plaquettes are permuted). -/
theorem plaquetteAction_univ_fieldShift (τ : A →L[ℝ] ℝ) (t : X)
    (U : LatticeLink X ι → unitary A) :
    plaquetteAction e τ Finset.univ (fieldShift t U) = plaquetteAction e τ Finset.univ U := by
  simp only [plaquetteAction, plaquetteHolonomy_fieldShift]
  exact Fintype.sum_equiv (plaquetteTranslate t) _ _ fun p ↦ rfl

end Action

/-! ### The translations of the levels -/

section Tower

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ} [NeZero L]
  [NeZero N]

/-- **The translation of level `j` of a translation `s` of level `i ≤ j`**: `L^{j-i} s` on the
torus `(ℤ/L^j N)^ι`, in the coordinates `0 ≤ s < L^i N`. For `j < i` (outside the intended range)
the exponent is `0`. -/
def levelShift (L N i j : ℕ) (s : ι → ZMod (towerSize L N i)) : ι → ZMod (towerSize L N j) :=
  fun μ ↦ ((L ^ (j - i) * (s μ).val : ℕ) : ZMod (towerSize L N j))

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- The translation of level `j + 1` is the fine translation (`fineShift`) of that of level
`j`. -/
theorem levelShift_succ {i j : ℕ} (hij : i ≤ j) (s : ι → ZMod (towerSize L N i)) :
    levelShift L N i (j + 1) s = fineShift L (towerSize L N j) (levelShift L N i j s) := by
  funext μ
  change ((L ^ (j + 1 - i) * (s μ).val : ℕ) : ZMod (L * towerSize L N j)) =
    ((L * ((L ^ (j - i) * (s μ).val : ℕ) : ZMod (towerSize L N j)).val : ℕ) :
      ZMod (L * towerSize L N j))
  rw [ZMod.val_natCast, natCast_mul_mod, ← mul_assoc, ← pow_succ',
    show j + 1 - i = j - i + 1 by omega]


/-- **The averaged fields of a translated field**: for a translation `s` of level `i`, the
averaged field of level `j`, `i ≤ j ≤ K`, of the fine field translated by `L^{K-i} s` is the
averaged field of level `j` translated by `L^{j-i} s` (`levelShift`). -/
theorem levelFieldN_fieldShift (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {i : ℕ} (s : ι → ZMod (towerSize L N i)) {j : ℕ} (hij : i ≤ j) (hjK : j ≤ K) :
    levelFieldN A L N K (fieldShift (levelShift L N i K s) U) j =
      fieldShift (levelShift L N i j s) (levelFieldN A L N K U j) := by
  revert hij
  induction hjK using Nat.decreasingInduction with
  | self =>
    intro _
    rw [levelFieldN_self, levelFieldN_self]
  | of_succ j hjK ih =>
    intro hij
    rw [levelFieldN_succ _ hjK, levelFieldN_succ _ hjK, ih (by omega), levelShift_succ hij]
    exact torusBlockAverageMap_fieldShift (L := L) (N := towerSize L N j) _ _


omit [NeZero L] in
/-- **The one-step coordinate is translation covariant**: at the background and the fluctuation
translated by `L s`, it is the coordinate translated by `s` (twisting commutes with translating,
`twistField (fieldShift t W) (fieldShift t Y) = fieldShift t (twistField W Y)` by definition). -/
theorem stepCoord_fieldShift (M : ℕ) [NeZero M]
    (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (s : ι → ZMod M) :
    stepCoord L M (fieldShift (fineShift L M s) W) (fieldShift (fineShift L M s) Y) =
      fieldShift s (stepCoord L M W Y) := by
  have htw : twistField (fieldShift (fineShift L M s) W) (fieldShift (fineShift L M s) Y) =
      fieldShift (fineShift L M s) (twistField W Y) := rfl
  funext c
  simp only [stepCoord, htw, torusBlockAverageMap_fieldShift, fieldShift_apply]


/-- **The one-step linearised average is translation covariant**: `q(W(· + L s))` applied to
`Y(· + L s)` is `q(W) Y` translated by `s`. No differentiability is asked: both sides are
derivatives of coordinates that differ by the linear equivalence `Y ↦ Y(· - L s)`
(`ContinuousLinearEquiv.comp_right_fderiv`). -/
theorem stepAverageDeriv_fieldShift (M : ℕ) [NeZero M]
    (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (s : ι → ZMod M) :
    stepAverageDeriv L M (fieldShift (fineShift L M s) W) (fieldShift (fineShift L M s) Y) =
      fieldShift s (stepAverageDeriv L M W Y) := by
  obtain ⟨T, hT, -⟩ := exists_continuousLinearEquiv_fieldShift (ι := ι) ℝ (selfAdjoint A)
    (-fineShift L M s)
  funext c
  have hcomp : (fun Z ↦ stepCoord L M (fieldShift (fineShift L M s) W) Z c) =
      (fun Z ↦ stepCoord L M W Z ⟨c.site + s, c.dir⟩) ∘ T := by
    funext Z
    have h := congrFun (stepCoord_fieldShift M W (fieldShift (-fineShift L M s) Z) s) c
    rw [fieldShift_fieldShift, add_neg_cancel, fieldShift_zero] at h
    rw [Function.comp_apply, hT]
    exact h
  have hfd := ContinuousLinearEquiv.comp_right_fderiv (𝕜 := ℝ)
    (E := LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A)
    (F := LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) T
    (f := fun Z ↦ stepCoord L M W Z ⟨c.site + s, c.dir⟩) (x := 0)
  rw [stepAverageDeriv_apply_eq_fderiv_apply, hcomp, hfd, map_zero,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hT, fieldShift_fieldShift,
    neg_add_cancel, fieldShift_zero]
  rfl


/-- **The Lagrangian with zero multipliers over all plaquettes is translation invariant**: at
the background and the fluctuation translated by `t` it has the value at the untranslated
pair (`plaquetteAction_univ_fieldShift`; twisting commutes with translating). -/
theorem towerLagrangian_fieldShift (τ : A →L[ℝ] ℝ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (m : ℕ)
    (t : ι → ZMod (towerSize L N K)) (Y : FineField ι A L N K) :
    towerLagrangian τ Finset.univ (fieldShift t U) m 0 (fieldShift t Y) =
      towerLagrangian τ Finset.univ U m 0 Y := by
  have htw : twistField (fieldShift t U) (fieldShift t Y) = fieldShift t (twistField U Y) := rfl
  simp only [towerLagrangian, Pi.zero_apply, _root_.zero_apply, Finset.sum_const_zero, sub_zero,
    htw, plaquetteAction_univ_fieldShift]


omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- `levelShift_succ` along an equality of levels `m = n + 1`, with no transport of types: the
translation of level `m` is `L` times that of level `n`. -/
theorem levelShift_eq_of_eq_succ {i n m : ℕ} (hin : i ≤ n) (h : m = n + 1)
    (s : ι → ZMod (towerSize L N i)) :
    levelShift L N i m s =
      fun μ ↦ ((L * (levelShift L N i n s μ).val : ℕ) : ZMod (towerSize L N m)) := by
  subst h
  exact levelShift_succ hin s

end Tower

/-! ### The Hessian matrix at a translated background -/

section Hessian

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype κ] [DecidableEq κ] in
/-- **The Hessian matrix of the plaquette action is translation covariant**: for every
translation `t` of the finest torus, the Hessian matrix with zero multipliers over all plaquettes
at the translated background is the Hessian matrix at the background with both indices
translated, `H(U(· + t))_{(l, a), (l', a')} = H(U)_{(l + t, a), (l' + t, a')}`. No regularity is
asked: the two Lagrangians differ by the linear equivalence `Y ↦ Y(· + t)`
(`towerLagrangian_fieldShift`, `fderiv_fderiv_comp_equiv_of_eventuallyEq`). -/
theorem towerHessianMatrix_fieldShift (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (m : ℕ)
    (t : ι → ZMod (towerSize L N K)) (l l' : LatticeLink (ι → ZMod (towerSize L N K)) ι)
    (a a' : κ) :
    towerHessianMatrix b τ Finset.univ (fieldShift t U) m 0 (l, a) (l', a') =
      towerHessianMatrix b τ Finset.univ U m 0 (⟨l.site + t, l.dir⟩, a)
        (⟨l'.site + t, l'.dir⟩, a') := by
  obtain ⟨T, hT, -⟩ := exists_continuousLinearEquiv_fieldShift (ι := ι) ℝ (selfAdjoint A) t
  have hev : towerLagrangian τ Finset.univ (fieldShift t U) m 0 ∘ T =ᶠ[nhds 0]
      ContinuousLinearEquiv.refl ℝ ℝ ∘ towerLagrangian τ Finset.univ U m 0 :=
    Filter.Eventually.of_forall fun Y ↦ by
      rw [Function.comp_apply, hT]
      exact towerLagrangian_fieldShift τ U m t Y
  have hb : ∀ (c : LatticeLink (ι → ZMod (towerSize L N K)) ι) (d : κ),
      levelBasis b K (c, d) = T (levelBasis b K (⟨c.site + t, c.dir⟩, d)) := by
    intro c d
    have e : ∀ c' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        levelBasis b K (c', d) = Pi.single c' (b d) := fun c' ↦ by simp [levelBasis]
    rw [hT, e, e, fieldShift_single]
  have key := fderiv_fderiv_comp_equiv_of_eventuallyEq (𝕜 := ℝ)
    (E₀ := FineField ι A L N K) (E₁ := FineField ι A L N K) (F₀ := ℝ) (F₁ := ℝ) T
    (ContinuousLinearEquiv.refl ℝ ℝ) hev (levelBasis b K (⟨l.site + t, l.dir⟩, a))
    (levelBasis b K (⟨l'.site + t, l'.dir⟩, a'))
  rw [map_zero, ← hb, ← hb] at key
  exact key

end Hessian

/-! ### The step matrices at a translated background -/

section StepMatrix

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The matrix of the one-step linearised average at a translated background**: for levels
`m = n + 1`, a translation `s₀` of level `n` and `s₁ = L s₀` of level `m`, the entries of the
matrix of `q(W(· + L s₀)) ∘ levelCast` are those of `q(W) ∘ levelCast` with the row translated
by `s₀` and the column by `s₁` (`stepAverageDeriv_fieldShift` on the elementary fields). -/
theorem toMatrix_stepAverageDeriv_comp_levelCast_fieldShift
    (b : Module.Basis κ ℝ (selfAdjoint A)) {m n : ℕ} (h : m = n + 1)
    (W : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι → unitary A)
    (s₀ : ι → ZMod (towerSize L N n))
    {W' : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι → unitary A}
    (hW' : W' = fieldShift (fineShift L (towerSize L N n) s₀) W)
    {s₁ : ι → ZMod (towerSize L N m)}
    (hs : s₁ = fun μ ↦ ((L * (s₀ μ).val : ℕ) : ZMod (towerSize L N m)))
    (c : LatticeLink (ι → ZMod (towerSize L N n)) ι) (a : κ)
    (l : LatticeLink (ι → ZMod (towerSize L N m)) ι) (a' : κ) :
    LinearMap.toMatrix (levelBasis b m) (levelBasis b n)
        ((stepAverageDeriv L (towerSize L N n) W').toLinearMap ∘ₗ
          (levelCast ι A L N h).toLinearMap) (c, a) (l, a') =
      LinearMap.toMatrix (levelBasis b m) (levelBasis b n)
        ((stepAverageDeriv L (towerSize L N n) W).toLinearMap ∘ₗ
          (levelCast ι A L N h).toLinearMap) (⟨c.site + s₀, c.dir⟩, a)
        (⟨l.site + s₁, l.dir⟩, a') := by
  subst h
  subst hW'
  have e : ∀ c' : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
      levelBasis b (n + 1) (c', a') = Pi.single c' (b a') := fun c' ↦ by simp [levelBasis]
  have hY : fieldShift (fineShift L (towerSize L N n) s₀)
      (Pi.single (⟨l.site + s₁, l.dir⟩ : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι)
        (b a')) = Pi.single l (b a') := by
    subst hs
    exact fieldShift_single _ l (b a')
  have h1 := stepAverageDeriv_fieldShift (towerSize L N n) W
    (Pi.single (⟨l.site + s₁, l.dir⟩ : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι)
      (b a')) s₀
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, levelBasis_repr_apply,
    levelBasis_repr_apply, e, e]
  exact (congrArg (fun Z ↦ b.repr (stepAverageDeriv L (towerSize L N n)
    (fieldShift (fineShift L (towerSize L N n) s₀) W) Z c) a) hY).symm.trans
    (congrArg (fun Z ↦ b.repr (Z c) a) h1)


/-- **The step matrices of the Gaussian tower are translation covariant**: for a step `j < K` and
a translation `s` of a level `i ≤ K - (j + 1)`, the step matrix `j` of the background translated
by `L^{K-i} s` is the step matrix of the background with the row translated by `L^{K-(j+1)-i} s`
and the column by `L^{K-j-i} s` (`levelShift`):
`q_j(U(· + L^{K-i} s))_{(c, a), (l, a')} = q_j(U)_{(c + L^{K-(j+1)-i} s, a), (l + L^{K-j-i} s, a')}`
(`levelFieldN_fieldShift`, `toMatrix_stepAverageDeriv_comp_levelCast_fieldShift`). -/
theorem gaussianStepMatrix_fieldShift (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (s : ι → ZMod (towerSize L N i)) {j : ℕ} (hj : j < K) (hi : i ≤ K - (j + 1))
    (c : LatticeLink (ι → ZMod (towerSize L N (K - (j + 1)))) ι) (a : κ)
    (l : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι) (a' : κ) :
    gaussianStepMatrix b (fieldShift (levelShift L N i K s) U) j (c, a) (l, a') =
      gaussianStepMatrix b U j (⟨c.site + levelShift L N i (K - (j + 1)) s, c.dir⟩, a)
        (⟨l.site + levelShift L N i (K - j) s, l.dir⟩, a') := by
  have hW' : levelFieldN A L N K (fieldShift (levelShift L N i K s) U) (K - (j + 1) + 1) =
      fieldShift (fineShift L (towerSize L N (K - (j + 1))) (levelShift L N i (K - (j + 1)) s))
        (levelFieldN A L N K U (K - (j + 1) + 1)) := by
    rw [levelFieldN_fieldShift U s (by omega) (by omega), levelShift_succ hi]
    rfl
  simp only [gaussianStepMatrix, hj, ↓reduceDIte]
  exact toMatrix_stepAverageDeriv_comp_levelCast_fieldShift b (by omega) _
    (levelShift L N i (K - (j + 1)) s) hW' (levelShift_eq_of_eq_succ hi (by omega) s) c a l a'

end StepMatrix

/-! ### The composed constraint at a translated background -/

section Constraint

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The composed constraint of the Gaussian tower is translation covariant**: for `k ≤ K` and
a translation `s` of a level `i ≤ K - k`, the composed constraint `Q_k` of the step matrices of
the background translated by `L^{K-i} s` is that of the background with the row translated by
`L^{K-k-i} s` and the column by `L^{K-i} s`
(`gaussianStepMatrix_fieldShift`, `Matrix.towerConstraint_submatrix`). -/
theorem towerConstraint_gaussianStepMatrix_fieldShift (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (s : ι → ZMod (towerSize L N i)) {k : ℕ} (hk : k ≤ K) (hi : i ≤ K - k)
    (c : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) (a : κ)
    (l : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι) (a' : κ) :
    Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (fieldShift (levelShift L N i K s) U)) k (c, a) (l, a') =
      Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) k (⟨c.site + levelShift L N i (K - k) s, c.dir⟩, a)
        (⟨l.site + levelShift L N i (K - 0) s, l.dir⟩, a') := by
  have h := Matrix.towerConstraint_submatrix
    (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) (gaussianStepMatrix b U)
    (gaussianStepMatrix b (fieldShift (levelShift L N i K s) U))
    (fun j ↦ (linkTranslate (levelShift L N i (K - j) s)).prodCongr (Equiv.refl κ)) k
    (fun j hj ↦ Matrix.ext fun x y ↦
      gaussianStepMatrix_fieldShift b U s (by omega) (by omega) x.1 x.2 y.1 y.2)
  exact congrFun (congrFun h (c, a)) (l, a')

end Constraint

/-! ### The axial slices and the saddle matrix at a translated background -/

section Slice

open Matrix

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- **The embedding of the sites of a level commutes with the translations**: for `i ≤ n ≤ K`,
the site of level `n` translated by `L^{n-i} s` embeds in the finest torus as the embedded site
translated by `L^{K-i} s`. -/
theorem levelEmbedN_add_levelShift {i n : ℕ} (hin : i ≤ n) (hnK : n ≤ K)
    (z : ι → ZMod (towerSize L N n)) (s : ι → ZMod (towerSize L N i)) :
    levelEmbedN L N K n (z + levelShift L N i n s) =
      levelEmbedN L N K n z + levelShift L N i K s := by
  revert hin z
  induction hnK using Nat.decreasingInduction with
  | self =>
    intro _ z
    have e : ∀ w : ι → ZMod (towerSize L N K), levelEmbedN L N K K w = w := fun w ↦
      (towerIndex_self _).symm.trans (towerIndex_levelEmbedN le_rfl w)
    rw [e, e]
  | of_succ n hnK ih =>
    intro hin z
    have h3 := torusBlockCenter_add_fineShift (L := L) z (levelShift L N i n s)
    rw [← levelShift_succ hin s] at h3
    exact (levelEmbedN_succ_torusBlockCenter hnK _).symm.trans
      ((congrArg (levelEmbedN L N K (n + 1)) h3).trans
        ((ih (by omega) _).trans (congrArg (· + levelShift L N i K s)
          (levelEmbedN_succ_torusBlockCenter hnK z))))


omit [Fintype ι] [LinearOrder ι] in
/-- **The site of a coarser level of a translated site**: for `i ≤ n ≤ m`, the site of level `n`
of the site of level `m` translated by `L^{m-i} s` is the site of level `n` translated by
`L^{n-i} s`. -/
theorem towerIndex_add_levelShift {i n m : ℕ} (hin : i ≤ n) (hnm : n ≤ m)
    (x : ι → ZMod (towerSize L N m)) (s : ι → ZMod (towerSize L N i)) :
    towerIndex L N m n (x + levelShift L N i m s) =
      towerIndex L N m n x + levelShift L N i n s := by
  revert x
  induction m, hnm using Nat.le_induction with
  | base =>
    intro x
    simp only [towerIndex_self]
  | succ m hnm ih =>
    intro x
    have h1 := torusBlockIndex_add_fineShift (L := L) (N := towerSize L N m) x
      (levelShift L N i m s)
    rw [← levelShift_succ (hin.trans hnm) s] at h1
    exact (towerIndex_succ_eq_towerIndex_torusBlockIndex hnm _).trans
      ((congrArg (towerIndex L N m n) h1).trans
        ((ih _).trans (congrArg (· + levelShift L N i n s)
          (towerIndex_succ_eq_towerIndex_torusBlockIndex hnm x).symm)))


/-- **The roots of depth `d` are invariant under the translations of the levels `i ≤ K - d`**:
`x + L^{K-i} s` is a root of depth `d` if and only if `x` is. -/
theorem mem_towerRoots_add_levelShift_iff {i d : ℕ} (hi : i ≤ K - d)
    (x : ι → ZMod (towerSize L N K)) (s : ι → ZMod (towerSize L N i)) :
    x + levelShift L N i K s ∈ towerRoots L N K d ↔ x ∈ towerRoots L N K d := by
  rw [mem_towerRoots_iff rfl, mem_towerRoots_iff rfl]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w - levelShift L N i (K - d) s, add_right_cancel (b := levelShift L N i K s) ?_⟩
    rw [← levelEmbedN_add_levelShift hi (Nat.sub_le K d), sub_add_cancel, hw]
  · rintro ⟨w, rfl⟩
    exact ⟨w + levelShift L N i (K - d) s, levelEmbedN_add_levelShift hi (Nat.sub_le K d) w s⟩


omit [Fintype ι] in
/-- **The axial trees of the levels are invariant under the translations of the coarser
levels**: for `i < m`, the axial link of the site of level `m` translated by `L^{m-i} s` is the
axial link of the site, translated (`torusAxialLink_add_fineShift` at the level `m`). -/
theorem levelAxialLink_add_levelShift (o : List ι) {i m : ℕ} (him : i < m)
    (z : ι → ZMod (towerSize L N m)) (s : ι → ZMod (towerSize L N i)) :
    levelAxialLink L N o m (z + levelShift L N i m s) =
      (levelAxialLink L N o m z).map fun l ↦ ⟨l.site + levelShift L N i m s, l.dir⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [levelShift_succ (by omega : i ≤ n) s]
  exact torusAxialLink_add_fineShift (L := L) (N := towerSize L N n) o z _


/-- **The translations of the levels `i ≤ K - k` permute the sites of every depth** below a
tower of `k` steps: `x ↦ x + L^{K-i} s` is a permutation of the sites of depth `d`. -/
theorem exists_equiv_towerDepthSites_add_levelShift {i k : ℕ} (hi : i ≤ K - k)
    (s : ι → ZMod (towerSize L N i)) (d : ℕ) :
    ∃ e : towerDepthSites ι L N K k d ≃ towerDepthSites ι L N K k d,
      ∀ x, (e x).1 = x.1 + levelShift L N i K s := by
  have h : ∀ x : ι → ZMod (towerSize L N K),
      (x + levelShift L N i K s ∈ towerRoots L N K d ∧
        x + levelShift L N i K s ∉ towerRoots L N K (d + 1) ∧ d < k) ↔
      (x ∈ towerRoots L N K d ∧ x ∉ towerRoots L N K (d + 1) ∧ d < k) := fun x ↦ by
    by_cases hdk : d < k
    · rw [mem_towerRoots_add_levelShift_iff (d := d) (by omega),
        mem_towerRoots_add_levelShift_iff (d := d + 1) (by omega)]
    · simp only [hdk, and_false]
  exact ⟨⟨fun x ↦ ⟨x.1 + levelShift L N i K s, (h x.1).2 x.2⟩,
    fun x ↦ ⟨x.1 - levelShift L N i K s, (h _).1 (by rw [sub_add_cancel]; exact x.2)⟩,
    fun x ↦ Subtype.ext (add_sub_cancel_right _ _), fun x ↦ Subtype.ext (sub_add_cancel _ _)⟩,
    fun x ↦ rfl⟩


omit [Fintype κ] in
/-- **The axial slices are invariant under the translations of the levels `i ≤ K - k`**: if
`e` moves the sites of depth `d` below a tower of `k ≤ K` steps by `L^{K-i} s`, then the axial
slice of depth `d` with the rows reindexed by `e` and the columns by the translation
`L^{K-d-i} s` of the links of level `K - d` is the axial slice itself
(`towerIndex_add_levelShift`, `levelAxialLink_add_levelShift`; a row has depth `d < k`, so that
`i < K - d`). -/
theorem levelAxialSlice_submatrix (o : List ι) {i k d : ℕ} (hk : k ≤ K) (hi : i ≤ K - k)
    (s : ι → ZMod (towerSize L N i))
    (e : towerDepthSites ι L N K k d ≃ towerDepthSites ι L N K k d)
    (he : ∀ x, (e x).1 = x.1 + levelShift L N i K s) :
    (levelAxialSlice ι κ L N K o k d).submatrix (e.prodCongr (Equiv.refl κ))
        ((linkTranslate (levelShift L N i (K - d) s)).prodCongr (Equiv.refl κ)) =
      levelAxialSlice ι κ L N K o k d := by
  have hf : Function.Injective fun l : LatticeLink (ι → ZMod (towerSize L N (K - d))) ι ↦
      (⟨l.site + levelShift L N i (K - d) s, l.dir⟩ : LatticeLink _ ι) := fun l l' h ↦ by
    obtain ⟨hs, hd⟩ := LatticeLink.mk.inj h
    exact LatticeLink.ext (add_right_cancel hs) hd
  ext g c
  have hdk : d < k := g.1.2.2.2
  have hi' : i < K - d := by omega
  have key : (levelAxialLink L N o (K - d) (towerIndex L N K (K - d) (e g.1).1) =
        some ⟨c.1.site + levelShift L N i (K - d) s, c.1.dir⟩) ↔
      levelAxialLink L N o (K - d) (towerIndex L N K (K - d) g.1.1) = some c.1 := by
    rw [he, towerIndex_add_levelShift hi'.le (Nat.sub_le K d),
      levelAxialLink_add_levelShift o hi']
    exact (Option.map_injective hf).eq_iff (b := some c.1)
  simp only [submatrix_apply, levelAxialSlice, of_apply]
  exact if_congr (and_congr key Iff.rfl) rfl rfl


/-- **The composed slice of the axial gauges of the tower is translation covariant**: for
`k ≤ K` and a translation `s` of a level `i ≤ K - k`, the composed slice
`(σ₀; σ₁ Q₁; …; σ_k Q_k)` of the axial slices at the background translated by `L^{K-i} s` is
the composed slice at the background with the columns translated by `L^{K-i} s` and the rows
permuted by a permutation `F` of the gauge directions that moves their sites by `L^{K-i} s`
and keeps their basis indices (`levelAxialSlice_submatrix`, `gaussianStepMatrix_fieldShift`,
`Matrix.towerSlice_submatrix`). -/
theorem exists_towerSlice_gaussianStepMatrix_fieldShift (b : Module.Basis κ ℝ (selfAdjoint A))
    (o : List ι) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i k : ℕ}
    (hk : k ≤ K) (hi : i ≤ K - k) (s : ι → ZMod (towerSize L N i)) :
    ∃ F : (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ≃
        (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)),
      (∀ g, towerGaugeIndex.site (F g) = towerGaugeIndex.site g + levelShift L N i K s) ∧
      (∀ g, towerGaugeIndex.basisIndex (F g) = towerGaugeIndex.basisIndex g) ∧
      Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b (fieldShift (levelShift L N i K s) U))
          (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k =
        (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
          (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k).submatrix F
          ((linkTranslate (levelShift L N i (K - 0) s)).prodCongr (Equiv.refl κ)) := by
  choose f hf using fun d ↦
    exists_equiv_towerDepthSites_add_levelShift (K := K) (k := k) hi s d
  refine ⟨Equiv.sumCongr ((f 0).prodCongr (Equiv.refl κ))
    (Equiv.sigmaCongrRight fun j : Fin k ↦ (f (j + 1)).prodCongr (Equiv.refl κ)), ?_, ?_, ?_⟩
  · rintro (g | ⟨j, g⟩)
    · exact hf 0 g.1
    · exact hf (j + 1) g.1
  · rintro (g | ⟨j, g⟩) <;> rfl
  · exact Matrix.towerSlice_submatrix (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (G := towerGaugeIndex ι κ L N K k) (gaussianStepMatrix b U)
      (gaussianStepMatrix b (fieldShift (levelShift L N i K s) U)) _ _ _ _
      (fun j ↦ (linkTranslate (levelShift L N i (K - j) s)).prodCongr (Equiv.refl κ))
      (fun j ↦ (f j).prodCongr (Equiv.refl κ)) k
      (fun j hj ↦ Matrix.ext fun x y ↦
        gaussianStepMatrix_fieldShift b U s (by omega) (by omega) x.1 x.2 y.1 y.2)
      (levelAxialSlice_submatrix o hk hi s (f 0) (hf 0)).symm
      (fun j _ ↦ (levelAxialSlice_submatrix o hk hi s (f (j + 1)) (hf (j + 1))).symm)


/-- **The saddle matrix of the tower is translation covariant**: for `k ≤ K` and a translation
`s` of a level `i ≤ K - k`, the saddle matrix `[[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]` of the
Hessian of the plaquette action over all plaquettes with zero multipliers, the composed axial
slice and the composed constraint at the background translated by `L^{K-i} s` is the saddle
matrix at the background
with the field indices translated by `L^{K-i} s` and the multiplier indices by `L^{K-k-i} s`
(`towerHessianMatrix_fieldShift`, `towerConstraint_gaussianStepMatrix_fieldShift`,
`exists_towerSlice_gaussianStepMatrix_fieldShift`: the permutation of the rows of the slice
cancels in `σ_totᵀ σ_tot`). -/
theorem fromBlocks_towerHessianMatrix_add_fieldShift (b : Module.Basis κ ℝ (selfAdjoint A))
    (τ : A →L[ℝ] ℝ) (o : List ι) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {i k : ℕ} (hk : k ≤ K) (hi : i ≤ K - k) (s : ι → ZMod (towerSize L N i)) :
    ∀ U', U' = fieldShift (levelShift L N i K s) U →
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
      (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ Q', Q' = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U') k →
    ∀ S', S' = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U') (levelAxialSlice ι κ L N K o k 0)
      (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ U' k 0 + S'ᵀ * S') Q'ᵀ (-Q') 0 =
      (Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ U k 0 + Sᵀ * S) Qᵀ (-Q)
        0).submatrix
        (Equiv.sumCongr ((linkTranslate (levelShift L N i (K - 0) s)).prodCongr (Equiv.refl κ))
          ((linkTranslate (levelShift L N i (K - k) s)).prodCongr (Equiv.refl κ)))
        (Equiv.sumCongr ((linkTranslate (levelShift L N i (K - 0) s)).prodCongr (Equiv.refl κ))
          ((linkTranslate (levelShift L N i (K - k) s)).prodCongr (Equiv.refl κ))) := by
  intro U' hU' Q hQ S hS Q' hQ' S' hS'
  obtain ⟨F, -, -, hF⟩ := exists_towerSlice_gaussianStepMatrix_fieldShift b o U hk hi s
  have hH : towerHessianMatrix b τ Finset.univ (fieldShift (levelShift L N i K s) U) k 0 =
      (towerHessianMatrix b τ Finset.univ U k 0).submatrix
        ((linkTranslate (levelShift L N i (K - 0) s)).prodCongr (Equiv.refl κ))
        ((linkTranslate (levelShift L N i (K - 0) s)).prodCongr (Equiv.refl κ)) :=
    Matrix.ext fun x y ↦ towerHessianMatrix_fieldShift b τ U k _ x.1 y.1 x.2 y.2
  have hC : Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (fieldShift (levelShift L N i K s) U)) k =
      (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) k).submatrix
        ((linkTranslate (levelShift L N i (K - k) s)).prodCongr (Equiv.refl κ))
        ((linkTranslate (levelShift L N i (K - 0) s)).prodCongr (Equiv.refl κ)) :=
    Matrix.ext fun x y ↦
      towerConstraint_gaussianStepMatrix_fieldShift b U s hk hi x.1 x.2 y.1 y.2
  subst hQ' hS' hQ hS hU'
  rw [hH, hC, hF, transpose_submatrix, transpose_submatrix, Matrix.submatrix_mul_equiv]
  ext (x | x) (y | y) <;> rfl

end Slice

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.blockAverageGenerator_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.blockAverageGenerator_fieldShift

/-- info:
'LatticeGauge.blockAverage_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.blockAverage_fieldShift

/-- info:
'LatticeGauge.torusBlockAverageMap_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusBlockAverageMap_fieldShift

/-- info:
'LatticeGauge.levelShift' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelShift

/-- info:
'LatticeGauge.levelShift_succ' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelShift_succ

/-- info:
'LatticeGauge.levelFieldN_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelFieldN_fieldShift

/-- info:
'LatticeGauge.stepCoord_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepCoord_fieldShift

/-- info:
'LatticeGauge.exists_continuousLinearEquiv_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_continuousLinearEquiv_fieldShift

/-- info:
'LatticeGauge.stepAverageDeriv_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepAverageDeriv_fieldShift

/-- info:
'LatticeGauge.fieldShift_single' depends on
axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fieldShift_single

/-- info:
'LatticeGauge.plaquetteAction_univ_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.plaquetteAction_univ_fieldShift

/-- info:
'LatticeGauge.towerLagrangian_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerLagrangian_fieldShift

/-- info:
'LatticeGauge.towerHessianMatrix_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerHessianMatrix_fieldShift

/-- info:
'LatticeGauge.levelShift_eq_of_eq_succ' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelShift_eq_of_eq_succ

/-- info:
'LatticeGauge.toMatrix_stepAverageDeriv_comp_levelCast_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toMatrix_stepAverageDeriv_comp_levelCast_fieldShift

/-- info:
'LatticeGauge.gaussianStepMatrix_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.gaussianStepMatrix_fieldShift

/-- info:
'LatticeGauge.towerConstraint_gaussianStepMatrix_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerConstraint_gaussianStepMatrix_fieldShift

/-- info:
'LatticeGauge.levelEmbedN_add_levelShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelEmbedN_add_levelShift

/-- info:
'LatticeGauge.towerIndex_add_levelShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerIndex_add_levelShift

/-- info:
'LatticeGauge.mem_towerRoots_add_levelShift_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mem_towerRoots_add_levelShift_iff

/-- info:
'LatticeGauge.levelAxialLink_add_levelShift' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelAxialLink_add_levelShift

/-- info:
'LatticeGauge.exists_equiv_towerDepthSites_add_levelShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_equiv_towerDepthSites_add_levelShift

/-- info:
'LatticeGauge.levelAxialSlice_submatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelAxialSlice_submatrix

/-- info:
'LatticeGauge.exists_towerSlice_gaussianStepMatrix_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerSlice_gaussianStepMatrix_fieldShift

/-- info:
'LatticeGauge.fromBlocks_towerHessianMatrix_add_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fromBlocks_towerHessianMatrix_add_fieldShift
