/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerTranslation
public import GibbsMeasure.Model.LatticeGauge.TowerLineLift
public import GibbsMeasure.Model.LatticeGauge.StepAverageCompare
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ConjIsometry

/-!
# The tower maps at a gauge transformed background

The gauge transformations `u · U` of the fields of the finest torus act on the fluctuations by
the frame rotations `Y ↦ Ad(u⁻¹) Y` (`frameConjInv u`, `twistField_gaugeTransform`). This file
proves the gauge covariance of the linearised averages of the tower of a background `U`, with
no hypothesis on the background:

* `stepAverageDeriv_gaugeTransform`, `frameConjInv_stepAverageDeriv_gaugeTransform`: **the
  one-step linearised average is gauge covariant**,
  `q(u · W) Y (c) = Ad(u(y_c)) q(W) (Ad(u⁻¹) Y) (c)`, that is
  `Ad(ū⁻¹) ∘ q(u · W) = q(W) ∘ Ad(u⁻¹)`, with no differentiability hypothesis: the coordinates
  at `u · W` and at `W` differ by continuous linear equivalences
  (`coe_stepCoord_gaugeTransform`, `ContinuousLinearEquiv.comp_fderiv`,
  `ContinuousLinearEquiv.comp_right_fderiv`); the two differentiability hypotheses of
  `coe_stepAverageDeriv_gaugeTransform` are not needed;
* `toMatrix_frameConjInv_mul_toMatrix_stepAverageDeriv_comp_levelCast`,
  `toMatrix_frameConjInv_mul_gaussianStepMatrix_gaugeTransform`: **the step matrices of the
  Gaussian tower are gauge covariant**: with `Φ_n(u)` the matrix of the frame rotation
  `frameConjInv (levelGaugeN u n)` of level `n` in the basis `levelBasis b n`,
  `Φ_{K-(j+1)}(u) q_j(u · U) = q_j(U) Φ_{K-j}(u)`;
* `toMatrix_frameConjInv_mul_towerConstraint_gaugeTransform`: **the composed constraint is gauge
  covariant**, `Φ_{K-k}(u) Q_k(u · U) = Q_k(U) Φ_K(u)`
  (`Matrix.mul_towerConstraint_eq_towerConstraint_mul`).
* `toMatrix_frameConjInv_eq_reindex_blockDiagonal`, `transpose_toMatrix_frameConjInv_mul_self`:
  **the matrices of the frame rotations are block diagonal over the links**, with the matrix of
  the conjugation by `v(l.site)⁻¹` as the block of the link `l`, **and orthogonal** in a basis
  orthonormal for a cyclic functional, `Φᵀ Φ = 1`; `transpose_toMatrix_frameConjInv`: hence
  the transpose is the matrix of the rotation by the inverse frames, `Φ(v)ᵀ = Φ(v⁻¹)`.
* `exists_transpose_levelAxialSlice_mul_self_eq_diagonal`,
  `transpose_toMatrix_frameConjInv_mul_transpose_levelAxialSlice_mul_self`,
  `transpose_towerSlice_mul_self_gaugeTransform`: **the axial slices and the composed slice at a
  gauge transform**: the Gram form `σ_dᵀ σ_d` of an axial slice is diagonal with a weight that
  depends on the link only, hence invariant under the frame rotations,
  `Φᵀ (σ_dᵀ σ_d) Φ = σ_dᵀ σ_d`; and the Gram form of the composed slice
  `S = (σ₀; σ₁ Q₁; …; σ_k Q_k)` is gauge covariant,
  `S(u · U)ᵀ S(u · U) = Φ_K(u)ᵀ (S(U)ᵀ S(U)) Φ_K(u)` (`Matrix.transpose_mul_towerPullback_mul`).

The Hessian matrix and the saddle matrix at a gauge transform are
`towerHessianMatrix_gaugeTransform` and `fromBlocks_towerHessianMatrix_add_gaugeTransform`
(`CurvatureTowerMagnetic`).
-/

@[expose] public section

namespace LatticeGauge

/-! ### The one-step linearised average at a gauge transform -/

section GaugeStep

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L M : ℕ} [NeZero L]
  [NeZero M]

/-- **Gauge covariance of the one-step linearised average, with no differentiability
hypothesis**: `q(u · W) Y (c) = Ad(u(y_c)) q(W) (Ad(u⁻¹) Y) (c)` at every background `W`, every
gauge function `u` and every coarse link `c`, `y_c` the centre of the block of `c`. The coordinate
of `c` at `u · W` is the coordinate at `W` composed with two continuous linear equivalences,
`Ad(u(y_c))` of the self-adjoint part and `Y ↦ Ad(u⁻¹) Y` of the fields
(`coe_stepCoord_gaugeTransform`), and derivatives commute with such compositions
(`ContinuousLinearEquiv.comp_fderiv`, `ContinuousLinearEquiv.comp_right_fderiv`). It contains
`coe_stepAverageDeriv_gaugeTransform`, whose two differentiability hypotheses are not needed. -/
theorem stepAverageDeriv_gaugeTransform (u : (ι → ZMod (L * M)) → unitary A)
    (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod M) ι) :
    stepAverageDeriv L M
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) Y c =
      selfAdjoint.unitaryConjLinear (u (torusBlockCenter L M c.site))
        (stepAverageDeriv L M W (frameConjInv u Y) c) := by
  obtain ⟨T₀, hT₀, -⟩ := selfAdjoint.exists_linearIsometryEquiv_unitaryConjLinear
    (u (torusBlockCenter L M c.site))
  have hT : ∀ a, T₀.toContinuousLinearEquiv a =
      selfAdjoint.unitaryConjLinear (u (torusBlockCenter L M c.site)) a := hT₀
  generalize T₀.toContinuousLinearEquiv = T at hT
  obtain ⟨F, hF⟩ : ∃ F : (LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) ≃L[ℝ]
      (LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A), ∀ Z, F Z = frameConjInv u Z :=
    ⟨ContinuousLinearEquiv.equivOfInverse (frameConjInv u) (frameConjInv fun x ↦ (u x)⁻¹)
      (frameConjInv_inv_frameConjInv u) (frameConjInv_frameConjInv_inv u), fun _ ↦ rfl⟩
  have hcomp : (fun Z ↦ stepCoord L M
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) Z c) =
      T ∘ ((fun Z ↦ stepCoord L M W Z c) ∘ F) := by
    funext Z
    rw [Function.comp_apply, Function.comp_apply, hT, hF]
    exact Subtype.ext (coe_stepCoord_gaugeTransform u W Z c)
  have h₁ := ContinuousLinearEquiv.comp_fderiv (𝕜 := ℝ) T
    (f := (fun Z ↦ stepCoord L M W Z c) ∘ F)
    (x := (0 : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A))
  have h₂ := ContinuousLinearEquiv.comp_right_fderiv (𝕜 := ℝ) F
    (f := fun Z ↦ stepCoord L M W Z c)
    (x := (0 : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A))
  rw [stepAverageDeriv_apply_eq_fderiv_apply, stepAverageDeriv_apply_eq_fderiv_apply, hcomp,
    h₁, h₂, map_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, hT, hF]

/-- **The one-step linearised average intertwines the frame rotations**: for every background
`W` and gauge function `u`, `Ad(ū⁻¹) ∘ q(u · W) = q(W) ∘ Ad(u⁻¹)`, where `Ad(u⁻¹)` rotates the
fields on the fine links by the inverse frames at their initial sites (`frameConjInv u`) and
`ū = u ∘ torusBlockCenter` is the gauge function restricted to the centres of the blocks
(`stepAverageDeriv_gaugeTransform`). No differentiability is asked. -/
theorem frameConjInv_stepAverageDeriv_gaugeTransform (u : (ι → ZMod (L * M)) → unitary A)
    (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) :
    frameConjInv (fun z ↦ u (torusBlockCenter L M z)) (stepAverageDeriv L M
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) Y) =
      stepAverageDeriv L M W (frameConjInv u Y) := by
  funext c
  refine Subtype.ext ?_
  rw [coe_frameConjInv_apply, stepAverageDeriv_gaugeTransform,
    selfAdjoint.coe_unitaryConjLinear_apply]
  simp only [← Unitary.star_eq_inv, Unitary.coe_star, star_star, ← mul_assoc,
    Unitary.star_mul_self_of_mem (u (torusBlockCenter L M c.site)).2, one_mul]
  rw [mul_assoc, Unitary.star_mul_self_of_mem (u (torusBlockCenter L M c.site)).2, mul_one]

end GaugeStep

/-! ### The step matrices and the composed constraint at a gauge transform -/

section GaugeMatrix

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The matrix of the one-step linearised average at a gauge transform**: for levels
`m = n + 1` with `n < K`, a gauge function `u` of the finest torus and a background `W` of level
`n + 1`, the matrices `Φ_n(u)` and `Φ_m(u)` of the frame rotations
`frameConjInv (levelGaugeN u ·)` of the levels `n` and `m`, in the bases `levelBasis b`,
intertwine the matrices of the linearised averages at `ū^{n+1} · W` and at `W`:
`Φ_n(u) [q(ū^{n+1} · W)] = [q(W)] Φ_m(u)` (`frameConjInv_stepAverageDeriv_gaugeTransform`,
`levelGaugeN_succ`). -/
theorem toMatrix_frameConjInv_mul_toMatrix_stepAverageDeriv_comp_levelCast
    (b : Module.Basis κ ℝ (selfAdjoint A)) {m n : ℕ} (h : m = n + 1) (hn : n < K)
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι → unitary A)
    {W' : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι → unitary A}
    (hW' : W' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (levelGaugeN A L N K u (n + 1)) W) :
    LinearMap.toMatrix (levelBasis b n) (levelBasis b n)
        (frameConjInv (levelGaugeN A L N K u n)).toLinearMap *
      LinearMap.toMatrix (levelBasis b m) (levelBasis b n)
        ((stepAverageDeriv L (towerSize L N n) W').toLinearMap ∘ₗ
          (levelCast ι A L N h).toLinearMap) =
    LinearMap.toMatrix (levelBasis b m) (levelBasis b n)
        ((stepAverageDeriv L (towerSize L N n) W).toLinearMap ∘ₗ
          (levelCast ι A L N h).toLinearMap) *
      LinearMap.toMatrix (levelBasis b m) (levelBasis b m)
        (frameConjInv (levelGaugeN A L N K u m)).toLinearMap := by
  subst h
  subst hW'
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  refine congrArg (LinearMap.toMatrix (levelBasis b (n + 1)) (levelBasis b n))
    (LinearMap.ext fun Y ↦ ?_)
  have hu : levelGaugeN A L N K u n = fun z ↦
      levelGaugeN A L N K u (n + 1) (torusBlockCenter L (towerSize L N n) z) :=
    funext fun z ↦ levelGaugeN_succ u hn z
  change frameConjInv (levelGaugeN A L N K u n) (stepAverageDeriv L (towerSize L N n)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (levelGaugeN A L N K u (n + 1)) W) Y) =
    stepAverageDeriv L (towerSize L N n) W (frameConjInv (levelGaugeN A L N K u (n + 1)) Y)
  rw [hu]
  exact frameConjInv_stepAverageDeriv_gaugeTransform (L := L) (M := towerSize L N n) _ W Y

/-- **The step matrices of the Gaussian tower are gauge covariant**: for every background `U`,
every gauge function `u` of the finest torus and every step `j < K`, the matrices
`Φ_n(u) = [frameConjInv (levelGaugeN u n)]` of the frame rotations of the levels, in the bases
`levelBasis b`, intertwine the step matrices at `u · U` and at `U`:
`Φ_{K-(j+1)}(u) q_j(u · U) = q_j(U) Φ_{K-j}(u)`. No hypothesis on the background and no
differentiability is asked (`levelFieldN_gaugeTransform`,
`toMatrix_frameConjInv_mul_toMatrix_stepAverageDeriv_comp_levelCast`). -/
theorem toMatrix_frameConjInv_mul_gaussianStepMatrix_gaugeTransform
    (b : Module.Basis κ ℝ (selfAdjoint A)) (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ} (hj : j < K) :
    LinearMap.toMatrix (levelBasis b (K - (j + 1))) (levelBasis b (K - (j + 1)))
        (frameConjInv (levelGaugeN A L N K u (K - (j + 1)))).toLinearMap *
      gaussianStepMatrix b
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) j =
    gaussianStepMatrix b U j *
      LinearMap.toMatrix (levelBasis b (K - j)) (levelBasis b (K - j))
        (frameConjInv (levelGaugeN A L N K u (K - j))).toLinearMap := by
  simp only [gaussianStepMatrix, hj, ↓reduceDIte]
  exact toMatrix_frameConjInv_mul_toMatrix_stepAverageDeriv_comp_levelCast b (by omega)
    (by omega) u _ (levelFieldN_gaugeTransform u U (by omega))

/-- **The composed constraint of the Gaussian tower is gauge covariant**: for every background
`U`, every gauge function `u` of the finest torus and every `k`, the matrices `Φ_n(u)` of the
frame rotations of the levels intertwine the composed constraints `Q_k` of the step matrices
at `u · U` and at `U`: `Φ_{K-k}(u) Q_k(u · U) = Q_k(U) Φ_K(u)`
(`toMatrix_frameConjInv_mul_gaussianStepMatrix_gaugeTransform`,
`Matrix.mul_towerConstraint_eq_towerConstraint_mul`). -/
theorem toMatrix_frameConjInv_mul_towerConstraint_gaugeTransform
    (b : Module.Basis κ ℝ (selfAdjoint A)) (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {k : ℕ} (hk : k ≤ K) :
    LinearMap.toMatrix (levelBasis b (K - k)) (levelBasis b (K - k))
        (frameConjInv (levelGaugeN A L N K u (K - k))).toLinearMap *
      Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)) k =
    Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) k *
      LinearMap.toMatrix (levelBasis b (K - 0)) (levelBasis b (K - 0))
        (frameConjInv (levelGaugeN A L N K u (K - 0))).toLinearMap :=
  Matrix.mul_towerConstraint_eq_towerConstraint_mul
    (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) (gaussianStepMatrix b U)
    (gaussianStepMatrix b
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U))
    (fun j ↦ LinearMap.toMatrix (levelBasis b (K - j)) (levelBasis b (K - j))
      (frameConjInv (levelGaugeN A L N K u (K - j))).toLinearMap) k
    (fun j hj ↦ toMatrix_frameConjInv_mul_gaussianStepMatrix_gaugeTransform b u U (by omega))

end GaugeMatrix

/-! ### The matrices of the frame rotations -/

section FrameMatrix

open Matrix

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The matrix of a frame rotation is block diagonal over the links**: in the basis
`levelBasis b n` of the fields of a level, the matrix of `frameConjInv v` is the block diagonal
matrix whose block at the link `l` is the matrix, in the basis `b`, of the conjugation by
`v(l.site)⁻¹` (`Matrix.blockDiagonal` with the two factors of the index exchanged). -/
theorem toMatrix_frameConjInv_eq_reindex_blockDiagonal (b : Module.Basis κ ℝ (selfAdjoint A))
    (n : ℕ) (v : (ι → ZMod (towerSize L N n)) → unitary A) :
    LinearMap.toMatrix (levelBasis b n) (levelBasis b n) (frameConjInv v).toLinearMap =
      Matrix.reindex (Equiv.prodComm κ _) (Equiv.prodComm κ _)
        (Matrix.blockDiagonal fun l : LatticeLink (ι → ZMod (towerSize L N n)) ι ↦
          LinearMap.toMatrix b b (selfAdjoint.unitaryConjLinear (v l.site)⁻¹)) := by
  ext ⟨l, a⟩ ⟨l', a'⟩
  have e : levelBasis b n (l', a') = Pi.single l' (b a') := by simp [levelBasis]
  rw [LinearMap.toMatrix_apply, e, levelBasis_repr_apply]
  change b.repr (frameConjInv v (Pi.single l' (b a')) l) a =
    if l = l' then LinearMap.toMatrix b b (selfAdjoint.unitaryConjLinear (v l.site)⁻¹) a a'
    else 0
  by_cases h : l = l'
  · subst h
    rw [ite_eq_left rfl, LinearMap.toMatrix_apply]
    refine congrArg (fun z ↦ b.repr z a) (Subtype.ext ?_)
    rw [coe_frameConjInv_apply, Pi.single_eq_same, selfAdjoint.coe_unitaryConjLinear_apply]
  · have hz : frameConjInv v (Pi.single l' (b a')) l = 0 := by
      refine Subtype.ext ?_
      rw [coe_frameConjInv_apply, Pi.single_eq_of_ne h]
      simp
    rw [ite_eq_right h, hz, map_zero]
    rfl

/-- **The matrices of the frame rotations are orthogonal in a basis orthonormal for a trace**:
if `τ` is cyclic and `τ (b a b a') = δ_{a a'}`, the matrix `Φ` of `frameConjInv v` in the basis
`levelBasis b n` satisfies `Φᵀ Φ = 1` (`toMatrix_frameConjInv_eq_reindex_blockDiagonal`,
`selfAdjoint.transpose_toMatrix_unitaryConjLinear_mul_self`). -/
theorem transpose_toMatrix_frameConjInv_mul_self {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (n : ℕ)
    (v : (ι → ZMod (towerSize L N n)) → unitary A) :
    (LinearMap.toMatrix (levelBasis b n) (levelBasis b n) (frameConjInv v).toLinearMap)ᵀ *
      LinearMap.toMatrix (levelBasis b n) (levelBasis b n) (frameConjInv v).toLinearMap = 1 := by
  have hM : (fun l : LatticeLink (ι → ZMod (towerSize L N n)) ι ↦
      (LinearMap.toMatrix b b (selfAdjoint.unitaryConjLinear (v l.site)⁻¹))ᵀ *
        LinearMap.toMatrix b b (selfAdjoint.unitaryConjLinear (v l.site)⁻¹)) = 1 :=
    funext fun l ↦ selfAdjoint.transpose_toMatrix_unitaryConjLinear_mul_self hτ hb _
  rw [toMatrix_frameConjInv_eq_reindex_blockDiagonal, Matrix.transpose_reindex,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul, hM, Matrix.blockDiagonal_one,
    Matrix.submatrix_one_equiv]

/-- **The transpose of the matrix of a frame rotation is the matrix of the rotation by the
inverse frames**, in a basis orthonormal for a cyclic functional: `Φ(v)ᵀ = Φ(v⁻¹)`
(`transpose_toMatrix_frameConjInv_mul_self`, `frameConjInv_frameConjInv_inv`). -/
theorem transpose_toMatrix_frameConjInv {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (n : ℕ)
    (v : (ι → ZMod (towerSize L N n)) → unitary A) :
    (LinearMap.toMatrix (levelBasis b n) (levelBasis b n) (frameConjInv v).toLinearMap)ᵀ =
      LinearMap.toMatrix (levelBasis b n) (levelBasis b n)
        (frameConjInv fun x ↦ (v x)⁻¹).toLinearMap := by
  have h2 : LinearMap.toMatrix (levelBasis b n) (levelBasis b n) (frameConjInv v).toLinearMap *
      LinearMap.toMatrix (levelBasis b n) (levelBasis b n)
        (frameConjInv fun x ↦ (v x)⁻¹).toLinearMap = 1 := by
    have e : (frameConjInv (ι := ι) v).toLinearMap ∘ₗ
        (frameConjInv (ι := ι) fun x ↦ (v x)⁻¹).toLinearMap = LinearMap.id := by
      refine LinearMap.ext fun Y ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.coe_coe]
      exact frameConjInv_frameConjInv_inv v Y
    rw [← LinearMap.toMatrix_comp (levelBasis b n) (levelBasis b n) (levelBasis b n), e,
      LinearMap.toMatrix_id]
  exact left_inv_eq_right_inv (transpose_toMatrix_frameConjInv_mul_self hτ hb n v) h2

end FrameMatrix

/-! ### The axial slices and the composed slice at a gauge transform -/

section GaugeSlice

open Matrix

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The Gram form of an axial slice is diagonal, with a weight that depends on the link only**:
`σ_dᵀ σ_d` is the diagonal matrix whose entry at the coordinate `(l, a)` of the fields of level
`K - d` is a weight `w l` (in the proof, the number of sites of depth `d` whose axial link is
`l`). -/
theorem exists_transpose_levelAxialSlice_mul_self_eq_diagonal (o : List ι) (k d : ℕ) :
    ∃ w : LatticeLink (ι → ZMod (towerSize L N (K - d))) ι → ℝ,
      (levelAxialSlice ι κ L N K o k d)ᵀ * levelAxialSlice ι κ L N K o k d =
        Matrix.diagonal fun c : levelCoordIndex ι κ L N (K - d) ↦ w c.1 := by
  refine ⟨fun l ↦ ∑ x : towerDepthSites ι L N K k d,
    if levelAxialLink L N o (K - d) (towerIndex L N K (K - d) x.1) = some l then 1 else 0, ?_⟩
  ext c c'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.diagonal_apply]
  simp only [Matrix.transpose_apply, levelAxialSlice, Matrix.of_apply]
  by_cases hc : c = c'
  · subst hc
    rw [ite_eq_left rfl]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single c.2]
    · by_cases hx : levelAxialLink L N o (K - d) (towerIndex L N K (K - d) x.1) = some c.1
      · simp [hx]
      · simp [hx]
    · intro a _ ha
      simp [ha]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    split_ifs with h₁ h₂
    · exact absurd (Prod.ext (Option.some.inj (h₁.1.symm.trans h₂.1)) (h₁.2.symm.trans h₂.2)) hc
    all_goals simp

/-- **The Gram forms of the axial slices are invariant under the frame rotations**: for a cyclic
`τ`, a basis `b` orthonormal for `τ` and a gauge function `v` of level `K - d`, the matrix `Φ` of
`frameConjInv v` in the basis `levelBasis b (K - d)` satisfies `Φᵀ (σ_dᵀ σ_d) Φ = σ_dᵀ σ_d`:
the Gram form is diagonal with a weight that depends on the link only, `Φ` is block diagonal
over the links and orthogonal
(`exists_transpose_levelAxialSlice_mul_self_eq_diagonal`,
`toMatrix_frameConjInv_eq_reindex_blockDiagonal`, `transpose_toMatrix_frameConjInv_mul_self`). -/
theorem transpose_toMatrix_frameConjInv_mul_transpose_levelAxialSlice_mul_self {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (o : List ι) (k d : ℕ)
    (v : (ι → ZMod (towerSize L N (K - d))) → unitary A) :
    (LinearMap.toMatrix (levelBasis b (K - d)) (levelBasis b (K - d))
          (frameConjInv v).toLinearMap)ᵀ *
        ((levelAxialSlice ι κ L N K o k d)ᵀ * levelAxialSlice ι κ L N K o k d) *
        LinearMap.toMatrix (levelBasis b (K - d)) (levelBasis b (K - d))
          (frameConjInv v).toLinearMap =
      (levelAxialSlice ι κ L N K o k d)ᵀ * levelAxialSlice ι κ L N K o k d := by
  obtain ⟨w, hw⟩ := exists_transpose_levelAxialSlice_mul_self_eq_diagonal (ι := ι) (κ := κ)
    (L := L) (N := N) (K := K) o k d
  have hΦ := transpose_toMatrix_frameConjInv_mul_self hτ hb (K - d) v
  have hcomm : Matrix.diagonal (fun c : levelCoordIndex ι κ L N (K - d) ↦ w c.1) *
      LinearMap.toMatrix (levelBasis b (K - d)) (levelBasis b (K - d))
        (frameConjInv v).toLinearMap =
      LinearMap.toMatrix (levelBasis b (K - d)) (levelBasis b (K - d))
        (frameConjInv v).toLinearMap *
        Matrix.diagonal (fun c : levelCoordIndex ι κ L N (K - d) ↦ w c.1) := by
    ext ⟨l, a⟩ ⟨l', a'⟩
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : l = l'
    · subst h
      exact mul_comm _ _
    · have h0 : LinearMap.toMatrix (levelBasis b (K - d)) (levelBasis b (K - d))
          (frameConjInv v).toLinearMap (l, a) (l', a') = 0 := by
        rw [toMatrix_frameConjInv_eq_reindex_blockDiagonal]
        change (if l = l' then
          LinearMap.toMatrix b b (selfAdjoint.unitaryConjLinear (v l.site)⁻¹) a a' else 0) = 0
        exact ite_eq_right h
      rw [h0, mul_zero, zero_mul]
  rw [hw, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hΦ, Matrix.one_mul]

/-- **The form of the composed slice of the axial gauges is gauge covariant**: for a cyclic `τ`,
a basis `b` orthonormal for `τ`, every background `U`, every gauge function `u` of the finest
torus and `k ≤ K`, the Gram form of the composed slice `S = (σ₀; σ₁ Q₁; …; σ_k Q_k)` of the axial
slices satisfies `S(u · U)ᵀ S(u · U) = Φ_K(u)ᵀ (S(U)ᵀ S(U)) Φ_K(u)`, `Φ_K(u)` the matrix of the
frame rotation of the finest level (`Matrix.transpose_towerSlice_mul_self`,
`Matrix.transpose_mul_towerPullback_mul`,
`toMatrix_frameConjInv_mul_gaussianStepMatrix_gaugeTransform`,
`transpose_toMatrix_frameConjInv_mul_transpose_levelAxialSlice_mul_self`). No hypothesis on the
background is asked. -/
theorem transpose_towerSlice_mul_self_gaugeTransform {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (o : List ι)
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {k : ℕ} (hk : k ≤ K) :
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
      (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ S', S' = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    S'ᵀ * S' =
      (LinearMap.toMatrix (levelBasis b (K - 0)) (levelBasis b (K - 0))
          (frameConjInv (levelGaugeN A L N K u (K - 0))).toLinearMap)ᵀ * (Sᵀ * S) *
        LinearMap.toMatrix (levelBasis b (K - 0)) (levelBasis b (K - 0))
          (frameConjInv (levelGaugeN A L N K u (K - 0))).toLinearMap := by
  intro S hS S' hS'
  subst hS hS'
  have h₀ := transpose_toMatrix_frameConjInv_mul_transpose_levelAxialSlice_mul_self hτ hb o k 0
    (levelGaugeN A L N K u (K - 0))
  have hP := Matrix.transpose_mul_towerPullback_mul
    (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) (gaussianStepMatrix b U)
    (gaussianStepMatrix b
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U))
    (fun j ↦ (levelAxialSlice ι κ L N K o k (j + 1))ᵀ * levelAxialSlice ι κ L N K o k (j + 1))
    (fun j ↦ (levelAxialSlice ι κ L N K o k (j + 1))ᵀ * levelAxialSlice ι κ L N K o k (j + 1))
    (fun j ↦ LinearMap.toMatrix (levelBasis b (K - j)) (levelBasis b (K - j))
      (frameConjInv (levelGaugeN A L N K u (K - j))).toLinearMap) k
    (fun j hj ↦ toMatrix_frameConjInv_mul_gaussianStepMatrix_gaugeTransform b u U (by omega))
    (fun j _ ↦ transpose_toMatrix_frameConjInv_mul_transpose_levelAxialSlice_mul_self hτ hb o k
      (j + 1) (levelGaugeN A L N K u (K - (j + 1))))
  rw [Matrix.transpose_towerSlice_mul_self, Matrix.transpose_towerSlice_mul_self, Matrix.mul_add,
    Matrix.add_mul]
  exact (congrArg₂ (· + ·) h₀ hP).symm

end GaugeSlice

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.stepAverageDeriv_gaugeTransform' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepAverageDeriv_gaugeTransform

/-- info:
'LatticeGauge.frameConjInv_stepAverageDeriv_gaugeTransform' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.frameConjInv_stepAverageDeriv_gaugeTransform

/-- info:
'LatticeGauge.toMatrix_frameConjInv_mul_toMatrix_stepAverageDeriv_comp_levelCast' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toMatrix_frameConjInv_mul_toMatrix_stepAverageDeriv_comp_levelCast

/-- info:
'LatticeGauge.toMatrix_frameConjInv_mul_gaussianStepMatrix_gaugeTransform' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toMatrix_frameConjInv_mul_gaussianStepMatrix_gaugeTransform

/-- info:
'LatticeGauge.toMatrix_frameConjInv_mul_towerConstraint_gaugeTransform' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toMatrix_frameConjInv_mul_towerConstraint_gaugeTransform

/-- info:
'LatticeGauge.toMatrix_frameConjInv_eq_reindex_blockDiagonal' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toMatrix_frameConjInv_eq_reindex_blockDiagonal

/-- info:
'LatticeGauge.transpose_toMatrix_frameConjInv_mul_self' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.transpose_toMatrix_frameConjInv_mul_self

/-- info:
'LatticeGauge.exists_transpose_levelAxialSlice_mul_self_eq_diagonal' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_transpose_levelAxialSlice_mul_self_eq_diagonal

/-- info:
'LatticeGauge.transpose_toMatrix_frameConjInv_mul_transpose_levelAxialSlice_mul_self' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.transpose_toMatrix_frameConjInv_mul_transpose_levelAxialSlice_mul_self

/-- info:
'LatticeGauge.transpose_towerSlice_mul_self_gaugeTransform' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.transpose_towerSlice_mul_self_gaugeTransform

/-- info:
'LatticeGauge.transpose_toMatrix_frameConjInv' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.transpose_toMatrix_frameConjInv
