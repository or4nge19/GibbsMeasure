/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintScale

/-!
# The derivative of the retained rows at a background, on the layered space

**Against the print's setting, first.** At the backgrounds whose loops of every level are within
`r` of `1` (`TowerLoopsNear`) only; the layered space is the flat curl-aware one
(`layerCurlScaling`), not the space of the fluctuation with the covariant gradient relative to
`U₀` of T. Bałaban, CMP 102 (1985), 277, (19), p. 281; the rows are the unnormalised
`Q_{K-j}(U₀, Z)` (the print's (3.14), T. Bałaban, CMP 99 (1985), 389, p. 393, divides by
`L^j η`).

* `exists_fderiv_structureNewCoordC_layer`: the derivative at `0` of the retained rows at `U₀` on
  the layered space is, row by row, the block-sum average `Q^B_j(U₀)` (CMP 99 (3.14)–(3.15),
  p. 393, at `U₀`) on the real and the imaginary part of the field: the background form of
  `fderiv_structureNewCoordC_one_layer`.
* `exists_repr_fderiv_structureNewCoordC_layer`: the same in the coordinates of a real basis `b`
  of `selfAdjoint A`: the real and the imaginary parts of the row `(j, c)`, in the basis `b`, are
  the matrix of `Q^B_j(U₀)` in the bases `levelBasis b K`, `levelBasis b j` applied to the
  coordinates of the real and the imaginary part of the field.

## References

* T. Bałaban, *Averaging operations for lattice gauge theories*, Comm. Math. Phys. 98 (1985),
  17–51, (124).
* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.14)–(3.15), p. 393.
-/

@[expose] public section

open Complex
open scoped Matrix

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- **The derivative of the retained rows at a background on the layered space** (AGAINST THE
PRINT'S SETTING, FIRST: at the backgrounds whose loops of every level are within `r` of `1` only;
the layered space is the flat curl-aware one, not the space of the fluctuation with the
covariant gradient relative to `U₀` of T. Bałaban, CMP 102 (1985), 277, (19), p. 281; the rows
are unnormalised, the print's (3.14), CMP 99 (1985), 389, p. 393, divides by `L^j η`): there is
`r > 0`, depending on `A` and `L` only, such that for every choice of contours `F`, every tower
`N, K`, every domain sequence `Ω`, every family of rows `R` and every background `U₀` whose loops
of every level are within `r` of `1`, the derivative at `0` of `Z ↦ (Q_{K-j}(U₀, Z)_b)_{j, b}` on
the layered space maps `B` to `Q^B_j(U₀) (ℜ B) b + i Q^B_j(U₀) (ℑ B) b` (the linear part of
(3.14) up to the factor `L^j η`, (3.15) at `U₀`): `exists_towerNewCoordC` gives the analyticity
of each level at `0`, `exists_fderiv_towerNewCoordC` its value on Hermitian fields. -/
theorem exists_fderiv_structureNewCoordC_layer [FiniteDimensional ℂ A] : ∃ r > 0,
    ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (N K : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ B : ScaledSup (layerCurlScaling A L K N Ω),
        fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          structureNewCoordC F U R (ScaledSup.toFun Z)) 0 B = fun (j : Fin (K + 1)) (b : R j) ↦
          (towerBlockSumAverage F U j (fun l ↦ realPart (ScaledSup.toFun B l)) b.1 : A) +
            I • (towerBlockSumAverage F U j
              (fun l ↦ imaginaryPart (ScaledSup.toFun B l)) b.1 : A) := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_towerNewCoordC (ι := ι) (A := A) (L := L)
  obtain ⟨r₂, hr₂, H₂⟩ := exists_fderiv_towerNewCoordC (ι := ι) (A := A) (L := L)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun F N K _ Ω R U hU B ↦ ?_⟩
  have hU₁ : TowerLoopsNear A L N K r₁ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le (min_le_left _ _)
  have hU₂ : TowerLoopsNear A L N K r₂ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le (min_le_right _ _)
  set T := (ScaledSup.equiv (layerCurlScaling A L K N Ω) :
    ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ] LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    with hTdef
  have hTB (Z : ScaledSup (layerCurlScaling A L K N Ω)) : T Z = ScaledSup.toFun Z := rfl
  have hj (j : Fin (K + 1)) (b : R j) : HasFDerivAt
      (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        towerNewCoordC F U j (ScaledSup.toFun Z) b)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink
        (ι → ZMod (towerSize L N j)) ι ↦ A) b.1).comp ((fderiv ℂ (towerNewCoordC F U j) 0).comp
          T)) 0 := by
    have h1 : HasFDerivAt (towerNewCoordC F U j) (fderiv ℂ (towerNewCoordC F U j) 0) (T 0) := by
      rw [map_zero]
      exact (H₁ N K U hU₁ F j.is_le).2.1.differentiableAt.hasFDerivAt
    refine ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink
      (ι → ZMod (towerSize L N j)) ι ↦ A) b.1).hasFDerivAt.comp 0
        (h1.comp 0 T.hasFDerivAt)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z ↦ ?_)
    simp only [Function.comp_apply, hTB, ContinuousLinearMap.proj_apply]
  have hΦ := hasFDerivAt_pi.2 fun j ↦ hasFDerivAt_pi.2 fun b ↦ hj j b
  unfold structureNewCoordC
  rw [hΦ.fderiv]
  funext j b
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  rw [hTB]
  have hdec : ScaledSup.toFun B =
      (fun l ↦ ((realPart (ScaledSup.toFun B l) : selfAdjoint A) : A)) +
        I • fun l ↦ ((imaginaryPart (ScaledSup.toFun B l) : selfAdjoint A) : A) := by
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, realPart_add_I_smul_imaginaryPart]
  conv_lhs => rw [hdec, map_add, map_smul]
  rw [H₂ N K U hU₂ F j.is_le, H₂ N K U hU₂ F j.is_le]
  rfl

variable (A L) in
/-- **The derivative of the retained rows at a background in the coordinates of a basis**
(AGAINST THE PRINT'S SETTING, FIRST: as `exists_fderiv_structureNewCoordC_layer`, at the
backgrounds whose loops are within `r` of `1`, on the flat curl-aware layered space): with the
radius of that statement, for every real basis `b` of `selfAdjoint A`, every background `U₀` as
there, every field `B` of the layered space, every row `c` of level `j` and every index `a` of the
basis, the coordinate `a` in the basis `b` of the real part of the row `(j, c)` of
`Φ′_{U₀}(0) B` is the entry `(c, a)` of the matrix of the block-sum average `Q^B_j(U₀)` in the
bases `levelBasis b K`, `levelBasis b j` applied to the coordinates of `ℜ B`, and the same for the
imaginary parts (T. Bałaban, CMP 99 (1985), 389, (3.14)–(3.15), p. 393, at `U₀`, in the
coordinates of a basis of the Lie algebra). -/
theorem exists_repr_fderiv_structureNewCoordC_layer [FiniteDimensional ℂ A] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A)) : ∃ r > 0,
    ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (N K : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ (B : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1)) (c : R j) (a : κ),
        b.repr (realPart (fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            structureNewCoordC F U R (ScaledSup.toFun Z)) 0 B j c)) a =
          (LinearMap.toMatrix (levelBasis b K) (levelBasis b j) (towerBlockSumAverage F U j) *ᵥ
            (levelBasis b K).repr (fun l ↦ realPart (ScaledSup.toFun B l))) (c.1, a) ∧
        b.repr (imaginaryPart (fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            structureNewCoordC F U R (ScaledSup.toFun Z)) 0 B j c)) a =
          (LinearMap.toMatrix (levelBasis b K) (levelBasis b j) (towerBlockSumAverage F U j) *ᵥ
            (levelBasis b K).repr (fun l ↦ imaginaryPart (ScaledSup.toFun B l))) (c.1, a) := by
  obtain ⟨r, hr, H⟩ := exists_fderiv_structureNewCoordC_layer A L (ι := ι)
  refine ⟨r, hr, fun F N K _ Ω R U hU B j c a ↦ ?_⟩
  rw [H F N K Ω R U hU B, LinearMap.toMatrix_mulVec_repr, LinearMap.toMatrix_mulVec_repr,
    levelBasis_repr_apply, levelBasis_repr_apply]
  constructor <;> simp only [map_add, realPart_I_smul, imaginaryPart_I_smul,
    selfAdjoint.realPart_coe, selfAdjoint.imaginaryPart_coe, neg_zero, add_zero, zero_add]

end LatticeGauge
