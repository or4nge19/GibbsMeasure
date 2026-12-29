/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormBlockSpinReal
public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrection
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.MapStarRingEndInv

/-!
# `Δ_π`, the Landau gauge function and the average of gauge transformations are real

The fields of T. Bałaban, CMP 99 (1985), 389, and CMP 102 (1985), 277, are real. On the carrier
the colour of a link is the adjoint representation in the coordinates of a basis orthonormal for
`τ`, whose entries are real; every operator of the gauge complement is then fixed by the entrywise
conjugation, at every unitary background and for every contour family. All links of the torus
stand in the place of the source's domain with Dirichlet conditions (CMP 99, p. 417).

* `starRingEnd_contourStep_apply_single_eq`, `starRingEnd_contourFrame_apply_single_eq`,
  `Multiscale.starRingEnd_gaugeAverageKernel_apply_single_eq`: the averages of gauge
  transformations have real entries;
* `Multiscale.map_starRingEnd_cellKernelMatrix_gaugeAverageKernel`: the averaging `Q′` is real;
* `map_starRingEnd_torusHessianMatrix`, `Multiscale.map_starRingEnd_multiscaleLandauGauge`: the
  Hessian `Δ(U)` and the Landau gauge function `G′ R D*` are real;
* `Multiscale.isSymm_gaugeComplementHessian`: `Δ_π` is real and symmetric at a real `Q′`;
* `Multiscale.map_starRingEnd_pulledInverse_and_constrainedMinimizer`:
  `G⁻¹ = Δ_π + D R D* + Qbᴴ Wb Qb` and `H = G Qbᴴ (Qb G Qbᴴ)⁻¹` are real for real `Q′`, `Qb`, `Wb`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge

/-! ### The averages of gauge transformations have real entries -/

/-- **The averaged contour step of a representation with real entries has real entries**: so is
`|F_n|⁻¹ Σ_Γ ρ(U(Γ))` for every contour family `F` (the step of CMP 99, (3.19)). -/
theorem starRingEnd_contourStep_apply_single_eq {ι B κ : Type*} [Fintype ι] [LinearOrder ι]
    [CStarAlgebra B] [Fintype κ] [DecidableEq κ] {L N K : ℕ}
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (m : ℕ)
    (x : ι → ZMod (towerSize L N K))
    {ρ : unitary B → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hρ : ∀ u i j, starRingEnd ℂ (((ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1)) i) =
      ((ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i)
    (i j : κ) :
    starRingEnd ℂ ((contourStep (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) L N K F U m x ρ
      (EuclideanSpace.single j 1)) i) =
      (contourStep (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) L N K F U m x ρ
        (EuclideanSpace.single j 1)) i := by
  simp only [contourStep, _root_.smul_apply, _root_.sum_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, Complex.real_smul, map_mul, map_sum, Complex.conj_ofReal, hρ]

/-- **The averaged contour frame of a representation with real entries has real entries**, for
every contour family, depth and site. -/
theorem starRingEnd_contourFrame_apply_single_eq {ι B κ : Type*} [Fintype ι] [LinearOrder ι]
    [CStarAlgebra B] [Fintype κ] [DecidableEq κ] {L N K : ℕ}
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (m : ℕ)
    (x : ι → ZMod (towerSize L N K))
    {ρ : unitary B → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hρ : ∀ u i j, starRingEnd ℂ (((ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1)) i) =
      ((ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i)
    (i j : κ) :
    starRingEnd ℂ ((contourFrame (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) L N K F U m x ρ
      (EuclideanSpace.single j 1)) i) =
      (contourFrame (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) L N K F U m x ρ
        (EuclideanSpace.single j 1)) i := by
  induction m generalizing i j with
  | zero =>
    rw [contourFrame_zero]
    exact EuclideanSpace.starRingEnd_one_apply_single_eq i j
  | succ m ih =>
    rw [contourFrame_succ]
    exact EuclideanSpace.starRingEnd_mul_apply_single_eq
      (fun i j ↦ starRingEnd_contourStep_apply_single_eq F U (K - (m + 1)) x hρ i j)
      (fun i j ↦ ih i j) i j

/-- **The adjoint representation has real entries** in the coordinates of a basis orthonormal for
a cyclic `τ`. -/
theorem starRingEnd_adjointColour_apply_single_eq {A κ : Type*} [CStarAlgebra A] [Fintype κ]
    [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (u : unitary A) (i j : κ) :
    starRingEnd ℂ (((selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i) =
      ((selfAdjoint.adjointColour b τ hτ hb u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1)) i := by
  simp only [selfAdjoint.adjointColour_apply_single, Complex.conj_ofReal]

/-- **The Hessian matrix is real** (CMP 99, (3.7), (3.10), on all links of the torus): its entries
are real second derivatives of the action, for every real `τ`, basis `b` and background `W`. -/
theorem map_starRingEnd_torusHessianMatrix {ι A κ : Type*} [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (W : LatticeLink (ι → ZMod n) ι → unitary A) :
    (torusHessianMatrix b τ W).map (starRingEnd ℂ) = torusHessianMatrix b τ W := by
  ext p q
  rw [Matrix.map_apply, torusHessianMatrix_apply, Complex.conj_ofReal]

namespace Multiscale

/-- **The kernel of the average of gauge transformations has real entries** for a representation
with real entries (CMP 99, (3.19)). -/
theorem starRingEnd_gaugeAverageKernel_apply_single_eq {ι B κ : Type*} [Fintype ι]
    [LinearOrder ι] [CStarAlgebra B] [Fintype κ] [DecidableEq κ] {L N K : ℕ}
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B)
    (c x : ι → ZMod (towerSize L N K))
    {ρ : unitary B → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hρ : ∀ u i j, starRingEnd ℂ (((ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1)) i) =
      ((ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i)
    (i j : κ) :
    starRingEnd ℂ ((gaugeAverageKernel L N K F k Ω U c x ρ (EuclideanSpace.single j 1)) i) =
      (gaugeAverageKernel L N K F k Ω U c x ρ (EuclideanSpace.single j 1)) i :=
  starRingEnd_contourFrame_apply_single_eq F U _ x hρ i j

/-- **The matrix of a cell kernel with real entries is real**: if every `M c x` has real entries,
`cellKernelMatrix L k Ω M` is fixed by the entrywise conjugation. -/
theorem map_starRingEnd_cellKernelMatrix {ι κ : Type*} [Fintype ι] [DecidableEq κ] {n : ℕ}
    (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    {M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hM : ∀ c x i j, starRingEnd ℂ ((M c x (EuclideanSpace.single j 1)) i) =
      (M c x (EuclideanSpace.single j 1)) i) :
    (cellKernelMatrix L k Ω M).map (starRingEnd ℂ) = cellKernelMatrix L k Ω M := by
  ext r y
  rw [Matrix.map_apply]
  simp only [cellKernelMatrix, Matrix.of_apply]
  split_ifs
  · exact hM _ _ _ _
  · exact map_zero _

/-- **The averaging `Q′` of the gauge functions is real** (CMP 99, (3.19)): at the adjoint
representation `Ad W`, for every contour family and every background `W`. -/
theorem map_starRingEnd_cellKernelMatrix_gaugeAverageKernel {ι A κ : Type*} [Fintype ι]
    [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {L N K : ℕ}
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) :
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω W c z
      (selfAdjoint.adjointColour b τ hτ hb))).map (starRingEnd ℂ) =
      cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω W c z
        (selfAdjoint.adjointColour b τ hτ hb)) :=
  map_starRingEnd_cellKernelMatrix L k Ω fun c z ↦
    starRingEnd_gaugeAverageKernel_apply_single_eq F k Ω W c z fun u i j ↦ by
      simp only [selfAdjoint.adjointColour_apply_single, Complex.conj_ofReal]

/-- **The Landau gauge function at a real background is real** (CMP 99, (3.21)–(3.25)):
`G′ R D*` for link matrices with real entries and a real `Q′`. -/
theorem map_starRingEnd_multiscaleLandauGauge {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    [NeZero n] {κ : Type*} [Fintype κ] [DecidableEq κ] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (S : Finset (ι → ZMod n))
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hU : ∀ l i j, starRingEnd ℂ (((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1)) i) =
      ((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ : Q.map (starRingEnd ℂ) = Q)
    (a : ℝ) :
    (multiscaleLandauGauge S L k Ω U Q a).map (starRingEnd ℂ) =
      multiscaleLandauGauge S L k Ω U Q a := by
  simp only [multiscaleLandauGauge, Matrix.map_mul,
    conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl, ← submatrix_map,
    map_starRingEnd_torusDiffMatrix hU, Matrix.map_nonsing_inv (starRingEnd ℂ),
    map_starRingEnd_multiscaleOperatorOn S hU hQ,
    map_starRingEnd_multiscaleLandauProjection S hU hQ]

/-- **`Δ_π` is real at a real averaging** (CMP 99, (3.119), p. 419, on all links of the torus): for
a positive trace `τ`, a basis `b` orthonormal for its real part, every unitary `W` and every real
`Q′`, `Δ_π = 𝖲ᴴ Δ 𝖲` (`gaugeComplementHessian`) is fixed by the entrywise conjugation. -/
theorem map_starRingEnd_gaugeComplementHessian {ι A κ : Type*} [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n] [PartialOrder A]
    [StarOrderedRing A] (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ' : Q'.map (starRingEnd ℂ) = Q')
    (a : ℝ) :
    (gaugeComplementHessian L k Ω b τ htr hb W Q' a).map (starRingEnd ℂ) =
      gaugeComplementHessian L k Ω b τ htr hb W Q' a := by
  have hU : ∀ (l : LatticeLink (ι → ZMod n) ι) (i j : κ),
      starRingEnd ℂ (((selfAdjoint.adjointColour b (Complex.reCLM.comp
        (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i) =
      ((selfAdjoint.adjointColour b (Complex.reCLM.comp
        (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i :=
    fun l i j ↦ starRingEnd_adjointColour_apply_single_eq b _
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l) i j
  have hS : Matrix.map ((1 : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) -
      (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b (Complex.reCLM.comp
        (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val *
      multiscaleLandauGauge univ L k Ω (fun l ↦ selfAdjoint.adjointColour b (Complex.reCLM.comp
        (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a) (starRingEnd ℂ) =
      1 - (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b (Complex.reCLM.comp
        (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val *
      multiscaleLandauGauge univ L k Ω (fun l ↦ selfAdjoint.adjointColour b (Complex.reCLM.comp
        (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a := by
    simp only [Matrix.map_sub (starRingEnd ℂ) (map_sub (starRingEnd ℂ)),
      Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _), Matrix.map_mul, ← submatrix_map,
      map_starRingEnd_torusDiffMatrix hU, map_starRingEnd_multiscaleLandauGauge univ hU hQ' a]
  simp only [gaugeComplementHessian, Matrix.map_mul, conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl,
    hS, map_starRingEnd_torusHessianMatrix]

/-- **`Δ_π` is symmetric at a real averaging** (CMP 99, (3.119)): it is Hermitian and real, so
`Δ_πᵀ = Δ_π`. -/
theorem isSymm_gaugeComplementHessian {ι A κ : Type*} [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n] [PartialOrder A]
    [StarOrderedRing A] (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ' : Q'.map (starRingEnd ℂ) = Q')
    (a : ℝ) : (gaugeComplementHessian L k Ω b τ htr hb W Q' a).IsSymm := by
  have hH : (gaugeComplementHessian L k Ω b τ htr hb W Q' a).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_mul _ (isHermitian_torusHessianMatrix b _ W)
  exact hH.isSymm_of_map_starRingEnd
    (map_starRingEnd_gaugeComplementHessian L k Ω b τ htr hb W hQ' a)

/-- **The pulled operator `G⁻¹` and the constrained minimiser `H` are real** (CMP 99, (3.122),
(3.126), p. 420, on all links of the torus): at every unitary `W` and real `Q′`, `Qb`, `Wb`,
`G⁻¹ = Δ_π + D R D* + Qbᴴ Wb Qb` and `H = G Qbᴴ (Qb G Qbᴴ)⁻¹` are real; no invertibility is
assumed. -/
theorem map_starRingEnd_pulledInverse_and_constrainedMinimizer
    {ι A κ γ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] {n : ℕ} [NeZero n] [PartialOrder A] [StarOrderedRing A]
    (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (b : Module.Basis κ ℝ (selfAdjoint A))
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ' : Q'.map (starRingEnd ℂ) = Q')
    (a : ℝ) {Qb : Matrix γ (((ι → ZMod n) × ι) × κ) ℂ} {Wb : Matrix γ γ ℂ}
    (hQb : Qb.map (starRingEnd ℂ) = Qb) (hWb : Wb.map (starRingEnd ℂ) = Wb) :
    (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
        (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b (Complex.reCLM.comp
          (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val *
        multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b
          (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a *
        ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b (Complex.reCLM.comp
          (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val)ᴴ +
        Qbᴴ * Wb * Qb).map (starRingEnd ℂ) =
      gaugeComplementHessian L k Ω b τ htr hb W Q' a +
        (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b (Complex.reCLM.comp
          (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val *
        multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b
          (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a *
        ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b (Complex.reCLM.comp
          (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val)ᴴ +
        Qbᴴ * Wb * Qb ∧
    (Matrix.constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
        (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b (Complex.reCLM.comp
          (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val *
        multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b
          (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a *
        ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b (Complex.reCLM.comp
          (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val)ᴴ +
        Qbᴴ * Wb * Qb)⁻¹ Qb).map (starRingEnd ℂ) =
      Matrix.constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
        (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b (Complex.reCLM.comp
          (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val *
        multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b
          (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a *
        ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b (Complex.reCLM.comp
          (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val)ᴴ +
        Qbᴴ * Wb * Qb)⁻¹ Qb := by
  have hU : ∀ (l : LatticeLink (ι → ZMod n) ι) (i j : κ),
      starRingEnd ℂ (((selfAdjoint.adjointColour b (Complex.reCLM.comp
        (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i) =
      ((selfAdjoint.adjointColour b (Complex.reCLM.comp
        (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i :=
    fun l i j ↦ starRingEnd_adjointColour_apply_single_eq b _
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l) i j
  have hM : (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
        (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b (Complex.reCLM.comp
          (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val *
        multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b
          (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a *
        ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b (Complex.reCLM.comp
          (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val)ᴴ +
        Qbᴴ * Wb * Qb).map (starRingEnd ℂ) =
      gaugeComplementHessian L k Ω b τ htr hb W Q' a +
        (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b (Complex.reCLM.comp
          (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val *
        multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b
          (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a *
        ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b (Complex.reCLM.comp
          (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val)ᴴ +
        Qbᴴ * Wb * Qb := by
    rw [Matrix.map_add (starRingEnd ℂ) (map_add (starRingEnd ℂ)),
      Matrix.map_add (starRingEnd ℂ) (map_add (starRingEnd ℂ)),
      map_starRingEnd_gaugeComplementHessian L k Ω b τ htr hb W hQ' a]
    simp only [Matrix.map_mul, conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl, ← submatrix_map,
      map_starRingEnd_torusDiffMatrix hU, map_starRingEnd_multiscaleLandauProjection univ hU hQ' a,
      hQb, hWb]
  refine ⟨hM, Matrix.map_starRingEnd_constrainedMinimizer ?_ hQb⟩
  rw [Matrix.map_nonsing_inv (starRingEnd ℂ), hM]

end Multiscale

end LatticeGauge

/-- info:
'LatticeGauge.starRingEnd_contourStep_apply_single_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.starRingEnd_contourStep_apply_single_eq

/-- info:
'LatticeGauge.starRingEnd_contourFrame_apply_single_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.starRingEnd_contourFrame_apply_single_eq

/-- info:
'LatticeGauge.starRingEnd_adjointColour_apply_single_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.starRingEnd_adjointColour_apply_single_eq

/-- info:
'LatticeGauge.map_starRingEnd_torusHessianMatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.map_starRingEnd_torusHessianMatrix

/-- info:
'LatticeGauge.Multiscale.starRingEnd_gaugeAverageKernel_apply_single_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.starRingEnd_gaugeAverageKernel_apply_single_eq

/-- info:
'LatticeGauge.Multiscale.map_starRingEnd_cellKernelMatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.map_starRingEnd_cellKernelMatrix

/-- info:
'LatticeGauge.Multiscale.map_starRingEnd_cellKernelMatrix_gaugeAverageKernel' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.map_starRingEnd_cellKernelMatrix_gaugeAverageKernel

/-- info:
'LatticeGauge.Multiscale.map_starRingEnd_multiscaleLandauGauge' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.map_starRingEnd_multiscaleLandauGauge

/-- info:
'LatticeGauge.Multiscale.map_starRingEnd_gaugeComplementHessian' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.map_starRingEnd_gaugeComplementHessian

/-- info:
'LatticeGauge.Multiscale.isSymm_gaugeComplementHessian' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.isSymm_gaugeComplementHessian

/-- info:
'LatticeGauge.Multiscale.map_starRingEnd_pulledInverse_and_constrainedMinimizer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.map_starRingEnd_pulledInverse_and_constrainedMinimizer
