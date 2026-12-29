/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceBoundaryHeat
public import GibbsMeasure.Model.AbelianGauge.SliceProjectedHeat
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.FourierKernel.Symmetry

/-!
# Square roots of modulated local slice heat

The existing quotient realisation of local heat has its native CFC square root at half
the time. The same identity for projected heat retains the gauge-volume square root.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra

namespace AbelianGauge

variable {X ι Λ K S : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  [LinearOrder Λ] [Fintype Λ] [LinearOrder K] [Fintype K] [Fintype S]
  [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
  {e : ι → X} {r q : ℝ} {k : ℕ} {φ : (ι → ℤ) → X}
  {s : S → CubicalCell (ι → ℤ) ι (k + 1)}

/-- The native positive square root of modulated local heat halves its time. -/
theorem sqrt_sliceRealisation_conj_heat (emb : Λ ↪ K) (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (hrq : r * q = 2 * Real.pi)
    {t : ℝ} (ht : 0 < t) (β : EuclideanSpace ℝ S) :
    let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)))
    letI : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (H →L[ℂ] H) :=
      (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
    letI : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
    letI : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
    let R := fun (u : ℝ) (hu : 0 < u) ↦ sliceRealisation e K hr φ s emb q
      (Lp.weyl (EuclideanSpace ℂ (Finset Λ)) β *
        Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
          (Lp.heatSymbol (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ)) u hu.le) *
        Lp.weyl (EuclideanSpace ℂ (Finset Λ)) (-β))
    CFC.sqrt (R t ht) = R (t / 2) (half_pos ht) := by
  classical
  intro H R
  let : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
  let : Module ℝ (H →L[ℂ] H) :=
    (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
  let : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
  let : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
  let T : EuclideanSpace ℝ S → H →L[ℂ] H :=
    sliceElectric e (Finset K) hr (linkExtension φ s)
  let ξ := -(2 * Real.pi)⁻¹ • β
  let G := fun u : ℝ ↦ Lp.twistedOp volume (fun v : EuclideanSpace ℝ S ↦
    Matrix.gaussianKernel (u • 1) 0 v.ofLp) T ξ
  have hR (u : ℝ) (hu : 0 < u) : R u hu = G u := by
    refine (sliceRealisation_conj_heat emb hr hφ hs hrq hu β).trans ?_
    apply congrArg (fun h : EuclideanSpace ℝ S → ℂ ↦ Lp.twistedOp volume h T ξ)
    funext v
    simpa only [neg_zero, WithLp.ofLp_neg] using
      Matrix.gaussianKernel_neg_neg (u • 1) (0 : S → ℂ) v.ofLp
  have hhalf : (1 / 2 : ℝ) • (t • (1 : Matrix S S ℝ)) = (t / 2) • 1 := by
    rw [smul_smul]
    congr 1
    ring
  have hroot : CFC.sqrt (G t) = G (t / 2) := by
    simpa only [hhalf] using sqrt_twistedOp_sliceElectric_gaussianKernel hr
      (linkExtension φ s) (Matrix.PosDef.one.smul ht) ξ
  exact (congrArg CFC.sqrt (hR t ht)).trans (hroot.trans (hR (t / 2) (half_pos ht)).symm)

/-- Projected modulated local heat has its positive CFC square root with the exact
gauge-volume square root. At times 1/2 and 1/4 the local root times are 1/4 and 1/8. -/
theorem sqrt_normalized_sliceRealisation_conj_heat_comp_sliceGaugeProjection
    (emb : Λ ↪ K) (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (hrq : r * q = 2 * Real.pi)
    {t : ℝ} (ht : 0 < t) (β : EuclideanSpace ℝ S)
    (ζ : Finset K → CubicalCell X ι k → ℤ) :
    let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)))
    letI : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (H →L[ℂ] H) :=
      (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
    letI : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
    letI : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
    let R := fun (u : ℝ) (hu : 0 < u) ↦ sliceRealisation e K hr φ s emb q
      (Lp.weyl (EuclideanSpace ℂ (Finset Λ)) β *
        Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
          (Lp.heatSymbol (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ)) u hu.le) *
        Lp.weyl (EuclideanSpace ℂ (Finset Λ)) (-β))
    let P : H →L[ℂ] H := sliceGaugeProjection e r k (Finset K) hr ζ
    CFC.sqrt (((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) • (R t ht ∘L P)) =
      ((r ^ ((Fintype.card (CubicalCell X ι k) : ℝ) / 2) : ℝ) : ℂ) •
        (R (t / 2) (half_pos ht) ∘L P) := by
  classical
  intro H R P
  let : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
  let : Module ℝ (H →L[ℂ] H) :=
    (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
  let : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
  let : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
  let T : EuclideanSpace ℝ S → H →L[ℂ] H :=
    sliceElectric e (Finset K) hr (linkExtension φ s)
  let ξ := -(2 * Real.pi)⁻¹ • β
  let G := fun u : ℝ ↦ Lp.twistedOp volume (fun v : EuclideanSpace ℝ S ↦
    Matrix.gaussianKernel (u • 1) 0 v.ofLp) T ξ
  let c : ℂ := ((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ)
  let c' : ℂ := ((r ^ ((Fintype.card (CubicalCell X ι k) : ℝ) / 2) : ℝ) : ℂ)
  have hR (u : ℝ) (hu : 0 < u) : R u hu = G u := by
    refine (sliceRealisation_conj_heat emb hr hφ hs hrq hu β).trans ?_
    apply congrArg (fun h : EuclideanSpace ℝ S → ℂ ↦ Lp.twistedOp volume h T ξ)
    funext v
    simpa only [neg_zero, WithLp.ofLp_neg] using
      Matrix.gaussianKernel_neg_neg (u • 1) (0 : S → ℂ) v.ofLp
  have hhalf : (1 / 2 : ℝ) • (t • (1 : Matrix S S ℝ)) = (t / 2) • 1 := by
    rw [smul_smul]
    congr 1
    ring
  have hroot : CFC.sqrt (c • (G t ∘L P)) = c' • (G (t / 2) ∘L P) := by
    simpa only [hhalf] using sqrt_normalized_twistedOp_sliceElectric_comp_sliceGaugeProjection
      hr (linkExtension φ s) (Matrix.PosDef.one.smul ht) ξ ζ
  exact (congrArg (fun A : H →L[ℂ] H ↦ CFC.sqrt (c • (A ∘L P))) (hR t ht)).trans
    (hroot.trans (congrArg (fun A : H →L[ℂ] H ↦ c' • (A ∘L P))
      (hR (t / 2) (half_pos ht)).symm))

end AbelianGauge
