/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceBoundaryBasis

/-!
# Electric heat in a common boundary basis

Modulated local heat is the twisted quotient Gaussian. It commutes with every constant
Fock matrix, so one boundary basis change passes through the entire ordered heat product.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra

namespace AbelianGauge

section Local

variable {X ι Λ K S : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  [LinearOrder Λ] [Fintype Λ] [LinearOrder K] [Fintype K] [Fintype S] [DecidableEq S]
  [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
  {e : ι → X} {r q : ℝ} {k : ℕ} {φ : (ι → ℤ) → X}
  {s : S → CubicalCell (ι → ℤ) ι (k + 1)}

/-- Electric modulation turns local heat into the twisted quotient Gaussian integral. -/
theorem sliceRealisation_conj_heat (emb : Λ ↪ K) (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (hrq : r * q = 2 * Real.pi)
    {t : ℝ} (ht : 0 < t) (β : EuclideanSpace ℝ S) :
    sliceRealisation e K hr φ s emb q
      (Lp.weyl (EuclideanSpace ℂ (Finset Λ)) β *
        Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
          (Lp.heatSymbol (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ)) t ht.le) *
        Lp.weyl (EuclideanSpace ℂ (Finset Λ)) (-β)) =
      Lp.twistedOp volume (fun v : EuclideanSpace ℝ S ↦
        Matrix.gaussianKernel (t • 1) 0 (-v).ofLp)
        (sliceElectric e (Finset K) hr (linkExtension φ s)) (-(2 * Real.pi)⁻¹ • β) := by
  classical
  have hh : Integrable fun v : EuclideanSpace ℝ S ↦
      Matrix.gaussianKernel (t • 1) 0 (-v).ofLp :=
    (EuclideanSpace.integrable_gaussianKernel (Matrix.PosDef.one.smul ht) 0).comp_neg
  have h0 : HasIntegerCharge k q s 0 := fun l ↦ ⟨0, by simp⟩
  have hpos := (LinearMap.isPositive_id (𝕜 := ℝ) (E := EuclideanSpace ℝ S)).smul_of_nonneg
    ht.le
  obtain ⟨ν₀, h, hν₀, hh₀, hgh₀⟩ :=
    (BoundedContinuousFunction.isGaussianSymbol_gaussian _ hpos 0 0).exists_eq_integral
  obtain ⟨ν, rfl⟩ : ∃ ν : Fin 1 → Measure (EuclideanSpace ℝ S), ν 0 = ν₀ :=
    ⟨fun _ ↦ ν₀, rfl⟩
  have hν : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ Subsingleton.elim j 0 ▸ hν₀
  have hh' : ∀ j, Integrable h (ν j) := fun j ↦ Subsingleton.elim j 0 ▸ hh₀
  have hgh : ∀ (j : Fin 1) ξ, BoundedContinuousFunction.gaussian _ hpos 0 0 ξ =
      ∫ u, h u * Complex.exp (inner ℝ u ξ * Complex.I) ∂ν j :=
    fun j ↦ Subsingleton.elim j 0 ▸ hgh₀
  have hp : Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ)) (fun _ : Fin 1 ↦ 0) ν
      (fun _ ↦ h) (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Finset Λ) _ ℂ)) =
      Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
        (Lp.heatSymbol (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ)) t ht.le) := by
    rw [Lp.weylPresentation_eq_sum_weyl_mul_momentum _ hh'
      (g := fun _ ↦ BoundedContinuousFunction.gaussian _ hpos 0 0)
      hgh, Fin.sum_univ_one, Lp.weyl_zero, one_mul, map_one,
      Lp.momentum_gaussian_smul_const_one ht.le]
  have hp' : Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ)) (fun _ : Fin 1 ↦ 0)
      (fun _ ↦ volume) (fun _ v ↦ Matrix.gaussianKernel (t • 1) 0 (-v).ofLp)
      (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Finset Λ) _ ℂ)) =
      Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
        (Lp.heatSymbol (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ)) t ht.le) := by
    rw [map_one]
    exact Lp.weylPresentation_heat ht
  have e1 := sliceRealisation_conj_eq emb hr hφ hs hrq hh' (fun _ ↦ h0) (fun _ ↦ 1) β
  have e2 := weylFibre_slice_eq_of_weylPresentation_eq (ν' := fun _ ↦ volume) emb hr hφ hs hrq
    (fun _ ↦ h0) (fun _ ↦ h0) hh' (fun _ ↦ hh) _ _ (hp.trans hp'.symm)
    (-(2 * Real.pi)⁻¹ • β)
  let Hloc := Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S))
  refine (congrArg (fun A : Hloc →L[ℂ] Hloc ↦ sliceRealisation e K hr φ s emb q
    (Lp.weyl _ β * A * Lp.weyl _ (-β))) hp.symm).trans (e1.trans (e2.trans ?_))
  simp only [Lp.weylFibre, Fin.sum_univ_one, slicePhase_zero, fockLocalisation_one,
    Lp.fibreMatrix_one]
  exact (ContinuousLinearMap.id_comp _).trans (ContinuousLinearMap.comp_id _)

omit [DecidableEq S] in
/-- Modulated local heat commutes with every constant full-slice Fock matrix. -/
theorem sliceRealisation_conj_heat_comp_fibreMatrix (emb : Λ ↪ K) (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (hrq : r * q = 2 * Real.pi)
    {t : ℝ} (ht : 0 < t) (β : EuclideanSpace ℝ S)
    (M : Matrix (Finset K) (Finset K) ℂ) :
    let F := sliceRealisation e K hr φ s emb q
      (Lp.weyl (EuclideanSpace ℂ (Finset Λ)) β *
        Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
          (Lp.heatSymbol (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ)) t ht.le) *
        Lp.weyl (EuclideanSpace ℂ (Finset Λ)) (-β))
    F ∘L Lp.fibreMatrix M = Lp.fibreMatrix M ∘L F := by
  classical
  intro F
  have hheat := sliceRealisation_conj_heat emb hr hφ hs hrq ht β
  let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)))
  let D : H →L[ℂ] H := Lp.fibreMatrix M
  exact (congrArg (fun A : H →L[ℂ] H ↦ A ∘L D) hheat).trans
    ((twistedOp_sliceElectric_comp_fibreMatrix hr
      (EuclideanSpace.integrable_gaussianKernel (Matrix.PosDef.one.smul ht) 0).comp_neg _ M).trans
      (congrArg (fun A : H →L[ℂ] H ↦ D ∘L A) hheat.symm))

end Local

end AbelianGauge
