/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceSourceBackground
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.ProdCount.Composition
public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylRealization.Conjugation

/-!
# Boundary basis changes through slice operators

A common crossing-mode phase transports the original ordered local product and both
magnetic factors together. The complementary occupations and background translation
remain in the existing slice spaces. The printed trace identities remain owed in C10-MT.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra Complex
  BoundedContinuousFunction

namespace AbelianGauge

section Realisation

variable {X ι Λ K S : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  [LinearOrder Λ] [Fintype Λ] [LinearOrder K] [Fintype K] [Fintype S]
  [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
  {e : ι → X} {r q : ℝ} {k : ℕ} {φ : (ι → ℤ) → X}
  {s : S → CubicalCell (ι → ℤ) ι (k + 1)}

/-- Electric modulation leaves every constant Fock matrix unchanged before realisation. -/
theorem sliceRealisation_conj_fourierMultiplier_const (emb : Λ ↪ K) (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (hrq : r * q = 2 * Real.pi)
    (M : Matrix (Finset Λ) (Finset Λ) ℂ) (β : EuclideanSpace ℝ S) :
    sliceRealisation e K hr φ s emb q
      (Lp.weyl _ β * Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
        (const (EuclideanSpace ℝ S) (Matrix.toEuclideanCLM (𝕜 := ℂ) M)) *
          Lp.weyl _ (-β)) = Lp.fibreMatrix (fockLocalisation K emb M) := by
  have hcomm := Lp.weyl_mul_mulL_const β (Matrix.toEuclideanCLM (𝕜 := ℂ) M)
  have hcancel : Lp.weyl (EuclideanSpace ℂ (Finset Λ)) β * Lp.weyl _ (-β) = 1 := by
    rw [← Lp.weyl_add, add_neg_cancel, Lp.weyl_zero]
  have hlocal : Lp.weyl _ β * Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
      (const (EuclideanSpace ℝ S) (Matrix.toEuclideanCLM (𝕜 := ℂ) M)) *
        Lp.weyl _ (-β) = Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
          (const (EuclideanSpace ℝ S) (Matrix.toEuclideanCLM (𝕜 := ℂ) M)) := by
    rw [Lp.fourierMultiplier_const, hcomm, mul_assoc, hcancel, mul_one]
  exact (congrArg (sliceRealisation e K hr φ s emb q) hlocal).trans
    (sliceRealisation_fourierMultiplier_const emb hr hφ hs hrq M)

/-- Restricting a single full-slice mode phase to a local insertion transports its quotient
realisation by that same full-slice unitary, including its complementary occupations. -/
theorem sliceRealisation_conj_global_fockWeight (emb : Λ ↪ K) (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (hrq : r * q = 2 * Real.pi)
    {site : Λ → CubicalCell (ι → ℤ) ι k} {c : Λ → ℤ}
    (d : K → ℂ) (hd : ∀ m, d m ∈ unitary ℂ)
    {x : Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) (β : EuclideanSpace ℝ S) :
    let U := Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
      (const (EuclideanSpace ℝ S) (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (fockWeight (d ∘ emb))))
    let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)))
    let D : H →L[ℂ] H := Lp.fibreMatrix (E := ℂ)
      (μ := (volume : Measure (Configuration e r (k + 1)))) (fockWeight d)
    let R := fun z ↦ sliceRealisation e K hr φ s emb q
      (Lp.weyl _ β * z * Lp.weyl _ (-β))
    R (U * x * star U) = D * R x * star D := by
  intro U H D R
  obtain ⟨n, δ, ν, h, M, hν, hh, hδ, hrep⟩ :=
    exists_weylPresentation_hasIntegerCharge q site c hx
  let A := Matrix.toEuclideanCLM (𝕜 := ℂ) (fockWeight (d ∘ emb))
  have hA : A ∈ unitary _ := Unitary.map_mem (Matrix.toEuclideanCLM (𝕜 := ℂ))
    (fockWeight_mem_unitaryGroup fun m ↦ hd (emb m))
  let M' := fun j ↦ fockWeight (d ∘ emb) * M j * (fockWeight (d ∘ emb))ᴴ
  have hpres : U * x * star U =
      Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ)) δ ν h
        (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (M' j)) := by
    refine (congrArg (fun z ↦ U * z * star U) hrep).trans ?_
    refine (Lp.fourierMultiplier_const_conj_weylPresentation A hA δ ν h hh
      (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (M j))).trans ?_
    congr 1
    funext j
    change A * Matrix.toEuclideanCLM (𝕜 := ℂ) (M j) * star A =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (fockWeight (d ∘ emb) * M j * star (fockWeight (d ∘ emb)))
    rw [map_mul, map_mul, map_star]
  have hleft := (congrArg R hpres).trans
    (sliceRealisation_conj_eq emb hr hφ hs hrq hh hδ M' β)
  have hright := (congrArg R hrep).trans
    (sliceRealisation_conj_eq emb hr hφ hs hrq hh hδ M β)
  let T : EuclideanSpace ℝ S → H →L[ℂ] H :=
    sliceElectric e (Finset K) hr (linkExtension φ s)
  let W : EuclideanSpace ℝ S → H →L[ℂ] H := slicePhase e (Finset K) hr φ s
  have hstar : star D = Lp.fibreMatrix (E := ℂ)
      (μ := (volume : Measure (Configuration e r (k + 1)))) (fockWeight d)ᴴ :=
    Lp.adjoint_fibreMatrix (fockWeight d)
  have hcoeff (j : Fin n) : D * Lp.fibreMatrix (fockLocalisation K emb (M j)) * star D =
      Lp.fibreMatrix (E := ℂ) (μ := (volume : Measure (Configuration e r (k + 1))))
        (fockLocalisation K emb (M' j)) := by
    rw [fockLocalisation_conj_fockWeight emb (M j) hd,
      Lp.fibreMatrix_mul, Lp.fibreMatrix_mul, hstar]
    rfl
  have hc := Lp.weylFibre_conj T W D (norm_sliceElectric_le hr)
    (stronglyMeasurable_inner_sliceElectric hr)
    (fun t ↦ (sliceElectric_comp_fibreMatrix hr t (fockWeight d)).symm)
    (fun t ↦ (slicePhase_comp_fibreMatrix hr t (fockWeight d)).symm)
    δ ν h hh (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (M j)))
    (-(2 * Real.pi)⁻¹ • β)
  have hcf := congrArg (fun ρ : Fin n → H →L[ℂ] H ↦
      Lp.weylFibre T W δ ν h ρ (-(2 * Real.pi)⁻¹ • β)) (funext hcoeff)
  exact hleft.trans ((congrArg (fun z : H →L[ℂ] H ↦ D * z * star D) hright).trans
    (hc.trans hcf)).symm

end Realisation

/-- One full-slice basis change conjugates the entire ordered family of local insertions.
The same phase is used on every local support, and the insertion order is retained. -/
theorem list_prod_sliceRealisation_conj_global_fockWeight
    {X ι K α : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [LinearOrder K] [Fintype K] [MeasurableSpace (Finset K)]
    [MeasurableSingletonClass (Finset K)] {e : ι → X} {r q : ℝ} {k : ℕ}
    {S Λ : α → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (Λ i)] [∀ i, LinearOrder (Λ i)]
    (hr : 0 < r) (φ : (ι → ℤ) → X)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i) (hrq : r * q = 2 * Real.pi)
    (s : ∀ i, S i → CubicalCell (ι → ℤ) ι (k + 1))
    (hs : ∀ i, Function.Injective fun σ ↦ (⟨φ (s i σ).site, (s i σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (emb : ∀ i, Λ i ↪ K)
    (site : ∀ i, Λ i → CubicalCell (ι → ℤ) ι k) (c : ∀ i, Λ i → ℤ)
    (d : K → ℂ) (hd : ∀ m, d m ∈ unitary ℂ)
    (x : ∀ i, Lp (EuclideanSpace ℂ (Finset (Λ i))) 2
        (volume : Measure (EuclideanSpace ℝ (S i))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (Λ i))) 2 (volume : Measure (EuclideanSpace ℝ (S i))))
    (hx : ∀ i, x i ∈ localWeylAlgebra k q (site i) (c i) (s i))
    (β : ∀ i, EuclideanSpace ℝ (S i)) (l : List α) :
    let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)))
    let D : H →L[ℂ] H := Lp.fibreMatrix (E := ℂ)
      (μ := (volume : Measure (Configuration e r (k + 1)))) (fockWeight d)
    let U := fun i ↦ Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (Λ i)))
      (const (EuclideanSpace ℝ (S i))
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (fockWeight (d ∘ emb i))))
    let R := fun i z ↦ sliceRealisation e K hr φ (s i) (emb i) q
      (Lp.weyl _ (β i) * z * Lp.weyl _ (-β i))
    (l.map fun i ↦ R i (U i * x i * star (U i))).prod =
      D * (l.map fun i ↦ R i (x i)).prod * star D := by
  intro H D U R
  have hD : D ∈ unitary (H →L[ℂ] H) :=
    Lp.fibreMatrix_mem_unitary _ (fockWeight_mem_unitaryGroup hd)
  let C := Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) ⟨D, hD⟩
  have hlocal (i : α) : R i (U i * x i * star (U i)) = C (R i (x i)) :=
    sliceRealisation_conj_global_fockWeight (emb i) hr hφ (hs i) hrq d hd (hx i) (β i)
  calc
    _ = (l.map fun i ↦ C (R i (x i))).prod :=
      congrArg List.prod (List.map_congr_left fun i _ ↦ hlocal i)
    _ = C ((l.map fun i ↦ R i (x i)).prod) :=
      (congrArg List.prod (List.map_map (f := fun i ↦ R i (x i)) (g := C) (l := l))).symm.trans
        (map_list_prod C (l.map fun i ↦ R i (x i))).symm
    _ = _ := rfl

/-- Every diagonal fibre weight commutes with the actual compact gauge average. -/
theorem fibreMatrix_diagonal_comp_sliceGaugeProjection
    {X ι I : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] [DecidableEq I]
    {e : ι → X} {r : ℝ} {k : ℕ} (hr : 0 < r) (w : I → ℂ)
    (ζ : I → CubicalCell X ι k → ℤ) :
    let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) I))
    let D : H →L[ℂ] H := Lp.fibreMatrix (E := ℂ)
      (μ := (volume : Measure (Configuration e r (k + 1)))) (Matrix.diagonal w)
    D ∘L sliceGaugeProjection e r k I hr ζ = sliceGaugeProjection e r k I hr ζ ∘L D := by
  intro H D
  let τ (y : Configuration e r (k + 1)) : H →L[ℂ] H := (sliceTranslation I hr y).val
  let G := fun a : CubicalCell X ι k → ℝ ↦ Lp.fibreMatrix (E := ℂ)
    (μ := (volume : Measure (Configuration e r (k + 1)))) (Matrix.diagonal fun i ↦
      (((r ^ Fintype.card (CubicalCell X ι k))⁻¹ : ℝ) : ℂ) * gaugeCharacter r (ζ i) a)
  let A := fun a ↦ G a ∘L τ (-realShift e r (k + 1) (coboundary e k a))
  have hA : ContinuousLinearMap.WeakIntegrable A
      (volume.restrict (Set.univ.pi fun _ : CubicalCell X ι k ↦ Set.Ico (0 : ℝ) r)) :=
    weakIntegrable_fibreMatrix_diagonal_sliceTranslation (e := e) (I := I) hr
      (measurable_neg_realShift_coboundary (e := e) hr)
      (fun i ↦ integrable_inv_mul_gaugeCharacter hr (ζ i))
  have hG (a) : Commute D (G a) := by
    change D ∘L G a = G a ∘L D
    rw [← Lp.fibreMatrix_mul, ← Lp.fibreMatrix_mul,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 2
    funext i
    exact mul_comm _ _
  have ht (y) : Commute D (τ y) :=
    (sliceTranslation_comp_fibreMatrix hr y (Matrix.diagonal w)).symm
  change D ∘L ContinuousLinearMap.weakIntegral _ A =
    ContinuousLinearMap.weakIntegral _ A ∘L D
  rw [ContinuousLinearMap.comp_weakIntegral hA, ContinuousLinearMap.weakIntegral_comp hA]
  congr 1
  exact funext fun a ↦ (hG a).mul_right (ht _)

end AbelianGauge
