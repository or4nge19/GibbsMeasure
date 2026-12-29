/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceCrossingBasis
public import GibbsMeasure.Model.AbelianGauge.SliceHeatFiniteSum

/-!
# Crossing coordinates of the whole local electric sum

Gauge grades transport the temporal chart character through each original Gaussian
coefficient. The resulting finite electric sum is the quotient heat sandwich of the
same local operator in crossing coordinates. This is the middle-operator identification
in C10-MT; the printed mixed and variance traces remain owed there.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra Complex
  BoundedContinuousFunction
open scoped InnerProductSpace

namespace AbelianGauge

/-- Three local factors retain their order under the translated quotient realisation. -/
theorem sliceRealisation_conj_mul_mul
    {X ι Λ K S : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [LinearOrder Λ] [Fintype Λ] [LinearOrder K] [Fintype K] [Fintype S]
    [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
    {e : ι → X} {r q : ℝ} {k : ℕ} {φ : (ι → ℤ) → X}
    {s : S → CubicalCell (ι → ℤ) ι (k + 1)}
    {site : Λ → CubicalCell (ι → ℤ) ι k} {c : Λ → ℤ}
    (emb : Λ ↪ K) (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (hrq : r * q = 2 * Real.pi)
    {x y z : Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) (hy : y ∈ localWeylAlgebra k q site c s)
    (hz : z ∈ localWeylAlgebra k q site c s) (β : EuclideanSpace ℝ S) :
    let R := fun w ↦ sliceRealisation e K hr φ s emb q
      (Lp.weyl _ β * w * Lp.weyl _ (-β))
    R (x * y * z) = R x * R y * R z := by
  intro R
  let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)))
  have hright := sliceRealisation_conj_mul emb hr hφ hs hrq (mul_mem hx hy) hz β
  have hleft := sliceRealisation_conj_mul emb hr hφ hs hrq hx hy β
  exact hright.symm.trans (congrArg (fun v : H →L[ℂ] H ↦ v * R z) hleft.symm)

section Local

variable {X ι Λ K S J : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  [LinearOrder Λ] [Fintype Λ] [LinearOrder K] [Fintype K] [Fintype S] [DecidableEq S]
  [Fintype J] [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
  {e : ι → X} {r q : ℝ} {k : ℕ} {φ : (ι → ℤ) → X}
  {s : S → CubicalCell (ι → ℤ) ι (k + 1)}
  {site : Λ → CubicalCell (ι → ℤ) ι k} {c : Λ → ℤ}

/-- The entire local finite electric sum, including its temporal chart and crossing phases,
is the translated quotient heat sandwich. The original normal-form coefficients are used
on both sides; their chart phases follow from their gauge grades. -/
theorem sum_slicePhase_fibreMatrix_regularized_eq_sliceRealisation
    (emb : Λ ↪ K) (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (hrq : r * q = 2 * Real.pi)
    {t : ℝ} (ht : 0 < t) (Q : J → Matrix S S ℝ) (hQ : ∀ j, (Q j).PosSemidef)
    (lam : J → S → ℂ) (a : J → ℂ) (δ : J → EuclideanSpace ℝ S)
    (M : J → Matrix (Finset Λ) (Finset Λ) ℂ)
    (hM : ∀ j, Matrix.toEuclideanCLM (𝕜 := ℂ) (M j) ∈
      gaugeGrading (fockGauge q site c) (linkCoboundary k s).toAddMonoidHom (δ j))
    (hδ : ∀ j, HasIntegerCharge k q s (δ j))
    (u : J → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset Λ) →L[ℂ] EuclideanSpace ℂ (Finset Λ)))
    (hu : ∀ j ξ, u j ξ = (a j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) •
      Matrix.toEuclideanCLM (𝕜 := ℂ) (M j))
    (hx : ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j) ∈
      localWeylAlgebra k q site c s)
    (d : Λ → ℂ) (α : CubicalCell (ι → ℤ) ι k → ℝ) (β : EuclideanSpace ℝ S) :
    let D := Matrix.toEuclideanCLM (𝕜 := ℂ) (fockWeight d)
    let V := D * fockGauge q site c α
    let D' := Matrix.toEuclideanCLM (𝕜 := ℂ) ((fockWeight d)ᴴ)
    let V' := fockGauge q site c (-α) * D'
    let x := Lp.fourierMultiplierStarAlgHom _ (const (EuclideanSpace ℝ S) V) *
      (∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j)) *
        Lp.fourierMultiplierStarAlgHom _ (const (EuclideanSpace ℝ S) V')
    let heat := Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
      (Lp.heatSymbol (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ)) t ht.le)
    let R := fun z ↦ sliceRealisation e K hr φ s emb q
      (Lp.weyl _ β * z * Lp.weyl _ (-β))
    (∑ j, cexp ((inner ℝ (δ j) (linkCoboundary k s α) : ℝ) * I) •
      (slicePhase e (Finset K) hr φ s (δ j) *
        Lp.fibreMatrix (μ := (volume : Measure (Configuration e r (k + 1))))
          (fockLocalisation K emb (fockWeight d * M j * (fockWeight d)ᴴ)) *
        Lp.twistedOp volume (Lp.regularizedDensity t (Q j) (lam j) (a j) (δ j))
          (sliceElectric e (Finset K) hr (linkExtension φ s))
          (-(2 * Real.pi)⁻¹ • β))) = R heat * R x * R heat := by
  intro D V D' V' x heat R
  let z := fun j ↦ cexp ((inner ℝ (δ j) (linkCoboundary k s α) : ℝ) * I)
  let M' := fun j ↦ z j • (fockWeight d * M j * (fockWeight d)ᴴ)
  let u' := fun j ↦ const (EuclideanSpace ℝ S) V * u j * const (EuclideanSpace ℝ S) V'
  have hcoeff (j : J) : Matrix.toEuclideanCLM (𝕜 := ℂ) (M' j) =
      V * Matrix.toEuclideanCLM (𝕜 := ℂ) (M j) * V' := by
    have hc := fockGauge_mul_of_mem_gaugeGrading (hM j) α
    change _ = z j • Matrix.toEuclideanCLM (𝕜 := ℂ) (M j) at hc
    calc
      _ = D * (z j • Matrix.toEuclideanCLM (𝕜 := ℂ) (M j)) * D' := by
        simp only [M', map_smul, map_mul, mul_smul_comm, smul_mul_assoc]
        rfl
      _ = V * Matrix.toEuclideanCLM (𝕜 := ℂ) (M j) * V' := by
        rw [← hc]
        simp only [V, V', mul_assoc]
  have hu' (j : J) (ξ : EuclideanSpace ℝ S) : u' j ξ =
      (a j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (M' j) := by
    change V * u j ξ * V' = _
    rw [hu, hcoeff, mul_smul_comm, smul_mul_assoc]
  have hD : D ∈ gaugeGrading (fockGauge q site c)
      (linkCoboundary k s).toAddMonoidHom 0 :=
    toEuclideanCLM_diagonal_mem_gaugeGrading _
  have hD' : D' ∈ gaugeGrading (fockGauge q site c)
      (linkCoboundary k s).toAddMonoidHom 0 := by
    simpa only [D', fockWeight, Matrix.diagonal_conjTranspose] using
      (toEuclideanCLM_diagonal_mem_gaugeGrading
        (q := q) (site := site) (c := c) (s := s) (star fun A ↦ ∏ m ∈ A, d m))
  have hG (α₀) : fockGauge q site c α₀ ∈ gaugeGrading (fockGauge q site c)
      (linkCoboundary k s).toAddMonoidHom 0 :=
    toEuclideanCLM_diagonal_mem_gaugeGrading _
  have hV : V ∈ gaugeGrading (fockGauge q site c)
      (linkCoboundary k s).toAddMonoidHom 0 := by
    simpa only [zero_add] using SetLike.GradedMul.mul_mem hD (hG α)
  have hV' : V' ∈ gaugeGrading (fockGauge q site c)
      (linkCoboundary k s).toAddMonoidHom 0 := by
    simpa only [zero_add] using SetLike.GradedMul.mul_mem (hG (-α)) hD'
  have hx' : ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u' j) ∈
      localWeylAlgebra k q site c s :=
    sum_weyl_mul_fourierMultiplier_const_mul_mem_localWeylAlgebra hV hV' δ u hx
  have heq : x = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u' j) :=
    Lp.fourierMultiplier_const_mul_sum_weyl_mul_mul_const Finset.univ V V' δ u
  have hreal := sliceRealisation_conj_heat_mul_mul_heat emb hr hφ hs hrq ht hQ
    lam a δ M' hu' hδ hx' β
  have htarget : R heat * R x * R heat =
      Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ (fun _ ↦ volume)
        (fun j ↦ Lp.regularizedDensity t (Q j) (lam j) (a j) (δ j))
        (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (M' j)))
        (-(2 * Real.pi)⁻¹ • β) := by
    exact (congrArg (fun w ↦ R heat * R w * R heat) heq).trans hreal
  let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)))
  let W : EuclideanSpace ℝ S → H →L[ℂ] H := slicePhase e (Finset K) hr φ s
  let T : J → H →L[ℂ] H := fun j ↦ Lp.twistedOp volume
    (Lp.regularizedDensity t (Q j) (lam j) (a j) (δ j))
    (sliceElectric e (Finset K) hr (linkExtension φ s)) (-(2 * Real.pi)⁻¹ • β)
  let F : Matrix (Finset Λ) (Finset Λ) ℂ → H →L[ℂ] H := fun A ↦
    Lp.fibreMatrix (E := ℂ) (μ := (volume : Measure (Configuration e r (k + 1))))
      (fockLocalisation K emb A)
  have hterm (j : J) : z j • (W (δ j) * F (fockWeight d * M j * (fockWeight d)ᴴ) * T j) =
      W (δ j) * T j * F (M' j) := by
    have hc : T j * F (fockWeight d * M j * (fockWeight d)ᴴ) =
        F (fockWeight d * M j * (fockWeight d)ᴴ) * T j :=
      twistedOp_sliceElectric_comp_fibreMatrix hr
        (Lp.integrable_regularizedDensity ht (hQ j) _ _ _) _ _
    have hF : F (M' j) = z j • F (fockWeight d * M j * (fockWeight d)ᴴ) := by
      simp only [F, M', fockLocalisation_smul, Lp.fibreMatrix, Matrix.smul_apply,
        smul_smul, Finset.smul_sum, smul_eq_mul]
    symm
    calc
      _ = W (δ j) * T j * (z j • F (fockWeight d * M j * (fockWeight d)ᴴ)) :=
        congrArg (fun A : H →L[ℂ] H ↦ W (δ j) * T j * A) hF
      _ = z j • (W (δ j) * (T j * F (fockWeight d * M j * (fockWeight d)ᴴ))) := by
        have hscale : W (δ j) * T j *
            (z j • F (fockWeight d * M j * (fockWeight d)ᴴ)) =
            z j • (W (δ j) * T j * F (fockWeight d * M j * (fockWeight d)ᴴ)) :=
          mul_smul_comm _ _ _
        exact hscale.trans (congrArg (fun A : H →L[ℂ] H ↦ z j • A)
          (mul_assoc (W (δ j)) (T j) (F (fockWeight d * M j * (fockWeight d)ᴴ))))
      _ = z j • (W (δ j) * (F (fockWeight d * M j * (fockWeight d)ᴴ) * T j)) :=
        congrArg (fun A : H →L[ℂ] H ↦ z j • (W (δ j) * A)) hc
      _ = _ := congrArg (fun A : H →L[ℂ] H ↦ z j • A)
        (mul_assoc (W (δ j)) (F (fockWeight d * M j * (fockWeight d)ᴴ)) (T j)).symm
  have hsum : (∑ j, z j •
      (W (δ j) * F (fockWeight d * M j * (fockWeight d)ᴴ) * T j)) =
      ∑ j, W (δ j) * T j * F (M' j) := Finset.sum_congr rfl fun j _ ↦ hterm j
  change R heat * R x * R heat = ∑ j, W (δ j) * T j * F (M' j) at htarget
  exact hsum.trans htarget.symm

/-- With zero temporal chart, the same finite electric sum is the crossing-coordinate
realisation of the original local operator. A presentation is an input only to this
coefficient calculation; `exists_kernels_transferOp_eq_sliceRealisation` constructs it. -/
theorem sum_slicePhase_fibreMatrix_regularized_eq_crossing
    (emb : Λ ↪ K) (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (hrq : r * q = 2 * Real.pi)
    {t : ℝ} (ht : 0 < t) (Q : J → Matrix S S ℝ) (hQ : ∀ j, (Q j).PosSemidef)
    (lam : J → S → ℂ) (a : J → ℂ) (δ : J → EuclideanSpace ℝ S)
    (M : J → Matrix (Finset Λ) (Finset Λ) ℂ)
    (hM : ∀ j, Matrix.toEuclideanCLM (𝕜 := ℂ) (M j) ∈
      gaugeGrading (fockGauge q site c) (linkCoboundary k s).toAddMonoidHom (δ j))
    (hδ : ∀ j, HasIntegerCharge k q s (δ j))
    (u : J → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset Λ) →L[ℂ] EuclideanSpace ℂ (Finset Λ)))
    (hu : ∀ j ξ, u j ξ = (a j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) •
      Matrix.toEuclideanCLM (𝕜 := ℂ) (M j))
    {x : Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s)
    (hrep : x = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j))
    (d : Λ → ℂ) (β : EuclideanSpace ℝ S) :
    let U := Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
      (const (EuclideanSpace ℝ S) (Matrix.toEuclideanCLM (𝕜 := ℂ) (fockWeight d)))
    let heat := Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
      (Lp.heatSymbol (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ)) t ht.le)
    let R := fun z ↦ sliceRealisation e K hr φ s emb q
      (Lp.weyl _ β * z * Lp.weyl _ (-β))
    (∑ j, slicePhase e (Finset K) hr φ s (δ j) *
      Lp.fibreMatrix (E := ℂ) (μ := (volume : Measure (Configuration e r (k + 1))))
        (fockLocalisation K emb (fockWeight d * M j * (fockWeight d)ᴴ)) *
      Lp.twistedOp volume (Lp.regularizedDensity t (Q j) (lam j) (a j) (δ j))
        (sliceElectric e (Finset K) hr (linkExtension φ s))
        (-(2 * Real.pi)⁻¹ • β)) = R heat * R (U * x * star U) * R heat := by
  intro U heat R
  let Hj := ↥(Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S)))
  let Xj : Hj →L[ℂ] Hj := ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j)
  let Vj : Hj →L[ℂ] Hj := Lp.fourierMultiplierStarAlgHom _ (const (EuclideanSpace ℝ S)
    (Matrix.toEuclideanCLM (𝕜 := ℂ) ((fockWeight d)ᴴ)))
  have hG0 : fockGauge q site c (0 : CubicalCell (ι → ℤ) ι k → ℝ) = 1 := by
    simp only [fockGauge, fockGaugePhase, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      ofReal_zero, zero_mul, Complex.exp_zero, Matrix.diagonal_one, map_one]
  have hV : Vj = star U := by
    have hc : const (EuclideanSpace ℝ S)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) ((fockWeight d)ᴴ)) =
        star (const (EuclideanSpace ℝ S)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (fockWeight d))) :=
      BoundedContinuousFunction.ext fun _ ↦ by
        change Matrix.toEuclideanCLM (𝕜 := ℂ) ((fockWeight d)ᴴ) =
          star (Matrix.toEuclideanCLM (𝕜 := ℂ) (fockWeight d))
        exact map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)) _
    exact (congrArg (Lp.fourierMultiplierStarAlgHom _) hc).trans (map_star _ _)
  have h := sum_slicePhase_fibreMatrix_regularized_eq_sliceRealisation emb hr hφ hs hrq
    ht Q hQ lam a δ M hM hδ u hu (hrep ▸ hx) d 0 β
  dsimp only at h
  simp only [map_zero, inner_zero_right, ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul, neg_zero, hG0, mul_one, one_mul] at h
  have hxx : U * Xj * Vj = U * x * star U :=
    congrArg₂ (fun v w : Hj →L[ℂ] Hj ↦ U * v * w) hrep.symm hV
  exact h.trans (congrArg (fun v ↦ R heat * R v * R heat) hxx)

end Local

end AbelianGauge
