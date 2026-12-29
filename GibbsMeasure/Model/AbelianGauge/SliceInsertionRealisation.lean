/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceInsertionKernel

/-!
# Quotient realisations of regularized local insertions

The finite Gaussian normal form of a local Weyl operator identifies its insertion transfer
with the translated quotient heat sandwich and complementary electric heat. Constant Fock
conjugation retains the spin factors and temporal phases. The magnetic multipliers, spatial
background, gauge volume and Gaussian normalisation remain explicit.

This is the local operator calculation for the C10-MT item of `Divergences.md`. Products of
insertions on disjoint supports, the complete slab/sector instance and the printed mixed
trace are separate obligations of that item.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell ExteriorAlgebra Complex BoundedContinuousFunction
open scoped RealInnerProductSpace

namespace AbelianGauge

section ConstantFock

variable {ι Λ S κ : Type*} [LinearOrder ι] [LinearOrder Λ] [Fintype Λ] [Fintype S]
  [Fintype κ] {k : ℕ} {q : ℝ} {site : Λ → CubicalCell (ι → ℤ) ι k} {c : Λ → ℤ}
  {s : S → CubicalCell (ι → ℤ) ι (k + 1)}

/-- Constant Fock coefficients of grade zero preserve a finite local Weyl normal form by
multiplying its coefficient fields on the left and right. -/
theorem sum_weyl_mul_fourierMultiplier_const_mul_mem_localWeylAlgebra
    {A B : EuclideanSpace ℂ (Finset Λ) →L[ℂ] EuclideanSpace ℂ (Finset Λ)}
    (hA : A ∈ gaugeGrading (fockGauge q site c) (linkCoboundary k s).toAddMonoidHom 0)
    (hB : B ∈ gaugeGrading (fockGauge q site c) (linkCoboundary k s).toAddMonoidHom 0)
    (δ : κ → EuclideanSpace ℝ S)
    (u : κ → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset Λ) →L[ℂ] EuclideanSpace ℂ (Finset Λ)))
    (hx : ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j) ∈
      localWeylAlgebra k q site c s) :
    ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _
      (const (EuclideanSpace ℝ S) A * u j * const (EuclideanSpace ℝ S) B) ∈
        localWeylAlgebra k q site c s := by
  have hleft := fourierMultiplier_const_mem_localWeylAlgebra hA
  have hright := fourierMultiplier_const_mem_localWeylAlgebra hB
  have hmem := (localWeylAlgebra k q site c s).mul_mem
    ((localWeylAlgebra k q site c s).mul_mem hleft hx) hright
  have heq := Lp.fourierMultiplier_const_mul_sum_weyl_mul_mul_const
    (V := EuclideanSpace ℝ S) (F := EuclideanSpace ℂ (Finset Λ))
    (Finset.univ : Finset κ) A B δ u
  exact (congrArg (fun T : Lp (EuclideanSpace ℂ (Finset Λ)) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
    Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S)) ↦
    T ∈ localWeylAlgebra k q site c s) heq).mp hmem

end ConstantFock

open AffineSignedPerm CubicalCell
section FiniteRegularizedOperator
open AffineSignedPerm CubicalCell
variable {n : ℕ} {J spin S : Type*} [Fintype J] [Fintype spin] [Fintype S]
  [LinearOrder (J × Fin 2 × spin)]
  {Y : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y] {e' : Fin n → Y} {r q : ℝ}
variable [DecidableEq S] [Fact (0 < r)]
    {S' Kout ι₀ : Type*} [Fintype S'] [DecidableEq S'] [Fintype ι₀]
    [MeasurableSpace Kout] [MeasurableSingletonClass Kout] [Fintype Kout]
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    {ev : spin → ℝ} (hev : ∀ σ, |ev σ| ≤ 1) (hrq : r * q = 2 * Real.pi)
    (cl : J ↪ SlabLabel n Y) (yJ : J → Fin n → ℤ)
    (hcl : ∀ j, (cl j).1 = Fintype.linearCombination ℤ e' (yJ j))

variable
    (L : S → (Fin n → ℤ) × Fin n) (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (hg : Function.Bijective (Sum.elim
      (fun σ ↦ (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) :
        CubicalCell Y (Fin n) 1))
      fun σ ↦ ⟨Fintype.linearCombination ℤ e' (s' σ).site, (s' σ).dirs⟩))
    {t : ℝ} (ht : 0 < t) {Q : ι₀ → Matrix S S ℝ} (hQ : ∀ j, (Q j).PosSemidef)
    (lam : ι₀ → S → ℂ) (a : ι₀ → ℂ) (δ : ι₀ → EuclideanSpace ℝ S)
    (hδ : ∀ j, HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L σ)) (δ j))
    (M : ι₀ → Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ)
    (hM : ∀ j, Matrix.toEuclideanCLM (𝕜 := ℂ) (M j) ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom (δ j))
    {lo hi : Fin n → ℤ} (hs : ∀ σ, linkEquiv (L σ) ∈ boxCells coordFrame lo hi 1)

variable
    (Ā : Configuration e' r (0 + 1) → CubicalCell Y (Fin n) 1 → ℝ) (η : Configuration e' r (0 + 1))
    (hĀ : ∀ c, IsLiftOn (Fintype.linearCombination ℤ e') (c + η)
      (boxCells coordFrame lo hi 1) (boxCells coordFrame lo hi 2)
      (fun b ↦ Ā c ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩))
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    (N : Configuration e' r (0 + 1) → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Kout ℂ)
    (hĀm : Measurable Ā) (hN : ∀ i j, Measurable fun c ↦ N c i j)
    {CN : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ CN)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ)


variable {u : ι₀ → EuclideanSpace ℝ S →ᵇ
    (EuclideanSpace ℂ (Finset (J × Fin 2 × spin)) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × spin)))}
    (hu : ∀ j ξ, u j ξ = (a j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) •
      Matrix.toEuclideanCLM (𝕜 := ℂ) (M j))
    (hx : ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j) ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge
      (fun σ ↦ linkEquiv (L σ)))

include hev hrq hcl hg ht hQ hδ hM hs hĀ hĀm hN hNC hu hx

/-- The finite regularized insertion transfer is the actual quotient realisation of the
local normal form, with the constant spin and temporal gauge conjugations. Both magnetic
multipliers and the spatial background remain in the sandwich, while `r^v` and the Gaussian
normalisation are explicit. This is the local operator identification in the reduction of
[LP1, eq:diag-mixed-trace]; disjoint products and the source trace are owed in C10-MT. -/
theorem transferOp_sliceInsIntegrand_sum_regularizedKernel_eq_sliceRealisation :
    let φ := Fintype.linearCombination ℤ e'
    let s : S → CubicalCell (Fin n → ℤ) (Fin n) 1 := fun σ ↦ linkEquiv (L σ)
    let site := fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)
    let α : CubicalCell (Fin n → ℤ) (Fin n) 0 → ℝ := fun v ↦
      (AddCircle.equivIco r 0 (bph ⟨φ v.site, v.dirs⟩) : ℝ)
    let D := Matrix.toEuclideanCLM (𝕜 := ℂ) (fockWeight fun m : J × Fin 2 × spin ↦
      I * (ev m.2.2 : ℂ))
    let D' := Matrix.toEuclideanCLM (𝕜 := ℂ) (fockWeight fun m : J × Fin 2 × spin ↦
      -I * (ev m.2.2 : ℂ))
    let V := D * fockGauge q site modeCharge α
    let V' := fockGauge q site modeCharge (-α) * D'
    let x := ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _
      (const (EuclideanSpace ℝ S) V * u j * const (EuclideanSpace ℝ S) V')
    let βS := linkRead 1 s (fun b ↦ β ⟨φ b.site, b.dirs⟩)
    let βS' := linkRead 1 s' (fun b ↦ β ⟨φ b.site, b.dirs⟩)
    let heat := Lp.weyl (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) βS *
      Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol (V := EuclideanSpace ℝ S)
        (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) t ht.le) * Lp.weyl _ (-βS)
    let k := fun (j : ι₀) (x y : S → ℝ) ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel t (Q j) (lam j) (a j) (δ j)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j)) (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    transferOp (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
        (volume : Measure (Configuration e' r (0 + 1)))
        (sliceInsIntegrand e' r N b b'
          (insLinkMatrix e' spin ev cl L (fun x y ↦ ∑ j, k j x y) Ā bph β)) =
      ((((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
        ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ))) •
        sliceInsertionSandwich (e := e') (k := 0) (Fact.out : 0 < r) b b' hN hNC η
          ((((sliceRealisation (k := 0) e' (SlabIndex spin n Y ×ₗ Fin 2) (Fact.out : 0 < r)
            φ s (revLinkModeEmb cl) q heat *
            sliceRealisation (k := 0) e' (SlabIndex spin n Y ×ₗ Fin 2) (Fact.out : 0 < r)
              φ s (revLinkModeEmb cl) q (Lp.weyl _ βS * x * Lp.weyl _ (-βS))) *
            sliceRealisation (k := 0) e' (SlabIndex spin n Y ×ₗ Fin 2) (Fact.out : 0 < r)
              φ s (revLinkModeEmb cl) q heat) ∘L
            Lp.twistedOp volume (fun v : EuclideanSpace ℝ S' ↦
              Matrix.gaussianKernel ((1 / 2 : ℝ) • 1) 0 (-v).ofLp)
              (sliceElectric (k := 0 + 1) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2))
                (Fact.out : 0 < r)
                (linkExtension (k := 0 + 1) φ s')) (-(2 * Real.pi)⁻¹ • βS')) ∘L
            sliceGaugeProjection e' r 0 (Finset (SlabIndex spin n Y ×ₗ Fin 2))
              (Fact.out : 0 < r) (slabCharge spin)) := by
  intro φ s site α D D' V V' x βS βS' heat k
  have hφ (y : Fin n → ℤ) (i : Fin n) : φ (y + Pi.single i 1) = φ y + e' i := by
    simp [φ, map_add]
  have hgrad : linkCoboundary 0 s α = linkRead 1 s (fun b ↦
      coboundary e' 0 (fun v ↦ (AddCircle.equivIco r 0 (bph v) : ℝ))
        ⟨φ b.site, b.dirs⟩) := by
    change linkRead 1 s (coboundary (fun i : Fin n ↦ Pi.single i 1) 0 α) = _
    exact congrArg (linkRead 1 s) (coboundary_comp (k := 0) hφ
      (fun v ↦ (AddCircle.equivIco r 0 (bph v) : ℝ)))
  let z := fun j ↦ cexp ((inner ℝ (δ j) (linkRead 1 s fun b ↦
    coboundary e' 0 (fun v ↦ (AddCircle.equivIco r 0 (bph v) : ℝ))
      ⟨φ b.site, b.dirs⟩) : ℝ) * I)
  let M' := fun j ↦ z j • (fockWeight (fun m : J × Fin 2 × spin ↦ I * (ev m.2.2 : ℂ)) *
    M j * fockWeight (fun m : J × Fin 2 × spin ↦ -I * (ev m.2.2 : ℂ)))
  let u' := fun j ↦ const (EuclideanSpace ℝ S) V * u j * const (EuclideanSpace ℝ S) V'
  have hcoeff (j : ι₀) : Matrix.toEuclideanCLM (𝕜 := ℂ) (M' j) =
      V * Matrix.toEuclideanCLM (𝕜 := ℂ) (M j) * V' := by
    have hc := fockGauge_mul_of_mem_gaugeGrading (s := s) (site := site) (hM j) α
    rw [hgrad] at hc
    change _ = z j • Matrix.toEuclideanCLM (𝕜 := ℂ) (M j) at hc
    calc Matrix.toEuclideanCLM (𝕜 := ℂ) (M' j) =
        D * (z j • Matrix.toEuclideanCLM (𝕜 := ℂ) (M j)) * D' := by
          simp only [M', map_smul, map_mul, mul_smul_comm, smul_mul_assoc]
          rfl
      _ = V * Matrix.toEuclideanCLM (𝕜 := ℂ) (M j) * V' := by
          rw [← hc]
          simp only [V, V', mul_assoc]
  have hu' (j : ι₀) (ξ : EuclideanSpace ℝ S) : u' j ξ =
      (a j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (M' j) := by
    change V * u j ξ * V' = _
    rw [hu, hcoeff, mul_smul_comm, smul_mul_assoc]
  have hD : D ∈ gaugeGrading (fockGauge q site modeCharge)
      (linkCoboundary 0 s).toAddMonoidHom 0 :=
    toEuclideanCLM_diagonal_mem_gaugeGrading _
  have hD' : D' ∈ gaugeGrading (fockGauge q site modeCharge)
      (linkCoboundary 0 s).toAddMonoidHom 0 :=
    toEuclideanCLM_diagonal_mem_gaugeGrading _
  have hG (a₀) : fockGauge q site modeCharge a₀ ∈
      gaugeGrading (fockGauge q site modeCharge) (linkCoboundary 0 s).toAddMonoidHom 0 :=
    toEuclideanCLM_diagonal_mem_gaugeGrading _
  have hV : V ∈ gaugeGrading (fockGauge q site modeCharge)
      (linkCoboundary 0 s).toAddMonoidHom 0 := by
    simpa only [zero_add] using SetLike.GradedMul.mul_mem hD (hG α)
  have hV' : V' ∈ gaugeGrading (fockGauge q site modeCharge)
      (linkCoboundary 0 s).toAddMonoidHom 0 := by
    simpa only [zero_add] using SetLike.GradedMul.mul_mem (hG (-α)) hD'
  have hx' : ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u' j) ∈
      localWeylAlgebra 0 q site modeCharge s :=
    sum_weyl_mul_fourierMultiplier_const_mul_mem_localWeylAlgebra
      (s := s) (site := site) (c := modeCharge) hV hV' δ u hx
  have hsum := sum_sliceInsertionW_regularized_eq (revLinkModeEmb cl)
    (e := e') (k := 0) (φ := φ) (s := s) (s' := s') (Fact.out : 0 < r) hφ hg
    hrq ht hQ lam a δ M' hu' hδ hx'
    βS (by norm_num : (0 : ℝ) < 1 / 2) βS' (slabCharge spin)
  have htrans := transferOp_sliceInsIntegrand_sum_regularizedKernel (e' := e')
    hev hrq cl yJ hcl L s'
    hg ht hQ lam a δ hδ M hM hs Ā η hĀ bph β N hĀm hN hNC b b'
  let C : ℂ := ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
    ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ)
  have hM' (j : ι₀) :
      (((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
        ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) * z j) •
        fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl)
          (fockWeight (fun m ↦ I * (ev m.2.2 : ℂ)) * M j *
            fockWeight (fun m ↦ -I * (ev m.2.2 : ℂ))) =
        C • fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl) (M' j) := by
    simp only [M', fockLocalisation_smul, smul_smul]
    rfl
  have hscaled (j : ι₀) :
      sliceInsertionW (e := e') (k := 0) (Fact.out : 0 < r) φ s (δ j)
        ((((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
          ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) * z j) •
          fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl)
            (fockWeight (fun m ↦ I * (ev m.2.2 : ℂ)) * M j *
              fockWeight (fun m ↦ -I * (ev m.2.2 : ℂ))))
        (sliceRegularizedDensity φ s s' t (Q j) (lam j) (a j) (δ j)
          (-(2 * Real.pi)⁻¹ • βS) (1 / 2) (-(2 * Real.pi)⁻¹ • βS')) (slabCharge spin) =
        C • sliceInsertionW (e := e') (k := 0) (Fact.out : 0 < r) φ s (δ j)
          (fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl) (M' j))
          (sliceRegularizedDensity φ s s' t (Q j) (lam j) (a j) (δ j)
            (-(2 * Real.pi)⁻¹ • βS) (1 / 2) (-(2 * Real.pi)⁻¹ • βS')) (slabCharge spin) := by
    exact (congrArg (fun A : Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
        (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ ↦
      sliceInsertionW (e := e') (k := 0) (Fact.out : 0 < r) φ s (δ j) A
        (sliceRegularizedDensity φ s s' t (Q j) (lam j) (a j) (δ j)
          (-(2 * Real.pi)⁻¹ • βS) (1 / 2) (-(2 * Real.pi)⁻¹ • βS')) (slabCharge spin))
      (hM' j)).trans (sliceInsertionW_smul _ _ _ _ _ _ _ _)
  refine htrans.trans
    ((sliceInsertionSandwich_finsetSum (e := e') (k := 0) (Fact.out : 0 < r)
      b b' hN hNC η Finset.univ _).symm.trans ?_)
  refine (congrArg (fun T : Lp ℂ 2 (sliceMeasure e' r (0 + 1)
      (Finset (SlabIndex spin n Y ×ₗ Fin 2))) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))) ↦
    sliceInsertionSandwich (e := e') (k := 0) (Fact.out : 0 < r) b b' hN hNC η T)
      ((Finset.sum_congr rfl fun j _ ↦ hscaled j).trans (Finset.smul_sum (r := C)).symm)).trans ?_
  refine (sliceInsertionSandwich_smul (e := e') (k := 0) (Fact.out : 0 < r)
    b b' hN hNC η C _).trans ?_
  exact congrArg (fun T : Lp ℂ 2 (sliceMeasure e' r (0 + 1)
      (Finset (SlabIndex spin n Y ×ₗ Fin 2))) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))) ↦
    C • sliceInsertionSandwich (e := e') (k := 0) (Fact.out : 0 < r) b b' hN hNC η T) hsum

end FiniteRegularizedOperator
end AbelianGauge
