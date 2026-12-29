/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceRealisationHeatPartition

/-!
# Square roots of complete local-realisation heat blocks

The native CFC square root halves every original local heat time and the complementary
heat time, with one actual gauge projection and the exact gauge-volume square root.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain

universe u

namespace AbelianGauge

open scoped Classical in
/-- The complete projected local-realisation heat block has its native CFC root.
This includes local 1/4 to 1/8 and complementary 1/2 to 1/4, and the unprimed local 1/2
to 1/4. No positivity or commutation of constructed operators is assumed. -/
theorem sqrt_normalized_list_prod_sliceRealisation_conj_heat_comp_twistedOp
    {X ι K α : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [LinearOrder K] [Fintype K] [Fintype α] {Λ : α → Type*}
    [∀ i, LinearOrder (Λ i)] [∀ i, Fintype (Λ i)]
    [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
    {e : ι → X} {r q : ℝ} {k : ℕ} {S : α → Type u} [∀ i, Fintype (S i)]
    {S' : Type u} [Fintype S'] [DecidableEq S']
    (emb : ∀ i, Λ i ↪ K) (hr : 0 < r) (φ : (ι → ℤ) → X)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i) (hrq : r * q = 2 * Real.pi)
    (s : ∀ i, S i → CubicalCell (ι → ℤ) ι (k + 1))
    (s' : S' → CubicalCell (ι → ℤ) ι (k + 1))
    (hg : Function.Bijective (Sum.elim
      (fun σ : Sigma S ↦ (⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ :
        CubicalCell X ι (k + 1))) fun σ ↦ ⟨φ (s' σ).site, (s' σ).dirs⟩))
    (l : List α) (hl : l.Perm Finset.univ.toList)
    (t : α → ℝ) (ht : ∀ i, 0 < t i) {t' : ℝ} (ht' : 0 < t')
    (β : ∀ i, EuclideanSpace ℝ (S i)) (β' : EuclideanSpace ℝ S')
    (ζ : Finset K → CubicalCell X ι k → ℤ) :
    let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)))
    letI : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (H →L[ℂ] H) :=
      (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
    letI : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
    letI : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
    let R := fun (u : α → ℝ) (hu : ∀ i, 0 < u i) (v : ℝ) ↦
      (l.map fun i ↦ sliceRealisation e K hr φ (s i) (emb i) q
        (Lp.weyl (EuclideanSpace ℂ (Finset (Λ i))) (β i) *
          Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (Λ i)))
            (Lp.heatSymbol (V := EuclideanSpace ℝ (S i))
              (EuclideanSpace ℂ (Finset (Λ i))) (u i) (hu i).le) *
          Lp.weyl (EuclideanSpace ℂ (Finset (Λ i))) (-β i))).prod *
        Lp.twistedOp volume (fun w : EuclideanSpace ℝ S' ↦
          Matrix.gaussianKernel (v • 1) 0 (-w).ofLp)
          (sliceElectric e (Finset K) hr (linkExtension φ s')) (-(2 * Real.pi)⁻¹ • β')
    let P : H →L[ℂ] H := sliceGaugeProjection e r k (Finset K) hr ζ
    CFC.sqrt (((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) • (R t ht t' ∘L P)) =
      ((r ^ ((Fintype.card (CubicalCell X ι k) : ℝ) / 2) : ℝ) : ℂ) •
        (R (fun i ↦ t i / 2) (fun i ↦ half_pos (ht i)) (t' / 2) ∘L P) := by
  classical
  intro H R P
  let : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
  let : Module ℝ (H →L[ℂ] H) :=
    (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
  let : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
  let : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
  let g := Equiv.ofBijective _ hg
  let b := fun (u : α → ℝ) (v : ℝ) c ↦
    Sum.elim (fun σ : Sigma S ↦ u σ.1) (fun _ : S' ↦ v) (g.symm c)
  let ξ := WithLp.toLp 2 fun c ↦ -(2 * Real.pi)⁻¹ *
    Sum.elim (fun σ : Sigma S ↦ β σ.1 σ.2) (fun σ : S' ↦ β' σ) (g.symm c)
  let L := (WithLp.linearEquiv 2 ℝ (CubicalCell X ι (k + 1) → ℝ)).toLinearMap
  let G (u : α → ℝ) (v : ℝ) : H →L[ℂ] H := Lp.twistedOp volume
    (fun w : EuclideanSpace ℝ (CubicalCell X ι (k + 1)) ↦
      Matrix.gaussianKernel (Matrix.diagonal (b u v)) 0 w.ofLp)
      (sliceElectric e (Finset K) hr L) ξ
  have hR (u : α → ℝ) (hu : ∀ i, 0 < u i) (v : ℝ) (hv : 0 < v) : R u hu v = G u v :=
    list_prod_sliceRealisation_conj_heat_comp_twistedOp emb hr φ hφ hrq s s' hg l hl
      u hu hv β β'
  have hb (c) : 0 < b t t' c := by
    dsimp [b]
    cases g.symm c with
    | inl σ => exact ht σ.1
    | inr σ => exact ht'
  have halfb (c) : (1 / 2 : ℝ) * b t t' c = b (fun i ↦ t i / 2) (t' / 2) c := by
    dsimp [b]
    cases g.symm c <;> dsimp <;> ring
  have hhalf : (1 / 2 : ℝ) • Matrix.diagonal (b t t') =
      Matrix.diagonal (b (fun i ↦ t i / 2) (t' / 2)) := by
    ext c d
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp only [halfb, mul_zero]
  have hroot := sqrt_normalized_twistedOp_sliceElectric_comp_sliceGaugeProjection
    (e := e) hr L (Matrix.posDef_diagonal_iff.2 hb) ξ ζ
  simp only [hhalf] at hroot
  let c : ℂ := ((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ)
  let c' : ℂ := ((r ^ ((Fintype.card (CubicalCell X ι k) : ℝ) / 2) : ℝ) : ℂ)
  exact (congrArg (fun A : H →L[ℂ] H ↦ CFC.sqrt (c • (A ∘L P))) (hR t ht t' ht')).trans
    (hroot.trans (congrArg (fun A : H →L[ℂ] H ↦ c' • (A ∘L P))
      (hR (fun i ↦ t i / 2) (fun i ↦ half_pos (ht i)) (t' / 2) (half_pos ht')).symm))

end AbelianGauge
