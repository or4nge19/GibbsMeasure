/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlicePartitionHeat

/-!
# Square roots of complete partition heat

The complete product of electric Gaussians, with one gauge projection, has its native
CFC square root by halving every link parameter. The gauge-volume square root is explicit.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain

namespace AbelianGauge

open scoped Classical in
/-- The square root of normalized projected partition heat halves every link variance.
In particular, local parameters 1/4 and complementary parameters 1/2 become 1/8 and 1/4. -/
theorem sqrt_normalized_list_prod_twistedOp_linkExtension_gaussianKernel_diagonal
    {X ι I α : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] [DecidableEq I] [Fintype α]
    {e : ι → X} {r : ℝ} {k : ℕ} {S : α → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hr : 0 < r) (φ : (ι → ℤ) → X)
    (s : ∀ i, S i → CubicalCell (ι → ℤ) ι (k + 1))
    (hg : Function.Bijective fun σ : Sigma S ↦
      (⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ : CubicalCell X ι (k + 1)))
    (l : List α) (hl : l.Perm Finset.univ.toList)
    (b : CubicalCell X ι (k + 1) → ℝ) (hb : ∀ c, 0 < b c)
    (ξ : EuclideanSpace ℝ (CubicalCell X ι (k + 1)))
    (ζ : I → CubicalCell X ι k → ℤ) :
    let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) I))
    letI : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (H →L[ℂ] H) :=
      (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
    letI : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
    letI : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
    let R := fun a : CubicalCell X ι (k + 1) → ℝ ↦ (l.map fun i ↦ Lp.twistedOp volume
      (fun v : EuclideanSpace ℝ (S i) ↦ Matrix.gaussianKernel
        (Matrix.diagonal fun σ ↦ a ⟨φ (s i σ).site, (s i σ).dirs⟩) 0 v.ofLp)
      (sliceElectric e I hr (linkExtension φ (s i)))
      (linkRead (k + 1) (s i) fun c ↦ ξ ⟨φ c.site, c.dirs⟩)).prod
    let P : H →L[ℂ] H := sliceGaugeProjection e r k I hr ζ
    CFC.sqrt (((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) • (R b ∘L P)) =
      ((r ^ ((Fintype.card (CubicalCell X ι k) : ℝ) / 2) : ℝ) : ℂ) •
        (R (fun c ↦ b c / 2) ∘L P) := by
  classical
  intro H R P
  let : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
  let : Module ℝ (H →L[ℂ] H) :=
    (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
  let : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
  let : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
  let L := (WithLp.linearEquiv 2 ℝ (CubicalCell X ι (k + 1) → ℝ)).toLinearMap
  let G (a : CubicalCell X ι (k + 1) → ℝ) : H →L[ℂ] H :=
    Lp.twistedOp volume (fun v : EuclideanSpace ℝ (CubicalCell X ι (k + 1)) ↦
      Matrix.gaussianKernel (Matrix.diagonal a) 0 v.ofLp) (sliceElectric e I hr L) ξ
  have hR (a : CubicalCell X ι (k + 1) → ℝ) (ha : ∀ c, 0 < a c) : R a = G a :=
    list_prod_twistedOp_linkExtension_gaussianKernel_diagonal hr φ s hg l hl a ha ξ
  have hhalf : (1 / 2 : ℝ) • Matrix.diagonal b = Matrix.diagonal fun c ↦ b c / 2 := by
    ext c d
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  have hroot := sqrt_normalized_twistedOp_sliceElectric_comp_sliceGaugeProjection (e := e) hr L
    (Matrix.posDef_diagonal_iff.2 hb) ξ ζ
  simp only [hhalf] at hroot
  let c : ℂ := ((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ)
  let c' : ℂ := ((r ^ ((Fintype.card (CubicalCell X ι k) : ℝ) / 2) : ℝ) : ℂ)
  exact (congrArg (fun A : H →L[ℂ] H ↦ CFC.sqrt (c • (A ∘L P))) (hR b hb)).trans
    (hroot.trans (congrArg (fun A : H →L[ℂ] H ↦ c' • (A ∘L P))
      (hR (fun d ↦ b d / 2) (fun d ↦ half_pos (hb d))).symm))

end AbelianGauge
