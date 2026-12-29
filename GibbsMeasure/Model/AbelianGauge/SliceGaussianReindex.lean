/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceWeyl
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.FourierKernel.Diagonal

/-!
# Reindexing electric Gaussian integrals

A finite equivalence of link indices preserves the Gaussian electric operator,
including its Fourier character. The index types may have independent universes.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain

namespace AbelianGauge

/-- Reindexing a link family preserves its modulated Gaussian electric integral. -/
theorem twistedOp_gaussianKernel_linkExtension_equiv
    {X ι I S S' : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Finite I]
    [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
    {e : ι → X} {r : ℝ} {k : ℕ} (hr : 0 < r)
    (φ : (ι → ℤ) → X) (s : S' → CubicalCell (ι → ℤ) ι k)
    (f : S ≃ S') {t : ℝ} (ht : 0 < t) (ξ : EuclideanSpace ℝ S') :
    Lp.twistedOp volume
      (fun v : EuclideanSpace ℝ S' ↦ Matrix.gaussianKernel (t • 1) 0 (-v).ofLp)
      (sliceElectric e I hr (linkExtension φ s)) ξ =
    Lp.twistedOp volume
      (fun v : EuclideanSpace ℝ S ↦ Matrix.gaussianKernel (t • 1) 0 (-v).ofLp)
      (sliceElectric e I hr (linkExtension φ (s ∘ f)))
      (WithLp.toLp 2 fun a ↦ ξ (f a)) := by
  classical
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f
  have hgauss (v : EuclideanSpace ℝ S') :
      Matrix.gaussianKernel (t • (1 : Matrix S S ℝ)) 0 (-(E.symm v)).ofLp =
        Matrix.gaussianKernel (t • (1 : Matrix S' S' ℝ)) 0 (-v).ofLp := by
    have hdiag : t • (1 : Matrix S S ℝ) = Matrix.diagonal fun _ ↦ t := by
      ext a b
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    have hdiag' : t • (1 : Matrix S' S' ℝ) = Matrix.diagonal fun _ ↦ t := by
      ext a b
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag, hdiag', Matrix.gaussianKernel_diagonal _ (fun _ ↦ ht),
      Matrix.gaussianKernel_diagonal _ (fun _ ↦ ht)]
    rw [← f.prod_comp]
    apply Finset.prod_congr rfl
    intro a _
    simp [E]
  have hlink (v : EuclideanSpace ℝ S) :
      linkExtension φ s (E v) = linkExtension φ (s ∘ f) v := by
    funext b
    simp only [linkExtension_apply]
    exact (f.sum_comp _).symm.trans (by simp [E])
  have hh : Integrable (fun v : EuclideanSpace ℝ S ↦
      Matrix.gaussianKernel (t • (1 : Matrix S S ℝ)) 0 (-v).ofLp) := by
    simpa only [Function.comp_def, WithLp.ofLp_neg] using
      (EuclideanSpace.integrable_gaussianKernel (Matrix.PosDef.one.smul ht) 0).comp_neg
  have key := Lp.twistedOp_map (f := E) (π := E.symm)
    (ν := (volume : Measure (EuclideanSpace ℝ S)))
    (h := fun v ↦ Matrix.gaussianKernel (t • (1 : Matrix S S ℝ)) 0 (-v).ofLp)
    (T := sliceElectric e I hr (linkExtension φ s))
    E.toHomeomorph.toMeasurableEquiv.measurableEmbedding E.symm_apply_apply
    (fun v w ↦ by rw [← E.inner_map_map v (E.symm w), E.apply_symm_apply])
    hh (norm_sliceElectric_le hr) (stronglyMeasurable_inner_sliceElectric hr) ξ
  rw [E.measurePreserving.map_eq] at key
  have hfun : (fun v ↦ Matrix.gaussianKernel (t • (1 : Matrix S S ℝ)) 0 (-v).ofLp) ∘
      E.symm = fun v ↦ Matrix.gaussianKernel (t • (1 : Matrix S' S' ℝ)) 0 (-v).ofLp :=
    funext hgauss
  rw [hfun] at key
  have hT : (sliceElectric e I hr (linkExtension φ s)) ∘ E =
      sliceElectric e I hr (linkExtension φ (s ∘ f)) := by
    funext v
    simp only [Function.comp_apply, sliceElectric, hlink]
  rw [hT] at key
  have hξ : E.symm ξ = WithLp.toLp 2 (fun a ↦ ξ (f a)) := by
    ext a
    simp [E]
  simpa only [hξ] using key

end AbelianGauge
