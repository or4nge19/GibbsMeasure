/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceHeatProduct
public import GibbsMeasure.Model.AbelianGauge.SliceBoundaryHeatSqrt
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.FourierKernel.Diagonal
public import Mathlib.Data.List.NodupEquivFin

/-!
# Slice heat on a finite partition

Independent quotient electric Gaussians combine into the existing all-link Gaussian.
The positive diagonal parameter and Fourier character retain every link variance.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain
open scoped InnerProductSpace

namespace AbelianGauge

open scoped Classical in
/-- Heat on a finite partition is the all-link diagonal Gaussian, before projection.
The Fourier character is restricted from one arbitrary real full-link field. -/
theorem ofFn_prod_twistedOp_linkExtension_gaussianKernel_diagonal
    {X ι I : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Finite I]
    {e : ι → X} {r : ℝ} {k N : ℕ} {S : Fin N → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hr : 0 < r) (φ : (ι → ℤ) → X) (s : ∀ i, S i → CubicalCell (ι → ℤ) ι k)
    (hg : Function.Bijective fun σ : Sigma S ↦
      (⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ : CubicalCell X ι k))
    (b : CubicalCell X ι k → ℝ) (hb : ∀ c, 0 < b c)
    (ξ : EuclideanSpace ℝ (CubicalCell X ι k)) :
    (List.ofFn fun i ↦ Lp.twistedOp volume
      (fun v : EuclideanSpace ℝ (S i) ↦ Matrix.gaussianKernel
        (Matrix.diagonal fun σ ↦ b ⟨φ (s i σ).site, (s i σ).dirs⟩) 0 v.ofLp)
      (sliceElectric e I hr (linkExtension φ (s i)))
      (linkRead k (s i) fun c ↦ ξ ⟨φ c.site, c.dirs⟩)).prod =
      Lp.twistedOp volume (fun v : EuclideanSpace ℝ (CubicalCell X ι k) ↦
        Matrix.gaussianKernel (Matrix.diagonal b) 0 v.ofLp)
        (sliceElectric e I hr
          (WithLp.linearEquiv 2 ℝ (CubicalCell X ι k → ℝ)).toLinearMap) ξ := by
  classical
  let g := Equiv.ofBijective _ hg
  let κ := fun i (v : EuclideanSpace ℝ (S i)) ↦ Matrix.gaussianKernel
    (Matrix.diagonal fun σ ↦ b (g ⟨i, σ⟩)) 0 v.ofLp
  have hi (i : Fin N) : Integrable (κ i) :=
    EuclideanSpace.integrable_gaussianKernel
      (Matrix.posDef_diagonal_iff.2 fun σ ↦ hb (g ⟨i, σ⟩)) 0
  let H := fun A : CubicalCell X ι k → ℝ ↦
    Matrix.gaussianKernel (Matrix.diagonal b) 0 A *
      ((Real.fourierChar (∑ c, A c * ξ c) : Circle) : ℂ)
  have hH (A : CubicalCell X ι k → ℝ) :
      (∏ i, κ i (linkRead k (s i) fun c ↦ A ⟨φ c.site, c.dirs⟩) *
        ((Real.fourierChar (inner ℝ (linkRead k (s i) fun c ↦ A ⟨φ c.site, c.dirs⟩)
          (linkRead k (s i) fun c ↦ ξ ⟨φ c.site, c.dirs⟩)) : Circle) : ℂ)) = H A := by
    rw [Finset.prod_mul_distrib]
    have hk := Matrix.gaussianKernel_diagonal_partition g b hb
      (0 : CubicalCell X ι k → ℂ) A
    have hsum : (∑ i, inner ℝ (linkRead k (s i) fun c ↦ A ⟨φ c.site, c.dirs⟩)
        (linkRead k (s i) fun c ↦ ξ ⟨φ c.site, c.dirs⟩)) = ∑ c, A c * ξ c := by
      simp only [inner_linkRead]
      change (∑ i, ∑ σ, A (g ⟨i, σ⟩) * ξ (g ⟨i, σ⟩)) = ∑ c, A c * ξ c
      exact (Fintype.sum_sigma (fun σ : Sigma S ↦ A (g σ) * ξ (g σ))).symm.trans
        (g.sum_comp (fun c ↦ A c * ξ c))
    have hc : (∏ i, ((Real.fourierChar (inner ℝ
        (linkRead k (s i) fun c ↦ A ⟨φ c.site, c.dirs⟩)
        (linkRead k (s i) fun c ↦ ξ ⟨φ c.site, c.dirs⟩)) : Circle) : ℂ)) =
        ((Real.fourierChar (∑ c, A c * ξ c) : Circle) : ℂ) := by
      let c : AddChar ℝ ℂ := Circle.coeHom.compAddChar Real.fourierChar
      change (∏ i, c _) = c _
      rw [← hsum]
      let f := fun i ↦ inner ℝ (linkRead k (s i) fun c ↦ A ⟨φ c.site, c.dirs⟩)
        (linkRead k (s i) fun c ↦ ξ ⟨φ c.site, c.dirs⟩)
      have he (u : Finset (Fin N)) : (∏ i ∈ u, c (f i)) = c (∑ i ∈ u, f i) := by
        induction u using Finset.cons_induction with
        | empty => simp only [Finset.prod_empty, Finset.sum_empty, AddChar.map_zero_eq_one]
        | cons i u hi ih =>
          simp only [Finset.prod_cons, Finset.sum_cons, AddChar.map_add_eq_mul, ih]
      exact he _
    exact congrArg₂ (· * ·) hk.symm hc
  have hp := ofFn_prod_twistedOp_linkExtension_eq_weakIntegral (e := e) (I := I)
    hr φ s hg κ hi
    (fun i ↦ linkRead k (s i) fun c ↦ ξ ⟨φ c.site, c.dirs⟩)
  simp only [hH] at hp
  refine hp.trans ?_
  have hHi : Integrable H :=
    ((PiLp.volume_preserving_toLp (ι := CubicalCell X ι k)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (CubicalCell X ι k → ℝ)).measurableEmbedding).2
        (EuclideanSpace.integrable_gaussianKernel (Matrix.posDef_diagonal_iff.2 hb) 0)
      |>.mul_bdd
      (by fun_prop : Continuous fun A : CubicalCell X ι k → ℝ ↦
        ((Real.fourierChar (∑ c, A c * ξ c) : Circle) : ℂ)).aestronglyMeasurable
      (ae_of_all _ fun A ↦ Lp.norm_fourierChar_coe_le _)
  have hweak := weakIntegrable_smul_sliceTranslation (I := I) hr
    (measurable_realShift (e := e) (r := r) (k := k)) hHi
  ext y : 1
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.inner_weakIntegral hweak,
    Lp.inner_twistedOp
      (EuclideanSpace.integrable_gaussianKernel (Matrix.posDef_diagonal_iff.2 hb) 0)
      (norm_sliceElectric_le hr) (stronglyMeasurable_inner_sliceElectric hr)]
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (CubicalCell X ι k) |>.integral_comp' (fun A ↦
      ⟪x, (H A • (sliceTranslation I hr (realShift e r k A)).val) y⟫_ℂ)).symm.trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun v ↦ by
    simp only [H, _root_.smul_apply, inner_smul_right]
    congr 2
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rfl

open scoped Classical in
/-- The partition heat identity retains any prescribed order of all the local factors. -/
theorem list_prod_twistedOp_linkExtension_gaussianKernel_diagonal
    {X ι I α : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Finite I] [Fintype α]
    {e : ι → X} {r : ℝ} {k : ℕ} {S : α → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hr : 0 < r) (φ : (ι → ℤ) → X) (s : ∀ i, S i → CubicalCell (ι → ℤ) ι k)
    (hg : Function.Bijective fun σ : Sigma S ↦
      (⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ : CubicalCell X ι k))
    (l : List α) (hl : l.Perm Finset.univ.toList)
    (b : CubicalCell X ι k → ℝ) (hb : ∀ c, 0 < b c)
    (ξ : EuclideanSpace ℝ (CubicalCell X ι k)) :
    (l.map fun i ↦ Lp.twistedOp volume
      (fun v : EuclideanSpace ℝ (S i) ↦ Matrix.gaussianKernel
        (Matrix.diagonal fun σ ↦ b ⟨φ (s i σ).site, (s i σ).dirs⟩) 0 v.ofLp)
      (sliceElectric e I hr (linkExtension φ (s i)))
      (linkRead k (s i) fun c ↦ ξ ⟨φ c.site, c.dirs⟩)).prod =
      Lp.twistedOp volume (fun v : EuclideanSpace ℝ (CubicalCell X ι k) ↦
        Matrix.gaussianKernel (Matrix.diagonal b) 0 v.ofLp)
        (sliceElectric e I hr
          (WithLp.linearEquiv 2 ℝ (CubicalCell X ι k → ℝ)).toLinearMap) ξ := by
  classical
  let p := List.Nodup.getEquivOfForallMemList l
    (hl.nodup_iff.mpr (Finset.nodup_toList _)) (fun i ↦ hl.mem_iff.mpr (by simp))
  have hg' : Function.Bijective fun σ : Sigma (fun i ↦ S (p i)) ↦
      (⟨φ (s (p σ.1) σ.2).site, (s (p σ.1) σ.2).dirs⟩ : CubicalCell X ι k) :=
    hg.comp (Equiv.sigmaCongrLeft p).bijective
  have hp := ofFn_prod_twistedOp_linkExtension_gaussianKernel_diagonal (e := e) (I := I)
    hr φ (fun i ↦ s (p i)) hg' b hb ξ
  let H := Lp ℂ 2 (sliceMeasure e r k I)
  let F (i : α) : H →L[ℂ] H := Lp.twistedOp volume
    (fun v : EuclideanSpace ℝ (S i) ↦ Matrix.gaussianKernel
      (Matrix.diagonal fun σ ↦ b ⟨φ (s i σ).site, (s i σ).dirs⟩) 0 v.ofLp)
    (sliceElectric e I hr (linkExtension φ (s i)))
    (linkRead k (s i) fun c ↦ ξ ⟨φ c.site, c.dirs⟩)
  have he : List.ofFn (fun i ↦ F (p i)) = l.map F := by
    change List.ofFn (F ∘ l.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  exact (congrArg List.prod he).symm.trans hp

end AbelianGauge
