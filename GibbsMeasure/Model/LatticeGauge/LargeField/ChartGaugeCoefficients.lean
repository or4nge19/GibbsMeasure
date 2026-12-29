/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeBall
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.ProjectedSystemAnalytic

/-!
# Analytic coefficients of the Landau iteration

The multiplier acts on the complex source space. Its dependence on the
Hermitian site variable is real analytic, as is the divergence remainder.
-/

@[expose] public section

open Finset Complex ScaledSup

namespace LatticeGauge

variable {ι X A κ D : Type*} [Fintype ι] [Fintype X] [AddCommGroup X] [CStarAlgebra A]
  [Fintype κ] {𝔤 : Submodule ℝ A} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Analytic dependence of each component of the divergence. -/
theorem analyticAt_backgroundDivergence (e : ι → X) (W : LatticeLink X ι → unitary A)
    {Y : D → LatticeLink X ι → selfAdjoint A} {t : D} (hY : AnalyticAt ℝ Y t) (x : X) :
    AnalyticAt ℝ (fun d ↦ backgroundDivergence e W (Y d) x) t := by
  simp only [backgroundDivergence_apply]
  refine Finset.analyticAt_fun_sum _ fun μ _ ↦ ?_
  have h (l : LatticeLink X ι) : AnalyticAt ℝ (fun d ↦ (Y d l : A)) t := by
    have hc : AnalyticAt ℝ (fun y : LatticeLink X ι → selfAdjoint A ↦ coordL A l y) (Y t) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := LatticeLink X ι → selfAdjoint A)
        (F := A) (coordL A l) _
    exact hc.comp_of_eq hY rfl
  exact (((unitaryConj (W ⟨x - e μ, μ⟩)⁻¹).analyticAt _).comp (h _)).sub (h _)

variable [DecidableEq X]

local notation "J" => {q : X × κ // Prod.fst q ∈ (univ : Finset X)}

omit [AddCommGroup X] in
/-- The site synthesis in a self-adjoint basis preserves real analytic families. -/
theorem analyticAt_selfAdjoint_synthesis (b : Module.Basis κ ℝ 𝔤)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) {l : D → J → ℂ} {t : D} (hl : AnalyticAt ℝ l t) :
    AnalyticAt ℝ (fun d x ↦
      let v := b.equivFun.symm (fun i ↦ (l d ⟨(x, i), mem_univ x⟩).re)
      (⟨v, h𝔤 v.2⟩ : selfAdjoint A)) t := by
  let S := (Submodule.inclusion h𝔤).comp b.equivFun.symm.toLinearMap
  refine analyticAt_pi_iff.mpr fun x ↦ ?_
  have h : AnalyticAt ℝ (fun d i ↦ (l d ⟨(x, i), mem_univ x⟩).re) t :=
    analyticAt_pi_iff.mpr fun i ↦
      (reCLM.analyticAt _).comp (analyticAt_pi_iff.mp hl ⟨(x, i), mem_univ x⟩)
  exact (S.toContinuousLinearMap.analyticAt _).comp h

/-- Analyticity of one projected update in the ordinary coordinates of the
scaled spaces. The only inverse condition is on the source multiplier. -/
theorem analyticAt_linkChart_projected [FiniteDimensional ℂ A]
    (b : Module.Basis κ ℝ 𝔤) (p : κ → A →L[ℂ] ℂ)
    (e : ι → X) (W : LatticeLink X ι → unitary A)
    {I₁ I₂ I₃ : Type*} [Fintype I₁] [Fintype I₂] [Fintype I₃]
    {E : ScaledSupData ℂ I₁ I₂ ℂ} {Y : ScaledSupData ℂ J Empty ℂ}
    {Z : ScaledSupData ℂ I₃ Empty ℂ}
    (hw : ∀ (x : X) (hx : x ∈ (univ : Finset X)) (i j : κ),
      Y.weight ⟨(x, i), hx⟩ = Y.weight ⟨(x, j), hx⟩)
    (G : ScaledSup Y →L[ℂ] ScaledSup E) (H : ScaledSup Z →L[ℂ] ScaledSup E)
    (P : ScaledSup Y →L[ℂ] ScaledSup Y) (K : ScaledSup Z →L[ℂ] ScaledSup Y)
    (V : (X → selfAdjoint A) → ScaledSup Y →L[ℂ] ScaledSup Y)
    (hV : ∀ s u q, toFun (V s u) q = p q.1.2
      ((fderiv ℂ (fun h ↦ linkChart (-(s q.1.1 : A)) 0 (-((s q.1.1 : A) + h))) 0 -
        ContinuousLinearMap.id ℂ A) (∑ i, toFun u ⟨(q.1.1, i), q.2⟩ • (b i : A))))
    {s : D → X → selfAdjoint A} {A' : D → LatticeLink X ι → selfAdjoint A}
    {r : D → ScaledSup Z} {f : D → ScaledSup Y} {t : D}
    (hs : AnalyticAt ℝ s t) (ha : AnalyticAt ℝ A' t)
    (hr : AnalyticAt ℝ (fun d ↦ toFun (r d)) t) (hf : AnalyticAt ℝ (fun d ↦ toFun (f d)) t)
    (hu : IsUnit (1 + P ∘L V (s t) ∘L P)) :
    let a := fun d ↦ ofFun Y fun q ↦ p q.1.2 (backgroundDivergence e W (A' d) q.1.1 +
      fderiv ℂ (fun h ↦ linkChart (-(s d q.1.1 : A)) 0 (-((s d q.1.1 : A) + h))) 0
        (backgroundDivergence e W (gaugeDirection e W (s d)) q.1.1))
    AnalyticAt ℝ (fun d ↦ toFun (H (r d) + G (Ring.inverse (1 + P ∘L V (s d) ∘L P)
      (f d - P (K (r d) + V (s d) (K (r d)) + a d))))) t := by
  intro a
  let := NormedSpace.restrictScalars ℝ ℂ (ScaledSup E)
  let := NormedSpace.restrictScalars ℝ ℂ (ScaledSup Y)
  let := NormedSpace.restrictScalars ℝ ℂ (ScaledSup Z)
  let := IsScalarTower.restrictScalars ℝ ℂ (ScaledSup E)
  let := IsScalarTower.restrictScalars ℝ ℂ (ScaledSup Y)
  let := IsScalarTower.restrictScalars ℝ ℂ (ScaledSup Z)
  have hc (x) : AnalyticAt ℝ (fun d ↦ (s d x : A)) t := by
    have h : AnalyticAt ℝ (fun y : X → selfAdjoint A ↦ coordL A x y) (s t) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X → selfAdjoint A) (F := A)
        (coordL A x) _
    exact h.comp_of_eq hs rfl
  have ha' : AnalyticAt ℝ (fun d ↦ toFun (a d)) t := by
    refine analyticAt_pi_iff.mpr fun q ↦ ?_
    have hd := analyticAt_backgroundDivergence e W
      (((gaugeDirection e W).analyticAt _).comp hs) q.1.1
    have hg := (analyticAt_exp_I_conj_and_fderiv_linkChart (0 : A) _).2.restrictScalars.comp
      ((hc q.1.1).prod hd)
    exact (((p q.1.2).restrictScalars ℝ).analyticAt _).comp
      ((analyticAt_backgroundDivergence e W ha q.1.1).add hg)
  obtain ⟨M, hM, _⟩ := exists_scaledSup_colourMultiplier b p univ Y hw
  let T := fun (y : X → selfAdjoint A) x ↦
    fderiv ℂ (fun h ↦ linkChart (-(y x : A)) 0 (-((y x : A) + h))) 0 -
      ContinuousLinearMap.id ℂ A
  have hVM (y) : V y = M (T y) := by
    ext u
    apply (equiv Y).injective
    funext q
    rw [equiv_apply, equiv_apply, hV, hM]
  have hT : AnalyticAt ℝ (fun d ↦ T (s d)) t :=
    analyticAt_pi_iff.mpr fun x ↦
      ((analyticAt_fderiv_linkChart_zero _).restrictScalars.comp (hc x)).sub analyticAt_const
  have hv : AnalyticAt ℝ (fun d ↦ V (s d)) t := by
    simp only [hVM]
    exact ((M.toContinuousLinearMap.restrictScalars ℝ).analyticAt _).comp hT
  let hY := ((equiv Y).symm.toContinuousLinearMap.restrictScalars ℝ)
  let hZ := ((equiv Z).symm.toContinuousLinearMap.restrictScalars ℝ)
  have h := analyticAt_projected_fixedPointMap G H P K (r := r) (a := a) (f := f)
    ((hZ.analyticAt _).comp hr) ((hY.analyticAt _).comp ha') ((hY.analyticAt _).comp hf) hv hu
  exact (((equiv E).toContinuousLinearMap.restrictScalars ℝ).analyticAt _).comp h

end LatticeGauge
