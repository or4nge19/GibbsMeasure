/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerFluctuation
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryTrace

/-!
# The scalar component of the relative gauge step

A gauge whose determinant agrees at the two ends of a bond preserves
the trace of its logarithm locally. In particular a special unitary
gauge preserves the traceless colour condition in the same chart.
The background cancels before the logarithm is taken.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {X ι n : Type*} [AddCommGroup X] [Fintype n] [DecidableEq n]

local notation "A" => Matrix n n ℂ

/-- Two link logarithms in the same trace branch have equal traces under
an endpoint gauge transformation with equal determinants. -/
theorem trace_eq_of_twistField_eq_gaugeTransform
    (e : ι → X) (W : LatticeLink X ι → unitary A) (u : X → unitary A)
    (Y Z : LatticeLink X ι → selfAdjoint A) (l : LatticeLink X ι)
    (hu : (u l.site : A).det = (u (l.target e) : A).det)
    (he : twistField W Z l =
      gaugeTransform LatticeLink.site (LatticeLink.target e) u (twistField W Y) l)
    (hs : Fintype.card n * ‖(Z l : A) - (Y l : A)‖ < 2 * Real.pi) :
    (Z l : A).trace = (Y l : A).trace := by
  let E := fun y : selfAdjoint A ↦ selfAdjoint.expUnitary y
  have he' : E (Z l) * W l * u (l.target e) = u l.site * (E (Y l) * W l) := by
    change twistField W Z l * _ = _
    rw [he]
    exact inv_mul_cancel_right _ _
  have h := congrArg (fun v : unitary A ↦ (v : A).det) he'
  change ((E (Z l) : A) * (W l : A) * (u (l.target e) : A)).det =
    ((u l.site : A) * ((E (Y l) : A) * (W l : A))).det at h
  simp only [det_mul, hu] at h
  rw [mul_comm (u (l.target e) : A).det] at h
  have hh : (E (Z l) : A).det = (E (Y l) : A).det :=
    (Matrix.UnitaryGroup.det_isUnit (W l)).mul_right_cancel
      ((Matrix.UnitaryGroup.det_isUnit (u (l.target e))).mul_right_cancel h)
  unfold E at hh
  rw [selfAdjoint.expUnitary_coe, selfAdjoint.expUnitary_coe, det_exp, det_exp] at hh
  apply sub_eq_zero.mp
  rw [← trace_sub]
  apply trace_eq_zero_of_det_exp_eq_one _ hs
  rw [smul_sub, det_exp, trace_sub, ← Complex.exp_eq_exp_ℂ, Complex.exp_sub]
  rw [← Complex.exp_eq_exp_ℂ] at hh
  rw [hh, div_self (Complex.exp_ne_zero _)]

/-- The traceless colour class is preserved in both directions. The site
potential can be supported on a proper domain, with no bound on its size. -/
theorem mem_iff_of_twistField_eq_gaugeTransform
    {𝔤 : Submodule ℝ A} (htr : 𝔤 ≤ tracelessSelfAdjoint n)
    (hge : tracelessSelfAdjoint n ≤ 𝔤) (e : ι → X) (W : LatticeLink X ι → unitary A)
    (g : X → selfAdjoint A) (hg : ∀ x, (g x : A) ∈ 𝔤)
    (Y Z : LatticeLink X ι → selfAdjoint A)
    (he : twistField W Z = gaugeTransform LatticeLink.site (LatticeLink.target e)
      (fun x ↦ selfAdjoint.expUnitary (-g x)) (twistField W Y))
    (hs : ∀ l, Fintype.card n * ‖(Z l : A) - (Y l : A)‖ < 2 * Real.pi) :
    (∀ l, (Z l : A) ∈ 𝔤) ↔ ∀ l, (Y l : A) ∈ 𝔤 := by
  let u := fun x ↦ selfAdjoint.expUnitary (-g x)
  have hu (x) : (u x : A).det = 1 := by
    refine (mem_specialUnitaryGroup_iff.mp ?_).2
    change (selfAdjoint.expUnitary (-g x) : A) ∈ specialUnitaryGroup n ℂ
    rw [selfAdjoint.expUnitary_coe]
    exact exp_I_smul_mem_specialUnitaryGroup (-g x).2 (htr (𝔤.neg_mem (hg x))).2
  have ht (l) := trace_eq_of_twistField_eq_gaugeTransform e W u Y Z l
    ((hu _).trans (hu _).symm) (congrFun he l) (hs l)
  exact ⟨fun h l ↦ hge ⟨(Y l).2, (ht l).symm.trans (htr (h l)).2⟩,
    fun h l ↦ hge ⟨(Z l).2, (ht l).trans (htr (h l)).2⟩⟩

end LatticeGauge
