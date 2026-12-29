/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Conjugating a holomorphic function through a conjugate-linear isometry

For a conjugate-linear isometry `σ : E →ₗᵢ⋆[ℂ] F` and `f : F → ℂ` analytic at `σ x`, the function
`z ↦ conj (f (σ z))` is analytic at `x` (`AnalyticAt.conj_comp_linearIsometry`,
`AnalyticAt.conj_comp_of_norm_map`): its power series
has the coefficients `v ↦ conj (p_n (σ ∘ v))` (`ContinuousMultilinearMap.conjComp`), with norms at
most those of `p_n`. The two conjugations cancel. For `σ = star` on `ι → ℂ` this is
`AnalyticAt.conj_comp_star`; the general form covers the involution `(B, K) ↦ (B^⋆, K^⋆)` of the
Lie-algebra coordinates of pairs (research note RS12 `notes_schwarz.md` Lemma 4.1).
-/

@[expose] public section

open scoped ComplexConjugate

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

namespace ContinuousMultilinearMap

variable {n : ℕ}

/-- **The conjugate of a multilinear map through a conjugate-linear isometry**:
`v ↦ conj (L (σ ∘ v))`. -/
noncomputable def conjComp (σ : E →ₗᵢ⋆[ℂ] F)
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ F) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ E) ℂ where
  toFun v := conj (L fun i ↦ σ (v i))
  map_update_add' v i x y := by
    have h : ∀ w : E, (fun j ↦ σ (Function.update v i w j)) =
        Function.update (fun j ↦ σ (v j)) i (σ w) := fun w ↦ by
      funext j
      exact Function.apply_update (fun _ ↦ σ) v i w j
    simp only [h, map_add, L.map_update_add]
  map_update_smul' v i c x := by
    have h : ∀ w : E, (fun j ↦ σ (Function.update v i w j)) =
        Function.update (fun j ↦ σ (v j)) i (σ w) := fun w ↦ by
      funext j
      exact Function.apply_update (fun _ ↦ σ) v i w j
    simp only [h, LinearIsometry.map_smulₛₗ, L.map_update_smul, smul_eq_mul, map_mul,
      Complex.conj_conj, RingHom.id_apply]
  cont := Complex.continuous_conj.comp
    (L.cont.comp (continuous_pi fun i ↦ σ.continuous.comp (continuous_apply i)))

@[simp]
theorem conjComp_apply (σ : E →ₗᵢ⋆[ℂ] F) (L : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ F) ℂ)
    (v : Fin n → E) : L.conjComp σ v = conj (L fun i ↦ σ (v i)) :=
  rfl

theorem norm_conjComp_le (σ : E →ₗᵢ⋆[ℂ] F)
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ F) ℂ) : ‖L.conjComp σ‖ ≤ ‖L‖ :=
  (L.conjComp σ).opNorm_le_bound (norm_nonneg L) fun v ↦ by
    rw [conjComp_apply, Complex.norm_conj]
    refine (L.le_opNorm _).trans_eq ?_
    simp only [LinearIsometry.norm_map]

end ContinuousMultilinearMap

namespace FormalMultilinearSeries

/-- The series with the coefficients `v ↦ conj (p_n (σ ∘ v))`. -/
noncomputable def conjComp (σ : E →ₗᵢ⋆[ℂ] F) (p : FormalMultilinearSeries ℂ F ℂ) :
    FormalMultilinearSeries ℂ E ℂ :=
  fun n ↦ (p n).conjComp σ

theorem radius_le_radius_conjComp (σ : E →ₗᵢ⋆[ℂ] F) (p : FormalMultilinearSeries ℂ F ℂ) :
    p.radius ≤ (p.conjComp σ).radius :=
  radius_le_of_le fun n ↦ (p n).norm_conjComp_le σ

end FormalMultilinearSeries

/-- The power series of `z ↦ conj (f (σ z))` at `x` has the conjugated coefficients of the power
series of `f` at `σ x`. -/
theorem HasFPowerSeriesOnBall.conj_comp_linearIsometry {f : F → ℂ}
    {p : FormalMultilinearSeries ℂ F ℂ} (σ : E →ₗᵢ⋆[ℂ] F) {x : E} {r : ENNReal}
    (hf : HasFPowerSeriesOnBall f p (σ x) r) :
    HasFPowerSeriesOnBall (fun z ↦ conj (f (σ z))) (p.conjComp σ) x r where
  r_le := hf.r_le.trans (p.radius_le_radius_conjComp σ)
  r_pos := hf.r_pos
  hasSum {y} hy := by
    have hy' : σ y ∈ Metric.eball (0 : F) r := by
      rw [Metric.mem_eball, edist_zero_right, LinearIsometry.enorm_map, ← edist_zero_right]
      exact hy
    have h := hf.hasSum hy'
    rw [← map_add] at h
    exact (Complex.hasSum_conj' (f := fun n ↦ p n fun _ ↦ σ y)).2 h

/-- **`z ↦ conj (f (σ z))` is analytic at `x` when `f` is analytic at `σ x`**, for a
conjugate-linear isometry `σ`. -/
theorem AnalyticAt.conj_comp_linearIsometry {f : F → ℂ} (σ : E →ₗᵢ⋆[ℂ] F) {x : E}
    (hf : AnalyticAt ℂ f (σ x)) : AnalyticAt ℂ (fun z ↦ conj (f (σ z))) x := by
  obtain ⟨p, r, hp⟩ := hf
  exact ⟨p.conjComp σ, r, hp.conj_comp_linearIsometry σ⟩

/-- **`z ↦ conj (f (σ z))` is analytic at `x` when `f` is analytic at `σ x`**, for an additive,
conjugate-homogeneous, norm-preserving map `σ` (the form of `AnalyticAt.conj_comp_linearIsometry`
which takes the norms at the call site). -/
theorem AnalyticAt.conj_comp_of_norm_map {f : F → ℂ} {σ : E → F}
    (hadd : ∀ x y, σ (x + y) = σ x + σ y) (hsmul : ∀ (c : ℂ) x, σ (c • x) = conj c • σ x)
    (hnorm : ∀ x, ‖σ x‖ = ‖x‖) {x : E} (hf : AnalyticAt ℂ f (σ x)) :
    AnalyticAt ℂ (fun z ↦ conj (f (σ z))) x :=
  AnalyticAt.conj_comp_linearIsometry
    { toFun := σ, map_add' := hadd, map_smul' := hsmul, norm_map' := hnorm } hf

end
