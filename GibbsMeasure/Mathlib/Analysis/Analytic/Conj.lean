/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Conjugating a holomorphic function of several variables

For `f` analytic at `star x` on `ι → ℂ`, the function `z ↦ conj (f (star z))` is analytic at `x`
(`AnalyticAt.conj_comp_star`): its power series has the conjugate coefficients
(`ContinuousMultilinearMap.conjStar`, `FormalMultilinearSeries.conjStar`), with the same norms.
This is the several-variable form of `DifferentiableAt.conj_conj`.
-/

@[expose] public section

open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

theorem Pi.norm_star_complex (v : ι → ℂ) : ‖star v‖ = ‖v‖ := by
  simp only [Pi.norm_def, Pi.star_apply, nnnorm_star]

namespace ContinuousMultilinearMap

variable {n : ℕ}

/-- The conjugate of a multilinear map: `v ↦ conj (L (star ∘ v))`. -/
noncomputable def conjStar (L : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ ι → ℂ) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ ι → ℂ) ℂ where
  toFun v := conj (L fun i ↦ star (v i))
  map_update_add' v i x y := by
    have h : ∀ w : ι → ℂ, (fun j ↦ star (Function.update v i w j)) =
        Function.update (fun j ↦ star (v j)) i (star w) := fun w ↦ by
      funext j
      exact Function.apply_update (fun _ ↦ star) v i w j
    simp only [h, star_add, L.map_update_add, map_add]
  map_update_smul' v i c x := by
    have h : ∀ w : ι → ℂ, (fun j ↦ star (Function.update v i w j)) =
        Function.update (fun j ↦ star (v j)) i (star w) := fun w ↦ by
      funext j
      exact Function.apply_update (fun _ ↦ star) v i w j
    simp only [h, star_smul, L.map_update_smul, smul_eq_mul, map_mul, Complex.star_def,
      Complex.conj_conj, RingHom.id_apply]
  cont := Complex.continuous_conj.comp
    (L.cont.comp (continuous_pi fun i ↦ continuous_star.comp (continuous_apply i)))

omit [Fintype ι] in
@[simp]
theorem conjStar_apply (L : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ ι → ℂ) ℂ)
    (v : Fin n → ι → ℂ) : L.conjStar v = conj (L fun i ↦ star (v i)) :=
  rfl

theorem norm_conjStar_le (L : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ ι → ℂ) ℂ) :
    ‖L.conjStar‖ ≤ ‖L‖ :=
  L.conjStar.opNorm_le_bound (norm_nonneg L) fun v ↦ by
    rw [conjStar_apply, Complex.norm_conj]
    refine (L.le_opNorm _).trans_eq ?_
    simp only [Pi.norm_star_complex]

end ContinuousMultilinearMap

namespace FormalMultilinearSeries

/-- The series with the conjugate coefficients. -/
noncomputable def conjStar (p : FormalMultilinearSeries ℂ (ι → ℂ) ℂ) :
    FormalMultilinearSeries ℂ (ι → ℂ) ℂ :=
  fun n ↦ (p n).conjStar

theorem radius_le_radius_conjStar (p : FormalMultilinearSeries ℂ (ι → ℂ) ℂ) :
    p.radius ≤ p.conjStar.radius :=
  radius_le_of_le fun n ↦ (p n).norm_conjStar_le

end FormalMultilinearSeries

/-- The power series of `z ↦ conj (f (star z))` at `x` has the conjugate coefficients of the power
series of `f` at `star x`. -/
theorem HasFPowerSeriesOnBall.conj_comp_star {f : (ι → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (ι → ℂ) ℂ} {x : ι → ℂ} {r : ENNReal}
    (hf : HasFPowerSeriesOnBall f p (star x) r) :
    HasFPowerSeriesOnBall (fun z ↦ conj (f (star z))) p.conjStar x r where
  r_le := hf.r_le.trans p.radius_le_radius_conjStar
  r_pos := hf.r_pos
  hasSum {y} hy := by
    have hy' : star y ∈ Metric.eball (0 : ι → ℂ) r := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Pi.norm_star_complex, ← dist_zero_right,
        ← edist_dist]
      exact hy
    have h := hf.hasSum hy'
    rw [← star_add] at h
    exact (Complex.hasSum_conj' (f := fun n ↦ p n fun _ ↦ star y)).2 h

/-- **`z ↦ conj (f (star z))` is analytic at `x` when `f` is analytic at `star x`.** -/
theorem AnalyticAt.conj_comp_star {f : (ι → ℂ) → ℂ} {x : ι → ℂ} (hf : AnalyticAt ℂ f (star x)) :
    AnalyticAt ℂ (fun z ↦ conj (f (star z))) x := by
  obtain ⟨p, r, hp⟩ := hf
  exact ⟨p.conjStar, r, hp.conj_comp_star⟩

/-- **`z ↦ conj (f (star z))` is analytic on a conjugation-invariant set where `f` is.** -/
theorem AnalyticOnNhd.conj_comp_star {f : (ι → ℂ) → ℂ} {s : Set (ι → ℂ)}
    (hf : AnalyticOnNhd ℂ f s) (hs : ∀ z ∈ s, star z ∈ s) :
    AnalyticOnNhd ℂ (fun z ↦ conj (f (star z))) s := fun x hx ↦
  (hf (star x) (hs x hx)).conj_comp_star

end
