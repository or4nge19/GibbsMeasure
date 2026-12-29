/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.Schwarz
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Schwarz improvement of a Lipschitz bound at a critical point

For a holomorphic map with derivative zero at the origin, a Lipschitz bound on a balanced
neighbourhood improves by the ratio of radii on a smaller neighbourhood. The source is a
topological vector space and amplitude is any complex homogeneous function; no replacement
norm or carrier is needed.
-/

@[expose] public section

open Metric Set

namespace Complex

/-- A holomorphic map whose derivative vanishes at zero gains the factor `r / R` in its
Lipschitz bound between points of amplitude at most `r`. Amplitudes are measured by any
complex homogeneous function `a` on the original topological vector space. -/
theorem norm_sub_le_mul_div_of_fderiv_eq_zero {E F : Type*} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] [ContinuousSMul ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} (a : E → ℝ)
    (ha : ∀ (t : ℂ) x, a (t • x) = ‖t‖ * a x) {R r K : ℝ} (hr : 0 < r) (hrR : r < R)
    (hK : 0 ≤ K) (hU : IsOpen {x | a x < R}) (hf : DifferentiableOn ℂ f {x | a x < R})
    (h0 : fderiv ℂ f 0 = 0)
    (hLip : ∀ x y, a x < R → a y < R → ‖f x - f y‖ ≤ K * a (x - y))
    {x y : E} (hx : a x ≤ r) (hy : a y ≤ r) :
    ‖f x - f y‖ ≤ K * (r / R) * a (x - y) := by
  have hR : 0 < R := hr.trans hrR
  have ha0 : a 0 = 0 := by simpa using ha 0 (0 : E)
  rcases hK.eq_or_lt with hzero | hpos
  · simpa only [← hzero, zero_mul] using hLip x y (hx.trans_lt hrR) (hy.trans_lt hrR)
  have hδ : 0 ≤ a (x - y) := by
    by_contra! hneg
    have hn := hLip x y (hx.trans_lt hrR) (hy.trans_lt hrR)
    exact (norm_nonneg _).not_gt (hn.trans_lt (mul_neg_of_pos_of_neg hpos hneg))
  let S := R / r
  have hS : 1 < S := (one_lt_div hr).2 hrR
  have hparam (v : E) (hv : a v ≤ r) {z : ℂ} (hz : z ∈ ball (0 : ℂ) S) : a (z • v) < R := by
    calc a (z • v) = ‖z‖ * a v := ha z v
      _ ≤ ‖z‖ * r := mul_le_mul_of_nonneg_left hv (norm_nonneg z)
      _ < S * r := mul_lt_mul_of_pos_right (mem_ball_zero_iff.1 hz) hr
      _ = R := div_mul_cancel₀ R hr.ne'
  let g := fun z : ℂ ↦ f (z • x) - f (z • y)
  have hg : DifferentiableOn ℂ g (ball 0 S) := by
    intro z hz
    have hd (v : E) (hv : a v ≤ r) : DifferentiableAt ℂ (fun t : ℂ ↦ f (t • v)) z := by
      let L := ContinuousLinearMap.toSpanSingleton ℂ v
      have hp : HasFDerivAt f (fderiv ℂ f (z • v)) (L z) :=
        (hf.differentiableAt (hU.mem_nhds (hparam v hv hz))).hasFDerivAt
      have hl := HasFDerivAt.comp_continuousLinearMap_tvs L z hp
      simpa only [L, Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using
        hl.differentiableAt
    exact ((hd x hx).fun_sub (hd y hy)).differentiableWithinAt
  have hg0 : g 0 = 0 := by simp [g]
  have hgd : HasDerivAt g 0 0 := by
    have hd0 : HasFDerivAt f (0 : E →L[ℂ] F) 0 := by
      rw [← h0]
      exact (hf.differentiableAt (hU.mem_nhds (by change a 0 < R; rwa [ha0]))).hasFDerivAt
    have hd (v : E) : HasDerivAt (fun t : ℂ ↦ f (t • v)) 0 0 := by
      simpa only [_root_.zero_apply] using hd0.hasDerivAt_comp_smul v
    simpa using (hd x).fun_sub (hd y)
  have hm : MapsTo g (ball 0 S) (closedBall (g 0) (K * S * a (x - y))) := by
    intro z hz
    rw [mem_closedBall, hg0, dist_zero_right]
    calc ‖g z‖ ≤ K * a (z • x - z • y) :=
          hLip _ _ (hparam x hx hz) (hparam y hy hz)
      _ = K * ‖z‖ * a (x - y) := by rw [← smul_sub, ha]; ring
      _ ≤ K * S * a (x - y) := by gcongr; exact (mem_ball_zero_iff.1 hz).le
  have hs := dist_le_mul_div_sq_of_mapsTo_ball_of_deriv_eq_zero hg hm hgd.deriv
    (show (1 : ℂ) ∈ ball 0 S by simpa using hS)
  rw [hg0, dist_zero_right, dist_zero_right] at hs
  simp only [g, one_smul, norm_one] at hs
  refine hs.trans_eq ?_
  dsimp [S]
  field_simp [hR.ne', hr.ne']

end Complex
