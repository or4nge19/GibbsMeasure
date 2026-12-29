/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.Dual

/-!
# The explicit inverse of a saddle-point operator in normed spaces

Let `Q : E → F` have a bounded right inverse `R` (`Q R = 1`), let `ι : V → E` be the inclusion of
`V = ker Q`, let `K : E → E*` be bounded and suppose `T = ι′ K ι : V → V*`, `T v = (K v) ∘ ι`, has
a two-sided inverse `T⁻¹`. The saddle operator `𝓑 (x, μ) = (K x - μ ∘ Q, Q x)` is then
invertible, with the explicit inverse (research note RS18 r5 §20.1, (R5.24))
`v = T⁻¹ ((a - K R b) ∘ ι)`, `x = R b + ι v`, `μ = (K x - a) ∘ R`.

* `saddleSol`, `saddleMul`: the explicit `x` and `μ`;
* `saddle_eq`: `K x - μ ∘ Q = a` and `Q x = b` for them;
* `saddle_unique`: `K x - μ ∘ Q = 0`, `Q x = 0` force `x = 0`, `μ = 0`;
* `norm_saddleSol_le`, `norm_saddleMul_le` (R5.25): with `‖R‖ ≤ r`, `‖K‖ ≤ k`, `‖T⁻¹‖ ≤ t`,
  `‖x‖ ≤ (t + r (1 + t k)) max ‖a‖ ‖b‖` and `‖μ‖ ≤ r (k (t + r (1 + t k)) + 1) max ‖a‖ ‖b‖`;
  `norm_saddleSol_zero_le`: the pure constraint response `‖x‖ ≤ r (1 + t k) ‖b‖`.

Primes are bilinear transposes (`μ ↦ μ ∘ Q`), not conjugate adjoints, so the statement holds over
`ℝ` and `ℂ` alike. The matrix version with the saddle form `E + Cᵀ C` is `Matrix.saddle_iff`.
-/

@[expose] public section

open ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace ContinuousLinearMap

variable (K : E →L[𝕜] StrongDual 𝕜 E) (Q : E →L[𝕜] F) (R : F →L[𝕜] E)
  (Tinv : StrongDual 𝕜 (LinearMap.ker (Q : E →ₗ[𝕜] F)) →L[𝕜] LinearMap.ker (Q : E →ₗ[𝕜] F))

/-- **The primal part of the saddle inverse** (R5.24): `x = R b + ι T⁻¹ ((a - K R b) ∘ ι)`. -/
noncomputable def saddleSol (a : StrongDual 𝕜 E) (b : F) : E :=
  R b + (Tinv ((a - K (R b)).comp (LinearMap.ker (Q : E →ₗ[𝕜] F)).subtypeL) : E)

/-- **The multiplier part of the saddle inverse** (R5.24): `μ = (K x - a) ∘ R`. -/
noncomputable def saddleMul (a : StrongDual 𝕜 E) (b : F) : StrongDual 𝕜 F :=
  (K (saddleSol K Q R Tinv a b) - a).comp R

variable {K Q R Tinv}

/-- **The saddle inverse solves the saddle system** (R5.24): `K x - μ ∘ Q = a` and `Q x = b`,
when `Q R = 1` and `T⁻¹` is a right inverse of `T v = (K v) ∘ ι`. -/
theorem saddle_eq (hQR : ∀ b, Q (R b) = b)
    (hT : ∀ f, (K (Tinv f : E)).comp (LinearMap.ker (Q : E →ₗ[𝕜] F)).subtypeL = f)
    (a : StrongDual 𝕜 E) (b : F) :
    K (saddleSol K Q R Tinv a b) - (saddleMul K Q R Tinv a b).comp Q = a ∧
      Q (saddleSol K Q R Tinv a b) = b := by
  set v := Tinv ((a - K (R b)).comp (LinearMap.ker (Q : E →ₗ[𝕜] F)).subtypeL)
  have hv : Q (v : E) = 0 := v.2
  have hx : Q (saddleSol K Q R Tinv a b) = b := by
    simp only [saddleSol, map_add, hQR, hv, add_zero, v]
  refine ⟨?_, hx⟩
  set f := K (saddleSol K Q R Tinv a b) - a
  have hf : ∀ y : E, Q y = 0 → f y = 0 := fun y hy ↦ by
    have h := congrArg (fun g : StrongDual 𝕜 (LinearMap.ker (Q : E →ₗ[𝕜] F)) ↦ g ⟨y, hy⟩) (hT
      ((a - K (R b)).comp (LinearMap.ker (Q : E →ₗ[𝕜] F)).subtypeL))
    simp only [coe_comp, Function.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      sub_apply] at h
    simp only [f, saddleSol, map_add, add_apply, sub_apply]
    linear_combination h
  have hfR : (f.comp R).comp Q = f := by
    ext y
    have h := hf (y - R (Q y)) (by simp [hQR])
    simp only [map_sub] at h
    simp only [coe_comp, Function.comp_apply]
    linear_combination -h
  change K (saddleSol K Q R Tinv a b) - (f.comp R).comp Q = a
  rw [hfR]
  simp [f]

/-- **Uniqueness for the saddle system**: if `T⁻¹` is a left inverse of `T`, then
`K x - μ ∘ Q = 0` and `Q x = 0` force `x = 0` and `μ = 0`, when `Q R = 1`. -/
theorem saddle_unique (hQR : ∀ b, Q (R b) = b)
    (hT : ∀ v : LinearMap.ker (Q : E →ₗ[𝕜] F),
      Tinv ((K (v : E)).comp (LinearMap.ker (Q : E →ₗ[𝕜] F)).subtypeL) = v)
    {x : E} {μ : StrongDual 𝕜 F} (h₁ : K x - μ.comp Q = 0) (h₂ : Q x = 0) :
    x = 0 ∧ μ = 0 := by
  have hKx : (K x).comp (LinearMap.ker (Q : E →ₗ[𝕜] F)).subtypeL = 0 := by
    ext ⟨y, hy⟩
    have := congrArg (fun g : StrongDual 𝕜 E ↦ g y) h₁
    simp only [sub_apply, coe_comp, Function.comp_apply, zero_apply] at this
    simp only [coe_comp, Function.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      zero_apply]
    have hy' : Q y = 0 := by simpa using hy
    rw [hy', map_zero, sub_zero] at this
    exact this
  have hx : x = 0 := by
    have := hT ⟨x, h₂⟩
    rw [hKx, map_zero] at this
    exact (congrArg Subtype.val this).symm
  refine ⟨hx, ?_⟩
  rw [hx, map_zero, zero_sub, neg_eq_zero] at h₁
  ext b
  have := congrArg (fun g : StrongDual 𝕜 E ↦ g (R b)) h₁
  simpa [hQR] using this

section Bounds

variable {r k t : ℝ} (hR : ‖R‖ ≤ r) (hK : ‖K‖ ≤ k) (hTi : ‖Tinv‖ ≤ t)
include hR hK hTi

theorem norm_saddleSol_le_add (a : StrongDual 𝕜 E) (b : F) :
    ‖saddleSol K Q R Tinv a b‖ ≤ r * ‖b‖ + t * (‖a‖ + k * (r * ‖b‖)) := by
  have hk : 0 ≤ k := (opNorm_nonneg _).trans hK
  have ht : 0 ≤ t := (opNorm_nonneg _).trans hTi
  have hRb : ‖R b‖ ≤ r * ‖b‖ := (R.le_opNorm b).trans (by gcongr)
  have hKRb : ‖K (R b)‖ ≤ k * (r * ‖b‖) := (K.le_opNorm _).trans (by gcongr)
  have hf : ‖(a - K (R b)).comp (LinearMap.ker (Q : E →ₗ[𝕜] F)).subtypeL‖ ≤
      ‖a‖ + k * (r * ‖b‖) := by
    refine (opNorm_comp_le _ _).trans ?_
    calc ‖a - K (R b)‖ * ‖(LinearMap.ker (Q : E →ₗ[𝕜] F)).subtypeL‖ ≤ ‖a - K (R b)‖ * 1 := by
          gcongr
          exact Submodule.norm_subtypeL_le _
      _ ≤ ‖a‖ + k * (r * ‖b‖) := by
          rw [mul_one]
          exact (norm_sub_le _ _).trans (by gcongr)
  have hv := (Tinv.le_opNorm ((a - K (R b)).comp (LinearMap.ker (Q : E →ₗ[𝕜] F)).subtypeL)).trans
    (mul_le_mul hTi hf (norm_nonneg _) ht)
  calc ‖saddleSol K Q R Tinv a b‖ ≤ ‖R b‖ +
        ‖Tinv ((a - K (R b)).comp (LinearMap.ker (Q : E →ₗ[𝕜] F)).subtypeL)‖ :=
        norm_add_le _ _
    _ ≤ r * ‖b‖ + t * (‖a‖ + k * (r * ‖b‖)) := add_le_add hRb hv

/-- **The bound on the primal part** (R5.25): `‖x‖ ≤ (t + r (1 + t k)) max ‖a‖ ‖b‖`. -/
theorem norm_saddleSol_le (a : StrongDual 𝕜 E) (b : F) :
    ‖saddleSol K Q R Tinv a b‖ ≤ (t + r * (1 + t * k)) * max ‖a‖ ‖b‖ := by
  have hr : 0 ≤ r := (opNorm_nonneg _).trans hR
  have hk : 0 ≤ k := (opNorm_nonneg _).trans hK
  have ht : 0 ≤ t := (opNorm_nonneg _).trans hTi
  have ha : ‖a‖ ≤ max ‖a‖ ‖b‖ := le_max_left _ _
  have hb : ‖b‖ ≤ max ‖a‖ ‖b‖ := le_max_right _ _
  refine (norm_saddleSol_le_add hR hK hTi a b).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hb hr, mul_le_mul_of_nonneg_left ha ht,
    mul_le_mul_of_nonneg_left hb (mul_nonneg (mul_nonneg ht hk) hr)]

/-- **The pure constraint response** (R5.25): for `a = 0`, `‖x‖ ≤ r (1 + t k) ‖b‖`. -/
theorem norm_saddleSol_zero_le (b : F) :
    ‖saddleSol K Q R Tinv 0 b‖ ≤ r * (1 + t * k) * ‖b‖ := by
  have h := norm_saddleSol_le_add hR hK hTi 0 b
  rw [norm_zero] at h
  linarith

/-- **The bound on the multiplier** (R5.25):
`‖μ‖ ≤ r (k (t + r (1 + t k)) + 1) max ‖a‖ ‖b‖`. -/
theorem norm_saddleMul_le (a : StrongDual 𝕜 E) (b : F) :
    ‖saddleMul K Q R Tinv a b‖ ≤ r * (k * (t + r * (1 + t * k)) + 1) * max ‖a‖ ‖b‖ := by
  have hr : 0 ≤ r := (opNorm_nonneg _).trans hR
  have hk : 0 ≤ k := (opNorm_nonneg _).trans hK
  have hx := norm_saddleSol_le hR hK hTi a b
  have ha : ‖a‖ ≤ max ‖a‖ ‖b‖ := le_max_left _ _
  have hKx : ‖K (saddleSol K Q R Tinv a b)‖ ≤ k * ((t + r * (1 + t * k)) * max ‖a‖ ‖b‖) :=
    (K.le_opNorm _).trans (mul_le_mul hK hx (norm_nonneg _) hk)
  calc ‖saddleMul K Q R Tinv a b‖ ≤ ‖K (saddleSol K Q R Tinv a b) - a‖ * ‖R‖ :=
        opNorm_comp_le _ _
    _ ≤ (k * ((t + r * (1 + t * k)) * max ‖a‖ ‖b‖) + max ‖a‖ ‖b‖) * r := by
        have h := (norm_sub_le _ _).trans (add_le_add hKx ha)
        exact mul_le_mul h hR (opNorm_nonneg _) ((norm_nonneg _).trans h)
    _ = r * (k * (t + r * (1 + t * k)) + 1) * max ‖a‖ ‖b‖ := by ring

end Bounds

end ContinuousLinearMap
