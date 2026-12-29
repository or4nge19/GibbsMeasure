/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSup

/-!
# Scaled supremum norms with power weights of a scale

T. Bałaban's scaled norms `|a|_{(-m)} = sup_i s(i)^m |a(i)|` (CMP 99 (1985), 389, Sect. 3;
CMP 102 (1985), 277, (43)) weight the values of a field by a power of a local scale `s`, and the
values of its derivative `∂ a` by a power of a second scale `s'` on the derivative cells:

  `‖a‖ = max (sup_i s(i)^m ‖a i‖) (sup_k s'(k)^{m'} ‖(∂ a) k‖)`.

`ScaledSupData.ofScale s hs m s' hs' m' ∂` is this instance of `ScaledSupData` (the weights are
functions of the index, not of a placement); `ScaledSup.norm_ofFun_ofScale_le_iff` is its printed
form. With `s' = 0` on an empty index type it is the weighted supremum norm `|a|_{(-m)}`.
Instances: the tower scales of `LatticeGauge.TruncatedResponseTower.scaledData` (the placement
scale `η L^{j(pos i)}`) and the region scales of YM3 (`LargeField.regionJetData`,
`LargeField.regionScaleData`: the local block side `𝖫(b)`, and on a difference the larger local
scale of its two bonds).

Intended home: `GibbsMeasure/Mathlib/Analysis/Normed/Module/ScaledSup.lean` (with `ScaledSupData`).
-/

@[expose] public section

variable {𝕜 ι κ V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

namespace ScaledSupData

/-- **The scaling data of power weights of a scale**: the weight `s(i)^m` on the values, for a
positive scale `s`, and `s'(k)^{m'}` on the values of the derivative `der`, for a nonnegative
scale `s'` (T. Bałaban's `max {|a|_{(-m)}, |∂ a|_{(-m')}}`). -/
noncomputable def ofScale (s : ι → ℝ) (hs : ∀ i, 0 < s i) (m : ℕ) (s' : κ → ℝ)
    (hs' : ∀ k, 0 ≤ s' k) (m' : ℕ) (der : (ι → V) →ₗ[𝕜] (κ → V)) : ScaledSupData 𝕜 ι κ V where
  weight i := s i ^ m
  weight_pos i := pow_pos (hs i) m
  derWeight k := s' k ^ m'
  derWeight_nonneg k := pow_nonneg (hs' k) m'
  der := der

@[simp]
theorem ofScale_weight (s : ι → ℝ) (hs : ∀ i, 0 < s i) (m : ℕ) (s' : κ → ℝ)
    (hs' : ∀ k, 0 ≤ s' k) (m' : ℕ) (der : (ι → V) →ₗ[𝕜] (κ → V)) (i : ι) :
    (ofScale s hs m s' hs' m' der).weight i = s i ^ m :=
  rfl

@[simp]
theorem ofScale_derWeight (s : ι → ℝ) (hs : ∀ i, 0 < s i) (m : ℕ) (s' : κ → ℝ)
    (hs' : ∀ k, 0 ≤ s' k) (m' : ℕ) (der : (ι → V) →ₗ[𝕜] (κ → V)) (k : κ) :
    (ofScale s hs m s' hs' m' der).derWeight k = s' k ^ m' :=
  rfl

@[simp]
theorem ofScale_der (s : ι → ℝ) (hs : ∀ i, 0 < s i) (m : ℕ) (s' : κ → ℝ)
    (hs' : ∀ k, 0 ≤ s' k) (m' : ℕ) (der : (ι → V) →ₗ[𝕜] (κ → V)) :
    (ofScale s hs m s' hs' m' der).der = der :=
  rfl

end ScaledSupData

namespace ScaledSup

variable [Fintype ι] [Fintype κ]

/-- **The scaled norm of power weights, printed form**: `‖a‖ ≤ C` iff `s(i)^m ‖a i‖ ≤ C` for
every `i` and `s'(k)^{m'} ‖(∂ a) k‖ ≤ C` for every `k`. -/
theorem norm_ofFun_ofScale_le_iff {s : ι → ℝ} {hs : ∀ i, 0 < s i} {m : ℕ} {s' : κ → ℝ}
    {hs' : ∀ k, 0 ≤ s' k} {m' : ℕ} {der : (ι → V) →ₗ[𝕜] (κ → V)} {a : ι → V} {C : ℝ}
    (hC : 0 ≤ C) :
    ‖ofFun (ScaledSupData.ofScale s hs m s' hs' m' der) a‖ ≤ C ↔
      (∀ i, s i ^ m * ‖a i‖ ≤ C) ∧ ∀ k, s' k ^ m' * ‖der a k‖ ≤ C :=
  norm_le_iff hC

/-- **The weighted supremum norm**: with no derivative cells (`κ` empty) the scaled norm of power
weights is `sup_i s(i)^m ‖a i‖`, i.e. `‖a‖ ≤ C` iff `s(i)^m ‖a i‖ ≤ C` for every `i`. -/
theorem norm_ofFun_ofScale_le_iff_of_isEmpty [IsEmpty κ] {s : ι → ℝ} {hs : ∀ i, 0 < s i} {m : ℕ}
    {s' : κ → ℝ} {hs' : ∀ k, 0 ≤ s' k} {m' : ℕ} {der : (ι → V) →ₗ[𝕜] (κ → V)} {a : ι → V}
    {C : ℝ} (hC : 0 ≤ C) :
    ‖ofFun (ScaledSupData.ofScale s hs m s' hs' m' der) a‖ ≤ C ↔ ∀ i, s i ^ m * ‖a i‖ ≤ C := by
  rw [norm_ofFun_ofScale_le_iff hC]
  exact and_iff_left fun k ↦ isEmptyElim k

end ScaledSup

end
