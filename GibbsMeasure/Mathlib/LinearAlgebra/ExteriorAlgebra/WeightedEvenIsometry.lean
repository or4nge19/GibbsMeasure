/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ExtendByZero
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianFieldIntegralMap

/-!
# Signed injections of the generators are isometries of the weighted Grassmann algebras

A signed injection of the generators `e_i ↦ c_i e_{g i}` (`g` injective, `‖c_i‖ = 1`), the linear
map `Function.ExtendByZero.linearMap ℂ g ∘ₗ LinearMap.mulLeft ℂ c`, keeps the weighted coefficient
norm `∑ₛ ‖xₛ‖ ∏_{i ∈ s} w i` when every image generator has the weight of its source,
`w' (g i) = w i`: it does not increase it (`weightedCoeffNorm_map_le`), and neither does its left
inverse `y ↦ c⁻¹ · (y ∘ g)`.

* `ExteriorAlgebra.weightedCoeffNorm_map_extendByZero_comp_mulLeft`: the norm identity;
* `ExteriorAlgebra.WeightedEven.exists_algHom_val_eq_map_norm_eq`: the induced algebra map of the
  weighted even algebras, with `‖T x‖ = ‖x‖`.

A linear map of the external generators carries field Gaussian integrals along
(`ExteriorAlgebra.WeightedEven.val_fieldGaussianIntegral_eq_map_of_pair_eq`, with a transport of
the field points and of the modes, in
`GibbsMeasure/Mathlib/LinearAlgebra/ExteriorAlgebra/GaussianFieldIntegralInjection.lean`).

Searched (pin `d13f23b7` and this library): Mathlib has no norm on the exterior algebra; this
library has the bound `weightedCoeffNorm_map_extendByZero_le` and the continuous algebra map
`exists_continuousAlgHom_val_eq_map`, without the norm identity.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory

namespace ExteriorAlgebra

section Isometry

variable {I J : Type*} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J] {g : I → J}

/-- **A signed injection of the generators preserves the weighted coefficient norm**: for `g`
injective, `‖c i‖ = 1` and weights `w' ≥ 0` with `w' (g i) = w i`, the substitution
`e_i ↦ c_i e_{g i}` keeps `∑ₛ ‖xₛ‖ ∏_{i ∈ s} w i`. -/
theorem weightedCoeffNorm_map_extendByZero_comp_mulLeft (hg : Function.Injective g)
    {c : I → ℂ} (hc : ∀ i, ‖c i‖ = 1) {w : I → ℝ} {w' : J → ℝ} (hw' : 0 ≤ w')
    (hww : ∀ i, w' (g i) = w i) (x : ExteriorAlgebra ℂ (I → ℂ)) :
    weightedCoeffNorm (Pi.basisFun ℂ J) w'
        (map (Function.ExtendByZero.linearMap ℂ ℂ g ∘ₗ LinearMap.mulLeft ℂ c) x) =
      weightedCoeffNorm (Pi.basisFun ℂ I) w x := by
  classical
  have hw : 0 ≤ w := fun i ↦ by simpa [hww] using hw' (g i)
  have hc0 : ∀ i, c i ≠ 0 := fun i h0 ↦ by simpa [h0] using hc i
  have hcomp : (LinearMap.mulLeft ℂ (fun i ↦ (c i)⁻¹) ∘ₗ LinearMap.funLeft ℂ ℂ g) ∘ₗ
      (Function.ExtendByZero.linearMap ℂ ℂ g ∘ₗ LinearMap.mulLeft ℂ c) = LinearMap.id := by
    refine LinearMap.ext fun y ↦ funext fun i ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Pi.mul_apply,
      LinearMap.funLeft_apply, Function.ExtendByZero.linearMap_apply, hg.extend_apply,
      LinearMap.id_apply]
    exact inv_mul_cancel_left₀ (hc0 i) (y i)
  have hinv : ∀ j, weightedCoeffNorm (Pi.basisFun ℂ I) w
      (ι ℂ ((LinearMap.mulLeft ℂ (fun i ↦ (c i)⁻¹) ∘ₗ LinearMap.funLeft ℂ ℂ g)
        (Pi.basisFun ℂ J j))) ≤ w' j := by
    intro j
    rw [weightedCoeffNorm_ι]
    by_cases hj : ∃ i₀, g i₀ = j
    · obtain ⟨i₀, rfl⟩ := hj
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      · simp [LinearMap.mulLeft_apply, LinearMap.funLeft_apply, hc i₀, hww i₀]
      · simp [LinearMap.mulLeft_apply, LinearMap.funLeft_apply, hg.ne hi]
    · simp only [not_exists] at hj
      refine (Finset.sum_eq_zero fun i _ ↦ ?_).le.trans (by simpa using hw' j)
      simp [LinearMap.mulLeft_apply, LinearMap.funLeft_apply, hj i]
  refine le_antisymm (weightedCoeffNorm_map_le hw' (fun i ↦ ?_) x) ?_
  · rw [Pi.basisFun_apply, extendByZero_comp_mulLeft_single hg c i, map_smul,
      weightedCoeffNorm_smul, hc i, one_mul, ← Pi.basisFun_apply, weightedCoeffNorm_ι_basis]
    exact (hww i).le
  · calc weightedCoeffNorm (Pi.basisFun ℂ I) w x
        = weightedCoeffNorm (Pi.basisFun ℂ I) w
            (map (LinearMap.mulLeft ℂ (fun i ↦ (c i)⁻¹) ∘ₗ LinearMap.funLeft ℂ ℂ g)
              (map (Function.ExtendByZero.linearMap ℂ ℂ g ∘ₗ LinearMap.mulLeft ℂ c) x)) := by
          rw [← AlgHom.comp_apply, map_comp_map, hcomp, map_id, AlgHom.id_apply]
      _ ≤ _ := weightedCoeffNorm_map_le hw hinv _

namespace WeightedEven

/-- **A signed injection of the generators induces an isometric algebra map of the weighted even
algebras**: for `g` injective, `‖c i‖ = 1` and positive weights with `w' (g i) = w i`, the
restriction of `ExteriorAlgebra.map` of `e_i ↦ c_i e_{g i}` to the even parts is an algebra map
`T` with `‖T x‖ = ‖x‖` (`weightedCoeffNorm_map_extendByZero_comp_mulLeft`). -/
theorem exists_algHom_val_eq_map_norm_eq {w : I → ℝ} {w' : J → ℝ} [Fact (∀ i, 0 < w i)]
    [Fact (∀ j, 0 < w' j)] (hg : Function.Injective g) {c : I → ℂ} (hc : ∀ i, ‖c i‖ = 1)
    (hww : ∀ i, w' (g i) = w i) :
    ∃ T : WeightedEven (Pi.basisFun ℂ I) w →ₐ[ℂ] WeightedEven (Pi.basisFun ℂ J) w',
      (∀ x, val _ _ (T x) = ExteriorAlgebra.map
        (Function.ExtendByZero.linearMap ℂ ℂ g ∘ₗ LinearMap.mulLeft ℂ c) (val _ _ x)) ∧
      ∀ x, ‖T x‖ = ‖x‖ := by
  have hw' : 0 ≤ w' := fun j ↦ ((Fact.out : ∀ j, 0 < w' j) j).le
  refine ⟨((ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ g ∘ₗ
      LinearMap.mulLeft ℂ c)).comp (val (Pi.basisFun ℂ I) w)).codRestrict
      (CliffordAlgebra.even (0 : QuadraticForm ℂ (J → ℂ)))
      (fun x ↦ map_mem_even (Function.ExtendByZero.linearMap ℂ ℂ g ∘ₗ LinearMap.mulLeft ℂ c) x.2),
    fun _ ↦ rfl, fun x ↦ ?_⟩
  rw [norm_def, norm_def]
  exact weightedCoeffNorm_map_extendByZero_comp_mulLeft hg hc hw' hww _

end WeightedEven

end Isometry

end ExteriorAlgebra
