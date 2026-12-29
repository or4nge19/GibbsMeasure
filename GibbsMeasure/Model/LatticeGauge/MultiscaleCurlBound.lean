/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurlAdjointCurlColour
public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianCommutator
public import GibbsMeasure.Model.LatticeGauge.BackgroundQuarticHessian

/-!
# Pointwise bounds of the covariant curl and of `½ Cᴴ C`, uniform in the unitary field

At every unitary colour field `U`, the transported shifts are isometries at each site, so the
covariant differences, the covariant curl and `½ Cᴴ C` are bounded pointwise by the supremum of the
field, with constants `2`, `4` and `8 d`:

* `norm_euclideanField_covariantStep_mulVec_le`;
* `norm_euclideanField_covariantCurlMatrix_mulVec_le`;
* `norm_euclideanField_half_curl_mulVec_le`;
* `norm_ofFun_covariantGradScaling_le_two_mul`: the covariant jet norm (CMP 102 (1985), 277, (43))
  of a field bounded by `β`, with weights at most `c`, is at most `2 c β`.
-/

@[expose] public section

open Finset _root_.Matrix

namespace LatticeGauge.Multiscale

variable {X ι κ : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype κ] [DecidableEq κ]

/-- The covariant difference of a field bounded by `B` is bounded by `2 B`, at every unitary
colour field. -/
theorem norm_euclideanField_covariantStep_mulVec_le (e : ι → X)
    (U : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (μ : ι)
    {w : X × κ → ℂ} {B : ℝ} (hw : ∀ x, ‖euclideanField w x‖ ≤ B) (z : X) :
    ‖euclideanField (covariantStep e U μ *ᵥ w) z‖ ≤ 2 * B := by
  rw [euclideanField_covariantStep_mulVec]
  refine (norm_sub_le _ _).trans ?_
  rw [Unitary.norm_map]
  linarith [hw (z + e μ), hw z]

/-- The covariant curl of a field bounded by `B` is bounded by `4 B` on every oriented plaquette,
at every unitary colour field. -/
theorem norm_euclideanField_covariantCurlMatrix_mulVec_le [Fintype ι] [DecidableEq ι] (e : ι → X)
    (U : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {v : (X × ι) × κ → ℂ} {B : ℝ} (hv : ∀ l, ‖euclideanField v l‖ ≤ B) (x : X) (μ ν : ι) :
    ‖euclideanField (covariantCurlMatrix e U *ᵥ v) (x, (μ, ν))‖ ≤ 4 * B := by
  have hA : ∀ α y, ‖euclideanField (fun r : X × κ ↦ v ((r.1, α), r.2)) y‖ ≤ B :=
    fun α y ↦ hv (y, α)
  have hsplit : euclideanField (covariantCurlMatrix e U *ᵥ v) (x, (μ, ν)) =
      euclideanField (covariantStep e U μ *ᵥ fun r ↦ v ((r.1, ν), r.2)) x -
        euclideanField (covariantStep e U ν *ᵥ fun r ↦ v ((r.1, μ), r.2)) x := by
    ext i
    exact covariantCurlMatrix_mulVec e U v x μ ν i
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_euclideanField_covariantStep_mulVec_le e U μ (hA ν) x,
    norm_euclideanField_covariantStep_mulVec_le e U ν (hA μ) x]

/-- `½ Cᴴ C` of a field bounded by `B` is bounded by `8 d B` on every link, at every unitary
colour field (`half_curl_mulVec_apply_eq_sum_sub`). -/
theorem norm_euclideanField_half_curl_mulVec_le [Fintype ι] [DecidableEq ι] (e : ι → X)
    (U : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {v : (X × ι) × κ → ℂ} {B : ℝ} (hv : ∀ l, ‖euclideanField v l‖ ≤ B) (y : X) (μ : ι) :
    ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e U)ᴴ *
      covariantCurlMatrix e U)) *ᵥ v) (y, μ)‖ ≤ 8 * Fintype.card ι * B := by
  have hsplit : euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e U)ᴴ *
      covariantCurlMatrix e U)) *ᵥ v) (y, μ) =
      ∑ ν, (euclideanField (covariantCurlMatrix e U *ᵥ v) (y, (μ, ν)) -
        euclideanField ((transportShift e U ν)ᴴ *ᵥ
          fun r ↦ (covariantCurlMatrix e U *ᵥ v) ((r.1, (μ, ν)), r.2)) y) := by
    ext a
    have h := half_curl_mulVec_apply_eq_sum_sub e U v y μ a
    simp only [euclideanField, PiLp.toLp_apply, WithLp.ofLp_sum, WithLp.ofLp_sub,
      Finset.sum_apply, Pi.sub_apply]
    exact h
  have hterm : ∀ ν, ‖euclideanField (covariantCurlMatrix e U *ᵥ v) (y, (μ, ν)) -
      euclideanField ((transportShift e U ν)ᴴ *ᵥ
        fun r ↦ (covariantCurlMatrix e U *ᵥ v) ((r.1, (μ, ν)), r.2)) y‖ ≤ 8 * B := fun ν ↦ by
    refine (norm_sub_le _ _).trans ?_
    rw [euclideanField_conjTranspose_transportShift_mulVec, ← Unitary.coe_star,
      Unitary.norm_map]
    have h1 := norm_euclideanField_covariantCurlMatrix_mulVec_le e U hv y μ ν
    have h2 := norm_euclideanField_covariantCurlMatrix_mulVec_le e U hv (y - e ν) μ ν
    have h3 : ‖euclideanField (covariantCurlMatrix e U *ᵥ v) (y, (μ, ν))‖ +
        ‖euclideanField (fun r ↦ (covariantCurlMatrix e U *ᵥ v) ((r.1, (μ, ν)), r.2))
          (y - e ν)‖ ≤ 4 * B + 4 * B := add_le_add h1 h2
    linarith
  rw [hsplit]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ ν, ‖euclideanField (covariantCurlMatrix e U *ᵥ v) (y, (μ, ν)) -
        euclideanField ((transportShift e U ν)ᴴ *ᵥ
          fun r ↦ (covariantCurlMatrix e U *ᵥ v) ((r.1, (μ, ν)), r.2)) y‖ ≤
        ∑ _ν : ι, 8 * B := Finset.sum_le_sum fun ν _ ↦ hterm ν
    _ = 8 * Fintype.card ι * B := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end LatticeGauge.Multiscale

namespace LatticeGauge

/-- The covariant jet norm of a field bounded by `β`, with all weights at most `c`, is at most
`2 c β`, at every unitary field `W`. -/
theorem norm_ofFun_covariantGradScaling_le_two_mul {X ι A : Type*} [AddGroup X] [Fintype X]
    [Fintype ι] [CStarAlgebra A] (e : ι → X) (W : LatticeLink X ι → unitary A)
    {w : LatticeLink X ι → ℝ} (hw : ∀ l, 0 < w l) {w' : LatticeLink X ι × ι → ℝ}
    (hw' : ∀ k, 0 ≤ w' k) {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (hwc : ∀ l, w l ≤ c)
    (hwc' : ∀ k, w' k ≤ c) (Y : LatticeLink X ι → A) (hY : ∀ l, ‖Y l‖ ≤ β) :
    ‖ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') Y‖ ≤ 2 * c * β := by
  have hcβ : 0 ≤ c * β := mul_nonneg hc hβ
  rw [ScaledSup.norm_le_iff (by positivity)]
  refine ⟨fun l ↦ ?_, fun k ↦ ?_⟩
  · change w l * ‖Y l‖ ≤ 2 * c * β
    nlinarith [mul_le_mul (hwc l) (hY l) (norm_nonneg _) hc]
  · change w' k * ‖unitaryConj (W ⟨k.1.site, k.2⟩) (Y ⟨k.1.site + e k.2, k.1.dir⟩) - Y k.1‖ ≤
      2 * c * β
    have hconj : ‖unitaryConj (W ⟨k.1.site, k.2⟩) (Y ⟨k.1.site + e k.2, k.1.dir⟩)‖ =
        ‖Y ⟨k.1.site + e k.2, k.1.dir⟩‖ := by
      rw [unitaryConj_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
        CStarRing.norm_coe_unitary_mul]
    have hd : ‖unitaryConj (W ⟨k.1.site, k.2⟩) (Y ⟨k.1.site + e k.2, k.1.dir⟩) - Y k.1‖ ≤
        2 * β := by
      refine (norm_sub_le _ _).trans ?_
      rw [hconj]
      linarith [hY ⟨k.1.site + e k.2, k.1.dir⟩, hY k.1]
    nlinarith [mul_le_mul (hwc' k) hd (norm_nonneg _) hc]

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_covariantStep_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_covariantStep_mulVec_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_covariantCurlMatrix_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_covariantCurlMatrix_mulVec_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_half_curl_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_half_curl_mulVec_le

/-- info:
'LatticeGauge.norm_ofFun_covariantGradScaling_le_two_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_ofFun_covariantGradScaling_le_two_mul
