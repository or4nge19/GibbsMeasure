/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TruncatedResponseTower
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSupScale
public import GibbsMeasure.Mathlib.Analysis.Analytic.ConstrainedSolution

/-!
# Scaled norms on a truncated response tower

T. Bałaban's scaled norms on nested domains (CMP 99 (1985), 389, Sect. 3; CMP 102 (1985), 277,
(43), (77), (115)): for a field `A` on the fine lattice of spacing `η` and the scale
`s(x) = η L^{j(x)}` of the layer of `x`,

  `|A|_{(-m)} = sup_x s(x)^m |A(x)|`,

and the norm of the configurations of the variational problem is
`max {|A|_{(-1)}, |∇A|_{(-2)}}`, the norm of the forces is `|f|_{(-3)}`, and the hierarchy
fields `B` on the sources carry the supremum norm (their balls are the polydiscs of
CMP 102 (172)).

* `TruncatedResponseTower.scaledData`: the scaling data on fields over an index type `I` placed
  at sites `pos i` (links or sites, with colours), with value weight `s^m` and a derivative `der`
  with values placed at `posK`, weight `s^{m'}`; the spaces are `ScaledSup (T.scaledData …)`. It
  is the instance of the power weights of a scale `ScaledSupData.ofScale` at the placement scale
  `s(i) = η L^{j(pos i)}` (`scaledData_eq_ofScale`); the region instance of YM3 is
  `LargeField.regionJetData`.
* `TruncatedResponseTower.scale_mul_norm_kernel_le`: **kernel decay gives the scaled bound**
  (the form (3.133) of CMP 99 (1985), 389, Theorem 3.12 gives the form (46) of CMP 102):
  if `‖k(i, y)‖ ≤ B s(i)^{-m} μ(y)^{-1} e^{-δ d(i, y)}` for the hierarchy measure `μ`, then
  `s(i)^m ‖∑_y μ(y) k(i, y) q(y)‖ ≤ B S₀ ‖q‖` whenever the multiscale sum
  `∑_y e^{-δ d(i, y)} ≤ S₀` (`sum_exp_neg_dist_le`, uniform in the depth).

With these spaces the variational problem of CMP 102 Sects. C–E and G on the tower is
`exists_analyticOnNhd_constrainedSolution_of_small`: its radius
`constrainedRadius B₀ C₄ ρ M a` depends only on the bounds of `H`, `H₁`, `𝔊`, of the constraint
remainder and of the nonlinearity in these norms, not on the depth, the volume or the domains.
-/

@[expose] public section

open Finset

namespace LatticeGauge

namespace TruncatedResponseTower

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (T : TruncatedResponseTower ι)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **The scaling data on a tower**: fields over `I` placed at `pos`, value weight
`(η L^{j(pos i)})^m`, and a derivative `der` with values placed at `posK`, weight
`(η L^{j(posK k)})^{m'}`: the power weights `ScaledSupData.ofScale` of the placement scale
`η L^{j(pos i)}` (`scaledData_eq_ofScale`). -/
noncomputable def scaledData {I K : Type*} (hL : 0 < T.L) {η : ℝ} (hη : 0 < η)
    (pos : I → ι → ZMod T.n) (m : ℕ) (posK : K → ι → ZMod T.n) (m' : ℕ)
    (der : (I → V) →ₗ[ℂ] (K → V)) : ScaledSupData ℂ I K V :=
  ScaledSupData.ofScale (fun i ↦ η * T.srcScale (pos i))
    (fun _ ↦ mul_pos hη (T.srcScale_pos hL _)) m (fun k ↦ η * T.srcScale (posK k))
    (fun _ ↦ (mul_pos hη (T.srcScale_pos hL _)).le) m' der

/-- **The tower scaling data are power weights of the placement scale** `η L^{j(pos i)}`. -/
theorem scaledData_eq_ofScale {I K : Type*} (hL : 0 < T.L) {η : ℝ} (hη : 0 < η)
    (pos : I → ι → ZMod T.n) (m : ℕ) (posK : K → ι → ZMod T.n) (m' : ℕ)
    (der : (I → V) →ₗ[ℂ] (K → V)) :
    T.scaledData hL hη pos m posK m' der =
      ScaledSupData.ofScale (fun i ↦ η * T.srcScale (pos i))
        (fun _ ↦ mul_pos hη (T.srcScale_pos hL _)) m (fun k ↦ η * T.srcScale (posK k))
        (fun _ ↦ (mul_pos hη (T.srcScale_pos hL _)).le) m' der :=
  rfl

/-- **Kernel decay gives the scaled bound**: for an operator-valued kernel with
`‖k(i, y)‖ ≤ B w⁻¹ μ(y)⁻¹ e^{-δ d(x, pos y)}` and the multiscale sum
`∑_y e^{-δ d(x, pos y)} ≤ S₀`, `w ‖∑_y μ(y) k(i, y) q(y)‖ ≤ B S₀ ‖q‖`. -/
theorem scale_mul_norm_kernel_le {S : Type*} [Fintype S] (posS : S → ι → ZMod T.n)
    (μ : S → ℝ) (hμ : ∀ y, 0 < μ y) (x : ι → ZMod T.n) {w B δ S₀ : ℝ} (hw : 0 < w)
    (hB : 0 ≤ B) (k : S → V →L[ℂ] V)
    (hk : ∀ y, ‖k y‖ ≤ B * w⁻¹ * (μ y)⁻¹ * Real.exp (-(δ * T.dist x (posS y))))
    (hS : ∑ y, Real.exp (-(δ * T.dist x (posS y))) ≤ S₀) (q : S → V) :
    w * ‖∑ y, (μ y : ℂ) • k y (q y)‖ ≤ B * S₀ * ‖q‖ := by
  have hterm : ∀ y, ‖(μ y : ℂ) • k y (q y)‖ ≤
      B * w⁻¹ * Real.exp (-(δ * T.dist x (posS y))) * ‖q‖ := fun y ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hμ y).le]
    calc μ y * ‖k y (q y)‖ ≤ μ y * (‖k y‖ * ‖q y‖) :=
          mul_le_mul_of_nonneg_left ((k y).le_opNorm _) (hμ y).le
      _ ≤ μ y * ((B * w⁻¹ * (μ y)⁻¹ * Real.exp (-(δ * T.dist x (posS y)))) * ‖q‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hk y) (norm_le_pi_norm q y) (norm_nonneg _)
            ((norm_nonneg _).trans (hk y))) (hμ y).le
      _ = B * w⁻¹ * Real.exp (-(δ * T.dist x (posS y))) * ‖q‖ := by
          field_simp [(hμ y).ne']
  have hsum := (norm_sum_le _ _).trans (sum_le_sum fun y (_ : y ∈ univ) ↦ hterm y)
  rw [← sum_mul, ← mul_sum] at hsum
  have hB' : 0 ≤ B * w⁻¹ := mul_nonneg hB (inv_nonneg.2 hw.le)
  calc w * ‖∑ y, (μ y : ℂ) • k y (q y)‖
      ≤ w * (B * w⁻¹ * (∑ y, Real.exp (-(δ * T.dist x (posS y)))) * ‖q‖) :=
        mul_le_mul_of_nonneg_left hsum hw.le
    _ ≤ w * (B * w⁻¹ * S₀ * ‖q‖) := by gcongr
    _ = B * S₀ * ‖q‖ := by field_simp

end TruncatedResponseTower

end LatticeGauge
