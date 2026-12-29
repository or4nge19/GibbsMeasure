/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedGreen
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizerResolvent

/-!
# The constrained Green operator of a positive matrix on the kernel of a constraint

For a positive definite `T : Matrix ι ι 𝕜` and a constraint `Q : Matrix κ ι 𝕜` with `Q T⁻¹ Qᴴ`
invertible, the matrix `K_T = (1 - H Q) T⁻¹` (`H = Matrix.constrainedMinimizer T⁻¹ Q`) is the
constrained Green operator (`Submodule.constrainedGreen`) of the real form of `T` on the real
subspace `ker Q` of the Euclidean space: `K_T f ∈ ker Q` and `⟪x, T K_T f⟫ = ⟪x, f⟫` on `ker Q`.

* `Matrix.PosDef.isPosOn_toEuclideanLin`: positivity of the real form on every real subspace.
* `Matrix.PosDef.constrainedGreen_ker_eq`: the bridge `(ker Q).constrainedGreen T = K_T`.
* `Matrix.seminorm_one_sub_constrainedMinimizer_inv_add_toEuclideanLin_le`: the Neumann bound
  `q (K_{T + E} f) ≤ 2 B p f` from `q (K_T f) ≤ B p f`, `p (E u) ≤ e q u` on `ker Q` and
  `B e ≤ 1/2`, for `T`, `T + E` positive definite: the perturbation rule of
  `Submodule.seminorm_constrainedGreen_add_le` read through the bridge.
* `Matrix.seminorm_one_sub_constrainedMinimizer_inv_add_toEuclideanLin_le_witness`: every
  hypothesis at once with a constraint (`K_T ≠ T⁻¹`) and a perturbation `E` whose bound holds on
  `ker Q` only.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace Matrix

variable {ι κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [RCLike 𝕜]

/-- **Positivity of the real form of a positive definite matrix on every real subspace.** -/
theorem PosDef.isPosOn_toEuclideanLin {T : Matrix ι ι 𝕜} (hT : T.PosDef)
    (K : Submodule ℝ (EuclideanSpace 𝕜 ι)) : K.IsPosOn (T.toEuclideanLin.restrictScalars ℝ) :=
  fun x _ hx ↦ hT.isPosOn_top_toEuclideanLin x Submodule.mem_top hx

/-- **The constrained Green operator of a positive matrix on `ker Q` is `(1 - H Q) T⁻¹`**,
`H = constrainedMinimizer T⁻¹ Q`, for `Q T⁻¹ Qᴴ` invertible: `K_T f ∈ ker Q`
(`Matrix.mul_one_sub_constrainedMinimizer_mul`) and `T K_T f = f - Qᴴ (Q T⁻¹ Qᴴ)⁻¹ Q T⁻¹ f`
(`Matrix.inv_mul_one_sub_constrainedMinimizer_mul_mul`), whose last term is orthogonal to
`ker Q`. -/
theorem PosDef.constrainedGreen_ker_eq {T : Matrix ι ι 𝕜} (hT : T.PosDef) {Q : Matrix κ ι 𝕜}
    (hS : IsUnit (Q * T⁻¹ * Qᴴ).det)
    (hpos : (LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ)).IsPosOn
      (T.toEuclideanLin.restrictScalars ℝ)) (f : EuclideanSpace 𝕜 ι) :
    ((LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ)).constrainedGreen
        (T.toEuclideanLin.restrictScalars ℝ) hpos f : EuclideanSpace 𝕜 ι) =
      ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹).toEuclideanLin f := by
  have hTu : IsUnit T.det := (isUnit_iff_isUnit_det T).1 hT.isUnit
  have hTK : T * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) =
      1 - Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹) := by
    have h := inv_mul_one_sub_constrainedMinimizer_mul_mul Q (isUnit_nonsing_inv_det T hTu)
    rw [nonsing_inv_nonsing_inv T hTu] at h
    simp only [Matrix.mul_assoc] at h ⊢
    exact h
  have hQK : Q * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) = 0 := by
    rw [← Matrix.mul_assoc, mul_one_sub_constrainedMinimizer_mul hS, Matrix.zero_mul]
  refine Submodule.constrainedGreen_eq hpos ?_ fun x hx ↦ ?_
  · rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, ← LinearMap.comp_apply,
      ← toLpLin_mul 2 2 2, hQK, map_zero, LinearMap.zero_apply]
  · rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply] at hx
    have h0 : ⟪x, (Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹)).toEuclideanLin f⟫_ℝ = 0 := by
      have h𝕜 : ⟪x, (Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹)).toEuclideanLin f⟫_𝕜 = 0 := by
        rw [toLpLin_mul 2 2 2, LinearMap.comp_apply, toEuclideanLin_conjTranspose_eq_adjoint,
          LinearMap.adjoint_inner_right, hx, inner_zero_left]
      rw [PiLp.inner_apply] at h𝕜
      simp only [PiLp.inner_apply, real_inner_eq_re_inner]
      rw [← map_sum, h𝕜, map_zero]
    rw [LinearMap.restrictScalars_apply, ← LinearMap.comp_apply, ← toLpLin_mul 2 2 2, hTK]
    simp only [map_sub, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right]
    rw [h0, sub_zero]

/-- **The Neumann bound of a perturbed constrained Green operator**: for `T`, `T + E` positive
definite, `Q T⁻¹ Qᴴ`, `Q (T + E)⁻¹ Qᴴ` invertible, seminorms `q`, `p`, `q (K_T f) ≤ B p f`,
`p (E u) ≤ e q u` for `u ∈ ker Q` and `B e ≤ 1/2`: `q (K_{T + E} f) ≤ 2 B p f`. The rule
`Submodule.seminorm_constrainedGreen_add_le` on `ker Q`, through
`Matrix.PosDef.constrainedGreen_ker_eq`. -/
theorem seminorm_one_sub_constrainedMinimizer_inv_add_toEuclideanLin_le {T E : Matrix ι ι 𝕜}
    (hT : T.PosDef) (hTE : (T + E).PosDef) (Q : Matrix κ ι 𝕜) (hS : IsUnit (Q * T⁻¹ * Qᴴ).det)
    (hSE : IsUnit (Q * (T + E)⁻¹ * Qᴴ).det) (q p : Seminorm ℝ (EuclideanSpace 𝕜 ι)) {B e : ℝ}
    (hB : 0 ≤ B) (hBe : B * e ≤ 1 / 2)
    (hK : ∀ f, q (((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹).toEuclideanLin f) ≤ B * p f)
    (hE : ∀ u, Q.toEuclideanLin u = 0 → p (E.toEuclideanLin u) ≤ e * q u)
    (f : EuclideanSpace 𝕜 ι) :
    q (((1 - constrainedMinimizer (T + E)⁻¹ Q * Q) * (T + E)⁻¹).toEuclideanLin f) ≤
      2 * B * p f := by
  have hpos := hT.isPosOn_toEuclideanLin (LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ))
  have hpos₁' := hTE.isPosOn_toEuclideanLin (LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ))
  have hform : T.toEuclideanLin.restrictScalars ℝ + E.toEuclideanLin.restrictScalars ℝ =
      (T + E).toEuclideanLin.restrictScalars ℝ := by
    rw [map_add, LinearMap.restrictScalars_add]
  have hpos₁ : (LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ)).IsPosOn
      (T.toEuclideanLin.restrictScalars ℝ + E.toEuclideanLin.restrictScalars ℝ) := by
    rw [hform]
    exact hpos₁'
  have hW : ∀ g ∈ LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ),
      q ((LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ)).constrainedGreen
        (T.toEuclideanLin.restrictScalars ℝ) hpos
        ((E.toEuclideanLin.restrictScalars ℝ) g)) ≤ q g / 2 := by
    intro g hg
    rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply] at hg
    rw [hT.constrainedGreen_ker_eq hS hpos, LinearMap.restrictScalars_apply]
    calc _ ≤ B * p (E.toEuclideanLin g) := hK _
      _ ≤ B * (e * q g) := mul_le_mul_of_nonneg_left (hE g hg) hB
      _ = (B * e) * q g := by ring
      _ ≤ 1 / 2 * q g := mul_le_mul_of_nonneg_right hBe (apply_nonneg q g)
      _ = q g / 2 := by ring
  have h := Submodule.seminorm_constrainedGreen_add_le hpos hpos₁ q hW f
  rw [Submodule.constrainedGreen_congr hform hpos₁ hpos₁', hTE.constrainedGreen_ker_eq hSE,
    hT.constrainedGreen_ker_eq hS] at h
  calc _ ≤ 2 * q (((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹).toEuclideanLin f) := h
    _ ≤ 2 * (B * p f) := mul_le_mul_of_nonneg_left (hK f) zero_le_two
    _ = 2 * B * p f := by ring

/-- **Joint witness of the hypotheses of
`Matrix.seminorm_one_sub_constrainedMinimizer_inv_add_toEuclideanLin_le` with a constraint**: on
`ℝ²` with the Euclidean norm (`q = p`), `Q = (1 0)`, `T = 1`, `E = diag(5, 1/4)`, `B = 1`,
`e = 1/4`: `K_T = diag(0, 1) ≠ T⁻¹`, `‖K_T f‖ ≤ ‖f‖`, and `E u = u / 4` on `ker Q` (on all of
`ℝ²` the best constant is `5`, for which `B e ≤ 1/2` fails); the conclusion `‖K_{T + E} f‖ ≤ 2 ‖f‖`
follows. -/
theorem seminorm_one_sub_constrainedMinimizer_inv_add_toEuclideanLin_le_witness :
    (1 - constrainedMinimizer (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
        (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) * (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ ∧
    ∀ f : EuclideanSpace ℝ (Fin 2),
      ‖((1 - constrainedMinimizer ((1 : Matrix (Fin 2) (Fin 2) ℝ) + diagonal ![5, 1 / 4])⁻¹
          (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) * (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)) *
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) + diagonal ![5, 1 / 4])⁻¹).toEuclideanLin f‖ ≤
        2 * 1 * ‖f‖ := by
  have hinj : Function.Injective (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ).vecMul := fun v w h ↦
    funext fun i ↦ by
      fin_cases i
      simpa [Matrix.vecMul, dotProduct] using congrFun h 0
  have hQQ : (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
      (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᴴ = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hK0 : (1 - constrainedMinimizer (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
      (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) * (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)) *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![0, 0; 0, 1] := by
    rw [constrainedMinimizer, inv_one, hQQ, inv_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, fun f ↦ ?_⟩
  · rw [hK0, inv_one]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  have hE0 : (diagonal ![(5 : ℝ), 1 / 4]).PosSemidef :=
    posSemidef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num
  have hP : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one
  have hPE : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + diagonal ![5, 1 / 4]).PosDef :=
    PosDef.one.add_posSemidef hE0
  refine seminorm_one_sub_constrainedMinimizer_inv_add_toEuclideanLin_le hP hPE _
    (hP.isUnit_det_mul_inv_mul_conjTranspose hinj) (hPE.isUnit_det_mul_inv_mul_conjTranspose hinj)
    (normSeminorm ℝ _) (normSeminorm ℝ _) (B := 1) (e := 1 / 4) zero_le_one (by norm_num)
    (fun g ↦ ?_) (fun u hu ↦ ?_) f
  · rw [hK0, coe_normSeminorm, one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp only [ofLp_toLpLin, toLin'_apply, cons_mulVec, cons_dotProduct, zero_mul,
      dotProduct_of_isEmpty, add_zero, one_mul, zero_add, empty_mulVec, Real.norm_eq_abs, sq_abs,
      Fin.sum_univ_two, Fin.isValue, cons_val_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, cons_val_one, cons_val_fin_one]
    rw [show vecHead (vecTail g.ofLp) = g.ofLp 1 from rfl]
    nlinarith [sq_nonneg (g.ofLp 0)]
  · have hu0 : u 0 = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hu
      simpa [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two] using h
    have hEu : (diagonal ![(5 : ℝ), 1 / 4]).toEuclideanLin u = (1 / 4 : ℝ) • u := by
      ext i
      fin_cases i <;> simp [toLpLin_apply, mulVec_diagonal, hu0]
    rw [coe_normSeminorm, hEu]
    exact le_of_eq (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)])

/-- info:
'Matrix.PosDef.isPosOn_toEuclideanLin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PosDef.isPosOn_toEuclideanLin

/-- info:
'Matrix.PosDef.constrainedGreen_ker_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PosDef.constrainedGreen_ker_eq

/-- info:
'Matrix.seminorm_one_sub_constrainedMinimizer_inv_add_toEuclideanLin_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms seminorm_one_sub_constrainedMinimizer_inv_add_toEuclideanLin_le

/-- info:
'Matrix.seminorm_one_sub_constrainedMinimizer_inv_add_toEuclideanLin_le_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms seminorm_one_sub_constrainedMinimizer_inv_add_toEuclideanLin_le_witness

end Matrix
