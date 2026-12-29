/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedGreenKernel
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.LandauWard

/-!
# The fully constrained Green operator of a gauge-fixed form splits by the Ward identities

For a Hermitian invertible `T : Matrix ι ι 𝕜`, a bond constraint `Q : Matrix κ ι 𝕜` with
`Q T⁻¹ Qᴴ` invertible and a gauge condition `R Dᴴ` (`R` Hermitian), let `P : Matrix ι σ 𝕜` satisfy
the Ward identities `T P = D R`, `Q P = 0`, `R Dᴴ P = R`, `P R = P`. Then the constrained Green
operator of `T` on the tangent space `Z = ker Q ∩ ker (R Dᴴ)` (`Submodule.constrainedGreen`) is

  `𝔊 = T⁻¹ - T⁻¹ Qᴴ (Q T⁻¹ Qᴴ)⁻¹ Q T⁻¹ - P Pᴴ`

(`Matrix.constrainedGreen_ker_inf_ker_eq_of_ward`): the bond-constrained Green operator of `T`
minus the gauge term `P Pᴴ`; no Gram matrix of the redundant gauge rows is inverted. With
`P = D g R` this applies to the gauge-fixed pulled-back form `T_F = Πᴴ F Π + D R Dᴴ + Qᴴ W Q` of
`Matrix.pullbackGaugeForm_mul_eq` (`Matrix.constrainedGreen_ker_inf_ker_pullbackGaugeForm_eq`),
where `P Pᴴ = D g R gᴴ Dᴴ`: the matrix identity of the splitting of T. Bałaban, CMP 99 (1985),
389, (3.152)–(3.153), `𝔊 = G₁ - G₁ Q* (Q G₁ Q*)⁻¹ Q G₁ - D G' R G' D*`, for abstract data `D`,
`Q'`, `a'`, `g`, `R`, `Q`, `W` with the hypotheses below and every form `F`.

* `Matrix.real_inner_toEuclideanLin_conjTranspose_mul_eq_zero`: a vector of `ker C` is real
  orthogonal to the range of `Cᴴ X`.
* `Matrix.constrainedGreen_ker_inf_ker_pullbackGaugeForm_eq_witness`: every hypothesis of the
  split at the pulled-back form and of the Ward identities of `Matrix.pullbackGaugeForm_mul_eq`
  at once, with `R ≠ 1`, `Q' ≠ 0`, `Πᴴ F Π ≠ F` and a nonzero gauge term.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Matrix

variable {ι σ κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype κ]
  [DecidableEq κ] [RCLike 𝕜]

/-- **A vector of `ker C` is real orthogonal to the range of `Cᴴ X`**. -/
theorem real_inner_toEuclideanLin_conjTranspose_mul_eq_zero {ρ ι' : Type*} [Fintype ρ]
    [Fintype ι'] [DecidableEq ι'] (C : Matrix ρ ι 𝕜) (X : Matrix ρ ι' 𝕜)
    {x : EuclideanSpace 𝕜 ι} (hx : C.toEuclideanLin x = 0) (f : EuclideanSpace 𝕜 ι') :
    ⟪x, (Cᴴ * X).toEuclideanLin f⟫_ℝ = 0 := by
  classical
  have h𝕜 : ⟪x, (Cᴴ * X).toEuclideanLin f⟫_𝕜 = 0 := by
    rw [toLpLin_mul 2 2 2, LinearMap.comp_apply, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, hx, inner_zero_left]
  rw [PiLp.inner_apply] at h𝕜
  simp only [PiLp.inner_apply, real_inner_eq_re_inner]
  rw [← map_sum, h𝕜, map_zero]

omit [DecidableEq σ] in
/-- **The fully constrained Green operator splits by the Ward identities**: for `T` Hermitian
invertible, `Q T⁻¹ Qᴴ` invertible, `R` Hermitian and `P` with `T P = D R`, `Q P = 0`,
`R Dᴴ P = R`, `P R = P`, the constrained Green operator of `T` on `ker Q ∩ ker (R Dᴴ)` (positive
there) is `T⁻¹ - T⁻¹ Qᴴ (Q T⁻¹ Qᴴ)⁻¹ Q T⁻¹ - P Pᴴ`. -/
theorem constrainedGreen_ker_inf_ker_eq_of_ward {T : Matrix ι ι 𝕜} {Q : Matrix κ ι 𝕜}
    {D : Matrix ι σ 𝕜} {R : Matrix σ σ 𝕜} {P : Matrix ι σ 𝕜} (hTh : Tᴴ = T) (hT : IsUnit T.det)
    (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) (hRh : Rᴴ = R) (hPR : P * R = P) (hTP : T * P = D * R)
    (hQP : Q * P = 0) (hDP : R * Dᴴ * P = R)
    (hpos : (LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
      LinearMap.ker ((R * Dᴴ).toEuclideanLin.restrictScalars ℝ)).IsPosOn
        (T.toEuclideanLin.restrictScalars ℝ)) (f : EuclideanSpace 𝕜 ι) :
    ((LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
      LinearMap.ker ((R * Dᴴ).toEuclideanLin.restrictScalars ℝ)).constrainedGreen
        (T.toEuclideanLin.restrictScalars ℝ) hpos f : EuclideanSpace 𝕜 ι) =
      (T⁻¹ - T⁻¹ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹ - P * Pᴴ).toEuclideanLin f := by
  have hG : T⁻¹ * (D * R) = P := by
    rw [← hTP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hT, Matrix.one_mul]
  have hGh : (T⁻¹)ᴴ = T⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hTh]
  have hRDG : R * Dᴴ * T⁻¹ = Pᴴ := by
    rw [← hG, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hGh, hRh]
  have hRP : R * Pᴴ = Pᴴ := by
    have h := congrArg conjTranspose hPR
    rwa [Matrix.conjTranspose_mul, hRh] at h
  have e1 : Q * (T⁻¹ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹) = Q * T⁻¹ := by
    have e : Q * (T⁻¹ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹) =
        Q * T⁻¹ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ * (Q * T⁻¹) := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.mul_nonsing_inv _ hS, Matrix.one_mul]
  have hQK : Q * (T⁻¹ - T⁻¹ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹ - P * Pᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_sub, e1, ← Matrix.mul_assoc Q P, hQP, Matrix.zero_mul,
      sub_self, sub_zero]
  have e2 : R * Dᴴ * (T⁻¹ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹) =
      (Q * P)ᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹) := by
    rw [Matrix.conjTranspose_mul, ← hRDG]
    simp only [Matrix.mul_assoc]
  have hBK : R * Dᴴ * (T⁻¹ - T⁻¹ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹ - P * Pᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_sub, e2, hQP, Matrix.conjTranspose_zero, Matrix.zero_mul,
      sub_zero, ← Matrix.mul_assoc (R * Dᴴ) P, hDP, hRP, hRDG, sub_self]
  have hTK : T * (T⁻¹ - T⁻¹ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹ - P * Pᴴ) =
      1 - Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹) - (R * Dᴴ)ᴴ * Pᴴ := by
    have e3 : T * (T⁻¹ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹) =
        T * T⁻¹ * (Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹)) := by simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.mul_sub, e3, Matrix.mul_nonsing_inv _ hT, Matrix.one_mul,
      ← Matrix.mul_assoc T P, hTP, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hRh]
  refine Submodule.constrainedGreen_eq hpos ?_ fun x hx ↦ ?_
  · refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, ← LinearMap.comp_apply,
        ← toLpLin_mul 2 2 2, hQK, map_zero, LinearMap.zero_apply]
    · rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, ← LinearMap.comp_apply,
        ← toLpLin_mul 2 2 2, hBK, map_zero, LinearMap.zero_apply]
  · have hxQ : Q.toEuclideanLin x = 0 := (Submodule.mem_inf.1 hx).1
    have hxB : (R * Dᴴ).toEuclideanLin x = 0 := (Submodule.mem_inf.1 hx).2
    rw [LinearMap.restrictScalars_apply, ← LinearMap.comp_apply, ← toLpLin_mul 2 2 2, hTK]
    simp only [map_sub, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right]
    rw [real_inner_toEuclideanLin_conjTranspose_mul_eq_zero Q _ hxQ,
      real_inner_toEuclideanLin_conjTranspose_mul_eq_zero (R * Dᴴ) _ hxB, sub_zero, sub_zero]

/-- info:
'Matrix.real_inner_toEuclideanLin_conjTranspose_mul_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms real_inner_toEuclideanLin_conjTranspose_mul_eq_zero

/-- info:
'Matrix.constrainedGreen_ker_inf_ker_eq_of_ward'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms constrainedGreen_ker_inf_ker_eq_of_ward

/-- **The Ward split at the gauge-fixed pulled-back form**, for abstract data (the matrix identity
of T. Bałaban, CMP 99 (1985), 389, (3.128), (3.152)–(3.153)): for `(Dᴴ D + Q'ᴴ a' Q') g = 1`, a
Hermitian projection `R` with `Q' g R = 0`, a bond constraint `Q` killing the gauge directions of
`ker Q'`, Hermitian `F`, `W`, and `T = T_F = Πᴴ F Π + D R Dᴴ + Qᴴ W Q` (`Π = 1 - D g R Dᴴ`)
invertible, with `Q T_F⁻¹ Qᴴ` invertible and `T_F` positive on `Z = ker Q ∩ ker (R Dᴴ)`: the
constrained Green operator of `T_F` on `Z` is
`T_F⁻¹ - T_F⁻¹ Qᴴ (Q T_F⁻¹ Qᴴ)⁻¹ Q T_F⁻¹ - (D g R) (D g R)ᴴ`, by the Ward identities
(`Matrix.pullbackGaugeForm_mul_eq`) and `Matrix.constrainedGreen_ker_inf_ker_eq_of_ward`. -/
theorem constrainedGreen_ker_inf_ker_pullbackGaugeForm_eq {ς : Type*} [Fintype ς]
    {D : Matrix ι σ 𝕜} {Q' : Matrix ς σ 𝕜} {a' : Matrix ς ς 𝕜} {g R : Matrix σ σ 𝕜}
    {Q : Matrix κ ι 𝕜} (hg : (Dᴴ * D + Q'ᴴ * a' * Q') * g = 1) (hQ'gR : Q' * g * R = 0)
    (hRR : R * R = R) (hRh : Rᴴ = R) (hQD : ∀ v, Q' *ᵥ v = 0 → Q *ᵥ (D *ᵥ v) = 0)
    {F : Matrix ι ι 𝕜} {W : Matrix κ κ 𝕜} (hF : Fᴴ = F) (hW : Wᴴ = W) {T : Matrix ι ι 𝕜}
    (hTF : (1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) + D * R * Dᴴ + Qᴴ * W * Q = T)
    (hT : IsUnit T.det) (hS : IsUnit (Q * T⁻¹ * Qᴴ).det)
    (hpos : (LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
      LinearMap.ker ((R * Dᴴ).toEuclideanLin.restrictScalars ℝ)).IsPosOn
        (T.toEuclideanLin.restrictScalars ℝ)) (f : EuclideanSpace 𝕜 ι) :
    ((LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
      LinearMap.ker ((R * Dᴴ).toEuclideanLin.restrictScalars ℝ)).constrainedGreen
        (T.toEuclideanLin.restrictScalars ℝ) hpos f : EuclideanSpace 𝕜 ι) =
      (T⁻¹ - T⁻¹ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹ -
        D * g * R * (D * g * R)ᴴ).toEuclideanLin f := by
  have hTh : Tᴴ = T := by
    rw [← hTF]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hF, hRh, hW, Matrix.mul_assoc]
  have hTP : T * (D * g * R) = D * R := by
    rw [← hTF]
    exact pullbackGaugeForm_mul_eq hg hQ'gR hRR hQD F W
  have hPR : D * g * R * R = D * g * R := by rw [Matrix.mul_assoc, hRR]
  have hDP : R * Dᴴ * (D * g * R) = R := by
    have e : R * Dᴴ * (D * g * R) = R * (Dᴴ * D * g * R) := by simp only [Matrix.mul_assoc]
    rw [e, conjTranspose_mul_mul_mul_eq_of_landau hg hQ'gR, hRR]
  exact constrainedGreen_ker_inf_ker_eq_of_ward hTh hT hS hRh hPR hTP
    (mul_mul_mul_eq_zero_of_forall_mulVec hQ'gR hQD) hDP hpos f

/-- info:
'Matrix.constrainedGreen_ker_inf_ker_pullbackGaugeForm_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms constrainedGreen_ker_inf_ker_pullbackGaugeForm_eq

/-- **Joint witness of the hypotheses of
`Matrix.constrainedGreen_ker_inf_ker_pullbackGaugeForm_eq`** and of every Ward identity of
`Matrix.pullbackGaugeForm_mul_eq` (also the left inverse `g (Dᴴ D + Q'ᴴ Q') = 1` and `R` fixing
`ker (Q' g)` of `Matrix.one_sub_mul_mul_mul_conjTranspose_mulVec_mulVec_eq_zero`), with a
Landau projection `R ≠ 1`, an averaging `Q' ≠ 0`, a pullback `Π ≠ 1` that changes the form
(`Πᴴ F Π ≠ F`) and a nonzero gauge term: two gauge sites joined by one link and two further links
(`D = (-1 1; 0 0; 0 0)`), `Q'` the mean of the sites, `a' = 1`, `g = (Dᴴ D + Q'ᴴ Q')⁻¹`,
`R = (1 -1; -1 1)/2` the projection onto `ker (Q' g)`, the bond constraint `Q = (0 1 0)` (it kills
every gradient), `F = (1 0 0; 0 2 1; 0 1 2)`, `W = 1`; then `T_F = (2 0 0; 0 3 1; 0 1 2)`. -/
theorem constrainedGreen_ker_inf_ker_pullbackGaugeForm_eq_witness :
    let D : Matrix (Fin 3) (Fin 2) ℝ := !![-1, 1; 0, 0; 0, 0]
    let Q' : Matrix (Fin 1) (Fin 2) ℝ := !![1 / 2, 1 / 2]
    let g : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 4, 3 / 4; 3 / 4, 5 / 4]
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, -1 / 2; -1 / 2, 1 / 2]
    let Q : Matrix (Fin 1) (Fin 3) ℝ := !![0, 1, 0]
    let F : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 2, 1; 0, 1, 2]
    let T : Matrix (Fin 3) (Fin 3) ℝ := (1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) +
      D * R * Dᴴ + Qᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Q
    (Dᴴ * D + Q'ᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Q') * g = 1 ∧
      g * (Dᴴ * D + Q'ᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Q') = 1 ∧ Q' * g * R = 0 ∧
      (∀ y, Q' *ᵥ (g *ᵥ y) = 0 → R *ᵥ y = y) ∧ R * R = R ∧ Rᴴ = R ∧
      (∀ v, Q' *ᵥ v = 0 → Q *ᵥ (D *ᵥ v) = 0) ∧ Fᴴ = F ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ)ᴴ = 1 ∧ IsUnit T.det ∧ IsUnit (Q * T⁻¹ * Qᴴ).det ∧
      (LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
        LinearMap.ker ((R * Dᴴ).toEuclideanLin.restrictScalars ℝ)).IsPosOn
          (T.toEuclideanLin.restrictScalars ℝ) ∧
      R ≠ 1 ∧ Q' ≠ 0 ∧ (1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) ≠ F ∧
      D * g * R * (D * g * R)ᴴ ≠ 0 := by
  intro D Q' g R Q F T
  have hM : D * g * R * Dᴴ = !![1, 0, 0; 0, 0, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, g, R, Matrix.mul_apply, Fin.sum_univ_succ]
    all_goals norm_num
  have hT : T = !![2, 0, 0; 0, 3, 1; 0, 1, 2] := by
    change (1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) + D * R * Dᴴ +
      Qᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Q = _
    rw [hM, Matrix.mul_one, Matrix.one_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, R, Q, F, Matrix.mul_apply, Fin.sum_univ_succ, vecHead, vecTail, Function.swap,
        Matrix.vecMul, dotProduct] <;>
        norm_num
  have hTi : (!![2, 0, 0; 0, 3, 1; 0, 1, 2] : Matrix (Fin 3) (Fin 3) ℝ) *
      !![1 / 2, 0, 0; 0, 2 / 5, -1 / 5; 0, -1 / 5, 3 / 5] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have hTinv : T⁻¹ = !![1 / 2, 0, 0; 0, 2 / 5, -1 / 5; 0, -1 / 5, 3 / 5] := by
    rw [hT]
    exact Matrix.inv_eq_right_inv hTi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Matrix.conjTranspose_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Q', g, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Q', g, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  · ext i j
    fin_cases i
    fin_cases j <;> simp [Q', g, R, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  · intro y hy
    have h0 := congrFun hy 0
    simp [Q', g, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0
    ext i
    fin_cases i <;> simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> linarith
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [R]
  · intro v _
    have hQD : Q * D = 0 := by
      ext i j
      fin_cases i
      fin_cases j <;> simp [Q, D, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [Matrix.mulVec_mulVec, hQD, Matrix.zero_mulVec]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [F]
  · rw [hT]
    exact Matrix.isUnit_det_of_right_inverse hTi
  · rw [hTinv]
    have hS : Q * (!![1 / 2, 0, 0; 0, 2 / 5, -1 / 5; 0, -1 / 5, 3 / 5] : Matrix (Fin 3) (Fin 3) ℝ) *
        Qᴴ = !![2 / 5] := by
      ext i j
      fin_cases i
      fin_cases j
      simp [Q, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [hS, Matrix.det_fin_one_of]
    exact isUnit_iff_ne_zero.2 (by norm_num)
  · intro x _ hx
    have hx2 := real_inner_self_pos.2 hx
    rw [LinearMap.restrictScalars_apply, hT]
    simp only [PiLp.inner_apply, Fin.sum_univ_three, toLpLin_apply, Matrix.mulVec,
      dotProduct, RCLike.inner_apply, conj_trivial] at hx2 ⊢
    simp
    nlinarith [sq_nonneg (x.ofLp 1 + x.ofLp 2), sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 0)]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [R] at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Q'] at h00
  · rw [hM]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [F, Matrix.mul_apply, Fin.sum_univ_succ] at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [D, g, R, Matrix.mul_apply, Fin.sum_univ_succ] at h00
    norm_num at h00

/-- info:
'Matrix.constrainedGreen_ker_inf_ker_pullbackGaugeForm_eq_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms constrainedGreen_ker_inf_ker_pullbackGaugeForm_eq_witness

end Matrix
