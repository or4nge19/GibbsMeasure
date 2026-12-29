/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.OperatorSymmetry

/-!
# The determinant symmetries of the coarse block operator at complex connections

FBM1's signed quotient `δZ(A)/δZ(0) = exp ∑_X (E^d(X, A) - E^d(X, 0))`
(`ChamberDirac.div_eq_exp_sum_symmetrizedTerm_sub`) takes two determinant symmetries of
`δZ = det (D_k + c P_L)` as premises:
* charge conjugation, `δZ(-A) = δZ(A)`;
* reality, `conj δZ(Ā) = δZ(A)`.

This file proves both at complex connections.
* `det_coarseOperatorC_inv_add_smul`: charge conjugation, `B ↦ -B`, i.e. `z ↦ z⁻¹`, `ψ ↦ ψ⁻¹`
  and the inverse phases of the `L`-block mean. It uses `coarseOperatorC_inv_eq`,
  `transpose_blockMeanUnits` and the commutation of the means with `1 ⊗ V`.
* `det_coarseOperatorC_conj_add_smul`: reality, `B ↦ B̄`, i.e. `z ↦ conj z` and the conjugate
  phases. It uses `coarseOperatorC_conj_eq`, the conjugate block mean
  (`map_conj_blockMeanUnits`) and `RingHom.map_det`.

The determinant identities they rest on are `Matrix.det_mul_transpose_mul_eq` and
`Matrix.det_mul_map_conj_mul_eq`: a similarity by `U` with `U U' = 1` keeps the determinant of a
transpose and conjugates the determinant of a conjugate.

## References

* FBM1: *Chamber fermion locality and local integration*, Proposition 6.1
  (local-determinant-quotient) and §4.3.
* NLM1: *Nonlinear renormalization step*, Proposition 7.1 and §9 (`δZ_k(B)/δZ_k(0)`).
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac
open scoped Kronecker

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A similarity by `U` with `U U' = 1` keeps the determinant of a transpose. -/
theorem det_mul_transpose_mul_eq {U U' A : Matrix m m ℂ} (hU : U * U' = 1) :
    (U * Aᵀ * U').det = A.det := by
  rw [det_mul, det_mul, det_transpose,
    show U.det * A.det * U'.det = A.det * (U * U').det by rw [det_mul]; ring, hU, det_one,
    mul_one]

/-- A similarity by `U` with `U U' = 1` conjugates the determinant of the conjugate matrix. -/
theorem det_mul_map_conj_mul_eq {U U' A : Matrix m m ℂ} (hU : U * U' = 1) :
    (U * A.map (starRingEnd ℂ) * U').det = starRingEnd ℂ A.det := by
  rw [det_mul, det_mul, RingHom.map_det, RingHom.mapMatrix_apply,
    show U.det * (A.map (starRingEnd ℂ)).det * U'.det =
      (A.map (starRingEnd ℂ)).det * (U * U').det by rw [det_mul]; ring, hU, det_one, mul_one]

end Matrix

namespace AffineSignedPerm

variable {V B s : Type*} [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype s] [DecidableEq s]

omit [DecidableEq V] [Fintype s] in
/-- The complex block mean at the conjugate phases is the conjugate block mean. -/
theorem map_conj_blockMeanUnits (β : V → B) (ψ ψ₂ : V → ℂˣ)
    (hψ₂ : ∀ v, (ψ₂ v : ℂ) = starRingEnd ℂ (ψ v)) :
    (blockMeanUnits (s := s) β ψ).map (starRingEnd ℂ) = blockMeanUnits β ψ₂ := by
  ext a b
  simp only [map_apply, blockMeanUnits_apply]
  split_ifs
  · rw [map_mul, map_mul, map_inv₀, map_natCast, Units.val_inv_eq_inv_val,
      Units.val_inv_eq_inv_val, map_inv₀, hψ₂, hψ₂]
  · exact map_zero _

end AffineSignedPerm

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  {s B : Type*} [Fintype s] [DecidableEq s] [Fintype B] [DecidableEq B]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) (β : X → B) (η b μ : ℝ)
  (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
  (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)

include hw in
/-- **Charge conjugation of `δZ`** (FBM1: `δZ(-A) = δZ(A)`): for the coarse operator with the
`L`-block mean `P_L(ψ_L) = blockMeanUnits π ψ_L` of the coarse sites,
`det (D_k(z⁻¹, ψ⁻¹) + c P_L(ψ_L⁻¹)) = det (D_k(z, ψ) + c P_L(ψ_L))`. -/
theorem det_coarseOperatorC_inv_add_smul (hη : η ≠ 0) {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hγV : ∀ ν, V * (-(γ ν)ᵀ) * V' = γ ν) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v : X × SignedPerm (Fin (n + 1)) | β v.1 = e} = N) {Bc : Type*}
    [DecidableEq Bc] (π : B → Bc) (ψL : B → ℂˣ) (c : ℂ) :
    (coarseOperatorC p γ w ρ β η b μ z⁻¹ ψ⁻¹ +
        c • blockMeanUnits (s := s) π fun v ↦ (ψL v)⁻¹).det =
      (coarseOperatorC p γ w ρ β η b μ z ψ + c • blockMeanUnits (s := s) π ψL).det := by
  have hU : ((1 : Matrix B B ℂ) ⊗ₖ V) * ((1 : Matrix B B ℂ) ⊗ₖ V') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one]
  have hP : blockMeanUnits (s := s) π (fun v ↦ (ψL v)⁻¹) =
      ((1 : Matrix B B ℂ) ⊗ₖ V) * (blockMeanUnits (s := s) π ψL)ᵀ *
        ((1 : Matrix B B ℂ) ⊗ₖ V') := by
    rw [transpose_blockMeanUnits, kronecker_one_mul_blockMeanUnits, Matrix.mul_assoc, hU,
      Matrix.mul_one]
  have key : coarseOperatorC p γ w ρ β η b μ z⁻¹ ψ⁻¹ +
        c • blockMeanUnits (s := s) π (fun v ↦ (ψL v)⁻¹) =
      ((1 : Matrix B B ℂ) ⊗ₖ V) * (coarseOperatorC p γ w ρ β η b μ z ψ +
        c • blockMeanUnits (s := s) π ψL)ᵀ * ((1 : Matrix B B ℂ) ⊗ₖ V') := by
    rw [coarseOperatorC_inv_eq p γ w ρ β η b μ hw z ψ hη hV hγV hN0 hN, hP, transpose_add,
      transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [key]
  exact det_mul_transpose_mul_eq hU

include hw in
/-- **Reality of `δZ`** (FBM1: `conj δZ(Ā) = δZ(A)`): for a real coefficient `c`,
`det (D_k(conj z, conj ψ) + c P_L(conj ψ_L)) = conj det (D_k(z, ψ) + c P_L(ψ_L))`. -/
theorem det_coarseOperatorC_conj_add_smul (hη : η ≠ 0) {ψ₂ : X → ℂˣ}
    (hψ₂ : ∀ x, (ψ₂ x : ℂ) = starRingEnd ℂ (ψ x)) {W W' : Matrix s s ℂ} (hW : W * W' = 1)
    (hγW : ∀ ν, W * (γ ν).map (starRingEnd ℂ) * W' = γ ν) {Bc : Type*} [DecidableEq Bc]
    (π : B → Bc) (ψL ψL₂ : B → ℂˣ) (hψL₂ : ∀ v, (ψL₂ v : ℂ) = starRingEnd ℂ (ψL v)) (c : ℝ) :
    (coarseOperatorC p γ w ρ β η b μ (fun l ↦ starRingEnd ℂ (z l)) ψ₂ +
        (c : ℂ) • blockMeanUnits (s := s) π ψL₂).det =
      starRingEnd ℂ (coarseOperatorC p γ w ρ β η b μ z ψ +
        (c : ℂ) • blockMeanUnits (s := s) π ψL).det := by
  have hU : ((1 : Matrix B B ℂ) ⊗ₖ W) * ((1 : Matrix B B ℂ) ⊗ₖ W') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hW, one_kronecker_one]
  have hP : blockMeanUnits (s := s) π ψL₂ =
      ((1 : Matrix B B ℂ) ⊗ₖ W) * (blockMeanUnits (s := s) π ψL).map (starRingEnd ℂ) *
        ((1 : Matrix B B ℂ) ⊗ₖ W') := by
    rw [map_conj_blockMeanUnits π ψL ψL₂ hψL₂, kronecker_one_mul_blockMeanUnits, Matrix.mul_assoc,
      hU, Matrix.mul_one]
  have hc : ((c : ℂ) • blockMeanUnits (s := s) π ψL).map (starRingEnd ℂ) =
      (c : ℂ) • (blockMeanUnits (s := s) π ψL).map (starRingEnd ℂ) := by
    ext a b
    simp [Complex.conj_ofReal]
  have key : coarseOperatorC p γ w ρ β η b μ (fun l ↦ starRingEnd ℂ (z l)) ψ₂ +
        (c : ℂ) • blockMeanUnits (s := s) π ψL₂ =
      ((1 : Matrix B B ℂ) ⊗ₖ W) * (coarseOperatorC p γ w ρ β η b μ z ψ +
        (c : ℂ) • blockMeanUnits (s := s) π ψL).map (starRingEnd ℂ) *
          ((1 : Matrix B B ℂ) ⊗ₖ W') := by
    rw [coarseOperatorC_conj_eq p γ w ρ β η b μ hw z ψ hη hψ₂ hW hγW, hP, Matrix.map_add _
      (map_add _), hc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [key]
  exact det_mul_map_conj_mul_eq hU

end AffineSignedPerm
