/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Hölder quotients of vector fields as matrices

For a type `Q` of pairs of sites with endpoints `fst q`, `snd q : V`, scales `D q > 0` and phases
`U q`, the **Hölder quotient** of a field `v : V × s → 𝕜` (`s` the spin or colour components) is

  `(δ v)(q, ·) = (U q • v(snd q, ·) - v(fst q, ·)) / D q`

(`Matrix.holderQuotient`, a matrix from `V × s` to `Q × s`). The phases are **operators**: `U q`
lies in any `R` acting on the component vectors `s → 𝕜` as matrices (`Matrix.HolderPhase`, with
`𝕜` determined by `R`). Two instances:

* **scalar phases** `R = 𝕜` (`Matrix.holderQuotient_apply_of_scalar`): FBM1's covariant short
  quotient `δ_{α,A}` for `D = d_X^α` and `U = U_A` the path phases, and RN1's quotient of the last
  bond for `Q = V`, `snd x = x^{(l)}` and `D = η^α`;
* **operator phases** `R = Matrix s s 𝕜`: the transported quotient
  `|x′ - x|^{-α} (R(U(Γ_{x,x′})) f(x′) - f(x))` of T. Bałaban, CMP 99 (1985), 389, (3.40), with
  `R(U) = Ad U` acting on the colour components.

Its products with matrices and vectors are `Matrix.holderQuotient_mul_apply_toMatrix` and
`Matrix.holderQuotient_mulVec_apply_toMatrix`. For scalar phases they read
`Matrix.holderQuotient_mul_apply`, `Matrix.holderQuotient_mulVec_apply`; changing the phases
changes the quotient by the evaluation at the second point weighted by `(U - U')/D`
(`Matrix.holderQuotient_sub_holderQuotient_mul_apply`).

**Small perturbations** (the matrix perturbation step of the Hölder bound of FBM1 Proposition 3.2,
QED3.tex 31a47c5 `prop:small-connection-inverse` l.7164–7173). In row norms weighted by
`w` on the sites and `w'` from the pairs (`w' ≤ w' w`, and `w'(q, b) ≤ K w(snd q, b)`), if
`‖V‖_w ‖F⁻¹‖_w ≤ 1/2` and `|U - 1| ≤ θ D` then
`‖δ_U (F + V)⁻¹‖_{w'} ≤ 2 ‖δ_1 F⁻¹‖_{w'} + 2 θ K ‖F⁻¹‖_w`
(`Matrix.weightedRowNorm_holderQuotient_mul_inv_add_le`): the resolvent identity
`(F + V)⁻¹ = F⁻¹ - F⁻¹ V (F + V)⁻¹` for the first term and the evaluation at the second point for
the change of phases.

## References

* FBM1: *Chamber fermion locality and local integration*, §1 (the short quotients and the row
  norms) and §3.2, Proposition 3.2.
-/

@[expose] public section

open Finset
open scoped NNReal

namespace Matrix

variable {Q V s n 𝕜 R : Type*} [DecidableEq V] [DecidableEq s] [RCLike 𝕜]

/-- **The phases of a Hölder quotient**: elements of `R` act on the component vectors `s → 𝕜` as
the matrices `toMatrix u`. The field `𝕜` is an `outParam`, determined by `R`, so that a scalar
phase function fixes the field of the quotient: scalars (`R = 𝕜`, `toMatrix c = c • 1`,
`Matrix.HolderPhase.scalar`) and operators (`R = Matrix s s 𝕜`, `Matrix.HolderPhase.matrix`). -/
class HolderPhase (R s : Type*) (𝕜 : outParam Type*) [RCLike 𝕜] where
  /-- The matrix by which a phase acts on the component vectors. -/
  toMatrix : R → Matrix s s 𝕜

/-- **Scalar phases** act as multiples of the identity. -/
instance HolderPhase.scalar : HolderPhase 𝕜 s 𝕜 where
  toMatrix c := c • 1

/-- **Operator phases** act as themselves. -/
instance HolderPhase.matrix : HolderPhase (Matrix s s 𝕜) s 𝕜 where
  toMatrix u := u

@[simp]
theorem HolderPhase.toMatrix_scalar (c : 𝕜) : HolderPhase.toMatrix (s := s) c = c • 1 :=
  rfl

/-- **Operators on the Euclidean space of the components** act by their matrices in the standard
basis, `toMatrix T σ τ = (T e_τ)_σ`. -/
instance HolderPhase.euclidean :
    HolderPhase (EuclideanSpace 𝕜 s →L[𝕜] EuclideanSpace 𝕜 s) s 𝕜 where
  toMatrix T := of fun σ τ ↦ T (EuclideanSpace.single τ 1) σ

/-- **Unitary operators** on the Euclidean space of the components act through their operators
(the transports `R(U(Γ)) = Ad U(Γ)` of CMP 99 (1985), 389, (3.40), `Matrix.conjUnitary`). -/
instance HolderPhase.unitaryEuclidean [Fintype s] :
    HolderPhase (unitary (EuclideanSpace 𝕜 s →L[𝕜] EuclideanSpace 𝕜 s)) s 𝕜 where
  toMatrix u := HolderPhase.toMatrix (u : EuclideanSpace 𝕜 s →L[𝕜] EuclideanSpace 𝕜 s)

@[simp]
theorem HolderPhase.toMatrix_unitaryEuclidean [Fintype s]
    (u : unitary (EuclideanSpace 𝕜 s →L[𝕜] EuclideanSpace 𝕜 s)) :
    HolderPhase.toMatrix (s := s) u =
      HolderPhase.toMatrix (s := s) (u : EuclideanSpace 𝕜 s →L[𝕜] EuclideanSpace 𝕜 s) :=
  rfl

/-- **An operator phase acts on a component vector as the operator**:
`toMatrix T *ᵥ v = T v`. -/
theorem HolderPhase.toMatrix_euclidean_mulVec [Fintype s]
    (T : EuclideanSpace 𝕜 s →L[𝕜] EuclideanSpace 𝕜 s) (v : s → 𝕜) (σ : s) :
    (HolderPhase.toMatrix T *ᵥ v) σ = T (WithLp.toLp 2 v) σ := by
  have hv : WithLp.toLp 2 v = ∑ τ, v τ • EuclideanSpace.single τ (1 : 𝕜) := by
    ext σ'
    simp [Pi.single_apply]
  rw [hv, map_sum]
  simp [HolderPhase.toMatrix, mulVec, dotProduct, mul_comm]

omit [DecidableEq s] in
@[simp]
theorem HolderPhase.toMatrix_matrix (u : Matrix s s 𝕜) : HolderPhase.toMatrix u = u :=
  rfl

/-- **The Hölder quotient** `(δ v)(q, ·) = (U q v(snd q, ·) - v(fst q, ·)) / D q` of fields over
`V × s` along the pairs `q : Q`, with scales `D` (FBM1: `D = d_X^α`) and phases `U q` acting on the
component vectors (`HolderPhase.toMatrix`). -/
noncomputable def holderQuotient [HolderPhase R s 𝕜] (fst snd : Q → V) (D : Q → ℝ)
    (U : Q → R) : Matrix (Q × s) (V × s) 𝕜 :=
  of fun q b ↦ ((if b.1 = snd q.1 then HolderPhase.toMatrix (U q.1) q.2 b.2 else 0) -
    (if b = (fst q.1, q.2) then 1 else 0)) / (D q.1 : 𝕜)

/-- **Scalar phases** (the scalar case of the definition): the entry is
`((U q if b = (snd q, σ)) - (1 if b = (fst q, σ))) / D q`. -/
theorem holderQuotient_apply_of_scalar (fst snd : Q → V) (D : Q → ℝ) (U : Q → 𝕜) (q : Q × s)
    (b : V × s) :
    holderQuotient (s := s) fst snd D U q b =
      ((if b = (snd q.1, q.2) then U q.1 else 0) - (if b = (fst q.1, q.2) then 1 else 0)) /
        (D q.1 : 𝕜) := by
  obtain ⟨x, τ⟩ := b
  simp only [holderQuotient, of_apply, HolderPhase.toMatrix_scalar, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hx : x = snd q.1
  · by_cases hτ : τ = q.2
    · simp [hx, hτ]
    · simp [hx, hτ, Ne.symm hτ]
  · simp [hx]

/-- **The Hölder quotient of the columns of a matrix, operator phases**:
`(δ_U A)(q, b) = ((U q *ᵥ A(snd q, ·)(b)) - A(fst q, ·)(b)) / D q` at the component `q.2`. -/
theorem holderQuotient_mul_apply_toMatrix [Fintype V] [Fintype s] [HolderPhase R s 𝕜]
    (fst snd : Q → V) (D : Q → ℝ) (U : Q → R) (A : Matrix (V × s) n 𝕜) (q : Q × s) (b : n) :
    (holderQuotient (s := s) fst snd D U * A) q b =
      ((HolderPhase.toMatrix (U q.1) *ᵥ fun τ ↦ A (snd q.1, τ) b) q.2 - A (fst q.1, q.2) b) /
        (D q.1 : 𝕜) := by
  have hsplit : ∀ x : V × s, holderQuotient (s := s) fst snd D U q x * A x b =
      (if x.1 = snd q.1 then HolderPhase.toMatrix (U q.1) q.2 x.2 * A x b / D q.1 else 0) -
        (if x = (fst q.1, q.2) then A x b / D q.1 else 0) := fun x ↦ by
    simp only [holderQuotient, of_apply]
    split_ifs <;> ring
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun x _ ↦ hsplit x, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), sub_div, mulVec, dotProduct,
    Finset.sum_div, Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_eq_single (snd q.1) (fun v _ hv ↦ Finset.sum_eq_zero fun τ _ ↦ ite_eq_right hv)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  exact Finset.sum_congr rfl fun τ _ ↦ ite_eq_left rfl

/-- **The Hölder quotient of a vector, operator phases.** -/
theorem holderQuotient_mulVec_apply_toMatrix [Fintype V] [Fintype s] [HolderPhase R s 𝕜]
    (fst snd : Q → V) (D : Q → ℝ) (U : Q → R) (v : V × s → 𝕜) (q : Q × s) :
    (holderQuotient (s := s) fst snd D U *ᵥ v) q =
      ((HolderPhase.toMatrix (U q.1) *ᵥ fun τ ↦ v (snd q.1, τ)) q.2 - v (fst q.1, q.2)) /
        (D q.1 : 𝕜) := by
  have h := holderQuotient_mul_apply_toMatrix fst snd D U (of fun x (_ : Unit) ↦ v x) q ()
  simpa [Matrix.mul_apply, mulVec, dotProduct] using h

variable [Fintype V] [Fintype s]

/-- The Hölder quotient of the columns of a matrix. -/
theorem holderQuotient_mul_apply (fst snd : Q → V) (D : Q → ℝ) (U : Q → 𝕜)
    (A : Matrix (V × s) n 𝕜) (q : Q × s) (b : n) :
    (holderQuotient (s := s) fst snd D U * A) q b =
      (U q.1 * A (snd q.1, q.2) b - A (fst q.1, q.2) b) / (D q.1 : 𝕜) := by
  simp only [holderQuotient_apply_of_scalar, Matrix.mul_apply, sub_div, sub_mul, sum_sub_distrib,
    ite_div, zero_div, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  ring

/-- The Hölder quotient of a vector (scalar phases). -/
theorem holderQuotient_mulVec_apply (fst snd : Q → V) (D : Q → ℝ) (U : Q → 𝕜)
    (v : V × s → 𝕜) (q : Q × s) :
    (holderQuotient (s := s) fst snd D U *ᵥ v) q =
      (U q.1 * v (snd q.1, q.2) - v (fst q.1, q.2)) / (D q.1 : 𝕜) := by
  simp only [holderQuotient_apply_of_scalar, mulVec, dotProduct, sub_div, sub_mul,
    sum_sub_distrib, ite_div, zero_div, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  ring

/-- **Changing the phases** changes the Hölder quotient by the evaluation at the second point,
weighted by `(U - U') / D`. -/
theorem holderQuotient_sub_holderQuotient_mul_apply (fst snd : Q → V) (D : Q → ℝ)
    (U U' : Q → 𝕜) (A : Matrix (V × s) n 𝕜) (q : Q × s) (b : n) :
    ((holderQuotient (s := s) fst snd D U - holderQuotient (s := s) fst snd D U') * A) q b =
      (U q.1 - U' q.1) * A (snd q.1, q.2) b / (D q.1 : 𝕜) := by
  rw [Matrix.sub_mul, Matrix.sub_apply, holderQuotient_mul_apply, holderQuotient_mul_apply]
  ring

/-- **The Hölder quotient of a product with a cutoff**: for a diagonal `d` of the sites,
`δ_U (d A) = d(snd) δ_U A + ((d(snd) - d(fst)) / D) A(fst)` (the product rule of the quotient). -/
theorem holderQuotient_mul_diagonal_mul_apply (fst snd : Q → V) (D : Q → ℝ) (U : Q → 𝕜)
    (c : V → 𝕜) (A : Matrix (V × s) n 𝕜) (q : Q × s) (b : n) :
    (holderQuotient (s := s) fst snd D U * (diagonal (fun a : V × s ↦ c a.1) * A)) q b =
      c (snd q.1) * (holderQuotient (s := s) fst snd D U * A) q b +
        (c (snd q.1) - c (fst q.1)) / (D q.1 : 𝕜) * A (fst q.1, q.2) b := by
  rw [holderQuotient_mul_apply, holderQuotient_mul_apply, diagonal_mul, diagonal_mul]
  ring

/-- **Gauge covariance of the Hölder quotient**: for phases `c` without zeros,
`δ_U (c A) = c(fst) δ_{U c(snd)/c(fst)} A`. -/
theorem holderQuotient_mul_diagonal_mul [Fintype Q] [DecidableEq Q] (fst snd : Q → V) (D : Q → ℝ)
    (U : Q → 𝕜) {c : V → 𝕜}
    (hc : ∀ v, c v ≠ 0) (A : Matrix (V × s) n 𝕜) :
    holderQuotient (s := s) fst snd D U * (diagonal (fun a : V × s ↦ c a.1) * A) =
      diagonal (fun q : Q × s ↦ c (fst q.1)) *
        (holderQuotient (s := s) fst snd D (fun q ↦ U q * c (snd q) / c (fst q)) * A) := by
  ext q b
  rw [holderQuotient_mul_apply, diagonal_mul, diagonal_mul, diagonal_mul, holderQuotient_mul_apply]
  field_simp [hc (fst q.1)]

/-! ### Small perturbations -/

section Perturbation

variable [Fintype Q] {w : V × s → V × s → ℝ≥0} {w' : Q × s → V × s → ℝ≥0}

/-- **The change of phases in the weighted row norm**: if `|U - U'| ≤ θ D` on the pairs and
`w'(q, b) ≤ K w(snd q, b)`, then `‖(δ_U - δ_{U'}) A‖_{w'} ≤ θ K ‖A‖_w`. -/
theorem weightedRowNorm_holderQuotient_sub_mul_le {fst snd : Q → V} {D : Q → ℝ}
    (hD : ∀ q, 0 < D q) {U U' : Q → 𝕜} {θ K : ℝ≥0}
    (hU : ∀ q, ‖U q - U' q‖ ≤ θ * D q)
    (hK : ∀ q b, w' q b ≤ K * w (snd q.1, q.2) b) (A : Matrix (V × s) (V × s) 𝕜) :
    weightedRowNorm w' ((holderQuotient (s := s) fst snd D U -
        holderQuotient (s := s) fst snd D U') * A) ≤ θ * K * weightedRowNorm w A := by
  refine weightedRowNorm_le_iff.2 fun q ↦ ?_
  have hentry : ∀ b, ‖((holderQuotient (s := s) fst snd D U -
      holderQuotient (s := s) fst snd D U') * A) q b‖₊ ≤ θ * ‖A (snd q.1, q.2) b‖₊ :=
    fun b ↦ by
    rw [holderQuotient_sub_holderQuotient_mul_apply, ← NNReal.coe_le_coe, coe_nnNorm,
      NNReal.coe_mul, coe_nnNorm, norm_div, norm_mul, RCLike.norm_ofReal, abs_of_pos (hD q.1),
      div_le_iff₀ (hD q.1)]
    calc ‖U q.1 - U' q.1‖ * ‖A (snd q.1, q.2) b‖ ≤ θ * D q.1 * ‖A (snd q.1, q.2) b‖ :=
          mul_le_mul_of_nonneg_right (hU q.1) (norm_nonneg _)
      _ = θ * ‖A (snd q.1, q.2) b‖ * D q.1 := by ring
  calc ∑ b, w' q b * ‖((holderQuotient (s := s) fst snd D U -
        holderQuotient (s := s) fst snd D U') * A) q b‖₊
      ≤ ∑ b, K * w (snd q.1, q.2) b * (θ * ‖A (snd q.1, q.2) b‖₊) :=
        sum_le_sum fun b _ ↦ mul_le_mul' (hK q b) (hentry b)
    _ = θ * K * ∑ b, w (snd q.1, q.2) b * ‖A (snd q.1, q.2) b‖₊ := by
        rw [mul_sum]
        exact sum_congr rfl fun b _ ↦ by ring
    _ ≤ θ * K * weightedRowNorm w A := mul_le_mul_of_nonneg_left (sum_le_weightedRowNorm _) zero_le

/-- **The product rule in the weighted row norm**: if `|c| ≤ 1`, `|c(snd) - c(fst)| ≤ θ D` and
`w'(q, b) ≤ w(fst q, b)`, then `‖δ_U (c A)‖_{w'} ≤ ‖δ_U A‖_{w'} + θ ‖A‖_w`. -/
theorem weightedRowNorm_holderQuotient_mul_diagonal_mul_le {fst snd : Q → V} {D : Q → ℝ}
    (hD : ∀ q, 0 < D q) (U : Q → 𝕜) {c : V → 𝕜} (hc : ∀ v, ‖c v‖ ≤ 1) {θ : ℝ≥0}
    (hθ : ∀ q, ‖c (snd q) - c (fst q)‖ ≤ θ * D q) (hw' : ∀ q b, w' q b ≤ w (fst q.1, q.2) b)
    (A : Matrix (V × s) (V × s) 𝕜) :
    weightedRowNorm w' (holderQuotient (s := s) fst snd D U *
        (diagonal (fun a : V × s ↦ c a.1) * A)) ≤
      weightedRowNorm w' (holderQuotient (s := s) fst snd D U * A) + θ * weightedRowNorm w A := by
  refine weightedRowNorm_le_iff.2 fun q ↦ ?_
  have hentry : ∀ b, ‖(holderQuotient (s := s) fst snd D U *
      (diagonal (fun a : V × s ↦ c a.1) * A)) q b‖₊ ≤
        ‖(holderQuotient (s := s) fst snd D U * A) q b‖₊ + θ * ‖A (fst q.1, q.2) b‖₊ := fun b ↦ by
    rw [holderQuotient_mul_diagonal_mul_apply, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_add,
      NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc _)
    · rw [norm_mul, norm_div, RCLike.norm_ofReal, abs_of_pos (hD q.1)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_le_iff₀ (hD q.1)]
      exact hθ q.1
  calc ∑ b, w' q b * ‖(holderQuotient (s := s) fst snd D U *
        (diagonal (fun a : V × s ↦ c a.1) * A)) q b‖₊
      ≤ ∑ b, (w' q b * ‖(holderQuotient (s := s) fst snd D U * A) q b‖₊ +
          θ * (w (fst q.1, q.2) b * ‖A (fst q.1, q.2) b‖₊)) :=
        sum_le_sum fun b _ ↦ by
          calc w' q b * ‖(holderQuotient (s := s) fst snd D U *
                (diagonal (fun a : V × s ↦ c a.1) * A)) q b‖₊
              ≤ w' q b * (‖(holderQuotient (s := s) fst snd D U * A) q b‖₊ +
                  θ * ‖A (fst q.1, q.2) b‖₊) := mul_le_mul_of_nonneg_left (hentry b) zero_le
            _ ≤ _ := by
                rw [mul_add]
                refine add_le_add le_rfl ?_
                rw [mul_left_comm]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw' q b) zero_le)
                  zero_le
    _ = ∑ b, w' q b * ‖(holderQuotient (s := s) fst snd D U * A) q b‖₊ +
          θ * ∑ b, w (fst q.1, q.2) b * ‖A (fst q.1, q.2) b‖₊ := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add (sum_le_weightedRowNorm q)
        (mul_le_mul_of_nonneg_left (sum_le_weightedRowNorm _) zero_le)

/-- **The perturbation step of the Hölder bound of FBM1 Proposition 3.2, abstract form**
(QED3.tex 31a47c5 `prop:small-connection-inverse` l.7164–7173,
`N_γ(δ_{α,B} F_y(B)⁻¹) ≤ 18 a'`; NOT the source statement: abstract matrices `F`, `V` over
`V × s`, abstract weights and pair phases, in place of FBM1's `F_y(0)`, `F_y(B) - F_y(0)`, `N_γ`
and `U_B`; the carrier instance at `k ≥ 1` is the reduction
`AffineSignedPerm.exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_small`,
Divergences DEF-W111-SCALE (13)): for a perturbation `V` of `F` with `‖V‖_w ‖F⁻¹‖_w ≤ 1/2`,
weights with `w' ≤ w' w`, `w ≤ w w`, `w'(q, b) ≤ K w(snd q, b)` and phases with
`|U - 1| ≤ θ D`, `‖δ_U (F + V)⁻¹‖_{w'} ≤ 2 ‖δ_1 F⁻¹‖_{w'} + 2 θ K ‖F⁻¹‖_w`. -/
theorem weightedRowNorm_holderQuotient_mul_inv_add_le (hw0 : ∀ i j, w i j ≠ 0)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) (hw' : ∀ q b c, w' q c ≤ w' q b * w b c)
    {fst snd : Q → V} {D : Q → ℝ} (hD : ∀ q, 0 < D q) {U : Q → 𝕜} {θ K : ℝ≥0}
    (hU : ∀ q, ‖U q - 1‖ ≤ θ * D q) (hK : ∀ q b, w' q b ≤ K * w (snd q.1, q.2) b)
    {F V : Matrix (V × s) (V × s) 𝕜} (hF : IsUnit F.det)
    (hV : weightedRowNorm w V * weightedRowNorm w F⁻¹ ≤ 1 / 2) :
    IsUnit (F + V).det ∧
      weightedRowNorm w' (holderQuotient (s := s) fst snd D U * (F + V)⁻¹) ≤
        2 * weightedRowNorm w' (holderQuotient (s := s) fst snd D (1 : Q → 𝕜) * F⁻¹) +
          2 * θ * K * weightedRowNorm w F⁻¹ := by
  have hFu : IsUnit F := (isUnit_iff_isUnit_det F).2 hF
  obtain ⟨hFV, hN⟩ := isUnit_add_and_weightedRowNorm_ringInverse_add_le hw0 hw hFu
    (C := weightedRowNorm w F⁻¹) (η := weightedRowNorm w V)
    (by rw [nonsing_inv_eq_ringInverse]) le_rfl hV
  rw [← nonsing_inv_eq_ringInverse] at hN
  have hFVd : IsUnit (F + V).det := (isUnit_iff_isUnit_det _).1 hFV
  refine ⟨hFVd, ?_⟩
  -- the resolvent identity `(F + V)⁻¹ = F⁻¹ - F⁻¹ V (F + V)⁻¹`
  have hres : (F + V)⁻¹ = F⁻¹ - F⁻¹ * V * (F + V)⁻¹ := by
    have h1 : F⁻¹ * (F + V) * (F + V)⁻¹ = F⁻¹ := by
      rw [Matrix.mul_assoc, mul_nonsing_inv _ hFVd, Matrix.mul_one]
    rw [Matrix.mul_add, nonsing_inv_mul _ hF, Matrix.add_mul, Matrix.one_mul] at h1
    exact eq_sub_of_add_eq h1
  set δ₁ := holderQuotient (s := s) fst snd D (1 : Q → 𝕜)
  set δU := holderQuotient (s := s) fst snd D U
  have e1 : δ₁ * (F + V)⁻¹ = δ₁ * F⁻¹ - δ₁ * F⁻¹ * (V * (F + V)⁻¹) := by
    conv_lhs => rw [hres]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
  have e : δU * (F + V)⁻¹ = δ₁ * F⁻¹ - δ₁ * F⁻¹ * (V * (F + V)⁻¹) +
      (δU - δ₁) * (F + V)⁻¹ := by
    rw [← e1, Matrix.sub_mul]
    abel
  rw [e]
  have h1 := weightedRowNorm_mul_le hw' (δ₁ * F⁻¹) (V * (F + V)⁻¹)
  have h2 := weightedRowNorm_mul_le hw V (F + V)⁻¹
  have h3 := weightedRowNorm_holderQuotient_sub_mul_le (fst := fst) (snd := snd) hD
    (U' := 1) (by simpa using hU) hK (F + V)⁻¹
  calc weightedRowNorm w' (δ₁ * F⁻¹ - δ₁ * F⁻¹ * (V * (F + V)⁻¹) + (δU - δ₁) * (F + V)⁻¹)
      ≤ weightedRowNorm w' (δ₁ * F⁻¹) +
          weightedRowNorm w' (δ₁ * F⁻¹) * (weightedRowNorm w V * (2 * weightedRowNorm w F⁻¹)) +
          θ * K * (2 * weightedRowNorm w F⁻¹) :=
        (weightedRowNorm_add_le.trans (add_le_add weightedRowNorm_sub_le le_rfl)).trans
          (add_le_add (add_le_add le_rfl (h1.trans (mul_le_mul_of_nonneg_left (h2.trans
            (mul_le_mul_of_nonneg_left hN zero_le)) zero_le)))
            (h3.trans (mul_le_mul_of_nonneg_left hN zero_le)))
    _ ≤ weightedRowNorm w' (δ₁ * F⁻¹) + weightedRowNorm w' (δ₁ * F⁻¹) * 1 +
          θ * K * (2 * weightedRowNorm w F⁻¹) := by
        gcongr
        calc weightedRowNorm w V * (2 * weightedRowNorm w F⁻¹)
            = 2 * (weightedRowNorm w V * weightedRowNorm w F⁻¹) := by ring
          _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hV zero_le
          _ = 1 := by rw [mul_one_div, div_self two_ne_zero]
    _ = 2 * weightedRowNorm w' (δ₁ * F⁻¹) + 2 * θ * K * weightedRowNorm w F⁻¹ := by ring

end Perturbation

end Matrix
