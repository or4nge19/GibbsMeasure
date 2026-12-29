/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.PenaltySchur
public import GibbsMeasure.Mathlib.Analysis.Matrix.SchurTest
public import GibbsMeasure.Model.LatticeGauge.Abelian.Landau
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedRightInverseBound

/-!
# The Gaussian block-spin step of Lie-algebra-valued gauge fields

On the torus `(ℤ/LN)^ι` (`d = #ι`) blocked to `(ℤ/N)^ι`, the double-contour block average
(`LatticeGauge.blockAverage`, T. Bałaban, CMP 109 (1987), (0.4)) has the logarithmic chart
`coarseLogC`, in the convention `U = exp (i h)`, whose derivative at the flat field along `h` is
`linearAverageC h` (`hasDerivAt_coarseLogC_smul_zero`). For every finite family `T : s → A` in a
C⋆-algebra `A` (for `A = M_n(ℂ)`, a real orthonormal basis of the Lie algebra of `SU(n)`, `s` its
index set) and every real coefficient field `x`, `linearAverageC` maps `∑ₐ x(·, a) Tₐ` to
`∑ₐ ((Q ⊗ₖ 1) x)(·, a) Tₐ`, `Q = Abelian.blockAverageMatrix ι L N`
(`linearAverageC_sum_smul_eq_sum_kronecker_mulVec_smul`). For `M ≥ M₀` the field `analytic` of
`IsBlockAverage L M₀ 𝓐` supplies a logarithmic chart on traceless fields with directional
derivative `linearAverageC`; this file proves the coefficient identity for finite families, and
the statement for an arbitrary member is
`LatticeGauge.IsBlockAverage.exists_log_inv_add_mul_inv_mul_le_penaltySchur`. No new average
is defined.

* `sum_sq_blockAverageMatrix_mulVec_le`: the Schur test on the row and column sums of the kernel
  of `Q` (`sum_abs_torusBlockAverage_single_le`, `sum_abs_torusBlockAverage_single_coarse_le`):
  `‖Q x‖² ≤ κ ‖x‖²`, `κ = R · d R`, `R = 2 (2 d L + 2 L)`.
* `inv_add_mul_inv_mul_dotProduct_le_dotProduct_penaltySchur_blockAverageMatrix`: **the
  Gaussian block-spin coercivity for the Lie-algebra fibre** — for every fine operator `A` on the
  real Lie-algebra coordinates of the link fields with `μ ‖x‖² ≤ ⟨x, A x⟩`, `μ > 0`, not
  necessarily symmetric, and every penalty `b > 0`, the coarse operator
  `Matrix.penaltySchur A (Q ⊗ₖ 1) b` has `(b⁻¹ + κ μ⁻¹)⁻¹ ‖v‖² ≤ ⟨v, D v⟩`.

The constant `κ` is a Schur-test upper bound for `‖Q‖²`; no particular fine gauge operator,
gauge-fixing construction or positive uniform `μ` is supplied here (the Landau-gauge form with a
proved `μ` is
`LatticeGauge.Abelian.inv_add_mul_inv_mul_le_penaltySchur_landauForm_blockAverageMatrix`).
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Kronecker

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- The entries of the abelian block average: `Q(c, l) = λ(c, l)`, the average of the unit field
on `l`. -/
theorem norm_blockAverageMatrix_apply (c : LatticeLink (ι → ZMod N) ι)
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    ‖Abelian.blockAverageMatrix ι L N c l‖ =
      |Abelian.torusBlockAverage L N (Pi.single l 1) c| := by
  rw [Real.norm_eq_abs, Abelian.blockAverageMatrix, LinearMap.toMatrix'_apply]

/-- **The abelian block average contracts with the Schur constant**:
`‖Q x‖² ≤ R · d R ‖x‖²`, `R = 2 (2 d L + 2 L)`. -/
theorem sum_sq_blockAverageMatrix_mulVec_le (x : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    ∑ c, (Abelian.blockAverageMatrix ι L N *ᵥ x) c ^ 2 ≤
      2 * (2 * Fintype.card ι * L + 2 * L) *
        (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))) * ∑ l, x l ^ 2 := by
  have hS := Matrix.sum_norm_sq_mulVec_le_of_row_col_sum_le
    (A := Abelian.blockAverageMatrix ι L N) (R := 2 * (2 * Fintype.card ι * L + 2 * L))
    (C := Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))) (by positivity)
    (fun c ↦ by
      simpa only [norm_blockAverageMatrix_apply] using
        sum_abs_torusBlockAverage_single_le (L := L) (N := N) c)
    (fun l ↦ by
      simpa only [norm_blockAverageMatrix_apply] using
        sum_abs_torusBlockAverage_single_coarse_le (L := L) (N := N) l) x
  simpa only [Real.norm_eq_abs, sq_abs] using hS

/-- **The Gaussian block-spin coercivity for the Lie-algebra fibre**: on the real coordinates
`LatticeLink × s → ℝ` of the link fields with values in a Lie algebra with an orthonormal basis
indexed by `s`, for every fine operator `A` with `μ ‖x‖² ≤ ⟨x, A x⟩`, `μ > 0`, and every
penalty `b > 0`, the coarse operator of the linearised double-contour average `Q ⊗ₖ 1` satisfies
`(b⁻¹ + κ μ⁻¹)⁻¹ ‖v‖² ≤ ⟨v, D v⟩`, `κ = R · d R`, `R = 2 (2 d L + 2 L)`. -/
theorem inv_add_mul_inv_mul_dotProduct_le_dotProduct_penaltySchur_blockAverageMatrix
    {s : Type*} [Fintype s] [DecidableEq s]
    {A : Matrix (LatticeLink (ι → ZMod (L * N)) ι × s) (LatticeLink (ι → ZMod (L * N)) ι × s) ℝ}
    {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hA : ∀ x, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (v : LatticeLink (ι → ZMod N) ι × s → ℝ) :
    (b⁻¹ + 2 * (2 * Fintype.card ι * L + 2 * L) *
        (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))) * μ⁻¹)⁻¹ * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (penaltySchur A (Abelian.blockAverageMatrix ι L N ⊗ₖ (1 : Matrix s s ℝ)) b *ᵥ v) := by
  have hK : ∀ x : LatticeLink (ι → ZMod (L * N)) ι → ℝ,
      RCLike.re (star (Abelian.blockAverageMatrix ι L N *ᵥ x) ⬝ᵥ
        (Abelian.blockAverageMatrix ι L N *ᵥ x)) ≤
      2 * (2 * Fintype.card ι * L + 2 * L) *
        (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))) *
          RCLike.re (star x ⬝ᵥ x) := fun x ↦ by
    rw [re_star_dotProduct_self, re_star_dotProduct_self]
    simpa only [Real.norm_eq_abs, sq_abs] using sum_sq_blockAverageMatrix_mulVec_le x
  have hA' : ∀ x, μ * RCLike.re (star x ⬝ᵥ x) ≤ RCLike.re (star x ⬝ᵥ (A *ᵥ x)) := fun x ↦ by
    simpa only [star_trivial, RCLike.re_to_real] using hA x
  have H := inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec hb hμ
    (by positivity) hA' (re_star_dotProduct_kronecker_one_mulVec_le hK) v
  simpa only [star_trivial, RCLike.re_to_real] using H

/-- **The linearised double-contour average in Lie-algebra coordinates**: for every family
`T : s → A` in a C⋆-algebra and real coordinates `x`, `linearAverageC` of `∑ₐ x(·, a) Tₐ` is
`∑ₐ ((Q ⊗ₖ 1) x)(·, a) Tₐ`, `Q = Abelian.blockAverageMatrix ι L N`. -/
theorem linearAverageC_sum_smul_eq_sum_kronecker_mulVec_smul {A : Type*} [CStarAlgebra A]
    {s : Type*} [Fintype s] [DecidableEq s] (T : s → A)
    (x : LatticeLink (ι → ZMod (L * N)) ι × s → ℝ) (c : LatticeLink (ι → ZMod N) ι) :
    linearAverageC L N (fun l ↦ ∑ a, x (l, a) • T a) c =
      ∑ a, ((Abelian.blockAverageMatrix ι L N ⊗ₖ (1 : Matrix s s ℝ)) *ᵥ x) (c, a) • T a := by
  have happ : ∀ a, ((Abelian.blockAverageMatrix ι L N ⊗ₖ (1 : Matrix s s ℝ)) *ᵥ x) (c, a) =
      ∑ l, Abelian.torusBlockAverage L N (Pi.single l 1) c * x (l, a) := fun a ↦ by
    simp only [mulVec, dotProduct, kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Abelian.blockAverageMatrix, LinearMap.toMatrix'_apply]
  rw [linearAverageC_apply_eq_sum]
  simp only [happ, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.inv_add_mul_inv_mul_dotProduct_le_dotProduct_penaltySchur_blockAverageMatrix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.inv_add_mul_inv_mul_dotProduct_le_dotProduct_penaltySchur_blockAverageMatrix

/-- info:
'LatticeGauge.linearAverageC_sum_smul_eq_sum_kronecker_mulVec_smul' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.linearAverageC_sum_smul_eq_sum_kronecker_mulVec_smul

/-- info:
'LatticeGauge.norm_blockAverageMatrix_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_blockAverageMatrix_apply

/-- info:
'LatticeGauge.sum_sq_blockAverageMatrix_mulVec_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_sq_blockAverageMatrix_mulVec_le
