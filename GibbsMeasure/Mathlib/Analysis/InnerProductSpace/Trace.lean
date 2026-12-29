/-
Copyright (c) 2025 Iván Renison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Renison, Tjeerd Jan Heeringa, Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Positive
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Traces in inner product spaces

This file contains various results about traces of (continuous) linear operators in
inner product spaces.

## Main definitions
 - `ContinuousLinearMap.trace` the trace for continuous linear maps between Hilbert spaces.

## Main results
 - `ContinuousLinearMap.traceOfBasis_eq`: the diagonal sum of a positive operator does not depend
   on the Hilbert basis.
 - `ContinuousLinearMap.norm_trace_le_finrank_mul`: on a finite-dimensional inner product space,
   `‖tr A‖ ≤ dim E · ‖A‖`, from `LinearMap.trace_eq_sum_inner` in an orthonormal basis.

## Implementation details
The lemma `traceOfBasis_eq` shows that the trace is independent of basis. Hence, it matters not
which basis we choose for the definition of the map `trace`. Since there always exists at least one
such basis by the theorem `exists_hilbertBasis` we use the axiom of choice to simply choose any.
This mirrors the construction of `LinearMap.trace`.

## TODO
 - generalize from `E →L[ℂ] E` to `E →L[𝕜] E` once CFC for the latter has been implemented.
 - generalize `trace_rankOne` from linear maps on a finite dimensional space to continuous linear
   maps on a infinite dimensional space. Available once the trace has been defined for `E →L[𝕜] E`.

## Provenance
The section `ContinuousLinearMap` (from `traceOfBasis` to `trace_add_le`) is open Mathlib PR #44994
(Tjeerd Jan Heeringa, branch `trace_hilbert`, head `447752da`) for this path, at its names,
statements and proofs; delete it when the PR lands. The PR file's `LinearMap` section
(`LinearMap.trace_eq_sum_inner`, `LinearMap.IsSymmetric.trace_eq_sum_eigenvalues`,
`LinearMap.IsSymmetric.re_trace_eq_sum_eigenvalues`, `InnerProductSpace.trace_rankOne`) is the
pinned `Mathlib.Analysis.InnerProductSpace.Trace` (Iván Renison), imported here and not copied. Not
restaged: the PR's two documentation options `doc.verso` and `doc.verso.suggestions` (the pinned
Mathlib sets neither). Pin adaptations, each name absent at the pin (a failed build and a
declaration grep): the PR's `tsum_comm` and `tsum_add` (generalised on Mathlib master after the pin)
are `ENNReal.tsum_comm` and `ENNReal.tsum_add`, and `RCLike.eNorm_conj` is the pin's
`RCLike.enorm_conj`. Mathlib-master declarations after the pin that the PR uses are restaged at
their own paths: `HilbertBasis.tsum_eNorm_inner_sq` (Mathlib PR #45852) in
`GibbsMeasure.Mathlib.Analysis.InnerProductSpace.l2Space`, and
`ContinuousLinearMap.IsPositive.nonneg` (Mathlib PR #44997) with the PR's
`ContinuousLinearMap.IsPositive.of_nonneg` in
`GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Positive`.
`ContinuousLinearMap.norm_trace_le_finrank_mul` (Matteo Cipollina) is the carrier's, for the same
Mathlib file; the pinned Mathlib has no operator-norm bound of the trace of a continuous linear map.
-/

public section

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ComplexOrder
open scoped ComplexConjugate ENNReal InnerProductSpace

/-- The trace of an operator on `E` for a given basis `b`. -/
@[expose]
noncomputable def traceOfBasis (A : E →L[ℂ] E) {ι : Type*} (b : HilbertBasis ι ℂ E) : ℂ :=
  ∑' i, ⟪b i, A (b i)⟫_ℂ

omit [CompleteSpace E] in
theorem traceOfBasis_def (A : E →L[ℂ] E) {ι : Type*} (b : HilbertBasis ι ℂ E) :
    traceOfBasis A b = ∑' i, ⟪b i, A (b i)⟫_ℂ :=
  rfl

theorem traceOfBasis_eq_tsum_enorm_sq {A : E →L[ℂ] E} (hA : A.IsPositive) {ι : Type*}
    (b : HilbertBasis ι ℂ E) :
    traceOfBasis A b = (∑' i, ‖CFC.sqrt A (b i)‖ₑ ^ 2).toReal := by
  rw [traceOfBasis_def, ENNReal.tsum_toReal_eq fun _ ↦ by finiteness, Complex.ofReal_tsum]
  refine tsum_congr fun i ↦ ?_
  conv_lhs => rw [← CFC.sqrt_mul_sqrt_self A hA.nonneg, mul_apply_eq_comp,
    ← (CFC.sqrt_nonneg A).isSelfAdjoint.isSymmetric.apply_clm]
  simp [inner_self_eq_norm_sq_to_K]

theorem traceOfBasis_eq {A : E →L[ℂ] E} (hA : A.IsPositive) {ι ι' : Type*}
    (b : HilbertBasis ι ℂ E) (b' : HilbertBasis ι' ℂ E) :
    traceOfBasis A b = traceOfBasis A b' := by
  simp_rw [traceOfBasis_eq_tsum_enorm_sq hA]
  congr 2
  set S := CFC.sqrt A
  calc
    ∑' i, ‖S (b i)‖ₑ ^ 2 = ∑' i, ∑' j, ‖⟪b' j, S (b i)⟫_ℂ‖ₑ ^ 2 := by
      simp [b'.tsum_eNorm_inner_sq]
    _ = ∑' j, ∑' i, ‖⟪b i, S (b' j)⟫_ℂ‖ₑ ^ 2 := by
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun j ↦ tsum_congr fun i ↦ ?_
      rw [← (CFC.sqrt_nonneg A).isSelfAdjoint.isSymmetric.apply_clm,
        ← inner_conj_symm, RCLike.eNorm_conj]
    _ = ∑' j, ‖S (b' j)‖ₑ ^ 2 := by
      simp [b.tsum_eNorm_inner_sq]

omit [CompleteSpace E] in
theorem traceOfBasis_eq_toReal_tsum {A : E →L[ℂ] E} (hA : A.IsPositive) {ι : Type*}
    (b : HilbertBasis ι ℂ E) :
    traceOfBasis A b = (∑' i, ENNReal.ofReal (RCLike.re ⟪b i, A (b i)⟫_ℂ)).toReal := by
  rw [traceOfBasis_def, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top, Complex.ofReal_tsum]
  refine tsum_congr fun i ↦ ?_
  obtain ⟨hre, him⟩ := RCLike.nonneg_iff.mp (hA.inner_nonneg_right (b i))
  rw [ENNReal.toReal_ofReal hre]
  exact (RCLike.conj_eq_iff_re.mp (RCLike.conj_eq_iff_im.mpr him)).symm

variable (E) in
/-- The index set of the Hilbert basis `traceBasis E` used to define `ContinuousLinearMap.trace`. -/
noncomputable def traceBasisIndex : Set E := (exists_hilbertBasis ℂ E).choose

variable (E) in
/-- An arbitrary Hilbert basis of `E`, used to define `ContinuousLinearMap.trace`. The trace of a
positive operator does not depend on this choice, see `traceOfBasis_eq`. -/
noncomputable def traceBasis : HilbertBasis (traceBasisIndex E) ℂ E :=
    (exists_hilbertBasis ℂ E).choose_spec.choose

/-- The trace of an operator on `E`. -/
@[expose]
noncomputable def trace (A : E →L[ℂ] E) : ℂ := traceOfBasis A (traceBasis E)

theorem trace_def (A : E →L[ℂ] E) : A.trace = A.traceOfBasis (traceBasis E) := rfl

variable (A : E →L[ℂ] E)

@[simp]
theorem trace_zero : trace (0 : E →L[ℂ] E) = 0 := by
  simp [trace_def, traceOfBasis_def]

@[simp]
theorem trace_smul (c : ℂ) : (c • A).trace = c * A.trace := by
  simp [trace_def, traceOfBasis_def, ← tsum_mul_left]

theorem trace_adjoint : A.adjoint.trace = conj A.trace := by
  simp [trace_def, traceOfBasis_def, Complex.conj_tsum, ContinuousLinearMap.adjoint_inner_right]

section FiniteDimensional

variable [FiniteDimensional ℂ E]

instance : Finite (traceBasisIndex E) :=
  (traceBasis E).orthonormal.linearIndependent.finite

theorem trace_toLinearMap : A.toLinearMap.trace ℂ E = A.trace := by
  have := Fintype.ofFinite (traceBasisIndex E)
  simp [trace_def, traceOfBasis_def,
    LinearMap.trace_eq_sum_inner _ (traceBasis E).toOrthonormalBasis]

end FiniteDimensional

section IsPositive

variable {A B : E →L[ℂ] E}

theorem trace_eq_traceOfBasis (hA : A.IsPositive) {ι : Type*}
    (b : HilbertBasis ι ℂ E) : trace A = traceOfBasis A b := by
  rw [trace_def]
  exact traceOfBasis_eq hA _ b

theorem IsPositive.trace_nonneg (hA : A.IsPositive) : 0 ≤ A.trace :=
  tsum_nonneg fun _ ↦ hA.inner_nonneg_right _

theorem trace_nonneg (hA : 0 ≤ A) : 0 ≤ A.trace :=
  hA.of_nonneg.trace_nonneg

theorem trace_add_le (hA : A.IsPositive) (hB : B.IsPositive) :
    trace (A + B) ≤ trace A + trace B := by
  simp_rw [trace_def, traceOfBasis_eq_toReal_tsum (hA.add hB), traceOfBasis_eq_toReal_tsum hA,
    traceOfBasis_eq_toReal_tsum hB, add_apply, inner_add_right, map_add,
    ENNReal.ofReal_add (hA.re_inner_nonneg_right _) (hB.re_inner_nonneg_right _), ENNReal.tsum_add]
  exact_mod_cast ENNReal.toReal_add_le

end IsPositive

end ContinuousLinearMap

open scoped InnerProductSpace

/-- `‖tr A‖ ≤ dim E · ‖A‖` on a finite-dimensional inner product space. -/
theorem ContinuousLinearMap.norm_trace_le_finrank_mul {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (A : E →L[𝕜] E) :
    ‖LinearMap.trace 𝕜 E A‖ ≤ Module.finrank 𝕜 E * ‖A‖ := by
  set b := stdOrthonormalBasis 𝕜 E
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖⟪b i, (A : E →ₗ[𝕜] E) (b i)⟫_𝕜‖ ≤ ∑ _i : Fin (Module.finrank 𝕜 E), ‖A‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine (norm_inner_le_norm _ _).trans ?_
        rw [b.orthonormal.1 i, one_mul]
        refine (A.le_opNorm _).trans ?_
        rw [b.orthonormal.1 i, mul_one]
    _ = Module.finrank 𝕜 E * ‖A‖ := by simp
