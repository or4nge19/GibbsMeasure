/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Quaternion
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Adjugate
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.MapStar
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Exponential

/-!
# The quaternionic structure of `M₂(ℂ)`

The map `M ↦ J M̄ J⋆ = (adj M)⋆`, `J = [[0, 1], [-1, 0]]`
(`fin_two_mul_map_star_mul_eq_star_adjugate`), is a real star-algebra endomorphism of
`Matrix (Fin 2) (Fin 2) ℂ`, `Matrix.quaternionicStructure`. It is the symmetry that separates the
centre of `u(2)` from `su(2)`:

* `adj M = tr M • 1 - M` for `2 × 2` matrices is `adjugate_fin_two_eq_trace_smul_one_sub`
  (`Mathlib/LinearAlgebra/Matrix/Adjugate.lean`);
* `re_trace_quaternionicStructure`: `re tr` is invariant, so every functional `α re tr` is;
* `quaternionicStructure_of_mem_unitaryGroup`, `quaternionicStructure_of_mem_specialUnitaryGroup`,
  `det_eq_one_of_quaternionicStructure_eq`: on a unitary it is `conj (det V) • V`; its fixed
  unitaries are exactly `SU(2)`;
* `quaternionicStructure_I_smul_of_isSelfAdjoint`, `quaternionicStructure_exp_I_smul`: on `i Y`,
  `Y` Hermitian, it is `i (Y - tr Y • 1)`: `-1` on the centre, `1` on the traceless part, and it
  maps `exp (i Y)` to `exp (i (Y - tr Y • 1))`;
* `norm_quaternionicStructure`: it is an isometry of the `L²` operator norm;
* `coe_argSelfAdjoint_map_quaternionicStructure`: the argument of `J ū J⋆` is `arg u - tr (arg u)`
  for every unitary `u` within `2` of `1`.

Consumer: the splitting of the tower of `U(2)` into its centre and `su(2)` at the backgrounds on
`SU(2)` (`LatticeGauge.towerHessianMatrix_eq_zero_of_traceless_of_central`, `TowerCentralSplit`).

Searched (declaration and mechanism): no named quaternionic
structure in pinned Mathlib or the carrier (the carrier builds the map locally in
`IsFaithfulTolerance.isSpecialUnitaryTolerance_two`).
-/

@[expose] public section

open Complex

namespace Matrix

/-- **The quaternionic structure of `M₂(ℂ)`** as a real star-algebra endomorphism:
`M ↦ (adj M)⋆`, i.e. `M ↦ J M̄ J⋆` with `J = [[0, 1], [-1, 0]]`
(`fin_two_mul_map_star_mul_eq_star_adjugate`). -/
noncomputable def quaternionicStructure :
    Matrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun M := star (adjugate M)
  map_one' := by rw [adjugate_one, star_one]
  map_mul' M M' := by rw [adjugate_mul_distrib, star_mul]
  map_zero' := by rw [adjugate_zero, star_zero]
  map_add' M M' := by
    rw [adjugate_fin_two_eq_trace_smul_one_sub, adjugate_fin_two_eq_trace_smul_one_sub,
      adjugate_fin_two_eq_trace_smul_one_sub, trace_add, add_smul, ← star_add]
    congr 1
    abel
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, adjugate_fin_two_eq_trace_smul_one_sub, trace_smul,
      trace_one, Fintype.card_fin]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [star_apply] <;> ring
  map_star' M := by
    rw [star_star, star_eq_conjTranspose M, ← adjugate_conjTranspose, star_eq_conjTranspose,
      conjTranspose_conjTranspose]

theorem quaternionicStructure_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    quaternionicStructure M = star (adjugate M) :=
  rfl

/-- **The quaternionic structure preserves the real part of the trace.** -/
theorem re_trace_quaternionicStructure (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (trace (quaternionicStructure M)).re = (trace M).re := by
  rw [quaternionicStructure_apply, star_eq_conjTranspose, trace_conjTranspose,
    adjugate_fin_two_eq_trace_smul_one_sub, trace_sub, trace_smul, trace_one, Fintype.card_fin]
  simp only [Complex.star_def, conj_re, sub_re, smul_eq_mul, mul_re, Nat.cast_ofNat]
  simp
  ring

/-- **On a unitary the quaternionic structure is `conj (det V) • V`.** -/
theorem quaternionicStructure_of_mem_unitaryGroup {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ unitaryGroup (Fin 2) ℂ) : quaternionicStructure V = star V.det • V :=
  star_adjugate_of_mem_unitaryGroup hV

/-- **The quaternionic structure fixes `SU(2)`.** -/
theorem quaternionicStructure_of_mem_specialUnitaryGroup {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ specialUnitaryGroup (Fin 2) ℂ) : quaternionicStructure W = W := by
  rw [quaternionicStructure_of_mem_unitaryGroup (mem_specialUnitaryGroup_iff.1 hW).1,
    (mem_specialUnitaryGroup_iff.1 hW).2, star_one, one_smul]

/-- **On `i` times a Hermitian matrix** the quaternionic structure is `i (Y - tr Y • 1)`: minus the
identity on the centre, the identity on the traceless part. -/
theorem quaternionicStructure_I_smul_of_isSelfAdjoint {Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hY : IsSelfAdjoint Y) : quaternionicStructure (I • Y) = I • (Y - trace Y • 1) := by
  have h : star (adjugate Y) = adjugate Y := by
    rw [star_eq_conjTranspose, adjugate_conjTranspose, ← star_eq_conjTranspose, hY.star_eq]
  rw [quaternionicStructure_apply, adjugate_smul, Fintype.card_fin, pow_one, star_smul, h,
    adjugate_fin_two_eq_trace_smul_one_sub, Complex.star_def, conj_I, smul_sub, smul_sub,
    neg_smul, neg_smul]
  abel


open scoped Matrix.Norms.L2Operator in
/-- **The quaternionic structure is an isometry** of the `L²` operator norm: it is
`M ↦ J M̄ J⋆` with `J` unitary (`fin_two_mul_map_star_mul_eq_star_adjugate`,
`l2_opNorm_map_star`). -/
theorem norm_quaternionicStructure (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖quaternionicStructure M‖ = ‖M‖ := by
  have hJ : !![(0 : ℂ), 1; -1, 0] ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Unitary.mem_iff]
    constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  have hJ' : !![(0 : ℂ), -1; 1, 0] ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Unitary.mem_iff]
    constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  rw [quaternionicStructure_apply, ← fin_two_mul_map_star_mul_eq_star_adjugate,
    CStarRing.norm_mul_mem_unitary _ hJ', CStarRing.norm_mem_unitary_mul _ hJ, l2_opNorm_map_star]

open scoped Matrix.Norms.L2Operator in
/-- **The quaternionic structure of `exp (i Y)`**, `Y` Hermitian: `exp (i (Y - tr Y • 1))`. -/
theorem quaternionicStructure_exp_I_smul {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : IsSelfAdjoint Y) :
    quaternionicStructure (NormedSpace.exp (I • Y)) = NormedSpace.exp (I • (Y - trace Y • 1)) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := .restrictScalars ℚ ℂ _
  have hc : Continuous quaternionicStructure :=
    quaternionicStructure.toLinearMap.continuous_of_finiteDimensional
  rw [NormedSpace.map_exp quaternionicStructure hc,
    quaternionicStructure_I_smul_of_isSelfAdjoint hY]

open scoped Matrix.Norms.L2Operator in
/-- **The argument of the quaternionic structure of a unitary near `1`**: if `‖u - 1‖ < 2`, the
argument of `J ū J⋆` is `arg u - tr (arg u) • 1`. -/
theorem coe_argSelfAdjoint_map_quaternionicStructure {u : unitary (Matrix (Fin 2) (Fin 2) ℂ)}
    (hu : ‖(u : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < 2) :
    (Unitary.argSelfAdjoint (Unitary.map (StarMonoidHom.ofClass quaternionicStructure) u) :
      Matrix (Fin 2) (Fin 2) ℂ) = (Unitary.argSelfAdjoint u : Matrix (Fin 2) (Fin 2) ℂ) -
        trace (Unitary.argSelfAdjoint u : Matrix (Fin 2) (Fin 2) ℂ) • 1 := by
  set X := Unitary.argSelfAdjoint u with hXdef
  have hXs : IsSelfAdjoint (X : Matrix (Fin 2) (Fin 2) ℂ) := X.2
  have hX : ‖X‖ < Real.pi := by
    rw [hXdef, Unitary.norm_argSelfAdjoint hu, Real.arccos_lt_pi]
    nlinarith [norm_nonneg ((u : Matrix (Fin 2) (Fin 2) ℂ) - 1)]
  have hmem : (X : Matrix (Fin 2) (Fin 2) ℂ) - trace (X : Matrix (Fin 2) (Fin 2) ℂ) • 1 ∈
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
    have h := quaternionicStructure_I_smul_of_isSelfAdjoint hXs
    have hs : IsSelfAdjoint (quaternionicStructure (X : Matrix (Fin 2) (Fin 2) ℂ)) := by
      rw [IsSelfAdjoint, ← map_star, hXs.star_eq]
    have hφ : quaternionicStructure (X : Matrix (Fin 2) (Fin 2) ℂ) =
        -((X : Matrix (Fin 2) (Fin 2) ℂ) - trace (X : Matrix (Fin 2) (Fin 2) ℂ) • 1) := by
      rw [quaternionicStructure_apply, star_eq_conjTranspose, adjugate_conjTranspose,
        ← star_eq_conjTranspose, hXs.star_eq, adjugate_fin_two_eq_trace_smul_one_sub, neg_sub]
    rw [selfAdjoint.mem_iff, ← neg_neg ((X : Matrix (Fin 2) (Fin 2) ℂ) -
      trace (X : Matrix (Fin 2) (Fin 2) ℂ) • 1), star_neg, ← hφ, hs.star_eq]
  have hY : ‖(⟨_, hmem⟩ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))‖ < Real.pi := by
    have hφ : quaternionicStructure (X : Matrix (Fin 2) (Fin 2) ℂ) =
        -((X : Matrix (Fin 2) (Fin 2) ℂ) - trace (X : Matrix (Fin 2) (Fin 2) ℂ) • 1) := by
      rw [quaternionicStructure_apply, star_eq_conjTranspose, adjugate_conjTranspose,
        ← star_eq_conjTranspose, hXs.star_eq, adjugate_fin_two_eq_trace_smul_one_sub, neg_sub]
    change ‖(X : Matrix (Fin 2) (Fin 2) ℂ) - trace (X : Matrix (Fin 2) (Fin 2) ℂ) • 1‖ < Real.pi
    rw [← norm_neg, ← hφ, norm_quaternionicStructure]
    exact hX
  have hmap : Unitary.map (StarMonoidHom.ofClass quaternionicStructure) u =
      selfAdjoint.expUnitary ⟨_, hmem⟩ := by
    refine Subtype.ext ?_
    rw [Unitary.coe_map, ← expUnitary_argSelfAdjoint hu, ← hXdef]
    change quaternionicStructure (NormedSpace.exp (I • (X : Matrix (Fin 2) (Fin 2) ℂ))) = _
    rw [quaternionicStructure_exp_I_smul hXs, selfAdjoint.expUnitary_coe]
  rw [hmap, argSelfAdjoint_expUnitary hY]


/-- **A unitary fixed by the quaternionic structure is special unitary.** -/
theorem det_eq_one_of_quaternionicStructure_eq {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ unitaryGroup (Fin 2) ℂ) (h : quaternionicStructure V = V) : V.det = 1 := by
  rw [quaternionicStructure_of_mem_unitaryGroup hV] at h
  have h1 := congrArg (· * star V) h
  simp only [smul_mul_assoc, mem_unitaryGroup_iff.1 hV] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h2
  rw [← star_star V.det, h2, star_one]

end Matrix

/-! ### Axiom guards -/

/-- info:
'Matrix.quaternionicStructure' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.quaternionicStructure

/-- info:
'Matrix.quaternionicStructure_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.quaternionicStructure_apply

/-- info:
'Matrix.re_trace_quaternionicStructure' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_trace_quaternionicStructure

/-- info:
'Matrix.quaternionicStructure_of_mem_unitaryGroup' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.quaternionicStructure_of_mem_unitaryGroup

/-- info:
'Matrix.quaternionicStructure_of_mem_specialUnitaryGroup' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.quaternionicStructure_of_mem_specialUnitaryGroup

/-- info:
'Matrix.quaternionicStructure_I_smul_of_isSelfAdjoint' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.quaternionicStructure_I_smul_of_isSelfAdjoint

/-- info:
'Matrix.norm_quaternionicStructure' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_quaternionicStructure

/-- info:
'Matrix.quaternionicStructure_exp_I_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.quaternionicStructure_exp_I_smul

/-- info:
'Matrix.coe_argSelfAdjoint_map_quaternionicStructure' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.coe_argSelfAdjoint_map_quaternionicStructure

/-- info:
'Matrix.det_eq_one_of_quaternionicStructure_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.det_eq_one_of_quaternionicStructure_eq
