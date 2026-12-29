/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessUnitaryConj
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PauliTracelessBasis
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColour
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The adjoint representation on the traceless self-adjoint matrices as unitary operators

For a real basis `β` of `Matrix.tracelessSelfAdjoint n` orthogonal for the trace form,
`tr (β a β a') = c δ_{a a'}` with `c ≠ 0`, the matrix of the adjoint action
`Matrix.tracelessUnitaryConj u : X ↦ u X u⋆` in `β` is orthogonal
(`Matrix.transpose_toMatrix_tracelessUnitaryConj_mul_self`). With complex entries it acts on
`EuclideanSpace ℂ κ` as a unitary operator: the restriction of the adjoint representation of
`U(n)` to its invariant traceless part, in the coordinates of `β` (the colour representation of
`SU(n)` on its Lie algebra in the convention `U = exp (i X)`).

* `Matrix.tracelessAdjointColour β hβ hc :
  unitary (Matrix n n ℂ) →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)`;
* `Matrix.tracelessAdjointColour_toLp`: on the complexified coordinates of `X` it gives the
  coordinates of `u X u⋆`; `Matrix.tracelessAdjointColour_apply_single`: its entries are those of
  the matrix of `Ad u`; `Matrix.star_tracelessAdjointColour`: its adjoint is `Ad u⁻¹`;
* for the `L²` operator norm on matrices: `Matrix.abs_repr_tracelessSelfAdjoint_le`
  (`|X_a| ≤ |c|⁻¹ |n| ‖β a‖ ‖X‖`); `Matrix.norm_sum_tracelessAdjointColour_sub_le` (a sum of
  differences `Ad u_t - Ad v_t` is at most `C_β (2 ‖∑ (u_t - v_t)‖ + ∑ (‖u_t - 1‖² + ‖v_t - 1‖²))`);
  `Matrix.norm_tracelessAdjointColour_sub_one_le_mul_norm` (`‖Ad u - 1‖ ≤ 4 C_β ‖u - 1‖`); the
  constant `C_β = ∑_a ∑_a' |c|⁻¹ |n| ‖β a‖ ‖β a'‖` is fixed by the basis;
* `Matrix.tracelessAdjointColour_pauli_apply_single_zero`: at the Pauli basis (`c = 2`) the
  representation is not trivial, `Ad σ₃` acts on the coordinate of `σ₁` by `-1`.

## Searches

Mathlib `d13f23b7`: no adjoint action on the traceless matrices. The carrier:
`selfAdjoint.adjointColour` (`Mathlib/Analysis/CStarAlgebra/Unitary/AdjointColour.lean`) is the
representation on the coordinates of a basis of the whole self-adjoint part (whose bases are
not bases of the traceless part);
`tracelessUnitaryConj` is the real linear map only; the conjugations on `𝔰𝔩(n, ℂ)` in the lattice
gauge layer act on the matrix space with its operator norm, not on a coordinate Hilbert space.
-/

@[expose] public section

open Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {κ : Type*} [Fintype κ] [DecidableEq κ] {c : ℂ}

/-- **The complexified matrix of `Ad u` on the traceless part is unitary** in a basis orthogonal
for the trace form with a nonzero norm `tr (β a β a') = c δ_{a a'}`. -/
theorem map_toMatrix_tracelessUnitaryConj_mem_unitary
    {β : Module.Basis κ ℝ (tracelessSelfAdjoint n)}
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c else 0) (hc : c ≠ 0)
    (u : unitary (Matrix n n ℂ)) :
    (algebraMap ℝ ℂ).mapMatrix (LinearMap.toMatrix β β (tracelessUnitaryConj u)) ∈
      unitary (Matrix κ κ ℂ) := by
  rw [← Matrix.unitaryGroup, Matrix.mem_unitaryGroup_iff']
  have h := transpose_toMatrix_tracelessUnitaryConj_mul_self hβ hc u
  have hs : star ((algebraMap ℝ ℂ).mapMatrix (LinearMap.toMatrix β β (tracelessUnitaryConj u))) =
      (algebraMap ℝ ℂ).mapMatrix (LinearMap.toMatrix β β (tracelessUnitaryConj u))ᵀ := by
    ext i j
    simp
  rw [hs, ← map_mul, h, map_one]

/-- **The adjoint representation on the traceless self-adjoint matrices in the coordinates of a
basis**: for a basis `β` of `tracelessSelfAdjoint n` with `tr (β a β a') = c δ_{a a'}`, `c ≠ 0`,
`u ↦` the matrix of `X ↦ u X u⋆` in `β`, with complex entries, as a unitary operator on
`EuclideanSpace ℂ κ`. -/
noncomputable def tracelessAdjointColour (β : Module.Basis κ ℝ (tracelessSelfAdjoint n))
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c else 0) (hc : c ≠ 0) :
    unitary (Matrix n n ℂ) →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) where
  toFun u := ⟨toEuclideanCLM (n := κ) (𝕜 := ℂ)
      ((algebraMap ℝ ℂ).mapMatrix (LinearMap.toMatrix β β (tracelessUnitaryConj u))),
    Unitary.map_mem (toEuclideanCLM (n := κ) (𝕜 := ℂ))
      (map_toMatrix_tracelessUnitaryConj_mem_unitary hβ hc u)⟩
  map_one' := Subtype.ext (by
    simp only [tracelessUnitaryConj_one, LinearMap.toMatrix_id, map_one]
    rfl)
  map_mul' u v := Subtype.ext (by
    simp only [tracelessUnitaryConj_mul, LinearMap.toMatrix_comp β β β, map_mul]
    rfl)

section Basic

variable (β : Module.Basis κ ℝ (tracelessSelfAdjoint n))
  (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c else 0) (hc : c ≠ 0)

theorem coe_tracelessAdjointColour (u : unitary (Matrix n n ℂ)) :
    (tracelessAdjointColour β hβ hc u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) =
      toEuclideanCLM (n := κ) (𝕜 := ℂ)
        ((algebraMap ℝ ℂ).mapMatrix (LinearMap.toMatrix β β (tracelessUnitaryConj u))) :=
  rfl

/-- **The adjoint of `Ad u` is `Ad u⁻¹`.** -/
theorem star_tracelessAdjointColour (u : unitary (Matrix n n ℂ)) :
    star (tracelessAdjointColour β hβ hc u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) =
      (tracelessAdjointColour β hβ hc u⁻¹ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) := by
  rw [← Unitary.coe_star, Unitary.star_eq_inv, map_inv]

/-- **The traceless adjoint representation on the coordinates**: the complexified coordinates of
`X` go to those of `u X u⋆`. -/
theorem tracelessAdjointColour_toLp (u : unitary (Matrix n n ℂ)) (X : tracelessSelfAdjoint n) :
    (tracelessAdjointColour β hβ hc u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (WithLp.toLp 2 fun a ↦ (β.repr X a : ℂ)) =
      WithLp.toLp 2 fun a ↦ (β.repr (tracelessUnitaryConj u X) a : ℂ) := by
  rw [coe_tracelessAdjointColour, toEuclideanCLM_toLp]
  congr 1
  funext a
  have h := RingHom.map_mulVec (algebraMap ℝ ℂ) (LinearMap.toMatrix β β (tracelessUnitaryConj u))
    (β.repr X) a
  rw [LinearMap.toMatrix_mulVec_repr] at h
  rw [show (fun a ↦ (β.repr X a : ℂ)) = (algebraMap ℝ ℂ) ∘ ⇑(β.repr X) from rfl]
  exact h.symm

/-- **The entries of the traceless adjoint representation** are those of the matrix of `Ad u`. -/
theorem tracelessAdjointColour_apply_single (u : unitary (Matrix n n ℂ)) (i j : κ) :
    (tracelessAdjointColour β hβ hc u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1) i =
      (LinearMap.toMatrix β β (tracelessUnitaryConj u) i j : ℂ) := by
  rw [coe_tracelessAdjointColour, ofLp_toEuclideanCLM]
  simp [EuclideanSpace.single]

omit [Fintype κ] [DecidableEq n] in
include hβ in
/-- **A coordinate is a trace pairing**: `tr (β a X) = c X_a` for a traceless self-adjoint `X`. -/
theorem trace_basis_mul_eq_mul_repr [Finite κ] (X : tracelessSelfAdjoint n) (a : κ) :
    ((β a : Matrix n n ℂ) * X).trace = c * (β.repr X a : ℂ) := by
  classical
  let := Fintype.ofFinite κ
  rw [trace_mul_eq_mul_sum_repr_mul hβ (β a) X]
  congr 1
  rw [Finset.sum_eq_single a (fun b _ hb ↦ by
      simp [Module.Basis.repr_self, hb])
    (fun h ↦ (h (Finset.mem_univ a)).elim)]
  simp [Module.Basis.repr_self]

end Basic

section Norm

open scoped Matrix.Norms.L2Operator

variable {β : Module.Basis κ ℝ (tracelessSelfAdjoint n)}
  (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c else 0) (hc : c ≠ 0)

omit [Fintype κ] in
include hβ hc in
/-- **A coordinate is bounded by the `L²` operator norm**: `|X_a| ≤ |c|⁻¹ |n| ‖β a‖ ‖X‖` for a
traceless self-adjoint `X` (`tr (β a X) = c X_a` and `|tr M| ≤ |n| ‖M‖`). -/
theorem abs_repr_tracelessSelfAdjoint_le [Finite κ] (X : tracelessSelfAdjoint n) (a : κ) :
    |β.repr X a| ≤
      ‖c‖⁻¹ * Fintype.card n * ‖(β a : Matrix n n ℂ)‖ * ‖(X : Matrix n n ℂ)‖ := by
  have htr : ‖((β a : Matrix n n ℂ) * X).trace‖ ≤
      Fintype.card n * (‖(β a : Matrix n n ℂ)‖ * ‖(X : Matrix n n ℂ)‖) := by
    calc ‖((β a : Matrix n n ℂ) * X).trace‖
        ≤ ∑ i, ‖((β a : Matrix n n ℂ) * X) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : n, ‖(β a : Matrix n n ℂ) * X‖ :=
          sum_le_sum fun i _ ↦ norm_apply_le_l2_opNorm _ i i
      _ = Fintype.card n * ‖(β a : Matrix n n ℂ) * X‖ := by simp
      _ ≤ _ := by gcongr; exact norm_mul_le _ _
  rw [trace_basis_mul_eq_mul_repr β hβ X a, norm_mul, Complex.norm_real,
    Real.norm_eq_abs] at htr
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  calc |β.repr X a| = ‖c‖⁻¹ * (‖c‖ * |β.repr X a|) := (inv_mul_cancel_left₀ hc'.ne' _).symm
    _ ≤ ‖c‖⁻¹ * (Fintype.card n * (‖(β a : Matrix n n ℂ)‖ * ‖(X : Matrix n n ℂ)‖)) := by
        gcongr
    _ = _ := by ring

/-- **The traceless adjoint representation preserves linear cancellation up to quadratic
increments**: `‖∑_t (Ad u_t - Ad v_t)‖ ≤ C_β (2 ‖∑_t (u_t - v_t)‖ + ∑_t (‖u_t - 1‖² + ‖v_t - 1‖²))`
with `C_β = ∑_a ∑_a' |c|⁻¹ |n| ‖β a‖ ‖β a'‖`, for the `L²` operator norm on matrices; the constant
depends only on the basis. -/
theorem norm_sum_tracelessAdjointColour_sub_le {ι : Type*} (s : Finset ι)
    (u v : ι → unitary (Matrix n n ℂ)) :
    ‖∑ t ∈ s, ((tracelessAdjointColour β hβ hc (u t) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - tracelessAdjointColour β hβ hc (v t))‖ ≤
      (∑ i, ∑ j, ‖c‖⁻¹ * Fintype.card n * ‖(β i : Matrix n n ℂ)‖ * ‖(β j : Matrix n n ℂ)‖) *
        (2 * ‖∑ t ∈ s, ((u t : Matrix n n ℂ) - v t)‖ +
          ∑ t ∈ s, (‖(u t : Matrix n n ℂ) - 1‖ ^ 2 + ‖(v t : Matrix n n ℂ) - 1‖ ^ 2)) := by
  let T := ∑ t ∈ s, ((tracelessAdjointColour β hβ hc (u t) :
    EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - tracelessAdjointColour β hβ hc (v t))
  refine (ContinuousLinearMap.norm_le_sum_norm_single T).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ ↦ ?_
  have he : T (EuclideanSpace.single j 1) i =
      (β.repr (∑ t ∈ s, (tracelessUnitaryConj (u t) (β j) -
        tracelessUnitaryConj (v t) (β j))) i : ℂ) := by
    simp only [T, _root_.sum_apply, _root_.sub_apply,
      WithLp.ofLp_sum, PiLp.sub_apply, tracelessAdjointColour_apply_single,
      LinearMap.toMatrix_apply, map_sum, map_sub, Finsupp.coe_finsetSum, Finsupp.coe_sub,
      Finset.sum_apply, Pi.sub_apply, Complex.ofReal_sum, Complex.ofReal_sub]
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  have hz : ‖((∑ t ∈ s, (tracelessUnitaryConj (u t) (β j) -
      tracelessUnitaryConj (v t) (β j)) : tracelessSelfAdjoint n) : Matrix n n ℂ)‖ ≤
      (2 * ‖∑ t ∈ s, ((u t : Matrix n n ℂ) - v t)‖ +
        ∑ t ∈ s, (‖(u t : Matrix n n ℂ) - 1‖ ^ 2 + ‖(v t : Matrix n n ℂ) - 1‖ ^ 2)) *
          ‖(β j : Matrix n n ℂ)‖ := by
    simp only [Submodule.coe_sum, Submodule.coe_sub, coe_tracelessUnitaryConj_apply]
    exact CStarRing.norm_sum_mul_mul_star_sub_le s (fun t ↦ (u t : Matrix n n ℂ))
      (fun t ↦ (v t : Matrix n n ℂ)) (β j : Matrix n n ℂ)
  have h := mul_le_mul_of_nonneg_left hz
    (by positivity : (0 : ℝ) ≤ ‖c‖⁻¹ * Fintype.card n * ‖(β i : Matrix n n ℂ)‖)
  refine (abs_repr_tracelessSelfAdjoint_le hβ hc _ i).trans (h.trans_eq ?_)
  ring

/-- **The traceless adjoint link bound induced by a link near the identity.** -/
theorem norm_tracelessAdjointColour_sub_one_le (u : unitary (Matrix n n ℂ)) :
    ‖(tracelessAdjointColour β hβ hc u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      (∑ i, ∑ j, ‖c‖⁻¹ * Fintype.card n * ‖(β i : Matrix n n ℂ)‖ * ‖(β j : Matrix n n ℂ)‖) *
        (2 * ‖(u : Matrix n n ℂ) - 1‖ + ‖(u : Matrix n n ℂ) - 1‖ ^ 2) := by
  simpa using norm_sum_tracelessAdjointColour_sub_le hβ hc ({()} : Finset Unit)
    (fun _ ↦ u) (fun _ ↦ 1)

/-- **A global linear nearness bound for the traceless adjoint representation**:
`‖Ad u - 1‖ ≤ 4 C_β ‖u - 1‖` (the premise `‖ρ u - 1‖ ≤ C_ρ ‖u - 1‖` of a colour representation),
the factor fixed by the basis and independent of the unitary. -/
theorem norm_tracelessAdjointColour_sub_one_le_mul_norm (u : unitary (Matrix n n ℂ)) :
    ‖(tracelessAdjointColour β hβ hc u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      (4 * ∑ i, ∑ j, ‖c‖⁻¹ * Fintype.card n * ‖(β i : Matrix n n ℂ)‖ *
        ‖(β j : Matrix n n ℂ)‖) * ‖(u : Matrix n n ℂ) - 1‖ := by
  rcases subsingleton_or_nontrivial (Matrix n n ℂ) with hA | hA
  · have hu : u = 1 := Subtype.ext (Subsingleton.elim _ _)
    simp [hu]
  have hu : ‖(u : Matrix n n ℂ) - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖(u : Matrix n n ℂ)‖ + ‖(1 : Matrix n n ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [CStarRing.norm_coe_unitary u, norm_one]; norm_num
  have hq : 2 * ‖(u : Matrix n n ℂ) - 1‖ + ‖(u : Matrix n n ℂ) - 1‖ ^ 2 ≤
      4 * ‖(u : Matrix n n ℂ) - 1‖ := by
    nlinarith only [hu, norm_nonneg ((u : Matrix n n ℂ) - 1)]
  refine (norm_tracelessAdjointColour_sub_one_le hβ hc u).trans ?_
  calc
    _ ≤ (∑ i, ∑ j, ‖c‖⁻¹ * Fintype.card n * ‖(β i : Matrix n n ℂ)‖ * ‖(β j : Matrix n n ℂ)‖) *
        (4 * ‖(u : Matrix n n ℂ) - 1‖) :=
      mul_le_mul_of_nonneg_left hq (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)
    _ = _ := by ring

end Norm

/-- `σ₃` is unitary. -/
theorem pauli_two_mem_unitary : pauli 2 ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : star (pauli 2) = pauli 2 := (isHermitian_pauli 2).eq
  rw [Unitary.mem_iff, h, pauli_mul_self]
  exact ⟨rfl, rfl⟩

/-- **Witness of the traceless adjoint representation.** Exercises: (iii) NON-DEGENERACY. The
hypotheses hold at the Pauli basis with `c = 2` (`tr (σ_a σ_b) = 2 δ_ab`), and the representation
is not trivial: `Ad σ₃` sends the coordinate of `σ₁` to `-1` times itself (`σ₃ σ₁ σ₃ = -σ₁`), the
entry `-1 ≠ 1` stated here. -/
theorem tracelessAdjointColour_pauli_apply_single_zero :
    (tracelessAdjointColour pauliTracelessBasis
        (fun a a' ↦ by rw [coe_pauliTracelessBasis, coe_pauliTracelessBasis,
          trace_pauli_mul_pauli])
        (two_ne_zero : (2 : ℂ) ≠ 0) ⟨pauli 2, pauli_two_mem_unitary⟩ :
        EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
      (EuclideanSpace.single 0 1) 0 = -1 := by
  have hrepr (X : tracelessSelfAdjoint (Fin 2)) (a : Fin 3) :
      pauliTracelessBasis.repr X a = pauliCoordEquiv X a := by
    rw [pauliTracelessBasis, Module.Basis.ofEquivFun_repr_apply]
  have hstar : star (pauli 2) = pauli 2 := (isHermitian_pauli 2).eq
  have hm : (pauli 2 * pauli 0 * star (pauli 2)) 1 0 = -1 := by
    rw [hstar]
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  rw [tracelessAdjointColour_apply_single, LinearMap.toMatrix_apply, hrepr]
  change ((((tracelessUnitaryConj ⟨pauli 2, pauli_two_mem_unitary⟩ (pauliTracelessBasis 0) :
    tracelessSelfAdjoint (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0).re : ℂ) = -1
  rw [coe_tracelessUnitaryConj_apply, coe_pauliTracelessBasis]
  change ((pauli 2 * pauli 0 * star (pauli 2)) 1 0).re = (-1 : ℂ)
  rw [hm]
  simp

/-- info:
'Matrix.map_toMatrix_tracelessUnitaryConj_mem_unitary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_toMatrix_tracelessUnitaryConj_mem_unitary
/-- info:
'Matrix.tracelessAdjointColour'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tracelessAdjointColour
/-- info:
'Matrix.coe_tracelessAdjointColour'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coe_tracelessAdjointColour
/-- info:
'Matrix.star_tracelessAdjointColour'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms star_tracelessAdjointColour
/-- info:
'Matrix.tracelessAdjointColour_toLp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tracelessAdjointColour_toLp
/-- info:
'Matrix.tracelessAdjointColour_apply_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tracelessAdjointColour_apply_single
/-- info:
'Matrix.trace_basis_mul_eq_mul_repr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_basis_mul_eq_mul_repr
/-- info:
'Matrix.abs_repr_tracelessSelfAdjoint_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_repr_tracelessSelfAdjoint_le
/-- info:
'Matrix.norm_sum_tracelessAdjointColour_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sum_tracelessAdjointColour_sub_le
/-- info:
'Matrix.norm_tracelessAdjointColour_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_tracelessAdjointColour_sub_one_le
/-- info:
'Matrix.norm_tracelessAdjointColour_sub_one_le_mul_norm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_tracelessAdjointColour_sub_one_le_mul_norm
/-- info:
'Matrix.pauli_two_mem_unitary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pauli_two_mem_unitary
/-- info:
'Matrix.tracelessAdjointColour_pauli_apply_single_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tracelessAdjointColour_pauli_apply_single_zero

end Matrix
