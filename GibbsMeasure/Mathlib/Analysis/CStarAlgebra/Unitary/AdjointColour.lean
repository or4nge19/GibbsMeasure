/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.DetConj
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Basic

/-!
# The adjoint representation in an orthonormal basis as unitary operators

In a C⋆-algebra `A` with a trace `τ` and a real basis `b` of the self-adjoint part orthonormal
for `τ` (`τ (b a b a') = δ_{a a'}`), the matrix of the conjugation `Ad u : a ↦ u a u⋆` is
orthogonal (`selfAdjoint.transpose_toMatrix_unitaryConjLinear_mul_self`). With complex entries it
acts on `EuclideanSpace ℂ κ` as a unitary operator: the complexified adjoint representation in
the coordinates of `b` (T. Bałaban, CMP 99 (1985), 75, (1.17): `R(U) = Ad U`).

* `selfAdjoint.adjointColour b τ hτ hb : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] _)`;
* `selfAdjoint.adjointColour_toLp`: on the complexified coordinates of a self-adjoint `z` it gives
  the coordinates of `u z u⋆`;
* `selfAdjoint.adjointColour_apply_single`: its entries are those of the matrix of `Ad u`;
* `selfAdjoint.star_adjointColour`: its adjoint is `Ad u⁻¹`.

The hypotheses `hτ`, `hb` hold for `U(n)`: `A = Matrix n n ℂ`, `τ = re tr`, the Hermitian basis
(`LatticeGauge.reTrace_hermitianBasis_mul`, `LatticeGauge.reTrace_mul_comm`).

## Searches

Mathlib `d13f23b7`: `Matrix.toEuclideanCLM` (a star algebra equivalence), `Unitary.map_mem`,
`Matrix.mem_unitaryGroup_iff'`; no adjoint representation in a basis of the self-adjoint part.
The carrier: `Matrix.conjUnitary` (`Multiscale.adjointField`) is the adjoint representation of
`U(n)` on the entries of all matrices (Hilbert–Schmidt coordinates), not in the coordinates of a
basis of the self-adjoint part, which are those of the averaging tower (`levelBasis`).
-/

@[expose] public section

open Finset

namespace ContinuousLinearMap
variable {𝕜 κ η : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ]
  [Fintype η]
/-- The operator norm is bounded by the sum of the norms of its coordinate entries. -/
theorem norm_le_sum_norm_single (T : EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 η) :
    ‖T‖ ≤ ∑ i, ∑ j, ‖T (EuclideanSpace.single j 1) i‖ := by
  classical
  apply T.opNorm_le_bound
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
  intro v
  have hexp (w : EuclideanSpace 𝕜 κ) :
      w = ∑ j, w j • EuclideanSpace.single j 1 := by
    ext i
    simp [EuclideanSpace.single, Pi.single_apply]
  have hexp' (w : EuclideanSpace 𝕜 η) : w = ∑ j, w j • EuclideanSpace.single j 1 := by
    ext i
    simp [EuclideanSpace.single, Pi.single_apply]
  have hv : ‖T v‖ ≤ ∑ i, ‖T v i‖ := by
    conv_lhs => rw [hexp' (T v)]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul]
    simp [EuclideanSpace.single, PiLp.norm_single]
  refine hv.trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  have he : T v i = ∑ j, v j * T (EuclideanSpace.single j 1) i := by
    conv_lhs => rw [hexp v, map_sum]
    simp
  rw [he, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul]
  calc
    _ ≤ ‖v‖ * ‖T (EuclideanSpace.single j 1) i‖ := by
      gcongr
      exact PiLp.norm_apply_le v j
    _ = _ := mul_comm _ _
end ContinuousLinearMap

namespace selfAdjoint

open Matrix

variable {A : Type*} [CStarAlgebra A] {κ : Type*} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)

/-- **The complexified matrix of `Ad u` in an orthonormal basis is unitary.** -/
theorem map_toMatrix_unitaryConjLinear_mem_unitary (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (u : unitary A) :
    (algebraMap ℝ ℂ).mapMatrix (LinearMap.toMatrix b b (unitaryConjLinear u)) ∈
      unitary (Matrix κ κ ℂ) := by
  rw [← Matrix.unitaryGroup, Matrix.mem_unitaryGroup_iff']
  have h := transpose_toMatrix_unitaryConjLinear_mul_self hτ hb u
  have hs : star ((algebraMap ℝ ℂ).mapMatrix (LinearMap.toMatrix b b (unitaryConjLinear u))) =
      (algebraMap ℝ ℂ).mapMatrix (LinearMap.toMatrix b b (unitaryConjLinear u))ᵀ := by
    ext i j
    simp
  rw [hs, ← map_mul, h, map_one]

/-- **The adjoint representation in the coordinates of an orthonormal basis** (T. Bałaban,
CMP 99 (1985), 75, (1.17), `R(U) = Ad U`): for a trace `τ` and a basis `b` of `selfAdjoint A`
with `τ (b a b a') = δ_{a a'}`, `u ↦` the matrix of `a ↦ u a u⋆` in `b`, with complex entries, as
a unitary operator on `EuclideanSpace ℂ κ`. -/
noncomputable def adjointColour (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) where
  toFun u := ⟨toEuclideanCLM (n := κ) (𝕜 := ℂ)
      ((algebraMap ℝ ℂ).mapMatrix (LinearMap.toMatrix b b (unitaryConjLinear u))),
    Unitary.map_mem (toEuclideanCLM (n := κ) (𝕜 := ℂ))
      (map_toMatrix_unitaryConjLinear_mem_unitary b τ hτ hb u)⟩
  map_one' := Subtype.ext (by
    simp only [unitaryConjLinear_one, LinearMap.toMatrix_id, map_one]
    rfl)
  map_mul' u v := Subtype.ext (by
    simp only [unitaryConjLinear_mul, LinearMap.toMatrix_comp b b b, map_mul]
    rfl)

variable {τ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)

theorem coe_adjointColour (u : unitary A) :
    (adjointColour b τ hτ hb u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) =
      toEuclideanCLM (n := κ) (𝕜 := ℂ)
        ((algebraMap ℝ ℂ).mapMatrix (LinearMap.toMatrix b b (unitaryConjLinear u))) :=
  rfl

/-- **The adjoint of `Ad u` is `Ad u⁻¹`.** -/
theorem star_adjointColour (u : unitary A) :
    star (adjointColour b τ hτ hb u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) =
      (adjointColour b τ hτ hb u⁻¹ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) := by
  rw [← Unitary.coe_star, Unitary.star_eq_inv, map_inv]

/-- **The adjoint representation on the coordinates**: the complexified coordinates of `z` go to
those of `u z u⋆`. -/
theorem adjointColour_toLp (u : unitary A) (z : selfAdjoint A) :
    (adjointColour b τ hτ hb u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (WithLp.toLp 2 fun a ↦ (b.repr z a : ℂ)) =
      WithLp.toLp 2 fun a ↦ (b.repr (unitaryConjLinear u z) a : ℂ) := by
  rw [coe_adjointColour, toEuclideanCLM_toLp]
  congr 1
  funext a
  have h := RingHom.map_mulVec (algebraMap ℝ ℂ) (LinearMap.toMatrix b b (unitaryConjLinear u))
    (b.repr z) a
  rw [LinearMap.toMatrix_mulVec_repr] at h
  rw [show (fun a ↦ (b.repr z a : ℂ)) = (algebraMap ℝ ℂ) ∘ ⇑(b.repr z) from rfl]
  exact h.symm

/-- **The entries of the adjoint representation** are those of the matrix of `Ad u`. -/
theorem adjointColour_apply_single (u : unitary A) (i j : κ) :
    (adjointColour b τ hτ hb u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1) i =
      (LinearMap.toMatrix b b (unitaryConjLinear u) i j : ℂ) := by
  rw [coe_adjointColour, ofLp_toEuclideanCLM]
  simp [EuclideanSpace.single]

/-- Reconstructing a vector in an orthonormal self-adjoint basis intertwines its
complexified adjoint representation with conjugation on the original algebra. -/
theorem sum_smul_adjointColour (u : unitary A) (v : EuclideanSpace ℂ κ) :
    ∑ i, (adjointColour b τ hτ hb u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        v i • (b i : A) = (u : A) * (∑ i, v i • (b i : A)) * star (u : A) := by
  classical
  have hsmul (r : ℝ) (a : A) : (r : ℂ) • a = r • a :=
    IsScalarTower.algebraMap_smul ℂ r a
  have hcol (j : κ) :
      ∑ i, (adjointColour b τ hτ hb u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (EuclideanSpace.single j 1) i • (b i : A) = (u : A) * (b j : A) * star (u : A) := by
    simp only [adjointColour_apply_single, LinearMap.toMatrix_apply]
    have hh := congrArg (fun z : selfAdjoint A ↦ (z : A))
      (b.sum_repr (unitaryConjLinear u (b j)))
    simpa only [AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_smul,
      hsmul, coe_unitaryConjLinear_apply] using hh
  have hv : v = ∑ j, v j • EuclideanSpace.single j 1 := by
    ext i
    simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul]
  rw [sum_comm]
  simp only [← smul_sum, hcol, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

omit [Fintype κ] in
include hb in
/-- In a trace-orthonormal basis, coordinates are obtained by pairing with the basis. -/
theorem repr_eq_trace_mul [Finite κ] (z : selfAdjoint A) (i : κ) :
    b.repr z i = τ ((b i : A) * z) := by
  classical
  let := Fintype.ofFinite κ
  rw [trace_mul_eq_sum_repr_mul hb]
  simp only [Module.Basis.repr_self, Finsupp.single_apply]
  simp

/-- The adjoint representation preserves linear cancellation up to quadratic increments.
The constant depends only on the fixed trace and orthonormal basis. -/
theorem norm_sum_adjointColour_sub_le {ι : Type*} (s : Finset ι)
    (u v : ι → unitary A) :
    ‖∑ t ∈ s, ((adjointColour b τ hτ hb (u t) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - adjointColour b τ hτ hb (v t))‖ ≤
      (∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
        (2 * ‖∑ t ∈ s, ((u t : A) - (v t : A))‖ +
          ∑ t ∈ s, (‖(u t : A) - 1‖ ^ 2 + ‖(v t : A) - 1‖ ^ 2)) := by
  let T := ∑ t ∈ s, ((adjointColour b τ hτ hb (u t) :
    EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - adjointColour b τ hτ hb (v t))
  refine (ContinuousLinearMap.norm_le_sum_norm_single T).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ ↦ ?_
  have he : T (EuclideanSpace.single j 1) i =
      (b.repr (∑ t ∈ s, (unitaryConjLinear (u t) (b j) -
        unitaryConjLinear (v t) (b j))) i : ℂ) := by
    simp only [T, _root_.sum_apply, _root_.sub_apply,
      WithLp.ofLp_sum, PiLp.sub_apply, adjointColour_apply_single, LinearMap.toMatrix_apply,
      map_sum, map_sub, Finsupp.coe_finsetSum, Finsupp.coe_sub, Finset.sum_apply,
      Pi.sub_apply, Complex.ofReal_sum, Complex.ofReal_sub]
  rw [he, Complex.norm_real, repr_eq_trace_mul b hb]
  have hz : ‖((∑ t ∈ s, (unitaryConjLinear (u t) (b j) -
      unitaryConjLinear (v t) (b j)) : selfAdjoint A) : A)‖ ≤
      (2 * ‖∑ t ∈ s, ((u t : A) - (v t : A))‖ +
        ∑ t ∈ s, (‖(u t : A) - 1‖ ^ 2 + ‖(v t : A) - 1‖ ^ 2)) * ‖(b j : A)‖ := by
    simp only [AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_sub,
      coe_unitaryConjLinear_apply]
    exact CStarRing.norm_sum_mul_mul_star_sub_le s (fun t ↦ (u t : A)) (fun t ↦ (v t : A)) (b j : A)
  calc
    _ ≤ ‖τ‖ * (‖(b i : A)‖ * ‖((∑ t ∈ s, (unitaryConjLinear (u t) (b j) -
        unitaryConjLinear (v t) (b j)) : selfAdjoint A) : A)‖) :=
      (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hz (mul_nonneg (norm_nonneg τ) (norm_nonneg (b i : A)))
      convert h using 1 <;> ring

/-- The adjoint link bound induced by a link near the identity. -/
theorem norm_adjointColour_sub_one_le (u : unitary A) :
    ‖(adjointColour b τ hτ hb u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      (∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
        (2 * ‖(u : A) - 1‖ + ‖(u : A) - 1‖ ^ 2) := by
  simpa using norm_sum_adjointColour_sub_le b hτ hb ({()} : Finset Unit)
    (fun _ ↦ u) (fun _ ↦ 1)

/-- A global linear nearness bound for the adjoint representation. The factor is fixed
by the trace and basis and is independent of the unitary. -/
theorem norm_adjointColour_sub_one_le_mul_norm (u : unitary A) :
    ‖(adjointColour b τ hτ hb u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      (4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * ‖(u : A) - 1‖ := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · have hu : u = 1 := Subtype.ext (Subsingleton.elim _ _)
    simp [hu]
  have hu : ‖(u : A) - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖(u : A)‖ + ‖(1 : A)‖ := norm_sub_le _ _
      _ = 2 := by rw [CStarRing.norm_coe_unitary u, norm_one]; norm_num
  have hq : 2 * ‖(u : A) - 1‖ + ‖(u : A) - 1‖ ^ 2 ≤ 4 * ‖(u : A) - 1‖ := by
    nlinarith only [hu, norm_nonneg ((u : A) - 1)]
  refine (norm_adjointColour_sub_one_le b hτ hb u).trans ?_
  calc
    _ ≤ (∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * (4 * ‖(u : A) - 1‖) :=
      mul_le_mul_of_nonneg_left hq (sum_nonneg fun _ _ ↦
        sum_nonneg fun _ _ ↦ by positivity)
    _ = _ := by ring

/-- Trace coordinates extend the real basis coordinates continuously to the ambient algebra.
The displayed norm bound fixes the representation factor before a lattice is chosen. -/
theorem exists_continuousLinearMap_eq_repr
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ f : A →L[ℝ] EuclideanSpace ℂ κ,
      ‖f‖ ≤ ∑ i, ‖τ‖ * ‖(b i : A)‖ ∧
      (∀ (x : A) (i : κ), f x i = (τ ((b i : A) * x) : ℂ)) ∧
      ∀ z : selfAdjoint A, f (z : A) = WithLp.toLp 2 (fun i ↦ (b.repr z i : ℂ)) := by
  let f : A →ₗ[ℝ] EuclideanSpace ℂ κ :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (τ ((b i : A) * x) : ℂ))
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun r x ↦ by ext i; simp }
  let C := ∑ i, ‖τ‖ * ‖(b i : A)‖
  have hC : 0 ≤ C := sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hbound (x : A) : ‖f x‖ ≤ C * ‖x‖ := by
    have hexp : f x = ∑ i, f x i • EuclideanSpace.single i 1 := by
      ext i
      simp [EuclideanSpace.single, Pi.single_apply]
    calc
      _ ≤ ∑ i, ‖f x i‖ := by
        conv_lhs => rw [hexp]
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
        simp [norm_smul, EuclideanSpace.single, PiLp.norm_single]
      _ ≤ _ := by
        rw [sum_mul]
        refine sum_le_sum fun i _ ↦ ?_
        change ‖(τ ((b i : A) * x) : ℂ)‖ ≤ _
        rw [Complex.norm_real, mul_assoc]
        exact (τ.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
  refine ⟨f.mkContinuous C hbound, LinearMap.mkContinuous_norm_le f hC hbound,
    fun _ _ ↦ rfl, fun z ↦ ?_⟩
  ext i
  exact congrArg Complex.ofReal (repr_eq_trace_mul b hb z i).symm

end selfAdjoint
