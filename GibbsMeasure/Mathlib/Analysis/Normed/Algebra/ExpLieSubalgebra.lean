/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubmodule
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.RepresentationTheory.Basic

/-!
# The Lie algebra of a closed subgroup of the units, as a Lie subalgebra

Let `𝔸` be a complete normed `ℝ`-algebra and `H` a closed subgroup of its units.
Its Lie algebra `H.expSubmodule hH = {x | ∀ t, exp (t • x) ∈ H}` is a closed subspace
(`Subgroup.isClosed_expSubmodule`: a limit of exponentials of elements of `H` is one) and is
closed under the commutator (`Subgroup.lie_mem_expSubmodule`): the curve
`s ↦ exp (s • x) * y * exp (-(s • x))` stays in the Lie algebra (conjugation by elements of `H`),
and its derivative at `0` is `x * y - y * x`, a limit of difference quotients in the closed
subspace. Hence `H.expLieSubalgebra hH`, a real Lie subalgebra of `𝔸` with the commutator
bracket (`LieRing.ofAssociativeRing`, a local instance as in Mathlib), and the **adjoint
representation** `H.expAdjoint hH` of `H` on it, `u • x = u x u⁻¹`, by Lie algebra automorphisms
(`Subgroup.expAdjoint_lie`).

This is the Lie algebra of a closed linear group (a matrix Lie group when `𝔸` is a matrix
algebra), as in Hall, *Lie Groups, Lie Algebras, and Representations*, Thm 3.20.

Searched (2026-10-27): pinned Mathlib has `GroupLieAlgebra I G` for abstract Lie groups (tangent
space at `1`, no exponential map, no adjoint representation, no Lie group structure on matrix
groups) and the Lie algebras of the classical groups as explicit subalgebras
(`LieAlgebra.Orthogonal`, `skewAdjointLieSubalgebra`); no Lie algebra of a closed subgroup.
-/

@[expose] public section

open Filter Topology NormedSpace

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  {H : Subgroup 𝔸ˣ}

/-- The unit `exp x`. -/
theorem isUnit_exp_real (x : 𝔸) : IsUnit (exp x) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  exact isUnit_exp x

/-- The unit `exp x` lies in `H` when its underlying element is the image of one. -/
theorem isUnit_exp_unit_mem {x : 𝔸} (hx : exp x ∈ Units.val '' (H : Set 𝔸ˣ)) :
    (isUnit_exp_real x).unit ∈ H := by
  obtain ⟨u, hu, hux⟩ := hx
  have h : (isUnit_exp_real x).unit = u := Units.ext ((IsUnit.unit_spec _).trans hux.symm)
  rwa [h]

/-- **The Lie algebra of a closed subgroup is closed**: if `x n → x` and every `exp (t • x n)` lies
in `H`, then `exp (t • x)`, their limit, does. -/
theorem isClosed_expSubmodule (hH : IsClosed (H : Set 𝔸ˣ)) :
    IsClosed (H.expSubmodule hH : Set 𝔸) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  refine isClosed_of_closure_subset fun x hx t ↦ ?_
  have : (𝓝[(H.expSubmodule hH : Set 𝔸)] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  refine exp_mem_of_tendsto hH (l := 𝓝[(H.expSubmodule hH : Set 𝔸)] x)
    (u := fun y ↦ (isUnit_exp_real (t • y)).unit) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy using isUnit_exp_unit_mem (hy t)
  · simp only [IsUnit.unit_spec]
    exact ((exp_continuous.comp (continuous_const_smul t)).tendsto x).mono_left
      nhdsWithin_le_nhds

/-- `exp (s • x)` as a unit of `H`, for `x` in the Lie algebra. -/
noncomputable def expUnit (hH : IsClosed (H : Set 𝔸ˣ)) {x : 𝔸} (hx : x ∈ H.expSubmodule hH)
    (s : ℝ) : H :=
  ⟨(isUnit_exp_real (s • x)).unit, isUnit_exp_unit_mem (hx s)⟩

@[simp]
theorem coe_expUnit (hH : IsClosed (H : Set 𝔸ˣ)) {x : 𝔸} (hx : x ∈ H.expSubmodule hH) (s : ℝ) :
    (((H.expUnit hH hx s : H) : 𝔸ˣ) : 𝔸) = exp (s • x) :=
  rfl

theorem coe_expUnit_inv (hH : IsClosed (H : Set 𝔸ˣ)) {x : 𝔸} (hx : x ∈ H.expSubmodule hH)
    (s : ℝ) : ((((H.expUnit hH hx s : H) : 𝔸ˣ)⁻¹ : 𝔸ˣ) : 𝔸) = exp (s • -x) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  refine Units.inv_eq_of_mul_eq_one_left ?_
  rw [coe_expUnit, smul_neg, ← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel,
    exp_zero]

/-- **The Lie algebra of a closed subgroup is closed under commutators**: the curve
`c s = exp (s • x) * y * exp (s • -x)` lies in the Lie algebra (conjugation by `exp (s • x) ∈ H`),
`c 0 = y` and `c' 0 = x * y - y * x`, so `x * y - y * x` is the limit of the difference
quotients `s⁻¹ • (c s - y)` in the closed subspace. -/
theorem lie_mem_expSubmodule (hH : IsClosed (H : Set 𝔸ˣ)) {x y : 𝔸}
    (hx : x ∈ H.expSubmodule hH) (hy : y ∈ H.expSubmodule hH) :
    x * y - y * x ∈ H.expSubmodule hH := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  set c : ℝ → 𝔸 := fun s ↦ exp (s • x) * y * exp (s • -x) with hc
  have hmem (s : ℝ) : c s ∈ H.expSubmodule hH := by
    have h := units_mul_mul_inv_mem_expSubmodule (𝔸 := 𝔸) hH (H.expUnit hH hx s).2 hy
    rwa [coe_expUnit, coe_expUnit_inv] at h
  have hderiv : HasDerivAt c (x * y - y * x) 0 := by
    have h := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) x 0).mul_const y).mul
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-x) 0)
    simp only [zero_smul, exp_zero, one_mul, mul_one] at h
    convert h using 1
    noncomm_ring
  have hc0 : c 0 = y := by simp [hc]
  have hlim := hderiv.tendsto_slope_zero
  simp only [zero_add, hc0] at hlim
  refine (isClosed_expSubmodule hH).mem_of_tendsto hlim
    (Eventually.of_forall fun s ↦ ?_)
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem s) hy)

/-- **The Lie algebra of a closed subgroup** `H` of `𝔸ˣ`: the `x` with `exp (t • x) ∈ H` for every
real `t`, a real Lie subalgebra of `𝔸` with the commutator bracket. -/
noncomputable def expLieSubalgebra (H : Subgroup 𝔸ˣ) (hH : IsClosed (H : Set 𝔸ˣ)) :
    LieSubalgebra ℝ 𝔸 where
  toSubmodule := H.expSubmodule hH
  lie_mem' {x y} hx hy := by
    rw [Ring.lie_def]
    exact lie_mem_expSubmodule hH hx hy

@[simp]
theorem expLieSubalgebra_toSubmodule (hH : IsClosed (H : Set 𝔸ˣ)) :
    (H.expLieSubalgebra hH).toSubmodule = H.expSubmodule hH :=
  rfl

theorem mem_expLieSubalgebra (hH : IsClosed (H : Set 𝔸ˣ)) {x : 𝔸} :
    x ∈ H.expLieSubalgebra hH ↔ ∀ t : ℝ, exp (t • x) ∈ Units.val '' (H : Set 𝔸ˣ) :=
  Iff.rfl

theorem isClosed_expLieSubalgebra (hH : IsClosed (H : Set 𝔸ˣ)) :
    IsClosed (H.expLieSubalgebra hH : Set 𝔸) :=
  isClosed_expSubmodule hH

/-- The trivial group has the zero Lie algebra: `exp (t • x) = 1` for all `t`
differentiates to `x = 0`. -/
theorem expLieSubalgebra_bot : (⊥ : Subgroup 𝔸ˣ).expLieSubalgebra
    (by simp) = ⊥ := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  refine (LieSubalgebra.eq_bot_iff _).2 fun x hx ↦ ?_
  have hconst : (fun t : ℝ ↦ exp (t • x)) = fun _ ↦ 1 := funext fun t ↦ by
    obtain ⟨u, hu, hux⟩ := hx t
    rw [← hux, Subgroup.mem_bot.1 hu, Units.val_one]
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) x 0
  rw [hconst] at h
  simpa using ((hasDerivAt_const (0 : ℝ) (1 : 𝔸)).unique h).symm

/-- The whole group of units has the whole algebra as its Lie algebra. -/
theorem expLieSubalgebra_top : (⊤ : Subgroup 𝔸ˣ).expLieSubalgebra
    (by simp) = ⊤ := by
  refine eq_top_iff.2 fun x _ t ↦ ?_
  exact ⟨(isUnit_exp_real (t • x)).unit, Subgroup.mem_top _, rfl⟩

/-! ### The adjoint representation -/

/-- Conjugation by an element of `H` as a linear map of the Lie algebra: `x ↦ u x u⁻¹`. -/
noncomputable def expAdjointMap (hH : IsClosed (H : Set 𝔸ˣ)) (u : H) :
    H.expLieSubalgebra hH →ₗ[ℝ] H.expLieSubalgebra hH where
  toFun x := ⟨((u : 𝔸ˣ) : 𝔸) * x * ↑((u : 𝔸ˣ)⁻¹),
    units_mul_mul_inv_mem_expSubmodule hH u.2 x.2⟩
  map_add' x y := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' c x := Subtype.ext (by simp)

@[simp]
theorem coe_expAdjointMap (hH : IsClosed (H : Set 𝔸ˣ)) (u : H) (x : H.expLieSubalgebra hH) :
    (H.expAdjointMap hH u x : 𝔸) = ((u : 𝔸ˣ) : 𝔸) * x * ↑((u : 𝔸ˣ)⁻¹) :=
  rfl

/-- **The adjoint representation** `Ad u x = u x u⁻¹` of a closed subgroup on its Lie algebra. -/
noncomputable def expAdjoint (hH : IsClosed (H : Set 𝔸ˣ)) :
    Representation ℝ H (H.expLieSubalgebra hH) where
  toFun := H.expAdjointMap hH
  map_one' := LinearMap.ext fun x ↦ Subtype.ext (by simp)
  map_mul' u v := LinearMap.ext fun x ↦ Subtype.ext (by
    simp only [coe_expAdjointMap, Subgroup.coe_mul, Units.val_mul, mul_inv_rev,
      Module.End.mul_apply]
    noncomm_ring)

@[simp]
theorem coe_expAdjoint_apply (hH : IsClosed (H : Set 𝔸ˣ)) (u : H) (x : H.expLieSubalgebra hH) :
    (H.expAdjoint hH u x : 𝔸) = ((u : 𝔸ˣ) : 𝔸) * x * ↑((u : 𝔸ˣ)⁻¹) :=
  rfl

/-- **The adjoint representation acts by Lie algebra automorphisms**:
`Ad u ⁅x, y⁆ = ⁅Ad u x, Ad u y⁆`. -/
theorem expAdjoint_lie (hH : IsClosed (H : Set 𝔸ˣ)) (u : H) (x y : H.expLieSubalgebra hH) :
    H.expAdjoint hH u ⁅x, y⁆ = ⁅H.expAdjoint hH u x, H.expAdjoint hH u y⁆ := by
  refine Subtype.ext ?_
  simp only [coe_expAdjoint_apply, LieSubalgebra.coe_bracket, Ring.lie_def]
  have h : (↑((u : 𝔸ˣ)⁻¹) : 𝔸) * ((u : 𝔸ˣ) : 𝔸) = 1 := Units.inv_mul _
  calc ((u : 𝔸ˣ) : 𝔸) * ((x : 𝔸) * y - y * x) * ↑((u : 𝔸ˣ)⁻¹)
      = ((u : 𝔸ˣ) : 𝔸) * x * (↑((u : 𝔸ˣ)⁻¹) * ((u : 𝔸ˣ) : 𝔸)) * y * ↑((u : 𝔸ˣ)⁻¹) -
        ((u : 𝔸ˣ) : 𝔸) * y * (↑((u : 𝔸ˣ)⁻¹) * ((u : 𝔸ˣ) : 𝔸)) * x * ↑((u : 𝔸ˣ)⁻¹) := by
        rw [h]; noncomm_ring
    _ = _ := by noncomm_ring

end Subgroup
