/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.RCLike.Basic

/-!
# Scaled supremum norms

On fields `a : ι → V` over a finite index type, with positive weights `w : ι → ℝ` on the values
and nonnegative weights `w' : κ → ℝ` on the values of one linear map `∂ : (ι → V) →ₗ[𝕜] (κ → V)`
(a lattice gradient, say), the **scaled supremum norm** is

  `‖a‖ = max (sup_i w i ‖a i‖) (sup_k w' k ‖(∂ a) k‖)`.

`ScaledSup S` is the type synonym of `ι → V` carrying this norm (`ScaledSupData` bundles the
weights and `∂`); it is the norm pulled back along the injective embedding
`a ↦ (w a, w' ∂ a)` (`ScaledSupData.embed`), a finite-dimensional normed space
(`ScaledSup.norm_def`, `ScaledSup.norm_le_iff`). With `∂ = 0` it is the weighted supremum norm.
The identity `ScaledSup.equiv : ScaledSup S ≃L[𝕜] (ι → V)` transports maps between the scaled and
the plain supremum norms; a linear map with pointwise scaled bounds is a continuous linear map
with the same operator bound (`ScaledSup.mkCLM`, `ScaledSup.norm_mkCLM_le`).

Intended home: `Mathlib/Analysis/Normed/Module/`.

## Searches

Mathlib `d13f23b7` has `SeminormedAddCommGroup.induced`, `NormedSpace.induced` and `PiLp`
(unweighted); no weighted supremum norm with derivatives on function spaces.
-/

@[expose] public section

open Finset

variable {𝕜 ι κ V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

variable (𝕜 ι κ V) in
/-- **Scaling data** for a scaled supremum norm on `ι → V`: positive weights on the values and
nonnegative weights on the values of a linear map `der`. -/
structure ScaledSupData where
  /-- The weights of the values. -/
  weight : ι → ℝ
  weight_pos : ∀ i, 0 < weight i
  /-- The weights of the derivative. -/
  derWeight : κ → ℝ
  derWeight_nonneg : ∀ k, 0 ≤ derWeight k
  /-- The derivative. -/
  der : (ι → V) →ₗ[𝕜] (κ → V)

namespace ScaledSupData

variable (S : ScaledSupData 𝕜 ι κ V)

/-- The scaled embedding `a ↦ (w a, w' ∂ a)`. -/
noncomputable def embed : (ι → V) →ₗ[𝕜] (ι → V) × (κ → V) :=
  LinearMap.prod (LinearMap.pi fun i ↦ ((S.weight i : ℝ) : 𝕜) • LinearMap.proj i)
    (LinearMap.pi fun k ↦ ((S.derWeight k : ℝ) : 𝕜) • (LinearMap.proj k ∘ₗ S.der))

theorem embed_apply (a : ι → V) :
    S.embed a = (fun i ↦ ((S.weight i : ℝ) : 𝕜) • a i,
      fun k ↦ ((S.derWeight k : ℝ) : 𝕜) • S.der a k) :=
  rfl

theorem embed_injective : Function.Injective S.embed := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  funext i
  have h := congrFun (congrArg Prod.fst ha) i
  simp only [embed_apply, Prod.fst_zero, Pi.zero_apply] at h
  have hw : ((S.weight i : ℝ) : 𝕜) ≠ 0 := by
    exact_mod_cast (S.weight_pos i).ne'
  simpa [hw] using h

end ScaledSupData

/-- **The fields with the scaled supremum norm** of the data `S`: the type synonym of `ι → V`. -/
@[nolint unusedArguments]
def ScaledSup (_S : ScaledSupData 𝕜 ι κ V) : Type _ := ι → V

namespace ScaledSup

variable {S : ScaledSupData 𝕜 ι κ V}

instance : AddCommGroup (ScaledSup S) := inferInstanceAs (AddCommGroup (ι → V))

instance : Module 𝕜 (ScaledSup S) := inferInstanceAs (Module 𝕜 (ι → V))

/-- The field underlying a scaled field. -/
def toFun (a : ScaledSup S) : ι → V := a

/-- The scaled field of a field. -/
def ofFun (S : ScaledSupData 𝕜 ι κ V) (a : ι → V) : ScaledSup S := a

@[simp] theorem toFun_ofFun (a : ι → V) : toFun (ofFun S a) = a := rfl

@[simp] theorem ofFun_toFun (a : ScaledSup S) : ofFun S (toFun a) = a := rfl

@[simp] theorem toFun_add (a b : ScaledSup S) : toFun (a + b) = toFun a + toFun b := rfl

@[simp] theorem toFun_sub (a b : ScaledSup S) : toFun (a - b) = toFun a - toFun b := rfl

@[simp] theorem toFun_neg (a : ScaledSup S) : toFun (-a) = -toFun a := rfl

@[simp] theorem toFun_zero : toFun (0 : ScaledSup S) = 0 := rfl

@[simp] theorem toFun_smul (c : 𝕜) (a : ScaledSup S) : toFun (c • a) = c • toFun a := rfl

instance [Finite ι] [FiniteDimensional 𝕜 V] : FiniteDimensional 𝕜 (ScaledSup S) :=
  inferInstanceAs (FiniteDimensional 𝕜 (ι → V))

variable [Fintype ι] [Fintype κ]

/-- The embedding on the synonym. -/
noncomputable def embedSyn (S : ScaledSupData 𝕜 ι κ V) : ScaledSup S →ₗ[𝕜] (ι → V) × (κ → V) :=
  S.embed

noncomputable instance : NormedAddCommGroup (ScaledSup S) :=
  NormedAddCommGroup.induced (ScaledSup S) ((ι → V) × (κ → V)) (embedSyn S) S.embed_injective

noncomputable instance : NormedSpace 𝕜 (ScaledSup S) :=
  NormedSpace.induced 𝕜 (ScaledSup S) ((ι → V) × (κ → V)) (embedSyn S)

theorem norm_def (a : ScaledSup S) : ‖a‖ = ‖S.embed (toFun a)‖ := rfl

/-- **The scaled supremum norm**: `‖a‖ ≤ C` iff `w i ‖a i‖ ≤ C` and `w' k ‖(∂ a) k‖ ≤ C`. -/
theorem norm_le_iff {a : ScaledSup S} {C : ℝ} (hC : 0 ≤ C) :
    ‖a‖ ≤ C ↔ (∀ i, S.weight i * ‖toFun a i‖ ≤ C) ∧
      ∀ k, S.derWeight k * ‖S.der (toFun a) k‖ ≤ C := by
  rw [norm_def, ScaledSupData.embed_apply, Prod.norm_def, max_le_iff,
    pi_norm_le_iff_of_nonneg hC, pi_norm_le_iff_of_nonneg hC]
  simp only [norm_smul, RCLike.norm_ofReal, abs_of_pos (S.weight_pos _),
    abs_of_nonneg (S.derWeight_nonneg _)]

theorem weight_mul_norm_le (a : ScaledSup S) (i : ι) : S.weight i * ‖toFun a i‖ ≤ ‖a‖ :=
  ((norm_le_iff (norm_nonneg a)).1 le_rfl).1 i

theorem derWeight_mul_norm_le (a : ScaledSup S) (k : κ) :
    S.derWeight k * ‖S.der (toFun a) k‖ ≤ ‖a‖ :=
  ((norm_le_iff (norm_nonneg a)).1 le_rfl).2 k

/-- **A linear map with a scaled bound** is a continuous linear map with the same operator bound:
if `‖f a‖ ≤ C ‖a‖`, then `‖mkCLM f C h‖ ≤ C` (`norm_mkCLM_le`). -/
noncomputable def mkCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : ScaledSup S →ₗ[𝕜] F) (C : ℝ) (h : ∀ a, ‖f a‖ ≤ C * ‖a‖) : ScaledSup S →L[𝕜] F :=
  f.mkContinuous C h

@[simp] theorem mkCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : ScaledSup S →ₗ[𝕜] F) (C : ℝ) (h : ∀ a, ‖f a‖ ≤ C * ‖a‖) (a : ScaledSup S) :
    mkCLM f C h a = f a :=
  rfl

theorem norm_mkCLM_le {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : ScaledSup S →ₗ[𝕜] F) {C : ℝ} (hC : 0 ≤ C) (h : ∀ a, ‖f a‖ ≤ C * ‖a‖) :
    ‖mkCLM f C h‖ ≤ C :=
  LinearMap.mkContinuous_norm_le f hC h

/-- **Equal scaling data give isometric spaces**: the identity of the underlying fields. -/
noncomputable def isometryEquivOfEq {T : ScaledSupData 𝕜 ι κ V} (h : S = T) :
    ScaledSup S ≃ₗᵢ[𝕜] ScaledSup T where
  toFun a := ofFun T (toFun a)
  invFun a := ofFun S (toFun a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' a := by
    subst h
    rfl

@[simp] theorem toFun_isometryEquivOfEq {T : ScaledSupData 𝕜 ι κ V} (h : S = T)
    (a : ScaledSup S) : toFun (isometryEquivOfEq h a) = toFun a :=
  rfl

variable [FiniteDimensional 𝕜 V]

instance : CompleteSpace (ScaledSup S) := FiniteDimensional.completeSpace 𝕜 (ScaledSup S)

variable (S) in
/-- The identity from the scaled to the plain supremum norm, a continuous linear equivalence. -/
noncomputable def equiv : ScaledSup S ≃L[𝕜] (ι → V) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := toFun
      invFun := ofFun S
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp] theorem equiv_apply (a : ScaledSup S) : equiv S a = toFun a := rfl

@[simp] theorem equiv_symm_apply (a : ι → V) : (equiv S).symm a = ofFun S a := rfl

end ScaledSup

end
