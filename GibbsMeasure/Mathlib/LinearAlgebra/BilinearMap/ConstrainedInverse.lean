/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-!
# Inverting a bilinear form on a submodule against a pairing

A linear `𝔊 : N →ₗ[R] M` with values in a submodule `K` and `β δ (𝔊 w) = p δ w` for `δ ∈ K`
inverts a bilinear form `β` on `K` against a pairing `p`. For `β` nondegenerate on `K`:

* `Submodule.mem_and_forall_add_add_eq_zero_iff_add_add_eq_zero`: the equations
  `p δ J + β δ A + p δ v = 0` on `K` for `A ∈ K` are `A + 𝔊 J + 𝔊 v = 0`;
* `Submodule.eq_sub_apply_of_sub_mem`: for `ρ` with `p δ (ρ x) = β δ x`, `x - 𝔊 (ρ x)` is the only
  `β`-orthogonal `y` with `x - y ∈ K`;
* `Submodule.exists_forall_mem_and_forall_apply_apply_eq`: in finite dimension such a `𝔊` exists;
  it is unique (`Submodule.eq_of_forall_mem_and_forall_apply_apply_eq`);
* `Submodule.eq_zero_of_mem_span_singleton_of_forall_apply_eq_zero`,
  `Submodule.apply_smulRight_eq_of_mem_span_singleton`: on a line `𝕜 ∙ u` with `β u u ≠ 0`, `β` is
  nondegenerate and `𝔊 w = (β u u)⁻¹ p u w • u` inverts it.
-/

@[expose] public section

namespace Submodule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {K : Submodule R M} {β : M →ₗ[R] M →ₗ[R] R} {p : M →ₗ[R] N →ₗ[R] R} {𝔊 : N →ₗ[R] M}

/-- **The equations on `K` as a fixed-point equation**: for `𝔊` inverting `β` on `K` against `p`
and `β` nondegenerate on `K`, `A ∈ K` with `p δ J + β δ A + p δ v = 0` for every `δ ∈ K` iff
`A + 𝔊 J + 𝔊 v = 0`. -/
theorem mem_and_forall_add_add_eq_zero_iff_add_add_eq_zero (h𝔊K : ∀ w, 𝔊 w ∈ K)
    (h𝔊 : ∀ δ ∈ K, ∀ w, β δ (𝔊 w) = p δ w) (hβ : ∀ A ∈ K, (∀ δ ∈ K, β δ A = 0) → A = 0)
    (A : M) (J v : N) :
    (A ∈ K ∧ ∀ δ ∈ K, p δ J + β δ A + p δ v = 0) ↔ A + 𝔊 J + 𝔊 v = 0 := by
  constructor
  · rintro ⟨hA, h⟩
    refine hβ _ (K.add_mem (K.add_mem hA (h𝔊K J)) (h𝔊K v)) fun δ hδ ↦ ?_
    rw [map_add, map_add, h𝔊 δ hδ, h𝔊 δ hδ]
    linear_combination h δ hδ
  · intro h
    have hA : A = -(𝔊 J + 𝔊 v) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact h)
    subst hA
    refine ⟨K.neg_mem (K.add_mem (h𝔊K J) (h𝔊K v)), fun δ hδ ↦ ?_⟩
    rw [map_neg, map_add, h𝔊 δ hδ, h𝔊 δ hδ]
    ring

/-- `x - 𝔊 (ρ x)` is `β`-orthogonal to `K` when `ρ` represents `β` against `p`. -/
theorem apply_sub_apply_eq_zero_of_mem {ρ : M →ₗ[R] N} (hρ : ∀ δ x, p δ (ρ x) = β δ x)
    (h𝔊 : ∀ δ ∈ K, ∀ w, β δ (𝔊 w) = p δ w) {δ : M} (hδ : δ ∈ K) (x : M) :
    β δ (x - 𝔊 (ρ x)) = 0 := by
  rw [map_sub, h𝔊 δ hδ, hρ, sub_self]

/-- **Uniqueness of the `β`-orthogonal part**: for `β` nondegenerate on `K`, if `x - y ∈ K` and
`β δ y = 0` for every `δ ∈ K`, then `y = x - 𝔊 (ρ x)`. -/
theorem eq_sub_apply_of_sub_mem {ρ : M →ₗ[R] N} (hρ : ∀ δ x, p δ (ρ x) = β δ x)
    (h𝔊K : ∀ w, 𝔊 w ∈ K) (h𝔊 : ∀ δ ∈ K, ∀ w, β δ (𝔊 w) = p δ w)
    (hβ : ∀ A ∈ K, (∀ δ ∈ K, β δ A = 0) → A = 0) {x y : M} (hxy : x - y ∈ K)
    (hy : ∀ δ ∈ K, β δ y = 0) : y = x - 𝔊 (ρ x) := by
  have h := hβ (x - y - 𝔊 (ρ x)) (K.sub_mem hxy (h𝔊K _)) fun δ hδ ↦ by
    rw [map_sub, map_sub, hy δ hδ, h𝔊 δ hδ, hρ, sub_zero, sub_self]
  rw [sub_right_comm, sub_eq_zero] at h
  exact h.symm

/-- **The equations on `K` through `𝔓 = 𝔊 ∘ ρ`**: for `β` nondegenerate on `K`,
`p δ J + β δ x + p δ v = 0` for every `δ ∈ K` iff `𝔊 (ρ x) + 𝔊 J + 𝔊 v = 0`. -/
theorem forall_add_add_eq_zero_iff_add_add_eq_zero {ρ : M →ₗ[R] N}
    (hρ : ∀ δ x, p δ (ρ x) = β δ x) (h𝔊K : ∀ w, 𝔊 w ∈ K) (h𝔊 : ∀ δ ∈ K, ∀ w, β δ (𝔊 w) = p δ w)
    (hβ : ∀ A ∈ K, (∀ δ ∈ K, β δ A = 0) → A = 0) (x : M) (J v : N) :
    (∀ δ ∈ K, p δ J + β δ x + p δ v = 0) ↔ 𝔊 (ρ x) + 𝔊 J + 𝔊 v = 0 := by
  rw [← mem_and_forall_add_add_eq_zero_iff_add_add_eq_zero h𝔊K h𝔊 hβ, and_iff_right (h𝔊K _)]
  refine forall₂_congr fun δ hδ ↦ ?_
  rw [h𝔊 δ hδ, hρ]

/-- **Uniqueness of the inverse of `β` on `K` against `p`**: for `β` nondegenerate on `K`, two
maps with values in `K` inverting `β` on `K` against `p` are equal. -/
theorem eq_of_forall_mem_and_forall_apply_apply_eq
    (hβ : ∀ A ∈ K, (∀ δ ∈ K, β δ A = 0) → A = 0) {𝔊' : N →ₗ[R] M} (h𝔊K : ∀ w, 𝔊 w ∈ K)
    (h𝔊 : ∀ δ ∈ K, ∀ w, β δ (𝔊 w) = p δ w) (h𝔊K' : ∀ w, 𝔊' w ∈ K)
    (h𝔊' : ∀ δ ∈ K, ∀ w, β δ (𝔊' w) = p δ w) : 𝔊 = 𝔊' :=
  LinearMap.ext fun w ↦ sub_eq_zero.1 <| hβ _ (K.sub_mem (h𝔊K w) (h𝔊K' w)) fun δ hδ ↦ by
    rw [map_sub, h𝔊 δ hδ, h𝔊' δ hδ, sub_self]

/-- **The `β`-orthogonal part exists and is unique**: for `ρ` representing `β` against `p` and `β`
nondegenerate on `K`, exactly one `y` has `x - y ∈ K` and `β δ y = 0` for every `δ ∈ K`. -/
theorem existsUnique_sub_mem_and_forall_apply_eq_zero {ρ : M →ₗ[R] N}
    (hρ : ∀ δ x, p δ (ρ x) = β δ x) (h𝔊K : ∀ w, 𝔊 w ∈ K) (h𝔊 : ∀ δ ∈ K, ∀ w, β δ (𝔊 w) = p δ w)
    (hβ : ∀ A ∈ K, (∀ δ ∈ K, β δ A = 0) → A = 0) (x : M) :
    ∃! y, x - y ∈ K ∧ ∀ δ ∈ K, β δ y = 0 :=
  ⟨x - 𝔊 (ρ x), ⟨by rw [sub_sub_cancel]; exact h𝔊K _,
    fun _ hδ ↦ apply_sub_apply_eq_zero_of_mem hρ h𝔊 hδ x⟩,
    fun _ hy ↦ eq_sub_apply_of_sub_mem hρ h𝔊K h𝔊 hβ hy.1 hy.2⟩

/-- **Existence of the inverse of `b` on `U` against `q`** in finite dimension: if `b` is
nondegenerate on `U`, some `𝔊` with values in `U` has `b δ (𝔊 w) = q δ w` for every `δ ∈ U`. -/
theorem exists_forall_mem_and_forall_apply_apply_eq {𝕜 V W : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W] {U : Submodule 𝕜 V} [FiniteDimensional 𝕜 U]
    {b : V →ₗ[𝕜] V →ₗ[𝕜] 𝕜} (hb : ∀ A ∈ U, (∀ δ ∈ U, b δ A = 0) → A = 0)
    (q : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜) :
    ∃ 𝔊 : W →ₗ[𝕜] V, (∀ w, 𝔊 w ∈ U) ∧ ∀ δ ∈ U, ∀ w, b δ (𝔊 w) = q δ w := by
  have hψ : Function.Injective (b.flip.compl₁₂ U.subtype U.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x hx ↦ Subtype.ext (hb x x.2 fun δ hδ ↦ by
      simpa using LinearMap.congr_fun hx ⟨δ, hδ⟩)
  obtain ⟨e, he⟩ : ∃ e : U ≃ₗ[𝕜] Module.Dual 𝕜 U,
      ∀ x, e x = b.flip.compl₁₂ U.subtype U.subtype x :=
    ⟨LinearMap.linearEquivOfInjective _ hψ Subspace.dual_finrank_eq.symm, fun _ ↦ rfl⟩
  refine ⟨U.subtype ∘ₗ e.symm.toLinearMap ∘ₗ (q.compl₁₂ U.subtype LinearMap.id).flip,
    fun w ↦ (e.symm _).2, fun δ hδ w ↦ ?_⟩
  have h := LinearMap.congr_fun (e.apply_symm_apply ((q.compl₁₂ U.subtype LinearMap.id).flip w))
    ⟨δ, hδ⟩
  rw [he] at h
  simpa using h

/-- **Witness** on `ℤ²`, `p` the dot product, `K = {x | x 1 = 0}`, `β = !![1, 1; 1, 2]`,
`𝔊 w = (w 0, 0)`, `x = (1, 1)`, `J = (-2, 5)`, `v = 0`. Exercises: (iii) NON-DEGENERACY: `β ≠ p`,
`J ∉ K`, `x - 𝔊 (ρ x) ≠ 0`. -/
theorem exists_forall_add_add_eq_zero_witness :
    ∃ (K : Submodule ℤ (Fin 2 → ℤ)) (β p : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ)
      (𝔊 ρ : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)) (x J : Fin 2 → ℤ),
      (∀ δ y, p δ (ρ y) = β δ y) ∧ (∀ w, 𝔊 w ∈ K) ∧ (∀ δ ∈ K, ∀ w, β δ (𝔊 w) = p δ w) ∧
      (∀ A ∈ K, (∀ δ ∈ K, β δ A = 0) → A = 0) ∧ β ≠ p ∧ J ∉ K ∧ x - 𝔊 (ρ x) ≠ 0 ∧
      ∀ δ ∈ K, p δ J + β δ x + p δ 0 = 0 := by
  have hK : ∀ z : Fin 2 → ℤ,
      z ∈ LinearMap.ker (LinearMap.proj 1 : (Fin 2 → ℤ) →ₗ[ℤ] ℤ) ↔ z 1 = 0 := fun _ ↦ Iff.rfl
  refine ⟨LinearMap.ker (LinearMap.proj 1), Matrix.toLinearMap₂' ℤ !![1, 1; 1, 2],
    Matrix.toLinearMap₂' ℤ 1, Matrix.toLin' !![1, 0; 0, 0], Matrix.toLin' !![1, 1; 1, 2],
    ![1, 1], ![-2, 5], fun δ y ↦ ?_, fun w ↦ ?_, fun δ hδ w ↦ ?_, fun A hA h ↦ ?_, fun h ↦ ?_,
    ?_, fun h ↦ ?_, fun δ hδ ↦ ?_⟩
  · simp [Matrix.toLinearMap₂'_apply', Matrix.toLin'_apply]
  · rw [hK]
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hK] at hδ
    simp [Matrix.toLinearMap₂'_apply', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, hδ]
  · rw [hK] at hA
    have h1 := h ![1, 0] (by rw [hK]; simp)
    simp [Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA] at h1
    funext i
    fin_cases i <;> simp [h1, hA]
  · have h1 := LinearMap.congr_fun₂ h ![1, 0] ![0, 1]
    simp [Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
  · rw [hK]
    simp
  · have h1 := congrFun h 1
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two] at h1
  · rw [hK] at hδ
    simp [Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_two, hδ]

/-- **A nonisotropic vector spans a nondegenerate line**: for `β u u ≠ 0`, the only `A ∈ 𝕜 ∙ u`
with `β δ A = 0` for every `δ ∈ 𝕜 ∙ u` is `0` (`LinearMap.span_singleton_inf_orthogonal_eq_bot`). -/
theorem eq_zero_of_mem_span_singleton_of_forall_apply_eq_zero {𝕜 V : Type*} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V] {β : V →ₗ[𝕜] V →ₗ[𝕜] 𝕜} {u : V} (hu : β u u ≠ 0) {A : V}
    (hA : A ∈ 𝕜 ∙ u) (h : ∀ δ ∈ 𝕜 ∙ u, β δ A = 0) : A = 0 := by
  have hmem : A ∈ (𝕜 ∙ u) ⊓ (𝕜 ∙ u).orthogonalBilin β := ⟨hA, h⟩
  rwa [LinearMap.span_singleton_inf_orthogonal_eq_bot β u hu, Submodule.mem_bot] at hmem

/-- **The inverse of `β` on a nonisotropic line against `p`**: for `β u u ≠ 0`,
`𝔊 w = (β u u)⁻¹ p u w • u` has values in `𝕜 ∙ u` and `β δ (𝔊 w) = p δ w` for `δ ∈ 𝕜 ∙ u`. -/
theorem apply_smulRight_eq_of_mem_span_singleton {𝕜 V W : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W] {β : V →ₗ[𝕜] V →ₗ[𝕜] 𝕜} {u : V}
    (hu : β u u ≠ 0) (p : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜) {δ : V} (hδ : δ ∈ 𝕜 ∙ u) (w : W) :
    β δ (((β u u)⁻¹ • p u).smulRight u w) = p δ w := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hδ
  simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]
  field_simp

/-- **Witness** on `ℚ²`: `β = !![0, 1; 1, 0]`, `p` the dot product, `u = (1, 1)`; `β` has the
isotropic vector `e = (1, 0)` and `β ≠ p`. Exercises: (iii) NON-DEGENERACY: `β u u ≠ 0` is not
automatic. -/
theorem eq_zero_of_mem_span_singleton_witness :
    ∃ (β p : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ) (u e : Fin 2 → ℚ),
      β u u ≠ 0 ∧ e ≠ 0 ∧ β e e = 0 ∧ β ≠ p := by
  refine ⟨Matrix.toLinearMap₂' ℚ !![0, 1; 1, 0], Matrix.toLinearMap₂' ℚ 1, ![1, 1], ![1, 0], ?_,
    fun h ↦ ?_, ?_, fun h ↦ ?_⟩
  · simp [Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have h1 := congrFun h 0
    simp at h1
  · simp [Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have h1 := LinearMap.congr_fun₂ h ![1, 0] ![1, 0]
    simp [Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

end Submodule

/-- info:
'Submodule.mem_and_forall_add_add_eq_zero_iff_add_add_eq_zero'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.mem_and_forall_add_add_eq_zero_iff_add_add_eq_zero

/-- info:
'Submodule.apply_sub_apply_eq_zero_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.apply_sub_apply_eq_zero_of_mem

/-- info:
'Submodule.eq_sub_apply_of_sub_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.eq_sub_apply_of_sub_mem

/-- info:
'Submodule.forall_add_add_eq_zero_iff_add_add_eq_zero'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.forall_add_add_eq_zero_iff_add_add_eq_zero

/-- info:
'Submodule.exists_forall_add_add_eq_zero_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.exists_forall_add_add_eq_zero_witness

/-- info:
'Submodule.eq_of_forall_mem_and_forall_apply_apply_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.eq_of_forall_mem_and_forall_apply_apply_eq

/-- info:
'Submodule.existsUnique_sub_mem_and_forall_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.existsUnique_sub_mem_and_forall_apply_eq_zero

/-- info:
'Submodule.exists_forall_mem_and_forall_apply_apply_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.exists_forall_mem_and_forall_apply_apply_eq

/-- info:
'Submodule.eq_zero_of_mem_span_singleton_of_forall_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.eq_zero_of_mem_span_singleton_of_forall_apply_eq_zero

/-- info:
'Submodule.apply_smulRight_eq_of_mem_span_singleton'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.apply_smulRight_eq_of_mem_span_singleton

/-- info:
'Submodule.eq_zero_of_mem_span_singleton_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.eq_zero_of_mem_span_singleton_witness
