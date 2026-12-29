/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ConjInvariant
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TraceBasisProjection
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogIdeal

/-!
# Unitarily invariant subspaces are ideals for the commutator, and the trace projection

* `Submodule.lie_mem_of_unitary_conj_mem`: a closed complex subspace `N` of a C⋆-algebra with
  `u n u⋆ ∈ N` for the unitaries `u` contains `[a, n]` for all `a` and all `n ∈ N`;
* `Submodule.IsUnitaryConjInvariant.unitary_conj_mem_span`: the complex span of an invariant real
  subspace is such a subspace;
* `PositiveLinearMap.starProjection_star`, `PositiveLinearMap.starProjection_unitary_conj`: the
  trace projection of a faithful positive trace onto a star-closed subspace commutes with the star,
  and with the conjugations if the subspace is invariant;
* `Submodule.IsUnitaryConjInvariant.exists_traceProjection`: its formula and these properties at the
  complex span of an invariant real subspace of the self-adjoint elements.
-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder

namespace Submodule

section Ideal

variable {A : Type*} [CStarAlgebra A]

/-- **A closed unitarily invariant complex subspace is an ideal for the commutator**: the
derivative at `0` of `t ↦ e^{itx} n e^{-itx} ∈ N` is `i [x, n]`, for `x` self-adjoint. -/
theorem lie_mem_of_unitary_conj_mem {N : Submodule ℂ A} (hN : IsClosed (N : Set A))
    (hu : ∀ u : unitary A, ∀ n ∈ N, (u : A) * n * star (u : A) ∈ N) (a : A) {n : A}
    (hn : n ∈ N) : ⁅a, n⁆ ∈ N := by
  have hz (w : A) : N.mkQL w = 0 ↔ w ∈ N := by
    simp [Submodule.mkQL_apply, Submodule.Quotient.mk_eq_zero]
  have hsa : ∀ x : selfAdjoint A, ⁅(x : A), n⁆ ∈ N := fun x ↦ by
    have hd := NormedSpace.hasDerivAt_exp_smul_mul_mul_exp_neg_smul (Complex.I • (x : A)) n 0
    have hm : ∀ t : ℝ, NormedSpace.exp (t • (Complex.I • (x : A))) * n *
        NormedSpace.exp (-(t • (Complex.I • (x : A)))) ∈ N := fun t ↦ by
      have h1 := hu (selfAdjoint.expUnitary (t • x)) n hn
      have h2 : ((selfAdjoint.expUnitary (t • x) : unitary A) : A) =
          NormedSpace.exp (t • (Complex.I • (x : A))) := by
        rw [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, smul_comm]
      have h3 : star (NormedSpace.exp (t • (Complex.I • (x : A)))) =
          NormedSpace.exp (-(t • (Complex.I • (x : A)))) := by
        rw [NormedSpace.star_exp, star_smul, star_smul, selfAdjoint.mem_iff.1 x.2, star_trivial,
          Complex.star_def, Complex.conj_I, neg_smul, smul_neg]
      rwa [h2, h3] at h1
    have h1 := (N.mkQL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    have h2 := h1.unique ((hasDerivAt_const (0 : ℝ) (0 : A ⧸ N)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (hz _).2 (hm t)))
    have h3 := (hz _).1 h2
    simp only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one] at h3
    have h4 := N.smul_mem (-Complex.I) h3
    rwa [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
      one_smul] at h4
  have h : ⁅a, n⁆ = ⁅((realPart a : selfAdjoint A) : A), n⁆ +
      Complex.I • ⁅((imaginaryPart a : selfAdjoint A) : A), n⁆ := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart a]
    simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  rw [h]
  exact N.add_mem (hsa _) (N.smul_mem _ (hsa _))

/-- **The complex span of an invariant real subspace is unitarily invariant.** -/
theorem IsUnitaryConjInvariant.unitary_conj_mem_span {𝔤 : Submodule ℝ A}
    [h𝔤 : 𝔤.IsUnitaryConjInvariant] (u : unitary A) {n : A}
    (hn : n ∈ span ℂ (𝔤 : Set A)) : (u : A) * n * star (u : A) ∈ span ℂ (𝔤 : Set A) := by
  induction hn using Submodule.span_induction with
  | mem x hx => exact subset_span (Unitary.le_comap_conjRep_iff.1 (h𝔤.le_comap u) x hx)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact smul_mem _ c hx

end Ideal

end Submodule

namespace PositiveLinearMap

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ}

/-- A positive trace which is definite on the self-adjoint elements is faithful. -/
theorem eq_zero_of_map_star_mul_self_of_trace (htr : ∀ x y, τ (x * y) = τ (y * x))
    (h0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < (τ ((x : A) * x)).re) (a : A)
    (ha : τ (star a * a) = 0) : a = 0 := by
  obtain ⟨x, hx⟩ : ∃ x : selfAdjoint A, x = realPart a := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : selfAdjoint A, y = imaginaryPart a := ⟨_, rfl⟩
  have h1 : a = (x : A) + Complex.I • (y : A) := by
    rw [hx, hy]
    exact (realPart_add_I_smul_imaginaryPart a).symm
  have h2 : τ (star a * a) = τ ((x : A) * x) + τ ((y : A) * y) := by
    have h3 : star a = (x : A) - Complex.I • (y : A) := by
      rw [h1, star_add, star_smul, selfAdjoint.mem_iff.1 x.2, selfAdjoint.mem_iff.1 y.2,
        Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
    rw [h3, h1]
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_sub, map_add, map_smul,
      htr (y : A) x, smul_eq_mul]
    linear_combination -τ ((y : A) * y) * Complex.I_mul_I
  have h4 (z : selfAdjoint A) : 0 ≤ (τ ((z : A) * z)).re := by
    rcases eq_or_ne z 0 with rfl | h
    · simp
    · exact (h0 z h).le
  have h5 := congrArg Complex.re (h2.symm.trans ha)
  rw [Complex.add_re, Complex.zero_re] at h5
  have hx0 : x = 0 := by_contra fun h ↦ by linarith [h0 x h, h4 y]
  have hy0 : y = 0 := by_contra fun h ↦ by linarith [h0 y h, h4 x]
  rw [h1, hx0, hy0]
  simp

variable [FiniteDimensional ℂ A] (hf : ∀ a, τ (star a * a) = 0 → a = 0) {V : Submodule ℂ A}

/-- The trace projection onto a star-closed subspace is determined by its trace coordinates. -/
theorem starProjection_eq_of_forall_map_mul (hV : ∀ x ∈ V, star x ∈ V) {z w : A} (hw : w ∈ V)
    (h : ∀ x ∈ V, τ (x * w) = τ (x * z)) : τ.starProjection hf V z = w := by
  have hd := V.sub_mem (starProjection_apply_mem hf V z) hw
  refine sub_eq_zero.1 (hf _ ?_)
  rw [mul_sub, map_sub, map_mul_starProjection hf V hV (hV _ hd), h _ (hV _ hd), sub_self]

/-- **The trace projection onto a star-closed subspace commutes with the star.** -/
theorem starProjection_star (htr : ∀ x y, τ (x * y) = τ (y * x)) (hV : ∀ x ∈ V, star x ∈ V)
    (z : A) : τ.starProjection hf V (star z) = star (τ.starProjection hf V z) := by
  have hs (y : A) : τ (star y) = star (τ y) :=
    map_star_of_forall_mul_star_nonneg τ (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) y
  refine starProjection_eq_of_forall_map_mul hf hV (hV _ (starProjection_apply_mem hf V z))
    fun x hx ↦ ?_
  have h := map_mul_starProjection hf V hV (hV x hx) z
  rw [← star_star x, ← star_mul, ← star_mul, hs, hs, htr, htr _ (star x), h]

/-- **The trace projection onto a star-closed subspace commutes with the conjugations which keep the
subspace.** -/
theorem starProjection_unitary_conj (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hV : ∀ x ∈ V, star x ∈ V)
    (hu : ∀ u : unitary A, ∀ n ∈ V, (u : A) * n * star (u : A) ∈ V) (u : unitary A) (z : A) :
    τ.starProjection hf V (u * z * star (u : A)) =
      u * τ.starProjection hf V z * star (u : A) := by
  refine starProjection_eq_of_forall_map_mul hf hV (hu u _ (starProjection_apply_mem hf V z))
    fun x hx ↦ ?_
  have h1 (y : A) : τ (x * (u * y * star (u : A))) = τ ((star (u : A) * x * u) * y) := by
    calc τ (x * (u * y * star (u : A))) = τ ((x * u * y) * star (u : A)) := by
          simp only [mul_assoc]
      _ = τ (star (u : A) * (x * u * y)) := htr _ _
      _ = _ := by simp only [mul_assoc]
  have h2 := hu (star u) x hx
  rw [Unitary.coe_star, star_star] at h2
  rw [h1, h1, map_mul_starProjection hf V hV h2]

end PositiveLinearMap

namespace Submodule

variable {A κ : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A] {𝔤 : Submodule ℝ A} [Fintype κ] [DecidableEq κ]
  {b : Module.Basis κ ℝ 𝔤} {τ : A →ₚ[ℂ] ℂ}

/-- **The trace projection onto the complex span of an invariant subspace**: for `b` a basis of the
invariant real subspace `𝔤` of the self-adjoint elements with `re τ(bᵢ bⱼ) = δᵢⱼ`, `τ` a faithful
positive trace, `π = τ.starProjection` onto the complex span of `𝔤` is `z ↦ ∑ᵢ τ(bᵢ z) bᵢ`. It is
the identity on the complex span, has values there, keeps the coordinates `τ(bᵢ z)`, and commutes
with the star and with the conjugations by the unitaries. -/
theorem IsUnitaryConjInvariant.exists_traceProjection [𝔤.IsUnitaryConjInvariant]
    (hf : ∀ a, τ (star a * a) = 0 → a = 0) (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, (τ ((b i : A) * b j)).re = if i = j then 1 else 0) :
    ∃ π : A →L[ℂ] A, (∀ z, π z = ∑ i, τ ((b i : A) * z) • (b i : A)) ∧
      (∀ z ∈ span ℂ (𝔤 : Set A), π z = z) ∧ (∀ z, π z ∈ span ℂ (𝔤 : Set A)) ∧
      (∀ i z, τ ((b i : A) * π z) = τ ((b i : A) * z)) ∧ (∀ z, π (star z) = star (π z)) ∧
      ∀ (u : unitary A) (z : A), π (u * z * star (u : A)) = u * π z * star (u : A) := by
  have hV : ∀ x ∈ span ℂ (𝔤 : Set A), star x ∈ span ℂ (𝔤 : Set A) := by
    intro x hx
    obtain ⟨a, ha, b, hb', rfl⟩ := (mem_span_complex_iff 𝔤).1 hx
    rw [star_add, star_smul, show star a = a from h𝔤 ha, show star b = b from h𝔤 hb']
    exact add_mem (subset_span ha) (smul_mem _ _ (subset_span hb'))
  exact ⟨τ.starProjection hf (span ℂ (𝔤 : Set A)),
    PositiveLinearMap.starProjection_eq_sum_map_mul h𝔤 (fun i j ↦ htr (b i) (b j)) hb hf,
    fun _ hz ↦ PositiveLinearMap.starProjection_eq_self hf _ hz,
    PositiveLinearMap.starProjection_apply_mem hf _,
    fun i z ↦ PositiveLinearMap.map_mul_starProjection hf _ hV (subset_span (b i).2) z,
    PositiveLinearMap.starProjection_star hf htr hV,
    PositiveLinearMap.starProjection_unitary_conj hf htr hV fun u _ hn ↦
      IsUnitaryConjInvariant.unitary_conj_mem_span u hn⟩

end Submodule
