/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColour
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TraceBasisExtension
public import GibbsMeasure.Mathlib.RepresentationTheory.OrthogonalColour

/-!
# The colour of a stable subspace near the identity

Let `A` be a C⋆-algebra with a trace `τ`, and `b` a basis of a real subspace `𝔤` with
`τ (b a b a') = δ_{a a'}`. The conjugation by a unitary `u` that stabilises `𝔤` acts on the
complexified coordinates of `b` as a unitary operator
(`LinearMap.toEuclideanUnitary`, `Unitary.transpose_toMatrix_restrict_conjRep_mul_self`).

* `Unitary.norm_toEuclideanUnitary_restrict_conjRep_sub_one_le_mul_norm`: that operator is within
  `4 ∑_a ∑_a' ‖τ‖ ‖b a‖ ‖b a'‖ ‖u - 1‖` of `1`; the factor depends on `τ` and `b` only;
* `Representation.norm_toEuclideanUnitary_subrepresentation_conjRep_sub_one_le`: the same along a
  homomorphism `ρ : G →* unitary A` whose image stabilises `𝔤`.

For `𝔤` the whole self-adjoint part this is the bound
`selfAdjoint.norm_adjointColour_sub_one_le_mul_norm`, with the same factor.
-/

@[expose] public section

open Finset

namespace Unitary

variable {A : Type*} [CStarAlgebra A] {𝔤 : Submodule ℝ A} {κ : Type*} [Fintype κ]
  [DecidableEq κ] (b : Module.Basis κ ℝ 𝔤) {τ : A →L[ℝ] ℝ}

/-- **The colour of a stable subspace is Lipschitz at the identity**: if `u` stabilises `𝔤`, the
unitary operator of `x ↦ u x u⋆` in the coordinates of a `τ`-orthonormal basis `b` of `𝔤` is
within `4 ∑_a ∑_a' ‖τ‖ ‖b a‖ ‖b a'‖ ‖u - 1‖` of `1`. -/
theorem norm_toEuclideanUnitary_restrict_conjRep_sub_one_le_mul_norm
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {u : unitary A}
    (h : 𝔤 ≤ 𝔤.comap (conjRep ℝ A u)) :
    ‖(((conjRep ℝ A u).restrict h).toEuclideanUnitary b
        (transpose_toMatrix_restrict_conjRep_mul_self hτ hb h) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      (4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * ‖(u : A) - 1‖ := by
  set T := (((conjRep ℝ A u).restrict h).toEuclideanUnitary b
    (transpose_toMatrix_restrict_conjRep_mul_self hτ hb h) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1 with hT
  have hu : ‖(u : A) - 1‖ ≤ 2 := by
    rcases subsingleton_or_nontrivial A with hA | hA
    · rw [Subsingleton.elim ((u : A) - 1) 0, norm_zero]
      norm_num
    · calc
        _ ≤ ‖(u : A)‖ + ‖(1 : A)‖ := norm_sub_le _ _
        _ = 2 := by rw [CStarRing.norm_coe_unitary u, norm_one]; norm_num
  have hq : 2 * ‖(u : A) - 1‖ + ‖(u : A) - 1‖ ^ 2 ≤ 4 * ‖(u : A) - 1‖ := by
    nlinarith only [hu, norm_nonneg ((u : A) - 1)]
  have hentry (i j : κ) : ‖T (EuclideanSpace.single j 1) i‖ ≤
      ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ * (4 * ‖(u : A) - 1‖) := by
    have h1 := LinearMap.toEuclideanUnitary_apply_single ((conjRep ℝ A u).restrict h) b
      (transpose_toMatrix_restrict_conjRep_mul_self hτ hb h) i j
    rw [LinearMap.toMatrix_apply, Submodule.repr_eq_trace_mul hb] at h1
    have h2 : (EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ κ) i =
        ((τ ((b i : A) * b j) : ℝ) : ℂ) := by
      rw [hb]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    have he : T (EuclideanSpace.single j 1) i =
        ((τ ((b i : A) * ((u : A) * b j * star (u : A) - b j)) : ℝ) : ℂ) := by
      rw [hT, _root_.sub_apply, PiLp.sub_apply, h1, _root_.one_apply_eq_self,
        h2, ← Complex.ofReal_sub, ← map_sub, ← mul_sub]
      rfl
    have hz : ‖(u : A) * b j * star (u : A) - b j‖ ≤
        (2 * ‖(u : A) - 1‖ + ‖(u : A) - 1‖ ^ 2) * ‖(b j : A)‖ := by
      simpa using CStarRing.norm_sum_mul_mul_star_sub_le ({()} : Finset Unit)
        (fun _ ↦ (u : A)) (fun _ ↦ 1) (b j : A)
    rw [he, Complex.norm_real]
    calc
      _ ≤ ‖τ‖ * ‖(b i : A) * ((u : A) * b j * star (u : A) - b j)‖ := τ.le_opNorm _
      _ ≤ ‖τ‖ * (‖(b i : A)‖ * ((2 * ‖(u : A) - 1‖ + ‖(u : A) - 1‖ ^ 2) * ‖(b j : A)‖)) := by
        gcongr
        exact (norm_mul_le _ _).trans (by gcongr)
      _ = ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ * (2 * ‖(u : A) - 1‖ + ‖(u : A) - 1‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
  refine (ContinuousLinearMap.norm_le_sum_norm_single T).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ * (4 * ‖(u : A) - 1‖) :=
      sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hentry i j
    _ = _ := by simp only [← sum_mul]; ring

/-- **The colour of a subrepresentation on a stable subspace is Lipschitz at the identity**: along
`ρ : G →* unitary A` whose image stabilises `𝔤`, the colour of the subrepresentation of
`Unitary.conjRep` on `𝔤` is within `4 ∑_a ∑_a' ‖τ‖ ‖b a‖ ‖b a'‖ ‖ρ g - 1‖` of `1`. -/
theorem _root_.Representation.norm_toEuclideanUnitary_subrepresentation_conjRep_sub_one_le
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {G : Type*} [Monoid G]
    (ρ : G →* unitary A) (h : ∀ g, 𝔤 ≤ 𝔤.comap (((conjRep ℝ A).comp ρ) g)) (g : G) :
    ‖(Representation.toEuclideanUnitary
        (Representation.subrepresentation ((conjRep ℝ A).comp ρ) 𝔤 h) b
        (fun g ↦ transpose_toMatrix_restrict_conjRep_mul_self hτ hb (u := ρ g) (h g)) g :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      (4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * ‖((ρ g : unitary A) : A) - 1‖ :=
  norm_toEuclideanUnitary_restrict_conjRep_sub_one_le_mul_norm b hτ hb (u := ρ g) (h g)

end Unitary
