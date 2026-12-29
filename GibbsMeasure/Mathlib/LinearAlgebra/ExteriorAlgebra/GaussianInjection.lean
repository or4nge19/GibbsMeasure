/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianFactorization
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WickComparison
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ExtendByZero

/-!
# Gaussian integration under injections of the modes

Normalized Gaussian moments on different finite mode spaces agree under substitutions preserving
their pair expectations. Consequently the partial Gaussian integral commutes with extension by
zero along an injection preserving the mode weights, and with any linear map of the external
generators. Extra modes contribute their normalized integral one. No order preservation of the
injection is required: the ordered pair expectations determine the signs by Wick's theorem.
-/

@[expose] public section

open Finset Module Matrix

namespace ExteriorAlgebra

section Moments

variable {κ κ' M : Type*} [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']
  [AddCommGroup M] [Module ℂ M]

/-- Normalized Gaussian integrals on different mode spaces are determined by their pairings. -/
theorem diagonalGaussianMoment_map_eq_of_pair_eq (ν : κ → ℂˣ) (ν' : κ' → ℂˣ)
    (f : M →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)) (f' : M →ₗ[ℂ] (κ' ×ₗ Fin 2 → ℂ))
    (h : ∀ u v, diagonalGaussianMoment ν (ι ℂ (f u) * ι ℂ (f v)) =
      diagonalGaussianMoment ν' (ι ℂ (f' u) * ι ℂ (f' v))) (a : ExteriorAlgebra ℂ M) :
    diagonalGaussianMoment ν (map f a) = diagonalGaussianMoment ν' (map f' a) := by
  have hp : ∀ u v,
      (∏ t, (((ν t)⁻¹ : ℂˣ) : ℂ)) * gaussianMoment (diagonal fun t ↦ (ν t : ℂ)) [f u, f v] =
      (∏ t, (((ν' t)⁻¹ : ℂˣ) : ℂ)) *
        gaussianMoment (diagonal fun t ↦ (ν' t : ℂ)) [f' u, f' v] := by
    intro u v
    simpa only [diagonalGaussianMoment_apply, gaussianMoment, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] using h u v
  have key : ∀ {n : ℕ} (v : Fin n → M),
      (∏ t, (((ν t)⁻¹ : ℂˣ) : ℂ)) *
          gaussianMoment (diagonal fun t ↦ (ν t : ℂ)) (List.ofFn (f ∘ v)) =
        (∏ t, (((ν' t)⁻¹ : ℂˣ) : ℂ)) *
          gaussianMoment (diagonal fun t ↦ (ν' t : ℂ)) (List.ofFn (f' ∘ v)) := by
    intro n v
    rw [prod_inv_mul_gaussianMoment_diagonal_ofFn, prod_inv_mul_gaussianMoment_diagonal_ofFn]
    congr 1
    ext i j
    exact hp (v i) (v j)
  have hF := LinearMap.ext_on_range (ιMulti_span (R := ℂ) (M := M))
    (f := diagonalGaussianMoment ν ∘ₗ (map f).toLinearMap)
    (g := diagonalGaussianMoment ν' ∘ₗ (map f').toLinearMap) fun x ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      rw [map_apply_ιMulti, map_apply_ιMulti, ιMulti_apply, ιMulti_apply,
        diagonalGaussianMoment_apply, diagonalGaussianMoment_apply,
        ← gaussianMoment_ofFn, ← gaussianMoment_ofFn]
      exact key x.2
  exact LinearMap.congr_fun hF a

/-- A mode injection preserving the weights preserves every ordered Gaussian pairing. -/
theorem diagonalGaussianMoment_extendByZero_pair {g : κ → κ'} (hg : Function.Injective g)
    (ν : κ → ℂˣ) (ν' : κ' → ℂˣ) (hν : ∀ t, ν' (g t) = ν t)
    (u v : κ ×ₗ Fin 2 → ℂ) :
    diagonalGaussianMoment ν'
        (ι ℂ (Function.ExtendByZero.linearMap ℂ ℂ (lexMap g) u) *
          ι ℂ (Function.ExtendByZero.linearMap ℂ ℂ (lexMap g) v)) =
      diagonalGaussianMoment ν (ι ℂ u * ι ℂ v) := by
  classical
  have hm : ∀ (ν₀ : κ → ℂˣ) (u v : κ ×ₗ Fin 2 → ℂ),
      diagonalGaussianMoment ν₀ (ι ℂ u * ι ℂ v) =
        ∑ t, (((ν₀ t)⁻¹ : ℂˣ) : ℂ) *
          (u (toLex (t, 0)) * v (toLex (t, 1)) -
            u (toLex (t, 1)) * v (toLex (t, 0))) := fun ν₀ u v ↦ by
    simpa only [diagonalGaussianMoment_apply, gaussianMoment, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] using
        prod_inv_mul_gaussianMoment_diagonal_pair ν₀ u v
  have hm' : diagonalGaussianMoment ν'
      (ι ℂ (Function.ExtendByZero.linearMap ℂ ℂ (lexMap g) u) *
        ι ℂ (Function.ExtendByZero.linearMap ℂ ℂ (lexMap g) v)) =
      ∑ t, (((ν' t)⁻¹ : ℂˣ) : ℂ) *
        (Function.ExtendByZero.linearMap ℂ ℂ (lexMap g) u (toLex (t, 0)) *
          Function.ExtendByZero.linearMap ℂ ℂ (lexMap g) v (toLex (t, 1)) -
          Function.ExtendByZero.linearMap ℂ ℂ (lexMap g) u (toLex (t, 1)) *
            Function.ExtendByZero.linearMap ℂ ℂ (lexMap g) v (toLex (t, 0))) := by
    simpa only [diagonalGaussianMoment_apply, gaussianMoment, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] using
        prod_inv_mul_gaussianMoment_diagonal_pair ν'
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap g) u)
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap g) v)
  rw [hm', hm]
  refine (Finset.sum_subset (Finset.subset_univ (univ.image g)) ?_).symm.trans ?_
  · intro t _ ht
    have ht' : t ∉ Set.range g := by simpa using ht
    have hz : ∀ (a : κ ×ₗ Fin 2 → ℂ) (b : Fin 2),
        Function.ExtendByZero.linearMap ℂ ℂ (lexMap g) a (toLex (t, b)) = 0 := by
      intro a b
      change Function.extend (lexMap g) a (0 : κ' ×ₗ Fin 2 → ℂ) _ = 0
      exact Function.extend_apply' (f := lexMap g) a (0 : κ' ×ₗ Fin 2 → ℂ) _ (by
        rintro ⟨q, hq⟩
        exact ht' ⟨(ofLex q).1, congrArg (fun q ↦ (ofLex q).1) hq⟩)
    rw [hz u 0, hz u 1, zero_mul, zero_mul, sub_self, mul_zero]
  · rw [Finset.sum_image (fun x _ y _ h ↦ hg h)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have he : ∀ (a : κ ×ₗ Fin 2 → ℂ) (b : Fin 2),
        Function.ExtendByZero.linearMap ℂ ℂ (lexMap g) a (toLex (g t, b)) = a (toLex (t, b)) :=
      fun a b ↦ (lexMap_injective hg).extend_apply a 0 (toLex (t, b))
    rw [he u 0, he v 1, he u 1, he v 0, hν]

end Moments

section Partial

variable {κ κ' N N' : Type*} [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']
  [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N']

/-- A change of modes preserving Gaussian pairings commutes with the partial integral and any
linear map of the external generators, even when the mode spaces have different dimensions. -/
theorem gaussianPartialIntegral_map_prodMap_of_pair_eq (ν : κ → ℂˣ) (ν' : κ' → ℂˣ)
    (i : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ' ×ₗ Fin 2 → ℂ))
    (hi : ∀ u v, diagonalGaussianMoment ν' (ι ℂ (i u) * ι ℂ (i v)) =
      diagonalGaussianMoment ν (ι ℂ u * ι ℂ v)) (f : N →ₗ[ℂ] N')
    (z : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N)) :
    gaussianPartialIntegral ν' (map (i.prodMap f) z) = map f (gaussianPartialIntegral ν z) := by
  have hl : ∀ (a : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (c : ExteriorAlgebra ℂ N),
      map (i.prodMap f) (map (LinearMap.inl ℂ _ N) a * map (LinearMap.inr ℂ _ N) c) =
        map (LinearMap.inl ℂ _ N') (map i a) * map (LinearMap.inr ℂ _ N') (map f c) := by
    intro a c
    have h₁ : i.prodMap f ∘ₗ LinearMap.inl ℂ _ N = LinearMap.inl ℂ _ N' ∘ₗ i :=
      LinearMap.ext fun _ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.inl_apply, map_zero]
    have h₂ : i.prodMap f ∘ₗ LinearMap.inr ℂ _ N = LinearMap.inr ℂ _ N' ∘ₗ f :=
      LinearMap.ext fun _ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.inr_apply, map_zero]
    rw [map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply (map _) (map _), map_comp_map,
      map_comp_map, h₁, h₂, ← map_comp_map, ← map_comp_map, AlgHom.comp_apply, AlgHom.comp_apply]
  have key := linearMap_ext_map_inl_mul_map_inr
    (F := gaussianPartialIntegral ν' ∘ₗ (map (i.prodMap f)).toLinearMap)
    (G := (map f).toLinearMap ∘ₗ gaussianPartialIntegral ν) fun a c ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      rw [hl, gaussianPartialIntegral_map_inl_mul_map_inr,
        gaussianPartialIntegral_map_inl_mul_map_inr, map_smul]
      congr 1
      simpa only [ExteriorAlgebra.map_id, AlgHom.id_apply] using
        diagonalGaussianMoment_map_eq_of_pair_eq ν' ν i LinearMap.id hi a
  exact LinearMap.congr_fun key z

/-- Extension of paired modes by zero preserves the normalized partial Gaussian integral when
the weights agree on the injection. There is no restriction on the weights of unused modes. -/
theorem gaussianPartialIntegral_map_extendByZero {g : κ → κ'} (hg : Function.Injective g)
    (ν : κ → ℂˣ) (ν' : κ' → ℂˣ) (hν : ∀ t, ν' (g t) = ν t) (f : N →ₗ[ℂ] N')
    (z : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N)) :
    gaussianPartialIntegral ν'
        (map ((Function.ExtendByZero.linearMap ℂ ℂ (lexMap g)).prodMap f) z) =
      map f (gaussianPartialIntegral ν z) :=
  gaussianPartialIntegral_map_prodMap_of_pair_eq ν ν' _
    (diagonalGaussianMoment_extendByZero_pair hg ν ν' hν) f z

omit [Fintype κ] in
/-- A used mode pair contributes precisely its inverse weight after injection, independently
of the unused modes and their weights. -/
theorem gaussianPartialIntegral_map_extendByZero_pair {g : κ → κ'} (hg : Function.Injective g)
    (ν : κ → ℂˣ) (ν' : κ' → ℂˣ) (hν : ∀ t, ν' (g t) = ν t) (t : κ) :
    gaussianPartialIntegral (N := N') ν'
        (map ((Function.ExtendByZero.linearMap ℂ ℂ (lexMap g)).prodMap
          (0 : N →ₗ[ℂ] N'))
          (map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N)
            (ι ℂ (Pi.single (toLex (t, 0)) 1) * ι ℂ (Pi.single (toLex (t, 1)) 1)))) =
      (((ν t)⁻¹ : ℂˣ) : ℂ) • (1 : ExteriorAlgebra ℂ N') := by
  let : Fintype κ := Fintype.ofInjective g hg
  rw [gaussianPartialIntegral_map_extendByZero hg ν ν' hν]
  have h := gaussianPartialIntegral_map_inl_mul_map_inr (N := N) ν
    (ι ℂ (Pi.single (toLex (t, 0)) 1) * ι ℂ (Pi.single (toLex (t, 1)) 1)) 1
  rw [map_one, mul_one] at h
  rw [h, map_smul, map_one]
  congr 1
  simpa only [diagonalGaussianMoment_apply, gaussianMoment, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, Matrix.diagonal_apply_eq] using
      prod_inv_mul_gaussianMoment_diagonal_single_zero_single_one ν t t

/-- A nonzero pairing witness between distinct mode index types: one used mode among two,
with any common precision and an arbitrary precision on the unused mode. -/
theorem gaussianPartialIntegral_fin_one_fin_two_pair
    (ν : Fin 1 → ℂˣ) (ν' : Fin 2 → ℂˣ) (hν : ν' 0 = ν 0) :
    gaussianPartialIntegral (N := N') ν'
        (map ((Function.ExtendByZero.linearMap ℂ ℂ (lexMap (fun _ : Fin 1 ↦ (0 : Fin 2)))).prodMap
          (0 : N →ₗ[ℂ] N'))
          (map (LinearMap.inl ℂ (Fin 1 ×ₗ Fin 2 → ℂ) N)
            (ι ℂ (Pi.single (toLex (0, 0)) 1) * ι ℂ (Pi.single (toLex (0, 1)) 1)))) =
      (((ν 0)⁻¹ : ℂˣ) : ℂ) • (1 : ExteriorAlgebra ℂ N') :=
  gaussianPartialIntegral_map_extendByZero_pair (fun _ _ _ ↦ Subsingleton.elim _ _) ν ν'
    (fun t ↦ by simpa only [Subsingleton.elim t 0] using hν) 0

end Partial

end ExteriorAlgebra
