/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Wick
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianExpectation
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEvenMap
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# A Gaussian integral of a substitution depends only on its pair expectations

Wick's theorem (`det_mul_gaussianMoment_inv_ofFn`) writes every moment of a Gaussian with an
invertible matrix as the Pfaffian of its two-point functions. Hence two linear maps `f, f'` from
the generators of `M` to the integration generators with the same pair expectations,
`∫ e^{-⟨ψ̄, A ψ⟩} (f u) (f v) = ∫ e^{-⟨ψ̄, A ψ⟩} (f' u) (f' v)`, give the same integral of every
substituted integrand.

## Main results

* `berezin_exp_gaussianForm_mul_map_eq_of_gaussianMoment_eq`: `∫ e^{-⟨ψ̄, A ψ⟩} f_* a =
  ∫ e^{-⟨ψ̄, A ψ⟩} f'_* a` for every `a`, when `det A` is a unit and `f`, `f'` have the same pair
  expectations.
* `prod_inv_mul_gaussianMoment_diagonal_pair`: the two-point function of the weighted identity
  Gaussian, `∏ₜ νₜ⁻¹ ∫ exp (-∑ₜ νₜ ψ̄ₜ ψₜ) v u = ∑ₜ νₜ⁻¹ (vₜ₀ uₜ₁ - vₜ₁ uₜ₀)`;
  `prod_inv_mul_gaussianMoment_diagonal_pairMap_pair`: for a pair substitution `ψ ↦ P ψ`,
  `ψ̄ ↦ Q ψ̄` it is the kernel of `Pᵀ ν⁻¹ Q` (the kernel of `𝒢_U(B) = H Γ H̄ᵀ`).
* `gaussianPartialIntegral_map_prodMap_eq_of_gaussianMoment_eq`: the normalized weighted Gaussian
  partial integral of `(f × g)_* z` depends on `f` only through its pair expectations, for every
  map `g` of the external generators.
* `map_gaussianPartialIntegral_map_prodMap_eq_of_gaussianMoment_eq`: hence
  `c_* ∫ dμ_ν (f × id)_* z = ∫ dμ_ν (f' × id)_* (c × c)_* z` when `f` and `f' ∘ c` have the same
  pair expectations, for every linear map `c` (not necessarily invertible).
* `WeightedEven.val_exp_eq_map_val_exp`: the exponential commutes with the exterior map of a
  linear map between two weighted even algebras, `val (exp x) = g_* val (exp y)` when
  `val x = g_* val y` (the integrands `exp ∑ F` are exponentials of substituted elements).

The last statement is the comparison of Wick covariances in the proof of the charge symmetry of
[NL1, prop:rgnl-symmetries] (QED3.tex:12405–12485 at 31a47c5): the substitution of the extra
generators `φ^#` by the fluctuation field at `-B`, followed by charge conjugation, and the
substitution at `B` after charge conjugation have the same pair expectations, so
`∫ dμ_I(W) I' Q = ∫ dμ_I(W) I_{1_U,B} Q` for every polynomial `Q` (QED3.tex:12475–12479). There
the fluctuation field of the unbarred and the barred generators use different factors, and no
substitution of the integration generators intertwines the two (QED3.tex:12405–12408).

## References

* [NL1] *Nonlinear renormalization step*; QED3.tex 31a47c5, proof of prop:rgnl-symmetries.
-/

@[expose] public section

open Finset Module Matrix

namespace ExteriorAlgebra

section Comparison

variable {R κ M : Type*} [CommRing R] [Algebra ℚ R] [Fintype κ] [LinearOrder κ]
  [AddCommGroup M] [Module R M]

/-- **A Gaussian integral of a substitution depends only on its pair expectations**: if `det A`
is a unit and `f`, `f'` have the same two-point functions,
`∫ e^{-⟨ψ̄, A ψ⟩} (f u) (f v) = ∫ e^{-⟨ψ̄, A ψ⟩} (f' u) (f' v)`, then
`∫ e^{-⟨ψ̄, A ψ⟩} f_* a = ∫ e^{-⟨ψ̄, A ψ⟩} f'_* a` for every `a` (Wick's theorem,
`det_mul_gaussianMoment_inv_ofFn`, on the products of generators, which span). -/
theorem berezin_exp_gaussianForm_mul_map_eq_of_gaussianMoment_eq (A : Matrix κ κ R)
    (hA : IsUnit A.det) {f f' : M →ₗ[R] (κ ×ₗ Fin 2 → R)}
    (h : ∀ u v, gaussianMoment A [f u, f v] = gaussianMoment A [f' u, f' v])
    (a : ExteriorAlgebra R M) :
    berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm A) * map f a) =
      berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm A) * map f' a) := by
  have hC : IsUnit (A⁻¹).det := Matrix.isUnit_nonsing_inv_det (A := A) hA
  have hinv : A⁻¹⁻¹ = A := Matrix.nonsing_inv_nonsing_inv (A := A) hA
  have key : ∀ {n : ℕ} (v : Fin n → M), gaussianMoment A (List.ofFn (f ∘ v)) =
      gaussianMoment A (List.ofFn (f' ∘ v)) := by
    intro n v
    have e := det_mul_gaussianMoment_inv_ofFn A⁻¹ hC (f ∘ v)
    have e' := det_mul_gaussianMoment_inv_ofFn A⁻¹ hC (f' ∘ v)
    rw [hinv] at e e'
    refine hC.mul_left_cancel (e.trans (Eq.trans ?_ e'.symm))
    congr 1
    ext i j
    simp only [of_apply, Function.comp_apply, h]
  have hF := LinearMap.ext_on_range (ιMulti_span (R := R) (M := M))
    (f := berezin (Pi.basisFun R (κ ×ₗ Fin 2)) ∘ₗ
      LinearMap.mulLeft R (IsNilpotent.exp (gaussianForm A)) ∘ₗ (map f).toLinearMap)
    (g := berezin (Pi.basisFun R (κ ×ₗ Fin 2)) ∘ₗ
      LinearMap.mulLeft R (IsNilpotent.exp (gaussianForm A)) ∘ₗ (map f').toLinearMap)
    fun x ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
      rw [map_apply_ιMulti, map_apply_ιMulti, ιMulti_apply, ιMulti_apply,
        ← gaussianMoment_ofFn, ← gaussianMoment_ofFn]
      exact key x.2
  exact LinearMap.congr_fun hF a

end Comparison

section TwoPoint

variable {R κ : Type*} [CommRing R] [Algebra ℚ R] [Fintype κ] [LinearOrder κ] (ν : κ → Rˣ)

/-- **The two-point function of the weighted identity Gaussian**:
`∏ₜ νₜ⁻¹ ∫ exp (-∑ₜ νₜ ψ̄ₜ ψₜ) v u = ∑ₜ νₜ⁻¹ (vₜ₀ uₜ₁ - vₜ₁ uₜ₀)`. -/
theorem prod_inv_mul_gaussianMoment_diagonal_pair (v u : κ ×ₗ Fin 2 → R) :
    (∏ t, (((ν t)⁻¹ : Rˣ) : R)) * gaussianMoment (diagonal fun t ↦ (ν t : R)) [v, u] =
      ∑ t, (((ν t)⁻¹ : Rˣ) : R) * (v (toLex (t, 0)) * u (toLex (t, 1)) -
        v (toLex (t, 1)) * u (toLex (t, 0))) := by
  have hC : IsUnit (diagonal fun t ↦ (((ν t)⁻¹ : Rˣ) : R)).det := by
    rw [det_diagonal, ← Units.coe_prod]
    exact Units.isUnit _
  have hinv : (diagonal fun t ↦ (((ν t)⁻¹ : Rˣ) : R))⁻¹ = diagonal fun t ↦ (ν t : R) :=
    inv_eq_left_inv (by simp [diagonal_mul_diagonal])
  have h := det_mul_gaussianMoment_inv _ hC [v, u]
  rw [hinv, det_diagonal] at h
  have h0 : ∀ (P Q : Matrix κ κ R) (w : κ ×ₗ Fin 2 → R) (k : κ),
      pairMap P Q w (toLex (k, 0)) = ∑ j, P k j * w (toLex (j, 0)) := fun P Q w k ↦ by
    simp only [pairMap, mulVecLin_apply, mulVec, dotProduct, reindex_apply, submatrix_apply]
    simp only [blockDiagonal_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp toLex]
    simp [Fintype.sum_prod_type]
  have h1 : ∀ (P Q : Matrix κ κ R) (w : κ ×ₗ Fin 2 → R) (k : κ),
      pairMap P Q w (toLex (k, 1)) = ∑ j, Q k j * w (toLex (j, 1)) := fun P Q w k ↦ by
    simp only [pairMap, mulVecLin_apply, mulVec, dotProduct, reindex_apply, submatrix_apply]
    simp only [blockDiagonal_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp toLex]
    simp [Fintype.sum_prod_type]
  rw [h, List.map_cons, List.map_cons, List.map_nil, gaussianMoment_one_pair, pairForm_apply]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [h0, h0, h1, h1, diagonal_transpose]
  simp only [diagonal_apply, Matrix.one_apply, ite_mul, zero_mul, one_mul, sum_ite_eq, mem_univ,
    ite_true]
  ring

/-- **The pair expectations of a pair substitution are the kernel of `Pᵀ ν⁻¹ Q`**: for
`ψ ↦ P ψ`, `ψ̄ ↦ Q ψ̄` into the weighted identity Gaussian,
`∏ₜ νₜ⁻¹ ∫ exp (-∑ₜ νₜ ψ̄ₜ ψₜ) (P × Q) u (P × Q) v = ∑ⱼₖ (Pᵀ ν⁻¹ Q)ⱼₖ (uⱼ₀ vₖ₁ - vⱼ₀ uₖ₁)`. At the
fluctuation field `P = H Γ`, `Q = H̄` and `ν = 1` this is the kernel of `𝒢_U(B) = H Γ H̄ᵀ`, the
only nonzero ordinary pair expectations of the substitution (QED3.tex:12450–12456 at 31a47c5). -/
theorem prod_inv_mul_gaussianMoment_diagonal_pairMap_pair {κ' : Type*} [Fintype κ']
    [LinearOrder κ'] (P Q : Matrix κ κ' R) (u v : κ' ×ₗ Fin 2 → R) :
    (∏ t, (((ν t)⁻¹ : Rˣ) : R)) *
        gaussianMoment (diagonal fun t ↦ (ν t : R)) [pairMap P Q u, pairMap P Q v] =
      ∑ j, ∑ k, (Pᵀ * diagonal (fun t ↦ (((ν t)⁻¹ : Rˣ) : R)) * Q) j k *
        (u (toLex (j, 0)) * v (toLex (k, 1)) - v (toLex (j, 0)) * u (toLex (k, 1))) := by
  have h0 : ∀ (w : κ' ×ₗ Fin 2 → R) (t : κ),
      pairMap P Q w (toLex (t, 0)) = ∑ j, P t j * w (toLex (j, 0)) := fun w t ↦ by
    simp only [pairMap, mulVecLin_apply, mulVec, dotProduct, reindex_apply, submatrix_apply]
    simp only [blockDiagonal_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp toLex]
    simp [Fintype.sum_prod_type]
  have h1 : ∀ (w : κ' ×ₗ Fin 2 → R) (t : κ),
      pairMap P Q w (toLex (t, 1)) = ∑ k, Q t k * w (toLex (k, 1)) := fun w t ↦ by
    simp only [pairMap, mulVecLin_apply, mulVec, dotProduct, reindex_apply, submatrix_apply]
    simp only [blockDiagonal_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp toLex]
    simp [Fintype.sum_prod_type]
  rw [prod_inv_mul_gaussianMoment_diagonal_pair]
  simp only [h0, h1, Matrix.mul_apply, transpose_apply, diagonal_apply, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ite_true, sum_mul, mul_sum, mul_sub, sum_sub_distrib]
  congr 1
  · refine (sum_congr rfl fun t _ ↦ sum_comm).trans ?_
    refine sum_comm.trans ?_
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun t _ ↦ ?_
    ring
  · refine sum_comm.trans ?_
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun t _ ↦ ?_
    ring

end TwoPoint

section Partial

variable {κ M M' N : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup M'] [Module ℂ M'] [AddCommGroup N] [Module ℂ N]

/-- **A Gaussian partial integral of a substitution depends only on its pair expectations**: if
`f`, `f'` have the same two-point functions for the weighted identity Gaussian, then
`∫ dμ_ν (f × g)_* z = ∫ dμ_ν (f' × g)_* z` for every `z` and every map `g` of the external
generators (`berezin_exp_gaussianForm_mul_map_eq_of_gaussianMoment_eq` on the products
`map inl a * map inr c`, which determine linear maps). -/
theorem gaussianPartialIntegral_map_prodMap_eq_of_gaussianMoment_eq (ν : κ → ℂˣ)
    {f f' : M' →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)}
    (h : ∀ u v, gaussianMoment (diagonal fun t ↦ (ν t : ℂ)) [f u, f v] =
      gaussianMoment (diagonal fun t ↦ (ν t : ℂ)) [f' u, f' v])
    (g : M →ₗ[ℂ] N) (z : ExteriorAlgebra ℂ (M' × M)) :
    gaussianPartialIntegral ν (map (f.prodMap g) z) =
      gaussianPartialIntegral ν (map (f'.prodMap g) z) := by
  have hA : IsUnit (diagonal fun t ↦ (ν t : ℂ)).det := by
    rw [det_diagonal, ← Units.coe_prod]
    exact Units.isUnit _
  have hl : ∀ (f₀ : M' →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)) (a : ExteriorAlgebra ℂ M')
      (c : ExteriorAlgebra ℂ M), map (f₀.prodMap g)
        (map (LinearMap.inl ℂ M' M) a * map (LinearMap.inr ℂ M' M) c) =
      map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N) (map f₀ a) *
        map (LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) N) (map g c) := fun f₀ a c ↦ by
    have h1 : f₀.prodMap g ∘ₗ LinearMap.inl ℂ M' M = LinearMap.inl ℂ _ N ∘ₗ f₀ :=
      LinearMap.ext fun _ ↦ by simp
    have h2 : f₀.prodMap g ∘ₗ LinearMap.inr ℂ M' M = LinearMap.inr ℂ _ N ∘ₗ g :=
      LinearMap.ext fun _ ↦ by simp
    rw [map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply (map _) (map _), map_comp_map,
      map_comp_map, h1, h2, ← map_comp_map, ← map_comp_map, AlgHom.comp_apply,
      AlgHom.comp_apply]
  have key := linearMap_ext_map_inl_mul_map_inr
    (F := gaussianPartialIntegral ν ∘ₗ (map (f.prodMap g)).toLinearMap)
    (G := gaussianPartialIntegral ν ∘ₗ (map (f'.prodMap g)).toLinearMap) fun a c ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, hl, hl, gaussianPartialIntegral_apply,
        gaussianPartialIntegral_apply, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
        berezinPartial_map_inl_mul_map_inr, berezinPartial_map_inl_mul_map_inr,
        berezin_exp_gaussianForm_mul_map_eq_of_gaussianMoment_eq _ hA h a]
  exact LinearMap.congr_fun key z

/-- **Transport of a Gaussian partial integral by a map of the generators through its pair
expectations**: for every linear map `c` of the generators, if `f` and `f' ∘ c` have the same
two-point functions, then `c_* ∫ dμ_ν (f × id)_* z = ∫ dμ_ν (f' × id)_* (c × c)_* z`. -/
theorem map_gaussianPartialIntegral_map_prodMap_eq_of_gaussianMoment_eq (ν : κ → ℂˣ)
    {f f' : M →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)} (c : M →ₗ[ℂ] M)
    (h : ∀ u v, gaussianMoment (diagonal fun t ↦ (ν t : ℂ)) [f u, f v] =
      gaussianMoment (diagonal fun t ↦ (ν t : ℂ)) [f' (c u), f' (c v)])
    (z : ExteriorAlgebra ℂ (M × M)) :
    map c (gaussianPartialIntegral ν (map (f.prodMap LinearMap.id) z)) =
      gaussianPartialIntegral ν (map (f'.prodMap LinearMap.id) (map (c.prodMap c) z)) := by
  have e1 : (LinearMap.id : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap c ∘ₗ f.prodMap LinearMap.id =
      f.prodMap c := LinearMap.ext fun _ ↦ rfl
  have e2 : f'.prodMap LinearMap.id ∘ₗ c.prodMap c = (f' ∘ₗ c).prodMap c :=
    LinearMap.ext fun _ ↦ rfl
  rw [map_gaussianPartialIntegral, ← AlgHom.comp_apply (map _) (map _), map_comp_map, e1,
    ← AlgHom.comp_apply (map _) (map _), map_comp_map, e2]
  exact gaussianPartialIntegral_map_prodMap_eq_of_gaussianMoment_eq (f := f) (f' := f' ∘ₗ c) ν
    (fun u v ↦ by rw [LinearMap.comp_apply, LinearMap.comp_apply]; exact h u v) c z

end Partial

namespace WeightedEven

variable {M M' I I' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  [Fintype I] [LinearOrder I] [Fintype I'] [LinearOrder I'] (b : Basis I ℂ M) (w : I → ℝ)
  [Fact (∀ i, 0 < w i)] (b' : Basis I' ℂ M') (w' : I' → ℝ) [Fact (∀ i, 0 < w' i)]

/-- **The exponential commutes with an exterior map between weighted even algebras**: if
`val x = g_* (val y)`, then `val (exp x) = g_* (val (exp y))`. The exterior map of `g` restricted
to the even parts is an algebra map, continuous in finite dimension (`NormedSpace.map_exp`). -/
theorem val_exp_eq_map_val_exp (g : M →ₗ[ℂ] M') {x : WeightedEven b' w'} {y : WeightedEven b w}
    (h : val b' w' x = map g (val b w y)) :
    val b' w' (NormedSpace.exp x) = map g (val b w (NormedSpace.exp y)) := by
  let _ : NormedAlgebra ℚ (WeightedEven b w) := NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (WeightedEven b' w') := NormedAlgebra.restrictScalars ℚ ℂ _
  let φ : WeightedEven b w →ₐ[ℂ] WeightedEven b' w' :=
    ((map g).comp (val b w)).codRestrict (CliffordAlgebra.even (0 : QuadraticForm ℂ M'))
      fun z ↦ map_mem_even g z.2
  have hφ : φ y = x := val_injective b' w' h.symm
  rw [← hφ, ← NormedSpace.map_exp φ φ.toLinearMap.continuous_of_finiteDimensional y]
  rfl

end WeightedEven

end ExteriorAlgebra
