/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.MapDeriv
public import Mathlib.Analysis.Complex.Basic

/-!
# The first mark derivative of the polymer interaction

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms (l.18630-18632): the
`t_c`-derivative of `V₊(t)` (eq:interacting-tree-interaction, l.18500-18506) is the sum of the
coarse quadratic derivative `T₁`, the activity-kernel derivative `T₂` and the terms `T₃` in which
one leg of the substitution is differentiated.

* `AbelianGauge.hasDerivAt_repr_polymerInteraction_update`: the coefficientwise derivative.
* `AbelianGauge.eq_of_hasDerivAt_repr_polymerInteraction_update`: `∂_c V₊ = T₁ + T₂ + T₃`, with
  `T₂` summed over the polymers meeting `P_c` (locality, l.18496-18497).
-/

@[expose] public section

noncomputable section

open Function Finset Module ExteriorAlgebra

namespace AbelianGauge

variable {M I N J : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  [AddCommGroup N] [Module ℂ N] [Fintype J] [LinearOrder J]

omit [Fintype I] in
/-- **The `t_c`-derivative of the polymer interaction, coefficientwise** (QED3.tex 31a47c5, proof
of prop:interacting-differentiated-norms, the three types of term of `∂_c V₊`, l.18630-18632). For
`V₊(u) = -∑_{j,j'} K(u)_{jj'} ι(b' j) ι(b' j') + ∑_{X ∈ 𝒳} map (F u) (E X u) - V₀(u)` with
`V₀(u) = ∑_X E^a_{00}(X; u)` (eq:interacting-tree-interaction, l.18500-18506; the constant
coefficient is `algebraMapInv`), if the entries of `K(update t c z)` have at `t_c` the derivatives
`A₁` (`hK`), the coordinates of the leg substitution `F(update t c z)` those of `g` (`hF`) and the
coefficients of `E X (update t c z)` those of `DE X` (`hDE`), then the coefficients of
`V₊(update t c z)` have at `t_c` the derivatives of those of `T₁ + T₂ + T₃`:
`T₁ = -∑ A₁ ι ι` (the coarse quadratic derivative), `T₂ = ∑_X map (F t) (DE X) - ∑_X (DE X)_{00}`
(the activity-kernel derivative) and `T₃ = ∑_X mapDeriv (F t) g (E X t)` (one differentiated
leg). -/
theorem hasDerivAt_repr_polymerInteraction_update {P C : Type*} [DecidableEq C] [Finite I]
    (b : Basis I ℂ M) (b' : Basis J ℂ N) (K : (C → ℂ) → J → J → ℂ) (A₁ : J → J → ℂ)
    (F : (C → ℂ) → M →ₗ[ℂ] N) (g : M →ₗ[ℂ] N) (𝒳 : Finset P)
    (E : P → (C → ℂ) → ExteriorAlgebra ℂ M) (DE : P → ExteriorAlgebra ℂ M) {t : C → ℂ} (c : C)
    (hK : ∀ j j', HasDerivAt (fun z ↦ K (update t c z) j j') (A₁ j j') (t c))
    (hF : ∀ i j, HasDerivAt (fun z ↦ b'.repr (F (update t c z) (b i)) j)
      (b'.repr (g (b i)) j) (t c))
    (hDE : ∀ X ∈ 𝒳, ∀ S, HasDerivAt (fun z ↦ b.ExteriorAlgebra.repr (E X (update t c z)) S)
      (b.ExteriorAlgebra.repr (DE X) S) (t c))
    (S : Finset J) :
    HasDerivAt (fun z ↦ b'.ExteriorAlgebra.repr
        (-(∑ j, ∑ j', K (update t c z) j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
          ∑ X ∈ 𝒳, ExteriorAlgebra.map (F (update t c z)) (E X (update t c z)) -
          algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (E X (update t c z)))) S)
      (b'.ExteriorAlgebra.repr
        (-(∑ j, ∑ j', A₁ j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
          (∑ X ∈ 𝒳, ExteriorAlgebra.map (F t) (DE X) -
            algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (DE X))) +
          ∑ X ∈ 𝒳, mapDeriv (F t) g (E X t)) S) (t c) := by
  have hquad : HasDerivAt (fun z ↦ b'.ExteriorAlgebra.repr
      (∑ j, ∑ j', K (update t c z) j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) S)
      (b'.ExteriorAlgebra.repr (∑ j, ∑ j', A₁ j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) S) (t c) := by
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    exact HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun j' _ ↦ (hK j j').mul_const _
  have hmap : ∀ X ∈ 𝒳, HasDerivAt (fun z ↦ b'.ExteriorAlgebra.repr
      (ExteriorAlgebra.map (F (update t c z)) (E X (update t c z))) S)
      (b'.ExteriorAlgebra.repr (ExteriorAlgebra.map (F t) (DE X) + mapDeriv (F t) g (E X t)) S)
      (t c) := by
    intro X hX
    have h := hasDerivAt_repr_map_apply b b' (f := fun z ↦ F (update t c z))
      (x := fun z ↦ E X (update t c z)) hF (hDE X hX) S
    simpa only [update_eq_self] using h
  have hsum : HasDerivAt (fun z ↦ b'.ExteriorAlgebra.repr
      (∑ X ∈ 𝒳, ExteriorAlgebra.map (F (update t c z)) (E X (update t c z))) S)
      (b'.ExteriorAlgebra.repr (∑ X ∈ 𝒳, (ExteriorAlgebra.map (F t) (DE X) +
        mapDeriv (F t) g (E X t))) S) (t c) := by
    simp only [map_sum, Finsupp.finsetSum_apply]
    exact HasDerivAt.fun_sum hmap
  have hone : ∀ r : ℂ, b'.ExteriorAlgebra.repr (algebraMap ℂ (ExteriorAlgebra ℂ N) r) S =
      r * b'.ExteriorAlgebra.repr 1 S := fun r ↦ by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hconst : HasDerivAt (fun z ↦ b'.ExteriorAlgebra.repr (algebraMap ℂ (ExteriorAlgebra ℂ N)
      (∑ X ∈ 𝒳, algebraMapInv (E X (update t c z)))) S)
      (b'.ExteriorAlgebra.repr (algebraMap ℂ (ExteriorAlgebra ℂ N)
        (∑ X ∈ 𝒳, algebraMapInv (DE X))) S) (t c) := by
    simp only [hone]
    refine HasDerivAt.mul_const (HasDerivAt.fun_sum fun X hX ↦ ?_) _
    simpa only [repr_empty_eq_algebraMapInv] using hDE X hX ∅
  convert (hquad.fun_neg.fun_add hsum).fun_sub hconst using 1 <;>
    simp only [map_add, map_sub, map_neg, Finsupp.add_apply, Finsupp.sub_apply,
      Finsupp.neg_apply, sum_add_distrib]
  ring

omit [Fintype I] in
/-- **The split `∂_c V₊ = T₁ + T₂ + T₃`** (QED3.tex 31a47c5 l.18630-18632, with the locality
`∂_c E^a(X) = 0` unless `X` meets `P_c`, l.18496-18497): under the hypotheses of
`hasDerivAt_repr_polymerInteraction_update`, if `DE X = 0` for the polymers of `𝒳` outside
`𝒳c ⊆ 𝒳` and the coefficients of `V₊(update t c z)` have at `t_c` the derivatives of those of
`DV`, then `DV = T₁ + T₂ + T₃` with `T₂` summed over `𝒳c` (the derivative is unique): the premise
`hDV` of `treeNorms_polymerInteraction_le_of_kernels` at `f = F t` and
`T₃ = ∑_{X ∈ 𝒳} mapDeriv (F t) g (E X t)`. -/
theorem eq_of_hasDerivAt_repr_polymerInteraction_update {P C : Type*} [DecidableEq C]
    [Finite I]
    (b : Basis I ℂ M) (b' : Basis J ℂ N) (K : (C → ℂ) → J → J → ℂ) (A₁ : J → J → ℂ)
    (F : (C → ℂ) → M →ₗ[ℂ] N) (g : M →ₗ[ℂ] N) (𝒳 𝒳c : Finset P)
    (E : P → (C → ℂ) → ExteriorAlgebra ℂ M) (DE : P → ExteriorAlgebra ℂ M) {t : C → ℂ} (c : C)
    (DV : ExteriorAlgebra ℂ N)
    (hK : ∀ j j', HasDerivAt (fun z ↦ K (update t c z) j j') (A₁ j j') (t c))
    (hF : ∀ i j, HasDerivAt (fun z ↦ b'.repr (F (update t c z) (b i)) j)
      (b'.repr (g (b i)) j) (t c))
    (hDE : ∀ X ∈ 𝒳, ∀ S, HasDerivAt (fun z ↦ b.ExteriorAlgebra.repr (E X (update t c z)) S)
      (b.ExteriorAlgebra.repr (DE X) S) (t c))
    (h𝒳c : 𝒳c ⊆ 𝒳) (hloc : ∀ X ∈ 𝒳, X ∉ 𝒳c → DE X = 0)
    (hDV : ∀ S, HasDerivAt (fun z ↦ b'.ExteriorAlgebra.repr
        (-(∑ j, ∑ j', K (update t c z) j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
          ∑ X ∈ 𝒳, ExteriorAlgebra.map (F (update t c z)) (E X (update t c z)) -
          algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (E X (update t c z)))) S)
      (b'.ExteriorAlgebra.repr DV S) (t c)) :
    DV = -(∑ j, ∑ j', A₁ j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
      (∑ X ∈ 𝒳c, ExteriorAlgebra.map (F t) (DE X) -
        algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳c, algebraMapInv (DE X))) +
      ∑ X ∈ 𝒳, mapDeriv (F t) g (E X t) := by
  have h₁ : ∑ X ∈ 𝒳c, ExteriorAlgebra.map (F t) (DE X) =
      ∑ X ∈ 𝒳, ExteriorAlgebra.map (F t) (DE X) :=
    sum_subset h𝒳c fun X hX hXc ↦ by simp only [hloc X hX hXc, map_zero]
  have h₂ : ∑ X ∈ 𝒳c, algebraMapInv (DE X) = ∑ X ∈ 𝒳, algebraMapInv (DE X) :=
    sum_subset h𝒳c fun X hX hXc ↦ by simp only [hloc X hX hXc, map_zero]
  rw [h₁, h₂]
  exact b'.ExteriorAlgebra.repr.injective (Finsupp.ext fun S ↦ (hDV S).unique
    (hasDerivAt_repr_polymerInteraction_update b b' K A₁ F g 𝒳 E DE c hK hF hDE S))

end AbelianGauge
