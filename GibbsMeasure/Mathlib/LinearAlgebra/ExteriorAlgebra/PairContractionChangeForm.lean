/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.PairContraction
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import GibbsMeasure.Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# The second-order contraction, the change of form and the Gaussian expectation

For a matrix `C : Matrix κ κ R` write `Δ_C = pairContraction C`, `u_a = u (a, 0)`,
`ū_b = u (b, 1)`, and `B_C (u, v) = ∑ a b, C a b (ū_b v_a - u_a v̄_b)`, an alternating bilinear
form (`exists_bilinForm_eq_sum_mul_sub`). Then:

* `pairContraction_zero`, `pairContraction_add`, `pairContraction_smul`, `pairContraction_sum`:
  `Δ_C` is additive and homogeneous in `C`;
* `pairContraction_algebraMap`, `pairContraction_ι`: `Δ_C` vanishes on scalars and on
  generators; `pairContraction_ι_mul_ι`: `Δ_C (u v) = ∑ a b, C a b (u_a v̄_b - ū_b v_a)`;
  `pairContraction_ι_single_mul_ι_single`: `Δ_C (ψ_a ψ̄_b) = C a b`;
* `pairContraction_ι_mul_eq_sub_contractLeft`: `Δ_C (u y) = u Δ_C y - B_C(u, ·) ⌋ y`, the same
  rule as `CliffordAlgebra.changeForm_ι_mul` for Bourbaki's change-of-form map at `B_C`;
  `changeForm_pairContraction`: the change of form along an alternating form commutes with `Δ_C`;
* `algebraMapInv_changeForm_eq_diagonalGaussianMoment` (**the Gaussian expectation is the
  constant term of the change of form**): for every `B` with the values of `B_C`,
  `algebraMapInv (changeForm h x) = ⟨x⟩_C`, the identity Gaussian of `x` after `ψ ↦ C ψ`; and
  `replicaExpectation_eq_algebraMapInv_changeForm` at the replicated covariance.

No exponential and no series of `Δ_C` is defined here: the change-of-form map
`CliffordAlgebra.changeForm` of pinned Mathlib is the object used.

## Searches

Declaration search in this library for `pairContraction` with `zero`, `add`, `smul`, `sum`,
`algebraMap` or `ι`: only `pairContraction_ι_mul` and the one-mode value
`pairContraction_unit_ι_mul_ι`; for `changeForm`: no declaration; for a bilinear form on
`κ ×ₗ Fin 2 → R`: `pairForm`, the pairing of the identity covariance.
-/

@[expose] public section

open scoped Matrix

namespace ExteriorAlgebra

section Contraction

variable {R κ : Type*} [CommRing R] [Fintype κ]

/-- `Δ_0 = 0`. -/
theorem pairContraction_zero : pairContraction (0 : Matrix κ κ R) = 0 := by
  simp only [pairContraction, Matrix.zero_apply, zero_smul, Finset.sum_const_zero]

/-- `Δ_{C + D} = Δ_C + Δ_D`. -/
theorem pairContraction_add (C D : Matrix κ κ R) :
    pairContraction (C + D) = pairContraction C + pairContraction D := by
  simp only [pairContraction, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

/-- `Δ_{c C} = c Δ_C`. -/
theorem pairContraction_smul (c : R) (C : Matrix κ κ R) :
    pairContraction (c • C) = c • pairContraction C := by
  simp only [pairContraction, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- `Δ_{∑ᵢ Cᵢ} = ∑ᵢ Δ_{Cᵢ}`. -/
theorem pairContraction_sum {ι : Type*} (s : Finset ι) (C : ι → Matrix κ κ R) :
    pairContraction (∑ i ∈ s, C i) = ∑ i ∈ s, pairContraction (C i) :=
  map_sum (AddMonoidHom.mk' (pairContraction (R := R) (κ := κ)) pairContraction_add) C s

/-- `Δ_C` vanishes on scalars. -/
theorem pairContraction_algebraMap (C : Matrix κ κ R) (r : R) :
    pairContraction C (algebraMap R (ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) r) = 0 := by
  simp only [pairContraction_apply, CliffordAlgebra.contractLeft_algebraMap, map_zero, smul_zero,
    Finset.sum_const_zero]

/-- `Δ_C` vanishes on the generators. -/
theorem pairContraction_ι (C : Matrix κ κ R) (u : κ ×ₗ Fin 2 → R) :
    pairContraction C (ι R u) = 0 := by
  simp only [pairContraction_apply, CliffordAlgebra.contractLeft_ι,
    CliffordAlgebra.contractLeft_algebraMap, smul_zero, Finset.sum_const_zero]

/-- **`Δ_C` on two generators**: `Δ_C (u v) = ∑ a b, C a b (u_a v̄_b - ū_b v_a)`, where
`u_a = u (a, 0)` and `ū_b = u (b, 1)`. -/
theorem pairContraction_ι_mul_ι (C : Matrix κ κ R) (u v : κ ×ₗ Fin 2 → R) :
    pairContraction C (ι R u * ι R v) = algebraMap R _ (∑ a, ∑ b, C a b *
      (u (toLex (a, 0)) * v (toLex (b, 1)) - u (toLex (b, 1)) * v (toLex (a, 0)))) := by
  rw [pairContraction_ι_mul, pairContraction_ι, mul_zero, zero_add]
  simp only [CliffordAlgebra.contractLeft_ι, LinearMap.proj_apply, map_sum, map_mul, map_sub,
    Algebra.smul_def]

/-- **The two-mode value** `Δ_C (ψ_a ψ̄_b) = C a b`, with `ψ_a = e_{(a, 0)}` and
`ψ̄_b = e_{(b, 1)}`. -/
theorem pairContraction_ι_single_mul_ι_single [DecidableEq κ] (C : Matrix κ κ R) (a b : κ) :
    pairContraction C (ι R (Pi.single (toLex (a, 0)) 1 : κ ×ₗ Fin 2 → R) *
        ι R (Pi.single (toLex (b, 1)) 1 : κ ×ₗ Fin 2 → R)) = algebraMap R _ (C a b) := by
  rw [pairContraction_ι_mul_ι]
  congr 1
  have h0 : ∀ a' : κ, (Pi.single (toLex (a, 0)) 1 : κ ×ₗ Fin 2 → R) (toLex (a', 0)) =
      if a' = a then 1 else 0 := fun a' ↦ by simp [Pi.single_apply]
  have h1 : ∀ b' : κ, (Pi.single (toLex (a, 0)) 1 : κ ×ₗ Fin 2 → R) (toLex (b', 1)) = 0 :=
    fun b' ↦ by simp
  have h2 : ∀ b' : κ, (Pi.single (toLex (b, 1)) 1 : κ ×ₗ Fin 2 → R) (toLex (b', 1)) =
      if b' = b then 1 else 0 := fun b' ↦ by simp [Pi.single_apply]
  have h3 : ∀ a' : κ, (Pi.single (toLex (b, 1)) 1 : κ ×ₗ Fin 2 → R) (toLex (a', 0)) = 0 :=
    fun a' ↦ by simp
  simp only [h0, h1, h2, h3, sub_zero, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- **The alternating form of a covariance**: for every `C` there is a bilinear form `B` with
`B u v = ∑ a b, C a b (ū_b v_a - u_a v̄_b)`, and it is alternating, `B.toQuadraticMap = 0 - 0`:
the hypothesis of `CliffordAlgebra.changeForm` from the exterior algebra to itself. -/
theorem exists_bilinForm_eq_sum_mul_sub (C : Matrix κ κ R) :
    ∃ B : LinearMap.BilinForm R (κ ×ₗ Fin 2 → R), (∀ u v, B u v = ∑ a, ∑ b, C a b *
      (u (toLex (b, 1)) * v (toLex (a, 0)) - u (toLex (a, 0)) * v (toLex (b, 1)))) ∧
      B.toQuadraticMap = 0 - 0 := by
  obtain ⟨B, hB⟩ : ∃ B : LinearMap.BilinForm R (κ ×ₗ Fin 2 → R), ∀ u v, B u v =
      ∑ a, ∑ b, C a b *
        (u (toLex (b, 1)) * v (toLex (a, 0)) - u (toLex (a, 0)) * v (toLex (b, 1))) :=
    ⟨∑ a, ∑ b, C a b •
      ((LinearMap.proj (toLex (b, 1)) : Module.Dual R (κ ×ₗ Fin 2 → R)).smulRight
          (LinearMap.proj (toLex (a, 0)) : Module.Dual R (κ ×ₗ Fin 2 → R)) -
        (LinearMap.proj (toLex (a, 0)) : Module.Dual R (κ ×ₗ Fin 2 → R)).smulRight
          (LinearMap.proj (toLex (b, 1)) : Module.Dual R (κ ×ₗ Fin 2 → R))),
      fun u v ↦ by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
          LinearMap.smulRight_apply, LinearMap.proj_apply, smul_eq_mul]⟩
  refine ⟨B, hB, ?_⟩
  rw [sub_self]
  refine QuadraticMap.ext fun u ↦ ?_
  rw [LinearMap.BilinMap.toQuadraticMap_apply, hB, _root_.zero_apply]
  exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by ring

/-- **The contraction by the alternating form of a covariance, in coordinates**: if
`B u v = ∑ a b, C a b (ū_b v_a - u_a v̄_b)`, then
`B(u, ·) ⌋ y = -∑ a b, C a b (u_a ∂_{ψ̄_b} y - ū_b ∂_{ψ_a} y)`, with `∂` the left contractions
along the coordinate functionals. -/
theorem contractLeft_eq_neg_sum_contractLeft_proj (C : Matrix κ κ R)
    {B : LinearMap.BilinForm R (κ ×ₗ Fin 2 → R)}
    (hB : ∀ u v, B u v = ∑ a, ∑ b, C a b *
      (u (toLex (b, 1)) * v (toLex (a, 0)) - u (toLex (a, 0)) * v (toLex (b, 1))))
    (u : κ ×ₗ Fin 2 → R) (y : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    CliffordAlgebra.contractLeft (B u) y = -∑ a, ∑ b, C a b •
      (u (toLex (a, 0)) • CliffordAlgebra.contractLeft
          (LinearMap.proj (toLex (b, 1)) : Module.Dual R (κ ×ₗ Fin 2 → R)) y -
        u (toLex (b, 1)) • CliffordAlgebra.contractLeft
          (LinearMap.proj (toLex (a, 0)) : Module.Dual R (κ ×ₗ Fin 2 → R)) y) := by
  have hd : B u = -∑ a, ∑ b, C a b •
      (u (toLex (a, 0)) • (LinearMap.proj (toLex (b, 1)) : Module.Dual R (κ ×ₗ Fin 2 → R)) -
        u (toLex (b, 1)) • (LinearMap.proj (toLex (a, 0)) : Module.Dual R (κ ×ₗ Fin 2 → R))) := by
    refine LinearMap.ext fun v ↦ ?_
    rw [hB, LinearMap.neg_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.proj_apply, smul_eq_mul]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hd, map_neg, LinearMap.neg_apply]
  simp only [map_sum, map_smul, map_sub, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.sub_apply]

/-- **The commutator of `Δ_C` with a generator**: if `B u v = ∑ a b, C a b (ū_b v_a - u_a v̄_b)`,
then `Δ_C (u y) = u Δ_C y - B(u, ·) ⌋ y`; `CliffordAlgebra.changeForm_ι_mul` is the same rule for
the change of form along `B`. -/
theorem pairContraction_ι_mul_eq_sub_contractLeft (C : Matrix κ κ R)
    {B : LinearMap.BilinForm R (κ ×ₗ Fin 2 → R)}
    (hB : ∀ u v, B u v = ∑ a, ∑ b, C a b *
      (u (toLex (b, 1)) * v (toLex (a, 0)) - u (toLex (a, 0)) * v (toLex (b, 1))))
    (u : κ ×ₗ Fin 2 → R) (y : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    pairContraction C (ι R u * y) =
      ι R u * pairContraction C y - CliffordAlgebra.contractLeft (B u) y := by
  rw [pairContraction_ι_mul, contractLeft_eq_neg_sum_contractLeft_proj C hB, sub_neg_eq_add]

/-- **The change of form commutes with `Δ_C`**: for an alternating `B`
(`h : B.toQuadraticMap = 0 - 0`), `changeForm h (Δ_C x) = Δ_C (changeForm h x)`, since
`changeForm h` commutes with every left contraction (`CliffordAlgebra.changeForm_contractLeft`). -/
theorem changeForm_pairContraction (C : Matrix κ κ R)
    {B : LinearMap.BilinForm R (κ ×ₗ Fin 2 → R)} (h : B.toQuadraticMap = 0 - 0)
    (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    CliffordAlgebra.changeForm h (pairContraction C x) =
      pairContraction C (CliffordAlgebra.changeForm h x) := by
  rw [pairContraction_apply, pairContraction_apply]
  simp only [map_sum, map_smul, CliffordAlgebra.changeForm_contractLeft]

end Contraction

section Gaussian

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **The Gaussian expectation is the constant term of the change of form.** For a matrix `C`
(no symmetry, no invertibility) and any bilinear form `B` with
`B u v = ∑ a b, C a b (ū_b v_a - u_a v̄_b)` (it exists and is alternating:
`exists_bilinForm_eq_sum_mul_sub`), the constant term of Bourbaki's change-of-form map
`CliffordAlgebra.changeForm h` is the Gaussian expectation
`⟨x⟩_C = diagonalGaussianMoment 1 (map (pairMap Cᵀ 1) x)`, the identity Gaussian after
`ψ ↦ C ψ`: `algebraMapInv (changeForm h x) = ⟨x⟩_C` for every `x`. Both sides are `1` at `1` and
turn left multiplication by a generator `u` into the left contraction by `-B(u, ·)`
(`CliffordAlgebra.changeForm_ι_mul`; Gaussian integration by parts
`diagonalGaussianMoment_one_map_pairMap_ι_mul`), which fixes a linear map
(`CliffordAlgebra.linearMap_ext_of_map_ι_mul`). -/
theorem algebraMapInv_changeForm_eq_diagonalGaussianMoment (C : Matrix κ κ ℂ)
    {B : LinearMap.BilinForm ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hB : ∀ u v, B u v = ∑ a, ∑ b, C a b *
      (u (toLex (b, 1)) * v (toLex (a, 0)) - u (toLex (a, 0)) * v (toLex (b, 1))))
    (h : B.toQuadraticMap = 0 - 0) (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    algebraMapInv (CliffordAlgebra.changeForm h x) =
      diagonalGaussianMoment (1 : κ → ℂˣ) (map (pairMap Cᵀ 1) x) := by
  refine LinearMap.congr_fun (CliffordAlgebra.linearMap_ext_of_map_ι_mul (fun u ↦ -B u)
    (F := (algebraMapInv : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ) →ₐ[ℂ] ℂ).toLinearMap ∘ₗ
      CliffordAlgebra.changeForm h)
    (G := diagonalGaussianMoment (1 : κ → ℂˣ) ∘ₗ (map (pairMap Cᵀ 1)).toLinearMap) ?_ ?_ ?_) x
  · have h1 := diagonalGaussianMoment_basis_pairSupp (1 : κ → ℂˣ) ∅
    rw [pairSupp_empty, basis_empty, Finset.prod_empty] at h1
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, CliffordAlgebra.changeForm_one,
      map_one, h1]
  · intro u y
    have h0 : algebraMapInv (CliffordAlgebra.ι (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)) u) = 0 :=
      algebraMapInv_ι u
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [CliffordAlgebra.changeForm_ι_mul, CliffordAlgebra.changeForm_contractLeft, map_sub,
      map_mul, h0, zero_mul, zero_sub, map_neg, LinearMap.neg_apply, map_neg]
  · intro u y
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    refine (diagonalGaussianMoment_one_map_pairMap_ι_mul C u y).trans ?_
    rw [map_neg, LinearMap.neg_apply, contractLeft_eq_neg_sum_contractLeft_proj C hB, neg_neg]
    simp only [map_sum, map_smul, map_sub, smul_eq_mul]

/-- **The replicated Gaussian expectation as a constant term**: for the replicated covariance
`C(ζ) = replicaCovariance r G ζ` and any bilinear form `B` with
`B u v = ∑ a b, C(ζ) a b (ū_b v_a - u_a v̄_b)` (alternating, `h`),
`⟨x⟩_{C(ζ)} = algebraMapInv (changeForm h x)`. -/
theorem replicaExpectation_eq_algebraMapInv_changeForm {V : Type*} (r : κ → V)
    (G : Matrix κ κ ℂ) (ζ : Sym2 V → ℂ) {B : LinearMap.BilinForm ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hB : ∀ u v, B u v = ∑ a, ∑ b, replicaCovariance r G ζ a b *
      (u (toLex (b, 1)) * v (toLex (a, 0)) - u (toLex (a, 0)) * v (toLex (b, 1))))
    (h : B.toQuadraticMap = 0 - 0) (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    replicaExpectation r G x ζ = algebraMapInv (CliffordAlgebra.changeForm h x) :=
  (algebraMapInv_changeForm_eq_diagonalGaussianMoment _ hB h x).symm

end Gaussian

end ExteriorAlgebra
