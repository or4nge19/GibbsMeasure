/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReplicaGaussian
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Wick
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ContractionNatural
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The second-order contraction of a covariance and the heat equation of the Grassmann Gaussian

For a matrix `C` on the modes `κ`, the **second-order contraction**
`Δ_C = ∑_{a, b} C a b ∂_{ψ̄_b} ∂_{ψ_a}` is built from the left Grassmann derivatives
`∂ = contractLeft` along the coordinate functionals of the generators `ψ_a`, `ψ̄_b`
(`pairContraction`). The Gaussian expectation `⟨x⟩_C`, the identity Gaussian of `x` after the
substitution `ψ ↦ C ψ`, obeys:

* `diagonalGaussianMoment_one_map_pairMap_ι_mul` (**Gaussian integration by parts**):
  `⟨u y⟩_C = ∑_{a, b} C a b (u_{a} ⟨∂_{ψ̄_b} y⟩_C - ū_{b} ⟨∂_{ψ_a} y⟩_C)` for a generator `u` with
  components `u_a` along `ψ_a` and `ū_b` along `ψ̄_b`;
* `hasDerivAt_diagonalGaussianMoment_map_pairMap` (**the heat equation**):
  `d/dt ⟨x⟩_{C + t E} = ⟨Δ_E x⟩_{C + t E}`, no invertibility;
* `fderiv_replicaExpectation_single`: for the replicated covariance `ζ_{r a r b} G a b`, the
  derivative along the weight of one pair `p` of replicas is the expectation of `Δ_p x`, the
  second-order contraction of `G` restricted to the mode pairs `(a, b)` with `{r a, r b} = p`.

The constant-term map `ExteriorAlgebra.algebraMapInv` and the identification of the Gaussian
expectation with the constant term of `e^{Δ_C} x` are not used or stated here.

## Main definitions

* `pairContraction C`: `Δ_C`, a linear endomorphism of the exterior algebra.

## Searches

`CliffordAlgebra.contractLeft` is the left Grassmann derivative of this library (Grassmann
integration by parts `berezin_exp_gaussianForm_one_mul_ι_mul`, the Leibniz rule
`contractLeft_list_prod_ofFn`, the naturality `contractLeft_map`). No declaration composes two
contractions with a matrix and no declaration differentiates a Gaussian expectation in its
covariance (declaration search for `pairContraction`, `contractPair`, `secondOrder`, `laplac`:
only the cubical Hodge Laplacian, unrelated; and for `hasDerivAt` with `Gaussian`). Pinned
Mathlib has `CliffordAlgebra.changeForm` (`Mathlib/LinearAlgebra/CliffordAlgebra/Contraction.lean`,
Bourbaki's map `λ_B`): it is the exponential of the second-order contraction of an alternating
form, and the generator is absent from the pin.
-/

@[expose] public section

open Finset Matrix
open scoped ContDiff

namespace ExteriorAlgebra

section Contraction

variable {R κ : Type*} [CommRing R] [Fintype κ]

/-- **The second-order contraction of a covariance.** For a commutative ring `R`, a finite type `κ`
(no order) and any matrix `C : Matrix κ κ R` (no symmetry, no invertibility): the `R`-linear
endomorphism `∑ a b, C a b • (∂_{ψ̄_b} ∘ ∂_{ψ_a})` of the exterior algebra of `κ ×ₗ Fin 2 → R`,
where `∂_{ψ_a} = contractLeft (proj (a, 0))` and `∂_{ψ̄_b} = contractLeft (proj (b, 1))` are the
left derivatives along the coordinate functionals. The derivative in the unbarred generator `ψ_a`
acts first; the row index of `C` is the unbarred generator and the column index the barred one.
Total, no junk values. Sign: at one mode `Δ_g (ψ̄ ψ) = -g` (`pairContraction_unit_ι_mul_ι`). It
commutes with every left derivative (`contractLeft_pairContraction`), and
`Δ_C (u y) = u Δ_C y + ∑ a b, C a b (u_a ∂_{ψ̄_b} y - ū_b ∂_{ψ_a} y)` for a generator `u`
(`pairContraction_ι_mul`). It is the generator only: it is not an exponential of itself and not
the constant-term map, and no identity between a Gaussian expectation and a constant term is part
of it. Not compiled with this definition: additivity and homogeneity in `C`, the value on
`ψ_a ψ̄_b` for two modes. A statement that pairs it with a Gaussian expectation says which one:
the heat equation `hasDerivAt_diagonalGaussianMoment_map_pairMap` uses
`diagonalGaussianMoment 1 ∘ map (pairMap Cᵀ 1)`, the identity Gaussian after `ψ ↦ C ψ` with `ψ̄`
unchanged. -/
noncomputable def pairContraction (C : Matrix κ κ R) :
    Module.End R (ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :=
  ∑ a, ∑ b, C a b • (CliffordAlgebra.contractLeft (Q := 0)
      (LinearMap.proj (toLex (b, 1)) : Module.Dual R (κ ×ₗ Fin 2 → R)) ∘ₗ
    CliffordAlgebra.contractLeft (Q := 0)
      (LinearMap.proj (toLex (a, 0)) : Module.Dual R (κ ×ₗ Fin 2 → R)))

theorem pairContraction_apply (C : Matrix κ κ R) (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    pairContraction C x = ∑ a, ∑ b, C a b • CliffordAlgebra.contractLeft
      (LinearMap.proj (toLex (b, 1)) : Module.Dual R (κ ×ₗ Fin 2 → R))
      (CliffordAlgebra.contractLeft
        (LinearMap.proj (toLex (a, 0)) : Module.Dual R (κ ×ₗ Fin 2 → R)) x) := by
  simp only [pairContraction, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]

/-- **The second-order contraction commutes with every left derivative.** -/
theorem contractLeft_pairContraction (C : Matrix κ κ R) (d : Module.Dual R (κ ×ₗ Fin 2 → R))
    (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    CliffordAlgebra.contractLeft d (pairContraction C x) =
      pairContraction C (CliffordAlgebra.contractLeft d x) := by
  rw [pairContraction_apply, pairContraction_apply, map_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, CliffordAlgebra.contractLeft_comm (d := d),
    CliffordAlgebra.contractLeft_comm (d := d), map_neg, neg_neg]

/-- **The second-order contraction of a product with a generator**:
`Δ_C (u y) = u Δ_C y + ∑_{a, b} C a b (u_a ∂_{ψ̄_b} y - ū_b ∂_{ψ_a} y)`, where `u_a = u (a, 0)`
and `ū_b = u (b, 1)`. -/
theorem pairContraction_ι_mul (C : Matrix κ κ R) (u : κ ×ₗ Fin 2 → R)
    (y : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    pairContraction C (ι R u * y) = ι R u * pairContraction C y +
      ∑ a, ∑ b, C a b • (u (toLex (a, 0)) • CliffordAlgebra.contractLeft
          (LinearMap.proj (toLex (b, 1)) : Module.Dual R (κ ×ₗ Fin 2 → R)) y -
        u (toLex (b, 1)) • CliffordAlgebra.contractLeft
          (LinearMap.proj (toLex (a, 0)) : Module.Dual R (κ ×ₗ Fin 2 → R)) y) := by
  have h1 : ∀ a b, CliffordAlgebra.contractLeft
      (LinearMap.proj (toLex (b, 1)) : Module.Dual R (κ ×ₗ Fin 2 → R))
      (CliffordAlgebra.contractLeft
        (LinearMap.proj (toLex (a, 0)) : Module.Dual R (κ ×ₗ Fin 2 → R)) (ι R u * y)) =
      ι R u * CliffordAlgebra.contractLeft
        (LinearMap.proj (toLex (b, 1)) : Module.Dual R (κ ×ₗ Fin 2 → R))
        (CliffordAlgebra.contractLeft
          (LinearMap.proj (toLex (a, 0)) : Module.Dual R (κ ×ₗ Fin 2 → R)) y) +
      (u (toLex (a, 0)) • CliffordAlgebra.contractLeft
          (LinearMap.proj (toLex (b, 1)) : Module.Dual R (κ ×ₗ Fin 2 → R)) y -
        u (toLex (b, 1)) • CliffordAlgebra.contractLeft
          (LinearMap.proj (toLex (a, 0)) : Module.Dual R (κ ×ₗ Fin 2 → R)) y) := by
    intro a b
    rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, CliffordAlgebra.contractLeft_ι_mul]
    simp only [LinearMap.proj_apply]
    abel
  rw [pairContraction_apply, pairContraction_apply, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [h1, mul_smul_comm, smul_add]

end Contraction

section Gaussian

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **Integration by parts for the identity Gaussian**: `⟨w z⟩_1 = ⟨∂_{⟨w, ·⟩} z⟩_1` for a
generator `w`, with the pairing `⟨w, v⟩ = ∑_i (w_i v̄_i - w̄_i v_i)`. -/
theorem diagonalGaussianMoment_one_ι_mul (w : κ ×ₗ Fin 2 → ℂ)
    (z : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    diagonalGaussianMoment (1 : κ → ℂˣ) (ι ℂ w * z) =
      diagonalGaussianMoment (1 : κ → ℂˣ) (CliffordAlgebra.contractLeft (pairForm w) z) := by
  have hd : (Matrix.diagonal fun t : κ ↦ (((1 : κ → ℂˣ) t : ℂˣ) : ℂ)) = 1 := by
    simp only [Pi.one_apply, Units.val_one, Matrix.diagonal_one]
  rw [diagonalGaussianMoment_apply, diagonalGaussianMoment_apply, hd,
    berezin_exp_gaussianForm_one_mul_ι_mul]

/-- **Gaussian integration by parts with covariance `C`**: for the expectation
`⟨x⟩_C = ∫ e^{-⟨ψ̄, ψ⟩} x(ψ̄, C ψ)` and a generator `u` with components `u_a = u (a, 0)`,
`ū_b = u (b, 1)`, `⟨u y⟩_C = ∑_{a, b} C a b (u_a ⟨∂_{ψ̄_b} y⟩_C - ū_b ⟨∂_{ψ_a} y⟩_C)` (no
invertibility). -/
theorem diagonalGaussianMoment_one_map_pairMap_ι_mul (C : Matrix κ κ ℂ) (u : κ ×ₗ Fin 2 → ℂ)
    (y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    diagonalGaussianMoment (1 : κ → ℂˣ) (map (pairMap Cᵀ 1) (ι ℂ u * y)) =
      ∑ a, ∑ b, C a b * (u (toLex (a, 0)) * diagonalGaussianMoment (1 : κ → ℂˣ)
          (map (pairMap Cᵀ 1) (CliffordAlgebra.contractLeft
            (LinearMap.proj (toLex (b, 1)) : Module.Dual ℂ (κ ×ₗ Fin 2 → ℂ)) y)) -
        u (toLex (b, 1)) * diagonalGaussianMoment (1 : κ → ℂˣ)
          (map (pairMap Cᵀ 1) (CliffordAlgebra.contractLeft
            (LinearMap.proj (toLex (a, 0)) : Module.Dual ℂ (κ ×ₗ Fin 2 → ℂ)) y))) := by
  have hz0 : ∀ (P Q : Matrix κ κ ℂ) (v : κ ×ₗ Fin 2 → ℂ) (k : κ),
      pairMap P Q v (toLex (k, 0)) = ∑ j, P k j * v (toLex (j, 0)) := fun P Q v k ↦ by
    simp only [pairMap, mulVecLin_apply, mulVec, dotProduct, reindex_apply, submatrix_apply]
    simp only [blockDiagonal_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp toLex]
    simp [Fintype.sum_prod_type]
  have hz1 : ∀ (P Q : Matrix κ κ ℂ) (v : κ ×ₗ Fin 2 → ℂ) (k : κ),
      pairMap P Q v (toLex (k, 1)) = ∑ j, Q k j * v (toLex (j, 1)) := fun P Q v k ↦ by
    simp only [pairMap, mulVecLin_apply, mulVec, dotProduct, reindex_apply, submatrix_apply]
    simp only [blockDiagonal_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp toLex]
    simp [Fintype.sum_prod_type]
  have hδ : ∀ v : κ ×ₗ Fin 2 → ℂ, pairForm (pairMap Cᵀ 1 u) (pairMap Cᵀ 1 v) =
      ∑ a, ∑ b, C a b * (u (toLex (a, 0)) * v (toLex (b, 1)) -
        u (toLex (b, 1)) * v (toLex (a, 0))) := fun v ↦ by
    rw [pairForm_apply]
    simp only [hz0, hz1, transpose_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq,
      mem_univ, ↓reduceIte, sum_mul, mul_sum, ← sum_sub_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
  have hfun : (pairForm (pairMap Cᵀ 1 u)) ∘ₗ (pairMap Cᵀ 1) =
      ∑ a, ∑ b, C a b • (u (toLex (a, 0)) •
          (LinearMap.proj (toLex (b, 1)) : Module.Dual ℂ (κ ×ₗ Fin 2 → ℂ)) -
        u (toLex (b, 1)) •
          (LinearMap.proj (toLex (a, 0)) : Module.Dual ℂ (κ ×ₗ Fin 2 → ℂ))) := by
    refine LinearMap.ext fun v ↦ ?_
    rw [LinearMap.comp_apply, hδ v]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.proj_apply, smul_eq_mul]
  rw [map_mul, map_apply_ι, diagonalGaussianMoment_one_ι_mul, contractLeft_map, hfun]
  simp only [map_sum, map_smul, map_sub, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, smul_eq_mul]

/-- In expectation form; the constant term of an exponential of `Δ` is not stated here.
**The heat equation of the Grassmann Gaussian**: for matrices `C`, `E` and every `x`,
`d/dt ⟨x⟩_{C + t E} = ⟨Δ_E x⟩_{C + t E}` at every real `t`, where `⟨x⟩_C` is the identity
Gaussian of `x` after `ψ ↦ C ψ` and `Δ_E` the second-order contraction of `E` (no
invertibility). By integration by parts, on the products of generators by induction on their
number. -/
theorem hasDerivAt_diagonalGaussianMoment_map_pairMap (C E : Matrix κ κ ℂ)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ diagonalGaussianMoment (1 : κ → ℂˣ)
        (map (pairMap (C + (s : ℂ) • E)ᵀ 1) x))
      (diagonalGaussianMoment (1 : κ → ℂˣ)
        (map (pairMap (C + (t : ℂ) • E)ᵀ 1) (pairContraction E x))) t := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] ℂ, ∀ s z,
      L s z = diagonalGaussianMoment (1 : κ → ℂˣ) (map (pairMap (C + (s : ℂ) • E)ᵀ 1) z) :=
    ⟨fun s ↦ diagonalGaussianMoment (1 : κ → ℂˣ) ∘ₗ
      (map (pairMap (C + (s : ℂ) • E)ᵀ 1)).toLinearMap, fun _ _ ↦ rfl⟩
  suffices h : ∀ z, ∀ s : ℝ, HasDerivAt (fun s ↦ L s z) (L s (pairContraction E z)) s by
    simpa only [hL] using h x t
  have hP0 : ∀ s : ℝ, HasDerivAt (fun s ↦ L s 0) (L s (pairContraction E 0)) s := fun s ↦ by
    simp only [map_zero]
    exact hasDerivAt_const s 0
  have hPadd : ∀ z z', (∀ s : ℝ, HasDerivAt (fun s ↦ L s z) (L s (pairContraction E z)) s) →
      (∀ s : ℝ, HasDerivAt (fun s ↦ L s z') (L s (pairContraction E z')) s) →
      ∀ s : ℝ, HasDerivAt (fun s ↦ L s (z + z')) (L s (pairContraction E (z + z'))) s :=
    fun z z' hz hz' s ↦ by
      simp only [map_add]
      exact (hz s).fun_add (hz' s)
  have hPsmul : ∀ (c : ℂ) z,
      (∀ s : ℝ, HasDerivAt (fun s ↦ L s z) (L s (pairContraction E z)) s) →
      ∀ s : ℝ, HasDerivAt (fun s ↦ L s (c • z)) (L s (pairContraction E (c • z))) s :=
    fun c z hz s ↦ by
      simp only [map_smul, smul_eq_mul]
      exact (hz s).const_mul c
  have hibp : ∀ (s : ℝ) (u : κ ×ₗ Fin 2 → ℂ) (y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)),
      L s (ι ℂ u * y) = ∑ a, ∑ b, (C a b + (s : ℂ) * E a b) *
        (u (toLex (a, 0)) * L s (CliffordAlgebra.contractLeft
            (LinearMap.proj (toLex (b, 1)) : Module.Dual ℂ (κ ×ₗ Fin 2 → ℂ)) y) -
          u (toLex (b, 1)) * L s (CliffordAlgebra.contractLeft
            (LinearMap.proj (toLex (a, 0)) : Module.Dual ℂ (κ ×ₗ Fin 2 → ℂ)) y)) :=
    fun s u y ↦ by
      simp only [hL, diagonalGaussianMoment_one_map_pairMap_ι_mul, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
  have hprod : ∀ (m : ℕ) (u : Fin m → κ ×ₗ Fin 2 → ℂ) (s : ℝ),
      HasDerivAt (fun s ↦ L s (List.ofFn fun k ↦ ι ℂ (u k)).prod)
        (L s (pairContraction E (List.ofFn fun k ↦ ι ℂ (u k)).prod)) s := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro u
      rcases m with _ | m
      · intro s
        simp only [List.ofFn_zero, List.prod_nil, pairContraction_apply,
          CliffordAlgebra.contractLeft_one, map_zero, smul_zero, sum_const_zero, hL, map_one]
        exact hasDerivAt_const s _
      have hder : ∀ (d : Module.Dual ℂ (κ ×ₗ Fin 2 → ℂ)) (s : ℝ),
          HasDerivAt (fun s ↦ L s (CliffordAlgebra.contractLeft d
              (List.ofFn fun k ↦ ι ℂ (u k.succ)).prod))
            (L s (pairContraction E (CliffordAlgebra.contractLeft d
              (List.ofFn fun k ↦ ι ℂ (u k.succ)).prod))) s := by
        intro d
        rcases m with _ | m
        · simpa only [List.ofFn_zero, List.prod_nil, CliffordAlgebra.contractLeft_one]
            using hP0
        · rw [contractLeft_list_prod_ofFn]
          exact Finset.sum_induction _
            (fun z ↦ ∀ s : ℝ, HasDerivAt (fun s ↦ L s z) (L s (pairContraction E z)) s)
            hPadd hP0 fun j _ ↦ hPsmul _ _ (ih m (by omega) _)
      intro s
      rw [List.ofFn_succ, List.prod_cons]
      set y := (List.ofFn fun k ↦ ι ℂ (u k.succ)).prod
      have hfun : (fun s' : ℝ ↦ L s' (ι ℂ (u 0) * y)) = fun s' : ℝ ↦ ∑ a, ∑ b,
          (C a b + (s' : ℂ) * E a b) *
            (u 0 (toLex (a, 0)) * L s' (CliffordAlgebra.contractLeft
                (LinearMap.proj (toLex (b, 1)) : Module.Dual ℂ (κ ×ₗ Fin 2 → ℂ)) y) -
              u 0 (toLex (b, 1)) * L s' (CliffordAlgebra.contractLeft
                (LinearMap.proj (toLex (a, 0)) : Module.Dual ℂ (κ ×ₗ Fin 2 → ℂ)) y)) :=
        funext fun s' ↦ hibp s' (u 0) y
      rw [hfun]
      have hterm : ∀ a b, HasDerivAt (fun s' : ℝ ↦ (C a b + (s' : ℂ) * E a b) *
            (u 0 (toLex (a, 0)) * L s' (CliffordAlgebra.contractLeft
                (LinearMap.proj (toLex (b, 1)) : Module.Dual ℂ (κ ×ₗ Fin 2 → ℂ)) y) -
              u 0 (toLex (b, 1)) * L s' (CliffordAlgebra.contractLeft
                (LinearMap.proj (toLex (a, 0)) : Module.Dual ℂ (κ ×ₗ Fin 2 → ℂ)) y)))
          (E a b * (u 0 (toLex (a, 0)) * L s (CliffordAlgebra.contractLeft
                (LinearMap.proj (toLex (b, 1)) : Module.Dual ℂ (κ ×ₗ Fin 2 → ℂ)) y) -
              u 0 (toLex (b, 1)) * L s (CliffordAlgebra.contractLeft
                (LinearMap.proj (toLex (a, 0)) : Module.Dual ℂ (κ ×ₗ Fin 2 → ℂ)) y)) +
            (C a b + (s : ℂ) * E a b) *
              (u 0 (toLex (a, 0)) * L s (pairContraction E (CliffordAlgebra.contractLeft
                  (LinearMap.proj (toLex (b, 1)) : Module.Dual ℂ (κ ×ₗ Fin 2 → ℂ)) y)) -
                u 0 (toLex (b, 1)) * L s (pairContraction E (CliffordAlgebra.contractLeft
                  (LinearMap.proj (toLex (a, 0)) : Module.Dual ℂ (κ ×ₗ Fin 2 → ℂ)) y)))) s :=
        fun a b ↦ by
          have hlin : HasDerivAt (fun s' : ℝ ↦ C a b + (s' : ℂ) * E a b) (E a b) s := by
            simpa using (((hasDerivAt_id s).ofReal_comp).mul_const (E a b)).const_add (C a b)
          exact hlin.fun_mul
            (((hder (LinearMap.proj (toLex (b, 1))) s).const_mul (u 0 (toLex (a, 0)))).fun_sub
              ((hder (LinearMap.proj (toLex (a, 0))) s).const_mul (u 0 (toLex (b, 1)))))
      refine HasDerivAt.congr_deriv (HasDerivAt.fun_sum fun a _ ↦
        HasDerivAt.fun_sum fun b _ ↦ hterm a b) ?_
      simp only [pairContraction_ι_mul, map_add, hibp, map_sum, map_smul, map_sub, smul_eq_mul,
        contractLeft_pairContraction]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun b _ ↦ ?_
      ring
  intro z
  have hz : z ∈ Submodule.span ℂ
      (Set.range fun v : Σ n, (Fin n → κ ×ₗ Fin 2 → ℂ) ↦ ιMulti ℂ v.1 v.2) := by
    rw [ιMulti_span]
    exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨m, u⟩, rfl⟩ := hw
    simp only [ιMulti_apply]
    exact hprod m u
  | zero => exact hP0
  | add a b _ _ ha hb => exact hPadd a b ha hb
  | smul c a _ ha => exact hPsmul c a ha

/-- **The heat equation in the replica weights**: for the replicated expectation
`⟨x⟩_{C(s)}`, `C(s) a b = s_{r a, r b} G a b`, the derivative along the weight of one pair `p`
of replicas is `⟨Δ_p x⟩_{C(s)}`, with `Δ_p` the second-order contraction of
`(a, b) ↦ [s(r a, r b) = p] G a b` (for `p = s(i, j)`, `i ≠ j`, the sum of the contractions of
the modes of `i` with those of `j` in both orders). -/
theorem fderiv_replicaExpectation_single {V : Type*} [Finite V] [DecidableEq V] (r : κ → V)
    (G : Matrix κ κ ℂ) (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (s : Sym2 V → ℝ)
    (p : Sym2 V) :
    fderiv ℝ (fun s : Sym2 V → ℝ ↦ replicaExpectation r G x fun q ↦ (s q : ℂ)) s
        (Pi.single p 1) =
      replicaExpectation r G
        (pairContraction (Matrix.of fun a b ↦ if s(r a, r b) = p then G a b else 0) x)
        fun q ↦ (s q : ℂ) := by
  have := Fintype.ofFinite V
  have hofReal : ContDiff ℝ ∞ fun s : Sym2 V → ℝ ↦ fun q ↦ (s q : ℂ) :=
    contDiff_pi.2 fun q ↦ Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) q)
  have hdiff := (contDiff_replicaExpectation hofReal r G x).differentiable (by simp) s
  rw [← hdiff.lineDeriv_eq_fderiv]
  simp only [lineDeriv]
  have hC : ∀ t : ℝ,
      replicaCovariance r G (fun q ↦ ((s + t • Pi.single p (1 : ℝ) : Sym2 V → ℝ) q : ℂ)) =
      replicaCovariance r G (fun q ↦ (s q : ℂ)) +
        (t : ℂ) • Matrix.of fun a b ↦ if s(r a, r b) = p then G a b else 0 := by
    intro t
    ext a b
    by_cases hp : s(r a, r b) = p
    · simp [replicaCovariance_apply, hp, add_mul]
    · simp [replicaCovariance_apply, hp]
  have hfun : (fun t : ℝ ↦ replicaExpectation r G x
      fun q ↦ ((s + t • Pi.single p (1 : ℝ) : Sym2 V → ℝ) q : ℂ)) = fun t : ℝ ↦
      diagonalGaussianMoment (1 : κ → ℂˣ) (map (pairMap (replicaCovariance r G
        (fun q ↦ (s q : ℂ)) + (t : ℂ) • Matrix.of fun a b ↦
          if s(r a, r b) = p then G a b else 0)ᵀ 1) x) :=
    funext fun t ↦ by rw [replicaExpectation, hC]
  rw [hfun, (hasDerivAt_diagonalGaussianMoment_map_pairMap _ _ x 0).deriv, Complex.ofReal_zero,
    zero_smul, add_zero, replicaExpectation]

end Gaussian

end ExteriorAlgebra
