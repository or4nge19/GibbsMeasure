/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianTranslate
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockCyclic

/-!
# The Gaussian block integration

FBM1 Theorem B, (Gaussian-block-integration) and (block-square-completion): integrating out the
fine fields `Ψ, Ψ̄` (the generator pairs `ψₜ = e (t, 0)`, `ψ̄ₜ = e (t, 1)` of `κ ×ₗ Fin 2 → R`)
against external coarse fields `Φ_z, Φ̄_z ∈ N` coupled through `𝒜, 𝒜' : Matrix μ κ R`,

  `∫ exp (-⟨Ψ̄, 𝒟 Ψ⟩ - b ⟨Φ̄ - 𝒜' Ψ̄, Φ - 𝒜 Ψ⟩) F =`
  `  det K · exp (-⟨Φ̄, D⁰ Φ⟩) · ∫ exp (-⟨W̄, W⟩) F(W̄ + K⁻ᵀ s̄, K⁻¹ W + K⁻¹ s)`,

with `K = 𝒟 + b 𝒜♯ 𝒜`, `𝒜♯ = 𝒜'ᵀ`, the sources `s = b 𝒜♯ Φ`, `s̄ = b 𝒜ᵀ Φ̄` and the coarse
quadratic operator `D⁰ = b - b² 𝒜 K⁻¹ 𝒜♯` (`blockIntegration_eq`). All products are in their
displayed order; no conjugation of Grassmann fields is involved. The exact identity behind it is
the completion of the square (`blockAction_eq`): the action is the Gaussian form of `K` with the
sources, plus the purely external `-b ⟨Φ̄, Φ⟩`.

The chamber instance of FBM1 takes `𝒟 = D_k` (or `D_A + μ` at level zero), `𝒜 = Q(A)` (or
`Q(A) J*`) and `𝒜' = Q(-A)`.

## References

* FBM1: *Chamber fermion locality and local integration*, §5.2, Theorem B.
-/

@[expose] public section

open Finset Module Matrix

namespace ExteriorAlgebra

variable {R κ μ N : Type*} [CommRing R] [Fintype κ] [LinearOrder κ] [Fintype μ]
  [AddCommGroup N] [Module R N]

/-- **The block action** `-⟨Ψ̄, 𝒟 Ψ⟩ - b ⟨Φ̄ - 𝒜' Ψ̄, Φ - 𝒜 Ψ⟩`, the external fields `Φ_z = φ z`,
`Φ̄_z = φ' z` in `N`. -/
noncomputable def blockAction (𝒟 : Matrix κ κ R) (𝒜 𝒜' : Matrix μ κ R) (b : R) (φ φ' : μ → N) :
    ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N) :=
  map (LinearMap.inl R _ N) (gaussianForm 𝒟) -
    b • ∑ z, ι R (LinearMap.inr R (κ ×ₗ Fin 2 → R) N (φ' z) -
        LinearMap.inl R _ N (∑ t, 𝒜' z t • Pi.single (toLex (t, 1)) 1)) *
      ι R (LinearMap.inr R (κ ×ₗ Fin 2 → R) N (φ z) -
        LinearMap.inl R _ N (∑ t, 𝒜 z t • Pi.single (toLex (t, 0)) 1))

/-- **The completion of the square** (FBM1 (block-square-completion)): the block action is the
Gaussian form of `K = 𝒟 + b 𝒜'ᵀ 𝒜` with the sources `s = b 𝒜'ᵀ Φ`, `s̄ = b 𝒜ᵀ Φ̄`, plus
`-b ⟨Φ̄, Φ⟩`. -/
theorem blockAction_eq (𝒟 : Matrix κ κ R) (𝒜 𝒜' : Matrix μ κ R) (b : R) (φ φ' : μ → N) :
    blockAction 𝒟 𝒜 𝒜' b φ φ' =
      (map (LinearMap.inl R _ N) (gaussianForm (𝒟 + b • (𝒜'ᵀ * 𝒜))) +
        ∑ t, ι R (LinearMap.inl R _ N (Pi.single (toLex (t, 1)) 1)) *
          ι R (LinearMap.inr R (κ ×ₗ Fin 2 → R) N (∑ z, (b * 𝒜' z t) • φ z)) +
        ∑ t, ι R (LinearMap.inr R (κ ×ₗ Fin 2 → R) N (∑ z, (b * 𝒜 z t) • φ' z)) *
          ι R (LinearMap.inl R _ N (Pi.single (toLex (t, 0)) 1))) +
      map (LinearMap.inr R (κ ×ₗ Fin 2 → R) N) (-(b • ∑ z, ι R (φ' z) * ι R (φ z))) := by
  set L := LinearMap.inl R (κ ×ₗ Fin 2 → R) N
  set Rr := LinearMap.inr R (κ ×ₗ Fin 2 → R) N
  set e1 : κ → κ ×ₗ Fin 2 → R := fun t ↦ Pi.single (toLex (t, 1)) 1
  set e0 : κ → κ ×ₗ Fin 2 → R := fun t ↦ Pi.single (toLex (t, 0)) 1
  -- the four pieces of the product
  have hAC : map Rr (-(b • ∑ z, ι R (φ' z) * ι R (φ z))) =
      -(b • ∑ z, ι R (Rr (φ' z)) * ι R (Rr (φ z))) := by
    simp only [map_neg, map_smul, map_sum, map_mul, map_apply_ι]
  have hBE : map L (gaussianForm (𝒜'ᵀ * 𝒜)) =
      -∑ z, ι R (L (∑ t, 𝒜' z t • e1 t)) * ι R (L (∑ t, 𝒜 z t • e0 t)) := by
    simp only [gaussianForm, map_neg, map_sum, map_smul, map_mul, map_apply_ι, Matrix.mul_apply,
      transpose_apply, Finset.sum_smul, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
      mul_smul_comm, Finset.smul_sum, smul_smul]
    congr 1
    conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_comm]
  have hBC : b • ∑ z, ι R (L (∑ t, 𝒜' z t • e1 t)) * ι R (Rr (φ z)) =
      ∑ t, ι R (L (e1 t)) * ι R (Rr (∑ z, (b * 𝒜' z t) • φ z)) := by
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
      mul_smul_comm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  have hAE : b • ∑ z, ι R (Rr (φ' z)) * ι R (L (∑ t, 𝒜 z t • e0 t)) =
      ∑ t, ι R (Rr (∑ z, (b * 𝒜 z t) • φ' z)) * ι R (L (e0 t)) := by
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
      mul_smul_comm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  rw [blockAction, gaussianForm_add, gaussianForm_smul, map_add, map_smul, hBE, hAC]
  simp only [map_sub, sub_mul, mul_sub, Finset.sum_sub_distrib, smul_sub]
  rw [← hBC, ← hAE]
  simp only [smul_neg]
  abel

omit [Fintype κ] [LinearOrder κ] in
/-- A bilinear sum of generators through two matrices:
`∑ₜ ι(∑_z P_{zt} a_z) ι(∑_{z'} Q_{tz'} c_{z'}) = ∑_{z z'} (P Q)_{z z'} ι(a_z) ι(c_{z'})`. -/
theorem sum_ι_sum_smul_mul_ι_sum_smul [Fintype κ] {M : Type*} [AddCommGroup M] [Module R M]
    (P : Matrix μ κ R) (Q : Matrix κ μ R) (a c : μ → M) :
    ∑ t, ι R (∑ z, P z t • a z) * ι R (∑ z', Q t z' • c z') =
      ∑ z, ∑ z', (P * Q) z z' • (ι R (a z) * ι R (c z')) := by
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext z'; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦
    Finset.sum_congr rfl fun t _ ↦ by rw [mul_comm]

/-- **FBM1 Theorem B, the Gaussian block integration** (Gaussian-block-integration): for
`K = 𝒟 + b 𝒜'ᵀ 𝒜` invertible,
`∫ exp (-⟨Ψ̄, 𝒟 Ψ⟩ - b ⟨Φ̄ - 𝒜' Ψ̄, Φ - 𝒜 Ψ⟩) F =`
`det K · exp (-⟨Φ̄, D⁰ Φ⟩) · ∫ exp (-⟨W̄, W⟩) F(W̄ + K⁻ᵀ s̄, K⁻¹ W + K⁻¹ s)`,
`D⁰ = b - b² 𝒜 K⁻¹ 𝒜'ᵀ`, `s = b 𝒜'ᵀ Φ`, `s̄ = b 𝒜ᵀ Φ̄`; the substitution in `F` is that of
`berezinPartial_exp_gaussianForm_add_source_mul`. -/
theorem blockIntegration_eq [DecidableEq μ] [Algebra ℚ R] [Module ℚ (ExteriorAlgebra R N)]
    [Module ℚ (ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N))]
    (𝒟 : Matrix κ κ R) (𝒜 𝒜' : Matrix μ κ R) (b : R) (φ φ' : μ → N)
    (hK : IsUnit (𝒟 + b • (𝒜'ᵀ * 𝒜)).det) (F : ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N)) :
    berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (blockAction 𝒟 𝒜 𝒜' b φ φ') * F) =
      (𝒟 + b • (𝒜'ᵀ * 𝒜)).det •
        (IsNilpotent.exp (-∑ z, ∑ z', (b • (1 : Matrix μ μ R) -
            b ^ 2 • (𝒜 * (𝒟 + b • (𝒜'ᵀ * 𝒜))⁻¹ * 𝒜'ᵀ)) z z' • (ι R (φ' z) * ι R (φ z'))) *
          berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2))
            (map (LinearMap.inl R _ N) (IsNilpotent.exp (gaussianForm 1)) *
              map (((pairMap (𝒟 + b • (𝒜'ᵀ * 𝒜))⁻¹ᵀ 1).prodMap LinearMap.id) ∘ₗ
                (LinearMap.id + LinearMap.inr R _ N ∘ₗ
                  pairShift (fun t ↦ ∑ u, (𝒟 + b • (𝒜'ᵀ * 𝒜))⁻¹ t u •
                      ∑ z, (b * 𝒜' z u) • φ z)
                    (fun t ↦ ∑ u, (𝒟 + b • (𝒜'ᵀ * 𝒜))⁻¹ u t • ∑ z, (b * 𝒜 z u) • φ' z) ∘ₗ
                    LinearMap.fst R _ N)) F)) := by
  set K := 𝒟 + b • (𝒜'ᵀ * 𝒜)
  set sS : κ → N := fun t ↦ ∑ z, (b * 𝒜' z t) • φ z
  set sS' : κ → N := fun t ↦ ∑ z, (b * 𝒜 z t) • φ' z
  set L := LinearMap.inl R (κ ×ₗ Fin 2 → R) N
  set Rr := LinearMap.inr R (κ ×ₗ Fin 2 → R) N
  set Y := map L (gaussianForm K) + ∑ t, ι R (L (Pi.single (toLex (t, 1)) 1)) * ι R (Rr (sS t)) +
    ∑ t, ι R (Rr (sS' t)) * ι R (L (Pi.single (toLex (t, 0)) 1))
  set E : ExteriorAlgebra R N := -(b • ∑ z, ι R (φ' z) * ι R (φ z))
  set C : ExteriorAlgebra R N := ∑ t, ∑ u, K⁻¹ t u • (ι R (sS' t) * ι R (sS u))
  have hEsum : E = ∑ z, ι R (-(b • φ' z)) * ι R (φ z) := by
    simp only [E, map_neg, map_smul, neg_mul, smul_mul_assoc, Finset.sum_neg_distrib,
      Finset.smul_sum]
  have hEn : IsNilpotent E := by rw [hEsum]; exact isNilpotent_sum_ι_mul_ι _ _ _
  have hEc : map Rr E ∈ Subalgebra.center R (ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N)) := by
    rw [hEsum, map_sum]
    simpa only [map_mul, map_apply_ι] using sum_ι_mul_ι_mem_center _ _ _
  have hCsum : C = ∑ t, ι R (sS' t) * ι R (∑ u, K⁻¹ t u • sS u) := by
    simp only [C, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
  have hCn : IsNilpotent C := by rw [hCsum]; exact isNilpotent_sum_ι_mul_ι _ _ _
  have hECc : Commute E C := by
    rw [hCsum]
    exact Subalgebra.mem_center_iff.1 (sum_ι_mul_ι_mem_center _ _ _) E
  have hYn : IsNilpotent Y := by
    have hG : map L (gaussianForm K) = -∑ i, ι R (L (Pi.single (toLex (i, 1)) 1)) *
        ι R (L (∑ j, K i j • Pi.single (toLex (j, 0)) 1)) := map_gaussianForm _ K
    have h1 := isNilpotent_sum_ι_mul_ι (R := R) univ
      (fun t ↦ L (Pi.single (toLex (t, 1)) 1 : κ ×ₗ Fin 2 → R)) (fun t ↦ Rr (sS t))
    have h2 := isNilpotent_sum_ι_mul_ι (R := R) univ
      (fun t ↦ Rr (sS' t)) (fun t ↦ L (Pi.single (toLex (t, 0)) 1 : κ ×ₗ Fin 2 → R))
    have hGn : IsNilpotent (map L (gaussianForm K)) := by
      rw [hG]; exact (isNilpotent_sum_ι_mul_ι _ _ _).neg
    have hGc : map L (gaussianForm K) ∈
        Subalgebra.center R (ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N)) := by
      rw [hG]; exact Subalgebra.neg_mem _ (sum_ι_mul_ι_mem_center _ _ _)
    have c1 := sum_ι_mul_ι_mem_center (R := R) univ
      (fun t ↦ L (Pi.single (toLex (t, 1)) 1 : κ ×ₗ Fin 2 → R)) (fun t ↦ Rr (sS t))
    refine Commute.isNilpotent_add ?_ (Commute.isNilpotent_add ?_ hGn h1) h2
    · exact ((Subalgebra.mem_center_iff.1 (Subalgebra.add_mem _ hGc c1)) _).symm
    · exact ((Subalgebra.mem_center_iff.1 hGc) _).symm
  have hcard : Even (Fintype.card (κ ×ₗ Fin 2)) := by simp [Fintype.card_lex]
  rw [blockAction_eq, add_comm,
    IsNilpotent.exp_add_of_commute ((Subalgebra.mem_center_iff.1 hEc) Y).symm (hEn.map _) hYn,
    ← IsNilpotent.map_exp hEn, mul_assoc, berezinPartial_map_inr_mul_of_even _ hcard,
    berezinPartial_exp_gaussianForm_add_source_mul K hK sS sS' F, mul_smul_comm, ← mul_assoc,
    ← IsNilpotent.exp_add_of_commute hECc hEn hCn]
  congr 3
  -- the coarse quadratic form
  have hC : C = ∑ z, ∑ z', (b ^ 2 • (𝒜 * K⁻¹ * 𝒜'ᵀ)) z z' • (ι R (φ' z) * ι R (φ z')) := by
    have h1 : ∀ t, sS' t = ∑ z, (b • 𝒜) z t • φ' z := fun t ↦ by
      simp only [sS', Matrix.smul_apply, smul_eq_mul]
    have h2 : ∀ t, ∑ u, K⁻¹ t u • sS u = ∑ z', (K⁻¹ * (b • 𝒜'ᵀ)) t z' • φ z' := fun t ↦ by
      simp only [sS, Finset.smul_sum, smul_smul, Matrix.mul_apply, Matrix.smul_apply,
        transpose_apply, smul_eq_mul, Finset.sum_smul]
      rw [Finset.sum_comm]
    rw [hCsum]
    simp only [h1, h2]
    rw [sum_ι_sum_smul_mul_ι_sum_smul]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦ ?_
    congr 1
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, sq]
  rw [hC]
  simp only [E, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, sub_smul,
    Finset.sum_sub_distrib,
    neg_sub, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.smul_sum]
  abel

end ExteriorAlgebra
