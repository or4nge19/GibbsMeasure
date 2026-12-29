/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.IntegrationByParts
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.PartialBerezin

/-!
# Gaussian integrals with external sources: completion of the square

Integrate out the generator pairs `Wₜ = ψₜ = e (t, 0)`, `W̄ₜ = ψ̄ₜ = e (t, 1)` of
`κ ×ₗ Fin 2 → R` in the Grassmann algebra of `(κ ×ₗ Fin 2 → R) × N`, whose second factor carries
the external generators. For an invertible `K` and external sources `s, s̄ : κ → N`,
`berezinPartial_exp_gaussianForm_add_source_mul` is the Gaussian block identity

`∫ exp (-⟨W̄, K W⟩ + ⟨W̄, s⟩ + ⟨s̄, W⟩) F(W̄, W) =`
`  det K · exp ⟨s̄, K⁻¹ s⟩ · ∫ exp (-⟨W̄, W⟩) F(W̄ + K⁻ᵀ s̄, K⁻¹ W + K⁻¹ s)`,

with all products in their displayed order, `⟨W̄, s⟩ = ∑ₜ W̄ₜ sₜ`, `⟨s̄, W⟩ = ∑ₜ s̄ₜ Wₜ` and
`⟨s̄, K⁻¹ s⟩ = ∑ₜᵤ (K⁻¹)ₜᵤ s̄ₜ sᵤ`. The proof translates `W ↦ W + K⁻¹ s`, `W̄ ↦ W̄ + K⁻ᵀ s̄`
(`berezinPartial_map_translate`), which completes the square, and then substitutes `W ↦ K⁻¹ W`
(`berezinPartial_map_inl_exp_gaussianForm_mul_map_pairMap`).

## Main results

* `pairShift a ā`: the linear map `ψₜ ↦ a t`, `ψ̄ₜ ↦ ā t` into the external generators.
* `berezinPartial_map_inl_exp_gaussianForm_mul_map_pairMap`: the substitution `ψ ↦ P ψ` in a
  partial Gaussian integral, `∫ e^{-⟨ψ̄, A Pᵀ ψ⟩} F(ψ̄, P ψ) = det P ∫ e^{-⟨ψ̄, A ψ⟩} F`, for every
  `P`.
* `map_translate_gaussian_source`: the completion of the square.
* `berezinPartial_exp_gaussianForm_add_source_mul`: the Gaussian block identity.

The sources are linear combinations of external generators (`s, s̄ : κ → N`), as in the block
identity, where they are linear in the external fields.

Searched (pin `d13f23b7`): `rg -i "berezin|grassmann|completing the square"` over
`.lake/packages/mathlib/Mathlib`: no Grassmann Gaussian integral with sources.

## References

* FBM1 (*Chamber fermion locality and local integration*) Theorem B,
  (Gaussian-block-integration) and (block-square-completion): this is its generic core, with
  `Γ = K⁻¹`, `Ψᶜ = Γ s` and `Ψ̄ᶜ = Γᵀ s̄`.
-/

@[expose] public section

open Finset Module Matrix

namespace ExteriorAlgebra

variable {R κ N : Type*} [CommRing R] [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module R N]

/-! ### Shifts of the generator pairs -/

omit [LinearOrder κ] in
/-- The linear map `ψₜ ↦ a t`, `ψ̄ₜ ↦ ā t` from the generator pairs into `N`. -/
def pairShift (a ā : κ → N) : (κ ×ₗ Fin 2 → R) →ₗ[R] N :=
  ∑ t, ((LinearMap.proj (toLex (t, 0))).smulRight (a t) +
    (LinearMap.proj (toLex (t, 1))).smulRight (ā t))

theorem pairShift_single_zero (a ā : κ → N) (t : κ) :
    pairShift (R := R) a ā (Pi.single (toLex (t, 0)) 1) = a t := by
  simp [pairShift, Pi.single_apply]

theorem pairShift_single_one (a ā : κ → N) (t : κ) :
    pairShift (R := R) a ā (Pi.single (toLex (t, 1)) 1) = ā t := by
  simp [pairShift, Pi.single_apply]

/-! ### Products of pairs of generators -/

section Pairs

variable {M : Type*} [AddCommGroup M] [Module R M]

omit [Fintype κ] [LinearOrder κ] in
theorem sum_ι_mul_ι_mem_center (s : Finset κ) (a b : κ → M) :
    ∑ t ∈ s, ι R (a t) * ι R (b t) ∈ Subalgebra.center R (ExteriorAlgebra R M) :=
  Subalgebra.sum_mem _ fun _ _ ↦ ι_mul_ι_mem_center _ _

omit [Fintype κ] [LinearOrder κ] in
theorem isNilpotent_sum_ι_mul_ι (s : Finset κ) (a b : κ → M) :
    IsNilpotent (∑ t ∈ s, ι R (a t) * ι R (b t)) := by
  simpa using isNilpotent_sum_smul_ι_mul_ι s (fun _ ↦ (1 : R)) a b

end Pairs

/-! ### Substitution in a partial Gaussian integral -/

theorem det_pairMap_comp_basisFun (P : Matrix κ κ R) :
    (Pi.basisFun R (κ ×ₗ Fin 2)).det (pairMap P 1 ∘ Pi.basisFun R (κ ×ₗ Fin 2)) = P.det := by
  have h1 := berezin_map (Pi.basisFun R (κ ×ₗ Fin 2)) (Pi.basisFun R (κ ×ₗ Fin 2)) (pairMap P 1)
    ((Pi.basisFun R (κ ×ₗ Fin 2)).ExteriorAlgebra Finset.univ)
  rw [berezin_map_pairMap, berezin_basis_univ, det_one, mul_one, mul_one, mul_one] at h1
  exact h1.symm

/-! ### Completion of the square -/

/-- **Completion of the square**: translating `W ↦ W + K⁻¹ s`, `W̄ ↦ W̄ + K⁻ᵀ s̄` carries
`-⟨W̄, K W⟩ + ⟨W̄, s⟩ + ⟨s̄, W⟩` to `-⟨W̄, K W⟩ + ⟨s̄, K⁻¹ s⟩`, all products in their displayed
order. -/
theorem map_translate_gaussian_source (K : Matrix κ κ R) (hK : IsUnit K.det) (s s' : κ → N) :
    map (LinearMap.id + LinearMap.inr R _ N ∘ₗ
        pairShift (fun t ↦ ∑ u, K⁻¹ t u • s u) (fun t ↦ ∑ u, K⁻¹ u t • s' u) ∘ₗ
          LinearMap.fst R _ N)
      (map (LinearMap.inl R _ N) (gaussianForm K) +
        ∑ t, ι R (LinearMap.inl R _ N (Pi.single (toLex (t, 1)) 1)) *
          ι R (LinearMap.inr R (κ ×ₗ Fin 2 → R) N (s t)) +
        ∑ t, ι R (LinearMap.inr R (κ ×ₗ Fin 2 → R) N (s' t)) *
          ι R (LinearMap.inl R _ N (Pi.single (toLex (t, 0)) 1))) =
      map (LinearMap.inl R _ N) (gaussianForm K) +
        map (LinearMap.inr R (κ ×ₗ Fin 2 → R) N)
          (∑ t, ∑ u, K⁻¹ t u • (ι R (s' t) * ι R (s u))) := by
  set a : κ → N := fun t ↦ ∑ u, K⁻¹ t u • s u
  set ā : κ → N := fun t ↦ ∑ u, K⁻¹ u t • s' u
  set T : (κ ×ₗ Fin 2 → R) × N →ₗ[R] (κ ×ₗ Fin 2 → R) × N :=
    LinearMap.id + LinearMap.inr R _ N ∘ₗ pairShift a ā ∘ₗ LinearMap.fst R _ N
  have ha (i : κ) : ∑ j, K i j • a j = s i := by
    simp only [a, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, mul_nonsing_inv K hK, Matrix.one_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hā (j : κ) : ∑ i, K i j • ā i = s' j := by
    simp only [ā, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, mul_comm (K _ j), ← Matrix.mul_apply, nonsing_inv_mul K hK,
      Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have hTl (v : κ ×ₗ Fin 2 → R) :
      T (LinearMap.inl R _ N v) =
        LinearMap.inl R _ N v + LinearMap.inr R _ N (pairShift a ā v) := by
    simp [T]
  have hTr (n : N) : T (LinearMap.inr R (κ ×ₗ Fin 2 → R) N n) = LinearMap.inr R _ N n := by
    simp [T]
  have hgK : map (LinearMap.inl R _ N) (gaussianForm K) =
      -∑ i, ι R (LinearMap.inl R _ N (Pi.single (toLex (i, 1)) 1)) *
        ι R (LinearMap.inl R _ N (∑ j, K i j • Pi.single (toLex (j, 0)) 1)) :=
    map_gaussianForm _ K
  have hgT : map T (map (LinearMap.inl R _ N) (gaussianForm K)) =
      -∑ i, (ι R (LinearMap.inl R _ N (Pi.single (toLex (i, 1)) 1)) +
          ι R (LinearMap.inr R (κ ×ₗ Fin 2 → R) N (ā i))) *
        (ι R (LinearMap.inl R _ N (∑ j, K i j • Pi.single (toLex (j, 0)) 1)) +
          ι R (LinearMap.inr R (κ ×ₗ Fin 2 → R) N (s i))) := by
    rw [hgK, map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hps : pairShift a ā (∑ j, K i j • (Pi.single (toLex (j, 0)) 1 : κ ×ₗ Fin 2 → R)) =
        s i := by
      rw [map_sum]
      simp only [map_smul, pairShift_single_zero, ha]
    rw [map_mul, map_apply_ι, map_apply_ι, hTl, hTl, map_add, map_add, pairShift_single_one, hps]
  have hcross : ∑ i, ι R (LinearMap.inr R (κ ×ₗ Fin 2 → R) N (ā i)) *
      ι R (LinearMap.inl R _ N (∑ j, K i j • Pi.single (toLex (j, 0)) 1)) =
      ∑ j, ι R (LinearMap.inr R (κ ×ₗ Fin 2 → R) N (s' j)) *
        ι R (LinearMap.inl R _ N (Pi.single (toLex (j, 0)) 1)) := by
    simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← smul_mul_assoc, ← Finset.sum_mul, ← map_smul, ← map_sum, hā]
  have hC : map (LinearMap.inr R (κ ×ₗ Fin 2 → R) N)
      (∑ t, ∑ u, K⁻¹ t u • (ι R (s' t) * ι R (s u))) =
      ∑ t, ι R (LinearMap.inr R (κ ×ₗ Fin 2 → R) N (s' t)) *
        ι R (LinearMap.inr R (κ ×ₗ Fin 2 → R) N (a t)) := by
    simp only [a, map_sum, map_smul, map_mul, map_apply_ι, Finset.mul_sum, mul_smul_comm]
  rw [map_add, map_add, hgT, hgK, hC, map_sum (map T), map_sum (map T)]
  simp only [map_mul, map_apply_ι, hTl, hTr, map_add, pairShift_single_zero, pairShift_single_one,
    mul_add, add_mul, Finset.sum_add_distrib, neg_add]
  rw [hcross]
  abel

variable [Algebra ℚ R]

/-- **Substitution `ψ ↦ P ψ` in a partial Gaussian integral** (no invertibility):
`∫ e^{-⟨ψ̄, A Pᵀ ψ⟩} F(ψ̄, P ψ) = det P ∫ e^{-⟨ψ̄, A ψ⟩} F(ψ̄, ψ)`. -/
theorem berezinPartial_map_inl_exp_gaussianForm_mul_map_pairMap (A P : Matrix κ κ R)
    (y : ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N)) :
    berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2))
        (map (LinearMap.inl R _ N) (IsNilpotent.exp (gaussianForm (A * Pᵀ))) *
          map ((pairMap P 1).prodMap LinearMap.id) y) =
      P.det • berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2))
        (map (LinearMap.inl R _ N) (IsNilpotent.exp (gaussianForm A)) * y) := by
  have hnil : IsNilpotent (gaussianForm A) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun R (κ ×ₗ Fin 2)) two_ne_zero
      (gaussianForm_mem_exteriorPower A)
  have hl : (pairMap P 1).prodMap (LinearMap.id : N →ₗ[R] N) ∘ₗ LinearMap.inl R _ N =
      LinearMap.inl R _ N ∘ₗ pairMap P 1 := LinearMap.ext fun _ ↦ by simp
  have hG : map ((pairMap P 1).prodMap (LinearMap.id : N →ₗ[R] N))
      (map (LinearMap.inl R _ N) (IsNilpotent.exp (gaussianForm A))) =
      map (LinearMap.inl R _ N) (IsNilpotent.exp (gaussianForm (A * Pᵀ))) := by
    rw [← AlgHom.comp_apply, map_comp_map, hl, ← map_comp_map, AlgHom.comp_apply,
      IsNilpotent.map_exp hnil, map_pairMap_gaussianForm, one_mul]
  rw [← hG, ← map_mul, berezinPartial_map_prodMap, det_pairMap_comp_basisFun]

/-! ### The Gaussian block identity -/

/-- **Gaussian integral with external sources** (completion of the square): for invertible `K`
and external sources `s, s̄ : κ → N`,
`∫ exp (-⟨W̄, K W⟩ + ⟨W̄, s⟩ + ⟨s̄, W⟩) F(W̄, W) =`
`det K · exp ⟨s̄, K⁻¹ s⟩ · ∫ exp (-⟨W̄, W⟩) F(W̄ + K⁻ᵀ s̄, K⁻¹ W + K⁻¹ s)`. The substitution in
`F` is the algebra map of `(pairMap K⁻¹ᵀ 1).prodMap id ∘ (id + inr ∘ pairShift (K⁻¹ s) (K⁻ᵀ s̄) ∘
fst)`. -/
theorem berezinPartial_exp_gaussianForm_add_source_mul
    [Module ℚ (ExteriorAlgebra R N)] [Module ℚ (ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N))]
    (K : Matrix κ κ R) (hK : IsUnit K.det) (s s' : κ → N)
    (F : ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N)) :
    berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (map (LinearMap.inl R _ N) (gaussianForm K) +
          ∑ t, ι R (LinearMap.inl R _ N (Pi.single (toLex (t, 1)) 1)) *
            ι R (LinearMap.inr R (κ ×ₗ Fin 2 → R) N (s t)) +
          ∑ t, ι R (LinearMap.inr R (κ ×ₗ Fin 2 → R) N (s' t)) *
            ι R (LinearMap.inl R _ N (Pi.single (toLex (t, 0)) 1))) * F) =
      K.det • (IsNilpotent.exp (∑ t, ∑ u, K⁻¹ t u • (ι R (s' t) * ι R (s u))) *
        berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2))
          (map (LinearMap.inl R _ N) (IsNilpotent.exp (gaussianForm 1)) *
            map (((pairMap K⁻¹ᵀ 1).prodMap LinearMap.id) ∘ₗ
              (LinearMap.id + LinearMap.inr R _ N ∘ₗ
                pairShift (fun t ↦ ∑ u, K⁻¹ t u • s u) (fun t ↦ ∑ u, K⁻¹ u t • s' u) ∘ₗ
                  LinearMap.fst R _ N)) F)) := by
  set a : κ → N := fun t ↦ ∑ u, K⁻¹ t u • s u
  set ā : κ → N := fun t ↦ ∑ u, K⁻¹ u t • s' u
  set T : (κ ×ₗ Fin 2 → R) × N →ₗ[R] (κ ×ₗ Fin 2 → R) × N :=
    LinearMap.id + LinearMap.inr R _ N ∘ₗ pairShift a ā ∘ₗ LinearMap.fst R _ N
  set B := Pi.basisFun R (κ ×ₗ Fin 2)
  set X := map (LinearMap.inl R _ N) (gaussianForm K) +
    ∑ t, ι R (LinearMap.inl R _ N (Pi.single (toLex (t, 1)) 1)) *
      ι R (LinearMap.inr R (κ ×ₗ Fin 2 → R) N (s t)) +
    ∑ t, ι R (LinearMap.inr R (κ ×ₗ Fin 2 → R) N (s' t)) *
      ι R (LinearMap.inl R _ N (Pi.single (toLex (t, 0)) 1))
  set C := ∑ t, ∑ u, K⁻¹ t u • (ι R (s' t) * ι R (s u))
  -- the quadratic forms are central and nilpotent
  have hgK : map (LinearMap.inl R _ N) (gaussianForm K) =
      -∑ i, ι R (LinearMap.inl R _ N (Pi.single (toLex (i, 1)) 1)) *
        ι R (LinearMap.inl R _ N (∑ j, K i j • Pi.single (toLex (j, 0)) 1)) :=
    map_gaussianForm _ K
  have hGc : map (LinearMap.inl R _ N) (gaussianForm K) ∈
      Subalgebra.center R (ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N)) :=
    by rw [hgK]; exact Subalgebra.neg_mem _ (sum_ι_mul_ι_mem_center _ _ _)
  have hGn : IsNilpotent (map (LinearMap.inl R _ N) (gaussianForm K)) :=
    by rw [hgK]; exact (isNilpotent_sum_ι_mul_ι _ _ _).neg
  have hC' : C = ∑ t, ι R (s' t) * ι R (a t) := by
    simp only [C, a, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
  have hCn : IsNilpotent C := by rw [hC']; exact isNilpotent_sum_ι_mul_ι _ _ _
  have hCc : map (LinearMap.inr R (κ ×ₗ Fin 2 → R) N) C ∈
      Subalgebra.center R (ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N)) := by
    rw [hC', map_sum]
    simpa only [map_mul, map_apply_ι] using sum_ι_mul_ι_mem_center _ _ _
  have hXn : IsNilpotent X := by
    have h1 := isNilpotent_sum_ι_mul_ι (R := R) univ
      (fun t ↦ LinearMap.inl R _ N (Pi.single (toLex (t, 1)) 1 : κ ×ₗ Fin 2 → R))
      (fun t ↦ LinearMap.inr R (κ ×ₗ Fin 2 → R) N (s t))
    have h2 := isNilpotent_sum_ι_mul_ι (R := R) univ
      (fun t ↦ LinearMap.inr R (κ ×ₗ Fin 2 → R) N (s' t))
      (fun t ↦ LinearMap.inl R _ N (Pi.single (toLex (t, 0)) 1 : κ ×ₗ Fin 2 → R))
    have c1 := sum_ι_mul_ι_mem_center (R := R) univ
      (fun t ↦ LinearMap.inl R _ N (Pi.single (toLex (t, 1)) 1 : κ ×ₗ Fin 2 → R))
      (fun t ↦ LinearMap.inr R (κ ×ₗ Fin 2 → R) N (s t))
    refine Commute.isNilpotent_add ?_ (Commute.isNilpotent_add ?_ hGn h1) h2
    · exact ((Subalgebra.mem_center_iff.1 (Subalgebra.add_mem _ hGc c1)) _).symm
    · exact ((Subalgebra.mem_center_iff.1 hGc) _).symm
  -- translate, split the exponential, and substitute
  have hsplit : IsNilpotent.exp (map T X) =
      map (LinearMap.inr R (κ ×ₗ Fin 2 → R) N) (IsNilpotent.exp C) *
        map (LinearMap.inl R _ N) (IsNilpotent.exp (gaussianForm K)) := by
    rw [map_translate_gaussian_source K hK s s', add_comm,
      IsNilpotent.exp_add_of_commute ((Subalgebra.mem_center_iff.1 hCc) _).symm (hCn.map _) hGn,
      ← IsNilpotent.map_exp hCn, ← IsNilpotent.map_exp (isNilpotent_of_mem_exteriorPower B
        two_ne_zero (gaussianForm_mem_exteriorPower K))]
  have hcard : Even (Fintype.card (κ ×ₗ Fin 2)) := by
    simp [Fintype.card_lex]
  have hsub := berezinPartial_map_inl_exp_gaussianForm_mul_map_pairMap K K⁻¹ᵀ (map T F)
  rw [transpose_transpose, mul_nonsing_inv K hK, det_transpose] at hsub
  have hdet : K.det * K⁻¹.det = 1 := by rw [← det_mul, mul_nonsing_inv K hK, det_one]
  have htr := berezinPartial_map_translate B (pairShift a ā) (IsNilpotent.exp X * F)
  rw [← htr, map_mul, IsNilpotent.map_exp hXn, hsplit, mul_assoc,
    berezinPartial_map_inr_mul_of_even B hcard, ← map_comp_map, AlgHom.comp_apply, hsub,
    mul_smul_comm, smul_smul, hdet, one_smul]

end ExteriorAlgebra
