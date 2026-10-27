/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReflectionPositivity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Cycle

/-!
# Reflected Gaussian Berezin integrals with even insertions

Let `A, B` be matrices on `K`, and let the block matrix
`[[Bᴴ, -∑ᵢ cv i • v i (v i)ᴴ], [∑ⱼ cw j • w j (w j)ᴴ, A]]` act on two copies of `K` (the lower copy
`inl`, the upper copy `inr`). For even elements `ξ, ξ'` of the Grassmann algebra of `K`, the
Berezin integral of its Gaussian times the reflected lower copy of `ξ'` and the upper copy of `ξ`
is a sum over the sets `t` of crossing modes:

  `∫ e^{-ψ̄ D ψ} Θ(ξ')_lower ξ_upper = ∑ₜ (∏_{m ∈ t} cₘ) (∫ e^{-ψ̄ B ψ} ξ' ζₜ)⋆ ∫ e^{-ψ̄ A ψ} ξ ζₜ`,

`Θ ξ = reverse (pairConj ξ)` and `ζₜ` the ordered product of the crossing modes `crossMode v w m`,
`m ∈ t` (`berezin_exp_fromBlocks_mul_eq_sum`). For `ξ = ξ' = 1` this is
`det_fromBlocks_eq_sum_star_mul`. It is the Grassmann reflection-positivity expansion with
insertions of [LP1] `eq:reg-two-crossings` and `eq:reg-half-berezin`.

## Main definitions

* `ExteriorAlgebra.insertionMoment A ξ l = ∫ exp (-ψ̄ A ψ) ξ ζ₁ ⋯ ζₖ`.

## Main results

* `ExteriorAlgebra.berezin_exp_fromBlocks_mul_eq_sum`: the expansion above.
* `ExteriorAlgebra.insertionMoment_one`: `insertionMoment A 1 = gaussianMoment A`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §3.3, `eq:reg-two-crossings`, `eq:reg-half-berezin`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R]

section Moment

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- The quadratic form is even. -/
theorem gaussianForm_mem_even (D : Matrix κ κ R) :
    gaussianForm D ∈ CliffordAlgebra.even (0 : QuadraticForm R (κ ×ₗ Fin 2 → R)) :=
  mem_even_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower D)

omit [Fintype κ] [LinearOrder κ] in
/-- The reflection `Θ ξ = reverse (pairConj ξ)` preserves evenness. -/
theorem reverse_mapSemilinear_pairConj_mem_even [StarRing R]
    {ξ : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)}
    (hξ : ξ ∈ CliffordAlgebra.even (0 : QuadraticForm R (κ ×ₗ Fin 2 → R))) :
    CliffordAlgebra.reverse (mapSemilinear pairConj ξ) ∈
      CliffordAlgebra.even (0 : QuadraticForm R (κ ×ₗ Fin 2 → R)) := by
  have h := mapSemilinear_mem_even pairConj hξ
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at h ⊢
  exact (CliffordAlgebra.reverse_mem_evenOdd_iff _).2 h

variable [Algebra ℚ R]

/-- **The insertion moment** `∫ exp (-ψ̄ A ψ) ξ ζ₁ ⋯ ζₖ`. -/
def insertionMoment (A : Matrix κ κ R) (ξ : ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (l : List (κ ×ₗ Fin 2 → R)) : R :=
  berezin (Pi.basisFun R (κ ×ₗ Fin 2))
    (IsNilpotent.exp (gaussianForm A) * ξ * (l.map (ι R)).prod)

theorem insertionMoment_one (A : Matrix κ κ R) (l : List (κ ×ₗ Fin 2 → R)) :
    insertionMoment A 1 l = gaussianMoment A l := by
  rw [insertionMoment, mul_one, gaussianMoment]

theorem insertionMoment_add (A : Matrix κ κ R) (ξ ξ' : ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (l : List (κ ×ₗ Fin 2 → R)) :
    insertionMoment A (ξ + ξ') l = insertionMoment A ξ l + insertionMoment A ξ' l := by
  simp only [insertionMoment, mul_add, add_mul, map_add]

theorem insertionMoment_smul (A : Matrix κ κ R) (c : R) (ξ : ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (l : List (κ ×ₗ Fin 2 → R)) :
    insertionMoment A (c • ξ) l = c * insertionMoment A ξ l := by
  simp only [insertionMoment, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]

end Moment

variable [StarRing R] [Algebra ℚ R]
variable {K ι ι' : Type*} [Fintype K] [LinearOrder K] [Fintype ι] [LinearOrder ι] [Fintype ι']
  [LinearOrder ι']

/-- **The reflected Gaussian Berezin integral with even insertions** ([LP1]
`eq:reg-two-crossings`, `eq:reg-half-berezin`): for even `ξ, ξ'`, the Berezin integral of the
Gaussian of `[[Bᴴ, -∑ᵢ cv i • v i (v i)ᴴ], [∑ⱼ cw j • w j (w j)ᴴ, A]]` times the reflected lower
copy of `ξ'` and the upper copy of `ξ` is `∑ₜ (∏_{m ∈ t} cₘ) (insertionMoment B ξ' ζₜ)⋆
insertionMoment A ξ ζₜ`, summed over the sets `t` of crossing modes. -/
theorem berezin_exp_fromBlocks_mul_eq_sum (A B : Matrix K K R) (v : ι → K → R) (cv : ι → R)
    (w : ι' → K → R) (cw : ι' → R) {ξ' ξ : ExteriorAlgebra R (K ×ₗ Fin 2 → R)}
    (hξ' : ξ' ∈ CliffordAlgebra.even (0 : QuadraticForm R (K ×ₗ Fin 2 → R)))
    (hξ : ξ ∈ CliffordAlgebra.even (0 : QuadraticForm R (K ×ₗ Fin 2 → R))) :
    berezin (Pi.basisFun R ((K ⊕ₗ K) ×ₗ Fin 2))
      (IsNilpotent.exp (gaussianForm (reindex toLex toLex (fromBlocks Bᴴ
        (-∑ i, cv i • vecMulVec (v i) (star (v i))) (∑ j, cw j • vecMulVec (w j) (star (w j)))
          A))) *
        (map inlBlock (CliffordAlgebra.reverse (mapSemilinear pairConj ξ')) * map inrBlock ξ)) =
      ∑ t : Finset (ι ⊕ₗ ι'), (∏ m ∈ t, Sum.elim cv cw (ofLex m)) *
        star (insertionMoment B ξ' (t.sort.map (crossMode v w))) *
          insertionMoment A ξ (t.sort.map (crossMode v w)) := by
  set bH := Pi.basisFun R (K ×ₗ Fin 2)
  set bF := Pi.basisFun R ((K ⊕ₗ K) ×ₗ Fin 2)
  rw [gaussianForm_fromBlocks]
  have h2 (D : Matrix K K R) (f : (K ×ₗ Fin 2 → R) →ₗ[R] ((K ⊕ₗ K) ×ₗ Fin 2 → R)) :
      map f (gaussianForm D) ∈ ⋀[R]^2 ((K ⊕ₗ K) ×ₗ Fin 2 → R) := by
    rw [map_gaussianForm]
    exact neg_mem (Submodule.sum_mem _ fun _ _ ↦ ι_mul_ι_mem_exteriorPower _ _)
  have hC2 : (∑ m, Sum.elim cv cw (ofLex m) •
      (ExteriorAlgebra.ι R (inlBlock (pairConj (crossMode v w m))) *
        ExteriorAlgebra.ι R (inrBlock (crossMode v w m)))) ∈
      ⋀[R]^2 ((K ⊕ₗ K) ×ₗ Fin 2 → R) :=
    Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (ι_mul_ι_mem_exteriorPower _ _)
  have hcen {x : ExteriorAlgebra R ((K ⊕ₗ K) ×ₗ Fin 2 → R)}
      (hx : x ∈ ⋀[R]^2 ((K ⊕ₗ K) ×ₗ Fin 2 → R)) (y) : Commute x y :=
    ((Subalgebra.mem_center_iff.1 (mem_center_of_mem_exteriorPower_two hx)) y).symm
  have hcenE {x : ExteriorAlgebra R ((K ⊕ₗ K) ×ₗ Fin 2 → R)}
      (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm R ((K ⊕ₗ K) ×ₗ Fin 2 → R))) (y) :
      Commute x y :=
    ((Subalgebra.mem_center_iff.1 (even_le_center hx)) y).symm
  have hnil {x : ExteriorAlgebra R ((K ⊕ₗ K) ×ₗ Fin 2 → R)}
      (hx : x ∈ ⋀[R]^2 ((K ⊕ₗ K) ×ₗ Fin 2 → R)) : IsNilpotent x :=
    isNilpotent_of_mem_exteriorPower bF two_ne_zero hx
  have hA : IsNilpotent (gaussianForm A) :=
    isNilpotent_of_mem_exteriorPower bH two_ne_zero (gaussianForm_mem_exteriorPower A)
  have hB : IsNilpotent (gaussianForm B) :=
    isNilpotent_of_mem_exteriorPower bH two_ne_zero (gaussianForm_mem_exteriorPower B)
  rw [IsNilpotent.exp_add_of_commute (hcen (Submodule.add_mem _ (h2 A _) (h2 Bᴴ _)) _)
      (hnil (Submodule.add_mem _ (h2 A _) (h2 Bᴴ _))) (hnil hC2),
    IsNilpotent.exp_add_of_commute (hcen (h2 A _) _) (hnil (h2 A _)) (hnil (h2 Bᴴ _))]
  have hcA (y : ExteriorAlgebra R ((K ⊕ₗ K) ×ₗ Fin 2 → R)) :
      Commute (map inrBlock (IsNilpotent.exp (gaussianForm A))) y := by
    rw [IsNilpotent.map_exp hA]
    exact IsNilpotent.commute_exp_left (hcen (h2 A _) y)
  have hEB : IsNilpotent.exp (map (inlBlock (β := K)) (gaussianForm Bᴴ)) = map inlBlock
      (CliffordAlgebra.reverse (mapSemilinear pairConj (IsNilpotent.exp (gaussianForm B)))) := by
    rw [IsNilpotent.map_exp hB, CliffordAlgebra.reverse_exp (hB.map _),
      reverse_mapSemilinear_gaussianForm, IsNilpotent.map_exp
        (isNilpotent_of_mem_exteriorPower bH two_ne_zero (gaussianForm_mem_exteriorPower Bᴴ))]
  have hcB (y : ExteriorAlgebra R ((K ⊕ₗ K) ×ₗ Fin 2 → R)) : Commute (map inlBlock
      (CliffordAlgebra.reverse (mapSemilinear pairConj (IsNilpotent.exp (gaussianForm B))))) y := by
    rw [← hEB]
    exact IsNilpotent.commute_exp_left (hcen (h2 Bᴴ _) y)
  have hc' (y : ExteriorAlgebra R ((K ⊕ₗ K) ×ₗ Fin 2 → R)) :
      Commute (map (inlBlock (β := K)) (CliffordAlgebra.reverse (mapSemilinear pairConj ξ'))) y :=
    hcenE (map_mem_even _ (reverse_mapSemilinear_pairConj_mem_even hξ')) y
  have hc (y : ExteriorAlgebra R ((K ⊕ₗ K) ×ₗ Fin 2 → R)) :
      Commute (map (inrBlock (α := K)) ξ) y :=
    hcenE (map_mem_even _ hξ) y
  rw [← IsNilpotent.map_exp hA, hEB, exp_sum_smul_ι_mul_ι, Finset.powerset_univ, Finset.mul_sum,
    Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  set Z := ((t.sort.map (crossMode v w)).map (ExteriorAlgebra.ι R)).prod with hZ
  have hPa : (t.sort.map fun m ↦
      ExteriorAlgebra.ι R (inlBlock (β := K) (pairConj (crossMode v w m)))).prod =
      map inlBlock (mapSemilinear pairConj Z) := by
    simp only [hZ, List.map_map, Function.comp_def, map_list_prod, mapSemilinear_ι, map_apply_ι]
  have hPb : (t.sort.map fun m ↦ ExteriorAlgebra.ι R (inrBlock (α := K) (crossMode v w m))).prod =
      map inrBlock Z := by
    simp only [hZ, List.map_map, Function.comp_def, map_list_prod, map_apply_ι]
  set eA := map (inrBlock (α := K)) (IsNilpotent.exp (gaussianForm A))
  set eB := map (inlBlock (β := K))
    (CliffordAlgebra.reverse (mapSemilinear pairConj (IsNilpotent.exp (gaussianForm B))))
  set X' := map (inlBlock (β := K)) (CliffordAlgebra.reverse (mapSemilinear pairConj ξ'))
  set X := map (inrBlock (α := K)) ξ
  set Pa := map (inlBlock (β := K)) (CliffordAlgebra.reverse (mapSemilinear pairConj Z))
  set Pb := map (inrBlock (α := K)) Z
  have key : berezin bF (eA * eB * (Pa * Pb) * (X' * X)) =
      star (insertionMoment B ξ' (t.sort.map (crossMode v w))) *
        insertionMoment A ξ (t.sort.map (crossMode v w)) := by
    have hre : eA * eB * (Pa * Pb) * (X' * X) = Pa * (X' * eB) * (eA * X * Pb) := by
      have h := (hc' (Pa * Pb)).mul_left (hc (Pa * Pb))
      rw [mul_assoc, ← h.eq]
      simp only [mul_assoc]
      rw [(hcB X').left_comm, (hcA X').left_comm, (hcA eB).left_comm, (hc' Pa).symm.left_comm,
        (hcB Pa).symm.left_comm, (hcA Pa).symm.left_comm, (hc Pa).symm.left_comm]
    rw [hre]
    have h := berezin_map_inlBlock_mul_map_inrBlock
      (IsNilpotent.exp (gaussianForm B) * ξ' * Z) (IsNilpotent.exp (gaussianForm A) * ξ * Z)
    simp only [map_mul, CliffordAlgebra.reverse.map_mul] at h
    rw [insertionMoment, insertionMoment]
    exact h
  rw [hPa, hPb, ← map_reverse, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, key,
    mul_assoc]

end ExteriorAlgebra
