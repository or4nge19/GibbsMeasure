/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.SigmaCycle
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockCyclic
public import Mathlib.Data.Matrix.Block

/-!
# Gaussian forms on blocks of different sizes

The generators `ψ_A, ψ̄_A` of a Grassmann algebra over `Σₗ j, κ j` (the pairs `(A, ε)`,
`A = (j, a)`) are, block by block, the generators of the blocks `κ j ×ₗ Fin 2`: the order
isomorphism `sigmaPairIso` and the relabeling `sigmaPairMap`, `(⟨j, a⟩, ε) ↦ ⟨j, (a, ε)⟩`,
preserve the Berezin integral (`berezin_map_sigmaPairMap`). The Gaussian form of a matrix on
`Σₗ j, κ j` is the double sum over the blocks (`map_sigmaPairMap_gaussianForm`), and that of a
block-diagonal matrix is the sum of the Gaussian forms of its blocks
(`map_sigmaPairMap_gaussianForm_blockDiagonal'`). With crossing entries
`x_{c μ}` from the generator `L_c μ` of the block `c` to the generator `U_c μ` of the next block
and `y_{c μ}` back (`μ` a crossing mode of the cut `c`, of a type depending on the cut), the
Gaussian form is the exponent of the cycle of blocks of `SigmaCycle`, with the crossing modes
`(μ, ε)`: `-x_{c μ} ψ̄_L ψ_U` (`ε = 0`) and `y_{c μ} ψ_L ψ̄_U` (`ε = 1`)
(`map_sigmaPairMap_gaussianForm_cycle`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2.
-/

@[expose] public section

open Module

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {N : ℕ} {κ : Fin (N + 1) → Type*} [∀ j, Fintype (κ j)]
  [∀ j, LinearOrder (κ j)]

/-! ### The generators block by block -/

/-- The generator `(⟨j, a⟩, ε)` as the generator `(a, ε)` of the block `j`. -/
def sigmaPairFun (q : (Σₗ j, κ j) ×ₗ Fin 2) : Σₗ j, (κ j ×ₗ Fin 2) :=
  toLex ⟨(ofLex (ofLex q).1).1, toLex ((ofLex (ofLex q).1).2, (ofLex q).2)⟩

omit [∀ j, Fintype (κ j)] in
theorem strictMono_sigmaPairFun : StrictMono (sigmaPairFun (κ := κ)) := by
  intro q q' hq
  obtain ⟨⟨A, ε⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨A', ε'⟩, rfl⟩ := toLex.surjective q'
  obtain ⟨⟨j, a⟩, rfl⟩ := toLex.surjective A
  obtain ⟨⟨j', a'⟩, rfl⟩ := toLex.surjective A'
  change toLex (⟨j, toLex (a, ε)⟩ : Σ j, κ j ×ₗ Fin 2) <
    toLex (⟨j', toLex (a', ε')⟩ : Σ j, κ j ×ₗ Fin 2)
  rcases Prod.Lex.toLex_lt_toLex.1 hq with hA | ⟨hA, hε⟩
  · rcases Sigma.lex_iff.1 hA with hj | ⟨hj, ha⟩
    · exact Sigma.Lex.left _ _ hj
    · obtain rfl : j = j' := hj
      exact Sigma.Lex.right _ _ (Prod.Lex.toLex_lt_toLex.2 (Or.inl ha))
  · have hA' := Sigma.mk.inj_iff.1 (toLex.injective hA)
    obtain rfl := hA'.1
    obtain rfl := eq_of_heq hA'.2
    exact Sigma.Lex.right _ _ (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hε⟩))

omit [∀ j, Fintype (κ j)] [∀ j, LinearOrder (κ j)] in
theorem surjective_sigmaPairFun : Function.Surjective (sigmaPairFun (κ := κ)) := by
  intro p
  obtain ⟨⟨j, q⟩, rfl⟩ := toLex.surjective p
  obtain ⟨⟨a, ε⟩, rfl⟩ := toLex.surjective q
  exact ⟨toLex (toLex (⟨j, a⟩ : Σ j, κ j), ε), rfl⟩

/-- **The generators block by block**, as an order isomorphism. -/
noncomputable def sigmaPairIso : (Σₗ j, κ j) ×ₗ Fin 2 ≃o Σₗ j, (κ j ×ₗ Fin 2) :=
  StrictMono.orderIsoOfSurjective _ strictMono_sigmaPairFun surjective_sigmaPairFun

variable (R κ) in
/-- **The relabeling of the generators block by block.** -/
noncomputable def sigmaPairMap :
    ((Σₗ j, κ j) ×ₗ Fin 2 → R) →ₗ[R] ((Σₗ j, (κ j ×ₗ Fin 2)) → R) :=
  (Pi.basisFun R _).constr R fun q ↦ Pi.single (sigmaPairFun q) 1

theorem sigmaPairMap_single (q : (Σₗ j, κ j) ×ₗ Fin 2) :
    sigmaPairMap R κ (Pi.single q 1) = Pi.single (sigmaPairFun q) 1 := by
  rw [← Pi.basisFun_apply R, sigmaPairMap, Basis.constr_basis]

theorem sigmaPairMap_single_mk (j : Fin (N + 1)) (a : κ j) (ε : Fin 2) :
    sigmaPairMap R κ (Pi.single (toLex (toLex (⟨j, a⟩ : Σ j, κ j), ε)) 1) =
      sigmaEmb j (Pi.single (toLex (a, ε)) 1) := by
  rw [sigmaPairMap_single, sigmaEmb_single]
  rfl

/-- `sigmaPairMap_single_mk` for any decidability of equality of the generators. -/
theorem sigmaPairMap_single_mk' [DecidableEq ((Σₗ j, κ j) ×ₗ Fin 2)] (j : Fin (N + 1)) (a : κ j)
    (ε : Fin 2) :
    sigmaPairMap R κ (Pi.single (toLex (toLex (⟨j, a⟩ : Σ j, κ j), ε)) 1) =
      sigmaEmb j (Pi.single (toLex (a, ε)) 1) := by
  convert sigmaPairMap_single_mk (R := R) j a ε

/-- **The relabeling block by block preserves the Berezin integral.** -/
theorem berezin_map_sigmaPairMap (x : ExteriorAlgebra R ((Σₗ j, κ j) ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R (Σₗ j, (κ j ×ₗ Fin 2))) (map (sigmaPairMap R κ) x) =
      berezin (Pi.basisFun R ((Σₗ j, κ j) ×ₗ Fin 2)) x :=
  berezin_map_of_orderIso _ _ sigmaPairIso (fun q ↦ by
    rw [Pi.basisFun_apply, sigmaPairMap_single, Pi.basisFun_apply]
    rfl) x

/-! ### Gaussian forms -/

/-- **The Gaussian form of a matrix on the blocks**, as a double sum over the blocks. -/
theorem map_sigmaPairMap_gaussianForm (D : Matrix (Σₗ j, κ j) (Σₗ j, κ j) R) :
    map (sigmaPairMap R κ) (gaussianForm D) =
      -∑ j, ∑ a : κ j, ∑ k, ∑ b : κ k,
        D (toLex ⟨j, a⟩) (toLex ⟨k, b⟩) • (ι R (sigmaEmb j (Pi.single (toLex (a, 1)) 1)) *
          ι R (sigmaEmb k (Pi.single (toLex (b, 0)) 1))) := by
  rw [gaussianForm, map_neg]
  congr 1
  rw [map_sum, ← Equiv.sum_comp toLex]
  simp only [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum, ← Equiv.sum_comp toLex]
  simp only [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, map_mul, map_apply_ι, map_apply_ι]
  congr 2
  · exact congrArg (ι R) (sigmaPairMap_single_mk j a 1)
  · exact congrArg (ι R) (sigmaPairMap_single_mk k b 0)

/-- **The Gaussian form of a block-diagonal matrix** is the sum of the Gaussian forms of its
blocks. -/
theorem map_sigmaPairMap_gaussianForm_blockDiagonal'
    (Dj : (j : Fin (N + 1)) → Matrix (κ j) (κ j) R) :
    map (sigmaPairMap R κ)
        (gaussianForm (Matrix.of fun A B : Σₗ j, κ j ↦
          Matrix.blockDiagonal' Dj (ofLex A) (ofLex B))) =
      ∑ j, map (sigmaEmb (G := fun i ↦ κ i ×ₗ Fin 2) j)
        (gaussianForm (Dj j) : ExteriorAlgebra R (κ j ×ₗ Fin 2 → R)) := by
  refine (map_sigmaPairMap_gaussianForm _).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gaussianForm, map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, map_mul, map_apply_ι, map_apply_ι]
    simp only [Matrix.of_apply, ofLex_toLex, Matrix.blockDiagonal'_apply_eq]
  · intro k _ hk
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp only [Matrix.of_apply, ofLex_toLex, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hk),
      zero_smul]
  · simp

/-- The crossing coefficient of the mode `(μ, ε)`: `-x` for `ε = 0`, `y` for `ε = 1`. -/
def crossCoeff {M : Type*} (x y : M → R) (q : M ×ₗ Fin 2) : R :=
  if (ofLex q).2 = 0 then -x (ofLex q).1 else y (ofLex q).1

/-- The generator of the lower block of the crossing mode `(μ, ε)`: `ψ̄_{L μ}` for `ε = 0`,
`ψ_{L μ}` for `ε = 1`. -/
def crossLower {M ι : Type*} [DecidableEq ι] (L : M → ι) (q : M ×ₗ Fin 2) : ι ×ₗ Fin 2 → R :=
  Pi.single (toLex (L (ofLex q).1, if (ofLex q).2 = 0 then 1 else 0)) 1

/-- The generator of the upper block of the crossing mode `(μ, ε)`: `ψ_{U μ}` for `ε = 0`,
`ψ̄_{U μ}` for `ε = 1`. -/
def crossUpper {M ι : Type*} [DecidableEq ι] (U : M → ι) (q : M ×ₗ Fin 2) : ι ×ₗ Fin 2 → R :=
  Pi.single (toLex (U (ofLex q).1, if (ofLex q).2 = 0 then 0 else 1)) 1

/-- **The Gaussian form of a block-diagonal matrix with crossing entries** between consecutive
blocks (cyclically) is the exponent of the cycle of blocks: the block forms and the crossing
pairs of the modes `(μ, ε)`, `μ ∈ M c` a crossing mode of the cut `c` between the blocks `c` and
`c + 1` (the generator `L c μ` of the block `c` and `U c μ` of the block `c + 1`). -/
theorem map_sigmaPairMap_gaussianForm_cycle {M : Fin (N + 1) → Type*} [∀ c, Fintype (M c)]
    (Dj : (j : Fin (N + 1)) → Matrix (κ j) (κ j) R) (L : (c : Fin (N + 1)) → M c → κ c)
    (U : (c : Fin (N + 1)) → M c → κ (finRotate (N + 1) c)) (x y : (c : Fin (N + 1)) → M c → R) :
    map (sigmaPairMap R κ) (gaussianForm ((Matrix.of fun A B : Σₗ j, κ j ↦
        Matrix.blockDiagonal' Dj (ofLex A) (ofLex B)) +
      ∑ c, ∑ μ, (x c μ • Matrix.single (toLex (⟨c, L c μ⟩ : Σ j, κ j))
          (toLex (⟨finRotate (N + 1) c, U c μ⟩ : Σ j, κ j)) (1 : R) +
        y c μ • Matrix.single (toLex (⟨finRotate (N + 1) c, U c μ⟩ :
          Σ j, κ j)) (toLex (⟨c, L c μ⟩ : Σ j, κ j)) (1 : R)))) =
      ∑ j, map (sigmaEmb (G := fun i ↦ κ i ×ₗ Fin 2) j)
          (gaussianForm (Dj j) : ExteriorAlgebra R (κ j ×ₗ Fin 2 → R)) +
        ∑ c, ∑ q : M c ×ₗ Fin 2, crossCoeff (x c) (y c) q •
          (ι R (sigmaEmb (G := fun i ↦ κ i ×ₗ Fin 2) c (crossLower (R := R) (L c) q)) *
            ι R (sigmaEmb (G := fun i ↦ κ i ×ₗ Fin 2) (finRotate (N + 1) c)
              (crossUpper (R := R) (U c) q))) := by
  rw [gaussianForm_add, map_add, map_sigmaPairMap_gaussianForm_blockDiagonal']
  congr 1
  rw [gaussianForm_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [gaussianForm_sum, map_sum, ← Equiv.sum_comp toLex, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Fin.sum_univ_two, gaussianForm_add, gaussianForm_smul, gaussianForm_smul]
  erw [gaussianForm_single, gaussianForm_single]
  rw [map_add, map_smul, map_smul, map_neg, map_neg, map_mul, map_mul,
    map_apply_ι, map_apply_ι, map_apply_ι, map_apply_ι, sigmaPairMap_single_mk',
    sigmaPairMap_single_mk', sigmaPairMap_single_mk', sigmaPairMap_single_mk']
  simp only [crossCoeff, crossLower, crossUpper, ofLex_toLex, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide]
  rw [smul_neg, ← neg_smul]
  congr 1
  congr 1
  rw [neg_eq_iff_add_eq_zero]
  exact ι_add_mul_swap _ _

end ExteriorAlgebra
