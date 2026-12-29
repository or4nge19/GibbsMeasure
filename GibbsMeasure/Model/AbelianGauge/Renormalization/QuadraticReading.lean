/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LatticeCovariance
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffRestrict
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.FieldReplacement

/-!
# The reading of a density at a vector

The reading number `𝗓_k` is defined from the level-`k` density alone: minus the component of
degree `(1, 1)` of `log (𝓕_k(Ω_k; Ψ) / 𝓕_k(Ω_k; 0))`, evaluated at `(Ψ̄_u, Ψ_u)`
(QED3_supplement.tex l.4985–4994). Here the number is taken as a coefficient of the density
divided by its scalar part: the component of the quotient itself, not of its logarithm. The two
agree on every element of the even Grassmann algebra with a nonzero scalar part
(`quadraticReading_val_eq_neg_bilinearCoeff_seriesLog`, in `QuadraticReadingLog`); on
`c exp(-⟨ψ̄, D ψ⟩)` both give `⟨v, D v⟩` (`quadraticReading_smul_exp_gaussianForm`). This file
owns:

* `AbelianGauge.Extraction.constCoeff_exp_gaussianForm`,
  `AbelianGauge.Extraction.pairCoeff_gaussianForm`,
  `AbelianGauge.Extraction.pairCoeff_exp_gaussianForm`: the scalar part and the coefficients of
  `ψ̄_i ψ_j` of `exp(-⟨ψ̄, D ψ⟩)` are `1` and `-D i j`;
* `AbelianGauge.Extraction.bilinearCoeff`, `AbelianGauge.Extraction.quadraticReading`: the
  component of degree `(1, 1)` at two vectors, and the reading of a density at a vector
  (`AbelianGauge.Extraction.quadraticReading_of_constCoeff_eq_zero`: `0` without scalar part);
  `AbelianGauge.Extraction.quadraticReading_smul_exp_gaussianForm`: the reading of
  `c exp(-⟨ψ̄, D ψ⟩)` at `v` is `⟨v, D v⟩`.

## References

* QED3_supplement.tex: Proposition 6.3 (b) (l.4938–4949) and its proof, Step 2 (l.4985–4994).
-/

@[expose] public section

noncomputable section

open Matrix Finset ExteriorAlgebra

namespace AbelianGauge.Extraction

/-! ### The coefficients of the exponential of a quadratic form -/

section GaussianCoefficients

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **The scalar part of `exp(-⟨ψ̄, D ψ⟩)` is `1`.** -/
theorem constCoeff_exp_gaussianForm (D : Matrix κ κ ℂ) :
    constCoeff (IsNilpotent.exp (gaussianForm D)) = 1 := by
  rw [constCoeff_apply, repr_empty_eq_algebraMapInv,
    IsNilpotent.map_exp (isNilpotent_gaussianForm D) algebraMapInv]
  simp [gaussianForm, algebraMapInv]

/-- **The coefficient of `ψ̄_i ψ_j` in the quadratic form `-⟨ψ̄, D ψ⟩` is `-D i j`.** -/
theorem pairCoeff_gaussianForm (D : Matrix κ κ ℂ) (i j : κ) :
    pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) (gaussianForm D) = -D i j := by
  have hpq : (toLex (i, (1 : Fin 2)) : κ ×ₗ Fin 2) ≠ toLex (j, (0 : Fin 2)) := by simp
  have key : ∀ i' j' : κ, pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2)))
      (ι ℂ (Pi.single (toLex (i', (1 : Fin 2))) 1 : κ ×ₗ Fin 2 → ℂ) *
        ι ℂ (Pi.single (toLex (j', (0 : Fin 2))) 1 : κ ×ₗ Fin 2 → ℂ)) =
      if i' = i ∧ j' = j then 1 else 0 := fun i' j' ↦ by
    refine (pairCoeff_gen_mul_gen hpq (toLex (i', (1 : Fin 2)))
      (toLex (j', (0 : Fin 2)))).trans ?_
    simp
  simp only [gaussianForm, map_neg, map_sum, map_smul, smul_eq_mul, key]
  rw [neg_inj, Fintype.sum_eq_single i fun i' hi ↦ Finset.sum_eq_zero fun j' _ ↦ by simp [hi]]
  rw [Fintype.sum_eq_single j fun j' hj ↦ by simp [hj]]
  simp

/-- **The coefficient of `ψ̄_i ψ_j` in `exp(-⟨ψ̄, D ψ⟩)` is `-D i j`**: the powers of the
quadratic form other than the first have no component of degree two. -/
theorem pairCoeff_exp_gaussianForm (D : Matrix κ κ ℂ) (i j : κ) :
    pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2)))
      (IsNilpotent.exp (gaussianForm D)) = -D i j := by
  have hpq : (toLex (i, (1 : Fin 2)) : κ ×ₗ Fin 2) ≠ toLex (j, (0 : Fin 2)) := by simp
  obtain ⟨k, hk⟩ := isNilpotent_gaussianForm D
  have hk2 : gaussianForm D ^ (k + 2) = 0 := by rw [pow_add, hk, zero_mul]
  rw [IsNilpotent.exp_eq_sum hk2, map_sum, Finset.sum_eq_single 1]
  · rw [map_rat_smul, pow_one, pairCoeff_gaussianForm, Nat.factorial_one, Nat.cast_one, inv_one,
      one_smul]
  · intro n _ hn
    rw [map_rat_smul, pairCoeff_apply, basis_repr_eq_zero_of_mem_exteriorPower
      (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (SetLike.pow_mem_graded n (gaussianForm_mem_exteriorPower D)),
      mul_zero, smul_zero]
    rw [Finset.card_pair hpq, smul_eq_mul]
    omega
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- **The component of degree `(1, 1)` at two vectors** (QED3_supplement.tex l.4985–4994, "the
component of degree `(1, 1)` … evaluated at `(Ψ̄_u, Ψ_u)`"): the linear functional
`x ↦ ∑_{i j} v'_i v_j x_{ψ̄_i ψ_j}` of a Grassmann element, `x_{ψ̄_i ψ_j}` its coefficient of
`ψ̄_i ψ_j`. -/
def bilinearCoeff (v' v : κ → ℂ) : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i, ∑ j, (v' i * v j) • pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2)))

/-- **The component of degree `(1, 1)` of `exp(-⟨ψ̄, D ψ⟩)` at `(v', v)` is `-⟨v', D v⟩`.** -/
theorem bilinearCoeff_exp_gaussianForm (v' v : κ → ℂ) (D : Matrix κ κ ℂ) :
    bilinearCoeff v' v (IsNilpotent.exp (gaussianForm D)) = -(v' ⬝ᵥ (D *ᵥ v)) := by
  simp only [bilinearCoeff, LinearMap.sum_apply, LinearMap.smul_apply,
    pairCoeff_exp_gaussianForm, smul_eq_mul, dotProduct, mulVec, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **The reading of a density at a vector** (QED3_supplement.tex l.4985–4994, the number `𝗓_k`
as a functional of the level-`k` density): minus the component of degree `(1, 1)` of `x` at
`(v̄, v)`, divided by the scalar part of `x`. The source takes the component of
`log (x / x_∅)`; this is the component of `x / x_∅`. The two are equal for every `x` of the even
Grassmann algebra with a nonzero scalar part, the logarithm being the logarithmic series
`NormedSpace.seriesLog`, a finite sum at `x / x_∅`
(`quadraticReading_val_eq_neg_bilinearCoeff_seriesLog`, in `QuadraticReadingLog`). The reading
does not change under a nonzero scalar factor (`quadraticReading_smul`); on `exp x`, with the
analytic exponential and any even `x`, it is minus the component of `x`
(`quadraticReading_val_exp`). It is `0` where the scalar part vanishes
(`quadraticReading_of_constCoeff_eq_zero`). -/
def quadraticReading (v : κ → ℂ) (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) : ℂ :=
  -(bilinearCoeff (star v) v x) / constCoeff x

/-- **The reading of a density without scalar part is `0`** (the value of the division by
zero). -/
theorem quadraticReading_of_constCoeff_eq_zero (v : κ → ℂ)
    {x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)} (h : constCoeff x = 0) :
    quadraticReading v x = 0 := by
  rw [quadraticReading, h, div_zero]

/-- **The reading of `c exp(-⟨ψ̄, D ψ⟩)` at `v` is `⟨v, D v⟩`**, for `c ≠ 0`. -/
theorem quadraticReading_smul_exp_gaussianForm (v : κ → ℂ) {c : ℂ} (hc : c ≠ 0)
    (D : Matrix κ κ ℂ) :
    quadraticReading v (c • IsNilpotent.exp (gaussianForm D)) = star v ⬝ᵥ (D *ᵥ v) := by
  rw [quadraticReading, map_smul, map_smul, bilinearCoeff_exp_gaussianForm,
    constCoeff_exp_gaussianForm, smul_eq_mul, smul_eq_mul, mul_one, mul_neg, neg_neg,
    mul_div_cancel_left₀ _ hc]

end GaussianCoefficients

end AbelianGauge.Extraction

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.Extraction.quadraticReading_smul_exp_gaussianForm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.quadraticReading_smul_exp_gaussianForm
