/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.QuadraticReading
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.EvenNilpotent

/-!
# The reading of the exponential of an even element

The reading number is minus the component of degree `(1, 1)` of the logarithm of the normalised
density (QED3_supplement.tex l.4985–4994). For a Grassmann element `y` without components of
degree at most one - every even element without scalar part - the powers `y^n`, `n ≥ 2`, have no
component of degree at most two, so `exp y` and `1 + y` agree in those degrees: the reading of
`c exp y` is minus the component of degree `(1, 1)` of `y`. The powers and the parity of the
coefficients are host statements over a commutative ring
(`ExteriorAlgebra.repr_pow_eq_zero_of_card_lt`,
`ExteriorAlgebra.repr_eq_zero_of_mem_even_of_odd_card`, in
`GibbsMeasure/Mathlib/LinearAlgebra/ExteriorAlgebra/EvenNilpotent.lean`), and an element without
scalar part is nilpotent (`ExteriorAlgebra.isNilpotent_of_algebraMapInv_eq_zero`). This file
owns:

* `AbelianGauge.Extraction.constCoeff_exp_of_repr_eq_zero`,
  `AbelianGauge.Extraction.pairCoeff_exp_of_repr_eq_zero`,
  `AbelianGauge.Extraction.bilinearCoeff_exp_of_repr_eq_zero`: the scalar part of `exp y` is
  `1` and its coefficients of degree two are those of `y`;
* `AbelianGauge.Extraction.quadraticReading_smul_exp_of_repr_eq_zero`,
  `AbelianGauge.Extraction.quadraticReading_smul_exp_of_mem_even`: the reading of `c exp y`,
  `c ≠ 0`, is minus the component of degree `(1, 1)` of `y`, for every even `y` without scalar
  part.

The statement for every even element with a nonzero scalar part, through the logarithmic series,
is `quadraticReading_val_eq_neg_bilinearCoeff_seriesLog` (in `QuadraticReadingLog`).

## References

* QED3_supplement.tex: Proposition 6.3 (b), proof, Step 2 (l.4985–4994).
-/

@[expose] public section

noncomputable section

open Matrix Finset Module ExteriorAlgebra

namespace AbelianGauge.Extraction

/-! ### The coefficients of degree at most two of an exponential -/

section ExpCoefficients

variable {G : Type*} [Finite G] [LinearOrder G]

/-- **The scalar part of `exp y` is `1`** for `y` without coefficients of degree at most
one. -/
theorem constCoeff_exp_of_repr_eq_zero {y : ExteriorAlgebra ℂ (G → ℂ)}
    (hy : ∀ S : Finset G, S.card ≤ 1 → (Pi.basisFun ℂ G).ExteriorAlgebra.repr y S = 0) :
    constCoeff (IsNilpotent.exp y) = 1 := by
  rw [constCoeff_apply, repr_empty_eq_algebraMapInv,
    IsNilpotent.map_exp (isNilpotent_of_algebraMapInv_eq_zero
      ((repr_empty_eq_algebraMapInv (Pi.basisFun ℂ G) y).symm.trans (hy ∅ (by simp))))
      algebraMapInv,
    ← repr_empty_eq_algebraMapInv (Pi.basisFun ℂ G), hy ∅ (by simp), IsNilpotent.exp_zero]

/-- **The coefficients of degree two of `exp y` are those of `y`** for `y` without coefficients
of degree at most one: the powers `y^n`, `n ≥ 2`, start in degree four. -/
theorem pairCoeff_exp_of_repr_eq_zero {p q : G} (hpq : p ≠ q) {y : ExteriorAlgebra ℂ (G → ℂ)}
    (hy : ∀ S : Finset G, S.card ≤ 1 → (Pi.basisFun ℂ G).ExteriorAlgebra.repr y S = 0) :
    pairCoeff p q (IsNilpotent.exp y) = pairCoeff p q y := by
  obtain ⟨k, hk⟩ := isNilpotent_of_algebraMapInv_eq_zero
    ((repr_empty_eq_algebraMapInv (Pi.basisFun ℂ G) y).symm.trans (hy ∅ (by simp)))
  have hk2 : y ^ (k + 2) = 0 := by rw [pow_add, hk, zero_mul]
  rw [IsNilpotent.exp_eq_sum hk2, map_sum, Finset.sum_eq_single 1]
  · rw [map_rat_smul, pow_one, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  · intro n _ hn
    have h0 : pairCoeff p q (y ^ n) = 0 := by
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · obtain rfl : n = 0 := by omega
        rw [pow_zero, pairCoeff_one]
      · rw [pairCoeff_apply, repr_pow_eq_zero_of_card_lt (Pi.basisFun ℂ G) hy n {p, q}
          (by rw [Finset.card_pair hpq]; omega), mul_zero]
    rw [map_rat_smul, h0, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

end ExpCoefficients

/-! ### The reading of `c exp y` -/

section Reading

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **The component of degree `(1, 1)` of `exp y` is that of `y`** for `y` without coefficients
of degree at most one. -/
theorem bilinearCoeff_exp_of_repr_eq_zero (v' v : κ → ℂ)
    {y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hy : ∀ S : Finset (κ ×ₗ Fin 2), S.card ≤ 1 →
      (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr y S = 0) :
    bilinearCoeff v' v (IsNilpotent.exp y) = bilinearCoeff v' v y := by
  have h : ∀ i j : κ, pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2)))
      (IsNilpotent.exp y) = pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) y :=
    fun i j ↦ pairCoeff_exp_of_repr_eq_zero (by simp) hy
  simp only [bilinearCoeff, LinearMap.sum_apply, LinearMap.smul_apply, h]

/-- **The reading of `c exp y`** (QED3_supplement.tex l.4985–4994: the component of degree
`(1, 1)` of the logarithm of the normalised density): for `c ≠ 0` and `y` without coefficients
of degree at most one, the reading of `c exp y` at `v` is minus the component of degree `(1, 1)`
of `y` at `(v̄, v)`. -/
theorem quadraticReading_smul_exp_of_repr_eq_zero (v : κ → ℂ) {c : ℂ} (hc : c ≠ 0)
    {y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hy : ∀ S : Finset (κ ×ₗ Fin 2), S.card ≤ 1 →
      (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr y S = 0) :
    quadraticReading v (c • IsNilpotent.exp y) = -(bilinearCoeff (star v) v y) := by
  rw [quadraticReading, map_smul, map_smul, bilinearCoeff_exp_of_repr_eq_zero _ _ hy,
    constCoeff_exp_of_repr_eq_zero hy, smul_eq_mul, smul_eq_mul, mul_one, neg_div,
    mul_div_cancel_left₀ _ hc]

/-- **The reading of `c exp y` for an even `y` without scalar part** (QED3_supplement.tex
l.4985–4994): for `c ≠ 0` and every even `y` whose scalar part vanishes, the reading of
`c exp y` at `v` is minus the component of degree `(1, 1)` of `y` at `(v̄, v)`: the reading of
the element is the reading of its logarithm `log c + y`. -/
theorem quadraticReading_smul_exp_of_mem_even (v : κ → ℂ) {c : ℂ} (hc : c ≠ 0)
    {y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hy : y ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)))
    (h0 : constCoeff y = 0) :
    quadraticReading v (c • IsNilpotent.exp y) = -(bilinearCoeff (star v) v y) := by
  refine quadraticReading_smul_exp_of_repr_eq_zero v hc fun S hS ↦ ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS with h | h
  · rw [Finset.card_eq_zero] at h
    subst h
    exact (constCoeff_apply y).symm.trans h0
  · exact repr_eq_zero_of_mem_even_of_odd_card (Pi.basisFun ℂ (κ ×ₗ Fin 2)) hy
      (by rw [h]; exact odd_one)

end Reading

end AbelianGauge.Extraction

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.Extraction.quadraticReading_smul_exp_of_mem_even'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.quadraticReading_smul_exp_of_mem_even
