/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.QuadraticReadingExp
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEvenExp
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockDensity

/-!
# The reading of every even element is the reading of its logarithm

The reading number is minus the component of degree `(1, 1)` of the logarithm of the normalised
density, evaluated at `(Ψ̄_u, Ψ_u)` (QED3_supplement.tex l.4990–4994). `quadraticReading` is minus
that component of the normalised density itself. The two agree on every element of the even
Grassmann algebra with a nonzero scalar part: the normalised element is `1 + n` with `n` even
without scalar part, hence nilpotent, its logarithm is the finite sum `n - n²/2 + ⋯`, and the
powers `n^r`, `r ≥ 2`, start in degree four. This file owns:

* `AbelianGauge.Extraction.quadraticReading_smul`: the reading does not change under a nonzero
  scalar factor;
* `AbelianGauge.Extraction.bilinearCoeff_algebraMap`,
  `AbelianGauge.Extraction.bilinearCoeff_gaussianForm`: the component of degree `(1, 1)` of a
  scalar is `0`, that of `-⟨ψ̄, D ψ⟩` at `(v', v)` is `-⟨v', D v⟩`;
* `AbelianGauge.Extraction.quadraticReading_val_exp`: for EVERY element `x` of the even Grassmann
  algebra, with the analytic exponential, the reading of `exp x` is minus the component of `x`;
* `AbelianGauge.Extraction.bilinearCoeff_val_seriesLog`,
  `AbelianGauge.Extraction.quadraticReading_val_eq_neg_bilinearCoeff_seriesLog`: for every `x` of
  the even Grassmann algebra with a nonzero scalar part `x_∅`, the reading of `x` is minus the
  component of degree `(1, 1)` of `log (x / x_∅)` (`NormedSpace.seriesLog`; no norm condition);
* `AbelianGauge.Extraction.quadraticReading_val_gaussianDensity`: the reading of a Gaussian density
  `(det D₀)⁻¹ e^c exp(-⟨ψ̄, A ψ⟩ + V)` with an even interaction `V` at `v` is `⟨v, A v⟩` minus
  the component of `V`.

Not proved here: `exp (log a) = a` for the logarithmic series off the ball `‖a - 1‖ < 1` (it is
`NormedSpace.exp_seriesLog` on the ball).

## References

* QED3_supplement.tex: Proposition 6.3 (b), proof, Step 2 (l.4985–4994).
-/

@[expose] public section

noncomputable section

open Matrix Finset Module ExteriorAlgebra

namespace AbelianGauge.Extraction

section Reading

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **The reading does not change under a nonzero scalar factor.** -/
theorem quadraticReading_smul (v : κ → ℂ) {c : ℂ} (hc : c ≠ 0)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    quadraticReading v (c • x) = quadraticReading v x := by
  rw [quadraticReading, quadraticReading, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← mul_neg, mul_div_mul_left _ _ hc]

/-- **The component of degree `(1, 1)` of a scalar is `0`.** -/
theorem bilinearCoeff_algebraMap (v' v : κ → ℂ) (c : ℂ) :
    bilinearCoeff v' v (algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul]
  simp only [bilinearCoeff, LinearMap.sum_apply, LinearMap.smul_apply, pairCoeff_one, smul_zero,
    Finset.sum_const_zero]

/-- **The component of degree `(1, 1)` of `-⟨ψ̄, D ψ⟩` at `(v', v)` is `-⟨v', D v⟩`.** -/
theorem bilinearCoeff_gaussianForm (v' v : κ → ℂ) (D : Matrix κ κ ℂ) :
    bilinearCoeff v' v (gaussianForm D) = -(v' ⬝ᵥ (D *ᵥ v)) := by
  simp only [bilinearCoeff, LinearMap.sum_apply, LinearMap.smul_apply, pairCoeff_gaussianForm,
    smul_eq_mul, dotProduct, mulVec, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **The reading of an exponential of the even Grassmann algebra** (the analytic exponential of
the carrier's densities): for every element `x` of the weighted even algebra, whatever its scalar
part, the reading of `exp x` at `v` is minus the component of degree `(1, 1)` of `x` at
`(v̄, v)`. -/
theorem quadraticReading_val_exp (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)] (v : κ → ℂ)
    (x : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    quadraticReading v (WeightedEven.val _ w (NormedSpace.exp x)) =
      -(bilinearCoeff (star v) v (WeightedEven.val _ w x)) := by
  have hy : WeightedEven.val _ w x - algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
      (algebraMapInv (WeightedEven.val _ w x)) ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)) :=
    sub_mem (WeightedEven.val_mem_even _ w x) (Subalgebra.algebraMap_mem _ _)
  have h0 : constCoeff (WeightedEven.val _ w x -
      algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
        (algebraMapInv (WeightedEven.val _ w x))) = 0 := by
    rw [constCoeff_apply, repr_empty_eq_algebraMapInv, map_sub,
      algebraMap_leftInverse (κ ×ₗ Fin 2 → ℂ) (algebraMapInv (WeightedEven.val _ w x)), sub_self]
  rw [WeightedEven.val_exp_eq_exp_smul_exp,
    quadraticReading_smul_exp_of_mem_even v (Complex.exp_ne_zero _) hy h0, map_sub,
    bilinearCoeff_algebraMap, sub_zero]

/-- **The component of degree `(1, 1)` of the logarithm of the normalised element**
(QED3_supplement.tex l.4990–4994, "the component of degree `(1, 1)` of
`log (𝓕_k(Ω_k; Ψ) / 𝓕_k(Ω_k; 0))`"): for every element `x` of the even Grassmann algebra with a
nonzero scalar part `x_∅`, the component of `log (x / x_∅)` - the logarithmic series
`NormedSpace.seriesLog`, a finite sum at this element - is the component of `x` divided by
`x_∅`. No norm condition. -/
theorem bilinearCoeff_val_seriesLog (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)] (v' v : κ → ℂ)
    {x : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w}
    (hx : constCoeff (WeightedEven.val _ w x) ≠ 0) :
    bilinearCoeff v' v (WeightedEven.val _ w
        (NormedSpace.seriesLog ℂ ((constCoeff (WeightedEven.val _ w x))⁻¹ • x))) =
      (constCoeff (WeightedEven.val _ w x))⁻¹ * bilinearCoeff v' v (WeightedEven.val _ w x) := by
  have ha : algebraMapInv
      (WeightedEven.val _ w ((constCoeff (WeightedEven.val _ w x))⁻¹ • x)) = 1 := by
    rw [map_smul, map_smul, smul_eq_mul,
      ← repr_empty_eq_algebraMapInv (Pi.basisFun ℂ (κ ×ₗ Fin 2)), ← constCoeff_apply,
      inv_mul_cancel₀ hx]
  have hp : ∀ i j : κ, pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2)))
      (WeightedEven.val _ w
        (NormedSpace.seriesLog ℂ ((constCoeff (WeightedEven.val _ w x))⁻¹ • x))) =
      (constCoeff (WeightedEven.val _ w x))⁻¹ *
        pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2)))
          (WeightedEven.val _ w x) := fun i j ↦ by
    have hpq : (toLex (i, (1 : Fin 2)) : κ ×ₗ Fin 2) ≠ toLex (j, (0 : Fin 2)) := by simp
    have hS : ({toLex (i, (1 : Fin 2)), toLex (j, (0 : Fin 2))} : Finset (κ ×ₗ Fin 2)).card <
        4 := by
      rw [Finset.card_pair hpq]
      norm_num
    rw [pairCoeff_apply, pairCoeff_apply,
      WeightedEven.repr_val_seriesLog _ w ha (Finset.insert_nonempty _ _) hS, map_smul, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
    ring
  simp only [bilinearCoeff, LinearMap.sum_apply, LinearMap.smul_apply, hp, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **The reading of an even element is minus the component of degree `(1, 1)` of the logarithm
of the normalised element** (QED3_supplement.tex l.4990–4994, the definition of `𝗓_k`): for every
element `x` of the even Grassmann algebra with a nonzero scalar part `x_∅`, the reading of `x` at
`v` is minus the component of degree `(1, 1)` of `log (x / x_∅)` at `(v̄, v)`. -/
theorem quadraticReading_val_eq_neg_bilinearCoeff_seriesLog (w : κ ×ₗ Fin 2 → ℝ)
    [Fact (∀ q, 0 < w q)] (v : κ → ℂ) {x : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w}
    (hx : constCoeff (WeightedEven.val _ w x) ≠ 0) :
    quadraticReading v (WeightedEven.val _ w x) =
      -(bilinearCoeff (star v) v (WeightedEven.val _ w
        (NormedSpace.seriesLog ℂ ((constCoeff (WeightedEven.val _ w x))⁻¹ • x)))) := by
  rw [bilinearCoeff_val_seriesLog w (star v) v hx, quadraticReading, neg_div, div_eq_inv_mul]

/-- **The reading of a Gaussian density with an interaction**: for `det D₀ ≠ 0`, the reading at
`v` of `(det D₀)⁻¹ e^c exp(-⟨ψ̄, A ψ⟩ + V)`, `V` any element of the even Grassmann algebra (its
scalar part included), is `⟨v, A v⟩` minus the component of degree `(1, 1)` of `V` at
`(v̄, v)`. -/
theorem quadraticReading_val_gaussianDensity [DecidableEq κ] (w : κ ×ₗ Fin 2 → ℝ)
    [Fact (∀ q, 0 < w q)] (v : κ → ℂ) {D₀ : Matrix κ κ ℂ} (hD₀ : D₀.det ≠ 0) (A : Matrix κ κ ℂ)
    (c : ℂ) (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    quadraticReading v (WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c V)) =
      star v ⬝ᵥ (A *ᵥ v) - bilinearCoeff (star v) v (WeightedEven.val _ w V) := by
  rw [WeightedEven.gaussianDensity, map_smul,
    quadraticReading_smul v (mul_ne_zero (inv_ne_zero hD₀) (Complex.exp_ne_zero c)),
    quadraticReading_val_exp, map_add, map_add, WeightedEven.val_gaussianFormEven,
    bilinearCoeff_gaussianForm, neg_add, neg_neg, sub_eq_add_neg]

end Reading

end AbelianGauge.Extraction

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.Extraction.quadraticReading_val_exp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.quadraticReading_val_exp

/-- info:
'AbelianGauge.Extraction.quadraticReading_val_eq_neg_bilinearCoeff_seriesLog'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.quadraticReading_val_eq_neg_bilinearCoeff_seriesLog

/-- info:
'AbelianGauge.Extraction.quadraticReading_val_gaussianDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.quadraticReading_val_gaussianDensity
