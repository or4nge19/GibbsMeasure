/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.EvenNilpotent
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianScalarPart
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLogNilpotent

/-!
# The exponential and the logarithm of the even Grassmann algebra in the exterior algebra

The even part of a finite Grassmann algebra is a commutative Banach algebra (`WeightedEven`); an
element of it minus its scalar part is nilpotent. Hence its analytic exponential is the exponential
of the scalar part times the finite exponential of the rest, and the logarithmic series at an
element with scalar part `1` is a finite sum whose coefficients of low degree are those of the
element. This file owns:

* `ExteriorAlgebra.WeightedEven.val_mem_even`,
  `ExteriorAlgebra.WeightedEven.isNilpotent_val_sub_algebraMap`: the elements are even, and an
  element minus its scalar part is nilpotent;
* `ExteriorAlgebra.WeightedEven.val_exp_eq_exp_smul_exp`: for EVERY `x`,
  `exp x = e^{ε x} • exp_fin (x - ε x)`, with `NormedSpace.exp` on the left and `IsNilpotent.exp`
  on the right (`ε` the scalar part): the link of the two exponentials, of which
  `WeightedEven.val_exp_of_isNilpotent` is the case of a nilpotent `x`;
* `ExteriorAlgebra.WeightedEven.repr_val_seriesLog`: for `a` with scalar part `1`, the coefficients
  of `log a` (`NormedSpace.seriesLog`, a finite sum here, with no norm condition) on the nonempty
  sets of fewer than four generators are those of `a`.
-/

@[expose] public section

open Module Finset

namespace ExteriorAlgebra.WeightedEven

variable {M I : Type*} [AddCommGroup M] [Module ℂ M]

/-- **The elements of the weighted even algebra are even.** -/
theorem val_mem_even (b : Basis I ℂ M) (w : I → ℝ) (x : WeightedEven b w) :
    val b w x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ M) :=
  Subtype.property (p := fun y ↦ y ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ M)) x

/-- **An element of the weighted even algebra minus its scalar part is nilpotent.** -/
theorem isNilpotent_val_sub_algebraMap [Finite I] [LinearOrder I] (b : Basis I ℂ M) (w : I → ℝ)
    (x : WeightedEven b w) :
    IsNilpotent (val b w x - algebraMap ℂ (ExteriorAlgebra ℂ M) (algebraMapInv (val b w x))) := by
  refine ⟨_, pow_card_add_one_eq_zero_of_algebraMapInv_eq_zero b b.span_eq ?_⟩
  rw [map_sub, algebraMap_leftInverse M (algebraMapInv (val b w x)), sub_self]

/-- **The analytic exponential of the even Grassmann algebra in the exterior algebra**: for every
element `x` of the weighted even algebra, with the scalar part `ε x`,
`exp x = e^{ε x} • exp_fin (x - ε x)`: the exponential of the scalar part times the finite
exponential of the nilpotent rest. (The even part is commutative, so a scalar summand of an
exponent leaves the exponential as a factor.) -/
theorem val_exp_eq_exp_smul_exp [Module ℚ M] [IsScalarTower ℚ ℂ M] [Fintype I] [LinearOrder I]
    (b : Basis I ℂ M) (w : I → ℝ) [Fact (∀ i, 0 < w i)] (x : WeightedEven b w) :
    val b w (NormedSpace.exp x) = Complex.exp (algebraMapInv (val b w x)) •
      IsNilpotent.exp
        (val b w x - algebraMap ℂ (ExteriorAlgebra ℂ M) (algebraMapInv (val b w x))) := by
  have hval : val b w (x - algebraMap ℂ (WeightedEven b w) (algebraMapInv (val b w x))) =
      val b w x - algebraMap ℂ (ExteriorAlgebra ℂ M) (algebraMapInv (val b w x)) := by
    rw [map_sub, AlgHom.commutes]
  have hnil : IsNilpotent
      (val b w (x - algebraMap ℂ (WeightedEven b w) (algebraMapInv (val b w x)))) := by
    rw [hval]
    exact isNilpotent_val_sub_algebraMap b w x
  have hsplit : NormedSpace.exp x = Complex.exp (algebraMapInv (val b w x)) •
      NormedSpace.exp (x - algebraMap ℂ (WeightedEven b w) (algebraMapInv (val b w x))) := by
    have h : NormedSpace.exp (algebraMap ℂ (WeightedEven b w) (algebraMapInv (val b w x)) +
        (x - algebraMap ℂ (WeightedEven b w) (algebraMapInv (val b w x)))) =
        NormedSpace.exp (algebraMap ℂ (WeightedEven b w) (algebraMapInv (val b w x))) *
          NormedSpace.exp (x - algebraMap ℂ (WeightedEven b w) (algebraMapInv (val b w x))) := by
      let _ : NormedAlgebra ℚ (WeightedEven b w) := NormedAlgebra.restrictScalars ℚ ℂ _
      exact NormedSpace.exp_add
    rw [add_sub_cancel] at h
    rw [h, ← NormedSpace.algebraMap_exp_comm, ← Algebra.smul_def, Complex.exp_eq_exp_ℂ]
  rw [hsplit, map_smul, val_exp_of_isNilpotent b w hnil, hval]

/-- **The coefficients of low degree of the logarithm**: for an element `a` of the weighted even
algebra with scalar part `1`, `a - 1` is nilpotent, the logarithmic series `seriesLog ℂ a` is a
finite sum (no norm condition), and its coefficients on the nonempty sets of fewer than four
generators are those of `a`: the terms `(a - 1)^r`, `r ≥ 2`, start in degree four. -/
theorem repr_val_seriesLog [Fintype I] [LinearOrder I] (b : Basis I ℂ M) (w : I → ℝ)
    [Fact (∀ i, 0 < w i)] {a : WeightedEven b w} (ha : algebraMapInv (val b w a) = 1)
    {S : Finset I} (hS0 : S.Nonempty) (hS : S.card < 4) :
    b.ExteriorAlgebra.repr (val b w (NormedSpace.seriesLog ℂ a)) S =
      b.ExteriorAlgebra.repr (val b w a) S := by
  have hval : val b w (a - 1) = val b w a - 1 := by rw [map_sub, map_one]
  have hy : ∀ T : Finset I, T.card ≤ 1 → b.ExteriorAlgebra.repr (val b w (a - 1)) T = 0 :=
    fun T hT ↦ repr_eq_zero_of_mem_even_of_card_le_one b (val_mem_even b w (a - 1))
      (by rw [hval, map_sub, ha, map_one, sub_self]) hT
  obtain ⟨K, hK⟩ : IsNilpotent (val b w (a - 1)) :=
    ⟨_, pow_card_add_one_eq_zero_of_algebraMapInv_eq_zero b b.span_eq
      (by rw [hval, map_sub, ha, map_one, sub_self])⟩
  have hK2 : (a - 1) ^ (K + 2) = 0 := by
    apply val_injective b w
    rw [map_pow, map_zero, pow_add, hK, zero_mul]
  have hone : b.ExteriorAlgebra.repr (1 : ExteriorAlgebra ℂ M) S = 0 := by
    rw [← basis_empty b, Basis.repr_self, Finsupp.single_eq_of_ne hS0.ne_empty]
  rw [NormedSpace.seriesLog_eq_sum_of_pow_eq_zero ℂ hK2]
  simp only [map_sum, map_smul, map_pow, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single 1]
  · rw [pow_one, hval, map_sub, Finsupp.sub_apply, hone, sub_zero]
    norm_num
  · intro r _ hr
    rcases Nat.lt_or_ge r 2 with h2 | h2
    · obtain rfl : r = 0 := by omega
      simp
    · rw [repr_pow_eq_zero_of_card_lt b hy r S (by omega), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

end ExteriorAlgebra.WeightedEven

/-! ### Axiom guards -/

/-- info:
'ExteriorAlgebra.WeightedEven.val_exp_eq_exp_smul_exp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.WeightedEven.val_exp_eq_exp_smul_exp

/-- info:
'ExteriorAlgebra.WeightedEven.repr_val_seriesLog'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.WeightedEven.repr_val_seriesLog
