/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.QuadraticReadingBound

/-!
# The entries of the quadratic part of an interaction and its parts of a fixed degree

QED3_supplement.tex, Theorem 5.16, proof, Steps 8 and 9 (l.4582–4604): with
`𝒜_2 = ⟨Ψ̄, K_E Ψ⟩` the part of degree `(1, 1)` of the interaction, "the moduli of the entries
of `K_E` have a sum not larger than `ℓ_⋆³ δ_⋆`, and `|𝒜_4|_1 ≤ ℓ_⋆³ δ_2`", both read from the
weighted norm `|·|_{aw₂}` of the interaction. This file owns the norm-theoretic half at every
element of the Grassmann algebra and every constant weight `a ≥ 0`, and the entries of the
quadratic part of a Gaussian density:

* `ExteriorAlgebra.sum_norm_repr_mul_prod_le_weightedCoeffNorm`,
  `ExteriorAlgebra.pow_mul_sum_norm_repr_card_eq_le_weightedCoeffNorm`: the coefficients over
  any family of monomials, and those of a fixed degree `n` at a constant weight `a`
  (`aⁿ ∑_{|S| = n} |x_S| ≤ ‖x‖_a`; `n = 4` is the bound of `|𝒜_4|_1`);
* `AbelianGauge.Extraction.sq_mul_sum_norm_pairCoeff_le`: `a² ∑_{i j} |x_{ψ̄_i ψ_j}| ≤ ‖x‖_a`
  (the sum of the moduli of the entries of `K_E`);
* `AbelianGauge.Extraction.constCoeff_val_exp`, `AbelianGauge.Extraction.pairCoeff_val_exp`:
  the scalar part and the coefficients of `ψ̄_i ψ_j` of the exponential of an element of the
  even algebra;
* `AbelianGauge.Extraction.pairCoeff_val_gaussianDensity`: the coefficient of `ψ̄_i ψ_j` of
  `(det D₀)⁻¹ e^c exp(-⟨Ψ̄, A Ψ⟩ + V)` is its scalar part times `V_{ψ̄_i ψ_j} - A i j`, with no
  hypothesis on `D₀`.

Not proved here: the coefficients of degree four of a Gaussian mixture (Step 8, l.4593–4594).

## References

* QED3_supplement.tex: Theorem 5.16, proof, Steps 8 and 9 (l.4582–4609).
-/

@[expose] public section

noncomputable section

open Matrix Finset Module ExteriorAlgebra

namespace ExteriorAlgebra

section Degree

variable {R M I : Type*} [SeminormedCommRing R] [AddCommGroup M] [Module R M]
  [Fintype I] [LinearOrder I] {b : Basis I R M}

/-- **The weighted coefficient norm bounds the weighted sum over any family of monomials**:
for `w ≥ 0`, `∑_{S ∈ 𝒯} |x_S| ∏_{i ∈ S} w_i ≤ ‖x‖_w`. -/
theorem sum_norm_repr_mul_prod_le_weightedCoeffNorm {w : I → ℝ} (hw : 0 ≤ w)
    (𝒯 : Finset (Finset I)) (x : ExteriorAlgebra R M) :
    ∑ S ∈ 𝒯, ‖b.ExteriorAlgebra.repr x S‖ * ∏ i ∈ S, w i ≤ weightedCoeffNorm b w x :=
  Finset.sum_le_univ_sum_of_nonneg fun _ ↦
    mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ ↦ hw i)

/-- **The coefficients of degree `n` at a constant weight**: for `a ≥ 0`,
`aⁿ ∑_{|S| = n} |x_S| ≤ ‖x‖_a`. -/
theorem pow_mul_sum_norm_repr_card_eq_le_weightedCoeffNorm {a : ℝ} (ha : 0 ≤ a) (n : ℕ)
    (x : ExteriorAlgebra R M) :
    a ^ n * ∑ S : Finset I with S.card = n, ‖b.ExteriorAlgebra.repr x S‖ ≤
      weightedCoeffNorm b (fun _ ↦ a) x := by
  refine le_of_eq_of_le ?_ (sum_norm_repr_mul_prod_le_weightedCoeffNorm (b := b)
    (w := fun _ ↦ a) (fun _ ↦ ha) (univ.filter fun S : Finset I ↦ S.card = n) x)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.prod_const, (Finset.mem_filter.1 hS).2, mul_comm]

end Degree

end ExteriorAlgebra

namespace AbelianGauge.Extraction

section Entries

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **The coefficient of `ψ̄_i ψ_j` of a scalar is `0`.** -/
theorem pairCoeff_algebraMap {G : Type*} [Finite G] [LinearOrder G] (p q : G) (c : ℂ) :
    pairCoeff p q (algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ)) c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, pairCoeff_one, smul_zero]

/-- **The sum of the moduli of the coefficients of `ψ̄_i ψ_j` is bounded by the weighted
coefficient norm** (QED3_supplement.tex l.4601, "the moduli of the entries of `K_E` have a sum
not larger than `ℓ_⋆³ δ_⋆`", before the constants): for a constant weight `a ≥ 0`,
`a² ∑_{i j} |x_{ψ̄_i ψ_j}| ≤ ‖x‖_a`; the monomials `ψ̄_i ψ_j` are distinct and each carries the
weight `a²`. -/
theorem sq_mul_sum_norm_pairCoeff_le {a : ℝ} (ha : 0 ≤ a)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    a ^ 2 * ∑ i : κ, ∑ j : κ,
        ‖pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) x‖ ≤
      weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (fun _ ↦ a) x := by
  classical
  have hpq : ∀ t : κ × κ, toLex (t.1, (1 : Fin 2)) ≠ toLex (t.2, (0 : Fin 2)) := fun t h ↦ by
    simp at h
  have hinj : Function.Injective fun t : κ × κ ↦
      ({toLex (t.1, (1 : Fin 2)), toLex (t.2, (0 : Fin 2))} : Finset (κ ×ₗ Fin 2)) := by
    intro t t' h
    have h' : ({toLex (t.1, (1 : Fin 2)), toLex (t.2, (0 : Fin 2))} : Finset (κ ×ₗ Fin 2)) =
        {toLex (t'.1, (1 : Fin 2)), toLex (t'.2, (0 : Fin 2))} := h
    have h1 : toLex (t.1, (1 : Fin 2)) ∈
        ({toLex (t'.1, (1 : Fin 2)), toLex (t'.2, (0 : Fin 2))} : Finset (κ ×ₗ Fin 2)) := by
      rw [← h']
      simp
    have h2 : toLex (t.2, (0 : Fin 2)) ∈
        ({toLex (t'.1, (1 : Fin 2)), toLex (t'.2, (0 : Fin 2))} : Finset (κ ×ₗ Fin 2)) := by
      rw [← h']
      simp
    have h1' : t.1 = t'.1 := by simpa using h1
    have h2' : t.2 = t'.2 := by simpa using h2
    exact Prod.ext h1' h2'
  have hsum := norm_constCoeff_add_sum_le (G := κ ×ₗ Fin 2) (w := fun _ ↦ a) (fun _ ↦ ha)
    (fun t : κ × κ ↦ toLex (t.1, (1 : Fin 2))) (fun t ↦ toLex (t.2, (0 : Fin 2))) hpq hinj x
  have hc := norm_nonneg (constCoeff x)
  have he : a ^ 2 * ∑ i : κ, ∑ j : κ,
      ‖pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) x‖ =
      ∑ t : κ × κ,
        ‖pairCoeff (toLex (t.1, (1 : Fin 2))) (toLex (t.2, (0 : Fin 2))) x‖ * (a * a) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [he]
  linarith [hsum]

/-- **The scalar part of the exponential of an element of the even algebra** is the
exponential of its scalar part. -/
theorem constCoeff_val_exp (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)]
    (x : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    constCoeff (WeightedEven.val _ w (NormedSpace.exp x)) =
      Complex.exp (constCoeff (WeightedEven.val _ w x)) := by
  have hy : WeightedEven.val _ w x - algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
      (algebraMapInv (WeightedEven.val _ w x)) ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)) :=
    sub_mem (WeightedEven.val_mem_even _ w x) (Subalgebra.algebraMap_mem _ _)
  have h0 : constCoeff (WeightedEven.val _ w x -
      algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
        (algebraMapInv (WeightedEven.val _ w x))) = 0 := by
    rw [constCoeff_apply, repr_empty_eq_algebraMapInv, map_sub,
      algebraMap_leftInverse (κ ×ₗ Fin 2 → ℂ) (algebraMapInv (WeightedEven.val _ w x)), sub_self]
  have hr : ∀ S : Finset (κ ×ₗ Fin 2), S.card ≤ 1 →
      (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (WeightedEven.val _ w x -
        algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
          (algebraMapInv (WeightedEven.val _ w x))) S = 0 := fun S hS ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS with h | h
    · rw [Finset.card_eq_zero] at h
      subst h
      exact (constCoeff_apply _).symm.trans h0
    · exact repr_eq_zero_of_mem_even_of_odd_card (Pi.basisFun ℂ (κ ×ₗ Fin 2)) hy
        (by rw [h]; exact odd_one)
  rw [WeightedEven.val_exp_eq_exp_smul_exp, map_smul, constCoeff_exp_of_repr_eq_zero hr,
    smul_eq_mul, mul_one, constCoeff_apply, repr_empty_eq_algebraMapInv]

/-- **The coefficients of `ψ̄_i ψ_j` of the exponential of an element of the even algebra**:
the scalar part of the exponential times the coefficient of the exponent. -/
theorem pairCoeff_val_exp (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)] (i j : κ)
    (x : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2)))
        (WeightedEven.val _ w (NormedSpace.exp x)) =
      constCoeff (WeightedEven.val _ w (NormedSpace.exp x)) *
        pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2)))
          (WeightedEven.val _ w x) := by
  have hpq : (toLex (i, (1 : Fin 2)) : κ ×ₗ Fin 2) ≠ toLex (j, (0 : Fin 2)) := by simp
  have hy : WeightedEven.val _ w x - algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
      (algebraMapInv (WeightedEven.val _ w x)) ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)) :=
    sub_mem (WeightedEven.val_mem_even _ w x) (Subalgebra.algebraMap_mem _ _)
  have h0 : constCoeff (WeightedEven.val _ w x -
      algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
        (algebraMapInv (WeightedEven.val _ w x))) = 0 := by
    rw [constCoeff_apply, repr_empty_eq_algebraMapInv, map_sub,
      algebraMap_leftInverse (κ ×ₗ Fin 2 → ℂ) (algebraMapInv (WeightedEven.val _ w x)), sub_self]
  have hr : ∀ S : Finset (κ ×ₗ Fin 2), S.card ≤ 1 →
      (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (WeightedEven.val _ w x -
        algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
          (algebraMapInv (WeightedEven.val _ w x))) S = 0 := fun S hS ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS with h | h
    · rw [Finset.card_eq_zero] at h
      subst h
      exact (constCoeff_apply _).symm.trans h0
    · exact repr_eq_zero_of_mem_even_of_odd_card (Pi.basisFun ℂ (κ ×ₗ Fin 2)) hy
        (by rw [h]; exact odd_one)
  have hp : pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2)))
      (WeightedEven.val _ w x - algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
        (algebraMapInv (WeightedEven.val _ w x))) =
      pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) (WeightedEven.val _ w x) := by
    rw [map_sub, pairCoeff_algebraMap, sub_zero]
  rw [WeightedEven.val_exp_eq_exp_smul_exp, map_smul, map_smul,
    pairCoeff_exp_of_repr_eq_zero hpq hr, constCoeff_exp_of_repr_eq_zero hr, hp]
  simp only [smul_eq_mul, mul_one]

/-- **The coefficient of `ψ̄_i ψ_j` of a Gaussian density with an interaction**
(QED3_supplement.tex l.4583–4588, Step 8 on the side of the density of the level: its
part of degree `(1, 1)` is `-⟨Ψ̄, D_{k⋆} Ψ⟩ + 𝒜_2`): the coefficient of `ψ̄_i ψ_j` of
`(det D₀)⁻¹ e^c exp(-⟨Ψ̄, A Ψ⟩ + V)`, `V` any element of the even algebra, is the scalar part
of the density times `V_{ψ̄_i ψ_j} - A i j`. No hypothesis on `D₀`. -/
theorem pairCoeff_val_gaussianDensity [DecidableEq κ] (w : κ ×ₗ Fin 2 → ℝ)
    [Fact (∀ q, 0 < w q)] (i j : κ) (D₀ A : Matrix κ κ ℂ) (c : ℂ)
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2)))
        (WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c V)) =
      constCoeff (WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c V)) *
        (pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2)))
          (WeightedEven.val _ w V) - A i j) := by
  have h := pairCoeff_val_exp w i j (WeightedEven.gaussianFormEven w A + V)
  rw [map_add, map_add, WeightedEven.val_gaussianFormEven, pairCoeff_gaussianForm] at h
  rw [WeightedEven.gaussianDensity, map_smul, map_smul, map_smul, h]
  simp only [smul_eq_mul]
  ring

end Entries

end AbelianGauge.Extraction

/-! ### Axiom guards -/

/-- info:
'ExteriorAlgebra.sum_norm_repr_mul_prod_le_weightedCoeffNorm' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.sum_norm_repr_mul_prod_le_weightedCoeffNorm

/-- info:
'ExteriorAlgebra.pow_mul_sum_norm_repr_card_eq_le_weightedCoeffNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.pow_mul_sum_norm_repr_card_eq_le_weightedCoeffNorm

/-- info:
'AbelianGauge.Extraction.pairCoeff_algebraMap' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.pairCoeff_algebraMap

/-- info:
'AbelianGauge.Extraction.sq_mul_sum_norm_pairCoeff_le' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.sq_mul_sum_norm_pairCoeff_le

/-- info:
'AbelianGauge.Extraction.constCoeff_val_exp' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.constCoeff_val_exp

/-- info:
'AbelianGauge.Extraction.pairCoeff_val_exp' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.pairCoeff_val_exp

/-- info:
'AbelianGauge.Extraction.pairCoeff_val_gaussianDensity' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.pairCoeff_val_gaussianDensity
