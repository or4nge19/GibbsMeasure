/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.QuadraticReadingEntries
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ContractionDegreeFour

/-!
# The coefficients of degree four of an exponential and of a Gaussian density

QED3_supplement.tex, Theorem 5.16, proof, Step 8 (l.4582–4594): the density of the level is
`𝓕(Ω; 0) exp(-⟨Ψ̄, D_{k⋆} Ψ⟩ + 𝒜_2 + 𝒜_4 + …)` and "the coefficient of `Ψ̄_a Ψ_b Ψ̄_c Ψ_d` in
`𝒜_4` is `± 𝖤_N[δ𝒟_{ab} δ𝒟_{cd}]`". This file owns the Grassmann algebra of that sentence:

* `AbelianGauge.Extraction.pairCoeff_eq_algebraMapInv_contractLeft`: the coefficient of
  `e_p e_q` is the scalar part of `∂_q ∂_p` (its antisymmetry is
  `AbelianGauge.Extraction.pairCoeff_swap`, `NormalizedCharge`);
* `AbelianGauge.Extraction.repr_exp_of_card_lt_six`: for `y` without coefficients of degree at
  most one, `(exp y)_S = 1_S + y_S + (1/2) (y²)_S` for `|S| < 6`;
* `AbelianGauge.Extraction.exists_repr_exp_card_four`: for distinct generators `p, q, r, s`
  there is a sign `σ = ±1` such that for every even `y` without scalar part
  `(exp y)_{{p,q,r,s}} = y_{{p,q,r,s}} + σ (y_{pq} y_{rs} - y_{pr} y_{qs} + y_{ps} y_{qr})`;
* `AbelianGauge.Extraction.pairCoeff_val_gaussianDensity_of_ne`: every coefficient of degree
  two of `(det D₀)⁻¹ e^c exp(-⟨Ψ̄, A Ψ⟩ + V)`;
* `AbelianGauge.Extraction.exists_repr_gaussian_card_four`: for `a ≠ c`, `b ≠ d` there is a
  sign `σ = ±1` such that the coefficient of `exp(-⟨Ψ̄, D Ψ⟩)` at the monomial of
  `ψ̄_a, ψ_b, ψ̄_c, ψ_d` is `σ (D_{ab} D_{cd} - D_{ad} D_{cb})` for every `D`, and the
  coefficient of the Gaussian density with interaction `V` is its scalar part times
  `V_S + σ ((V_{ab} - A_{ab}) (V_{cd} - A_{cd}) - (V_{ad} - A_{ad}) (V_{cb} - A_{cb})
  - V_{ψ̄_a ψ̄_c} V_{ψ_b ψ_d})`, with the same sign.

## References

* QED3_supplement.tex: Theorem 5.16, proof, Step 8 (l.4582–4594).
-/

@[expose] public section

noncomputable section

open Matrix Finset Module ExteriorAlgebra

namespace AbelianGauge.Extraction

/-! ### Coefficients through left derivatives -/

section Quartic

variable {G : Type*} [Finite G] [LinearOrder G]

/-- **The coefficient of `e_p e_q` is the scalar part of `∂_q ∂_p`**, for `p ≠ q`. -/
theorem pairCoeff_eq_algebraMapInv_contractLeft {p q : G} (hpq : p ≠ q)
    (x : ExteriorAlgebra ℂ (G → ℂ)) :
    pairCoeff p q x = algebraMapInv (CliffordAlgebra.contractLeft ((Pi.basisFun ℂ G).coord q)
      (CliffordAlgebra.contractLeft ((Pi.basisFun ℂ G).coord p) x)) := by
  rw [algebraMapInv_contractLeft_coord_coord _ hpq, pairCoeff_apply, Finset.filter_singleton]
  rcases lt_or_gt_of_ne hpq with h | h
  · rw [ite_eq_left h, ite_eq_right (lt_asymm h), Finset.card_empty, pow_zero]
  · have h' : q < p := h
    rw [ite_eq_right (lt_asymm h'), ite_eq_left h', Finset.card_singleton, pow_one]

/-- **The coefficients of degree at most five of `exp y`** for `y` without coefficients of
degree at most one: `(exp y)_S = 1_S + y_S + (1/2) (y y)_S` for `|S| < 6`; the powers `y^n`,
`n ≥ 3`, start in degree six. -/
theorem repr_exp_of_card_lt_six {y : ExteriorAlgebra ℂ (G → ℂ)}
    (hy : ∀ S : Finset G, S.card ≤ 1 → (Pi.basisFun ℂ G).ExteriorAlgebra.repr y S = 0)
    {S : Finset G} (hS : S.card < 6) :
    (Pi.basisFun ℂ G).ExteriorAlgebra.repr (IsNilpotent.exp y) S =
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr 1 S +
        (Pi.basisFun ℂ G).ExteriorAlgebra.repr y S +
        (2 : ℂ)⁻¹ * (Pi.basisFun ℂ G).ExteriorAlgebra.repr (y * y) S := by
  obtain ⟨k, hk⟩ := isNilpotent_of_algebraMapInv_eq_zero
    ((repr_empty_eq_algebraMapInv (Pi.basisFun ℂ G) y).symm.trans (hy ∅ (by simp)))
  have hk3 : y ^ (k + 3) = 0 := by rw [pow_add, hk, zero_mul]
  have key : ∀ ℓ : ExteriorAlgebra ℂ (G → ℂ) →ₗ[ℂ] ℂ, ℓ (IsNilpotent.exp y) =
      ∑ n ∈ Finset.range (k + 3), ((n.factorial : ℚ)⁻¹) • ℓ (y ^ n) := fun ℓ ↦ by
    rw [IsNilpotent.exp_eq_sum hk3, map_sum]
    exact Finset.sum_congr rfl fun n _ ↦ map_rat_smul ℓ _ _
  have h : (Pi.basisFun ℂ G).ExteriorAlgebra.repr (IsNilpotent.exp y) S =
      ∑ n ∈ Finset.range (k + 3),
        ((n.factorial : ℚ)⁻¹) • (Pi.basisFun ℂ G).ExteriorAlgebra.repr (y ^ n) S :=
    key ((Finsupp.lapply S).comp (Pi.basisFun ℂ G).ExteriorAlgebra.repr.toLinearMap)
  have hzero : ∀ n ∈ Finset.range (k + 3), n ∉ Finset.range 3 →
      ((n.factorial : ℚ)⁻¹) • (Pi.basisFun ℂ G).ExteriorAlgebra.repr (y ^ n) S = 0 :=
    fun n _ hn ↦ by
      have hn3 : 3 ≤ n := not_lt.1 fun h3 ↦ hn (Finset.mem_range.2 h3)
      rw [repr_pow_eq_zero_of_card_lt (Pi.basisFun ℂ G) hy n S (by omega), smul_zero]
  have c0 : ((Nat.factorial 0 : ℕ) : ℚ)⁻¹ = 1 := by norm_num [Nat.factorial]
  have c1 : ((Nat.factorial 1 : ℕ) : ℚ)⁻¹ = 1 := by norm_num [Nat.factorial]
  have c2 : ((Nat.factorial 2 : ℕ) : ℚ)⁻¹ = 2⁻¹ := by norm_num [Nat.factorial]
  have c2' : ∀ z : ℂ, (2⁻¹ : ℚ) • z = (2 : ℂ)⁻¹ * z := fun z ↦ by
    rw [Rat.smul_def, Rat.cast_inv, Rat.cast_ofNat]
  rw [h, ← Finset.sum_subset (Finset.range_mono (by omega : 3 ≤ k + 3)) hzero,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, c0, c1, c2, one_smul,
    one_smul, pow_zero, pow_one, pow_two, c2']

/-- **The coefficients of degree four of `exp y`** (QED3_supplement.tex l.4593–4594, the
algebra behind "the coefficient of `Ψ̄_a Ψ_b Ψ̄_c Ψ_d` in `𝒜_4` is `± 𝖤[δ𝒟_{ab} δ𝒟_{cd}]`"): for
distinct generators `p, q, r, s` there is a sign `σ = ±1`, the same for every `y`, such that
for every even `y` without scalar part
`(exp y)_{{p,q,r,s}} = y_{{p,q,r,s}} + σ (y_{pq} y_{rs} - y_{pr} y_{qs} + y_{ps} y_{qr})`,
`y_{pq}` the coefficient of `e_p e_q`. The bracket is `(1/2) (y²)` read at `e_p e_q e_r e_s`,
the Pfaffian of the coefficients of degree two. The monomial is any finset `S` equal to
`{p, q, r, s}` (so that a consumer's own decidable equality may build it). -/
theorem exists_repr_exp_card_four {p q r s : G} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ S : Finset G, S = {p, q, r, s} →
      ∀ y : ExteriorAlgebra ℂ (G → ℂ),
      y ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ)) → constCoeff y = 0 →
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr (IsNilpotent.exp y) S =
        (Pi.basisFun ℂ G).ExteriorAlgebra.repr y S +
          σ * (pairCoeff p q y * pairCoeff r s y - pairCoeff p r y * pairCoeff q s y +
            pairCoeff p s y * pairCoeff q r y) := by
  obtain ⟨σ, hσ, H⟩ := exists_algebraMapInv_contractLeft_coord₄ (Pi.basisFun ℂ G) hpq hpr hps
    hqr hqs hrs
  refine ⟨σ, hσ, fun S hS y hy h0 ↦ ?_⟩
  subst hS
  have hσ2 : σ * σ = 1 := by
    rcases hσ with h | h
    · rw [h, one_mul]
    · rw [h, neg_mul_neg, one_mul]
  have hy' : y ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (G → ℂ)) 0 := hy
  have hinv : CliffordAlgebra.involute y = y := CliffordAlgebra.involute_eq_of_mem_even hy'
  have h0' : algebraMapInv y = 0 :=
    (repr_empty_eq_algebraMapInv (Pi.basisFun ℂ G) y).symm.trans
      ((constCoeff_apply y).symm.trans h0)
  have hr : ∀ S : Finset G, S.card ≤ 1 → (Pi.basisFun ℂ G).ExteriorAlgebra.repr y S = 0 :=
    fun S hS ↦ repr_eq_zero_of_mem_even_of_card_le_one (Pi.basisFun ℂ G) hy h0' hS
  have hr' : r ∉ ({s} : Finset G) := fun h ↦ hrs (Finset.mem_singleton.1 h)
  have hq' : q ∉ ({r, s} : Finset G) := fun h ↦ by
    rcases Finset.mem_insert.1 h with h | h
    · exact hqr h
    · exact hqs (Finset.mem_singleton.1 h)
  have hp' : p ∉ ({q, r, s} : Finset G) := fun h ↦ by
    rcases Finset.mem_insert.1 h with h | h
    · exact hpq h
    · rcases Finset.mem_insert.1 h with h | h
      · exact hpr h
      · exact hps (Finset.mem_singleton.1 h)
  have hcard : ({p, q, r, s} : Finset G).card = 4 := by
    rw [Finset.card_insert_of_notMem hp', Finset.card_insert_of_notMem hq',
      Finset.card_insert_of_notMem hr', Finset.card_singleton]
  have h1 : (Pi.basisFun ℂ G).ExteriorAlgebra.repr 1 ({p, q, r, s} : Finset G) = 0 := by
    rw [repr_one, ite_eq_right (Finset.insert_nonempty p _).ne_empty]
  have h4 := algebraMapInv_contractLeft₄_mul_self ((Pi.basisFun ℂ G).coord p)
    ((Pi.basisFun ℂ G).coord q) ((Pi.basisFun ℂ G).coord r) ((Pi.basisFun ℂ G).coord s) hinv h0'
  rw [H, ← pairCoeff_eq_algebraMapInv_contractLeft hpq y,
    ← pairCoeff_eq_algebraMapInv_contractLeft hrs y,
    ← pairCoeff_eq_algebraMapInv_contractLeft hpr y,
    ← pairCoeff_eq_algebraMapInv_contractLeft hqs y,
    ← pairCoeff_eq_algebraMapInv_contractLeft hps y,
    ← pairCoeff_eq_algebraMapInv_contractLeft hqr y] at h4
  have h5 : (Pi.basisFun ℂ G).ExteriorAlgebra.repr (y * y) {p, q, r, s} =
      σ * (2 * (pairCoeff p q y * pairCoeff r s y - pairCoeff p r y * pairCoeff q s y +
        pairCoeff p s y * pairCoeff q r y)) := by
    rw [← h4, ← mul_assoc, hσ2, one_mul]
  have hlt : ({p, q, r, s} : Finset G).card < 6 := by
    rw [hcard]
    norm_num
  rw [repr_exp_of_card_lt_six hr hlt, h1, zero_add, h5]
  ring

end Quartic

/-! ### The Gaussian form and the Gaussian density -/

section QuarticDensity

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **The quadratic form `-⟨ψ̄, D ψ⟩` has no coefficient at `ψ̄ ψ̄` or at `ψ ψ`.** -/
theorem pairCoeff_gaussianForm_of_snd_eq (D : Matrix κ κ ℂ) {p q : κ ×ₗ Fin 2} (hpq : p ≠ q)
    (h : (ofLex p).2 = (ofLex q).2) : pairCoeff p q (gaussianForm D) = 0 := by
  have key : ∀ i' j' : κ, pairCoeff p q
      (ι ℂ (Pi.single (toLex (i', (1 : Fin 2))) 1 : κ ×ₗ Fin 2 → ℂ) *
        ι ℂ (Pi.single (toLex (j', (0 : Fin 2))) 1 : κ ×ₗ Fin 2 → ℂ)) = 0 := fun i' j' ↦ by
    have h1 : ¬ (toLex (i', (1 : Fin 2)) = p ∧ toLex (j', (0 : Fin 2)) = q) := fun hh ↦ by
      rw [← hh.1, ← hh.2] at h
      exact absurd (show (1 : Fin 2) = 0 from h) (by decide)
    have h2 : ¬ (toLex (i', (1 : Fin 2)) = q ∧ toLex (j', (0 : Fin 2)) = p) := fun hh ↦ by
      rw [← hh.1, ← hh.2] at h
      exact absurd (show (0 : Fin 2) = 1 from h) (by decide)
    refine (pairCoeff_gen_mul_gen hpq (toLex (i', (1 : Fin 2)))
      (toLex (j', (0 : Fin 2)))).trans ?_
    rw [ite_eq_right h1, ite_eq_right h2, sub_zero]
  simp only [gaussianForm, map_neg, map_sum, map_smul, smul_eq_mul, key, mul_zero,
    Finset.sum_const_zero, neg_zero]

/-- **The quadratic form `-⟨ψ̄, D ψ⟩` has no coefficient of degree other than two.** -/
theorem repr_gaussianForm_of_card_ne_two (D : Matrix κ κ ℂ) {S : Finset (κ ×ₗ Fin 2)}
    (hS : S.card ≠ 2) : (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (gaussianForm D) S = 0 :=
  basis_repr_eq_zero_of_mem_exteriorPower (Pi.basisFun ℂ (κ ×ₗ Fin 2))
    (gaussianForm_mem_exteriorPower D) hS

/-- **A Gaussian density with an interaction is a scalar times a finite exponential**:
`(det D₀)⁻¹ e^c exp(-⟨Ψ̄, A Ψ⟩ + V) = ((det D₀)⁻¹ e^c e^{x₀}) exp(x - x₀)` with
`x = -⟨Ψ̄, A Ψ⟩ + V` and `x₀` its scalar part. -/
theorem val_gaussianDensity_eq_smul_exp [DecidableEq κ] (w : κ ×ₗ Fin 2 → ℝ)
    [Fact (∀ q, 0 < w q)] (D₀ A : Matrix κ κ ℂ) (c : ℂ)
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c V) =
      ((D₀.det)⁻¹ * Complex.exp c * Complex.exp (algebraMapInv
        (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V)))) •
      IsNilpotent.exp (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V) -
        algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (algebraMapInv
          (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V)))) := by
  rw [WeightedEven.gaussianDensity, map_smul, WeightedEven.val_exp_eq_exp_smul_exp, smul_smul]

/-- **Every coefficient of degree two of a Gaussian density with an interaction**: the
coefficient of `e_p e_q`, `p ≠ q`, of `(det D₀)⁻¹ e^c exp(-⟨Ψ̄, A Ψ⟩ + V)` is its scalar part
times the sum of the coefficients of `-⟨Ψ̄, A Ψ⟩` and of `V`. -/
theorem pairCoeff_val_gaussianDensity_of_ne [DecidableEq κ] (w : κ ×ₗ Fin 2 → ℝ)
    [Fact (∀ q, 0 < w q)] {p q : κ ×ₗ Fin 2} (hpq : p ≠ q) (D₀ A : Matrix κ κ ℂ) (c : ℂ)
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    pairCoeff p q (WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c V)) =
      constCoeff (WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c V)) *
        (pairCoeff p q (gaussianForm A) + pairCoeff p q (WeightedEven.val _ w V)) := by
  have hy : WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V) -
      algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (algebraMapInv
        (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V))) ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)) :=
    sub_mem (WeightedEven.val_mem_even _ w _) (Subalgebra.algebraMap_mem _ _)
  have h0 : algebraMapInv (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V) -
      algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (algebraMapInv
        (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V)))) = 0 := by
    rw [map_sub, algebraMap_leftInverse (κ ×ₗ Fin 2 → ℂ), sub_self]
  have hr : ∀ S : Finset (κ ×ₗ Fin 2), S.card ≤ 1 →
      (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V) -
          algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (algebraMapInv
            (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V)))) S = 0 :=
    fun S hS ↦ repr_eq_zero_of_mem_even_of_card_le_one (Pi.basisFun ℂ (κ ×ₗ Fin 2)) hy h0 hS
  rw [val_gaussianDensity_eq_smul_exp, map_smul, map_smul, pairCoeff_exp_of_repr_eq_zero hpq hr,
    constCoeff_exp_of_repr_eq_zero hr, map_sub, pairCoeff_algebraMap, sub_zero]
  simp only [map_add, WeightedEven.val_gaussianFormEven, smul_eq_mul, mul_one]

/-- **The coefficients of degree four of a Gaussian and of a Gaussian density with an
interaction** (QED3_supplement.tex l.4593–4594): for `a ≠ c` and `b ≠ d` there is a sign
`σ = ±1` such that, at the monomial `S` of the generators `ψ̄_a, ψ_b, ψ̄_c, ψ_d`,
(1) for every matrix `D` the coefficient of `exp(-⟨Ψ̄, D Ψ⟩)` is
`σ (D_{ab} D_{cd} - D_{ad} D_{cb})`; (2) for every weight, `D₀`, `A`, `c₀` and even `V`, the
coefficient of `(det D₀)⁻¹ e^{c₀} exp(-⟨Ψ̄, A Ψ⟩ + V)` is its scalar part times
`V_S + σ ((V_{ab} - A_{ab}) (V_{cd} - A_{cd}) - (V_{ad} - A_{ad}) (V_{cb} - A_{cb}) -
V_{ψ̄_a ψ̄_c} V_{ψ_b ψ_d})`, `V_{ab}` the coefficient of `ψ̄_a ψ_b` of `V`. The monomial is any
finset `S` equal to `{ψ̄_a, ψ_b, ψ̄_c, ψ_d}`. -/
theorem exists_repr_gaussian_card_four [DecidableEq κ] {a b c d : κ} (hac : a ≠ c)
    (hbd : b ≠ d) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ S : Finset (κ ×ₗ Fin 2),
      S = {toLex (a, (1 : Fin 2)), toLex (b, (0 : Fin 2)), toLex (c, (1 : Fin 2)),
        toLex (d, (0 : Fin 2))} →
      (∀ D : Matrix κ κ ℂ, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr
          (IsNilpotent.exp (gaussianForm D)) S = σ * (D a b * D c d - D a d * D c b)) ∧
      ∀ (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)] (D₀ A : Matrix κ κ ℂ) (c₀ : ℂ)
        (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w),
        (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr
            (WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c₀ V)) S =
          constCoeff (WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c₀ V)) *
            ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (WeightedEven.val _ w V) S +
              σ * ((pairCoeff (toLex (a, (1 : Fin 2))) (toLex (b, (0 : Fin 2)))
                    (WeightedEven.val _ w V) - A a b) *
                  (pairCoeff (toLex (c, (1 : Fin 2))) (toLex (d, (0 : Fin 2)))
                    (WeightedEven.val _ w V) - A c d) -
                (pairCoeff (toLex (a, (1 : Fin 2))) (toLex (d, (0 : Fin 2)))
                    (WeightedEven.val _ w V) - A a d) *
                  (pairCoeff (toLex (c, (1 : Fin 2))) (toLex (b, (0 : Fin 2)))
                    (WeightedEven.val _ w V) - A c b) -
                pairCoeff (toLex (a, (1 : Fin 2))) (toLex (c, (1 : Fin 2)))
                    (WeightedEven.val _ w V) *
                  pairCoeff (toLex (b, (0 : Fin 2))) (toLex (d, (0 : Fin 2)))
                    (WeightedEven.val _ w V))) := by
  have hpq : (toLex (a, (1 : Fin 2)) : κ ×ₗ Fin 2) ≠ toLex (b, (0 : Fin 2)) := by simp
  have hps : (toLex (a, (1 : Fin 2)) : κ ×ₗ Fin 2) ≠ toLex (d, (0 : Fin 2)) := by simp
  have hrq : (toLex (c, (1 : Fin 2)) : κ ×ₗ Fin 2) ≠ toLex (b, (0 : Fin 2)) := by simp
  have hrs : (toLex (c, (1 : Fin 2)) : κ ×ₗ Fin 2) ≠ toLex (d, (0 : Fin 2)) := by simp
  have hpr : (toLex (a, (1 : Fin 2)) : κ ×ₗ Fin 2) ≠ toLex (c, (1 : Fin 2)) := fun h ↦
    hac (congrArg (fun x : κ ×ₗ Fin 2 ↦ (ofLex x).1) h)
  have hqs : (toLex (b, (0 : Fin 2)) : κ ×ₗ Fin 2) ≠ toLex (d, (0 : Fin 2)) := fun h ↦
    hbd (congrArg (fun x : κ ×ₗ Fin 2 ↦ (ofLex x).1) h)
  obtain ⟨σ, hσ, H⟩ := exists_repr_exp_card_four hpq hpr hps hrq.symm hqs hrs
  refine ⟨σ, hσ, fun S hS ↦ ?_⟩
  have H' := H S (hS.trans (Finset.ext fun x ↦ by simp))
  have hr' : toLex (c, (1 : Fin 2)) ∉ ({toLex (d, (0 : Fin 2))} : Finset (κ ×ₗ Fin 2)) :=
    fun h ↦ hrs (Finset.mem_singleton.1 h)
  have hq' : toLex (b, (0 : Fin 2)) ∉
      ({toLex (c, (1 : Fin 2)), toLex (d, (0 : Fin 2))} : Finset (κ ×ₗ Fin 2)) := fun h ↦ by
    rcases Finset.mem_insert.1 h with h | h
    · exact hrq.symm h
    · exact hqs (Finset.mem_singleton.1 h)
  have hp' : toLex (a, (1 : Fin 2)) ∉ ({toLex (b, (0 : Fin 2)), toLex (c, (1 : Fin 2)),
      toLex (d, (0 : Fin 2))} : Finset (κ ×ₗ Fin 2)) := fun h ↦ by
    rcases Finset.mem_insert.1 h with h | h
    · exact hpq h
    · rcases Finset.mem_insert.1 h with h | h
      · exact hpr h
      · exact hps (Finset.mem_singleton.1 h)
  have hcard : S.card = 4 := by
    rw [hS, Finset.card_insert_of_notMem hp', Finset.card_insert_of_notMem hq',
      Finset.card_insert_of_notMem hr', Finset.card_singleton]
  have hcard2 : S.card ≠ 2 := by
    rw [hcard]
    norm_num
  have hne : S ≠ ∅ := by
    rw [hS]
    exact (Finset.insert_nonempty _ _).ne_empty
  -- the coefficients of degree two of the quadratic form
  have gpq : ∀ D : Matrix κ κ ℂ, pairCoeff (toLex (a, (1 : Fin 2))) (toLex (b, (0 : Fin 2)))
      (gaussianForm D) = -D a b := fun D ↦ pairCoeff_gaussianForm D a b
  have grs : ∀ D : Matrix κ κ ℂ, pairCoeff (toLex (c, (1 : Fin 2))) (toLex (d, (0 : Fin 2)))
      (gaussianForm D) = -D c d := fun D ↦ pairCoeff_gaussianForm D c d
  have gps : ∀ D : Matrix κ κ ℂ, pairCoeff (toLex (a, (1 : Fin 2))) (toLex (d, (0 : Fin 2)))
      (gaussianForm D) = -D a d := fun D ↦ pairCoeff_gaussianForm D a d
  have gqr : ∀ D : Matrix κ κ ℂ, pairCoeff (toLex (b, (0 : Fin 2))) (toLex (c, (1 : Fin 2)))
      (gaussianForm D) = D c b := fun D ↦ by
    rw [pairCoeff_swap hrq, pairCoeff_gaussianForm, neg_neg]
  have gpr : ∀ D : Matrix κ κ ℂ, pairCoeff (toLex (a, (1 : Fin 2))) (toLex (c, (1 : Fin 2)))
      (gaussianForm D) = 0 := fun D ↦ pairCoeff_gaussianForm_of_snd_eq D hpr rfl
  have gqs : ∀ D : Matrix κ κ ℂ, pairCoeff (toLex (b, (0 : Fin 2))) (toLex (d, (0 : Fin 2)))
      (gaussianForm D) = 0 := fun D ↦ pairCoeff_gaussianForm_of_snd_eq D hqs rfl
  refine ⟨fun D ↦ ?_, fun w _ D₀ A c₀ V ↦ ?_⟩
  · have hev : gaussianForm D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)) :=
      mem_even_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower D)
    have hc0 : (∅ : Finset (κ ×ₗ Fin 2)).card ≠ 2 := by
      rw [Finset.card_empty]
      norm_num
    have h0 : constCoeff (gaussianForm D) = 0 := by
      rw [constCoeff_apply, repr_gaussianForm_of_card_ne_two D hc0]
    rw [H' _ hev h0, repr_gaussianForm_of_card_ne_two D hcard2, gpq, grs, gps, gqr, gpr, gqs]
    ring
  · have hy : WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V) -
        algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (algebraMapInv
          (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V))) ∈
        CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)) :=
      sub_mem (WeightedEven.val_mem_even _ w _) (Subalgebra.algebraMap_mem _ _)
    have h0 : constCoeff (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V) -
        algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (algebraMapInv
          (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V)))) = 0 := by
      rw [constCoeff_apply, repr_empty_eq_algebraMapInv, map_sub,
        algebraMap_leftInverse (κ ×ₗ Fin 2 → ℂ), sub_self]
    have hr : ∀ S : Finset (κ ×ₗ Fin 2), S.card ≤ 1 →
        (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr
          (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V) -
            algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (algebraMapInv
              (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V)))) S = 0 :=
      fun S hS ↦ repr_eq_zero_of_mem_even_of_card_le_one (Pi.basisFun ℂ (κ ×ₗ Fin 2)) hy
        ((repr_empty_eq_algebraMapInv _ _).symm.trans ((constCoeff_apply _).symm.trans h0)) hS
    have hpc : ∀ p' q' : κ ×ₗ Fin 2, pairCoeff p' q'
        (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V) -
          algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (algebraMapInv
            (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V)))) =
        pairCoeff p' q' (gaussianForm A) + pairCoeff p' q' (WeightedEven.val _ w V) :=
      fun p' q' ↦ by
        rw [map_sub, pairCoeff_algebraMap, sub_zero, map_add, map_add,
          WeightedEven.val_gaussianFormEven]
    have hrT : (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V) -
          algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (algebraMapInv
            (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V)))) S =
        (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (WeightedEven.val _ w V) S := by
      rw [map_sub, Finsupp.sub_apply, map_add, map_add, Finsupp.add_apply,
        WeightedEven.val_gaussianFormEven, repr_gaussianForm_of_card_ne_two A hcard2, zero_add,
        Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, repr_one,
        ite_eq_right hne, smul_zero, sub_zero]
    have hVqr : pairCoeff (toLex (b, (0 : Fin 2))) (toLex (c, (1 : Fin 2)))
        (WeightedEven.val _ w V) = -pairCoeff (toLex (c, (1 : Fin 2))) (toLex (b, (0 : Fin 2)))
          (WeightedEven.val _ w V) := pairCoeff_swap hrq _
    have hX := val_gaussianDensity_eq_smul_exp w D₀ A c₀ V
    have hc : constCoeff (WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c₀ V)) =
        (D₀.det)⁻¹ * Complex.exp c₀ * Complex.exp (algebraMapInv
          (WeightedEven.val _ w (WeightedEven.gaussianFormEven w A + V))) := by
      rw [hX, map_smul, constCoeff_exp_of_repr_eq_zero hr, smul_eq_mul, mul_one]
    rw [hc, hX, map_smul, Finsupp.smul_apply, smul_eq_mul, H' _ hy h0, hrT, hpc, hpc, hpc, hpc,
      hpc, hpc, gpq, grs, gps, gqr, gpr, gqs, hVqr]
    ring

end QuarticDensity

end AbelianGauge.Extraction

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.Extraction.pairCoeff_eq_algebraMapInv_contractLeft' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.pairCoeff_eq_algebraMapInv_contractLeft

/-- info:
'AbelianGauge.Extraction.repr_exp_of_card_lt_six' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.repr_exp_of_card_lt_six

/-- info:
'AbelianGauge.Extraction.exists_repr_exp_card_four' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.exists_repr_exp_card_four

/-- info:
'AbelianGauge.Extraction.pairCoeff_gaussianForm_of_snd_eq' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.pairCoeff_gaussianForm_of_snd_eq

/-- info:
'AbelianGauge.Extraction.repr_gaussianForm_of_card_ne_two' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.repr_gaussianForm_of_card_ne_two

/-- info:
'AbelianGauge.Extraction.val_gaussianDensity_eq_smul_exp' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.val_gaussianDensity_eq_smul_exp

/-- info:
'AbelianGauge.Extraction.pairCoeff_val_gaussianDensity_of_ne' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.pairCoeff_val_gaussianDensity_of_ne

/-- info:
'AbelianGauge.Extraction.exists_repr_gaussian_card_four' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.exists_repr_gaussian_card_four
