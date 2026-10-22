/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.IntegrationByParts
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Substitution
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pfaffian
import Mathlib.Tactic.FinCases

/-!
# Wick's theorem for Gaussian Berezin integrals

On the Grassmann algebra of `κ ×ₗ Fin 2 → R` with generators `ψᵢ = e (i, 0)`, `ψ̄ᵢ = e (i, 1)`,
`gaussianForm 1 = -∑ᵢ ψ̄ᵢ ψᵢ` (`gaussianForm_one`), so `exp (gaussianForm 1) = e^{-⟨ψ̄, ψ⟩}` and
`gaussianMoment 1 l = ∫ e^{-⟨ψ̄, ψ⟩} ζ₁ ⋯ ζₖ` is the moment of the identity Gaussian.

## Main results

* `pairForm`: the alternating pairing `⟨v, u⟩ = ∑ᵢ (vᵢ₀ uᵢ₁ - vᵢ₁ uᵢ₀)`;
  `gaussianMoment_one_pair`: it is the two-point function, `∫ e^{-⟨ψ̄, ψ⟩} v u = ⟨v, u⟩`, and
  `gaussianMoment_one_single_zero_single_one`: `∫ e^{-⟨ψ̄, ψ⟩} ψₜ ψ̄ₜ' = δₜₜ'`.
* `berezin_exp_gaussianForm_one_mul_ι_mul`: Gaussian integration by parts,
  `∫ e^{-⟨ψ̄, ψ⟩} v x = ∫ e^{-⟨ψ̄, ψ⟩} ∂_{⟨v, ·⟩} x` for the left Grassmann derivative.
* `contractLeft_list_prod_ofFn`: the Leibniz rule for an ordered product of generators.
* `gaussianMoment_one_ofFn`: **Wick's theorem**, `∫ e^{-⟨ψ̄, ψ⟩} v₁ ⋯ vₘ = pf (⟨vᵢ, vⱼ⟩)ᵢⱼ`.
* `gaussianMoment_eq_zero_of_odd`: odd moments vanish, for every matrix.
* `gaussianMoment_mul_transpose_map_pairMap`: the substitution `ψ ↦ P ψ` in a moment, for every
  `P`; `det_mul_gaussianMoment_inv`: for an invertible covariance `C`,
  `det C ∫ e^{-⟨ψ̄, C⁻¹ ψ⟩} F(ψ̄, ψ) = ∫ e^{-⟨ψ̄, ψ⟩} F(ψ̄, C ψ)`; its two-point function
  (`det_mul_gaussianMoment_inv_single_zero_single_one`) is `C t t'`, and it obeys Wick's theorem
  (`det_mul_gaussianMoment_inv_ofFn`).
* `prod_inv_mul_gaussianMoment_diagonal_ofFn`: Wick's theorem for the weighted identity Gaussian
  `∏ₜ νₜ⁻¹ exp (-∑ₜ νₜ ψ̄ₜ ψₜ)` (the covariance `diag ν⁻¹`), with two-point function `δₛₜ' νₜ'⁻¹`
  (`prod_inv_mul_gaussianMoment_diagonal_single_zero_single_one`).
* `berezin_exp_gaussianForm_diagonal_mul_mul_diagonal`: the weighted determinant,
  `∫ exp (-⟨ψ̄, diag ν · O · diag ν ψ⟩) = (∏ₜ νₜ) det (O diag ν)` for every `O` and `ν`.

Searched (pin `d13f23b7`): `rg -i "wick|pfaffian" .lake/packages/mathlib/Mathlib` finds no
fermionic Wick theorem and no Pfaffian (the Gaussian `Wick exponential` hits are bosonic).

## References

* FBM1 (*Chamber fermion locality and local integration*) §5.1: the measure `dμ_I` of
  (weighted-Berezin) with weights `ν` is `∏ₜ νₜ⁻¹ gaussianMoment (diagonal ν)`;
  (covariance-substitution) is `det_mul_gaussianMoment_inv`; (weighted-determinant) is
  `prod_inv_mul_berezin_exp_gaussianForm_diagonal`; (weighted-wick) is
  `gaussianMoment_one_ofFn` and `prod_inv_mul_gaussianMoment_diagonal_ofFn`, proved by the
  integration by parts `berezin_exp_gaussianForm_one_mul_ι_mul` and the first-row expansion.
-/

@[expose] public section

open Finset Module Matrix

namespace ExteriorAlgebra

section General

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **The Leibniz rule for an ordered product of generators**:
`∂ (u₀ ⋯ uₙ₋₁) = ∑ⱼ (-1) ^ j d(uⱼ) u₀ ⋯ ûⱼ ⋯ uₙ₋₁` for the left derivative `∂ = contractLeft d`. -/
theorem contractLeft_list_prod_ofFn (d : Module.Dual R M) :
    ∀ {n : ℕ} (u : Fin (n + 1) → M),
      CliffordAlgebra.contractLeft d (List.ofFn fun k ↦ ι R (u k)).prod =
        ∑ j : Fin (n + 1),
          ((-1) ^ (j : ℕ) * d (u j)) • (List.ofFn fun k ↦ ι R (u (j.succAbove k))).prod
  | 0, _ => by simp [Algebra.algebraMap_eq_smul_one]
  | n + 1, u => by
    rw [List.ofFn_succ, List.prod_cons, CliffordAlgebra.contractLeft_ι_mul,
      contractLeft_list_prod_ofFn d (fun k ↦ u k.succ), Fin.sum_univ_succ (n := n + 1), mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.val_succ, pow_succ,
      List.ofFn_succ, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, List.prod_cons,
      mul_smul_comm, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← neg_smul]
    congr 1
    ring

/-- A product of `k` generators has degree `k`. -/
theorem list_prod_map_ι_mem_exteriorPower (l : List M) :
    (l.map (ι R)).prod ∈ ⋀[R]^l.length M := by
  have h := SetLike.list_prod_map_mem_graded (A := fun n ↦ ⋀[R]^n M) l (fun _ ↦ 1) (ι R)
    fun m _ ↦ by simp
  simpa using h

end General

variable {R κ : Type*} [CommRing R] [Fintype κ]

/-! ### The pairing of the generators -/

section Pairing

/-- The alternating pairing `⟨v, u⟩ = ∑ᵢ (vᵢ₀ uᵢ₁ - vᵢ₁ uᵢ₀)` of `κ ×ₗ Fin 2 → R`, the two-point
function of the identity Gaussian (`gaussianMoment_one_pair`). -/
def pairForm : LinearMap.BilinForm R (κ ×ₗ Fin 2 → R) :=
  LinearMap.mk₂ R (fun v u ↦ ∑ i, (v (toLex (i, 0)) * u (toLex (i, 1)) -
      v (toLex (i, 1)) * u (toLex (i, 0))))
    (fun _ _ _ ↦ by
      simp only [Pi.add_apply, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [Pi.add_apply, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring)

theorem pairForm_apply (v u : κ ×ₗ Fin 2 → R) :
    pairForm v u = ∑ i, (v (toLex (i, 0)) * u (toLex (i, 1)) -
      v (toLex (i, 1)) * u (toLex (i, 0))) :=
  rfl

end Pairing

variable [LinearOrder κ]

/-- The pairing against `ψ̄ᵢ` reads the `ψᵢ`-coordinate. -/
theorem pairForm_single_one (v : κ ×ₗ Fin 2 → R) (i : κ) :
    pairForm v (Pi.single (toLex (i, 1)) 1) = v (toLex (i, 0)) := by
  simp [pairForm_apply, Pi.single_apply]

/-- The pairing against `ψᵢ` reads minus the `ψ̄ᵢ`-coordinate. -/
theorem pairForm_single_zero (v : κ ×ₗ Fin 2 → R) (i : κ) :
    pairForm v (Pi.single (toLex (i, 0)) 1) = -v (toLex (i, 1)) := by
  simp [pairForm_apply, Pi.single_apply]

/-! ### Gaussian integration by parts -/

/-- `gaussianForm 1 = -∑ᵢ ψ̄ᵢ ψᵢ`: its exponential is the identity Gaussian `e^{-⟨ψ̄, ψ⟩}`. -/
theorem gaussianForm_one :
    gaussianForm (1 : Matrix κ κ R) =
      -∑ i, ι R (Pi.single (toLex (i, 1)) 1 : κ ×ₗ Fin 2 → R) *
        ι R (Pi.single (toLex (i, 0)) 1 : κ ×ₗ Fin 2 → R) := by
  simp [gaussianForm, Matrix.one_apply, ite_smul]

/-- `gaussianForm 1` as minus the quadratic element `∑ᵢ ψ̄ᵢ ψᵢ` of `IntegrationByParts`. -/
theorem gaussianForm_one_eq_neg_quadratic :
    gaussianForm (1 : Matrix κ κ R) =
      -quadratic univ (fun _ ↦ (1 : R)) (fun i ↦ (Pi.single (toLex (i, 1)) 1 : κ ×ₗ Fin 2 → R))
        (fun i ↦ Pi.single (toLex (i, 0)) 1) := by
  simp [gaussianForm_one, quadratic]

/-- The derivative of `⟨ψ̄, ψ⟩` along `⟨v, ·⟩` is the generator `v`. -/
theorem contractLeft_pairForm_quadratic (v : κ ×ₗ Fin 2 → R) :
    CliffordAlgebra.contractLeft (pairForm v)
      (quadratic univ (fun _ ↦ (1 : R)) (fun i ↦ (Pi.single (toLex (i, 1)) 1 : κ ×ₗ Fin 2 → R))
        (fun i ↦ Pi.single (toLex (i, 0)) 1)) = ι R v := by
  have hv : v = ∑ i, (v (toLex (i, 0)) • (Pi.single (toLex (i, 0)) 1 : κ ×ₗ Fin 2 → R) +
      v (toLex (i, 1)) • Pi.single (toLex (i, 1)) 1) := by
    ext q
    obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective q
    fin_cases c <;> simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [quadratic, one_smul, map_sum, CliffordAlgebra.contractLeft_ι_mul,
    CliffordAlgebra.contractLeft_ι, pairForm_single_one, pairForm_single_zero, map_add, map_smul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Algebra.commutes, ← Algebra.smul_def, neg_smul, sub_neg_eq_add]

variable [Algebra ℚ R]

/-- **Gaussian integration by parts**: inserting a generator `v` in front of an integrand of the
identity Gaussian is differentiating the integrand along `⟨v, ·⟩`,
`∫ e^{-⟨ψ̄, ψ⟩} v x = ∫ e^{-⟨ψ̄, ψ⟩} ∂_{⟨v, ·⟩} x`. -/
theorem berezin_exp_gaussianForm_one_mul_ι_mul (v : κ ×ₗ Fin 2 → R)
    (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm 1) * (ι R v * x)) =
      berezin (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm 1) * CliffordAlgebra.contractLeft (pairForm v) x) := by
  have h := berezin_contractLeft_quadratic_mul_exp (pairForm v) (Pi.basisFun R (κ ×ₗ Fin 2)) univ
    (fun _ ↦ (1 : R)) (fun i ↦ (Pi.single (toLex (i, 1)) 1 : κ ×ₗ Fin 2 → R))
    (fun i ↦ Pi.single (toLex (i, 0)) 1) x
  rw [contractLeft_pairForm_quadratic,
    ((IsNilpotent.commute_exp_left (commute_quadratic _ _ _ _ (ι R v)).neg_left).eq).symm,
    mul_assoc, ← gaussianForm_one_eq_neg_quadratic] at h
  exact h

/-- **The two-point function of the identity Gaussian** is the pairing:
`∫ e^{-⟨ψ̄, ψ⟩} v u = ⟨v, u⟩`. -/
theorem gaussianMoment_one_pair (v u : κ ×ₗ Fin 2 → R) :
    gaussianMoment 1 [v, u] = pairForm v u := by
  rw [gaussianMoment, List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
    berezin_exp_gaussianForm_one_mul_ι_mul, List.prod_singleton, CliffordAlgebra.contractLeft_ι,
    ← Algebra.commutes, ← Algebra.smul_def, map_smul, berezin_exp_gaussianForm, det_one,
    smul_eq_mul, mul_one]

/-- `∫ e^{-⟨ψ̄, ψ⟩} ψₜ ψ̄ₜ' = δₜₜ'`. -/
theorem gaussianMoment_one_single_zero_single_one (t t' : κ) :
    gaussianMoment 1 [Pi.single (toLex (t, 0)) 1, Pi.single (toLex (t', 1)) 1] =
      (1 : Matrix κ κ R) t t' := by
  rw [gaussianMoment_one_pair, pairForm_single_one, Pi.single_apply, Matrix.one_apply]
  simp [eq_comm]

/-- A moment of an ordered family, as the integral of the ordered product of its generators. -/
theorem gaussianMoment_ofFn (A : Matrix κ κ R) {m : ℕ} (v : Fin m → κ ×ₗ Fin 2 → R) :
    gaussianMoment A (List.ofFn v) = berezin (Pi.basisFun R (κ ×ₗ Fin 2))
      (IsNilpotent.exp (gaussianForm A) * (List.ofFn fun k ↦ ι R (v k)).prod) := by
  rw [gaussianMoment, List.map_ofFn]
  rfl

/-- **Wick's theorem**: the moments of the identity Gaussian are the Pfaffians of the two-point
functions, `∫ e^{-⟨ψ̄, ψ⟩} v₁ ⋯ vₘ = pf (∫ e^{-⟨ψ̄, ψ⟩} vᵢ vⱼ)ᵢⱼ`. -/
theorem gaussianMoment_one_ofFn : ∀ {m : ℕ} (v : Fin m → κ ×ₗ Fin 2 → R),
    gaussianMoment 1 (List.ofFn v) = pfaffian (of fun i j ↦ gaussianMoment 1 [v i, v j])
  | 0, _ => by simp [gaussianMoment, berezin_exp_gaussianForm]
  | 1, v => by
    rw [pfaffian_fin_one, gaussianMoment_ofFn, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      berezin_exp_gaussianForm_one_mul_ι_mul, List.prod_nil, CliffordAlgebra.contractLeft_one,
      mul_zero, map_zero]
  | m + 2, v => by
    rw [pfaffian_succ_succ, gaussianMoment_ofFn, List.ofFn_succ, List.prod_cons,
      berezin_exp_gaussianForm_one_mul_ι_mul, contractLeft_list_prod_ofFn, mul_sum, map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have ih := gaussianMoment_one_ofFn (fun k ↦ v (j.succAbove k).succ)
    rw [gaussianMoment_ofFn] at ih
    rw [mul_smul_comm, map_smul, smul_eq_mul, ih, of_apply, gaussianMoment_one_pair]
    rfl

/-- **Odd moments vanish**, for every matrix: the integrand has odd degree. -/
theorem gaussianMoment_eq_zero_of_odd (A : Matrix κ κ R) {l : List (κ ×ₗ Fin 2 → R)}
    (hl : Odd l.length) : gaussianMoment A l = 0 := by
  set b := Pi.basisFun R (κ ×ₗ Fin 2)
  set N := Fintype.card (κ ×ₗ Fin 2) + 1
  have hpow : gaussianForm A ^ N = 0 :=
    eq_zero_of_mem_exteriorPower b (SetLike.pow_mem_graded _ (gaussianForm_mem_exteriorPower A))
      (by rw [smul_eq_mul]; lia)
  rw [gaussianMoment, IsNilpotent.exp_eq_sum hpow, sum_mul, map_sum]
  refine sum_eq_zero fun k _ ↦ ?_
  rw [smul_mul_assoc, map_rat_smul, berezin_eq_zero_of_mem_exteriorPower b
    (SetLike.mul_mem_graded (SetLike.pow_mem_graded k (gaussianForm_mem_exteriorPower A))
      (list_prod_map_ι_mem_exteriorPower l)), smul_zero]
  rw [smul_eq_mul, Fintype.card_lex, Fintype.card_prod, Fintype.card_fin]
  rintro h
  obtain ⟨r, hr⟩ := hl
  lia

/-! ### Substitutions and covariances -/

/-- **Substitution in a moment** (no invertibility): `ψ ↦ P ψ` carries the moments of `A` to those
of `A Pᵀ`, up to `det P`. -/
theorem gaussianMoment_mul_transpose_map_pairMap (A P : Matrix κ κ R)
    (l : List (κ ×ₗ Fin 2 → R)) :
    gaussianMoment (A * Pᵀ) (l.map (pairMap P 1)) = P.det * gaussianMoment A l := by
  have hnil : IsNilpotent (gaussianForm A) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun R (κ ×ₗ Fin 2)) two_ne_zero
      (gaussianForm_mem_exteriorPower A)
  have h := berezin_map_pairMap P 1
    (IsNilpotent.exp (gaussianForm A) * (l.map (ι R)).prod)
  rw [det_one, mul_one, map_mul, IsNilpotent.map_exp hnil, map_pairMap_gaussianForm, one_mul,
    map_list_prod, List.map_map] at h
  rw [gaussianMoment, gaussianMoment, ← h, List.map_map]
  congr 4
  funext v
  simp [map_apply_ι]

/-- **Covariance substitution**: for an invertible covariance `C`,
`det C ∫ e^{-⟨ψ̄, C⁻¹ ψ⟩} F(ψ̄, ψ) = ∫ e^{-⟨ψ̄, ψ⟩} F(ψ̄, C ψ)`, where `pairMap Cᵀ 1` is the
substitution `ψ ↦ C ψ`, `ψ̄ ↦ ψ̄`. -/
theorem det_mul_gaussianMoment_inv (C : Matrix κ κ R) (hC : IsUnit C.det)
    (l : List (κ ×ₗ Fin 2 → R)) :
    C.det * gaussianMoment C⁻¹ l = gaussianMoment 1 (l.map (pairMap Cᵀ 1)) := by
  have h := gaussianMoment_mul_transpose_map_pairMap C⁻¹ Cᵀ l
  rw [transpose_transpose, nonsing_inv_mul C hC, det_transpose] at h
  exact h.symm

/-- The two-point function of the covariance `C` is `C`:
`det C ∫ e^{-⟨ψ̄, C⁻¹ ψ⟩} ψₜ ψ̄ₜ' = C t t'`. -/
theorem det_mul_gaussianMoment_inv_single_zero_single_one (C : Matrix κ κ R) (hC : IsUnit C.det)
    (t t' : κ) :
    C.det * gaussianMoment C⁻¹ [Pi.single (toLex (t, 0)) 1, Pi.single (toLex (t', 1)) 1] =
      C t t' := by
  rw [det_mul_gaussianMoment_inv C hC, List.map_cons, List.map_cons, List.map_nil,
    gaussianMoment_one_pair, pairMap_single_zero, pairMap_single_one]
  simp [map_sum, pairForm_single_one, Matrix.one_apply, Pi.single_apply]

/-- **Wick's theorem for an invertible covariance.** -/
theorem det_mul_gaussianMoment_inv_ofFn (C : Matrix κ κ R) (hC : IsUnit C.det) {m : ℕ}
    (v : Fin m → κ ×ₗ Fin 2 → R) :
    C.det * gaussianMoment C⁻¹ (List.ofFn v) =
      pfaffian (of fun i j ↦ C.det * gaussianMoment C⁻¹ [v i, v j]) := by
  rw [det_mul_gaussianMoment_inv C hC, List.map_ofFn, gaussianMoment_one_ofFn]
  congr 1
  ext i j
  rw [of_apply, of_apply, det_mul_gaussianMoment_inv C hC]
  rfl

/-! ### The weighted identity Gaussian -/

section Weighted

variable (ν : κ → Rˣ)

/-- **Wick's theorem for the weighted identity Gaussian**: with unit weights `ν`, the moments of
`∏ₜ νₜ⁻¹ exp (-∑ₜ νₜ ψ̄ₜ ψₜ)` are the Pfaffians of its two-point functions. -/
theorem prod_inv_mul_gaussianMoment_diagonal_ofFn {m : ℕ} (v : Fin m → κ ×ₗ Fin 2 → R) :
    (∏ t, (((ν t)⁻¹ : Rˣ) : R)) * gaussianMoment (diagonal fun t ↦ (ν t : R)) (List.ofFn v) =
      pfaffian (of fun i j ↦
        (∏ t, (((ν t)⁻¹ : Rˣ) : R)) * gaussianMoment (diagonal fun t ↦ (ν t : R)) [v i, v j]) := by
  have hC : IsUnit (diagonal fun t ↦ (((ν t)⁻¹ : Rˣ) : R)).det := by
    rw [det_diagonal, ← Units.coe_prod]
    exact Units.isUnit _
  have h := det_mul_gaussianMoment_inv_ofFn _ hC v
  have hinv : (diagonal fun t ↦ (((ν t)⁻¹ : Rˣ) : R))⁻¹ = diagonal fun t ↦ (ν t : R) :=
    inv_eq_left_inv (by simp [diagonal_mul_diagonal])
  rwa [hinv, det_diagonal] at h

/-- The two-point function of the weighted identity Gaussian:
`∏ₜ νₜ⁻¹ ∫ exp (-∑ₜ νₜ ψ̄ₜ ψₜ) ψₛ ψ̄ₜ' = δₛₜ' νₜ'⁻¹`. -/
theorem prod_inv_mul_gaussianMoment_diagonal_single_zero_single_one (s t' : κ) :
    (∏ t, (((ν t)⁻¹ : Rˣ) : R)) * gaussianMoment (diagonal fun t ↦ (ν t : R))
        [Pi.single (toLex (s, 0)) 1, Pi.single (toLex (t', 1)) 1] =
      diagonal (fun t ↦ (((ν t)⁻¹ : Rˣ) : R)) s t' := by
  have hC : IsUnit (diagonal fun t ↦ (((ν t)⁻¹ : Rˣ) : R)).det := by
    rw [det_diagonal, ← Units.coe_prod]
    exact Units.isUnit _
  have h := det_mul_gaussianMoment_inv_single_zero_single_one _ hC s t'
  have hinv : (diagonal fun t ↦ (((ν t)⁻¹ : Rˣ) : R))⁻¹ = diagonal fun t ↦ (ν t : R) :=
    inv_eq_left_inv (by simp [diagonal_mul_diagonal])
  rwa [hinv, det_diagonal] at h

end Weighted

/-! ### The weighted determinant -/

/-- **Weighted determinant** (for every `O`, no invertibility): with weights `ν`,
`∫ exp (-⟨ψ̄, diag ν · O · diag ν ψ⟩) = (∏ₜ νₜ) det (O diag ν)`. -/
theorem berezin_exp_gaussianForm_diagonal_mul_mul_diagonal (ν : κ → R) (O : Matrix κ κ R) :
    berezin (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (diagonal ν * O * diagonal ν))) =
      (∏ t, ν t) * (O * diagonal ν).det := by
  rw [berezin_exp_gaussianForm, det_mul, det_mul, det_mul, det_diagonal]
  ring

/-- **Weighted determinant, normalized**: for unit weights `ν`, the Berezin integral normalized by
`∏ₜ νₜ⁻¹` of `exp (-⟨ψ̄, diag ν · O · diag ν ψ⟩)` is `det (O diag ν)`. -/
theorem prod_inv_mul_berezin_exp_gaussianForm_diagonal (ν : κ → Rˣ) (O : Matrix κ κ R) :
    (∏ t, ((ν t)⁻¹ : Rˣ) : R) * berezin (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (diagonal (fun t ↦ (ν t : R)) * O *
          diagonal fun t ↦ (ν t : R)))) =
      (O * diagonal fun t ↦ (ν t : R)).det := by
  rw [berezin_exp_gaussianForm_diagonal_mul_mul_diagonal, ← mul_assoc, ← prod_mul_distrib]
  simp

end ExteriorAlgebra
