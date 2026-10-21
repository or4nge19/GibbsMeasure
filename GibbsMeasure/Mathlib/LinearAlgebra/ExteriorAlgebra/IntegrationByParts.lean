/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Berezin
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Exponential
public import Mathlib.Algebra.Module.Rat

/-!
# Grassmann integration by parts

For a quadratic element `S = ∑ₖ cₖ ψ(aₖ) ψ(bₖ)` of a Grassmann algebra (a finite sum of products of
two generators, hence central and nilpotent) and a left Grassmann derivative `∂ = contractLeft d`,
the derivative obeys the Leibniz rule `∂(S x) = (∂S) x + S ∂x`, hence
`∂(e^{-S} x) = -(∂S) e^{-S} x + e^{-S} ∂x`. Since the Berezin integral of a derivative vanishes,
this is the **fermionic Schwinger–Dyson identity** `∫ (∂S) e^{-S} x = ∫ e^{-S} ∂x`, the exact
replacement rule of [M] Proposition 12.2: inserting the field `∂S` (a row or column of the fermion
matrix applied to the fields) in front of an integrand is the same as differentiating the
integrand.

## Main results

* `contractLeft_ι_mul_ι_mul`, `contractLeft_quadratic_mul`: the Leibniz rule for quadratic elements.
* `quadratic`, `quadratic_mem_center`: quadratic elements are central.
* `contractLeft_pow_mul`, `contractLeft_exp_mul`, `contractLeft_exp_neg_mul`: derivatives of powers,
  of `e^S` and of `e^{-S}`.
* `berezin_contractLeft_quadratic_mul_exp`: **the Schwinger–Dyson identity**
  `∫ (∂S) e^{-S} x = ∫ e^{-S} ∂x`.

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host:
  Proposition 12.2.
-/

@[expose] public section

open Finset Module

namespace ExteriorAlgebra

variable {R M κ : Type*} [CommRing R] [AddCommGroup M] [Module R M] (d : Module.Dual R M)

/-- The quadratic element `∑ₖ cₖ ψ(aₖ) ψ(bₖ)`. -/
def quadratic (s : Finset κ) (c : κ → R) (a b : κ → M) : ExteriorAlgebra R M :=
  ∑ k ∈ s, c k • (ι R (a k) * ι R (b k))

theorem quadratic_mem_center (s : Finset κ) (c : κ → R) (a b : κ → M) :
    quadratic s c a b ∈ Subalgebra.center R (ExteriorAlgebra R M) :=
  Subalgebra.sum_mem _ fun _ _ ↦ Subalgebra.smul_mem _ (ι_mul_ι_mem_center _ _) _

theorem commute_quadratic (s : Finset κ) (c : κ → R) (a b : κ → M) (x : ExteriorAlgebra R M) :
    Commute (quadratic s c a b) x :=
  ((Subalgebra.mem_center_iff.1 (quadratic_mem_center s c a b)) x).symm

/-- **The Leibniz rule for a pair of generators.** -/
theorem contractLeft_ι_mul_ι_mul (u v : M) (x : ExteriorAlgebra R M) :
    CliffordAlgebra.contractLeft d (ι R u * ι R v * x) =
      CliffordAlgebra.contractLeft d (ι R u * ι R v) * x +
        ι R u * ι R v * CliffordAlgebra.contractLeft d x := by
  have h1 : CliffordAlgebra.contractLeft d (ι R u * ι R v) = d u • ι R v - d v • ι R u := by
    rw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι, ← Algebra.commutes,
      ← Algebra.smul_def]
  rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul, h1]
  simp only [mul_sub, smul_mul_assoc, mul_smul_comm, sub_mul, mul_assoc]
  abel

/-- **The Leibniz rule for a quadratic element.** -/
theorem contractLeft_quadratic_mul (s : Finset κ) (c : κ → R) (a b : κ → M)
    (x : ExteriorAlgebra R M) :
    CliffordAlgebra.contractLeft d (quadratic s c a b * x) =
      CliffordAlgebra.contractLeft d (quadratic s c a b) * x +
        quadratic s c a b * CliffordAlgebra.contractLeft d x := by
  simp only [quadratic, sum_mul, map_sum, smul_mul_assoc, map_smul, contractLeft_ι_mul_ι_mul,
    smul_add, sum_add_distrib]

/-- **Derivatives of powers of a quadratic element.** -/
theorem contractLeft_pow_mul (s : Finset κ) (c : κ → R) (a b : κ → M) (n : ℕ)
    (x : ExteriorAlgebra R M) :
    CliffordAlgebra.contractLeft d (quadratic s c a b ^ (n + 1) * x) =
      (n + 1 : ℕ) • (CliffordAlgebra.contractLeft d (quadratic s c a b) *
        quadratic s c a b ^ n * x) + quadratic s c a b ^ (n + 1) *
          CliffordAlgebra.contractLeft d x := by
  set S := quadratic s c a b
  set D := CliffordAlgebra.contractLeft d S
  induction n with
  | zero => simp [S, D, contractLeft_quadratic_mul]
  | succ n ih =>
    have hc : S * D = D * S := commute_quadratic s c a b D
    have e : S * (D * S ^ n * x) = D * S ^ (n + 1) * x := by
      rw [← mul_assoc, ← mul_assoc, hc, mul_assoc D S, ← pow_succ']
    rw [pow_succ' S (n + 1), mul_assoc, contractLeft_quadratic_mul, ih, mul_add, mul_smul_comm, e,
      ← mul_assoc S (S ^ (n + 1)), ← pow_succ', succ_nsmul _ (n + 1)]
    simp only [mul_assoc]
    abel

variable [Module ℚ (ExteriorAlgebra R M)]

theorem rat_smul_mul (q : ℚ) (x y : ExteriorAlgebra R M) : (q • x) * y = q • (x * y) :=
  map_rat_smul (AddMonoidHom.mulRight y) q x

theorem mul_rat_smul (q : ℚ) (x y : ExteriorAlgebra R M) : x * (q • y) = q • (x * y) :=
  map_rat_smul (AddMonoidHom.mulLeft x) q y

/-- **The derivative of `e^S`** for a quadratic `S`: `∂(e^S x) = (∂S) e^S x + e^S ∂x`. -/
theorem contractLeft_exp_mul (s : Finset κ) (c : κ → R) (a b : κ → M)
    (x : ExteriorAlgebra R M) :
    CliffordAlgebra.contractLeft d (IsNilpotent.exp (quadratic s c a b) * x) =
      CliffordAlgebra.contractLeft d (quadratic s c a b) * IsNilpotent.exp (quadratic s c a b) *
        x + IsNilpotent.exp (quadratic s c a b) * CliffordAlgebra.contractLeft d x := by
  set S := quadratic s c a b
  set D := CliffordAlgebra.contractLeft d S
  obtain ⟨N, hN⟩ := isNilpotent_sum_smul_ι_mul_ι s c a b
  have hN0 : S ^ N = 0 := hN
  have hN1 : S ^ (N + 1) = 0 := by rw [pow_succ, hN0, zero_mul]
  have hterm : ∀ n : ℕ, ((n + 1).factorial : ℚ)⁻¹ •
      CliffordAlgebra.contractLeft d (S ^ (n + 1) * x) =
      (n.factorial : ℚ)⁻¹ • (D * S ^ n * x) +
        ((n + 1).factorial : ℚ)⁻¹ • (S ^ (n + 1) * CliffordAlgebra.contractLeft d x) := by
    intro n
    rw [contractLeft_pow_mul, smul_add]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have lhs : CliffordAlgebra.contractLeft d (IsNilpotent.exp S * x) =
      ∑ n ∈ range N, (n.factorial : ℚ)⁻¹ • (D * S ^ n * x) +
        (∑ n ∈ range N, ((n + 1).factorial : ℚ)⁻¹ •
          (S ^ (n + 1) * CliffordAlgebra.contractLeft d x) +
          CliffordAlgebra.contractLeft d x) := by
    rw [IsNilpotent.exp_eq_sum hN1, sum_mul, map_sum, sum_range_succ']
    simp only [rat_smul_mul, map_rat_smul, hterm, sum_add_distrib, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_smul, pow_zero, one_mul]
    abel
  have rhs : D * IsNilpotent.exp S * x + IsNilpotent.exp S * CliffordAlgebra.contractLeft d x =
      ∑ n ∈ range N, (n.factorial : ℚ)⁻¹ • (D * S ^ n * x) +
        (∑ n ∈ range N, ((n + 1).factorial : ℚ)⁻¹ •
          (S ^ (n + 1) * CliffordAlgebra.contractLeft d x) +
          CliffordAlgebra.contractLeft d x) := by
    have r1 : D * IsNilpotent.exp S * x = ∑ n ∈ range N, (n.factorial : ℚ)⁻¹ • (D * S ^ n * x) := by
      rw [IsNilpotent.exp_eq_sum hN0, mul_sum, sum_mul]
      simp only [mul_rat_smul, rat_smul_mul]
    have r2 : IsNilpotent.exp S * CliffordAlgebra.contractLeft d x =
        ∑ n ∈ range N, ((n + 1).factorial : ℚ)⁻¹ •
          (S ^ (n + 1) * CliffordAlgebra.contractLeft d x) + CliffordAlgebra.contractLeft d x := by
      rw [IsNilpotent.exp_eq_sum hN1, sum_mul, sum_range_succ']
      simp only [rat_smul_mul, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
        one_mul]
    rw [r1, r2]
  rw [lhs, rhs]

/-- **The derivative of `e^{-S}`**: `∂(e^{-S} x) = -(∂S) e^{-S} x + e^{-S} ∂x`. -/
theorem contractLeft_exp_neg_mul (s : Finset κ) (c : κ → R) (a b : κ → M)
    (x : ExteriorAlgebra R M) :
    CliffordAlgebra.contractLeft d (IsNilpotent.exp (-quadratic s c a b) * x) =
      -(CliffordAlgebra.contractLeft d (quadratic s c a b) *
        IsNilpotent.exp (-quadratic s c a b) * x) +
        IsNilpotent.exp (-quadratic s c a b) * CliffordAlgebra.contractLeft d x := by
  have hneg : -quadratic s c a b = quadratic s (fun k ↦ -c k) a b := by
    simp [quadratic, neg_smul, sum_neg_distrib]
  rw [hneg, contractLeft_exp_mul, ← hneg, map_neg, neg_mul, neg_mul]

variable {I : Type*} [Fintype I] [LinearOrder I] (B : Basis I R M)

/-- **The fermionic Schwinger–Dyson identity** ([M] Proposition 12.2): for a quadratic action
`S`, inserting its derivative `∂S` in front of an integrand is integrating the derivative of the
integrand, `∫ (∂S) e^{-S} x = ∫ e^{-S} ∂x`. -/
theorem berezin_contractLeft_quadratic_mul_exp (s : Finset κ) (c : κ → R) (a b : κ → M)
    (x : ExteriorAlgebra R M) :
    berezin B (CliffordAlgebra.contractLeft d (quadratic s c a b) *
      IsNilpotent.exp (-quadratic s c a b) * x) =
      berezin B (IsNilpotent.exp (-quadratic s c a b) * CliffordAlgebra.contractLeft d x) := by
  have h := berezin_contractLeft B d (IsNilpotent.exp (-quadratic s c a b) * x)
  rw [contractLeft_exp_neg_mul, map_add, map_neg] at h
  exact neg_add_eq_zero.1 h

end ExteriorAlgebra
