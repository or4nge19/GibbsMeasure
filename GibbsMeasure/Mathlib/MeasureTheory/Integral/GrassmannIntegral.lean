/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The Grassmann functional on non-scalar integrands

For a measure `μ` on bosonic configurations `x`, a quadratic fermion action `S x` in a Grassmann
algebra over `ℂ` and a Grassmann-valued integrand `G x`, the **Grassmann functional** is
`Z[G] = ∫ dμ(x) ∫ dψ e^{-S x} G x` (`grassmannIntegral`), the Berezin integral of the
Boltzmann-weighted integrand followed by the bosonic integral. On scalar integrands it is the
integral of the Berezin integral of `e^{-S}`, a determinant (`berezin_exp_gaussian`).

## Main results

* `commute_exp_neg_quadratic`: the fermionic Boltzmann factor is central.
* `grassmannIntegral_add`, `grassmannIntegral_smul`: linearity.
* `grassmannIntegral_contractLeft`: **the exact fermion replacement** ([M] Proposition 12.2): for
  every bounded bosonic factor `Φ`, `Z[Φ (∂S) G] = Z[Φ ∂G]`.

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: Definition
  2.11, Proposition 12.2.
-/

@[expose] public section

open MeasureTheory Module

namespace ExteriorAlgebra

variable {R M κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module ℚ (ExteriorAlgebra R M)]

/-- **The Boltzmann factor `e^{-S}` of a quadratic action is central.** -/
theorem commute_exp_neg_quadratic (s : Finset κ) (c : κ → R) (a b : κ → M)
    (y : ExteriorAlgebra R M) : Commute (IsNilpotent.exp (-quadratic s c a b)) y := by
  obtain ⟨N, hN⟩ := isNilpotent_sum_smul_ι_mul_ι s c a b
  have hN' : (-quadratic s c a b) ^ N = 0 := by
    rw [neg_pow, show quadratic s c a b ^ N = 0 from hN, mul_zero]
  rw [IsNilpotent.exp_eq_sum hN']
  refine Commute.sum_left _ _ _ fun i _ ↦ ?_
  have hc : Commute ((-quadratic s c a b) ^ i) y :=
    ((commute_quadratic s c a b y).neg_left).pow_left i
  change (_ • _) * y = y * (_ • _)
  rw [rat_smul_mul, mul_rat_smul, hc.eq]

end ExteriorAlgebra

namespace MeasureTheory

variable {X M I κ : Type*} [MeasurableSpace X] [AddCommGroup M] [Module ℂ M]
  [Module ℚ (ExteriorAlgebra ℂ M)] [Fintype I] [LinearOrder I]

/-- **The Grassmann functional** `Z[G] = ∫ dμ(x) ∫ dψ e^{-S x} G x`. -/
noncomputable def grassmannIntegral (μ : Measure X) (B : Basis I ℂ M)
    (S G : X → ExteriorAlgebra ℂ M) : ℂ :=
  ∫ x, ExteriorAlgebra.berezin B (IsNilpotent.exp (-S x) * G x) ∂μ

variable {μ : Measure X} {B : Basis I ℂ M} {S : X → ExteriorAlgebra ℂ M}

theorem grassmannIntegral_add {G G' : X → ExteriorAlgebra ℂ M}
    (hG : Integrable (fun x ↦ ExteriorAlgebra.berezin B (IsNilpotent.exp (-S x) * G x)) μ)
    (hG' : Integrable (fun x ↦ ExteriorAlgebra.berezin B (IsNilpotent.exp (-S x) * G' x)) μ) :
    grassmannIntegral μ B S (G + G') = grassmannIntegral μ B S G + grassmannIntegral μ B S G' := by
  simp only [grassmannIntegral, Pi.add_apply, mul_add, map_add]
  exact integral_add hG hG'

theorem grassmannIntegral_smul (r : ℂ) (G : X → ExteriorAlgebra ℂ M) :
    grassmannIntegral μ B S (r • G) = r * grassmannIntegral μ B S G := by
  simp only [grassmannIntegral, Pi.smul_apply, mul_smul_comm, map_smul, smul_eq_mul]
  exact integral_const_mul r _

/-- **The exact fermion replacement** ([M] Proposition 12.2): for a quadratic action whose
coefficients depend on the bosonic configuration, and every bosonic factor `Φ`, inserting the
derivative `∂S` of the action in front of the integrand is differentiating the integrand:
`Z[Φ (∂S) G] = Z[Φ ∂G]`. -/
theorem grassmannIntegral_contractLeft (d : Module.Dual ℂ M) (s : Finset κ) (c : X → κ → ℂ)
    (a b : κ → M) (Φ : X → ℂ) (G : X → ExteriorAlgebra ℂ M) :
    grassmannIntegral μ B (fun x ↦ ExteriorAlgebra.quadratic s (c x) a b)
        (fun x ↦ Φ x • (CliffordAlgebra.contractLeft d (ExteriorAlgebra.quadratic s (c x) a b) *
          G x)) =
      grassmannIntegral μ B (fun x ↦ ExteriorAlgebra.quadratic s (c x) a b)
        (fun x ↦ Φ x • CliffordAlgebra.contractLeft d (G x)) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [mul_smul_comm, map_smul]
  congr 1
  rw [← mul_assoc, (ExteriorAlgebra.commute_exp_neg_quadratic s (c x) a b _).eq]
  exact ExteriorAlgebra.berezin_contractLeft_quadratic_mul_exp d B s (c x) a b (G x)

end MeasureTheory
