/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Tactic.NoncommRing

/-!
# Conjugation by a group acting through left multiplication

A group `G` acting on a monoid `A` with `IsScalarTower G A A` acts through the hom
`g ↦ g • 1` (`MonoidHom.smulOneHom`; Mathlib's `monoidHomEquivMulActionIsScalarTower`). Its
values are units, and `ConjAct.smulOneHom A : G →* ConjAct Aˣ` is the induced conjugation,
`g • a = (g • 1) a (g⁻¹ • 1)` in Mathlib's conjugation action of `Aˣ`. The instances are the
unitary group of a star monoid (`g • 1 = g`, `g⁻¹ • 1 = g⋆`), the units `Aˣ`, and their
subgroups; on the unitary group `g ↦ g • 1` is `Unitary.toUnits`
(`MonoidHom.toHomUnits_smulOneHom_unitary`). The norm of a conjugate is at most
`‖g • 1‖ ‖a‖ ‖g⁻¹ • 1‖` (`norm_smulOneHom_smul_le`), and the conjugate moves `a` by at most
`‖g • 1 - 1‖ ‖a‖ ‖g⁻¹ • 1‖ + ‖a‖ ‖g⁻¹ • 1 - 1‖` (`norm_smulOneHom_smul_sub_le`).
-/

@[expose] public section

namespace ConjAct

variable {G : Type*} (A : Type*) [Group G] [Monoid A] [MulAction G A] [IsScalarTower G A A]

/-- **Conjugation by a group acting through left multiplication**: `g ↦ g • 1` as a unit, in
Mathlib's conjugation action `ConjAct Aˣ`. -/
def smulOneHom : G →* ConjAct Aˣ :=
  ConjAct.toConjAct.toMonoidHom.comp (MonoidHom.smulOneHom : G →* A).toHomUnits

variable {A}

theorem ofConjAct_smulOneHom (g : G) : ((ofConjAct (smulOneHom A g) : Aˣ) : A) = g • 1 := rfl

theorem ofConjAct_smulOneHom_inv (g : G) :
    (((ofConjAct (smulOneHom A g))⁻¹ : Aˣ) : A) = g⁻¹ • 1 := by
  rw [← map_inv, ← map_inv, ofConjAct_smulOneHom]

theorem smulOneHom_smul (g : G) (a : A) :
    smulOneHom A g • a = g • (1 : A) * a * (g⁻¹ • (1 : A)) := by
  rw [units_smul_def, ofConjAct_smulOneHom, ofConjAct_smulOneHom_inv]

/-- On the units the conjugation is Mathlib's: `u • a = u a u⁻¹`. -/
@[simp]
theorem smulOneHom_units (u : Aˣ) : smulOneHom A u = toConjAct u := by
  refine ofConjAct.injective (Units.ext ?_)
  rw [ofConjAct_smulOneHom, ofConjAct_toConjAct, Units.smul_def, smul_eq_mul, mul_one]

/-- On the unitary group the conjugation is `u • a = u a u⋆`. -/
@[simp]
theorem smulOneHom_unitary_smul {A : Type*} [Monoid A] [StarMul A] (u : unitary A) (a : A) :
    smulOneHom A u • a = (u : A) * a * star (u : A) := by
  rw [smulOneHom_smul, ← Unitary.star_eq_inv, Submonoid.smul_def, Submonoid.smul_def,
    Unitary.coe_star, smul_eq_mul, smul_eq_mul, mul_one, mul_one]

/-- On the unitary group `g ↦ g • 1` is the inclusion `Unitary.toUnits` into the units. -/
theorem _root_.MonoidHom.toHomUnits_smulOneHom_unitary {A : Type*} [Monoid A] [StarMul A] :
    (MonoidHom.smulOneHom : unitary A →* A).toHomUnits = Unitary.toUnits :=
  MonoidHom.ext fun u ↦ Units.ext (by
    rw [MonoidHom.coe_toHomUnits, MonoidHom.smulOneHom_apply, Submonoid.smul_def, smul_eq_mul,
      mul_one, Unitary.val_toUnits_apply])

theorem norm_smulOneHom_smul_le {A : Type*} [NormedRing A] [MulAction G A] [IsScalarTower G A A]
    (g : G) (a : A) :
    ‖smulOneHom A g • a‖ ≤ ‖g • (1 : A)‖ * ‖a‖ * ‖g⁻¹ • (1 : A)‖ := by
  rw [smulOneHom_smul]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- The conjugate moves `a` by at most `‖g • 1 - 1‖ ‖a‖ ‖g⁻¹ • 1‖ + ‖a‖ ‖g⁻¹ • 1 - 1‖`, through
`g a g⁻¹ - a = (g - 1) a g⁻¹ + a (g⁻¹ - 1)`. -/
theorem norm_smulOneHom_smul_sub_le {A : Type*} [NormedRing A] [MulAction G A]
    [IsScalarTower G A A] (g : G) (a : A) :
    ‖smulOneHom A g • a - a‖ ≤
      ‖g • (1 : A) - 1‖ * ‖a‖ * ‖g⁻¹ • (1 : A)‖ + ‖a‖ * ‖g⁻¹ • (1 : A) - 1‖ := by
  have e : smulOneHom A g • a - a =
      (g • (1 : A) - 1) * a * (g⁻¹ • (1 : A)) + a * (g⁻¹ • (1 : A) - 1) := by
    rw [smulOneHom_smul]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

end ConjAct
