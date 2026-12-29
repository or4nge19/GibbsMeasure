/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.Exponential

/-!
# The argument of a product of commuting unitaries

* `Unitary.commute_coe_argSelfAdjoint`: the argument of a unitary `u` commutes with every element
  commuting with `u` (and so with `u⋆ = u⁻¹`), by the continuous functional calculus;
* `Unitary.argSelfAdjoint_mul_of_commute`: **for commuting unitaries `u`, `v` near `1`,
  `arg (u v) = arg u + arg v`** as soon as `‖arg u‖ + ‖arg v‖ < π`: the arguments commute, so
  `exp (i (arg u + arg v)) = u v`, and the argument inverts the exponential on the ball of
  radius `π` (`argSelfAdjoint_expUnitary`).

Searched: Mathlib at the pin (`argSelfAdjoint_expUnitary`, `expUnitary_argSelfAdjoint`,
`Commute.expUnitary_add`, `Commute.cfc`); no argument of a product.
-/

@[expose] public section

open Complex selfAdjoint

namespace Unitary

variable {A : Type*} [CStarAlgebra A]

/-- A unitary commuting with `a` has its star commuting with `a`. -/
theorem commute_star_of_commute {u : unitary A} {a : A} (h : Commute (u : A) a) :
    Commute (star (u : A)) a := by
  have hu : star (u : A) * u = 1 := star_mul_self_of_mem u.2
  have hu' : (u : A) * star (u : A) = 1 := mul_star_self_of_mem u.2
  calc star (u : A) * a = star (u : A) * a * ((u : A) * star (u : A)) := by rw [hu', mul_one]
    _ = star (u : A) * (a * (u : A)) * star (u : A) := by noncomm_ring
    _ = star (u : A) * ((u : A) * a) * star (u : A) := by rw [h.eq]
    _ = a * star (u : A) := by rw [← mul_assoc, hu, one_mul]

/-- **The argument of a unitary commutes with what commutes with the unitary.** -/
theorem commute_coe_argSelfAdjoint {u : unitary A} {a : A} (h : Commute (u : A) a) :
    Commute (argSelfAdjoint u : A) a := by
  rw [argSelfAdjoint_coe]
  exact h.cfc (commute_star_of_commute h) _

/-- **The argument of a product of commuting unitaries near `1`**: if `u v = v u`, both are
within `2` of `1` and `‖arg u‖ + ‖arg v‖ < π`, then `arg (u v) = arg u + arg v`. -/
theorem argSelfAdjoint_mul_of_commute {u v : unitary A} (huv : Commute (u : A) (v : A))
    (hu : ‖(u - 1 : A)‖ < 2) (hv : ‖(v - 1 : A)‖ < 2)
    (hπ : ‖argSelfAdjoint u‖ + ‖argSelfAdjoint v‖ < Real.pi) :
    argSelfAdjoint (u * v) = argSelfAdjoint u + argSelfAdjoint v := by
  have hc : Commute (argSelfAdjoint u : A) (argSelfAdjoint v : A) :=
    (commute_coe_argSelfAdjoint (commute_coe_argSelfAdjoint huv.symm).symm)
  have he : expUnitary (argSelfAdjoint u + argSelfAdjoint v) = u * v := by
    rw [hc.expUnitary_add, expUnitary_argSelfAdjoint hu, expUnitary_argSelfAdjoint hv]
  rw [← he, argSelfAdjoint_expUnitary ((norm_add_le _ _).trans_lt hπ)]

end Unitary
