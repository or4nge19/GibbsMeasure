/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.LandauWard

/-!
# The kernel form of the Ward identity of a bond constraint

`Matrix.forall_mulVec_eq_zero_of_mul_mul_mul_eq_zero`: if `Q (D g R) = 0`, `g M = 1` and `R`
fixes `ker (Q' g)`, then `Q' v = 0 → Q (D v) = 0` (the converse of
`Matrix.mul_mul_mul_eq_zero_of_forall_mulVec`).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {ι σ ς κ K : Type*} [Fintype ι] [Fintype σ] [CommRing K]
  {D : Matrix ι σ K} {Q' : Matrix ς σ K} {g R M : Matrix σ σ K} {Q : Matrix κ ι K}

/-- If `Q (D g R) = 0`, `g M = 1` and `R` fixes `ker (Q' g)`, then `Q (D v) = 0` for
`Q' v = 0`. -/
theorem forall_mulVec_eq_zero_of_mul_mul_mul_eq_zero [DecidableEq σ] (hgM : g * M = 1)
    (hR : ∀ y, Q' *ᵥ (g *ᵥ y) = 0 → R *ᵥ y = y) (hQDgR : Q * (D * g * R) = 0) {v : σ → K}
    (hv : Q' *ᵥ v = 0) : Q *ᵥ (D *ᵥ v) = 0 := by
  have hy : g *ᵥ (M *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hgM, Matrix.one_mulVec]
  have hRy : R *ᵥ (M *ᵥ v) = M *ᵥ v := hR _ (by rw [hy, hv])
  have e : (Q * (D * g * R)) *ᵥ (M *ᵥ v) = Q *ᵥ (D *ᵥ v) := by
    simp only [← Matrix.mulVec_mulVec, hRy, hy]
  rw [← e, hQDgR, Matrix.zero_mulVec]

end Matrix

/-! ### Axiom guards -/

/-- info:
'Matrix.forall_mulVec_eq_zero_of_mul_mul_mul_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.forall_mulVec_eq_zero_of_mul_mul_mul_eq_zero
