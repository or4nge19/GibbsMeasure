/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.DensityIdentity

/-!
# The rescaling of the legs under the evaluation homomorphism

[NL1, §9]: the evaluation `ev` of a polynomial in the old generators at the fine fields is the
evaluation `ev'` at the outgoing fields after the block scaling `S_L`, `ev = ev' S_L`, where `S_L`
scales the ordinary legs by `L⁻¹` and the pair (Hölder) legs by `L^{-1-α}`. Algebraically: the
evaluation matrix `evalMatrix H δ = fromCols Hᵀ (δ H)ᵀ` of the fields `H` (ordinary legs) and their
Hölder quotients `δ H` (pair legs) turns a scaling of the fields by `c` and of the Hölder quotients
by `d` into the diagonal scaling `legScaling c d` of the legs, ordinary legs by `c` and pair legs by
`c d`:

* `evalMatrix_smul_smul`: `evalMatrix (c H) (d δ) = evalMatrix H δ · legScaling c d`;
* `pairMap_evalMatrix_smul_smul`, `map_pairMap_evalMatrix_smul_smul`: the evaluation homomorphism
  at the scaled fields is the evaluation at the fields after the leg scaling,
  `ev_{cH, dδ} = ev_{H, δ} ∘ S`, `S = pairMap (legScaling c d) (legScaling c d)`, on the generators
  and on the exterior algebra.

With `c = L⁻¹` (the field of a fine site is `L⁻¹` times the field at the scaled site) and
`d = L^{-α}` (the Hölder quotient of a fine pair is `L^{-α}` times that of the scaled pair) this is
`S_L` (`legScaling_inv_rpow`). The identification of the fine fields of the evaluated block step
with the scaled outgoing fields is not part of this file.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §9, proof of
  thm:rgnl-current-step (`ev = ev' S_L`).
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AffineSignedPerm

variable {V C Q : Type*} [Fintype V] [Fintype C] [Fintype Q] [DecidableEq C] [DecidableEq Q]

/-- **The leg scaling**: ordinary legs `C` by `c`, pair legs `Q` by `c d`. -/
def legScaling (c d : ℂ) : Matrix (C ⊕ Q) (C ⊕ Q) ℂ :=
  diagonal (Sum.elim (fun _ ↦ c) fun _ ↦ c * d)

omit [Fintype V] in
/-- **Scaled fields and Hölder quotients are scaled legs**:
`evalMatrix (c H) (d δ) = evalMatrix H δ · legScaling c d`. -/
theorem evalMatrix_smul_smul (c d : ℂ) (H : Matrix C V ℂ) (δ : Matrix Q C ℂ) :
    evalMatrix (c • H) (d • δ) = evalMatrix H δ * legScaling c d := by
  ext v (i | q)
  · simp [evalMatrix, legScaling, fromCols_apply_inl, mul_comm]
  · simp only [evalMatrix, legScaling, fromCols_apply_inr, transpose_apply, mul_diagonal,
      Sum.elim_inr]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring

variable [LinearOrder V] [LinearOrder (C ⊕ Q)]

omit [Fintype V] in
/-- **The evaluation at scaled fields is the evaluation after the leg scaling**
([NL1, §9], `ev = ev' S_L`), on the generators. -/
theorem pairMap_evalMatrix_smul_smul [Finite V] (c d : ℂ) (H H' : Matrix C V ℂ)
    (δ δ' : Matrix Q C ℂ) :
    pairMap (evalMatrix (c • H) (d • δ)) (evalMatrix (c • H') (d • δ')) =
      pairMap (evalMatrix H δ) (evalMatrix H' δ') ∘ₗ
        pairMap (legScaling c d) (legScaling c d) := by
  rw [pairMap_comp_pairMap, evalMatrix_smul_smul, evalMatrix_smul_smul]

omit [Fintype V] in
/-- **The evaluation homomorphism at scaled fields** factors through the leg scaling on the exterior
algebra ([NL1, §9], `ev = ev' S_L`). -/
theorem map_pairMap_evalMatrix_smul_smul [Finite V] (c d : ℂ) (H H' : Matrix C V ℂ)
    (δ δ' : Matrix Q C ℂ)
    (y : ExteriorAlgebra ℂ ((C ⊕ Q) ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra.map (pairMap (evalMatrix (c • H) (d • δ)) (evalMatrix (c • H') (d • δ'))) y =
      ExteriorAlgebra.map (pairMap (evalMatrix H δ) (evalMatrix H' δ'))
        (ExteriorAlgebra.map (pairMap (legScaling c d) (legScaling c d)) y) := by
  rw [pairMap_evalMatrix_smul_smul, ← map_map_apply]

omit [Fintype V] [LinearOrder V] [LinearOrder (C ⊕ Q)] [Fintype C] [Fintype Q] in
/-- **The block scaling `S_L`**: with `c = L⁻¹` and `d = L^{-α}` the leg scaling multiplies the
ordinary legs by `L⁻¹` and the pair legs by `L^{-1-α}`. -/
theorem legScaling_inv_rpow {L : ℝ} (hL : 0 < L) (α : ℝ) :
    legScaling (C := C) (Q := Q) ((L : ℂ)⁻¹) ((L ^ (-α) : ℝ) : ℂ) =
      diagonal (Sum.elim (fun _ ↦ ((L ^ (-1 : ℝ) : ℝ) : ℂ)) fun _ ↦ ((L ^ (-1 - α) : ℝ) : ℂ)) := by
  rw [legScaling]
  congr 1
  funext x
  rcases x with x | x
  · simp only [Sum.elim_inl]
    rw [Real.rpow_neg_one, Complex.ofReal_inv]
  · simp only [Sum.elim_inr]
    rw [show -1 - α = -1 + -α by ring, Real.rpow_add hL, Real.rpow_neg_one, Complex.ofReal_mul,
      Complex.ofReal_inv]

end AffineSignedPerm
