/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.PenaltySchur

/-!
# The penalty Schur complement with a weighted penalty

The penalty Schur complement `Matrix.penaltySchur A Q b = b - b² Q (A + b QᴴQ)⁻¹ Qᴴ` has a
scalar penalty `b ‖v - Q ψ‖²`. A weighted penalty `‖T (v - P ψ)‖²`, with a weight `W = Tᴴ T` on the
coarse fields (a weight depending on the block, as in the multiscale averaging), is, read at
`T v`, the coarse operator at the rescaled average `T P` and the penalty `1`:
`Tᴴ D T = W - W P (A + Pᴴ W P)⁻¹ Pᴴ W`; no second coarse operator is needed.
With `⟨u, w⟩ = star u ⬝ᵥ w`:

* `Matrix.penaltySchur_eq_of_add_eq`: if `A + b QᴴQ = F`, then
  `penaltySchur A Q b = b - b² Q F⁻¹ Qᴴ`;
* `Matrix.penaltySchur_mul_one`: for `Tᴴ T = W`,
  `penaltySchur A (T P) 1 = 1 - T (P (A + Pᴴ W P)⁻¹ Pᴴ) Tᴴ`;
* `Matrix.penaltySchur_sqrt_mul_one`: for a weight `W ≥ 0` and `T = CFC.sqrt W`,
  `penaltySchur A (T P) 1 = 1 - T (P (A + Pᴴ W P)⁻¹ Pᴴ) T`;
* `Matrix.re_star_dotProduct_one_sub_mul_mul_mulVec`: for `Tᴴ = T`,
  `Re ⟨v, (1 - T G T) v⟩ = Re ⟨v, v⟩ - Re ⟨T v, G T v⟩`.
-/

@[expose] public section

noncomputable section

open Finset RCLike

namespace Matrix

variable {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [RCLike 𝕜]

/-- **A penalized operator given in advance**: if `A + b QᴴQ = F`, then
`penaltySchur A Q b = b - b² Q F⁻¹ Qᴴ`. -/
theorem penaltySchur_eq_of_add_eq {A F : Matrix ι ι 𝕜} {Q : Matrix κ ι 𝕜} {b : ℝ}
    (hF : A + (b : 𝕜) • (Qᴴ * Q) = F) :
    penaltySchur A Q b = (b : 𝕜) • 1 - (b : 𝕜) ^ 2 • (Q * F⁻¹ * Qᴴ) := by
  rw [penaltySchur, hF]

/-- **The weighted penalty is the penalty `1` at the rescaled average**: for a factorisation
`Tᴴ T = W` of a weight on the coarse fields, `A + (T P)ᴴ (T P) = A + Pᴴ W P` and
`penaltySchur A (T P) 1 = 1 - T (P (A + Pᴴ W P)⁻¹ Pᴴ) Tᴴ`. -/
theorem penaltySchur_mul_one {A : Matrix ι ι 𝕜} {T W : Matrix κ κ 𝕜} (P : Matrix κ ι 𝕜)
    (hT : Tᴴ * T = W) :
    penaltySchur A (T * P) 1 = 1 - T * (P * (A + Pᴴ * W * P)⁻¹ * Pᴴ) * Tᴴ := by
  have hF : A + ((1 : ℝ) : 𝕜) • ((T * P)ᴴ * (T * P)) = A + Pᴴ * W * P := by
    rw [ofReal_one, one_smul, conjTranspose_mul, ← hT]
    simp only [Matrix.mul_assoc]
  rw [penaltySchur_eq_of_add_eq hF]
  simp only [ofReal_one, one_pow, one_smul, conjTranspose_mul, Matrix.mul_assoc]

open scoped MatrixOrder in
/-- **The weighted penalty at the square root of the weight**: for a weight `W ≥ 0` on the coarse
fields and `√W = CFC.sqrt W`, `penaltySchur A (√W P) 1 = 1 - √W (P (A + Pᴴ W P)⁻¹ Pᴴ) √W`. -/
theorem penaltySchur_sqrt_mul_one {A : Matrix ι ι 𝕜} {W : Matrix κ κ 𝕜} (P : Matrix κ ι 𝕜)
    (hW : 0 ≤ W) :
    penaltySchur A (CFC.sqrt W * P) 1 =
      1 - CFC.sqrt W * (P * (A + Pᴴ * W * P)⁻¹ * Pᴴ) * CFC.sqrt W := by
  have hsa : (CFC.sqrt W)ᴴ = CFC.sqrt W := by
    rw [← star_eq_conjTranspose]
    exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg W)).star_eq
  have hT : (CFC.sqrt W)ᴴ * CFC.sqrt W = W := by
    rw [hsa]
    exact CFC.sqrt_mul_sqrt_self W hW
  rw [penaltySchur_mul_one P hT, hsa]

/-- **The form of `1 - T G T`** for `Tᴴ = T`:
`Re ⟨v, (1 - T G T) v⟩ = Re ⟨v, v⟩ - Re ⟨T v, G (T v)⟩`. -/
theorem re_star_dotProduct_one_sub_mul_mul_mulVec {T G : Matrix κ κ 𝕜} (hT : Tᴴ = T)
    (v : κ → 𝕜) :
    re (star v ⬝ᵥ ((1 - T * G * T) *ᵥ v)) =
      re (star v ⬝ᵥ v) - re (star (T *ᵥ v) ⬝ᵥ (G *ᵥ (T *ᵥ v))) := by
  have h := star_dotProduct_conjTranspose_mulVec T v (G *ᵥ (T *ᵥ v))
  rw [hT] at h
  rw [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, ← mulVec_mulVec, ← mulVec_mulVec, h]

end Matrix

/-- info:
'Matrix.penaltySchur_eq_of_add_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchur_eq_of_add_eq

/-- info:
'Matrix.penaltySchur_mul_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchur_mul_one

/-- info:
'Matrix.re_star_dotProduct_one_sub_mul_mul_mulVec' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_star_dotProduct_one_sub_mul_mul_mulVec

/-- info:
'Matrix.penaltySchur_sqrt_mul_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchur_sqrt_mul_one
