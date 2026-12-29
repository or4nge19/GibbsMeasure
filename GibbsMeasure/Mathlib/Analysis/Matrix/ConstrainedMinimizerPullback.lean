/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedGreenElimination

/-!
# The constrained minimiser of the pulled form of a Ward identity with a defect

Let `T = F + Bᴴ B + Qᴴ W Q` be positive definite with `Q T⁻¹ Qᴴ` invertible, and let
`A : Matrix ι σ 𝕜` satisfy `B A = R`, `Q A = 0`, `R B = B`, `Rᴴ = R`. With
`H = constrainedMinimizer T⁻¹ Q`, `K = (1 - H Q) T⁻¹`, the defect `F A` and
`Θ = Aᴴ (F A) - (F A)ᴴ K (F A)`, the pulled form `T_π = Πᴴ F Π + Bᴴ B + Qᴴ W Q`, `Π = 1 - A B`,
is positive definite (`Matrix.PosDef.conjTranspose_mul_mul_add_of_mul_eq`) and its effective form
on the range of `Qᴴ` is `(Q T_π⁻¹ Qᴴ)⁻¹ = (Q T⁻¹ Qᴴ)⁻¹ + Hᴴ (F A) N (F A)ᴴ H` for every `N` with
`(R - Θ) N = R` (`Matrix.inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect`).

* `Matrix.constrainedMinimizer_inv_conjTranspose_mul_mul_add_eq_of_wardDefect`: the constrained
  minimiser of `T_π` is the doubly constrained minimiser of `T`:
  `constrainedMinimizer T_π⁻¹ Q = H + (A - K (F A)) N (F A)ᴴ H`. A solution of the minimisation
  under the constraints `Q h = β` and `B h = 0` with the form `F` is thus written through the
  objects of `T` alone, with the defect `F A` and the inverse `N` on the range of `R`.
* `Matrix.PosDef.constrainedMinimizer_pullbackGaugeForm_eq_of_landau`: the same at the Landau
  data `(D, Q', a', g, R)`, `A = D g R`, `B = R Dᴴ`: the constrained minimiser of the gauge-fixed
  pulled-back form `Πᴴ F Π + D R Dᴴ + Qᴴ W Q`, `Π = 1 - D g R Dᴴ`.

At `F A = 0` the two minimisers agree.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {ι σ κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype κ]
  [DecidableEq κ] [RCLike 𝕜]

/-- **The constrained minimiser of the pulled form**: let `T = F + Bᴴ B + Qᴴ W Q` be positive
definite, `Q T⁻¹ Qᴴ` invertible, `B A = R`, `Q A = 0`, `R B = B` and `Rᴴ = R`; put
`H = constrainedMinimizer T⁻¹ Q`, `K = (1 - H Q) T⁻¹` and `Θ = Aᴴ (F A) - (F A)ᴴ K (F A)`. For
every `N` with `(R - Θ) N = R`, the pulled form `T_π = (1 - A B)ᴴ F (1 - A B) + Bᴴ B + Qᴴ W Q`
has `constrainedMinimizer T_π⁻¹ Q = H + (A - K (F A)) N (F A)ᴴ H`. Proof: the right side `M` has
`Q M = 1`, `B M = 0` (`Matrix.mul_constrainedMinimizer_add_of_wardDefect`), so `(1 - A B) M = M`;
with `T_π = (1 - A B)ᴴ T (1 - A B) + Bᴴ B` (`Matrix.conjTranspose_mul_mul_add_eq_of_mul_eq`),
`(1 - A B)ᴴ Qᴴ = Qᴴ`, `(1 - A B)ᴴ Bᴴ = 0` and
`Matrix.mul_constrainedMinimizer_inv_add_eq_of_wardDefect`: `T_π M = Qᴴ Λ`,
`Λ = (Q T⁻¹ Qᴴ)⁻¹ + Hᴴ (F A) N (F A)ᴴ H = (Q T_π⁻¹ Qᴴ)⁻¹`
(`Matrix.inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect`); hence
`constrainedMinimizer T_π⁻¹ Q = T_π⁻¹ Qᴴ Λ = M`. The hypotheses are those of
`Matrix.inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect`; they hold jointly, with a nonzero
defect and a nonzero correction of the effective form, in
`Matrix.inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect_witness`. -/
theorem constrainedMinimizer_inv_conjTranspose_mul_mul_add_eq_of_wardDefect {T F : Matrix ι ι 𝕜}
    (hT : T.PosDef) {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜} {W : Matrix κ κ 𝕜}
    {A : Matrix ι σ 𝕜} {R N : Matrix σ σ 𝕜} (hTF : T = F + Bᴴ * B + Qᴴ * W * Q)
    (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) (hBA : B * A = R) (hQA : Q * A = 0) (hRB : R * B = B)
    (hRh : Rᴴ = R)
    (hN : (R - (Aᴴ * (F * A) - (F * A)ᴴ * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) *
      (F * A))) * N = R) :
    constrainedMinimizer ((1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q)⁻¹ Q =
      constrainedMinimizer T⁻¹ Q + (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ *
        (F * A)) * N * (F * A)ᴴ * constrainedMinimizer T⁻¹ Q := by
  have hTu : IsUnit T.det := (isUnit_iff_isUnit_det T).1 hT.isUnit
  have hTh : Tᴴ = T := hT.isHermitian.eq
  have hπu : IsUnit ((1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q).det :=
    (isUnit_iff_isUnit_det _).1 (hT.conjTranspose_mul_mul_add_of_mul_eq hTF hBA hQA hRB).isUnit
  obtain ⟨-, hBM, -⟩ :=
    mul_constrainedMinimizer_add_of_wardDefect hTu hTh hTF hS hBA hQA hRB hRh hN
  have hBP : B * (1 - A * B) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hBA, hRB, sub_self]
  have hQP : Q * (1 - A * B) = Q := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQA, Matrix.zero_mul, sub_zero]
  have hPB : (1 - A * B)ᴴ * Bᴴ = 0 := by
    rw [← conjTranspose_mul, hBP, conjTranspose_zero]
  have hPQ : (1 - A * B)ᴴ * Qᴴ = Qᴴ := by
    rw [← conjTranspose_mul, hQP]
  have hPM : (1 - A * B) * (constrainedMinimizer T⁻¹ Q + (A - (1 - constrainedMinimizer T⁻¹ Q *
      Q) * T⁻¹ * (F * A)) * N * (F * A)ᴴ * constrainedMinimizer T⁻¹ Q) =
      constrainedMinimizer T⁻¹ Q + (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ *
        (F * A)) * N * (F * A)ᴴ * constrainedMinimizer T⁻¹ Q := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc A B, hBM, Matrix.mul_zero, sub_zero]
  have a1 : (1 - A * B)ᴴ * T * (1 - A * B) * (constrainedMinimizer T⁻¹ Q +
      (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (F * A)) * N * (F * A)ᴴ *
        constrainedMinimizer T⁻¹ Q) =
      (1 - A * B)ᴴ * (T * (constrainedMinimizer T⁻¹ Q +
        (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (F * A)) * N * (F * A)ᴴ *
          constrainedMinimizer T⁻¹ Q)) := by
    rw [Matrix.mul_assoc _ (1 - A * B), hPM, Matrix.mul_assoc]
  have a2 : Bᴴ * B * (constrainedMinimizer T⁻¹ Q +
      (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (F * A)) * N * (F * A)ᴴ *
        constrainedMinimizer T⁻¹ Q) = 0 := by
    rw [Matrix.mul_assoc, hBM, Matrix.mul_zero]
  have a3 : (1 - A * B)ᴴ * (T * (constrainedMinimizer T⁻¹ Q +
      (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (F * A)) * N * (F * A)ᴴ *
        constrainedMinimizer T⁻¹ Q)) =
      Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ + (constrainedMinimizer T⁻¹ Q)ᴴ * (F * A) * N * (F * A)ᴴ *
        constrainedMinimizer T⁻¹ Q) := by
    rw [mul_constrainedMinimizer_inv_add_eq_of_wardDefect hTu hTh N hTF hBA hQA hRB hRh,
      Matrix.mul_add, ← Matrix.mul_assoc (1 - A * B)ᴴ Qᴴ, hPQ, ← Matrix.mul_assoc (1 - A * B)ᴴ Bᴴ,
      hPB, Matrix.zero_mul, add_zero]
  have hπM : ((1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q) *
      (constrainedMinimizer T⁻¹ Q + (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ *
        (F * A)) * N * (F * A)ᴴ * constrainedMinimizer T⁻¹ Q) =
      Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ + (constrainedMinimizer T⁻¹ Q)ᴴ * (F * A) * N * (F * A)ᴴ *
        constrainedMinimizer T⁻¹ Q) := by
    rw [conjTranspose_mul_mul_add_eq_of_mul_eq W hBA hQA hRB, ← hTF, Matrix.add_mul, a1, a2,
      add_zero, a3]
  have hΛ := inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect hT hTF hS hBA hQA hRB hRh hN
  rw [constrainedMinimizer, Matrix.mul_assoc, hΛ, ← hπM, ← Matrix.mul_assoc,
    nonsing_inv_mul _ hπu, Matrix.one_mul]

/-- **The constrained minimiser of the gauge-fixed pulled-back form**: for the Landau data
`(D, Q', a', g, R)` (`(Dᴴ D + Q'ᴴ a' Q') g = 1`, `Q' g R = 0`, `R` a Hermitian projection), a
constraint `Q` killing the gauge directions of `ker Q'`, `T = F + D R Dᴴ + Qᴴ W Q` positive
definite, `Q T⁻¹ Qᴴ` invertible, `P = D g R`, `H = constrainedMinimizer T⁻¹ Q`,
`K = (1 - H Q) T⁻¹` and `Θ = Pᴴ (F P) - (F P)ᴴ K (F P)`: for every `N` with `(R - Θ) N = R`,
the form `T_F = Πᴴ F Π + D R Dᴴ + Qᴴ W Q`, `Π = 1 - D g R Dᴴ`, has
`constrainedMinimizer T_F⁻¹ Q = H + (P - K (F P)) N (F P)ᴴ H`. This is
`Matrix.constrainedMinimizer_inv_conjTranspose_mul_mul_add_eq_of_wardDefect` at `A = P`,
`B = R Dᴴ`. Such an `N` exists
(`Matrix.PosDef.inv_mul_inv_pullbackGaugeForm_mul_conjTranspose_eq_of_landau`); the hypotheses
hold jointly, with such an `N`, in `Matrix.PosDef.inv_pullbackGaugeForm_eq_of_landau_witness`. -/
theorem PosDef.constrainedMinimizer_pullbackGaugeForm_eq_of_landau [DecidableEq σ] {ς : Type*}
    [Fintype ς] {D : Matrix ι σ 𝕜} {Q' : Matrix ς σ 𝕜} {a' : Matrix ς ς 𝕜} {g R : Matrix σ σ 𝕜}
    {Q : Matrix κ ι 𝕜} (hg : (Dᴴ * D + Q'ᴴ * a' * Q') * g = 1) (hQ'gR : Q' * g * R = 0)
    (hRR : R * R = R) (hRh : Rᴴ = R) (hQD : ∀ v, Q' *ᵥ v = 0 → Q *ᵥ (D *ᵥ v) = 0)
    {F T : Matrix ι ι 𝕜} {W : Matrix κ κ 𝕜} (hTF : T = F + D * R * Dᴴ + Qᴴ * W * Q)
    (hT : T.PosDef) (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) {N : Matrix σ σ 𝕜}
    (hN : (R - ((D * g * R)ᴴ * (F * (D * g * R)) - (F * (D * g * R))ᴴ *
      ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) * (F * (D * g * R)))) * N = R) :
    constrainedMinimizer ((1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) + D * R * Dᴴ +
        Qᴴ * W * Q)⁻¹ Q =
      constrainedMinimizer T⁻¹ Q + (D * g * R - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ *
        (F * (D * g * R))) * N * (F * (D * g * R))ᴴ * constrainedMinimizer T⁻¹ Q := by
  have hBA : R * Dᴴ * (D * g * R) = R := by
    have e : R * Dᴴ * (D * g * R) = R * (Dᴴ * D * g * R) := by simp only [Matrix.mul_assoc]
    rw [e, conjTranspose_mul_mul_mul_eq_of_landau hg hQ'gR, hRR]
  have hQA : Q * (D * g * R) = 0 := mul_mul_mul_eq_zero_of_forall_mulVec hQ'gR hQD
  have hRB : R * (R * Dᴴ) = R * Dᴴ := by rw [← Matrix.mul_assoc, hRR]
  have hAB : D * g * R * (R * Dᴴ) = D * g * R * Dᴴ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (D * g) R R, hRR]
  have hBB : (R * Dᴴ)ᴴ * (R * Dᴴ) = D * R * Dᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hRh, ← Matrix.mul_assoc,
      Matrix.mul_assoc D R R, hRR]
  have hTF' : T = F + (R * Dᴴ)ᴴ * (R * Dᴴ) + Qᴴ * W * Q := by rw [hBB]; exact hTF
  have h := constrainedMinimizer_inv_conjTranspose_mul_mul_add_eq_of_wardDefect hT hTF' hS hBA
    hQA hRB hRh hN
  rwa [hAB, hBB] at h

end Matrix

/-- info:
'Matrix.constrainedMinimizer_inv_conjTranspose_mul_mul_add_eq_of_wardDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.constrainedMinimizer_inv_conjTranspose_mul_mul_add_eq_of_wardDefect

/-- info:
'Matrix.PosDef.constrainedMinimizer_pullbackGaugeForm_eq_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.PosDef.constrainedMinimizer_pullbackGaugeForm_eq_of_landau
