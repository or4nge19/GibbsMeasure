/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedMinimizerPullback

/-!
# The doubly constrained Green operator of the pulled form of a Ward identity with a defect

Let `T = F + Bᴴ B + Qᴴ W Q` be positive definite with `Q T⁻¹ Qᴴ` invertible, and let
`A : Matrix ι σ 𝕜` satisfy `B A = R`, `Q A = 0`, `R B = B`, `Rᴴ = R` and `A R = A`. With
`H = constrainedMinimizer T⁻¹ Q`, `K = (1 - H Q) T⁻¹`, the defect `F A`,
`Θ = Aᴴ (F A) - (F A)ᴴ K (F A)` and `N` with `(R - Θ) N = R`, the pulled form
`T_π = Πᴴ F Π + Bᴴ B + Qᴴ W Q`, `Π = 1 - A B`, has the bond-constrained Green operator
`K_π = (1 - H_π Q) T_π⁻¹ = T_π⁻¹ - T_π⁻¹ Qᴴ (Q T_π⁻¹ Qᴴ)⁻¹ Q T_π⁻¹`,
`H_π = constrainedMinimizer T_π⁻¹ Q`, and

  `K_π - A Aᴴ = K - (A - K (F A)) N (Aᴴ - (F A)ᴴ K)`

(`Matrix.inv_conjTranspose_mul_mul_add_sub_eq_of_wardDefect`): the doubly constrained Green
operator of `T_π` on `ker Q ∩ ker B`, written through the objects of `T` alone, the sibling of
`Matrix.constrainedMinimizer_inv_conjTranspose_mul_mul_add_eq_of_wardDefect` for the minimiser.

* `Matrix.toEuclideanLin_one_sub_mul_apply_of_apply_eq_zero`,
  `Matrix.real_inner_toEuclideanLin_conjTranspose_mul_mul_eq_of_apply_eq`: `1 - A B` fixes `ker B`,
  and the forms `Pᴴ M P` and `M` agree on the vectors that `P` fixes;
* `Matrix.inv_conjTranspose_mul_mul_add_sub_eq_of_wardDefect_witness`: every hypothesis at once,
  with a nonzero defect, a nonzero correction `K (F A)` and `Θ ≠ 0`;
* `Matrix.PosDef.inv_pullbackGaugeForm_sub_eq_of_landau`: the same at the Landau data
  `(D, Q', a', g, R)`, `A = D g R`, `B = R Dᴴ`, for the gauge-fixed pulled-back form
  `Πᴴ F Π + D R Dᴴ + Qᴴ W Q`, `Π = 1 - D g R Dᴴ` (the matrix identity behind
  T. Bałaban, CMP 99 (1985), 389, (3.152)–(3.153), at a form `F` with a Ward defect).

At `F A = 0` both sides are `K - A Aᴴ` with `N = R`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix ComplexOrder

namespace Matrix

variable {ι σ κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype κ]
  [DecidableEq κ] [RCLike 𝕜]

omit [DecidableEq κ] in
/-- **`1 - A B` fixes `ker B`**: `(1 - A B) y = y` for `B y = 0`. -/
theorem toEuclideanLin_one_sub_mul_apply_of_apply_eq_zero {A : Matrix ι σ 𝕜}
    {B : Matrix σ ι 𝕜} {y : EuclideanSpace 𝕜 ι} (hy : B.toEuclideanLin y = 0) :
    (1 - A * B).toEuclideanLin y = y := by
  classical
  rw [map_sub, LinearMap.sub_apply, toLpLin_mul 2 2 2 A B, LinearMap.comp_apply, hy, map_zero,
    sub_zero, toLpLin_one, LinearMap.id_apply]

omit [DecidableEq κ] in
/-- **The forms `Pᴴ M P` and `M` agree on the vectors that `P` fixes**:
`⟪x, Pᴴ M P y⟫ = ⟪x, M y⟫` (real parts) for `P x = x` and `P y = y`. -/
theorem real_inner_toEuclideanLin_conjTranspose_mul_mul_eq_of_apply_eq {P M : Matrix ι ι 𝕜}
    {x y : EuclideanSpace 𝕜 ι} (hx : P.toEuclideanLin x = x) (hy : P.toEuclideanLin y = y) :
    ⟪x, (Pᴴ * M * P).toEuclideanLin y⟫_ℝ = ⟪x, M.toEuclideanLin y⟫_ℝ := by
  have h𝕜 : ⟪x, (Pᴴ * M * P).toEuclideanLin y⟫_𝕜 = ⟪x, M.toEuclideanLin y⟫_𝕜 := by
    rw [toLpLin_mul 2 2 2, LinearMap.comp_apply, hy, toLpLin_mul 2 2 2, LinearMap.comp_apply,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hx]
  rw [PiLp.inner_apply, PiLp.inner_apply] at h𝕜
  simp only [PiLp.inner_apply, real_inner_eq_re_inner]
  rw [← map_sum, ← map_sum, h𝕜]

/-- **The doubly constrained Green operator of the pulled form**: let `T = F + Bᴴ B + Qᴴ W Q` be
positive definite, `Q T⁻¹ Qᴴ` invertible, `B A = R`, `Q A = 0`, `R B = B`, `Rᴴ = R` and `A R = A`;
put `H = constrainedMinimizer T⁻¹ Q`, `K = (1 - H Q) T⁻¹` and `Θ = Aᴴ (F A) - (F A)ᴴ K (F A)`. For
every `N` with `(R - Θ) N = R`, the pulled form `T_π = (1 - A B)ᴴ F (1 - A B) + Bᴴ B + Qᴴ W Q`
has `(1 - H_π Q) T_π⁻¹ - A Aᴴ = K - (A - K (F A)) N (Aᴴ - (F A)ᴴ K)`,
`H_π = constrainedMinimizer T_π⁻¹ Q`, `(1 - H_π Q) T_π⁻¹ = T_π⁻¹ - T_π⁻¹ Qᴴ (Q T_π⁻¹ Qᴴ)⁻¹ Q T_π⁻¹`.
Proof: both sides are the constrained Green operator on `ker Q ∩ ker B`
(`constrainedGreen_ker_inf_ker_eq_sub_of_wardDefect`): of `F` on the right, and of the pulled part
`F_π = (1 - A B)ᴴ F (1 - A B)` on the left, at `T_π` (positive definite,
`Matrix.PosDef.conjTranspose_mul_mul_add_of_mul_eq`; `Q T_π⁻¹ Qᴴ` invertible since `Q H = 1`),
whose defect `F_π A` vanishes by `A R = A`, with `N = R` (`R R = R` from `B A = R`, `R B = B`);
the two forms agree on `ker B`, which `1 - A B` fixes
(`real_inner_toEuclideanLin_conjTranspose_mul_mul_eq_of_apply_eq`,
`Submodule.constrainedGreen_eq_of_inner_eq`). The hypotheses hold jointly, with a nonzero defect,
a nonzero correction `K (F A)` and `Θ ≠ 0`, in
`Matrix.inv_conjTranspose_mul_mul_add_sub_eq_of_wardDefect_witness`. -/
theorem inv_conjTranspose_mul_mul_add_sub_eq_of_wardDefect {T F : Matrix ι ι 𝕜} (hT : T.PosDef)
    {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜} {W : Matrix κ κ 𝕜} {A : Matrix ι σ 𝕜}
    {R N : Matrix σ σ 𝕜} (hTF : T = F + Bᴴ * B + Qᴴ * W * Q)
    (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) (hBA : B * A = R) (hQA : Q * A = 0) (hRB : R * B = B)
    (hRh : Rᴴ = R) (hAR : A * R = A)
    (hN : (R - (Aᴴ * (F * A) - (F * A)ᴴ * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) *
      (F * A))) * N = R) :
    (1 - constrainedMinimizer ((1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q)⁻¹ Q * Q) *
        ((1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q)⁻¹ - A * Aᴴ =
      (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ -
        (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (F * A)) * N *
          (Aᴴ - (F * A)ᴴ * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹)) := by
  have hTπ := hT.conjTranspose_mul_mul_add_of_mul_eq hTF hBA hQA hRB
  have hSπ : IsUnit (Q * ((1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q)⁻¹ * Qᴴ).det :=
    hTπ.isUnit_det_mul_inv_mul_conjTranspose fun u v huv ↦ by
      have h := congrArg (fun x ↦ x ᵥ* constrainedMinimizer T⁻¹ Q) huv
      simpa only [vecMul_vecMul, mul_constrainedMinimizer hS, vecMul_one] using h
  have hRR : R * R = R := by
    calc R * R = R * B * A := by rw [Matrix.mul_assoc, hBA]
      _ = R := by rw [hRB, hBA]
  have hπA : (1 - A * B) * A = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hBA, hAR, sub_self]
  have hFA : (1 - A * B)ᴴ * F * (1 - A * B) * A = 0 := by
    rw [Matrix.mul_assoc ((1 - A * B)ᴴ * F) (1 - A * B) A, hπA, Matrix.mul_zero]
  have hpos := hT.isPosOn_ker_inf_ker_of_eq_add hTF
  have hposπ := hTπ.isPosOn_ker_inf_ker_of_eq_add (F := (1 - A * B)ᴴ * F * (1 - A * B)) rfl
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun f ↦ ?_)
  have h1 := constrainedGreen_ker_inf_ker_eq_sub_of_wardDefect hT hTF hS hBA hQA hRB hRh hN hpos f
  have h2 := constrainedGreen_ker_inf_ker_eq_sub_of_wardDefect hTπ
    (F := (1 - A * B)ᴴ * F * (1 - A * B)) rfl hSπ hBA hQA hRB hRh (N := R)
    (by rw [hFA, Matrix.mul_zero, conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul, sub_zero,
      sub_zero, hRR]) hposπ f
  have h3 := Submodule.constrainedGreen_eq_of_inner_eq hposπ hpos (fun x hx y hy ↦
    real_inner_toEuclideanLin_conjTranspose_mul_mul_eq_of_apply_eq
      (toEuclideanLin_one_sub_mul_apply_of_apply_eq_zero (Submodule.mem_inf.1 hx).2)
      (toEuclideanLin_one_sub_mul_apply_of_apply_eq_zero (Submodule.mem_inf.1 hy).2)) f
  rw [← h1, ← h3, h2, hFA, Matrix.mul_zero, sub_zero, conjTranspose_zero, Matrix.zero_mul,
    sub_zero, hAR]

/-- **Joint witness of the hypotheses of
`Matrix.inv_conjTranspose_mul_mul_add_sub_eq_of_wardDefect`** on `ℝ³` with one constraint and one
gauge row, at the data of `Matrix.constrainedGreen_ker_inf_ker_eq_sub_of_wardDefect_witness`:
`Q = (1 0 0)`, `B = (0 0 1)`, `A = e₃`, `R = W = 1`, `F = (2 0 0; 0 2 1; 0 1 0)`, `N = 1/2`;
`A R = A` holds since `R = 1`.

Exercises: (i) premise satisfiability (every hypothesis holds jointly here, `A R = A` included);
(iii) non-degeneracy, stated in the same example: the Ward defect `F A` is not `0`, its correction
`K (F A)` is not `0`, and `Θ` is not `0` (so `N` is not `R`). Not (ii). -/
theorem inv_conjTranspose_mul_mul_add_sub_eq_of_wardDefect_witness :
    let Q : Matrix (Fin 1) (Fin 3) ℝ := !![1, 0, 0]
    let B : Matrix (Fin 1) (Fin 3) ℝ := !![0, 0, 1]
    let A : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; 1]
    let F : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 0; 0, 2, 1; 0, 1, 0]
    let T : Matrix (Fin 3) (Fin 3) ℝ := F + Bᴴ * B + Qᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Q
    let K : Matrix (Fin 3) (Fin 3) ℝ := (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹
    T.PosDef ∧ IsUnit (Q * T⁻¹ * Qᴴ).det ∧ B * A = 1 ∧ Q * A = 0 ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ) * B = B ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ)ᴴ = 1 ∧
      A * (1 : Matrix (Fin 1) (Fin 1) ℝ) = A ∧
      (1 - (Aᴴ * (F * A) - (F * A)ᴴ * K * (F * A))) * !![1 / 2] = 1 ∧
      F * A ≠ 0 ∧ K * (F * A) ≠ 0 ∧ Aᴴ * (F * A) - (F * A)ᴴ * K * (F * A) ≠ 0 := by
  intro Q B A F T K
  have h := constrainedGreen_ker_inf_ker_eq_sub_of_wardDefect_witness
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, Matrix.mul_one A,
    h.2.2.2.2.2.2⟩

/-- **The doubly constrained Green operator of the gauge-fixed pulled-back form**: for the Landau
data `(D, Q', a', g, R)` (`(Dᴴ D + Q'ᴴ a' Q') g = 1`, `Q' g R = 0`, `R` a Hermitian projection),
a constraint `Q` killing the gauge directions of `ker Q'`, `T = F + D R Dᴴ + Qᴴ W Q` positive
definite, `Q T⁻¹ Qᴴ` invertible, `P = D g R`, `H = constrainedMinimizer T⁻¹ Q`,
`K = (1 - H Q) T⁻¹` and `Θ = Pᴴ (F P) - (F P)ᴴ K (F P)`: for every `N` with `(R - Θ) N = R`, the
form `T_F = Πᴴ F Π + D R Dᴴ + Qᴴ W Q`, `Π = 1 - D g R Dᴴ`, has
`(1 - H_F Q) T_F⁻¹ - P Pᴴ = K - (P - K (F P)) N (Pᴴ - (F P)ᴴ K)`,
`H_F = constrainedMinimizer T_F⁻¹ Q`. This is
`Matrix.inv_conjTranspose_mul_mul_add_sub_eq_of_wardDefect` at `A = P`, `B = R Dᴴ`, for which
`B A = R`, `Q A = 0`, `R B = B`, `A R = A`, `A B = D g R Dᴴ` and `Bᴴ B = D R Dᴴ`. Such an `N`
exists (`Matrix.PosDef.inv_mul_inv_pullbackGaugeForm_mul_conjTranspose_eq_of_landau`); the
hypotheses hold jointly, with such an `N`, in
`Matrix.PosDef.inv_pullbackGaugeForm_eq_of_landau_witness`. -/
theorem PosDef.inv_pullbackGaugeForm_sub_eq_of_landau [DecidableEq σ] {ς : Type*} [Fintype ς]
    {D : Matrix ι σ 𝕜} {Q' : Matrix ς σ 𝕜} {a' : Matrix ς ς 𝕜} {g R : Matrix σ σ 𝕜}
    {Q : Matrix κ ι 𝕜} (hg : (Dᴴ * D + Q'ᴴ * a' * Q') * g = 1) (hQ'gR : Q' * g * R = 0)
    (hRR : R * R = R) (hRh : Rᴴ = R) (hQD : ∀ v, Q' *ᵥ v = 0 → Q *ᵥ (D *ᵥ v) = 0)
    {F T : Matrix ι ι 𝕜} {W : Matrix κ κ 𝕜} (hTF : T = F + D * R * Dᴴ + Qᴴ * W * Q)
    (hT : T.PosDef) (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) {N : Matrix σ σ 𝕜}
    (hN : (R - ((D * g * R)ᴴ * (F * (D * g * R)) - (F * (D * g * R))ᴴ *
      ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) * (F * (D * g * R)))) * N = R) :
    (1 - constrainedMinimizer ((1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) +
        D * R * Dᴴ + Qᴴ * W * Q)⁻¹ Q * Q) * ((1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) +
        D * R * Dᴴ + Qᴴ * W * Q)⁻¹ - D * g * R * (D * g * R)ᴴ =
      (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ -
        (D * g * R - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (F * (D * g * R))) * N *
          ((D * g * R)ᴴ - (F * (D * g * R))ᴴ * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹)) := by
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
  have hAR : D * g * R * R = D * g * R := by rw [Matrix.mul_assoc, hRR]
  have h := inv_conjTranspose_mul_mul_add_sub_eq_of_wardDefect hT hTF' hS hBA hQA hRB hRh hAR hN
  rwa [hAB, hBB] at h

end Matrix

/-- info:
'Matrix.toEuclideanLin_one_sub_mul_apply_of_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.toEuclideanLin_one_sub_mul_apply_of_apply_eq_zero

/-- info:
'Matrix.real_inner_toEuclideanLin_conjTranspose_mul_mul_eq_of_apply_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.real_inner_toEuclideanLin_conjTranspose_mul_mul_eq_of_apply_eq

/-- info:
'Matrix.inv_conjTranspose_mul_mul_add_sub_eq_of_wardDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.inv_conjTranspose_mul_mul_add_sub_eq_of_wardDefect

/-- info:
'Matrix.inv_conjTranspose_mul_mul_add_sub_eq_of_wardDefect_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.inv_conjTranspose_mul_mul_add_sub_eq_of_wardDefect_witness

/-- info:
'Matrix.PosDef.inv_pullbackGaugeForm_sub_eq_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.PosDef.inv_pullbackGaugeForm_sub_eq_of_landau
