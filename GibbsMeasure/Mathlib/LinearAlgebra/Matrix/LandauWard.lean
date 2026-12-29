/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Ward identities of the Landau pullback

Let `D : Matrix ι σ K` be the gauge directions (gauge functions on `σ` to `1`-forms on `ι`),
`Q' : Matrix ς σ K` an averaging of the gauge functions with weight `a'`, `g` the inverse of the
scalar operator, `(Dᴴ D + Q'ᴴ a' Q') g = 1`, and `R` a projection (`R R = R`) with `Q' g R = 0`
(range in `ker (Q' g)`) fixing `ker (Q' g)` (`Q' g y = 0 → R y = y`): the Landau projection. The
**Landau pullback** is `Π = 1 - D g R Dᴴ`. For a bond constraint `Q : Matrix κ ι K` that kills the
gauge directions of `ker Q'` (`Q' v = 0 → Q (D v) = 0`, the gauge covariance of the averages), every
form `F` and weight `W`, the gauge-fixed pulled-back form `T_F = Πᴴ F Π + D R Dᴴ + Qᴴ W Q` has:

* `Matrix.conjTranspose_mul_mul_mul_eq_of_landau`: `Dᴴ D g R = R`;
* `Matrix.mul_conjTranspose_mul_one_sub_eq_zero`: `R Dᴴ Π = 0` (the pulled-back field is in the
  Landau gauge), and `Matrix.one_sub_mul_mul_mul_conjTranspose_mulVec_mulVec_eq_zero`:
  `Π (D v) = 0` on `ker Q'` (the pullback kills the gauge directions);
* `Matrix.mul_mul_mul_eq_zero_of_forall_mulVec`: `Q D g R = 0`;
* `Matrix.pullbackGaugeForm_mul_eq`: **the Ward identity** `T_F (D g R) = D R`;
* `Matrix.inv_pullbackGaugeForm_mul_eq`: for `T_F` invertible, `T_F⁻¹ (D R) = D g R`,
  `R Dᴴ T_F⁻¹ (D R) = R` and `Q T_F⁻¹ (D R) = 0`: for `Rᴴ = R` (the other cross block by the
  adjoint for Hermitian `T_F`) the Gram matrix of the stacked constraint `(Q, R Dᴴ)` has zero
  cross blocks and the projection `R` as its gauge block.

No positivity, no Gaussian integral and no commutation of `R` with `g` are used, and `F` is any
form (the raw Hessian, or the Hessian minus a constraint-curvature term). This is the linear
algebra of T. Bałaban, CMP 99 (1985), 389, (3.119), (3.124), (3.128) and (3.152)–(3.153): `D` the
covariant derivative, `Q'` the scalar averages, `g = G'`, `R` the projection onto the range of
`Δ` on `ker Q'`, `Π` the pullback of (3.128).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {ι σ ς κ K : Type*} [Fintype ι] [Fintype σ] [Fintype ς] [Fintype κ] [CommRing K]
  [StarRing K]
  {D : Matrix ι σ K} {Q' : Matrix ς σ K} {a' : Matrix ς ς K} {g R : Matrix σ σ K}
  {Q : Matrix κ ι K}

/-- **The Laplacian of the gauge functions inverts the Landau inverse on the Landau projection**:
`Dᴴ D g R = R` when `(Dᴴ D + Q'ᴴ a' Q') g = 1` and `Q' g R = 0`. -/
theorem conjTranspose_mul_mul_mul_eq_of_landau [DecidableEq σ]
    (hg : (Dᴴ * D + Q'ᴴ * a' * Q') * g = 1) (hQ'gR : Q' * g * R = 0) : Dᴴ * D * g * R = R := by
  have e : (Dᴴ * D + Q'ᴴ * a' * Q') * g * R = Dᴴ * D * g * R + Q'ᴴ * a' * (Q' * g * R) := by
    simp only [Matrix.add_mul, Matrix.mul_assoc]
  rw [hg, Matrix.one_mul, hQ'gR, Matrix.mul_zero, add_zero] at e
  exact e.symm

/-- **The Landau pullback kills `D g R`**: `(1 - D g R Dᴴ) (D g R) = 0`. -/
theorem one_sub_mul_mul_mul_conjTranspose_mul_eq_zero [DecidableEq ι] [DecidableEq σ]
    (hg : (Dᴴ * D + Q'ᴴ * a' * Q') * g = 1) (hQ'gR : Q' * g * R = 0) (hRR : R * R = R) :
    (1 - D * g * R * Dᴴ) * (D * g * R) = 0 := by
  have e : (1 - D * g * R * Dᴴ) * (D * g * R) = D * g * R - D * g * (R * (Dᴴ * D * g * R)) := by
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [e, conjTranspose_mul_mul_mul_eq_of_landau hg hQ'gR, hRR, sub_self]

/-- **The pulled-back field is in the Landau gauge**: `R Dᴴ (1 - D g R Dᴴ) = 0`. -/
theorem mul_conjTranspose_mul_one_sub_eq_zero [DecidableEq ι] [DecidableEq σ]
    (hg : (Dᴴ * D + Q'ᴴ * a' * Q') * g = 1) (hQ'gR : Q' * g * R = 0) (hRR : R * R = R) :
    R * Dᴴ * (1 - D * g * R * Dᴴ) = 0 := by
  have e : R * Dᴴ * (1 - D * g * R * Dᴴ) = R * Dᴴ - R * (Dᴴ * D * g * R) * Dᴴ := by
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  rw [e, conjTranspose_mul_mul_mul_eq_of_landau hg hQ'gR, hRR, sub_self]

/-- **The Landau pullback kills the gauge directions of `ker Q'`**: `(1 - D g R Dᴴ) (D v) = 0`
for `Q' v = 0`, when `g (Dᴴ D + Q'ᴴ a' Q') = 1` and `R` fixes `ker (Q' g)`. -/
theorem one_sub_mul_mul_mul_conjTranspose_mulVec_mulVec_eq_zero [DecidableEq ι] [DecidableEq σ]
    (hg' : g * (Dᴴ * D + Q'ᴴ * a' * Q') = 1) (hR : ∀ y, Q' *ᵥ (g *ᵥ y) = 0 → R *ᵥ y = y)
    {v : σ → K} (hv : Q' *ᵥ v = 0) : (1 - D * g * R * Dᴴ) *ᵥ (D *ᵥ v) = 0 := by
  have hy : (Dᴴ * D + Q'ᴴ * a' * Q') *ᵥ v = Dᴴ *ᵥ (D *ᵥ v) := by
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, add_zero]
  have hgy : g *ᵥ (Dᴴ *ᵥ (D *ᵥ v)) = v := by
    rw [← hy, Matrix.mulVec_mulVec, hg', Matrix.one_mulVec]
  have hRy : R *ᵥ (Dᴴ *ᵥ (D *ᵥ v)) = Dᴴ *ᵥ (D *ᵥ v) := hR _ (by rw [hgy, hv])
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hRy, hgy, sub_self]

omit [Fintype ς] [Fintype κ] [StarRing K] in
/-- **The bond constraint kills `D g R`**: `Q (D g R) = 0` when `Q' g R = 0` and `Q` kills the gauge
directions of `ker Q'`. -/
theorem mul_mul_mul_eq_zero_of_forall_mulVec (hQ'gR : Q' * g * R = 0)
    (hQD : ∀ v, Q' *ᵥ v = 0 → Q *ᵥ (D *ᵥ v) = 0) : Q * (D * g * R) = 0 := by
  classical
  ext i j
  have h := hQD ((g * R) *ᵥ Pi.single j 1) (by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQ'gR, Matrix.zero_mulVec])
  have h' := congrFun h i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h'
  simpa [Matrix.mul_assoc] using h'

/-- **The Ward identity of the Landau pullback**: `T_F (D g R) = D R` for
`T_F = Πᴴ F Π + D R Dᴴ + Qᴴ W Q`, `Π = 1 - D g R Dᴴ`, every form `F` and weight `W`. -/
theorem pullbackGaugeForm_mul_eq [DecidableEq ι] [DecidableEq σ]
    (hg : (Dᴴ * D + Q'ᴴ * a' * Q') * g = 1) (hQ'gR : Q' * g * R = 0) (hRR : R * R = R)
    (hQD : ∀ v, Q' *ᵥ v = 0 → Q *ᵥ (D *ᵥ v) = 0) (F : Matrix ι ι K) (W : Matrix κ κ K) :
    ((1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) + D * R * Dᴴ + Qᴴ * W * Q) *
      (D * g * R) = D * R := by
  have e : ((1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) + D * R * Dᴴ + Qᴴ * W * Q) *
      (D * g * R) = (1 - D * g * R * Dᴴ)ᴴ * F * ((1 - D * g * R * Dᴴ) * (D * g * R)) +
        D * R * (Dᴴ * D * g * R) + Qᴴ * W * (Q * (D * g * R)) := by
    simp only [Matrix.add_mul, Matrix.mul_assoc]
  rw [e, one_sub_mul_mul_mul_conjTranspose_mul_eq_zero hg hQ'gR hRR,
    conjTranspose_mul_mul_mul_eq_of_landau hg hQ'gR, mul_mul_mul_eq_zero_of_forall_mulVec hQ'gR hQD,
    Matrix.mul_zero, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_assoc, hRR]

/-- **The Gram blocks of the stacked constraint `(Q, R Dᴴ)`**, for `Rᴴ = R` (the other cross block
by the adjoint for Hermitian `T_F`): for `T_F` invertible, `T_F⁻¹ (D R) = D g R`,
`R Dᴴ T_F⁻¹ (D R) = R` (the gauge block is the projection) and `Q T_F⁻¹ (D R) = 0` (the cross
block vanishes). -/
theorem inv_pullbackGaugeForm_mul_eq [DecidableEq ι] [DecidableEq σ]
    (hg : (Dᴴ * D + Q'ᴴ * a' * Q') * g = 1) (hQ'gR : Q' * g * R = 0) (hRR : R * R = R)
    (hQD : ∀ v, Q' *ᵥ v = 0 → Q *ᵥ (D *ᵥ v) = 0) (F : Matrix ι ι K) (W : Matrix κ κ K)
    (hT : IsUnit ((1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) + D * R * Dᴴ +
      Qᴴ * W * Q).det) :
    ((1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) + D * R * Dᴴ + Qᴴ * W * Q)⁻¹ * (D * R) =
        D * g * R ∧
      R * Dᴴ * ((1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) + D * R * Dᴴ +
        Qᴴ * W * Q)⁻¹ * (D * R) = R ∧
      Q * ((1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) + D * R * Dᴴ +
        Qᴴ * W * Q)⁻¹ * (D * R) = 0 := by
  have h1 : ((1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) + D * R * Dᴴ + Qᴴ * W * Q)⁻¹ *
      (D * R) = D * g * R := by
    conv_lhs => arg 2; rw [← pullbackGaugeForm_mul_eq hg hQ'gR hRR hQD F W]
    exact Matrix.nonsing_inv_mul_cancel_left _ _ hT
  refine ⟨h1, ?_, ?_⟩
  · rw [Matrix.mul_assoc (R * Dᴴ), h1]
    have e : R * Dᴴ * (D * g * R) = R * (Dᴴ * D * g * R) := by simp only [Matrix.mul_assoc]
    rw [e, conjTranspose_mul_mul_mul_eq_of_landau hg hQ'gR, hRR]
  · rw [Matrix.mul_assoc, h1, mul_mul_mul_eq_zero_of_forall_mulVec hQ'gR hQD]

/-- info:
'Matrix.conjTranspose_mul_mul_mul_eq_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms conjTranspose_mul_mul_mul_eq_of_landau

/-- info:
'Matrix.one_sub_mul_mul_mul_conjTranspose_mul_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_sub_mul_mul_mul_conjTranspose_mul_eq_zero

/-- info:
'Matrix.mul_conjTranspose_mul_one_sub_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_conjTranspose_mul_one_sub_eq_zero

/-- info:
'Matrix.one_sub_mul_mul_mul_conjTranspose_mulVec_mulVec_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_sub_mul_mul_mul_conjTranspose_mulVec_mulVec_eq_zero

/-- info:
'Matrix.mul_mul_mul_eq_zero_of_forall_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_mul_mul_eq_zero_of_forall_mulVec

/-- info:
'Matrix.pullbackGaugeForm_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pullbackGaugeForm_mul_eq

/-- info:
'Matrix.inv_pullbackGaugeForm_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inv_pullbackGaugeForm_mul_eq

end Matrix
