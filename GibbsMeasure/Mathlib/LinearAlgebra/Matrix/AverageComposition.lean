/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

/-!
# Composing two averaging penalties

Let `A : Matrix V V K`, `Q₁ : Matrix Y V K` and `Q₂ : Matrix Z Y K` with `Q₂ Q₂ᵀ = c` (for
instance `Q₂` a block mean with `c` the inverse block volume). For weights `w₁, w₂` put

* `X = A + w₁ Q₁ᵀ Q₁`, `G₁ = X⁻¹` (the propagator of the first penalty),
* `H₁ = w₁ G₁ Q₁ᵀ` (its minimiser), `Δ₁ = w₁ - w₁² Q₁ G₁ Q₁ᵀ` (its effective form),
* `S = Δ₁ + w₂ Q₂ᵀ Q₂`, `C₁ = S⁻¹` (the covariance of the intermediate field).

Then the penalty of the composite `Q = Q₂ Q₁` with the composite weight
`w = w₁ w₂ / (w₁ + w₂ c)` has the propagator

  `(A + w Qᵀ Q)⁻¹ = G₁ + H₁ C₁ H₁ᵀ`  (`inv_add_smul_transpose_mul_comp_eq`):

a Gaussian field with the composite penalty is the field with the first penalty plus the minimiser
of an independent intermediate field. In the block-spin renormalisation group this is the
recursion of the `k`-step propagators `G_{k+1} = G_k + 𝓗_k C_k 𝓗_kᵀ` with
`a_{k+1} = a a_k / (a L^{-2} + a_k)` (T. Bałaban, CMP 89 (1983); J. Dimock, *The renormalization
group according to Balaban I*, Rev. Math. Phys. 25 (2013), (334), (373)).

The intermediate covariance is itself a composite (`inv_sub_mul_inv_mul_transpose_eq`; the
intermediate form is invertible, `isUnit_det_sub_mul_inv_mul_transpose`):
`C₁ = Aᵢ + w₁² Aᵢ Q₁ G Q₁ᵀ Aᵢ`, `Aᵢ = (w₁ + w₂ Q₂ᵀ Q₂)⁻¹`, `G = (A + w Qᵀ Q)⁻¹`
(Dimock, (362)).

Searched (pin `d13f23b7`): `Matrix.add_mul_mul_inv_eq_sub` (Woodbury) and
`Mathlib/LinearAlgebra/Matrix/SchurComplement.lean`: no composition of two penalties.
-/

@[expose] public section

namespace Matrix

variable {V Y Z K : Type*} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Field K]

/-- **The composite penalty is a sum of two propagators**: for `Q₂ Q₂ᵀ = c • 1` and
`w (w₁ + w₂ c) = w₁ w₂`, with `X = A + w₁ Q₁ᵀ Q₁` and
`S = w₁ - w₁² Q₁ X⁻¹ Q₁ᵀ + w₂ Q₂ᵀ Q₂` invertible,
`(A + w (Q₂ Q₁)ᵀ (Q₂ Q₁))⁻¹ = X⁻¹ + w₁² X⁻¹ Q₁ᵀ S⁻¹ Q₁ X⁻¹`. -/
theorem inv_add_smul_transpose_mul_comp_eq (A : Matrix V V K) (Q₁ : Matrix Y V K)
    (Q₂ : Matrix Z Y K) {w₁ w₂ w c : K} (hQ : Q₂ * Q₂ᵀ = c • 1)
    (hw : w * (w₁ + w₂ * c) = w₁ * w₂) (hX : IsUnit (A + w₁ • (Q₁ᵀ * Q₁)).det)
    (hS : IsUnit (w₁ • (1 : Matrix Y Y K) -
      w₁ ^ 2 • (Q₁ * (A + w₁ • (Q₁ᵀ * Q₁))⁻¹ * Q₁ᵀ) + w₂ • (Q₂ᵀ * Q₂)).det) :
    (A + w • ((Q₂ * Q₁)ᵀ * (Q₂ * Q₁)))⁻¹ =
      (A + w₁ • (Q₁ᵀ * Q₁))⁻¹ + w₁ ^ 2 • ((A + w₁ • (Q₁ᵀ * Q₁))⁻¹ * Q₁ᵀ *
        (w₁ • (1 : Matrix Y Y K) - w₁ ^ 2 • (Q₁ * (A + w₁ • (Q₁ᵀ * Q₁))⁻¹ * Q₁ᵀ) +
          w₂ • (Q₂ᵀ * Q₂))⁻¹ * Q₁ * (A + w₁ • (Q₁ᵀ * Q₁))⁻¹) := by
  set X := A + w₁ • (Q₁ᵀ * Q₁) with hX_def
  set R := Q₁ * X⁻¹ * Q₁ᵀ with hR
  set P := Q₂ᵀ * Q₂ with hP
  set S := w₁ • (1 : Matrix Y Y K) - w₁ ^ 2 • R + w₂ • P with hS_def
  set Kp := w₁ • (1 : Matrix Y Y K) - w • P with hKp
  have hPP : P * P = c • P := by
    rw [hP, Matrix.mul_assoc, ← Matrix.mul_assoc Q₂, hQ, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  have hXX : X * X⁻¹ = 1 := mul_nonsing_inv X hX
  have hSS : S * S⁻¹ = 1 := mul_nonsing_inv S hS
  have hM : A + w • ((Q₂ * Q₁)ᵀ * (Q₂ * Q₁)) = X - Q₁ᵀ * Kp * Q₁ := by
    rw [hX_def, hKp, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hP]
    simp only [Matrix.mul_assoc]
    abel
  -- `Kp S = w₁² (1 - Kp R)`
  have hKS : Kp * S = w₁ ^ 2 • (1 - Kp * R) := by
    rw [hKp, hS_def]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_sub, hPP, smul_smul]
    have e : w₂ * (w * c) = w₂ * w₁ - w₁ * w := by linear_combination hw
    rw [e, sub_smul]
    module
  rw [hM]
  refine inv_eq_right_inv ?_
  set Yv := X⁻¹ * Q₁ᵀ * S⁻¹ * Q₁ * X⁻¹ with hYv
  set T := Q₁ᵀ * Kp * Q₁ with hT
  have hXY : X * Yv = Q₁ᵀ * S⁻¹ * Q₁ * X⁻¹ := by
    simp only [hYv, ← Matrix.mul_assoc, hXX, Matrix.one_mul]
  have hTY : T * Yv = Q₁ᵀ * (Kp * R) * S⁻¹ * Q₁ * X⁻¹ := by
    simp only [hT, hYv, hR, Matrix.mul_assoc]
  have key2 : w₁ ^ 2 • (Q₁ᵀ * S⁻¹ * Q₁ * X⁻¹) - w₁ ^ 2 • (Q₁ᵀ * (Kp * R) * S⁻¹ * Q₁ * X⁻¹) =
      T * X⁻¹ := by
    have h1 : Kp = Kp * S * S⁻¹ := by rw [Matrix.mul_assoc, hSS, Matrix.mul_one]
    rw [hT]
    conv_rhs => rw [h1, hKS]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_assoc, smul_sub]
  calc (X - T) * (X⁻¹ + w₁ ^ 2 • Yv)
      = X * X⁻¹ + w₁ ^ 2 • (X * Yv) - T * X⁻¹ - w₁ ^ 2 • (T * Yv) := by
        rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
        abel
    _ = 1 + (w₁ ^ 2 • (Q₁ᵀ * S⁻¹ * Q₁ * X⁻¹) -
          w₁ ^ 2 • (Q₁ᵀ * (Kp * R) * S⁻¹ * Q₁ * X⁻¹) - T * X⁻¹) := by
        rw [hXX, hXY, hTY]
        abel
    _ = 1 := by rw [key2, sub_self, add_zero]

/-- **A right inverse of the intermediate form**: for `Q₂ Q₂ᵀ = c • 1`,
`w (w₁ + w₂ c) = w₁ w₂`, with `X = A + w₁ Q₁ᵀ Q₁`, `B = w₁ + w₂ Q₂ᵀ Q₂` and
`M = A + w (Q₂ Q₁)ᵀ (Q₂ Q₁)` invertible,
`(B - w₁² Q₁ X⁻¹ Q₁ᵀ) (B⁻¹ + w₁² B⁻¹ Q₁ M⁻¹ Q₁ᵀ B⁻¹) = 1`. -/
theorem sub_mul_inv_mul_transpose_mul_eq_one (A : Matrix V V K) (Q₁ : Matrix Y V K)
    (Q₂ : Matrix Z Y K) {w₁ w₂ w c : K} (hQ : Q₂ * Q₂ᵀ = c • 1)
    (hw : w * (w₁ + w₂ * c) = w₁ * w₂) (hX : IsUnit (A + w₁ • (Q₁ᵀ * Q₁)).det)
    (hB : IsUnit (w₁ • (1 : Matrix Y Y K) + w₂ • (Q₂ᵀ * Q₂)).det)
    (hM : IsUnit (A + w • ((Q₂ * Q₁)ᵀ * (Q₂ * Q₁))).det) :
    (w₁ • (1 : Matrix Y Y K) + w₂ • (Q₂ᵀ * Q₂) -
        w₁ ^ 2 • (Q₁ * (A + w₁ • (Q₁ᵀ * Q₁))⁻¹ * Q₁ᵀ)) *
      ((w₁ • (1 : Matrix Y Y K) + w₂ • (Q₂ᵀ * Q₂))⁻¹ +
        w₁ ^ 2 • ((w₁ • (1 : Matrix Y Y K) + w₂ • (Q₂ᵀ * Q₂))⁻¹ * Q₁ *
          (A + w • ((Q₂ * Q₁)ᵀ * (Q₂ * Q₁)))⁻¹ * Q₁ᵀ *
            (w₁ • (1 : Matrix Y Y K) + w₂ • (Q₂ᵀ * Q₂))⁻¹)) = 1 := by
  set X := A + w₁ • (Q₁ᵀ * Q₁) with hX_def
  set P := Q₂ᵀ * Q₂ with hP
  set B := w₁ • (1 : Matrix Y Y K) + w₂ • P with hB_def
  set M := A + w • ((Q₂ * Q₁)ᵀ * (Q₂ * Q₁)) with hM_def
  set Ai := B⁻¹ with hAi
  have hPP : P * P = c • P := by
    rw [hP, Matrix.mul_assoc, ← Matrix.mul_assoc Q₂, hQ, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  have hXX : X⁻¹ * X = 1 := nonsing_inv_mul X hX
  have hBA : B * Ai = 1 := mul_nonsing_inv B hB
  have hAB : Ai * B = 1 := nonsing_inv_mul B hB
  have hMG : M * M⁻¹ = 1 := mul_nonsing_inv M hM
  -- `w₁ - w₁² B⁻¹ = w P`
  have hkey : w₁ • (1 : Matrix Y Y K) - w₁ ^ 2 • Ai = w • P := by
    have h1 : B * (w₁ • (1 : Matrix Y Y K) - w₁ ^ 2 • Ai) = B * (w • P) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hBA, hB_def]
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, hPP,
        smul_smul, smul_add]
      have e : w * (w₂ * c) = w₁ * w₂ - w * w₁ := by linear_combination hw
      rw [e, sub_smul]
      module
    calc w₁ • (1 : Matrix Y Y K) - w₁ ^ 2 • Ai = Ai * (B * (w₁ • 1 - w₁ ^ 2 • Ai)) := by
          rw [← Matrix.mul_assoc, hAB, Matrix.one_mul]
      _ = w • P := by rw [h1, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
  have hMX : M = X - w₁ ^ 2 • (Q₁ᵀ * Ai * Q₁) := by
    have : X - w₁ ^ 2 • (Q₁ᵀ * Ai * Q₁) =
        A + Q₁ᵀ * (w₁ • (1 : Matrix Y Y K) - w₁ ^ 2 • Ai) * Q₁ := by
      rw [hX_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one]
      abel
    rw [this, hkey, hM_def, transpose_mul, Matrix.mul_smul, Matrix.smul_mul, hP]
    simp only [Matrix.mul_assoc]
  have hR : Q₁ * X⁻¹ * Q₁ᵀ * (Ai * Q₁ * M⁻¹ * Q₁ᵀ * Ai) =
      Q₁ * X⁻¹ * (Q₁ᵀ * Ai * Q₁) * M⁻¹ * Q₁ᵀ * Ai := by
    simp only [Matrix.mul_assoc]
  have hG : Q₁ * M⁻¹ * Q₁ᵀ * Ai = Q₁ * X⁻¹ * (X * M⁻¹) * Q₁ᵀ * Ai := by
    rw [← Matrix.mul_assoc (Q₁ * X⁻¹), Matrix.mul_assoc Q₁ X⁻¹ X, hXX, Matrix.mul_one]
  have hXM : X * M⁻¹ = 1 + w₁ ^ 2 • (Q₁ᵀ * Ai * Q₁ * M⁻¹) := by
    have : X = M + w₁ ^ 2 • (Q₁ᵀ * Ai * Q₁) := by rw [hMX]; abel
    rw [this, Matrix.add_mul, hMG, Matrix.smul_mul]
  calc (B - w₁ ^ 2 • (Q₁ * X⁻¹ * Q₁ᵀ)) * (Ai + w₁ ^ 2 • (Ai * Q₁ * M⁻¹ * Q₁ᵀ * Ai))
      = B * Ai + w₁ ^ 2 • (B * Ai * Q₁ * M⁻¹ * Q₁ᵀ * Ai) - w₁ ^ 2 • (Q₁ * X⁻¹ * Q₁ᵀ * Ai) -
          (w₁ ^ 2 * w₁ ^ 2) • (Q₁ * X⁻¹ * Q₁ᵀ * (Ai * Q₁ * M⁻¹ * Q₁ᵀ * Ai)) := by
        rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        simp only [Matrix.mul_assoc]
        abel
    _ = 1 + w₁ ^ 2 • (Q₁ * X⁻¹ * (X * M⁻¹) * Q₁ᵀ * Ai) - w₁ ^ 2 • (Q₁ * X⁻¹ * Q₁ᵀ * Ai) -
          (w₁ ^ 2 * w₁ ^ 2) • (Q₁ * X⁻¹ * (Q₁ᵀ * Ai * Q₁) * M⁻¹ * Q₁ᵀ * Ai) := by
        rw [hBA, Matrix.one_mul, hR, ← hG]
    _ = 1 := by
        rw [hXM]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
          Matrix.smul_mul, smul_add, smul_smul, Matrix.mul_assoc]
        abel

/-- **The intermediate covariance through the composite propagator**: under the hypotheses of
`sub_mul_inv_mul_transpose_mul_eq_one`,
`(B - w₁² Q₁ X⁻¹ Q₁ᵀ)⁻¹ = B⁻¹ + w₁² B⁻¹ Q₁ M⁻¹ Q₁ᵀ B⁻¹`. -/
theorem inv_sub_mul_inv_mul_transpose_eq (A : Matrix V V K) (Q₁ : Matrix Y V K)
    (Q₂ : Matrix Z Y K) {w₁ w₂ w c : K} (hQ : Q₂ * Q₂ᵀ = c • 1)
    (hw : w * (w₁ + w₂ * c) = w₁ * w₂) (hX : IsUnit (A + w₁ • (Q₁ᵀ * Q₁)).det)
    (hB : IsUnit (w₁ • (1 : Matrix Y Y K) + w₂ • (Q₂ᵀ * Q₂)).det)
    (hM : IsUnit (A + w • ((Q₂ * Q₁)ᵀ * (Q₂ * Q₁))).det) :
    (w₁ • (1 : Matrix Y Y K) + w₂ • (Q₂ᵀ * Q₂) -
        w₁ ^ 2 • (Q₁ * (A + w₁ • (Q₁ᵀ * Q₁))⁻¹ * Q₁ᵀ))⁻¹ =
      (w₁ • (1 : Matrix Y Y K) + w₂ • (Q₂ᵀ * Q₂))⁻¹ +
        w₁ ^ 2 • ((w₁ • (1 : Matrix Y Y K) + w₂ • (Q₂ᵀ * Q₂))⁻¹ * Q₁ *
          (A + w • ((Q₂ * Q₁)ᵀ * (Q₂ * Q₁)))⁻¹ * Q₁ᵀ *
            (w₁ • (1 : Matrix Y Y K) + w₂ • (Q₂ᵀ * Q₂))⁻¹) :=
  inv_eq_right_inv (sub_mul_inv_mul_transpose_mul_eq_one A Q₁ Q₂ hQ hw hX hB hM)

/-- **The intermediate form is invertible** under the hypotheses of
`sub_mul_inv_mul_transpose_mul_eq_one`. -/
theorem isUnit_det_sub_mul_inv_mul_transpose (A : Matrix V V K) (Q₁ : Matrix Y V K)
    (Q₂ : Matrix Z Y K) {w₁ w₂ w c : K} (hQ : Q₂ * Q₂ᵀ = c • 1)
    (hw : w * (w₁ + w₂ * c) = w₁ * w₂) (hX : IsUnit (A + w₁ • (Q₁ᵀ * Q₁)).det)
    (hB : IsUnit (w₁ • (1 : Matrix Y Y K) + w₂ • (Q₂ᵀ * Q₂)).det)
    (hM : IsUnit (A + w • ((Q₂ * Q₁)ᵀ * (Q₂ * Q₁))).det) :
    IsUnit (w₁ • (1 : Matrix Y Y K) + w₂ • (Q₂ᵀ * Q₂) -
        w₁ ^ 2 • (Q₁ * (A + w₁ • (Q₁ᵀ * Q₁))⁻¹ * Q₁ᵀ)).det :=
  isUnit_det_of_right_inverse (sub_mul_inv_mul_transpose_mul_eq_one A Q₁ Q₂ hQ hw hX hB hM)

end Matrix
