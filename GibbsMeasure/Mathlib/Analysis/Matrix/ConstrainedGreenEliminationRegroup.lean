/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedGreenElimination

/-!
# The inverse of the pulled penalised form, regrouped

Let `T = F + Bᴴ B + Qᴴ W Q` be invertible and Hermitian, `B A = R`, `Q A = 0`, `R B = B`,
`Rᴴ = R`, `A R = A`, and put `G = T⁻¹`, `𝒲 = F A` (the defect of the Ward identity) and
`Θ₀ = Aᴴ 𝒲 - 𝒲ᴴ G 𝒲`. `Matrix.inv_conjTranspose_mul_mul_add_eq_of_wardDefect` gives the inverse of
the pulled form `Πᴴ F Π + Bᴴ B + Qᴴ W Q`, `Π = 1 - A B`, as
`G - (A - G 𝒲) N₀ (Aᴴ - 𝒲ᴴ G) + A Aᴴ` for every `N₀` with `(R - Θ₀) N₀ = R`. When `N₀` is also a
left inverse, `N₀ (R - Θ₀) = R`, the same inverse is a sum in which `A` and `Aᴴ` act only after
`Θ₀`, `𝒲` or `𝒲ᴴ`:

* `Matrix.mul_mul_mul_eq_and_mul_mul_mul_eq_of_mul_eq`: on the corner of an idempotent `R`
  (`R S = S = S R`), a right inverse `N` of `S` up to `R` gives the two-sided one `R N R`;
* `Matrix.PosDef.exists_sub_mul_eq_and_mul_sub_eq_of_wardDefect_inv`: for `T` positive definite
  some `N₀` has `(R - Θ₀) N₀ = R` and `N₀ (R - Θ₀) = R`;
* `Matrix.inv_conjTranspose_mul_mul_add_eq_sub_mul_mul_add_of_wardDefect`: the inverse is
  `G - A N₀ Θ₀ B G + G 𝒲 N₀ B G + A 𝒲ᴴ G`;
* `Matrix.inv_conjTranspose_mul_mul_add_eq_sub_mul_inv_mul_add_of_wardDefect`: the inverse is
  `G - A N₀ (B G 𝒲 B G) + G (𝒲 B G + 𝒲 N₀ (B G 𝒲 B G)) + A 𝒲ᴴ G`; applied to `f`, with
  `w = G f` and `r = 𝒲 B w`, it reads `w - A N₀ B G r + G (r + 𝒲 N₀ B G r) + A 𝒲ᴴ w`;
* `Matrix.inv_conjTranspose_mul_mul_add_mulVec_eq_of_wardDefect`: that reading, as an identity of
  vectors for every source `f`;
* `Matrix.PosDef.inv_pullbackGaugeForm_mulVec_eq_of_landau`: the same at the Landau data
  `A = D g R`, `B = R Dᴴ` (the form `Πᴴ F Π + D R Dᴴ + Qᴴ W Q`, `Π = 1 - D g R Dᴴ`), with the
  existence of the two-sided `N₀` for `T` positive definite.

The identities are exact; no smallness of `Θ₀` is used.
-/

@[expose] public section

open scoped InnerProductSpace Matrix ComplexOrder

namespace Matrix

variable {ι σ κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype κ] [RCLike 𝕜]

/-- **A right inverse on the corner of an idempotent is a two-sided one**: if `R R = R`,
`R S = S`, `S R = S` and `S N = R`, then `S (R N R) = R` and `(R N R) S = R`. Proof: `S + (1 - R)`
has the right inverse `R N R + (1 - R)`, hence the left inverse, and the cross terms vanish. -/
theorem mul_mul_mul_eq_and_mul_mul_mul_eq_of_mul_eq {S R N : Matrix σ σ 𝕜} (hRR : R * R = R)
    (hRS : R * S = S) (hSR : S * R = S) (hN : S * N = R) :
    S * (R * N * R) = R ∧ R * N * R * S = R := by
  classical
  have h1 : S * (R * N * R) = R := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hSR, hN, hRR]
  have hS1 : S * (1 - R) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hSR, sub_self]
  have h1S : (1 - R) * S = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hRS, sub_self]
  have hP2 : (1 - R) * (1 - R) = 1 - R := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hRR, sub_self, sub_zero]
  have hNR1 : (1 - R) * (R * N * R) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc R (R * N) R,
      ← Matrix.mul_assoc R R N, hRR, sub_self]
  have hRNR1 : R * N * R * (1 - R) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc (R * N) R R, hRR, sub_self]
  have hM : (S + (1 - R)) * (R * N * R + (1 - R)) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, hS1, hNR1, hP2]
    abel
  have hM' := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl σ)).1 hM
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hRNR1, h1S, hP2] at hM'
  refine ⟨h1, ?_⟩
  calc R * N * R * S = R * N * R * S + 0 + (0 + (1 - R)) - (1 - R) := by abel
    _ = R := by rw [hM']; abel

omit [DecidableEq ι] in
/-- **The corner inverse of the Schur complement is two-sided**: for `T = F + Bᴴ B + Qᴴ W Q`
positive definite, `B A = R`, `Q A = 0`, `R B = B`, `Rᴴ = R` and `A R = A`, some `N₀` has
`(R - Θ₀) N₀ = R` and `N₀ (R - Θ₀) = R`, `Θ₀ = Aᴴ (F A) - (F A)ᴴ T⁻¹ (F A)`: take `R N R` for the
right inverse `N` of `Matrix.PosDef.exists_sub_mul_eq_of_wardDefect_inv`; `R Θ₀ = Θ₀ = Θ₀ R` by
`A R = A` and `Rᴴ = R`, and `R R = R` by `B A = R` and `R B = B`
(`Matrix.mul_mul_mul_eq_and_mul_mul_mul_eq_of_mul_eq`). -/
theorem PosDef.exists_sub_mul_eq_and_mul_sub_eq_of_wardDefect_inv [DecidableEq ι]
    {T F : Matrix ι ι 𝕜} (hT : T.PosDef)
    {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜} {W : Matrix κ κ 𝕜} {A : Matrix ι σ 𝕜}
    {R : Matrix σ σ 𝕜} (hTF : T = F + Bᴴ * B + Qᴴ * W * Q) (hBA : B * A = R) (hQA : Q * A = 0)
    (hRB : R * B = B) (hRh : Rᴴ = R) (hAR : A * R = A) :
    ∃ N : Matrix σ σ 𝕜, (R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A))) * N = R ∧
      N * (R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A))) = R := by
  classical
  obtain ⟨N, hN⟩ := hT.exists_sub_mul_eq_of_wardDefect_inv hTF hBA hQA hRB hRh
  have hRR : R * R = R := by
    calc R * R = R * (B * A) := by rw [hBA]
      _ = R * B * A := (Matrix.mul_assoc _ _ _).symm
      _ = R := by rw [hRB, hBA]
  have hFAR : F * A * R = F * A := by rw [Matrix.mul_assoc, hAR]
  have hRAh : R * Aᴴ = Aᴴ := by
    rw [← hRh, ← conjTranspose_mul, hAR]
  have hRFAh : R * (F * A)ᴴ = (F * A)ᴴ := by
    rw [← hRh, ← conjTranspose_mul, hFAR]
  have hRS : R * (R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A))) =
      R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A)) := by
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hRR, hRAh, hRFAh]
  have hSR : (R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A))) * R =
      R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A)) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, hRR, Matrix.mul_assoc, hFAR, Matrix.mul_assoc, hFAR]
  exact ⟨R * N * R, mul_mul_mul_eq_and_mul_mul_mul_eq_of_mul_eq hRR hRS hSR hN⟩

omit [Fintype σ] in
/-- **The inverse of the pulled penalised form, with `A` acting after `Θ₀` or `𝒲ᴴ`**: let
`T = F + Bᴴ B + Qᴴ W Q` be invertible and Hermitian, `B A = R`, `Q A = 0`, `R B = B`, `Rᴴ = R` and
`A R = A`; put `G = T⁻¹`, `𝒲 = F A` and `Θ₀ = Aᴴ 𝒲 - 𝒲ᴴ G 𝒲`. For every `N₀` with
`(R - Θ₀) N₀ = R` and `N₀ (R - Θ₀) = R` the pulled form `Πᴴ F Π + Bᴴ B + Qᴴ W Q`, `Π = 1 - A B`,
has the inverse `G - A N₀ Θ₀ B G + G 𝒲 N₀ B G + A 𝒲ᴴ G`. Proof: by
`Matrix.inv_conjTranspose_mul_mul_add_eq_of_wardDefect` it is
`G - (A - G 𝒲) N₀ (Aᴴ - 𝒲ᴴ G) + A Aᴴ`; `Aᴴ - 𝒲ᴴ G = B G` (the Ward identity with a defect),
`Aᴴ = B G + 𝒲ᴴ G`, and `N₀ B G = B G + N₀ Θ₀ B G` from the left inverse and `R B = B`. -/
theorem inv_conjTranspose_mul_mul_add_eq_sub_mul_mul_add_of_wardDefect [Fintype σ]
    {T F : Matrix ι ι 𝕜} (hT : IsUnit T.det) (hTh : Tᴴ = T) {Q : Matrix κ ι 𝕜}
    {B : Matrix σ ι 𝕜} {W : Matrix κ κ 𝕜} {A : Matrix ι σ 𝕜} {R N : Matrix σ σ 𝕜}
    (hTF : T = F + Bᴴ * B + Qᴴ * W * Q) (hBA : B * A = R) (hQA : Q * A = 0) (hRB : R * B = B)
    (hRh : Rᴴ = R) (hAR : A * R = A)
    (hN : (R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A))) * N = R)
    (hN' : N * (R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A))) = R) :
    ((1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q)⁻¹ =
      T⁻¹ - A * N * (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A)) * (B * T⁻¹) +
        T⁻¹ * (F * A) * N * (B * T⁻¹) + A * (F * A)ᴴ * T⁻¹ := by
  classical
  have h114 := inv_conjTranspose_mul_mul_add_eq_of_wardDefect hT hTh hTF hBA hQA hRB hRh hAR hN
  have hTA : T * A = F * A + Bᴴ := by
    rw [hTF]
    exact add_conjTranspose_mul_add_mul_mul_eq W hBA hQA hRB hRh
  have hGB : T⁻¹ * Bᴴ = A - T⁻¹ * (F * A) := by
    have hB : Bᴴ = T * A - F * A := by rw [hTA, add_sub_cancel_left]
    rw [hB, Matrix.mul_sub, ← Matrix.mul_assoc, nonsing_inv_mul _ hT, Matrix.one_mul]
  have hBG : B * T⁻¹ = Aᴴ - (F * A)ᴴ * T⁻¹ := by
    have h := congrArg Matrix.conjTranspose hGB
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, hTh,
      conjTranspose_sub, conjTranspose_mul, conjTranspose_nonsing_inv, hTh] at h
  rw [h114]
  set G := T⁻¹ with hG
  set Wd := F * A with hWd
  set Θ := Aᴴ * Wd - Wdᴴ * G * Wd with hΘ
  have hAh : Aᴴ = B * G + Wdᴴ * G := by rw [hBG, sub_add_cancel]
  have hNR : N * R = R + N * Θ := by
    have h := hN'
    rw [Matrix.mul_sub] at h
    exact eq_add_of_sub_eq h
  have hRBG : R * (B * G) = B * G := by rw [← Matrix.mul_assoc, hRB]
  have hkey : N * (B * G) = B * G + N * Θ * (B * G) := by
    calc N * (B * G) = N * R * (B * G) := by rw [Matrix.mul_assoc, hRBG]
      _ = B * G + N * Θ * (B * G) := by rw [hNR, Matrix.add_mul, hRBG]
  rw [← hBG]
  calc G - (A - G * Wd) * N * (B * G) + A * Aᴴ
      = G - A * (N * (B * G)) + G * Wd * N * (B * G) + A * Aᴴ := by
        rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc A N]
        abel
    _ = G - A * (B * G + N * Θ * (B * G)) + G * Wd * N * (B * G) +
        A * (B * G + Wdᴴ * G) := by rw [hkey, ← hAh]
    _ = G - A * N * Θ * (B * G) + G * Wd * N * (B * G) + A * Wdᴴ * G := by
        simp only [Matrix.mul_add, Matrix.mul_assoc]
        abel

omit [Fintype σ] in
/-- **The inverse of the pulled penalised form, with `A` acting after `𝒲` or `𝒲ᴴ` only**: under
the hypotheses of `Matrix.inv_conjTranspose_mul_mul_add_eq_sub_mul_mul_add_of_wardDefect`
(`G = T⁻¹`, `𝒲 = F A`, `N₀` a two-sided inverse of `R - Θ₀` on the corner), the inverse of the
pulled form is `G - A N₀ (B G 𝒲 B G) + G (𝒲 B G + 𝒲 N₀ (B G 𝒲 B G)) + A 𝒲ᴴ G`. Applied to `f`,
with `w = G f` and `r = 𝒲 B w`, it is `w - A N₀ B G r + G (r + 𝒲 N₀ B G r) + A 𝒲ᴴ w`. Proof:
`Θ₀ B G = (Aᴴ - 𝒲ᴴ G) 𝒲 B G = B G 𝒲 B G` (the Ward identity with a defect) and
`N₀ B G = B G + N₀ Θ₀ B G`. -/
theorem inv_conjTranspose_mul_mul_add_eq_sub_mul_inv_mul_add_of_wardDefect [Fintype σ]
    {T F : Matrix ι ι 𝕜} (hT : IsUnit T.det) (hTh : Tᴴ = T) {Q : Matrix κ ι 𝕜}
    {B : Matrix σ ι 𝕜} {W : Matrix κ κ 𝕜} {A : Matrix ι σ 𝕜} {R N : Matrix σ σ 𝕜}
    (hTF : T = F + Bᴴ * B + Qᴴ * W * Q) (hBA : B * A = R) (hQA : Q * A = 0) (hRB : R * B = B)
    (hRh : Rᴴ = R) (hAR : A * R = A)
    (hN : (R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A))) * N = R)
    (hN' : N * (R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A))) = R) :
    ((1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q)⁻¹ =
      T⁻¹ - A * N * (B * T⁻¹ * (F * A) * (B * T⁻¹)) +
        T⁻¹ * (F * A * (B * T⁻¹) + F * A * N * (B * T⁻¹ * (F * A) * (B * T⁻¹))) +
        A * (F * A)ᴴ * T⁻¹ := by
  classical
  have hb := inv_conjTranspose_mul_mul_add_eq_sub_mul_mul_add_of_wardDefect hT hTh hTF hBA hQA
    hRB hRh hAR hN hN'
  have hTA : T * A = F * A + Bᴴ := by
    rw [hTF]
    exact add_conjTranspose_mul_add_mul_mul_eq W hBA hQA hRB hRh
  have hGB : T⁻¹ * Bᴴ = A - T⁻¹ * (F * A) := by
    have hB : Bᴴ = T * A - F * A := by rw [hTA, add_sub_cancel_left]
    rw [hB, Matrix.mul_sub, ← Matrix.mul_assoc, nonsing_inv_mul _ hT, Matrix.one_mul]
  have hBG : B * T⁻¹ = Aᴴ - (F * A)ᴴ * T⁻¹ := by
    have h := congrArg Matrix.conjTranspose hGB
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, hTh,
      conjTranspose_sub, conjTranspose_mul, conjTranspose_nonsing_inv, hTh] at h
  rw [hb]
  set G := T⁻¹ with hG
  set Wd := F * A with hWd
  set Θ := Aᴴ * Wd - Wdᴴ * G * Wd with hΘ
  have hNR : N * R = R + N * Θ := by
    have h := hN'
    rw [Matrix.mul_sub] at h
    exact eq_add_of_sub_eq h
  have hRBG : R * (B * G) = B * G := by rw [← Matrix.mul_assoc, hRB]
  have hkey : N * (B * G) = B * G + N * (Θ * (B * G)) := by
    calc N * (B * G) = N * R * (B * G) := by rw [Matrix.mul_assoc, hRBG]
      _ = B * G + N * (Θ * (B * G)) := by rw [hNR, Matrix.add_mul, hRBG, Matrix.mul_assoc]
  have hΘBG : Θ * (B * G) = B * (G * (Wd * (B * G))) := by
    calc Θ * (B * G) = (Aᴴ - Wdᴴ * G) * (Wd * (B * G)) := by
          rw [hΘ, Matrix.sub_mul, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
      _ = B * (G * (Wd * (B * G))) := by rw [← hBG, Matrix.mul_assoc]
  simp only [Matrix.mul_assoc, Matrix.mul_add]
  rw [hkey, hΘBG]
  simp only [Matrix.mul_add]

omit [Fintype σ] in
/-- **The pulled inverse applied to a source, with `A` acting after `𝒲` or `𝒲ᴴ` only**: under the
hypotheses of `Matrix.inv_conjTranspose_mul_mul_add_eq_sub_mul_inv_mul_add_of_wardDefect`
(`G = T⁻¹`, `𝒲 = F A`, `N₀` a two-sided inverse of `R - Θ₀` on the corner), for every source `f`,
`w = G f` and `r = 𝒲 (B w)`, the pulled form `Πᴴ F Π + Bᴴ B + Qᴴ W Q`, `Π = 1 - A B`, has
`(Πᴴ F Π + Bᴴ B + Qᴴ W Q)⁻¹ f = w - A (N₀ (B (G r))) + G (r + 𝒲 (N₀ (B (G r)))) + A (𝒲ᴴ w)`: the
matrix identity applied to `f`. -/
theorem inv_conjTranspose_mul_mul_add_mulVec_eq_of_wardDefect [Fintype σ]
    {T F : Matrix ι ι 𝕜} (hT : IsUnit T.det) (hTh : Tᴴ = T) {Q : Matrix κ ι 𝕜}
    {B : Matrix σ ι 𝕜} {W : Matrix κ κ 𝕜} {A : Matrix ι σ 𝕜} {R N : Matrix σ σ 𝕜}
    (hTF : T = F + Bᴴ * B + Qᴴ * W * Q) (hBA : B * A = R) (hQA : Q * A = 0) (hRB : R * B = B)
    (hRh : Rᴴ = R) (hAR : A * R = A)
    (hN : (R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A))) * N = R)
    (hN' : N * (R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A))) = R)
    (f w r : ι → 𝕜) (hw : w = T⁻¹ *ᵥ f) (hr : r = (F * A) *ᵥ (B *ᵥ w)) :
    ((1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q)⁻¹ *ᵥ f =
      w - A *ᵥ (N *ᵥ (B *ᵥ (T⁻¹ *ᵥ r))) +
        T⁻¹ *ᵥ (r + (F * A) *ᵥ (N *ᵥ (B *ᵥ (T⁻¹ *ᵥ r)))) + A *ᵥ ((F * A)ᴴ *ᵥ w) := by
  rw [inv_conjTranspose_mul_mul_add_eq_sub_mul_inv_mul_add_of_wardDefect hT hTh hTF hBA hQA hRB
    hRh hAR hN hN', hr, hw]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mul_add,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **The inverse of the gauge-fixed pulled-back form applied to a source, with `P` acting after
`𝒲` or `𝒲ᴴ` only**: for the Landau data `(D, Q', a', g, R)` (`(Dᴴ D + Q'ᴴ a' Q') g = 1`,
`Q' g R = 0`, `R` a Hermitian projection), a constraint `Q` killing the gauge directions of
`ker Q'`, `T = F + D R Dᴴ + Qᴴ W Q` positive definite, `P = D g R`, `𝒲 = F P` and
`Θ₀ = Pᴴ 𝒲 - 𝒲ᴴ T⁻¹ 𝒲`: some `N₀` has `(R - Θ₀) N₀ = R` and `N₀ (R - Θ₀) = R`, and for every such
`N₀`, source `f`, `w = T⁻¹ f` and `r = 𝒲 (R Dᴴ w)`, the form `Πᴴ F Π + D R Dᴴ + Qᴴ W Q`,
`Π = 1 - D g R Dᴴ`, has the inverse
`(Πᴴ F Π + D R Dᴴ + Qᴴ W Q)⁻¹ f = w - P (N₀ (R Dᴴ (T⁻¹ r))) + T⁻¹ (r + 𝒲 (N₀ (R Dᴴ (T⁻¹ r)))) +
P (𝒲ᴴ w)`. These are `Matrix.PosDef.exists_sub_mul_eq_and_mul_sub_eq_of_wardDefect_inv` and
`Matrix.inv_conjTranspose_mul_mul_add_mulVec_eq_of_wardDefect` at `A = P`, `B = R Dᴴ`, for which
`B A = R`, `Q A = 0`, `R B = B`, `A R = A`, `A B = D g R Dᴴ` and `Bᴴ B = D R Dᴴ`. -/
theorem PosDef.inv_pullbackGaugeForm_mulVec_eq_of_landau [DecidableEq σ] {ς : Type*}
    [Fintype ς] {D : Matrix ι σ 𝕜} {Q' : Matrix ς σ 𝕜} {a' : Matrix ς ς 𝕜} {g R : Matrix σ σ 𝕜}
    {Q : Matrix κ ι 𝕜} (hg : (Dᴴ * D + Q'ᴴ * a' * Q') * g = 1) (hQ'gR : Q' * g * R = 0)
    (hRR : R * R = R) (hRh : Rᴴ = R) (hQD : ∀ v, Q' *ᵥ v = 0 → Q *ᵥ (D *ᵥ v) = 0)
    {F T : Matrix ι ι 𝕜} {W : Matrix κ κ 𝕜} (hTF : T = F + D * R * Dᴴ + Qᴴ * W * Q)
    (hT : T.PosDef) :
    (∃ N : Matrix σ σ 𝕜, (R - ((D * g * R)ᴴ * (F * (D * g * R)) - (F * (D * g * R))ᴴ * T⁻¹ *
        (F * (D * g * R)))) * N = R ∧
      N * (R - ((D * g * R)ᴴ * (F * (D * g * R)) - (F * (D * g * R))ᴴ * T⁻¹ *
        (F * (D * g * R)))) = R) ∧
    ∀ N : Matrix σ σ 𝕜, (R - ((D * g * R)ᴴ * (F * (D * g * R)) - (F * (D * g * R))ᴴ * T⁻¹ *
        (F * (D * g * R)))) * N = R →
      N * (R - ((D * g * R)ᴴ * (F * (D * g * R)) - (F * (D * g * R))ᴴ * T⁻¹ *
        (F * (D * g * R)))) = R →
      ∀ f w r : ι → 𝕜, w = T⁻¹ *ᵥ f → r = (F * (D * g * R)) *ᵥ ((R * Dᴴ) *ᵥ w) →
        ((1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) + D * R * Dᴴ + Qᴴ * W * Q)⁻¹ *ᵥ f =
          w - (D * g * R) *ᵥ (N *ᵥ ((R * Dᴴ) *ᵥ (T⁻¹ *ᵥ r))) +
            T⁻¹ *ᵥ (r + (F * (D * g * R)) *ᵥ (N *ᵥ ((R * Dᴴ) *ᵥ (T⁻¹ *ᵥ r)))) +
            (D * g * R) *ᵥ ((F * (D * g * R))ᴴ *ᵥ w) := by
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
  refine ⟨hT.exists_sub_mul_eq_and_mul_sub_eq_of_wardDefect_inv hTF' hBA hQA hRB hRh hAR,
    fun N hN hN' f w r hw hr ↦ ?_⟩
  have h := inv_conjTranspose_mul_mul_add_mulVec_eq_of_wardDefect
    ((isUnit_iff_isUnit_det T).1 hT.isUnit) hT.isHermitian.eq hTF' hBA hQA hRB hRh hAR hN hN' f
    w r hw hr
  rwa [hAB, hBB] at h

end Matrix

/-- info:
'Matrix.mul_mul_mul_eq_and_mul_mul_mul_eq_of_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_mul_mul_eq_and_mul_mul_mul_eq_of_mul_eq

/-- info:
'Matrix.PosDef.exists_sub_mul_eq_and_mul_sub_eq_of_wardDefect_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.exists_sub_mul_eq_and_mul_sub_eq_of_wardDefect_inv

/-- info:
'Matrix.inv_conjTranspose_mul_mul_add_eq_sub_mul_mul_add_of_wardDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_conjTranspose_mul_mul_add_eq_sub_mul_mul_add_of_wardDefect

/-- info:
'Matrix.inv_conjTranspose_mul_mul_add_eq_sub_mul_inv_mul_add_of_wardDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_conjTranspose_mul_mul_add_eq_sub_mul_inv_mul_add_of_wardDefect

/-- info:
'Matrix.inv_conjTranspose_mul_mul_add_mulVec_eq_of_wardDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_conjTranspose_mul_mul_add_mulVec_eq_of_wardDefect

/-- info:
'Matrix.PosDef.inv_pullbackGaugeForm_mulVec_eq_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.inv_pullbackGaugeForm_mulVec_eq_of_landau
