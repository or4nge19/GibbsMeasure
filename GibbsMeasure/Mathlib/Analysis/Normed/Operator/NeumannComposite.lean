/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The Neumann series of a perturbed Green operator

Let `G₀ : F →L X` be a Green operator (`X` complete) and `Θ : X →L F` a perturbation of its inverse
with `‖G₀ Θ‖ < 1`. Then

* `ContinuousLinearMap.hasSum_comp_pow_comp`: `∑_n G₀ (Θ G₀)ⁿ = (1 - G₀ Θ)⁻¹ G₀`, the perturbed
  Green operator `G = ∑_n G₀ (Θ G₀)ⁿ`, the form of `G^J_π` in [CA] I:13729 (T. Bałaban, CMP 99
  (1985), 389, (3.134)–(3.135)), here for abstract `G₀`, `Θ`;
* `ContinuousLinearMap.norm_ringInverse_one_sub_comp_le`: `‖G‖ ≤ 2 ‖G₀‖` if `‖G₀ Θ‖ ≤ 1/2`;
* `ContinuousLinearMap.sub_comp_ringInverse_one_sub_comp`,
  `ContinuousLinearMap.ringInverse_one_sub_comp_comp_sub`: `G⁻¹ = G₀⁻¹ - Θ`, for `Δ = G₀⁻¹`;
* `ContinuousLinearMap.hasFDerivAt_ringInverse_one_sub_comp`: for `Θ` linear in a parameter `J`,
  `D_J G [J̇] = G Θ(J̇) G`, and `norm_comp_comp_ringInverse_one_sub_comp_le`:
  `‖G Θ(J̇) G‖ ≤ 4 ‖G₀‖ ‖G₀ Θ(J̇)‖`;
* `ContinuousLinearMap.comp_comp_ringInverse_one_add_sub_comp`,
  `ContinuousLinearMap.hasSum_and_norm_comp_ringInverse_one_add_sub_comp_le`: the perturbed right
  inverse (research note RS18 r5 (R5.16)): if `Q R = 1` and `δ = ‖(Q' - Q) R‖ < 1`, then
  `R' = R (1 + (Q' - Q) R)⁻¹ = ∑_n R (-(Q' - Q) R)ⁿ` has `Q' R' = 1` and `‖R'‖ ≤ ‖R‖ / (1 - δ)`
  (target side, `F` complete: `hasSum_comp_pow_of_norm_comp_lt`);
* `ContinuousLinearMap.norm_comp_insertion_le`: for `Θ = k Λ + Λᵀ j + Λᵀ (m₃ D + Dᵀ m₄) Λ`,
  `‖G₀ Θ‖ ≤ ‖G₀‖ ‖k‖ ‖Λ‖ + ‖G₀ Λᵀ‖ (‖j‖ + ‖m₃‖ ‖D Λ‖) + ‖G₀ Λᵀ Dᵀ‖ ‖m₄‖ ‖Λ‖`: only the composite
  norms of `G₀ Λᵀ` and `G₀ Λᵀ Dᵀ` enter.

These are research note rs19 (R4-31)–(R4-33), which reduce [CA] (J1)–(J2) (I:13741–13752) at
`Θ = Θ'_J` (built from `LatticeGauge.currentSiteInsertion`, `LatticeGauge.currentLinkInsertion`,
`LatticeGauge.currentGaugeInsertion`) to the composite bounds (R4-30) of the actual propagators
`G₀`, `Λ`; those bounds are owed (O1, Divergences D1).

Searched (pin d13f23b7): `NormedRing.inverse_one_sub`, `geom_series_eq_inverse`,
`hasFDerivAt_ringInverse`; no composite `G₀ (Θ G₀)ⁿ` form.
-/

@[expose] public section

open NormedRing

namespace ContinuousLinearMap

variable {𝕜 X F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem comp_pow_comp_eq (G₀ : F →L[𝕜] X) (Θ : X →L[𝕜] F) (n : ℕ) :
    G₀ ∘L ((Θ ∘L G₀) ^ n) = ((G₀ ∘L Θ) ^ n) ∘L G₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_def, mul_def, comp_assoc, ← comp_assoc G₀ Θ, ih]
    simp only [comp_assoc]

section RightInverse

variable [CompleteSpace F]

/-- **The Neumann series on the target side**: `∑_n G₀ (Θ G₀)ⁿ = G₀ (1 - Θ G₀)⁻¹` if
`‖Θ G₀‖ < 1`. -/
theorem hasSum_comp_pow_of_norm_comp_lt (G₀ : F →L[𝕜] X) (Θ : X →L[𝕜] F) (h : ‖Θ ∘L G₀‖ < 1) :
    HasSum (fun n ↦ G₀ ∘L ((Θ ∘L G₀) ^ n)) (G₀ ∘L Ring.inverse (1 - Θ ∘L G₀)) :=
  (compL 𝕜 F F X G₀).hasSum (hasSum_geom_series_inverse _ h)

/-- **The perturbed right inverse** (research note RS18 r5 (R5.16)): if `Q R = 1` and
`δ = ‖(Q' - Q) R‖ < 1`, then `R' = R (1 + (Q' - Q) R)⁻¹` is a right inverse of `Q'`. Its range
lies in that of `R`. -/
theorem comp_comp_ringInverse_one_add_sub_comp (Q Q' : X →L[𝕜] F) (R : F →L[𝕜] X)
    (hQR : Q ∘L R = ContinuousLinearMap.id 𝕜 F) (h : ‖(Q' - Q) ∘L R‖ < 1) :
    Q' ∘L (R ∘L Ring.inverse (1 + (Q' - Q) ∘L R)) = ContinuousLinearMap.id 𝕜 F := by
  have hu : IsUnit (1 + (Q' - Q) ∘L R) := by
    rw [← sub_neg_eq_add]
    exact isUnit_one_sub_of_norm_lt_one (by rwa [norm_neg])
  have hQ' : Q' ∘L R = 1 + (Q' - Q) ∘L R := by
    rw [sub_comp, hQR]
    exact (add_sub_cancel (1 : F →L[𝕜] F) _).symm
  rw [← comp_assoc, hQ', ← mul_def, Ring.mul_inverse_cancel _ hu]
  rfl

/-- **(R5.16), the series and the bound**: the perturbed right inverse is
`R' = ∑_n R (-(Q' - Q) R)ⁿ` and `‖R'‖ ≤ ‖R‖ / (1 - δ)`, `δ = ‖(Q' - Q) R‖ < 1`. -/
theorem hasSum_and_norm_comp_ringInverse_one_add_sub_comp_le (Q Q' : X →L[𝕜] F)
    (R : F →L[𝕜] X) (h : ‖(Q' - Q) ∘L R‖ < 1) :
    HasSum (fun n ↦ R ∘L ((-((Q' - Q) ∘L R)) ^ n))
        (R ∘L Ring.inverse (1 + (Q' - Q) ∘L R)) ∧
      ‖R ∘L Ring.inverse (1 + (Q' - Q) ∘L R)‖ ≤ ‖R‖ / (1 - ‖(Q' - Q) ∘L R‖) := by
  refine ⟨?_, ?_⟩
  · have := (compL 𝕜 F F X R).hasSum
      (hasSum_geom_series_inverse (-((Q' - Q) ∘L R)) (by rwa [norm_neg]))
    rw [sub_neg_eq_add] at this
    exact this
  · have h1 : ‖Ring.inverse (1 : F →L[𝕜] F)‖ ≤ 1 := by
      rw [Ring.inverse_one]
      exact norm_id_le
    obtain ⟨-, hn⟩ := isUnit_and_norm_ringInverse_le_div (B := 1 + (Q' - Q) ∘L R) isUnit_one h1
      (by rw [add_sub_cancel_left]) (by rwa [one_mul])
    rw [one_mul, one_div] at hn
    rw [div_eq_mul_inv]
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

end RightInverse

variable [CompleteSpace X]

/-- **The perturbed Green operator as a Neumann series**: `∑_n G₀ (Θ G₀)ⁿ = (1 - G₀ Θ)⁻¹ G₀`. -/
theorem hasSum_comp_pow_comp (G₀ : F →L[𝕜] X) (Θ : X →L[𝕜] F) (h : ‖G₀ ∘L Θ‖ < 1) :
    HasSum (fun n ↦ G₀ ∘L ((Θ ∘L G₀) ^ n)) (Ring.inverse (1 - G₀ ∘L Θ) ∘L G₀) := by
  simp only [comp_pow_comp_eq]
  exact ((compL 𝕜 F X X).flip G₀).hasSum (hasSum_geom_series_inverse _ h)

/-- `‖(1 - G₀ Θ)⁻¹ G₀‖ ≤ 2 ‖G₀‖` if `‖G₀ Θ‖ ≤ 1/2`. -/
theorem norm_ringInverse_one_sub_le {T : X →L[𝕜] X} (h : ‖T‖ ≤ 1 / 2) :
    IsUnit (1 - T) ∧ ‖Ring.inverse (1 - T)‖ ≤ 2 := by
  have h1 : ‖Ring.inverse (1 : X →L[𝕜] X)‖ ≤ 1 := by
    rw [Ring.inverse_one]
    exact norm_id_le
  have := isUnit_and_norm_ringInverse_le (B := 1 - T) isUnit_one h1
    (by rw [sub_sub_cancel_left, norm_neg, one_mul]; exact h)
  rwa [mul_one] at this

theorem norm_ringInverse_one_sub_comp_le (G₀ : F →L[𝕜] X) (Θ : X →L[𝕜] F)
    (h : ‖G₀ ∘L Θ‖ ≤ 1 / 2) : ‖Ring.inverse (1 - G₀ ∘L Θ) ∘L G₀‖ ≤ 2 * ‖G₀‖ :=
  (opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_ringInverse_one_sub_le h).2 (norm_nonneg _))

/-- **`G⁻¹ = G₀⁻¹ - Θ`, right inverse**: if `Δ G₀ = 1` then `(Δ - Θ) (1 - G₀ Θ)⁻¹ G₀ = 1`. -/
theorem sub_comp_ringInverse_one_sub_comp (G₀ : F →L[𝕜] X) (Θ : X →L[𝕜] F) (Δ : X →L[𝕜] F)
    (hΔ : Δ ∘L G₀ = ContinuousLinearMap.id 𝕜 F) (h : ‖G₀ ∘L Θ‖ < 1) :
    (Δ - Θ) ∘L (Ring.inverse (1 - G₀ ∘L Θ) ∘L G₀) = ContinuousLinearMap.id 𝕜 F := by
  have hu : IsUnit (1 - G₀ ∘L Θ) := isUnit_one_sub_of_norm_lt_one h
  have hΔΘ : Δ - Θ = Δ ∘L (1 - G₀ ∘L Θ) := by
    rw [comp_sub, ← comp_assoc, hΔ, id_comp]
    rfl
  rw [hΔΘ, comp_assoc, ← comp_assoc _ _ G₀, ← mul_def, Ring.mul_inverse_cancel _ hu]
  exact hΔ

/-- **`G⁻¹ = G₀⁻¹ - Θ`, left inverse**: if `G₀ Δ = 1` then `(1 - G₀ Θ)⁻¹ G₀ (Δ - Θ) = 1`. -/
theorem ringInverse_one_sub_comp_comp_sub (G₀ : F →L[𝕜] X) (Θ : X →L[𝕜] F) (Δ : X →L[𝕜] F)
    (hG : G₀ ∘L Δ = ContinuousLinearMap.id 𝕜 X) (h : ‖G₀ ∘L Θ‖ < 1) :
    (Ring.inverse (1 - G₀ ∘L Θ) ∘L G₀) ∘L (Δ - Θ) = ContinuousLinearMap.id 𝕜 X := by
  have hu : IsUnit (1 - G₀ ∘L Θ) := isUnit_one_sub_of_norm_lt_one h
  rw [comp_assoc, comp_sub, hG, ← mul_def]
  exact Ring.inverse_mul_cancel _ hu

/-- **The derivative in a parameter** (rs19 (R4-33)): for `Θ` linear in `J`, the perturbed Green
operator `G(J) = (1 - G₀ Θ(J))⁻¹ G₀` has derivative `J̇ ↦ G(J) Θ(J̇) G(J)`. -/
theorem hasFDerivAt_ringInverse_one_sub_comp {𝒥 : Type*} [NormedAddCommGroup 𝒥]
    [NormedSpace 𝕜 𝒥] (G₀ : F →L[𝕜] X) (Θ : 𝒥 →L[𝕜] X →L[𝕜] F) (J : 𝒥)
    (h : ‖G₀ ∘L Θ J‖ < 1) : ∃ L : 𝒥 →L[𝕜] F →L[𝕜] X,
      HasFDerivAt (fun J ↦ Ring.inverse (1 - G₀ ∘L Θ J) ∘L G₀) L J ∧
      ∀ J', L J' = (Ring.inverse (1 - G₀ ∘L Θ J) ∘L G₀) ∘L Θ J' ∘L
        (Ring.inverse (1 - G₀ ∘L Θ J) ∘L G₀) := by
  set u := Units.oneSub (G₀ ∘L Θ J) h
  have hg : HasFDerivAt (fun J ↦ (1 : X →L[𝕜] X) - G₀ ∘L Θ J)
      (-(compL 𝕜 X F X G₀ ∘L Θ)) J := by
    exact (((compL 𝕜 X F X G₀) ∘L Θ).hasFDerivAt (x := J)).const_sub 1
  have hinv : HasFDerivAt Ring.inverse (-mulLeftRight 𝕜 (X →L[𝕜] X) ↑u⁻¹ ↑u⁻¹)
      ((1 : X →L[𝕜] X) - G₀ ∘L Θ J) := hasFDerivAt_ringInverse u
  have hcomp := ((compL 𝕜 F X X).flip G₀).hasFDerivAt.comp J (hinv.comp J hg)
  refine ⟨_, hcomp, fun J' ↦ ?_⟩
  have hu : Ring.inverse (1 - G₀ ∘L Θ J) = ↑u⁻¹ := inverse_one_sub _ h
  rw [hu]
  simp [mulLeftRight_apply, mul_def, comp_assoc]

/-- `‖G Θ(J̇) G‖ ≤ 4 ‖G₀‖ ‖G₀ Θ(J̇)‖` for `G = (1 - G₀ Θ)⁻¹ G₀` and `‖G₀ Θ‖ ≤ 1/2`. -/
theorem norm_comp_comp_ringInverse_one_sub_comp_le (G₀ : F →L[𝕜] X) (Θ Θ' : X →L[𝕜] F)
    (h : ‖G₀ ∘L Θ‖ ≤ 1 / 2) :
    ‖(Ring.inverse (1 - G₀ ∘L Θ) ∘L G₀) ∘L Θ' ∘L (Ring.inverse (1 - G₀ ∘L Θ) ∘L G₀)‖ ≤
      4 * ‖G₀‖ * ‖G₀ ∘L Θ'‖ := by
  have h2 := (norm_ringInverse_one_sub_le h).2
  have hG := norm_ringInverse_one_sub_comp_le G₀ Θ h
  set R := Ring.inverse (1 - G₀ ∘L Θ)
  have he : (R ∘L G₀) ∘L Θ' ∘L (R ∘L G₀) = R ∘L (G₀ ∘L Θ') ∘L (R ∘L G₀) := by
    simp only [comp_assoc]
  rw [he]
  calc ‖R ∘L (G₀ ∘L Θ') ∘L (R ∘L G₀)‖ ≤ ‖R‖ * (‖G₀ ∘L Θ'‖ * ‖R ∘L G₀‖) :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
          (norm_nonneg _))
    _ ≤ 2 * (‖G₀ ∘L Θ'‖ * (2 * ‖G₀‖)) := by gcongr
    _ = 4 * ‖G₀‖ * ‖G₀ ∘L Θ'‖ := by ring

omit [CompleteSpace X] in
/-- **The free-current composite bound** (rs19 (R4-31)): for
`Θ = k Λ + Λᵀ j + Λᵀ (m₃ D + Dᵀ m₄) Λ`, only `‖G₀‖`, `‖G₀ Λᵀ‖` and `‖G₀ Λᵀ Dᵀ‖` enter:
`‖G₀ Θ‖ ≤ ‖G₀‖ ‖k‖ ‖Λ‖ + ‖G₀ Λᵀ‖ (‖j‖ + ‖m₃‖ ‖D Λ‖) + ‖G₀ Λᵀ Dᵀ‖ ‖m₄‖ ‖Λ‖`. -/
theorem norm_comp_insertion_le {S V₀ V₁ : Type*} [NormedAddCommGroup S] [NormedSpace 𝕜 S]
    [NormedAddCommGroup V₀] [NormedSpace 𝕜 V₀] [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁]
    (G₀ : F →L[𝕜] X) (Λ : X →L[𝕜] V₀) (D : V₀ →L[𝕜] V₁) (ΛT : S →L[𝕜] F) (DT : F →L[𝕜] S)
    (k : V₀ →L[𝕜] F) (j : X →L[𝕜] S) (m₃ : V₁ →L[𝕜] S) (m₄ : V₀ →L[𝕜] F) :
    ‖G₀ ∘L (k ∘L Λ + ΛT ∘L j + ΛT ∘L (m₃ ∘L D + DT ∘L m₄) ∘L Λ)‖ ≤
      ‖G₀‖ * ‖k‖ * ‖Λ‖ + ‖G₀ ∘L ΛT‖ * (‖j‖ + ‖m₃‖ * ‖D ∘L Λ‖) +
        ‖G₀ ∘L ΛT ∘L DT‖ * ‖m₄‖ * ‖Λ‖ := by
  have he : G₀ ∘L (k ∘L Λ + ΛT ∘L j + ΛT ∘L (m₃ ∘L D + DT ∘L m₄) ∘L Λ) =
      G₀ ∘L k ∘L Λ + (G₀ ∘L ΛT) ∘L j + (G₀ ∘L ΛT) ∘L m₃ ∘L (D ∘L Λ) +
        (G₀ ∘L ΛT ∘L DT) ∘L m₄ ∘L Λ := by
    simp only [comp_add, add_comp, comp_assoc]
    abel
  rw [he]
  have h₁ := opNorm_comp_le G₀ (k ∘L Λ)
  have h₁' := opNorm_comp_le k Λ
  have h₂ := opNorm_comp_le (G₀ ∘L ΛT) j
  have h₃ := opNorm_comp_le (G₀ ∘L ΛT) (m₃ ∘L (D ∘L Λ))
  have h₃' := opNorm_comp_le m₃ (D ∘L Λ)
  have h₄ := opNorm_comp_le (G₀ ∘L ΛT ∘L DT) (m₄ ∘L Λ)
  have h₄' := opNorm_comp_le m₄ Λ
  have s₁ := norm_add_le (G₀ ∘L k ∘L Λ + (G₀ ∘L ΛT) ∘L j + (G₀ ∘L ΛT) ∘L m₃ ∘L (D ∘L Λ))
    ((G₀ ∘L ΛT ∘L DT) ∘L m₄ ∘L Λ)
  have s₂ := norm_add_le (G₀ ∘L k ∘L Λ + (G₀ ∘L ΛT) ∘L j) ((G₀ ∘L ΛT) ∘L m₃ ∘L (D ∘L Λ))
  have s₃ := norm_add_le (G₀ ∘L k ∘L Λ) ((G₀ ∘L ΛT) ∘L j)
  have := norm_nonneg G₀
  have := norm_nonneg (G₀ ∘L ΛT)
  have := norm_nonneg (G₀ ∘L ΛT ∘L DT)
  nlinarith [mul_le_mul_of_nonneg_left h₁' (norm_nonneg G₀),
    mul_le_mul_of_nonneg_left h₃' (norm_nonneg (G₀ ∘L ΛT)),
    mul_le_mul_of_nonneg_left h₄' (norm_nonneg (G₀ ∘L ΛT ∘L DT))]

end ContinuousLinearMap
