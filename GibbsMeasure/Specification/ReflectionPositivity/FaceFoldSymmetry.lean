/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.ReflectionPositivity.FaceFoldLaw

/-!
# Symmetries of the folded sum that commute with the faces

YM4/LP `lp:lem-fold-domination` (`YM4/LP/YM4_LP.tex` L1031, L1066–1068, upstream `58f1e2e`): the
folded sum `S_f = faceFoldSum θ₀ θ₁ M s` of `FaceChessboard` is invariant under every transformation
`τ` that commutes with the two faces `θ₀`, `θ₁` and leaves the source `s` invariant (LP's
"`S_f` is invariant under `Q_f`", its tangential part); so is the folded law `μ.tilted (t S_f)` when
`μ` is, and the `τ`-translates of an observable have the same expectation under it ("the source
terms all have the same mean by `Q_f` periodicity"). Stated once for a random field `S → E`.

* `commute_transformObsAut_reflObsAut`: the action of a transformation commuting with `θ` commutes
  with the reflection of the observables by `θ`.
* `faceFoldSum_toFun_of_commute`: `S_f ∘ τ = S_f` (the action commutes with every copy,
  `commute_wallCopy`, and fixes `s`).
* `measurePreserving_tilted_faceFoldSum_of_commute`: the folded law is `τ`-invariant.
* `integral_comp_tilted_faceFoldSum_of_commute`: `μ_t(b ∘ τ) = μ_t(b)` for every observable `b`.

Instance: the tangential translations of the tori `ℤᵈ ⧸ Γ` at a mirror normal
(`LatticeGauge.MirrorFold`). The diagonal `LatticeGauge.diagFoldSum_comp_congr_addLeft_of_eq`
(`FoldDomination`) proves the case of the diagonal faces with their own reflection `diagReflAut`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure

namespace RandomField

variable {S E : Type*} [MeasurableSpace E] {θ θ₀ θ₁ τ : Transformation S E}

/-- **An action commutes with the reflection by a transformation commuting with it**:
`T_τ Θ_θ = Θ_θ T_τ` when `τ θ = θ τ` (`transformObsAut_mul_reflObsAut_mul_inv`). -/
theorem commute_transformObsAut_reflObsAut (h : Commute τ θ) :
    Commute (transformObsAut τ) (reflObsAut θ) := by
  have key := transformObsAut_mul_reflObsAut_mul_inv τ θ
  rw [h.eq, mul_inv_cancel_right] at key
  exact mul_inv_eq_iff_eq_mul.1 key

/-- **The folded sum is invariant under a transformation commuting with the two faces and leaving
the source invariant** (YM4/LP L1031: "`S_f` is invariant under `Q_f`", the tangential part): the
action of `τ` commutes with every copy (`commute_wallCopy`) and fixes `s`. -/
theorem faceFoldSum_toFun_of_commute (h₀ : Commute τ θ₀) (h₁ : Commute τ θ₁) (M : ℕ) [NeZero M]
    {s : (S → E) → ℝ} (hs : ∀ U, s (τ.toFun U) = s U) (U : S → E) :
    faceFoldSum θ₀ θ₁ M s (τ.toFun U) = faceFoldSum θ₀ θ₁ M s U := by
  have hx : transformObsAut τ (fun U ↦ (s U : ℂ)) = fun U ↦ (s U : ℂ) := funext fun V ↦ by
    have e : τ.toFun (τ⁻¹.toFun V) = V := τ.toFun_inv_toFun V
    rw [transformObsAut_apply, ← hs, e]
  unfold faceFoldSum
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hc := commute_wallCopy (commute_transformObsAut_reflObsAut h₀)
    (commute_transformObsAut_reflObsAut h₁) 0 (z.val : ℤ)
  have h := DFunLike.congr_fun hc.eq (fun U ↦ (s U : ℂ))
  rw [MulAut.mul_apply, MulAut.mul_apply, hx] at h
  have h' := congrFun h (τ.toFun U)
  have e : τ⁻¹.toFun (τ.toFun U) = U := τ.inv_toFun_toFun U
  rw [transformObsAut_apply, e] at h'
  rw [← h']

variable {μ : Measure (S → E)}

/-- **The folded law is invariant under a transformation commuting with the two faces and leaving
the source invariant**, when the unperturbed law is (YM4/LP L1031, L1093: "the period `Q_f`"). -/
theorem measurePreserving_tilted_faceFoldSum_of_commute (hθ₀ : θ₀ * θ₀ = 1) (hθ₁ : θ₁ * θ₁ = 1)
    (h₀ : Commute τ θ₀) (h₁ : Commute τ θ₁) (M : ℕ) [NeZero M]
    (hτ : MeasurePreserving τ.toFun μ μ) {s : (S → E) → ℝ} (hsm : Measurable s)
    (hs : ∀ U, s (τ.toFun U) = s U) (t : ℝ) :
    MeasurePreserving τ.toFun (μ.tilted fun U ↦ t * faceFoldSum θ₀ θ₁ M s U)
      (μ.tilted fun U ↦ t * faceFoldSum θ₀ θ₁ M s U) :=
  hτ.tilted ((measurable_faceFoldSum hθ₀ hθ₁ M hsm).const_mul t) fun U ↦ by
    rw [faceFoldSum_toFun_of_commute h₀ h₁ M hs U]

/-- **The translates by such a transformation have the same expectation under the folded law**
(YM4/LP L1066–1068: the source terms "all have the same mean by `Q_f` periodicity"):
`μ_t(b ∘ τ) = μ_t(b)` for every real observable `b`. -/
theorem integral_comp_tilted_faceFoldSum_of_commute (hθ₀ : θ₀ * θ₀ = 1) (hθ₁ : θ₁ * θ₁ = 1)
    (h₀ : Commute τ θ₀) (h₁ : Commute τ θ₁) (M : ℕ) [NeZero M]
    (hτ : MeasurePreserving τ.toFun μ μ) {s : (S → E) → ℝ} (hsm : Measurable s)
    (hs : ∀ U, s (τ.toFun U) = s U) (t : ℝ) (b : (S → E) → ℝ) :
    ∫ U, b (τ.toFun U) ∂(μ.tilted fun U ↦ t * faceFoldSum θ₀ θ₁ M s U) =
      ∫ U, b U ∂(μ.tilted fun U ↦ t * faceFoldSum θ₀ θ₁ M s U) :=
  (measurePreserving_tilted_faceFoldSum_of_commute hθ₀ hθ₁ h₀ h₁ M hτ hsm hs t).integral_comp'
    (f := τ.toMeasurableEquiv) b

end RandomField
