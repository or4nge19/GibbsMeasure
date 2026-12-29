/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.ReflectionPositivity.FaceFoldLaw

/-!
# The copies of the folded sum as words in two faces

YM4/LP `lp:lem-fold-domination` (`YM4/LP/YM4_LP.tex` L1024–1033, upstream `58f1e2e`), stated once
for two reflections `θ₀`, `θ₁` of a random field `S → E` (the faces of `FaceChessboard`): the copy
of the slab `0` into the slab `2k` is the action of the translation `(θ₁ θ₀)^k`, the copy into the
slab `2k + 1` its composition with the reflection `θ₀` ("translated copies in the even slabs and
reflected copies in the odd slabs", L1027–1030), and the folded sum `S_f = faceFoldSum θ₀ θ₁ M s`
is invariant under every face and every product of two faces ("translations by `2w` and reflection
at height `c + H` generate the normal action", L1031–1033).

* `wallCopy_reflObsAut_two_mul`, `wallCopy_reflObsAut_two_mul_add_one`: the even and odd words.
* `faces_add_mul_of_faces`: faces `M` apart agree when `θ M = θ 0`.
* `faceFoldSum_toFun_int_of_faces`, `faceFoldSum_toFun_mul_of_faces`: `S_f ∘ θ_a = S_f` and
  `S_f ∘ θ_a θ_b = S_f` for all integers `a`, `b` (`faceFoldSum_toFun_of_faces` indexes the faces
  by `ZMod (2M)`).
* `faceFoldSum_toFun_zpow`: for two involutions with `(θ₁ θ₀)^M = 1`, `S_f ∘ (θ₁ θ₀)^k = S_f` (the
  faces `(θ₁ θ₀)^k θ₀` form a face family).

Instances: the faces of a mirror normal on the tori `ℤᵈ ⧸ Γ` (`LatticeGauge.MirrorFoldClasses`);
the diagonal `LatticeGauge.wallCopy_diagReflAut_even`, `wallCopy_diagReflAut_odd` and
`diagFoldSum_comp_congr_addLeft_smul` (`FoldDomination`) are the diagonal faces.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure

namespace RandomField

variable {S E : Type*} [MeasurableSpace E]

/-! ### The even and odd copies -/

section Words

variable (θ₀ θ₁ : Transformation S E)

/-- **The copy into an even slab is a translation** (YM4/LP L1027–1030): the copy of the slab `0`
into the slab `2k` is the action of `(θ₁ θ₀)^k`, `F ↦ F ∘ (θ₁ θ₀)^{-k}`. -/
theorem wallCopy_reflObsAut_two_mul (k : ℤ) :
    wallCopy (reflObsAut θ₀) (reflObsAut θ₁) 0 (2 * k) = transformObsAut ((θ₁ * θ₀) ^ k) := by
  rw [wallCopy, ite_eq_left (by rw [zero_add]; exact even_two_mul k), reflObsAut_mul_reflObsAut,
    show ((0 : ℤ) - 2 * k) / 2 = -k by omega, map_zpow, map_inv, inv_zpow', neg_neg]

/-- **The copy into an odd slab is a translation after the reflection `θ₀`** (YM4/LP L1027–1030):
the copy of the slab `0` into the slab `2k + 1` is `T_{(θ₁ θ₀)^{k + 1}} Θ_{θ₀}`. -/
theorem wallCopy_reflObsAut_two_mul_add_one (k : ℤ) :
    wallCopy (reflObsAut θ₀) (reflObsAut θ₁) 0 (2 * k + 1) =
      transformObsAut ((θ₁ * θ₀) ^ (k + 1)) * reflObsAut θ₀ := by
  have hodd : ¬ Even ((0 : ℤ) + (2 * k + 1)) := by
    rw [zero_add, Int.not_even_iff_odd]
    exact odd_two_mul_add_one k
  rw [wallCopy, ite_eq_right hodd, reflObsAut_mul_reflObsAut,
    show -(((0 : ℤ) + (2 * k + 1) + 1) / 2) = -(k + 1) by omega, map_zpow, map_inv, inv_zpow',
    neg_neg]

end Words

/-! ### The folded sum under the faces and their products -/

section Faces

variable {θ : ℤ → Transformation S E}

/-- **Faces `M` apart agree** when `θ M = θ 0`: `θ (a + M j) = θ a`. -/
theorem faces_add_mul_of_faces (hθ : ∀ a b c, θ a * θ b * θ c = θ (a - b + c)) {M : ℤ}
    (hM : θ M = θ 0) (a j : ℤ) : θ (a + M * j) = θ a := by
  have hup : ∀ x, θ (x + M) = θ x := fun x ↦ by
    have h := hθ x 0 M
    rw [hM, mul_assoc, mul_self_of_faces θ hθ 0, mul_one, sub_zero] at h
    exact h.symm
  induction j using Int.induction_on with
  | zero => rw [mul_zero, add_zero]
  | succ j ih => rw [mul_add, mul_one, ← add_assoc, hup, ih]
  | pred j ih =>
    have e : a + M * -(j : ℤ) = a + M * (-(j : ℤ) - 1) + M := by ring
    rw [← ih, e]
    exact (hup _).symm

/-- **The folded sum is invariant under every face**, at every integer height (YM4/LP L1031:
"invariant under all face reflections"). -/
theorem faceFoldSum_toFun_int_of_faces (hθ : ∀ a b c, θ a * θ b * θ c = θ (a - b + c)) {M : ℕ}
    [NeZero M] (hM : θ M = θ 0) (s : (S → E) → ℝ) (a : ℤ) (U : S → E) :
    faceFoldSum (θ 0) (θ 1) M s ((θ a).toFun U) = faceFoldSum (θ 0) (θ 1) M s U := by
  obtain ⟨j, hj⟩ : ((2 * M : ℕ) : ℤ) ∣ a - ((a : ZMod (2 * M)).val : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  have e : θ a = θ (((a : ZMod (2 * M)).val : ℤ)) := by
    rw [← faces_add_mul_of_faces hθ hM (((a : ZMod (2 * M)).val : ℤ)) (2 * j)]
    congr 1
    push_cast at hj
    linear_combination hj
  rw [e]
  exact faceFoldSum_toFun_of_faces hθ hM s _ U

/-- **The folded sum is invariant under every product of two faces** (YM4/LP L1031–1033: the
translations `θ_a θ_b` along the normal generate, with the faces, the normal action). -/
theorem faceFoldSum_toFun_mul_of_faces (hθ : ∀ a b c, θ a * θ b * θ c = θ (a - b + c)) {M : ℕ}
    [NeZero M] (hM : θ M = θ 0) (s : (S → E) → ℝ) (a b : ℤ) (U : S → E) :
    faceFoldSum (θ 0) (θ 1) M s ((θ a * θ b).toFun U) = faceFoldSum (θ 0) (θ 1) M s U := by
  rw [Transformation.mul_def, Transformation.comp_toFun, faceFoldSum_toFun_int_of_faces hθ hM,
    faceFoldSum_toFun_int_of_faces hθ hM]

end Faces

section Pair

variable {θ₀ θ₁ : Transformation S E}

/-- **The folded sum of two faces is invariant under their translations** (YM4/LP L1031–1033):
for involutions `θ₀`, `θ₁` with `(θ₁ θ₀)^M = 1`, `S_f ∘ (θ₁ θ₀)^k = S_f` for every integer `k`
(`θ_k = (θ₁ θ₀)^k θ₀` is a face family with `θ_0 = θ₀`, `θ_1 = θ₁`, `θ_M = θ_0` and
`(θ₁ θ₀)^k = θ_k θ_0`). -/
theorem faceFoldSum_toFun_zpow (h₀ : θ₀ * θ₀ = 1) (h₁ : θ₁ * θ₁ = 1) {M : ℕ} [NeZero M]
    (hM : (θ₁ * θ₀) ^ M = 1) (s : (S → E) → ℝ) (k : ℤ) (U : S → E) :
    faceFoldSum θ₀ θ₁ M s (((θ₁ * θ₀) ^ k).toFun U) = faceFoldSum θ₀ θ₁ M s U := by
  have hs : SemiconjBy θ₀ (θ₁ * θ₀) (θ₁ * θ₀)⁻¹ := by
    change θ₀ * (θ₁ * θ₀) = (θ₁ * θ₀)⁻¹ * θ₀
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right h₀, inv_eq_of_mul_eq_one_right h₁, mul_assoc]
  have key : ∀ b : ℤ, θ₀ * (θ₁ * θ₀) ^ b * θ₀ = (θ₁ * θ₀) ^ (-b) := fun b ↦ by
    rw [(hs.zpow_right b).eq, inv_zpow', mul_assoc, h₀, mul_one]
  have hfam : ∀ a b c : ℤ, (θ₁ * θ₀) ^ a * θ₀ * ((θ₁ * θ₀) ^ b * θ₀) * ((θ₁ * θ₀) ^ c * θ₀) =
      (θ₁ * θ₀) ^ (a - b + c) * θ₀ := fun a b c ↦ by
    calc (θ₁ * θ₀) ^ a * θ₀ * ((θ₁ * θ₀) ^ b * θ₀) * ((θ₁ * θ₀) ^ c * θ₀) =
          (θ₁ * θ₀) ^ a * (θ₀ * (θ₁ * θ₀) ^ b * θ₀) * (θ₁ * θ₀) ^ c * θ₀ := by
          simp only [mul_assoc]
      _ = (θ₁ * θ₀) ^ (a - b + c) * θ₀ := by
          rw [key, ← zpow_add, ← zpow_add, sub_eq_add_neg]
  have hper : (θ₁ * θ₀) ^ ((M : ℕ) : ℤ) * θ₀ = (θ₁ * θ₀) ^ (0 : ℤ) * θ₀ := by
    rw [zpow_natCast, hM, zpow_zero]
  have e0 : (θ₁ * θ₀) ^ (0 : ℤ) * θ₀ = θ₀ := by rw [zpow_zero, one_mul]
  have e1 : (θ₁ * θ₀) ^ (1 : ℤ) * θ₀ = θ₁ := by rw [zpow_one, mul_assoc, h₀, mul_one]
  have ek : (θ₁ * θ₀) ^ k * θ₀ * ((θ₁ * θ₀) ^ (0 : ℤ) * θ₀) = (θ₁ * θ₀) ^ k := by
    rw [e0, mul_assoc, h₀, mul_one]
  have h : faceFoldSum ((θ₁ * θ₀) ^ (0 : ℤ) * θ₀) ((θ₁ * θ₀) ^ (1 : ℤ) * θ₀) M s
      (((θ₁ * θ₀) ^ k * θ₀ * ((θ₁ * θ₀) ^ (0 : ℤ) * θ₀)).toFun U) =
        faceFoldSum ((θ₁ * θ₀) ^ (0 : ℤ) * θ₀) ((θ₁ * θ₀) ^ (1 : ℤ) * θ₀) M s U :=
    faceFoldSum_toFun_mul_of_faces (θ := fun a ↦ (θ₁ * θ₀) ^ a * θ₀) hfam hper s k 0 U
  rw [ek, e0, e1] at h
  exact h

end Pair

end RandomField
