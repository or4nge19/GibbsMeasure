/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The higher-order action functional at free current

[CA] Definition 4.5 (I:14169–14186) defines, on the fields `A'` with `N(A') < ε₃`,

  `V^J(A') = -⟨H D₃(A'), J⟩ - ⟨Q A', k D(A')⟩_𝔅 + ½ ⟨ℓ⁻¹ D(A'), k D(A')⟩_𝔅 + V₀(𝔏 A')`
    `- ⟨Λ A', 𝔧_J (H D(A'))⟩`

(`higherOrderFunctional`): `V^{J,disp}` plus the free-current term `W^J`, for the free-current
operators `H = H^J`, `D = D^J`, `D₃ = D^J_3`, `𝔏 = 𝔏^J`, `k = (q_J - a) ℓ⁻¹`, `Λ = G' R D_U^*` and
the site insertion `𝔧_J` (`currentSiteInsertion`). Here they are parameters: continuous linear
maps between normed spaces carrying continuous bilinear pairings, and differentiable maps.

`hasFDerivAt_higherOrderFunctional` is the reduction of the seven-term formula ([CA]
I:14183–14186, in derivative form; research note rs19 (R5-22)–(R5-23)) to the symmetry of
`ℓ⁻¹ k`: for `ℓ⁻¹ k` symmetric,

  `V^J'(A') h = -⟨H D₃' h, J⟩ - ⟨Q h, k D⟩_𝔅 - ⟨Q A', k D' h⟩_𝔅 + ⟨ℓ⁻¹ D' h, k D⟩_𝔅`
    `+ V₀'(𝔏 A') (𝔏' h) - ⟨Λ h, 𝔧_J (H D)⟩ - ⟨Λ A', 𝔧_J (H D' h)⟩`.

Each summand is `⟨h, ·⟩` of one of the seven terms of `𝕍'^J` once transposed; the last is
`-⟨H D' h, 𝔨_J (Λ A')⟩`, i.e. `-⟨h, D'ᵀ Hᵀ 𝔨_J (Λ A')⟩`, by `𝔧_J = 𝔨_Jᵀ`
(`sum_trace_mul_currentSiteInsertion_eq_sum_trace_mul_currentLinkInsertion`). No Hessian is
assumed.
-/

@[expose] public section

namespace LatticeGauge

variable {E B S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- **The higher-order action functional at free current** ([CA] I:14169–14181):
`V^J(x) = -⟨H D₃(x), J⟩ - ⟨Q x, k D(x)⟩_𝔅 + ½ ⟨ℓ⁻¹ D(x), k D(x)⟩_𝔅 + V₀(𝔏 x) - ⟨Λ x, 𝔧 (H D(x))⟩`,
with `ℓ = ℓ⁻¹` the inverse layer scale. -/
noncomputable def higherOrderFunctional (pE : E →L[ℝ] E →L[ℝ] ℝ) (pB : B →L[ℝ] B →L[ℝ] ℝ)
    (pS : S →L[ℝ] S →L[ℝ] ℝ) (H : B →L[ℝ] E) (Q : E →L[ℝ] B) (k ℓ : B →L[ℝ] B)
    (Λ 𝔧 : E →L[ℝ] S) (J : E) (D D₃ : E → B) (V₀ : E → ℝ) (𝔏 : E → E) (x : E) : ℝ :=
  -pE (H (D₃ x)) J - pB (Q x) (k (D x)) + 2⁻¹ * pB (ℓ (D x)) (k (D x)) + V₀ (𝔏 x) -
    pS (Λ x) (𝔧 (H (D x)))

/-- **Reduction of the seven-term formula of [CA] I:14183–14186** (rs19 (R5-23)) to the symmetry
of `ℓ⁻¹ k`, at abstract operators. The instance at the free-current operators `H^J`, `D^J`,
`k = (q_J - a) ℓ⁻¹` is owed with those objects (Divergences D1/D3, O1–O3). -/
theorem hasFDerivAt_higherOrderFunctional (pE : E →L[ℝ] E →L[ℝ] ℝ) (pB : B →L[ℝ] B →L[ℝ] ℝ)
    (pS : S →L[ℝ] S →L[ℝ] ℝ) (H : B →L[ℝ] E) (Q : E →L[ℝ] B) (k ℓ : B →L[ℝ] B)
    (Λ 𝔧 : E →L[ℝ] S) (J : E) {D D₃ : E → B} {V₀ : E → ℝ} {𝔏 : E → E} {x : E}
    {D' D₃' : E →L[ℝ] B} {𝔏' : E →L[ℝ] E} {V₀' : E →L[ℝ] ℝ} (hD : HasFDerivAt D D' x)
    (hD₃ : HasFDerivAt D₃ D₃' x) (h𝔏 : HasFDerivAt 𝔏 𝔏' x) (hV₀ : HasFDerivAt V₀ V₀' (𝔏 x))
    (hsymm : ∀ u v, pB (ℓ u) (k v) = pB (ℓ v) (k u)) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (higherOrderFunctional pE pB pS H Q k ℓ Λ 𝔧 J D D₃ V₀ 𝔏) L x ∧
      ∀ h, L h = -pE (H (D₃' h)) J - pB (Q h) (k (D x)) - pB (Q x) (k (D' h)) +
        pB (ℓ (D' h)) (k (D x)) + V₀' (𝔏' h) - pS (Λ h) (𝔧 (H (D x))) -
          pS (Λ x) (𝔧 (H (D' h))) := by
  have t₁ := ((pE.flip J) ∘L H).hasFDerivAt.comp x hD₃
  have t₂ := pB.hasFDerivAt_of_bilinear Q.hasFDerivAt (k.hasFDerivAt.comp x hD)
  have t₃ := pB.hasFDerivAt_of_bilinear (ℓ.hasFDerivAt.comp x hD) (k.hasFDerivAt.comp x hD)
  have t₄ := hV₀.comp x h𝔏
  have t₅ := pS.hasFDerivAt_of_bilinear Λ.hasFDerivAt ((𝔧 ∘L H).hasFDerivAt.comp x hD)
  refine ⟨_, (((t₁.neg.sub t₂).add (t₃.const_mul 2⁻¹)).add t₄).sub t₅, fun h ↦ ?_⟩
  simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply,
    Pi.add_apply, FunLike.coe_neg, Pi.neg_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply, smul_eq_mul]
  rw [hsymm (D x) (D' h)]
  ring

/-- A witness of the symmetry hypothesis of `hasFDerivAt_higherOrderFunctional`: `ℓ⁻¹ = k = 1`
for a symmetric pairing. -/
theorem symm_one_of_pairing_comm (pB : B →L[ℝ] B →L[ℝ] ℝ) (hp : ∀ u v, pB u v = pB v u) :
    ∀ u v, pB ((1 : B →L[ℝ] B) u) ((1 : B →L[ℝ] B) v) =
      pB ((1 : B →L[ℝ] B) v) ((1 : B →L[ℝ] B) u) :=
  fun u v ↦ hp u v

end LatticeGauge
