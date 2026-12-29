/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Complex.Basic

/-!
# Complex functionals that are real on the real points of a subspace

* `Submodule.forall_re_eq_zero_of_eq_iff_forall_eq_zero`: for a real structure `σ`, a `σ`-stable
  `K` and `ℓ` with `ℓ (σ x) = conj (ℓ x)` on `K`, `ℓ = 0` on `K` iff `Re ℓ = 0` on the real points
  of `K`;
* `Submodule.eq_zero_of_forall_apply_eq_zero_of_re_pos`: a symmetric bilinear form whose real part
  is positive on the nonzero real points of `K` is nondegenerate on `K`.
-/

@[expose] public section

namespace Submodule

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- A functional real on the real points vanishes on a `σ`-stable subspace iff its real part
vanishes on the real points of the subspace. -/
theorem forall_re_eq_zero_of_eq_iff_forall_eq_zero {σ : X →ₗ⋆[ℂ] X} (hσ : ∀ x, σ (σ x) = x)
    {K : Submodule ℂ X} (hK : ∀ x ∈ K, σ x ∈ K) {ℓ : X →ₗ[ℂ] ℂ}
    (hℓ : ∀ x ∈ K, ℓ (σ x) = starRingEnd ℂ (ℓ x)) :
    (∀ δ ∈ K, σ δ = δ → (ℓ δ).re = 0) ↔ ∀ δ ∈ K, ℓ δ = 0 := by
  refine ⟨fun h δ hδ ↦ ?_, fun h δ hδ _ ↦ by rw [h δ hδ, Complex.zero_re]⟩
  have h1 := h (δ + σ δ) (K.add_mem hδ (hK δ hδ)) (by rw [map_add, hσ, add_comm])
  have h2 := h (Complex.I • (δ - σ δ)) (K.smul_mem _ (K.sub_mem hδ (hK δ hδ))) (by
    rw [LinearMap.map_smulₛₗ, map_sub, hσ, Complex.conj_I, neg_smul, ← smul_neg, neg_sub])
  rw [map_add, hℓ δ hδ] at h1
  rw [map_smul, map_sub, hℓ δ hδ] at h2
  apply Complex.ext
  · simp only [Complex.add_re, Complex.conj_re] at h1
    rw [Complex.zero_re]
    linarith
  · simp only [smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im,
      Complex.conj_im, Complex.sub_re, Complex.conj_re] at h2
    rw [Complex.zero_im]
    linarith

/-- **Witness** on `ℂ`: `σ = conj`, `K = ⊤`, `ℓ = id`, with `σ ≠ id`, `K ≠ ⊥`, `ℓ ≠ 0`.
Exercises: (i) PREMISE SATISFIABILITY. -/
theorem exists_forall_re_eq_zero_of_eq_witness :
    ∃ (σ : ℂ →ₗ⋆[ℂ] ℂ) (K : Submodule ℂ ℂ) (ℓ : ℂ →ₗ[ℂ] ℂ), (∀ x, σ (σ x) = x) ∧
      (∀ x ∈ K, σ x ∈ K) ∧ (∀ x ∈ K, ℓ (σ x) = starRingEnd ℂ (ℓ x)) ∧ K ≠ ⊥ ∧ ℓ ≠ 0 ∧
      σ Complex.I ≠ Complex.I := by
  refine ⟨(starLinearEquiv ℂ : ℂ ≃ₗ⋆[ℂ] ℂ).toLinearMap, ⊤, LinearMap.id, fun x ↦ ?_,
    fun x _ ↦ Submodule.mem_top, fun x _ ↦ ?_, top_ne_bot, fun h ↦ ?_, ?_⟩
  · simp
  · simp
  · have h1 := LinearMap.congr_fun h 1
    simp at h1
  · norm_num [Complex.ext_iff]

/-- **A symmetric form with positive real part on the real points is nondegenerate**: for a real
structure `σ` and a `σ`-stable `K`, if `Re (β a a) > 0` for every nonzero real point `a` of `K`,
then the only `x ∈ K` with `β δ x = 0` for every `δ ∈ K` is `0` (`4 β (σ x) x = β a a + β c c`
for the real points `a = x + σ x`, `c = I (σ x - x)`). -/
theorem eq_zero_of_forall_apply_eq_zero_of_re_pos {σ : X →ₗ⋆[ℂ] X} (hσ : ∀ x, σ (σ x) = x)
    {K : Submodule ℂ X} (hK : ∀ x ∈ K, σ x ∈ K) {β : X →ₗ[ℂ] X →ₗ[ℂ] ℂ}
    (hβ : ∀ x y, β x y = β y x) (hpos : ∀ a ∈ K, σ a = a → a ≠ 0 → 0 < (β a a).re) {x : X}
    (hx : x ∈ K) (h : ∀ δ ∈ K, β δ x = 0) : x = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a = x + σ x := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Complex.I • (σ x - x) := ⟨_, rfl⟩
  have hσa : σ a = a := by rw [ha, map_add, hσ, add_comm]
  have hσc : σ c = c := by
    rw [hc, LinearMap.map_smulₛₗ, map_sub, hσ, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  have haK : a ∈ K := ha ▸ K.add_mem hx (hK x hx)
  have hcK : c ∈ K := hc ▸ K.smul_mem _ (K.sub_mem (hK x hx) hx)
  have hII : ∀ y : X, Complex.I • Complex.I • y = -y := fun y ↦ by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have h2x : (2 : ℂ) • x = a + Complex.I • c := by
    rw [ha, hc, hII, two_smul]
    abel
  have h2σ : (2 : ℂ) • σ x = a - Complex.I • c := by
    rw [ha, hc, hII, two_smul]
    abel
  have hexp : (4 : ℂ) * β (σ x) x = β a a + β c c := by
    calc (4 : ℂ) * β (σ x) x = β ((2 : ℂ) • σ x) ((2 : ℂ) • x) := by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
          ring
      _ = β (a - Complex.I • c) (a + Complex.I • c) := by rw [h2σ, h2x]
      _ = β a a + β c c := by
          simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
            smul_eq_mul]
          rw [hβ c a]
          linear_combination (-(β c c)) * Complex.I_mul_I
  have hsum : (β a a).re + (β c c).re = 0 := by
    have h1 := congrArg Complex.re hexp
    rw [h (σ x) (hK x hx), mul_zero, Complex.zero_re, Complex.add_re] at h1
    exact h1.symm
  have hnn : ∀ y ∈ K, σ y = y → 0 ≤ (β y y).re := fun y hy hσy ↦ by
    by_cases hy0 : y = 0
    · simp [hy0]
    · exact (hpos y hy hσy hy0).le
  have ha0 : a = 0 := by
    by_contra hne
    linarith [hpos a haK hσa hne, hnn c hcK hσc]
  have hc0 : c = 0 := by
    by_contra hne
    linarith [hpos c hcK hσc hne, hnn a haK hσa]
  rw [ha0, hc0, smul_zero, add_zero] at h2x
  exact (smul_eq_zero.1 h2x).resolve_left two_ne_zero

/-- **Witness** on `ℂ`: `σ = conj`, `K = ⊤`, `β x y = x y`; `Re (β I I) < 0`, so the positivity
is only on the real points. Exercises: (iii) NON-DEGENERACY: `K ≠ ⊥`, `σ ≠ id`, `β` not
positive off the real points. -/
theorem eq_zero_of_forall_apply_eq_zero_of_re_pos_witness :
    ∃ (σ : ℂ →ₗ⋆[ℂ] ℂ) (K : Submodule ℂ ℂ) (β : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ), (∀ x, σ (σ x) = x) ∧
      (∀ x ∈ K, σ x ∈ K) ∧ (∀ x y, β x y = β y x) ∧
      (∀ a ∈ K, σ a = a → a ≠ 0 → 0 < (β a a).re) ∧ K ≠ ⊥ ∧ (β Complex.I Complex.I).re < 0 ∧
      σ Complex.I ≠ Complex.I := by
  refine ⟨(starLinearEquiv ℂ : ℂ ≃ₗ⋆[ℂ] ℂ).toLinearMap, ⊤, LinearMap.mul ℂ ℂ, fun x ↦ ?_,
    fun x _ ↦ Submodule.mem_top, fun x y ↦ mul_comm x y, fun a _ ha ha0 ↦ ?_, top_ne_bot,
    by simp, ?_⟩
  · simp
  · have him : a.im = 0 := by
      have h1 := congrArg Complex.im ha
      simp only [LinearEquiv.coe_coe, starLinearEquiv_apply, Complex.star_def,
        Complex.conj_im] at h1
      linarith
    have hre : a.re ≠ 0 := fun h ↦ ha0 (Complex.ext h him)
    simp only [LinearMap.mul_apply', Complex.mul_re, him, mul_zero, sub_zero]
    exact mul_self_pos.2 hre
  · norm_num [Complex.ext_iff]

end Submodule

/-- info:
'Submodule.forall_re_eq_zero_of_eq_iff_forall_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.forall_re_eq_zero_of_eq_iff_forall_eq_zero

/-- info:
'Submodule.exists_forall_re_eq_zero_of_eq_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.exists_forall_re_eq_zero_of_eq_witness

/-- info:
'Submodule.eq_zero_of_forall_apply_eq_zero_of_re_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.eq_zero_of_forall_apply_eq_zero_of_re_pos

/-- info:
'Submodule.eq_zero_of_forall_apply_eq_zero_of_re_pos_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.eq_zero_of_forall_apply_eq_zero_of_re_pos_witness
