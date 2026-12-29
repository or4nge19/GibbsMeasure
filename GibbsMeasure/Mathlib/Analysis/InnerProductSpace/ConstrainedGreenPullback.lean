/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.ConstrainedGreenPerturb
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Constrained Green operators of forms that agree on the constraint space

The constrained Green operator `K.constrainedGreen Δ` (`Submodule.constrainedGreen`) reads `Δ`
only through its form on `K × K`.

* `Submodule.constrainedGreen_eq_of_inner_eq`: forms agreeing on `K × K` have the same
  constrained Green operator.
* `Submodule.constrainedGreen_adjoint_comp_comp_add_eq`: for `P` fixing `K` pointwise,
  `P† M P + S` and `M + S` have the same constrained Green operator: a map `P` that is the
  identity on `K` (e.g. `1 - D A B` with `K ⊆ ker B`) drops out, with no bound on `P`.
* `Submodule.seminorm_constrainedGreen_adjoint_comp_comp_add_le`: the Neumann bound
  `q (𝔊_{P† (W - Ξ) P + S} f) ≤ 2 B p f` from `q (𝔊_{W + S} f) ≤ B p f`, `p (-Ξ u) ≤ e q u` on
  `K` and `B e ≤ 1/2` (`Submodule.seminorm_constrainedGreen_add_le` after the previous item).
* `Submodule.seminorm_constrainedGreen_adjoint_comp_comp_add_le_witness`: every hypothesis at once
  for every subspace `K`, with `P` the orthogonal projection onto `K`, `W = 1`, `S = 0`,
  `Ξ = 4⁻¹`, `q = p = ‖·‖`, `B = 1`, `e = 4⁻¹`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Submodule ℝ E}

/-- **Forms agreeing on `K × K` have the same constrained Green operator.** -/
theorem constrainedGreen_eq_of_inner_eq {Δ Δ' : E →ₗ[ℝ] E} (hpos : K.IsPosOn Δ)
    (hpos' : K.IsPosOn Δ') (h : ∀ x ∈ K, ∀ y ∈ K, ⟪x, Δ y⟫_ℝ = ⟪x, Δ' y⟫_ℝ) (f : E) :
    (K.constrainedGreen Δ hpos f : E) = K.constrainedGreen Δ' hpos' f :=
  constrainedGreen_eq hpos (K.constrainedGreen Δ' hpos' f).2 fun x hx ↦
    (h x hx _ (K.constrainedGreen Δ' hpos' f).2).trans (inner_apply_constrainedGreen hpos' hx f)

/-- **A map fixing `K` pointwise drops out of the constrained Green operator**: for `P x = x` on
`K`, the forms `P† M P + S` and `M + S` agree on `K × K` (`⟪x, P† M P y⟫ = ⟪P x, M P y⟫`), so
their constrained Green operators coincide. -/
theorem constrainedGreen_adjoint_comp_comp_add_eq {M S P : E →ₗ[ℝ] E} (hP : ∀ x ∈ K, P x = x)
    (hpos : K.IsPosOn (LinearMap.adjoint P ∘ₗ M ∘ₗ P + S)) (hpos' : K.IsPosOn (M + S)) (f : E) :
    (K.constrainedGreen (LinearMap.adjoint P ∘ₗ M ∘ₗ P + S) hpos f : E) =
      K.constrainedGreen (M + S) hpos' f :=
  constrainedGreen_eq_of_inner_eq hpos hpos' (fun x hx y hy ↦ by
    rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_right, inner_add_right,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right, hP x hx,
      hP y hy]) f

/-- **The Neumann bound for a form with a map fixing `K`**: for `P x = x` on `K`, `W + S` and
`P† (W - Ξ) P + S` positive on `K`, seminorms `q`, `p`, `q (𝔊_{W + S} f) ≤ B p f`,
`p (-Ξ u) ≤ e q u` for `u ∈ K` and `B e ≤ 1/2`: `q (𝔊_{P† (W - Ξ) P + S} f) ≤ 2 B p f`. -/
theorem seminorm_constrainedGreen_adjoint_comp_comp_add_le {W Ξ S P : E →ₗ[ℝ] E}
    (hP : ∀ x ∈ K, P x = x) (hpos : K.IsPosOn (W + S))
    (hpos₁ : K.IsPosOn (LinearMap.adjoint P ∘ₗ (W - Ξ) ∘ₗ P + S)) (q p : Seminorm ℝ E)
    {B e : ℝ} (hB : 0 ≤ B) (hBe : B * e ≤ 1 / 2)
    (hK : ∀ f, q (K.constrainedGreen (W + S) hpos f) ≤ B * p f)
    (hE : ∀ u ∈ K, p ((-Ξ) u) ≤ e * q u) (f : E) :
    q (K.constrainedGreen (LinearMap.adjoint P ∘ₗ (W - Ξ) ∘ₗ P + S) hpos₁ f) ≤ 2 * B * p f := by
  have hform : ∀ x ∈ K, ∀ y ∈ K, ⟪x, (LinearMap.adjoint P ∘ₗ (W - Ξ) ∘ₗ P + S) y⟫_ℝ =
      ⟪x, (W + S + -Ξ) y⟫_ℝ := fun x hx y hy ↦ by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, inner_add_right, inner_sub_right, inner_neg_right,
      LinearMap.adjoint_inner_right, hP x hx, hP y hy]
    ring
  have hpos₂ : K.IsPosOn (W + S + -Ξ) := fun x hx hx0 ↦ by
    have h := hpos₁ x hx hx0
    rwa [hform x hx x hx] at h
  have hW : ∀ g ∈ K, q (K.constrainedGreen (W + S) hpos ((-Ξ) g)) ≤ q g / 2 := fun g hg ↦ by
    calc _ ≤ B * p ((-Ξ) g) := hK _
      _ ≤ B * (e * q g) := mul_le_mul_of_nonneg_left (hE g hg) hB
      _ = (B * e) * q g := by ring
      _ ≤ 1 / 2 * q g := mul_le_mul_of_nonneg_right hBe (apply_nonneg q g)
      _ = q g / 2 := by ring
  rw [constrainedGreen_eq_of_inner_eq hpos₁ hpos₂ hform f]
  calc _ ≤ 2 * q (K.constrainedGreen (W + S) hpos f) :=
        seminorm_constrainedGreen_add_le hpos hpos₂ q hW f
    _ ≤ 2 * (B * p f) := mul_le_mul_of_nonneg_left (hK f) zero_le_two
    _ = 2 * B * p f := by ring

/-- **Joint witness of the hypotheses of `seminorm_constrainedGreen_adjoint_comp_comp_add_le`**
for every subspace `K`: `P` the orthogonal projection onto `K` (`P x = x` on `K`), `W = 1`,
`S = 0` (`𝔊_{W + S} = P`, `‖P f‖ ≤ ‖f‖`), `Ξ = 4⁻¹` (`‖Ξ u‖ = ‖u‖ / 4`), `q = p = ‖·‖`,
`B = 1`, `e = 4⁻¹`; the pulled-back perturbed form is `3/4` on `K`. -/
theorem seminorm_constrainedGreen_adjoint_comp_comp_add_le_witness (K : Submodule ℝ E) :
    ∃ hpos₁ : K.IsPosOn (LinearMap.adjoint (K.starProjection : E →ₗ[ℝ] E) ∘ₗ
        (LinearMap.id - (4⁻¹ : ℝ) • LinearMap.id) ∘ₗ (K.starProjection : E →ₗ[ℝ] E) + 0),
      ∀ f, ‖(K.constrainedGreen _ hpos₁ f : E)‖ ≤ 2 * 1 * ‖f‖ := by
  have hP : ∀ x ∈ K, (K.starProjection : E →ₗ[ℝ] E) x = x := fun x hx ↦ by
    rw [ContinuousLinearMap.coe_coe]
    exact K.starProjection_eq_self_iff.2 hx
  have hpos : K.IsPosOn (LinearMap.id + 0) := fun x _ hx ↦ by
    rw [add_zero, LinearMap.id_apply, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 hx) 2
  have hG : ∀ f, (K.constrainedGreen (LinearMap.id + 0) hpos f : E) = K.starProjection f :=
    fun f ↦ constrainedGreen_eq hpos (K.starProjection_apply_mem f) fun x hx ↦ by
      rw [add_zero, LinearMap.id_apply, ← inner_starProjection_left_eq_right,
        K.starProjection_eq_self_iff.2 hx]
  have hpos₁ : K.IsPosOn (LinearMap.adjoint (K.starProjection : E →ₗ[ℝ] E) ∘ₗ
      (LinearMap.id - (4⁻¹ : ℝ) • LinearMap.id) ∘ₗ (K.starProjection : E →ₗ[ℝ] E) + 0) :=
    fun x hx hx0 ↦ by
      rw [add_zero, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
        hP x hx]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right,
        inner_smul_right, real_inner_self_eq_norm_sq]
      nlinarith [pow_pos (norm_pos_iff.2 hx0) 2]
  refine ⟨hpos₁, fun f ↦ ?_⟩
  exact seminorm_constrainedGreen_adjoint_comp_comp_add_le hP hpos hpos₁ (normSeminorm ℝ E)
    (normSeminorm ℝ E) (B := 1) (e := 4⁻¹) zero_le_one (by norm_num)
    (fun g ↦ by
      rw [coe_normSeminorm, hG, one_mul]
      exact K.norm_starProjection_apply_le g)
    (fun u _ ↦ le_of_eq (by
      rw [coe_normSeminorm, LinearMap.neg_apply, norm_neg, LinearMap.smul_apply,
        LinearMap.id_apply, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹)])) f

/-- info:
'Submodule.constrainedGreen_eq_of_inner_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms constrainedGreen_eq_of_inner_eq

/-- info:
'Submodule.constrainedGreen_adjoint_comp_comp_add_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms constrainedGreen_adjoint_comp_comp_add_eq

/-- info:
'Submodule.seminorm_constrainedGreen_adjoint_comp_comp_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms seminorm_constrainedGreen_adjoint_comp_comp_add_le

/-- info:
'Submodule.seminorm_constrainedGreen_adjoint_comp_comp_add_le_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms seminorm_constrainedGreen_adjoint_comp_comp_add_le_witness

end Submodule
