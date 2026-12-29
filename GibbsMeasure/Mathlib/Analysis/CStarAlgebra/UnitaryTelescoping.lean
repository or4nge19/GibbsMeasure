/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Basic
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Products of unitaries perturbed factor by factor

In a C⋆-ring the distance between two ordered products of unitaries is at most the sum of the
distances of the factors, by telescoping and since multiplication by a unitary is an isometry:

* `CStarRing.norm_coe_unitary_list_ofFn_prod_sub_le`:
  `‖u₀ ⋯ uₙ₋₁ - v₀ ⋯ vₙ₋₁‖ ≤ ∑ ‖uᵢ - vᵢ‖`;
* `CStarRing.norm_coe_unitary_list_ofFn_prod_sub_one_le`: `‖g₀ ⋯ gₙ₋₁ - 1‖ ≤ ∑ ‖gᵢ - 1‖`;
* `CStarRing.norm_coe_unitary_mul_mul_inv_mul_inv_sub_le`: the four-factor form
  `‖u₁ u₂ u₃⁻¹ u₄⁻¹ - v₁ v₂ v₃⁻¹ v₄⁻¹‖ ≤ ∑ ‖uⱼ - vⱼ‖` of a plaquette holonomy, the inverse
  factors costing the same since inversion is an isometry of the unitaries.

For a self-adjoint `x` and a unitary `v` of a C⋆-algebra, `‖exp (i x) v - v‖ ≤ ‖x‖`
(`Unitary.norm_coe_expUnitary_mul_sub_le`, from `Unitary.norm_expUnitary_sub_one_le`). Hence if
the four transports of a plaquette are perturbed to `exp (i xⱼ) vⱼ`, its holonomy moves by at most
`∑ ‖xⱼ‖` (`Unitary.norm_coe_expUnitary_mul_mul_inv_mul_inv_sub_one_le`).

**To second order in the mesh** (research note rs100 (4.3), (4.6)): `‖exp (i x) - 1 - i x‖ ≤
‖x‖² / 2` (`Unitary.norm_coe_expUnitary_sub_one_sub_le`), for a product of unitary exponentials
`‖∏ exp (i xⱼ) - 1 - i ∑ xⱼ‖ ≤ (∑ ‖xⱼ‖)² / 2` (`Unitary.norm_coe_list_prod_expUnitary_sub_one_sub_
le`), and for a plaquette with transports `exp (i ξ hⱼ) uⱼ`, `‖hⱼ‖ ≤ a` and the two covariant
differences of `h` at most `g` (spacing `ξ`), `‖v(∂p) - 1‖ ≤ (1 + 4 ξ a) ‖u(∂p) - 1‖ + ξ² (2 g +
8 a²)` (`Unitary.norm_coe_expUnitary_smul_mul_mul_inv_mul_inv_sub_one_le`): the defect is moved by
`O(ξ²)`, where the four-link telescoping loses one power of `ξ`.

## Source

The four-link estimate is the plaquette step of the core-regularity bound in Bałaban's
large-field operation (T. Bałaban, CMP 122 (1989) 175, p. 194, and CMP 122 (1989) 355,
pp. 358–359); the product estimate `‖g₁ ⋯ g_r - 1‖ ≤ ∑ ‖gᵢ - 1‖` is the step "undo the gauge"
of CMP 122 (1989) 175, p. 193.
-/

@[expose] public section

namespace CStarRing

variable {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]

/-- **Telescoping for ordered products of unitaries**:
`‖u₀ ⋯ uₙ₋₁ - v₀ ⋯ vₙ₋₁‖ ≤ ∑ ‖uᵢ - vᵢ‖`. -/
theorem norm_coe_unitary_list_ofFn_prod_sub_le : ∀ {n : ℕ} (u v : Fin n → unitary E),
    ‖(((List.ofFn u).prod : unitary E) : E) - ((List.ofFn v).prod : unitary E)‖ ≤
      ∑ i, ‖(u i : E) - v i‖
  | 0, u, v => by simp
  | n + 1, u, v => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.sum_univ_succ]
    exact (norm_coe_unitary_mul_sub_mul_le _ _ _ _).trans
      (add_le_add le_rfl (norm_coe_unitary_list_ofFn_prod_sub_le _ _))

/-- **An ordered product of unitaries close to `1`**: `‖g₀ ⋯ gₙ₋₁ - 1‖ ≤ ∑ ‖gᵢ - 1‖`. -/
theorem norm_coe_unitary_list_ofFn_prod_sub_one_le {n : ℕ} (g : Fin n → unitary E) :
    ‖(((List.ofFn g).prod : unitary E) : E) - 1‖ ≤ ∑ i, ‖(g i : E) - 1‖ := by
  simpa using norm_coe_unitary_list_ofFn_prod_sub_le g fun _ => 1

/-- **Plaquette-shaped products of unitaries**:
`‖u₁ u₂ u₃⁻¹ u₄⁻¹ - v₁ v₂ v₃⁻¹ v₄⁻¹‖ ≤ ‖u₁ - v₁‖ + ‖u₂ - v₂‖ + ‖u₃ - v₃‖ + ‖u₄ - v₄‖`. -/
theorem norm_coe_unitary_mul_mul_inv_mul_inv_sub_le (u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : unitary E) :
    ‖((u₁ * u₂ * u₃⁻¹ * u₄⁻¹ : unitary E) : E) - ((v₁ * v₂ * v₃⁻¹ * v₄⁻¹ : unitary E) : E)‖ ≤
      ‖(u₁ : E) - v₁‖ + ‖(u₂ : E) - v₂‖ + ‖(u₃ : E) - v₃‖ + ‖(u₄ : E) - v₄‖ := by
  have h₁ := norm_coe_unitary_mul_sub_mul_le u₁ v₁ u₂ v₂
  have h₂ := norm_coe_unitary_mul_sub_mul_le (u₁ * u₂) (v₁ * v₂) u₃⁻¹ v₃⁻¹
  have h₃ := norm_coe_unitary_mul_sub_mul_le (u₁ * u₂ * u₃⁻¹) (v₁ * v₂ * v₃⁻¹) u₄⁻¹ v₄⁻¹
  rw [norm_coe_unitary_inv_sub_inv] at h₂ h₃
  linarith

end CStarRing

namespace Unitary

variable {A : Type*} [CStarAlgebra A]

/-- `‖exp (i x) v - v‖ ≤ ‖x‖` for `x` self-adjoint and `v` unitary. -/
theorem norm_coe_expUnitary_mul_sub_le (x : selfAdjoint A) (v : unitary A) :
    ‖((selfAdjoint.expUnitary x * v : unitary A) : A) - v‖ ≤ ‖x‖ := by
  rw [CStarRing.norm_coe_unitary_sub, mul_inv_cancel_right]
  exact norm_expUnitary_sub_one_le x

/-- **A plaquette holonomy with its four transports perturbed by exponentials**: if
`uⱼ = exp (i xⱼ) vⱼ` with `xⱼ` self-adjoint, then
`‖u₁ u₂ u₃⁻¹ u₄⁻¹ - 1‖ ≤ ‖v₁ v₂ v₃⁻¹ v₄⁻¹ - 1‖ + (‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖)`. -/
theorem norm_coe_expUnitary_mul_mul_inv_mul_inv_sub_one_le (x₁ x₂ x₃ x₄ : selfAdjoint A)
    (v₁ v₂ v₃ v₄ : unitary A) :
    ‖((selfAdjoint.expUnitary x₁ * v₁ * (selfAdjoint.expUnitary x₂ * v₂) *
        (selfAdjoint.expUnitary x₃ * v₃)⁻¹ * (selfAdjoint.expUnitary x₄ * v₄)⁻¹ :
          unitary A) : A) - 1‖ ≤
      ‖((v₁ * v₂ * v₃⁻¹ * v₄⁻¹ : unitary A) : A) - 1‖ + (‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖) := by
  have h := CStarRing.norm_coe_unitary_mul_mul_inv_mul_inv_sub_le
    (selfAdjoint.expUnitary x₁ * v₁) (selfAdjoint.expUnitary x₂ * v₂)
    (selfAdjoint.expUnitary x₃ * v₃) (selfAdjoint.expUnitary x₄ * v₄) v₁ v₂ v₃ v₄
  have h₁ := norm_coe_expUnitary_mul_sub_le x₁ v₁
  have h₂ := norm_coe_expUnitary_mul_sub_le x₂ v₂
  have h₃ := norm_coe_expUnitary_mul_sub_le x₃ v₃
  have h₄ := norm_coe_expUnitary_mul_sub_le x₄ v₄
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((v₁ * v₂ * v₃⁻¹ * v₄⁻¹ : unitary A) : A) _).trans ?_
  linarith

/-! ### The plaquette defect of `exp (i ξ h) U` to second order (research note rs100 (4.6)) -/

open Complex in
/-- **A unitary exponential to second order**: `‖exp (i x) - 1 - i x‖ ≤ ‖x‖² / 2` for `x`
self-adjoint (integrate `‖(exp (i t x) - 1) i x‖ ≤ t ‖x‖²` over `[0, 1]`). -/
theorem norm_coe_expUnitary_sub_one_sub_le (x : selfAdjoint A) :
    ‖(selfAdjoint.expUnitary x : A) - 1 - I • (x : A)‖ ≤ ‖x‖ ^ 2 / 2 := by
  have hz : ‖I • (x : A)‖ = ‖x‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    rfl
  have hf (t : ℝ) : HasDerivAt
      (fun t : ℝ ↦ NormedSpace.exp (t • I • (x : A)) - 1 - t • I • (x : A))
      (NormedSpace.exp (t • I • (x : A)) * (I • (x : A)) - I • (x : A)) t := by
    have h := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) (I • (x : A)) t).sub_const 1).fun_sub
      ((hasDerivAt_id' t).smul_const (I • (x : A)))
    rwa [one_smul] at h
  have hb (t : ℝ) (ht : 0 ≤ t) :
      ‖NormedSpace.exp (t • I • (x : A)) * (I • (x : A)) - I • (x : A)‖ ≤ t * ‖x‖ ^ 2 := by
    have he : NormedSpace.exp (t • I • (x : A)) = (selfAdjoint.expUnitary (t • x) : A) := by
      rw [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, smul_comm t I]
    rw [← sub_one_mul, he]
    calc ‖((selfAdjoint.expUnitary (t • x) : A) - 1) * (I • (x : A))‖
        ≤ ‖(selfAdjoint.expUnitary (t • x) : A) - 1‖ * ‖I • (x : A)‖ := norm_mul_le _ _
      _ ≤ (t * ‖x‖) * ‖x‖ := by
          rw [hz]
          refine mul_le_mul_of_nonneg_right ((norm_expUnitary_sub_one_le _).trans_eq ?_)
            (norm_nonneg _)
          rw [norm_smul, Real.norm_of_nonneg ht]
      _ = t * ‖x‖ ^ 2 := by ring
  have hB (t : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ‖x‖ ^ 2 / 2) (t * ‖x‖ ^ 2) t := by
    convert ((hasDerivAt_pow 2 t).mul_const (‖x‖ ^ 2)).div_const 2 using 1
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    push_cast
    ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt) (fun t _ ↦ (hf t).hasDerivWithinAt)
    (by simp) hB (fun t ht ↦ hb t ht.1) (Set.right_mem_Icc.2 zero_le_one)
  rw [selfAdjoint.expUnitary_coe]
  simpa using key

open Complex in
/-- **A product of unitary exponentials to second order**: for self-adjoint `x₁, …, x_m` with
`σ = ∑ ‖xᵢ‖`, `‖exp (i x₁) ⋯ exp (i x_m) - 1 - i ∑ xᵢ‖ ≤ σ² / 2` and
`‖exp (i x₁) ⋯ exp (i x_m) - 1‖ ≤ σ`. -/
theorem norm_coe_list_prod_expUnitary_sub_one_sub_le (X : List (selfAdjoint A)) :
    ‖(((X.map selfAdjoint.expUnitary).prod : unitary A) : A) - 1 -
        I • ((X.sum : selfAdjoint A) : A)‖ ≤ (X.map (‖·‖)).sum ^ 2 / 2 ∧
      ‖(((X.map selfAdjoint.expUnitary).prod : unitary A) : A) - 1‖ ≤ (X.map (‖·‖)).sum := by
  induction X with
  | nil => simp
  | cons x X ih =>
    obtain ⟨ih₂, ih₁⟩ := ih
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Submonoid.coe_mul,
      AddMemClass.coe_add]
    have h₂ := norm_coe_expUnitary_sub_one_sub_le x
    have h₁ := norm_expUnitary_sub_one_le x
    have hx : ‖I • (x : A)‖ = ‖x‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
      rfl
    have hS : 0 ≤ (X.map (‖·‖)).sum := List.sum_nonneg fun _ h ↦ by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 h
      exact norm_nonneg _
    have e₂ (E P y s : A) : E * P - 1 - (y + s) = (E - 1 - y) * P + y * (P - 1) + (P - 1 - s) := by
      noncomm_ring
    have e₁ (E P : A) : E * P - 1 = (E - 1) * P + (P - 1) := by noncomm_ring
    constructor
    · rw [smul_add, e₂]
      refine (norm_add₃_le).trans ?_
      rw [CStarRing.norm_mul_coe_unitary]
      have h3 := (norm_mul_le (I • (x : A)) _).trans
        (mul_le_mul_of_nonneg_left ih₁ (norm_nonneg _))
      rw [hx] at h3
      nlinarith
    · rw [e₁]
      refine (norm_add_le _ _).trans ?_
      rw [CStarRing.norm_mul_coe_unitary]
      linarith

open Complex in
/-- **The plaquette defect of `exp (i ξ h) U` to second order in the mesh** (research note rs100
(4.6)): let `u₁, u₂, u₃, u₄` be unitaries with defect `P = u₁ u₂ u₃⁻¹ u₄⁻¹`, `h₁, …, h₄`
self-adjoint with `‖hⱼ‖ ≤ a`, `0 ≤ ξ`, and the two covariant differences
`‖u₁ h₂ u₁⋆ - h₄‖ ≤ ξ g`, `‖u₄ h₃ u₄⋆ - h₁‖ ≤ ξ g` (on a plaquette `(x, μ, ν)` with
`u₁ = U(x, μ)`, `u₂ = U(x + e_μ, ν)`, `u₃ = U(x + e_ν, μ)`, `u₄ = U(x, ν)` and `h` read at the
same links: `‖∇_μ h_ν(x)‖, ‖∇_ν h_μ(x)‖ ≤ g` at spacing `ξ`). Then for `vⱼ = exp (i ξ hⱼ) uⱼ`,
`‖v₁ v₂ v₃⁻¹ v₄⁻¹ - 1‖ ≤ (1 + 4 ξ a) ‖P - 1‖ + ξ² (2 g + 8 a²)`. The four-link telescoping
`norm_coe_expUnitary_mul_mul_inv_mul_inv_sub_one_le` gives only `‖P - 1‖ + 4 ξ a`. -/
theorem norm_coe_expUnitary_smul_mul_mul_inv_mul_inv_sub_one_le (u₁ u₂ u₃ u₄ : unitary A)
    (h₁ h₂ h₃ h₄ : selfAdjoint A) {ξ a g : ℝ} (hξ : 0 ≤ ξ) (ha₁ : ‖h₁‖ ≤ a) (ha₂ : ‖h₂‖ ≤ a)
    (ha₃ : ‖h₃‖ ≤ a) (ha₄ : ‖h₄‖ ≤ a)
    (hμ : ‖(u₁ : A) * h₂ * star (u₁ : A) - h₄‖ ≤ ξ * g)
    (hν : ‖(u₄ : A) * h₃ * star (u₄ : A) - h₁‖ ≤ ξ * g) :
    ‖((selfAdjoint.expUnitary (ξ • h₁) * u₁ * (selfAdjoint.expUnitary (ξ • h₂) * u₂) *
        (selfAdjoint.expUnitary (ξ • h₃) * u₃)⁻¹ * (selfAdjoint.expUnitary (ξ • h₄) * u₄)⁻¹ :
          unitary A) : A) - 1‖ ≤
      (1 + 4 * ξ * a) * ‖((u₁ * u₂ * u₃⁻¹ * u₄⁻¹ : unitary A) : A) - 1‖ +
        ξ ^ 2 * (2 * g + 8 * a ^ 2) := by
  have hconj (u : unitary A) {x y : selfAdjoint A} (h : (y : A) = u * x * star (u : A)) :
      selfAdjoint.expUnitary y = u * selfAdjoint.expUnitary x * u⁻¹ := by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    ext
    simp only [selfAdjoint.expUnitary_coe, Submonoid.coe_mul, ← Unitary.star_eq_inv,
      Unitary.coe_star, h]
    rw [show I • ((u : A) * x * star (u : A)) = (u : A) * (I • (x : A)) * star (u : A) by
      rw [mul_smul_comm, smul_mul_assoc]]
    exact NormedSpace.exp_units_conj (Unitary.toUnits u) _
  have hinv (y : selfAdjoint A) :
      (selfAdjoint.expUnitary y)⁻¹ = selfAdjoint.expUnitary (-y) := by
    rw [inv_eq_iff_mul_eq_one, ← Commute.expUnitary_add (Commute.refl (y : A)).neg_right,
      add_neg_cancel, selfAdjoint.expUnitary_zero]
  have hn (u : unitary A) (w : A) : ‖(u : A) * w * star (u : A)‖ = ‖w‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem u.2), CStarRing.norm_coe_unitary_mul]
  have hc (B : selfAdjoint A) : ‖B‖ = ‖(B : A)‖ := rfl
  obtain ⟨P, hP⟩ : ∃ P : unitary A, P = u₁ * u₂ * u₃⁻¹ * u₄⁻¹ := ⟨_, rfl⟩
  rw [← hP]
  obtain ⟨B₂, hB₂⟩ : ∃ B : selfAdjoint A, (B : A) = ξ • ((u₁ : A) * h₂ * star (u₁ : A)) :=
    ⟨ξ • ⟨_, h₂.2.conjugate _⟩, rfl⟩
  obtain ⟨B₃, hB₃⟩ : ∃ B : selfAdjoint A,
      (B : A) = -(ξ • ((P : A) * ((u₄ : A) * h₃ * star (u₄ : A)) * star (P : A))) :=
    ⟨-(ξ • ⟨_, (h₃.2.conjugate _).conjugate _⟩), rfl⟩
  obtain ⟨B₄, hB₄⟩ : ∃ B : selfAdjoint A, (B : A) = -(ξ • ((P : A) * h₄ * star (P : A))) :=
    ⟨-(ξ • ⟨_, h₄.2.conjugate _⟩), rfl⟩
  have e₂ : selfAdjoint.expUnitary B₂ = u₁ * selfAdjoint.expUnitary (ξ • h₂) * u₁⁻¹ :=
    hconj u₁ (by rw [hB₂, selfAdjoint.val_smul, mul_smul_comm, smul_mul_assoc])
  have e₃ : selfAdjoint.expUnitary B₃ =
      (P * u₄) * (selfAdjoint.expUnitary (ξ • h₃))⁻¹ * (P * u₄)⁻¹ := by
    rw [hinv]
    refine hconj _ ?_
    rw [hB₃, Submonoid.coe_mul, star_mul, NegMemClass.coe_neg, selfAdjoint.val_smul]
    simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have e₄ : selfAdjoint.expUnitary B₄ = P * (selfAdjoint.expUnitary (ξ • h₄))⁻¹ * P⁻¹ := by
    rw [hinv]
    refine hconj _ ?_
    rw [hB₄, NegMemClass.coe_neg, selfAdjoint.val_smul]
    simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hW : selfAdjoint.expUnitary (ξ • h₁) * u₁ * (selfAdjoint.expUnitary (ξ • h₂) * u₂) *
        (selfAdjoint.expUnitary (ξ • h₃) * u₃)⁻¹ * (selfAdjoint.expUnitary (ξ • h₄) * u₄)⁻¹ =
      ([ξ • h₁, B₂, B₃, B₄].map selfAdjoint.expUnitary).prod * P := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [e₂, e₃, e₄, hP]
    group
  obtain ⟨hF₂, -⟩ := norm_coe_list_prod_expUnitary_sub_one_sub_le [ξ • h₁, B₂, B₃, B₄]
  have ha₁' : ‖(h₁ : A)‖ ≤ a := ha₁
  have ha₂' : ‖(h₂ : A)‖ ≤ a := ha₂
  have ha₃' : ‖(h₃ : A)‖ ≤ a := ha₃
  have ha₄' : ‖(h₄ : A)‖ ≤ a := ha₄
  have hσ : ([ξ • h₁, B₂, B₃, B₄].map (‖·‖)).sum ≤ 4 * (ξ * a) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hc (ξ • h₁), hc B₂, hc B₃, hc B₄, hB₂, hB₃, hB₄, selfAdjoint.val_smul, norm_neg,
      norm_neg]
    simp only [norm_smul, hn, Real.norm_of_nonneg hξ]
    nlinarith [mul_le_mul_of_nonneg_left ha₁' hξ, mul_le_mul_of_nonneg_left ha₂' hξ,
      mul_le_mul_of_nonneg_left ha₃' hξ, mul_le_mul_of_nonneg_left ha₄' hξ]
  have hσ0 : 0 ≤ ([ξ • h₁, B₂, B₃, B₄].map (‖·‖)).sum := List.sum_nonneg fun _ h ↦ by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 h
    exact norm_nonneg _
  have hAd (w : A) : ‖w - (P : A) * w * star (P : A)‖ ≤ 2 * ‖(P : A) - 1‖ * ‖w‖ := by
    have e : w - (P : A) * w * star (P : A) =
        (1 - (P : A)) * w * star (P : A) + w * (1 - star (P : A)) := by
      noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem P.2)]
    have h1 : ‖(1 - (P : A)) * w‖ ≤ ‖(P : A) - 1‖ * ‖w‖ :=
      (norm_mul_le _ _).trans_eq (by rw [norm_sub_rev])
    have h2 : ‖w * (1 - star (P : A))‖ ≤ ‖w‖ * ‖(P : A) - 1‖ :=
      (norm_mul_le _ _).trans_eq (by
        rw [show (1 : A) - star (P : A) = star (1 - (P : A)) by rw [star_sub, star_one],
          norm_star, norm_sub_rev])
    linarith
  have hsum : (([ξ • h₁, B₂, B₃, B₄].sum : selfAdjoint A) : A) =
      ξ • (((u₁ : A) * h₂ * star (u₁ : A) - h₄) - ((u₄ : A) * h₃ * star (u₄ : A) - h₁) +
        (((u₄ : A) * h₃ * star (u₄ : A) + h₄) -
          (P : A) * ((u₄ : A) * h₃ * star (u₄ : A) + h₄) * star (P : A))) := by
    simp only [List.sum_cons, List.sum_nil, add_zero, AddMemClass.coe_add, selfAdjoint.val_smul,
      hB₂, hB₃, hB₄]
    rw [mul_add, add_mul]
    simp only [smul_add, smul_sub]
    abel
  have hz : ‖(u₄ : A) * h₃ * star (u₄ : A) + h₄‖ ≤ 2 * a := by
    refine (norm_add_le _ _).trans ?_
    rw [hn]
    linarith
  have hsumle : ‖(([ξ • h₁, B₂, B₃, B₄].sum : selfAdjoint A) : A)‖ ≤
      ξ * (2 * (ξ * g) + 4 * a * ‖(P : A) - 1‖) := by
    rw [hsum, norm_smul, Real.norm_of_nonneg hξ]
    refine mul_le_mul_of_nonneg_left ?_ hξ
    have h1 := hAd ((u₄ : A) * h₃ * star (u₄ : A) + h₄)
    have h2 : 2 * ‖(P : A) - 1‖ * ‖(u₄ : A) * h₃ * star (u₄ : A) + h₄‖ ≤
        2 * ‖(P : A) - 1‖ * (2 * a) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
    linarith
  have hsq : ([ξ • h₁, B₂, B₃, B₄].map (‖·‖)).sum ^ 2 ≤ (4 * (ξ * a)) ^ 2 :=
    pow_le_pow_left₀ hσ0 hσ 2
  rw [hW, Submonoid.coe_mul]
  generalize ((([ξ • h₁, B₂, B₃, B₄].map selfAdjoint.expUnitary).prod : unitary A) : A) = F
    at hF₂ ⊢
  generalize (([ξ • h₁, B₂, B₃, B₄].sum : selfAdjoint A) : A) = y at hF₂ hsumle
  have e (p : A) : F * p - 1 = ((F - 1 - I • y) + I • y) * p + (p - 1) := by noncomm_ring
  rw [e (P : A)]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_coe_unitary]
  have h1 := norm_add_le (F - 1 - I • y) (I • y)
  have hI : ‖I • y‖ = ‖y‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  linarith

end Unitary
