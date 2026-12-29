/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.ConstrainedGreen

/-!
# A priori bounds from a constrained Green operator

For `T` positive on `Z = ker q ⊓ ker P`, a field `A` with `P A = 0` and `⟪z, T A⟫ = ⟪z, J⟫` on `Z`
is `h + 𝔊 (J - g)` for every `h` with `q h = q A`, `P h = 0` and `⟪z, T h⟫ = ⟪z, g⟫` on `Z`,
`𝔊 = Z.constrainedGreen T`;
bounds of `𝔊` and of `h` then bound `A`. This is the linear algebra of T. Bałaban, CMP 99 (1985),
75, (1.58)–(1.62).
-/

@[expose] public section

open scoped InnerProductSpace

namespace Submodule

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
  {T : E →ₗ[ℝ] E} {q : E →ₗ[ℝ] F} {P : E →ₗ[ℝ] G}

/-- **The constrained Green representation** (CMP 99 (1985), 75, (1.58)): for a variational lift
`ℋ`, a field `A` with `P A = 0` and `⟪z, T A⟫ = ⟪z, J⟫` on `Z = ker q ⊓ ker P` is
`ℋ (q A) + 𝔊 J`. -/
theorem sub_lift_eq_constrainedGreen (hpos : (LinearMap.ker q ⊓ LinearMap.ker P).IsPosOn T)
    {ℋ : F →ₗ[ℝ] E} (hq : ∀ b, q (ℋ b) = b) (hP : ∀ b, P (ℋ b) = 0)
    (hvar : ∀ b, ∀ z ∈ LinearMap.ker q ⊓ LinearMap.ker P, ⟪z, T (ℋ b)⟫_ℝ = 0)
    {A J : E} (hA : P A = 0)
    (hJ : ∀ z ∈ LinearMap.ker q ⊓ LinearMap.ker P, ⟪z, T A⟫_ℝ = ⟪z, J⟫_ℝ) :
    A - ℋ (q A) = ((LinearMap.ker q ⊓ LinearMap.ker P).constrainedGreen T hpos J : E) := by
  refine (constrainedGreen_eq hpos (Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 ?_,
    LinearMap.mem_ker.2 ?_⟩) fun z hz ↦ ?_).symm
  · rw [map_sub, hq, sub_self]
  · rw [map_sub, hA, hP, sub_self]
  · rw [map_sub, inner_sub_right, hJ z hz, hvar _ z hz, sub_zero]

/-- **The a priori bound from a constrained Green operator and a variational lift**: if `X` is
subadditive, `X (𝔊 f) ≤ B₀ Y f` and `X (ℋ b) ≤ B₀ N b`, then `X A ≤ B₀ (Y J + N (q A))`. -/
theorem le_of_constrainedGreen_of_lift (hpos : (LinearMap.ker q ⊓ LinearMap.ker P).IsPosOn T)
    {ℋ : F →ₗ[ℝ] E} (hq : ∀ b, q (ℋ b) = b) (hP : ∀ b, P (ℋ b) = 0)
    (hvar : ∀ b, ∀ z ∈ LinearMap.ker q ⊓ LinearMap.ker P, ⟪z, T (ℋ b)⟫_ℝ = 0)
    {X Y : E → ℝ} {Nb : F → ℝ} {B₀ : ℝ} (hX : ∀ u v, X (u + v) ≤ X u + X v)
    (hG : ∀ f, X ((LinearMap.ker q ⊓ LinearMap.ker P).constrainedGreen T hpos f : E) ≤ B₀ * Y f)
    (hH : ∀ b, X (ℋ b) ≤ B₀ * Nb b) {A J : E} (hA : P A = 0)
    (hJ : ∀ z ∈ LinearMap.ker q ⊓ LinearMap.ker P, ⟪z, T A⟫_ℝ = ⟪z, J⟫_ℝ) :
    X A ≤ B₀ * (Y J + Nb (q A)) := by
  calc X A = X ((A - ℋ (q A)) + ℋ (q A)) := by rw [sub_add_cancel]
    _ ≤ X (A - ℋ (q A)) + X (ℋ (q A)) := hX _ _
    _ ≤ B₀ * Y J + B₀ * Nb (q A) := by
        rw [sub_lift_eq_constrainedGreen hpos hq hP hvar hA hJ]
        exact add_le_add (hG J) (hH _)
    _ = B₀ * (Y J + Nb (q A)) := (mul_add _ _ _).symm

/-- **The absorbed a priori bound** (CMP 99 (1985), 75, (1.62)): if moreover `0 ≤ X A`,
`0 ≤ B₀`, `Y J ≤ y₀ + c X A`, `N (q A) ≤ b` and `B₀ c ≤ 1 / 2`, then `X A ≤ 2 B₀ (y₀ + b)`. -/
theorem le_of_constrainedGreen_of_lift_of_absorb
    (hpos : (LinearMap.ker q ⊓ LinearMap.ker P).IsPosOn T)
    {ℋ : F →ₗ[ℝ] E} (hq : ∀ b, q (ℋ b) = b) (hP : ∀ b, P (ℋ b) = 0)
    (hvar : ∀ b, ∀ z ∈ LinearMap.ker q ⊓ LinearMap.ker P, ⟪z, T (ℋ b)⟫_ℝ = 0)
    {X Y : E → ℝ} {Nb : F → ℝ} {B₀ : ℝ} (hX : ∀ u v, X (u + v) ≤ X u + X v)
    (hG : ∀ f, X ((LinearMap.ker q ⊓ LinearMap.ker P).constrainedGreen T hpos f : E) ≤ B₀ * Y f)
    (hH : ∀ b, X (ℋ b) ≤ B₀ * Nb b) {A J : E} (hA : P A = 0)
    (hJ : ∀ z ∈ LinearMap.ker q ⊓ LinearMap.ker P, ⟪z, T A⟫_ℝ = ⟪z, J⟫_ℝ)
    (hX0 : 0 ≤ X A) (hB₀ : 0 ≤ B₀) {y₀ c b : ℝ} (hY : Y J ≤ y₀ + c * X A) (hb : Nb (q A) ≤ b)
    (hc : B₀ * c ≤ 1 / 2) :
    X A ≤ 2 * B₀ * (y₀ + b) := by
  have h1 := le_of_constrainedGreen_of_lift hpos hq hP hvar hX hG hH hA hJ
  have h2 : B₀ * (Y J + Nb (q A)) ≤ B₀ * (y₀ + c * X A + b) :=
    mul_le_mul_of_nonneg_left (add_le_add hY hb) hB₀
  have h3 : B₀ * c * X A ≤ 1 / 2 * X A := mul_le_mul_of_nonneg_right hc hX0
  nlinarith [h1, h2, h3]

/-- **The constrained Green representation for an arbitrary lift** (CMP 99 (1985), 75, (1.58)): if
`q h = q A`, `P h = 0`, `P A = 0` and `⟪z, T A⟫ = ⟪z, J⟫` on `Z = ker q ⊓ ker P`, then
`A - h = 𝔊 (J - T h)`. -/
theorem sub_eq_constrainedGreen_sub_of_lift
    (hpos : (LinearMap.ker q ⊓ LinearMap.ker P).IsPosOn T) {A h J : E} (hqh : q h = q A)
    (hPh : P h = 0) (hA : P A = 0)
    (hJ : ∀ z ∈ LinearMap.ker q ⊓ LinearMap.ker P, ⟪z, T A⟫_ℝ = ⟪z, J⟫_ℝ) :
    A - h = ((LinearMap.ker q ⊓ LinearMap.ker P).constrainedGreen T hpos (J - T h) : E) := by
  refine (constrainedGreen_eq hpos (Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 ?_,
    LinearMap.mem_ker.2 ?_⟩) fun z hz ↦ ?_).symm
  · rw [map_sub, hqh, sub_self]
  · rw [map_sub, hA, hPh, sub_self]
  · rw [map_sub, inner_sub_right, inner_sub_right, hJ z hz]

/-- **The a priori bound for an arbitrary lift**: if `X` is subadditive and
`X (𝔊 f) ≤ B₀ Y f`, then `X A ≤ X h + B₀ Y (J - T h)`. -/
theorem le_add_of_constrainedGreen_of_lift
    (hpos : (LinearMap.ker q ⊓ LinearMap.ker P).IsPosOn T) {X Y : E → ℝ} {B₀ : ℝ}
    (hX : ∀ u v, X (u + v) ≤ X u + X v)
    (hG : ∀ f, X ((LinearMap.ker q ⊓ LinearMap.ker P).constrainedGreen T hpos f : E) ≤ B₀ * Y f)
    {A h J : E} (hqh : q h = q A) (hPh : P h = 0) (hA : P A = 0)
    (hJ : ∀ z ∈ LinearMap.ker q ⊓ LinearMap.ker P, ⟪z, T A⟫_ℝ = ⟪z, J⟫_ℝ) :
    X A ≤ X h + B₀ * Y (J - T h) := by
  calc X A = X ((A - h) + h) := by rw [sub_add_cancel]
    _ ≤ X (A - h) + X h := hX _ _
    _ ≤ B₀ * Y (J - T h) + X h := by
        rw [sub_eq_constrainedGreen_sub_of_lift hpos hqh hPh hA hJ]
        exact add_le_add (hG _) le_rfl
    _ = X h + B₀ * Y (J - T h) := add_comm _ _

/-- **The absorbed a priori bound for an arbitrary lift** (CMP 99 (1985), 75, (1.62)): if moreover
`0 ≤ X A`, `0 ≤ B₀`, `Y (J - T h) ≤ y₀ + c X A` and `B₀ c ≤ 1 / 2`, then
`X A ≤ 2 (X h + B₀ y₀)`. -/
theorem le_of_constrainedGreen_sub_of_lift_of_absorb
    (hpos : (LinearMap.ker q ⊓ LinearMap.ker P).IsPosOn T) {X Y : E → ℝ} {B₀ : ℝ}
    (hX : ∀ u v, X (u + v) ≤ X u + X v)
    (hG : ∀ f, X ((LinearMap.ker q ⊓ LinearMap.ker P).constrainedGreen T hpos f : E) ≤ B₀ * Y f)
    {A h J : E} (hqh : q h = q A) (hPh : P h = 0) (hA : P A = 0)
    (hJ : ∀ z ∈ LinearMap.ker q ⊓ LinearMap.ker P, ⟪z, T A⟫_ℝ = ⟪z, J⟫_ℝ)
    (hX0 : 0 ≤ X A) (hB₀ : 0 ≤ B₀) {y₀ c : ℝ} (hY : Y (J - T h) ≤ y₀ + c * X A)
    (hc : B₀ * c ≤ 1 / 2) :
    X A ≤ 2 * (X h + B₀ * y₀) := by
  have h1 := le_add_of_constrainedGreen_of_lift hpos hX hG hqh hPh hA hJ
  have h2 : B₀ * Y (J - T h) ≤ B₀ * (y₀ + c * X A) := mul_le_mul_of_nonneg_left hY hB₀
  have h3 : B₀ * c * X A ≤ 1 / 2 * X A := mul_le_mul_of_nonneg_right hc hX0
  nlinarith [h1, h2, h3]

/-- **Witness**: the premises of `sub_lift_eq_constrainedGreen` hold together at `E = ℂ` (a real
inner product space), `q = Re`, `P = 0`, `T = 1` and the real embedding as the lift, at the field
`A = J = 1 + i`, with `q A ≠ 0` and `𝔊 J = A - ℋ (q A) = i ≠ 0`.
Exercises: (i) premise satisfiability, jointly; (iii) the data and the Green part are nonzero,
stated in the same example. -/
theorem sub_lift_eq_constrainedGreen_witness :
    ∃ hpos : (LinearMap.ker Complex.reLm ⊓ LinearMap.ker (0 : ℂ →ₗ[ℝ] ℝ)).IsPosOn
        (LinearMap.id : ℂ →ₗ[ℝ] ℂ),
      (∀ b, Complex.reLm (Complex.ofRealCLM.toLinearMap b) = b) ∧
      (∀ b, (0 : ℂ →ₗ[ℝ] ℝ) (Complex.ofRealCLM.toLinearMap b) = 0) ∧
      (∀ b, ∀ z ∈ LinearMap.ker Complex.reLm ⊓ LinearMap.ker (0 : ℂ →ₗ[ℝ] ℝ),
        ⟪z, (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (Complex.ofRealCLM.toLinearMap b)⟫_ℝ = 0) ∧
      (0 : ℂ →ₗ[ℝ] ℝ) (1 + Complex.I) = 0 ∧ Complex.reLm (1 + Complex.I) ≠ 0 ∧
      ((LinearMap.ker Complex.reLm ⊓ LinearMap.ker (0 : ℂ →ₗ[ℝ] ℝ)).constrainedGreen
        LinearMap.id hpos (1 + Complex.I) : ℂ) = Complex.I := by
  have hpos : (LinearMap.ker Complex.reLm ⊓ LinearMap.ker (0 : ℂ →ₗ[ℝ] ℝ)).IsPosOn
      (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := fun h _ hh ↦ by
    rw [LinearMap.id_apply]
    exact real_inner_self_pos.2 hh
  have hvar : ∀ b, ∀ z ∈ LinearMap.ker Complex.reLm ⊓ LinearMap.ker (0 : ℂ →ₗ[ℝ] ℝ),
      ⟪z, (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (Complex.ofRealCLM.toLinearMap b)⟫_ℝ = 0 := fun b z hz ↦ by
    have hre : z.re = 0 := by simpa using LinearMap.mem_ker.1 (Submodule.mem_inf.1 hz).1
    simp [Complex.inner, hre]
  have hq : ∀ b, Complex.reLm (Complex.ofRealCLM.toLinearMap b) = b := fun b ↦ by simp
  have hP : ∀ b, (0 : ℂ →ₗ[ℝ] ℝ) (Complex.ofRealCLM.toLinearMap b) = 0 :=
    fun b ↦ LinearMap.zero_apply _
  have key := sub_lift_eq_constrainedGreen hpos hq hP hvar (A := 1 + Complex.I)
    (J := 1 + Complex.I) (LinearMap.zero_apply _) fun _ _ ↦ rfl
  refine ⟨hpos, hq, hP, hvar, LinearMap.zero_apply _, by simp, ?_⟩
  rw [← key]
  simp

/-- **The constrained Green representation for a lift with a defect** (CMP 99 (1985), 75, (1.58)):
if `q h = q A`, `P h = 0`, `P A = 0`, `⟪z, T A⟫ = ⟪z, J⟫` and `⟪z, T h⟫ = ⟪z, g⟫` on
`Z = ker q ⊓ ker P`, then `A - h = 𝔊 (J - g)`: `g = 0` for a variational lift, `g = T h` for any. -/
theorem sub_eq_constrainedGreen_sub_of_lift_of_inner_eq
    (hpos : (LinearMap.ker q ⊓ LinearMap.ker P).IsPosOn T) {A h J g : E} (hqh : q h = q A)
    (hPh : P h = 0) (hA : P A = 0)
    (hJ : ∀ z ∈ LinearMap.ker q ⊓ LinearMap.ker P, ⟪z, T A⟫_ℝ = ⟪z, J⟫_ℝ)
    (hg : ∀ z ∈ LinearMap.ker q ⊓ LinearMap.ker P, ⟪z, T h⟫_ℝ = ⟪z, g⟫_ℝ) :
    A - h = ((LinearMap.ker q ⊓ LinearMap.ker P).constrainedGreen T hpos (J - g) : E) := by
  refine (constrainedGreen_eq hpos (Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 ?_,
    LinearMap.mem_ker.2 ?_⟩) fun z hz ↦ ?_).symm
  · rw [map_sub, hqh, sub_self]
  · rw [map_sub, hA, hPh, sub_self]
  · rw [map_sub, inner_sub_right, inner_sub_right, hJ z hz, hg z hz]

/-- **The a priori bound for a lift with a defect**: if `X` is subadditive and
`X (𝔊 f) ≤ B₀ Y f`, then `X A ≤ X h + B₀ Y (J - g)`. -/
theorem le_add_of_constrainedGreen_of_lift_of_inner_eq
    (hpos : (LinearMap.ker q ⊓ LinearMap.ker P).IsPosOn T) {X Y : E → ℝ} {B₀ : ℝ}
    (hX : ∀ u v, X (u + v) ≤ X u + X v)
    (hG : ∀ f, X ((LinearMap.ker q ⊓ LinearMap.ker P).constrainedGreen T hpos f : E) ≤ B₀ * Y f)
    {A h J g : E} (hqh : q h = q A) (hPh : P h = 0) (hA : P A = 0)
    (hJ : ∀ z ∈ LinearMap.ker q ⊓ LinearMap.ker P, ⟪z, T A⟫_ℝ = ⟪z, J⟫_ℝ)
    (hg : ∀ z ∈ LinearMap.ker q ⊓ LinearMap.ker P, ⟪z, T h⟫_ℝ = ⟪z, g⟫_ℝ) :
    X A ≤ X h + B₀ * Y (J - g) := by
  calc X A = X ((A - h) + h) := by rw [sub_add_cancel]
    _ ≤ X (A - h) + X h := hX _ _
    _ ≤ B₀ * Y (J - g) + X h := by
        rw [sub_eq_constrainedGreen_sub_of_lift_of_inner_eq hpos hqh hPh hA hJ hg]
        exact add_le_add (hG _) le_rfl
    _ = X h + B₀ * Y (J - g) := add_comm _ _

end Submodule

/-- info:
'Submodule.sub_lift_eq_constrainedGreen'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.sub_lift_eq_constrainedGreen

/-- info:
'Submodule.le_of_constrainedGreen_of_lift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.le_of_constrainedGreen_of_lift

/-- info:
'Submodule.le_of_constrainedGreen_of_lift_of_absorb'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.le_of_constrainedGreen_of_lift_of_absorb

/-- info:
'Submodule.sub_eq_constrainedGreen_sub_of_lift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.sub_eq_constrainedGreen_sub_of_lift

/-- info:
'Submodule.le_add_of_constrainedGreen_of_lift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.le_add_of_constrainedGreen_of_lift

/-- info:
'Submodule.le_of_constrainedGreen_sub_of_lift_of_absorb'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.le_of_constrainedGreen_sub_of_lift_of_absorb

/-- info:
'Submodule.sub_lift_eq_constrainedGreen_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.sub_lift_eq_constrainedGreen_witness

/-- info:
'Submodule.sub_eq_constrainedGreen_sub_of_lift_of_inner_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.sub_eq_constrainedGreen_sub_of_lift_of_inner_eq

/-- info:
'Submodule.le_add_of_constrainedGreen_of_lift_of_inner_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.le_add_of_constrainedGreen_of_lift_of_inner_eq
