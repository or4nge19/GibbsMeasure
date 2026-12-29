/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGauge
public import GibbsMeasure.Model.LatticeGauge.CorrectedDatumIdentification
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionGradient
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLog
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexGauge
public import GibbsMeasure.Model.LatticeGauge.GaugeTransform

/-!
# The order of the factors of the composite gauge transformation

T. Bałaban, *Spaces of regular gauge field configurations on a lattice and gauge fixing
conditions*, CMP 99 (1985), 75, Sect. D (PDF pp. 89–90, 94–95). With the action of CMP 98 (8),
`U^u(x, x') = u(x) U(x, x') u(x')⁻¹` (`gaugeTransform`, a left action), the configuration
`U₁ = U′^{u₁⁻¹}` of (1.69) is carried by `u′` to `U₁^{u′⁻¹} = U′^{(u₁ u′)⁻¹}` ((1.81)); the
composite gauge transformation is `u₁ u′`. The print writes the constraints (1.29) of the composite
as (1.78) at `u′ u₁` (p. 90, and (1.107) of Proposition 5), and the uniqueness argument (1.112)
(p. 95) takes `u′ = u₂ u₁⁻¹`, for which `u′ u₁ = u₂` but `U₁^{u′⁻¹} = U′^{(u₁ u₂ u₁⁻¹)⁻¹}`. The two
orders agree where the factors commute (the abelian case, `u₁ = 1`). This file states both orders
and the reparametrisation `u″ = u₁ u′ u₁⁻¹` (`MulAut.conj u₁`) that carries one onto the other.

* `isAveragedGaugeConstraint_of_blocks`: **(1.68) ⇒ (1.29)**: the constraints on the levels
  `j ≤ k - 1` and the level-`k - 1` average equal to `1` on the blocks `B(Λ_k)` give the
  constraint on `Λ_k` (p. 90: "the average of a gauge function equal to `1` on `B(y)` is `1`").
* `IsAveragedGaugeConstraint.mul_left_iff`: **(1.78) in the order of the print**, `u′ u₁`;
  `IsAveragedGaugeConstraint.mul_right_iff`: (1.78) at `u₁ u′`, the composite (1.81) reads.
* `isAveragedGaugeConstraint_conj_mul_iff`, `image_conj_setOf_isAveragedGaugeConstraint`: **the
  bridge**: `u″ u₁ = u₁ u′` for `u″ = u₁ u′ u₁⁻¹`, so `MulAut.conj u₁` maps the solutions of
  (1.29) at `u₁ u′` onto those at `u″ u₁`; `isAveragedGaugeConstraint_mul_comm_of_commute`: the
  orders coincide where the factors commute.
* What the bridge preserves, for `u₁` contractive both ways (unitary): the values of the gauge
  transformation (`gaugeValueLE_conj_iff`, CMP 98 (176)); the generator, `λ″ = u₁ λ u₁⁻¹`
  (`conj_expGaugeC`, with `‖λ″‖ = ‖λ‖` by `norm_units_conj_eq`); the gradient exactly when the
  background is transformed with it (`gaugeGradientLE_conj_iff`, CMP 98 (177)).
* What it loses at a fixed background: `GaugeGradientLE.conj`, the gradient grows by at most
  `2 s g₁`, `s` the size of the values of `u′` and `g₁` the gradient of `u₁`
  (`GaugeGradientLE.change_background`, the change of background).
* (1.112): `gaugeTransform_inv_mul_inv_gaugeTransform_inv` (`u′ = u₁⁻¹ u₂` carries `U₁` to `U₂`
  and `u₁ u′ = u₂`) and `gaugeTransform_mul_inv_inv_gaugeTransform_inv` (the print's
  `u′ = u₂ u₁⁻¹ = u₁ (u₁⁻¹ u₂) u₁⁻¹` carries `U₁` to `U′^{(u₁ u₂ u₁⁻¹)⁻¹}`).
-/

@[expose] public section

open Complex
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### Conjugation by units contractive both ways -/

section Units

variable {A : Type*} [CStarAlgebra A]

/-- **Conjugation by a unit contractive both ways is an isometry**: `‖u x u⁻¹‖ = ‖x‖`. -/
theorem norm_units_conj_eq {u : Aˣ} (hu : ‖(u : A)‖ ≤ 1 ∧ ‖((u⁻¹ : Aˣ) : A)‖ ≤ 1) (x : A) :
    ‖(u : A) * x * ((u⁻¹ : Aˣ) : A)‖ = ‖x‖ := by
  refine le_antisymm (norm_units_conj_le hu x) ?_
  have h := norm_units_conj_le (u := u⁻¹) ⟨hu.2, by rw [inv_inv]; exact hu.1⟩
    ((u : A) * x * ((u⁻¹ : Aˣ) : A))
  have e : ((u⁻¹ : Aˣ) : A) * ((u : A) * x * ((u⁻¹ : Aˣ) : A)) * (((u⁻¹)⁻¹ : Aˣ) : A) = x := by
    simp only [inv_inv, mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left]
  rwa [e] at h

/-- **The distance to `1` is invariant under conjugation** by a unit contractive both ways. -/
theorem norm_units_conj_sub_one_eq {u : Aˣ} (hu : ‖(u : A)‖ ≤ 1 ∧ ‖((u⁻¹ : Aˣ) : A)‖ ≤ 1)
    (h : Aˣ) : ‖((u * h * u⁻¹ : Aˣ) : A) - 1‖ = ‖(h : A) - 1‖ := by
  have e : ((u * h * u⁻¹ : Aˣ) : A) - 1 = (u : A) * ((h : A) - 1) * ((u⁻¹ : Aˣ) : A) := by
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [e, norm_units_conj_eq hu]

/-- **The values are preserved by the bridge** (CMP 98 (176); CMP 99a (1.76)–(1.77)): for `u₁`
contractive both ways, `u″ = u₁ u′ u₁⁻¹` has values within `s` of `1`, with their inverses, iff
`u′` has. -/
theorem gaugeValueLE_conj_iff {X : Type*} {u₁ : X → Aˣ} (u' : X → Aˣ)
    (hu₁ : ∀ x, ‖((u₁ x : Aˣ) : A)‖ ≤ 1 ∧ ‖(((u₁ x)⁻¹ : Aˣ) : A)‖ ≤ 1) (s : ℝ) :
    GaugeValueLE (MulAut.conj u₁ u') s ↔ GaugeValueLE u' s := by
  have h (x : X) : (MulAut.conj u₁ u') x = u₁ x * u' x * (u₁ x)⁻¹ := by
    simp only [MulAut.conj_apply, Pi.mul_apply, Pi.inv_apply]
  have hi (x : X) : ((MulAut.conj u₁ u') x)⁻¹ = u₁ x * (u' x)⁻¹ * (u₁ x)⁻¹ := by
    rw [h]
    group
  unfold GaugeValueLE
  refine forall_congr' fun x ↦ ?_
  rw [hi, h, norm_units_conj_sub_one_eq (hu₁ x), norm_units_conj_sub_one_eq (hu₁ x)]

/-- **The generator under the bridge** (CMP 99a (1.77), `u′ = e^{iλ}`): `u₁ e^{iλ} u₁⁻¹ =
e^{i u₁ λ u₁⁻¹}`, so `λ″ = u₁ λ u₁⁻¹`; for `u₁` contractive both ways `‖λ″‖ = ‖λ‖`
(`norm_units_conj_eq`). -/
theorem conj_expGaugeC {X : Type*} (u₁ : X → Aˣ) (ω : X → A) :
    MulAut.conj u₁ (expGaugeC ω) =
      expGaugeC fun x ↦ (u₁ x : A) * ω x * (((u₁ x)⁻¹ : Aˣ) : A) := by
  funext x
  simp only [MulAut.conj_apply, Pi.mul_apply, Pi.inv_apply, expGaugeC]
  rw [← expUnit_units_conj, mul_smul_comm, smul_mul_assoc]

end Units

/-! ### The gradient under the bridge -/

section Gradient

variable {ι A : Type*} [CStarAlgebra A]

/-- **The gradient is preserved by the bridge when the background is transformed with it**
(CMP 98 (8), (177)): for `u₁` contractive both ways, the gauge gradient of `u″ = u₁ u′ u₁⁻¹` at
the background `V` is at most `r` iff that of `u′` at `V^{u₁⁻¹}` is. -/
theorem gaugeGradientLE_conj_iff {X : Type*} [AddCommGroup X] (e : ι → X)
    (V : LatticeLink X ι → Aˣ) {u₁ : X → Aˣ} (u' : X → Aˣ)
    (hu₁ : ∀ x, ‖((u₁ x : Aˣ) : A)‖ ≤ 1 ∧ ‖(((u₁ x)⁻¹ : Aˣ) : A)‖ ≤ 1) (r : ℝ) :
    GaugeGradientLE e V (MulAut.conj u₁ u') r ↔
      GaugeGradientLE e (gaugeTransform LatticeLink.site (LatticeLink.target e) u₁⁻¹ V) u' r := by
  unfold GaugeGradientLE
  refine forall_congr' fun l ↦ ?_
  have h₁ : ((MulAut.conj u₁ u') l.site)⁻¹ * V l * (MulAut.conj u₁ u') (l.target e) * (V l)⁻¹ =
      u₁ l.site * ((u' l.site)⁻¹ *
        gaugeTransform LatticeLink.site (LatticeLink.target e) u₁⁻¹ V l * u' (l.target e) *
        (gaugeTransform LatticeLink.site (LatticeLink.target e) u₁⁻¹ V l)⁻¹) *
        (u₁ l.site)⁻¹ := by
    simp only [MulAut.conj_apply, Pi.mul_apply, Pi.inv_apply, gaugeTransform_apply]
    group
  have h₂ : V l * ((MulAut.conj u₁ u') (l.target e))⁻¹ * (V l)⁻¹ * (MulAut.conj u₁ u') l.site =
      u₁ l.site * (gaugeTransform LatticeLink.site (LatticeLink.target e) u₁⁻¹ V l *
        (u' (l.target e))⁻¹ *
        (gaugeTransform LatticeLink.site (LatticeLink.target e) u₁⁻¹ V l)⁻¹ * u' l.site) *
        (u₁ l.site)⁻¹ := by
    simp only [MulAut.conj_apply, Pi.mul_apply, Pi.inv_apply, gaugeTransform_apply]
    group
  rw [h₁, h₂, norm_units_conj_sub_one_eq (hu₁ l.site), norm_units_conj_sub_one_eq (hu₁ l.site)]

/-- **The gradient under a change of background** (CMP 98 (177)): if `W = D V` with
`‖D - 1‖, ‖D⁻¹ - 1‖ ≤ d` on every link, all units contractive both ways, a gauge transformation
`u′` with gradient `g` at `V` and values within `s` of `1` has gradient `g + 2 s d` at `W`. -/
theorem GaugeGradientLE.change_background {X : Type*} [AddCommGroup X] {e : ι → X}
    {V W : LatticeLink X ι → Aˣ} {u' : X → Aˣ} {g s d : ℝ}
    (hV : ∀ l, ‖((V l : Aˣ) : A)‖ ≤ 1 ∧ ‖(((V l)⁻¹ : Aˣ) : A)‖ ≤ 1)
    (hD : ∀ l, ‖((W l * (V l)⁻¹ : Aˣ) : A)‖ ≤ 1 ∧ ‖(((W l * (V l)⁻¹)⁻¹ : Aˣ) : A)‖ ≤ 1)
    (hu' : ∀ x, ‖((u' x : Aˣ) : A)‖ ≤ 1 ∧ ‖(((u' x)⁻¹ : Aˣ) : A)‖ ≤ 1)
    (hd : ∀ l, ‖((W l * (V l)⁻¹ : Aˣ) : A) - 1‖ ≤ d ∧ ‖((V l * (W l)⁻¹ : Aˣ) : A) - 1‖ ≤ d)
    (h : GaugeGradientLE e V u' g) (hs : GaugeValueLE u' s) :
    GaugeGradientLE e W u' (g + 2 * s * d) := by
  have hmul : ∀ a b : Aˣ, (‖(a : A)‖ ≤ 1 ∧ ‖((a⁻¹ : Aˣ) : A)‖ ≤ 1) →
      (‖(b : A)‖ ≤ 1 ∧ ‖((b⁻¹ : Aˣ) : A)‖ ≤ 1) →
      ‖((a * b : Aˣ) : A)‖ ≤ 1 ∧ ‖(((a * b)⁻¹ : Aˣ) : A)‖ ≤ 1 := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha.1).trans hb.1)
    · rw [mul_inv_rev, Units.val_mul]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb.2).trans ha.2)
  have hinv : ∀ a : Aˣ, (‖(a : A)‖ ≤ 1 ∧ ‖((a⁻¹ : Aˣ) : A)‖ ≤ 1) →
      ‖((a⁻¹ : Aˣ) : A)‖ ≤ 1 ∧ ‖(((a⁻¹)⁻¹ : Aˣ) : A)‖ ≤ 1 :=
    fun a ha ↦ ⟨ha.2, by rw [inv_inv]; exact ha.1⟩
  have key₁ : ∀ a D P : Aˣ, (‖(a : A)‖ ≤ 1 ∧ ‖((a⁻¹ : Aˣ) : A)‖ ≤ 1) →
      (‖(D : A)‖ ≤ 1 ∧ ‖((D⁻¹ : Aˣ) : A)‖ ≤ 1) → ‖(P : A)‖ ≤ 1 →
      ‖((a⁻¹ * D * a * P * D⁻¹ : Aˣ) : A) - 1‖ ≤
        ‖(P : A) - 1‖ + 2 * ‖((a⁻¹ : Aˣ) : A) - 1‖ * ‖(D : A) - 1‖ := by
    intro a D P ha hD hP
    obtain ⟨hD₁, hD₂⟩ := hD
    have e : ((a⁻¹ * D * a * P * D⁻¹ : Aˣ) : A) - 1 =
        (((a⁻¹ * D * a : Aˣ) : A) - D) * P * ((D⁻¹ : Aˣ) : A) +
          (D : A) * ((P : A) - 1) * ((D⁻¹ : Aˣ) : A) := by
      rw [Units.val_mul, Units.val_mul]
      simp only [sub_mul, mul_sub, mul_one, Units.mul_inv]
      abel
    have hc := norm_units_conj_sub_le (E := a⁻¹) (by rw [inv_inv]; exact ha.1) le_rfl (D : A)
    rw [inv_inv] at hc
    have hc' : ‖((a⁻¹ * D * a : Aˣ) : A) - D‖ ≤
        2 * ‖((a⁻¹ : Aˣ) : A) - 1‖ * ‖(D : A) - 1‖ := by
      rw [Units.val_mul, Units.val_mul]
      exact hc
    have t₁ : ‖(((a⁻¹ * D * a : Aˣ) : A) - D) * P * ((D⁻¹ : Aˣ) : A)‖ ≤
        ‖((a⁻¹ * D * a : Aˣ) : A) - D‖ := by
      calc _ ≤ ‖((a⁻¹ * D * a : Aˣ) : A) - D‖ * ‖(P : A)‖ * ‖((D⁻¹ : Aˣ) : A)‖ :=
            (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ ‖((a⁻¹ * D * a : Aˣ) : A) - D‖ * 1 * 1 := by gcongr
        _ = _ := by ring
    have t₂ := norm_units_conj_eq ⟨hD₁, hD₂⟩ ((P : A) - 1)
    rw [e]
    linarith [norm_add_le ((((a⁻¹ * D * a : Aˣ) : A) - D) * P * ((D⁻¹ : Aˣ) : A))
      ((D : A) * ((P : A) - 1) * ((D⁻¹ : Aˣ) : A))]
  have key₂ : ∀ a D Q : Aˣ, (‖(a : A)‖ ≤ 1 ∧ ‖((a⁻¹ : Aˣ) : A)‖ ≤ 1) →
      (‖(D : A)‖ ≤ 1 ∧ ‖((D⁻¹ : Aˣ) : A)‖ ≤ 1) → ‖(Q : A)‖ ≤ 1 →
      ‖((D * Q * (a⁻¹ * D⁻¹ * a) : Aˣ) : A) - 1‖ ≤
        ‖(Q : A) - 1‖ + 2 * ‖((a⁻¹ : Aˣ) : A) - 1‖ * ‖((D⁻¹ : Aˣ) : A) - 1‖ := by
    intro a D Q ha hD hQ
    obtain ⟨hD₁, hD₂⟩ := hD
    have e : ((D * Q * (a⁻¹ * D⁻¹ * a) : Aˣ) : A) - 1 =
        (D : A) * Q * (((a⁻¹ * D⁻¹ * a : Aˣ) : A) - ((D⁻¹ : Aˣ) : A)) +
          (D : A) * ((Q : A) - 1) * ((D⁻¹ : Aˣ) : A) := by
      rw [Units.val_mul, Units.val_mul]
      simp only [sub_mul, mul_sub, mul_one, Units.mul_inv]
      abel
    have hc := norm_units_conj_sub_le (E := a⁻¹) (by rw [inv_inv]; exact ha.1) le_rfl
      ((D⁻¹ : Aˣ) : A)
    rw [inv_inv] at hc
    have hc' : ‖((a⁻¹ * D⁻¹ * a : Aˣ) : A) - ((D⁻¹ : Aˣ) : A)‖ ≤
        2 * ‖((a⁻¹ : Aˣ) : A) - 1‖ * ‖((D⁻¹ : Aˣ) : A) - 1‖ := by
      rw [Units.val_mul, Units.val_mul]
      exact hc
    have t₁ : ‖(D : A) * Q * (((a⁻¹ * D⁻¹ * a : Aˣ) : A) - ((D⁻¹ : Aˣ) : A))‖ ≤
        ‖((a⁻¹ * D⁻¹ * a : Aˣ) : A) - ((D⁻¹ : Aˣ) : A)‖ := by
      calc _ ≤ ‖(D : A)‖ * ‖(Q : A)‖ *
            ‖((a⁻¹ * D⁻¹ * a : Aˣ) : A) - ((D⁻¹ : Aˣ) : A)‖ :=
            (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * 1 * ‖((a⁻¹ * D⁻¹ * a : Aˣ) : A) - ((D⁻¹ : Aˣ) : A)‖ := by gcongr
        _ = _ := by ring
    have t₂ := norm_units_conj_eq ⟨hD₁, hD₂⟩ ((Q : A) - 1)
    rw [e]
    linarith [norm_add_le ((D : A) * Q * (((a⁻¹ * D⁻¹ * a : Aˣ) : A) - ((D⁻¹ : Aˣ) : A)))
      ((D : A) * ((Q : A) - 1) * ((D⁻¹ : Aˣ) : A))]
  unfold GaugeGradientLE at h ⊢
  intro l
  obtain ⟨hP, hQ⟩ := h l
  obtain ⟨hd₁, hd₂⟩ := hd l
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hs l.site).1
  have hx : ‖(((u' l.site)⁻¹ : Aˣ) : A) - 1‖ ≤ s := (hs l.site).2
  have hPn : ‖(((u' l.site)⁻¹ * V l * u' (l.target e) * (V l)⁻¹ : Aˣ) : A)‖ ≤ 1 :=
    (hmul _ _ (hmul _ _ (hmul _ _ (hinv _ (hu' l.site)) (hV l)) (hu' (l.target e)))
      (hinv _ (hV l))).1
  have hQn : ‖((V l * (u' (l.target e))⁻¹ * (V l)⁻¹ * u' l.site : Aˣ) : A)‖ ≤ 1 :=
    (hmul _ _ (hmul _ _ (hmul _ _ (hV l) (hinv _ (hu' (l.target e)))) (hinv _ (hV l)))
      (hu' l.site)).1
  have e₁ : (u' l.site)⁻¹ * W l * u' (l.target e) * (W l)⁻¹ =
      (u' l.site)⁻¹ * (W l * (V l)⁻¹) * u' l.site *
        ((u' l.site)⁻¹ * V l * u' (l.target e) * (V l)⁻¹) * (W l * (V l)⁻¹)⁻¹ := by
    group
  have e₂ : W l * (u' (l.target e))⁻¹ * (W l)⁻¹ * u' l.site =
      W l * (V l)⁻¹ * (V l * (u' (l.target e))⁻¹ * (V l)⁻¹ * u' l.site) *
        ((u' l.site)⁻¹ * (W l * (V l)⁻¹)⁻¹ * u' l.site) := by
    group
  have hDi : (W l * (V l)⁻¹)⁻¹ = V l * (W l)⁻¹ := by rw [mul_inv_rev, inv_inv]
  have hd₂' : ‖(((W l * (V l)⁻¹)⁻¹ : Aˣ) : A) - 1‖ ≤ d := by
    rw [hDi]
    exact hd₂
  have k₁ := key₁ (u' l.site) (W l * (V l)⁻¹) _ (hu' l.site) (hD l) hPn
  have k₂ := key₂ (u' l.site) (W l * (V l)⁻¹) _ (hu' l.site) (hD l) hQn
  refine ⟨?_, ?_⟩
  · rw [e₁]
    linarith [mul_le_mul hx hd₁ (norm_nonneg _) hs0]
  · rw [e₂]
    linarith [mul_le_mul hx hd₂' (norm_nonneg _) hs0]

/-- **What the bridge loses at a fixed background** (CMP 98 (177); CMP 99a (1.74), (1.77)): for
`V`, `u₁`, `u′` contractive both ways, if `u₁` has gradient `g₁` and `u′` has gradient `g` at `V`
and values within `s` of `1`, then `u″ = u₁ u′ u₁⁻¹` has gradient `g + 2 s g₁` at `V`. -/
theorem GaugeGradientLE.conj {X : Type*} [AddCommGroup X] {e : ι → X}
    {V : LatticeLink X ι → Aˣ} {u₁ u' : X → Aˣ} {g₁ g s : ℝ}
    (hV : ∀ l, ‖((V l : Aˣ) : A)‖ ≤ 1 ∧ ‖(((V l)⁻¹ : Aˣ) : A)‖ ≤ 1)
    (hu₁ : ∀ x, ‖((u₁ x : Aˣ) : A)‖ ≤ 1 ∧ ‖(((u₁ x)⁻¹ : Aˣ) : A)‖ ≤ 1)
    (hu' : ∀ x, ‖((u' x : Aˣ) : A)‖ ≤ 1 ∧ ‖(((u' x)⁻¹ : Aˣ) : A)‖ ≤ 1)
    (h₁ : GaugeGradientLE e V u₁ g₁) (h : GaugeGradientLE e V u' g) (hs : GaugeValueLE u' s) :
    GaugeGradientLE e V (MulAut.conj u₁ u') (g + 2 * s * g₁) := by
  have hmul : ∀ a b : Aˣ, (‖(a : A)‖ ≤ 1 ∧ ‖((a⁻¹ : Aˣ) : A)‖ ≤ 1) →
      (‖(b : A)‖ ≤ 1 ∧ ‖((b⁻¹ : Aˣ) : A)‖ ≤ 1) →
      ‖((a * b : Aˣ) : A)‖ ≤ 1 ∧ ‖(((a * b)⁻¹ : Aˣ) : A)‖ ≤ 1 := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha.1).trans hb.1)
    · rw [mul_inv_rev, Units.val_mul]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb.2).trans ha.2)
  have hinv : ∀ a : Aˣ, (‖(a : A)‖ ≤ 1 ∧ ‖((a⁻¹ : Aˣ) : A)‖ ≤ 1) →
      ‖((a⁻¹ : Aˣ) : A)‖ ≤ 1 ∧ ‖(((a⁻¹)⁻¹ : Aˣ) : A)‖ ≤ 1 :=
    fun a ha ↦ ⟨ha.2, by rw [inv_inv]; exact ha.1⟩
  have hW (l : LatticeLink X ι) :
      gaugeTransform LatticeLink.site (LatticeLink.target e) u₁⁻¹ V l * (V l)⁻¹ =
        (u₁ l.site)⁻¹ * V l * u₁ (l.target e) * (V l)⁻¹ := by
    simp only [gaugeTransform_apply, Pi.inv_apply, inv_inv]
  have hW' (l : LatticeLink X ι) :
      V l * (gaugeTransform LatticeLink.site (LatticeLink.target e) u₁⁻¹ V l)⁻¹ =
        V l * (u₁ (l.target e))⁻¹ * (V l)⁻¹ * u₁ l.site := by
    simp only [gaugeTransform_apply, Pi.inv_apply, inv_inv]
    group
  refine (gaugeGradientLE_conj_iff e V u' hu₁ _).2
    (h.change_background hV (fun l ↦ ?_) hu' (fun l ↦ ?_) hs)
  · rw [hW]
    exact hmul _ _ (hmul _ _ (hmul _ _ (hinv _ (hu₁ l.site)) (hV l)) (hu₁ (l.target e)))
      (hinv _ (hV l))
  · rw [hW, hW']
    exact h₁ l

end Gradient

/-! ### The second place: the uniqueness argument (1.112) -/

section Transform

variable {E S G : Type*} [Group G] (src tgt : E → S)

/-- **CMP 99a (1.112) in the order of (1.81)**: for `U₁ = U^{u₁⁻¹}`, `U₂ = U^{u₂⁻¹}` and
`u′ = u₁⁻¹ u₂` (so that `u₁ u′ = u₂`), `U₁^{u′⁻¹} = U₂`. -/
theorem gaugeTransform_inv_mul_inv_gaugeTransform_inv (u₁ u₂ : S → G) (U : E → G) :
    gaugeTransform src tgt (u₁⁻¹ * u₂)⁻¹ (gaugeTransform src tgt u₁⁻¹ U) =
      gaugeTransform src tgt u₂⁻¹ U := by
  rw [← gaugeTransform_mul]
  congr 1
  group

/-- **CMP 99a (1.112) in the order of the print**: `u′ = u₂ u₁⁻¹`, the image of `u₁⁻¹ u₂` under
`MulAut.conj u₁`, carries `U₁ = U^{u₁⁻¹}` to `U^{(u₁ u₂ u₁⁻¹)⁻¹}`, the transform by the
conjugate of `u₂` (which is `U₂ = U^{u₂⁻¹}` where `u₁` and `u₂` commute). -/
theorem gaugeTransform_mul_inv_inv_gaugeTransform_inv (u₁ u₂ : S → G) (U : E → G) :
    gaugeTransform src tgt (u₂ * u₁⁻¹)⁻¹ (gaugeTransform src tgt u₁⁻¹ U) =
      gaugeTransform src tgt (MulAut.conj u₁ u₂)⁻¹ U := by
  rw [← gaugeTransform_mul, MulAut.conj_apply]
  congr 1
  group

end Transform

namespace LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} (F : (ι → ℤ) → Finset (List (ι × Bool)))

/-! ### The constraints (1.29) of the composite -/

section Constraint

/-- **(1.68) ⇒ (1.29)** (CMP 99a p. 90): if the averages of `v` are `1` on `Λ_j` for the levels
`j ≤ k - 1` (the carrier's levels `i ≥ 1`) and the average on level `k - 1` is `1` on the blocks
`B(Λ_k)` of the sites of `Λ_k`, then `v` satisfies the constraints (1.29): the one-step average
of a gauge transformation equal to `1` on the block of `y` is `1` at `y`. -/
theorem isAveragedGaugeConstraint_of_blocks [NeZero L] [NeZero N] (hF : IsContourChoice F)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {U₀ : LevelField ι n L N K}
    {v : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ} (hK : 1 ≤ K)
    (h : ∀ i, 1 ≤ i → i ≤ K → ∀ y ∈ levelSites L N K Ω i,
      finestGaugeTransformAverage F L N K (finestBackground L N U₀) i v y = 1)
    (hB : ∀ z ∈ levelSites L N K Ω 0, ∀ x : ι → ZMod (towerSize L N 1),
      torusBlockIndex L (towerSize L N 0) x = z →
        finestGaugeTransformAverage F L N K (finestBackground L N U₀) 1 v x = 1) :
    IsAveragedGaugeConstraint F Ω U₀ v := by
  intro i hi y hy
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [finestGaugeTransformAverage_succ _ (show 0 + 1 ≤ K by omega)]
    exact gaugeTransformAverage_eq_one_of_eq_one F _ _ y
      (hB y hy _ (torusBlockIndex_torusBlockCenter y))
      fun q hq Γ hΓ ↦ hB y hy _ (torusBlockIndex_pathEnd_of_mem hF y hq hΓ)
  · exact h i hpos hi y hy

/-- **(1.78) given (1.29) for `u₁`**: when `u₁` satisfies the constraints (1.29), a gauge
transformation `v` satisfies them iff `ṽ^j (ũ₁^j)⁻¹ = 1` on `Λ_j` on every level. -/
theorem IsAveragedGaugeConstraint.iff_forall_mul_inv_eq_one
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {U₀ : LevelField ι n L N K}
    {u₁ : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ}
    (h₁ : IsAveragedGaugeConstraint F Ω U₀ u₁)
    (v : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ) :
    IsAveragedGaugeConstraint F Ω U₀ v ↔ ∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i,
      finestGaugeTransformAverage F L N K (finestBackground L N U₀) i v y *
        (finestGaugeTransformAverage F L N K (finestBackground L N U₀) i u₁ y)⁻¹ = 1 := by
  unfold IsAveragedGaugeConstraint
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ forall_congr' fun y ↦
    forall_congr' fun hy ↦ ?_
  rw [h₁ i hi y hy, inv_one, mul_one]

/-- **CMP 99a (1.78) in the order of the print** (p. 90): for `u₁` with (1.29), the composite
`u′ u₁` satisfies (1.29) iff `ũ′^j = (R₀u′u₁)‾^j ((R₀u₁)‾^j)⁻¹ = 1` on `Λ_j`, `j = 0, …, k`. -/
theorem IsAveragedGaugeConstraint.mul_left_iff
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {U₀ : LevelField ι n L N K}
    {u₁ : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ}
    (h₁ : IsAveragedGaugeConstraint F Ω U₀ u₁)
    (u' : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ) :
    IsAveragedGaugeConstraint F Ω U₀ (u' * u₁) ↔ ∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i,
      finestGaugeTransformAverage F L N K (finestBackground L N U₀) i (u' * u₁) y *
        (finestGaugeTransformAverage F L N K (finestBackground L N U₀) i u₁ y)⁻¹ = 1 :=
  h₁.iff_forall_mul_inv_eq_one F _

/-- **CMP 99a (1.78) at the composite that (1.81) reads**: for `u₁` with (1.29), `u₁ u′`
satisfies (1.29) iff `(R₀u₁u′)‾^j ((R₀u₁)‾^j)⁻¹ = 1` on `Λ_j`, `j = 0, …, k`; by CMP 98 (8),
`U₁^{u′⁻¹} = U′^{(u₁ u′)⁻¹}` for `U₁ = U′^{u₁⁻¹}`. -/
theorem IsAveragedGaugeConstraint.mul_right_iff
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {U₀ : LevelField ι n L N K}
    {u₁ : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ}
    (h₁ : IsAveragedGaugeConstraint F Ω U₀ u₁)
    (u' : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ) :
    IsAveragedGaugeConstraint F Ω U₀ (u₁ * u') ↔ ∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i,
      finestGaugeTransformAverage F L N K (finestBackground L N U₀) i (u₁ * u') y *
        (finestGaugeTransformAverage F L N K (finestBackground L N U₀) i u₁ y)⁻¹ = 1 :=
  h₁.iff_forall_mul_inv_eq_one F _

/-- **The bridge between the two orders**: for `u″ = u₁ u′ u₁⁻¹` (`MulAut.conj u₁ u′`),
`u″ u₁ = u₁ u′`, so `u″ u₁` satisfies (1.29) iff `u₁ u′` does. -/
theorem isAveragedGaugeConstraint_conj_mul_iff {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {U₀ : LevelField ι n L N K} (u₁ u' : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ) :
    IsAveragedGaugeConstraint F Ω U₀ (MulAut.conj u₁ u' * u₁) ↔
      IsAveragedGaugeConstraint F Ω U₀ (u₁ * u') := by
  rw [MulAut.conj_apply, inv_mul_cancel_right]

/-- **The bridge on the solution sets**: `MulAut.conj u₁` maps the gauge transformations `u′`
for which `u₁ u′` satisfies (1.29) (the order of (1.81)) onto those `u″` for which `u″ u₁` does
(the order of (1.78)). -/
theorem image_conj_setOf_isAveragedGaugeConstraint
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {U₀ : LevelField ι n L N K}
    (u₁ : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ) :
    MulAut.conj u₁ '' {u' | IsAveragedGaugeConstraint F Ω U₀ (u₁ * u')} =
      {u'' | IsAveragedGaugeConstraint F Ω U₀ (u'' * u₁)} := by
  ext u''
  constructor
  · rintro ⟨u', hu', rfl⟩
    exact (isAveragedGaugeConstraint_conj_mul_iff F u₁ u').2 hu'
  · intro hu''
    refine ⟨u₁⁻¹ * u'' * u₁, ?_, ?_⟩
    · change IsAveragedGaugeConstraint F Ω U₀ (u₁ * (u₁⁻¹ * u'' * u₁))
      rwa [mul_assoc u₁⁻¹, mul_inv_cancel_left]
    · rw [MulAut.conj_apply]
      group

/-- **The two orders coincide where the factors commute** (the abelian case; `u₁ = 1`). -/
theorem isAveragedGaugeConstraint_mul_comm_of_commute
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {U₀ : LevelField ι n L N K}
    {u₁ u' : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ} (h : Commute u' u₁) :
    IsAveragedGaugeConstraint F Ω U₀ (u' * u₁) ↔ IsAveragedGaugeConstraint F Ω U₀ (u₁ * u') := by
  rw [h.eq]

end Constraint

end LargeField

end LatticeGauge
