/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionAverage

/-!
# The gauge gradient of the average of gauge transformations

T. Bałaban, CMP 98 (1985), Proposition 9, (199) for `v₁ = 1`: the averaged gauge transformation
`ṽ = gaugeTransformAverage F L N V v` has, on a coarse link `c = (z, μ)` at the coarse background
`V̄(c) = E V(y, str)` (`str` the straight word of `L` steps along `μ` from the centre `y` of the
block of `z`; `E` contractive with `‖E - 1‖ ≤ ε_E`, at the double-contour average the
exponential of the averaged loops), the gauge gradient

  `‖ṽ(z)⁻¹ V̄(c) ṽ(z + e_μ) V̄(c)⁻¹ - 1‖ ≤ ((1 + g)^L - 1) + K₀ (δ² + s ε_H + (s + δ) ε_E)`,

`K₀ = 54 + 2 C₂` (`norm_gaugeTransformAverage_gradient_sub_one_le`), `C₂` the second-order
constant of the logarithm (`exists_norm_localLog_sub_sub_le`), where the background is contractive
both ways, on the links within `d L + L` of `y` the gauge gradient of `v` is at most `g` (both
forms, CMP 98
(177)) and `‖v - 1‖, ‖v⁻¹ - 1‖ ≤ s` at the sites within `d L + L` of `y`,
`δ ≥ (1 + g)^{d L + L} - 1`, and the background holonomies `V(str ++ Γ)⁻¹ V(Γ ++ str)`
comparing the two routes from `y` to `y + n + L e_μ` are within `ε_H` of `1`. The parameters `ε_H`
and `ε_E` are read off the background; this file does not bound them.
`exists_norm_gaugeTransformAverage_gradient_sub_one_le` gives both forms of the gauge gradient with
constants `ρ`, `K` depending on the algebra only, uniform in `L`, the volume and the background.

**The leading coefficient is `L`**, the length of the straight path: the contour terms of the
average cancel between the two ends (`norm_gaugeGradient_step_le`, CMP 98 (189)–(196)), so that up
to second order the coarse gradient is the relative transport along a straight path of `L` links
(`relTransport_append`, `relTransport_mul_inv_of_pathEnd_eq`). For gauge transformations this
holds in the supremum norm at every background: the averages read straight paths only, and there
is no curl term.

The proof is algebraic: the outer factors and the commutators with `E` and `v(y)`
(`norm_gaugeGradient_outer_le`), the cancellation of the contour terms
(`norm_gaugeGradient_step_le`, `norm_gaugeGradient_contour_le`), the commutator of the two routes
(`norm_routeCommutator_sub_one_le`), and the average over the block (`contourAverage`).
-/

@[expose] public section

open Complex Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### Second-order expansions -/

section Expansion

/-- `‖e^a - 1 - a‖ ≤ ‖a‖²` for `‖a‖ ≤ 1`. -/
theorem norm_exp_sub_one_sub_le_sq (a : A) (ha : ‖a‖ ≤ 1) : ‖exp a - 1 - a‖ ≤ ‖a‖ ^ 2 := by
  refine (NormedSpace.norm_exp_sub_one_sub_le a).trans ?_
  have h := Real.abs_exp_sub_one_sub_id_le (x := ‖a‖) (by rwa [abs_of_nonneg (norm_nonneg a)])
  exact (le_abs_self _).trans h

variable (A) in
/-- **The logarithm to second order**: for some `ρ > 0` and `C`, `exp (log a) = a` and
`‖log a - (a - 1)‖ ≤ C ‖a - 1‖²` for `‖a - 1‖ ≤ ρ`. -/
theorem exists_norm_localLog_sub_sub_le : ∃ ρ > 0, ∃ C ≥ 0, ∀ a : A, ‖a - 1‖ ≤ ρ →
    exp (localLog ℂ A a) = a ∧ ‖localLog ℂ A a - (a - 1)‖ ≤ C * ‖a - 1‖ ^ 2 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨ρ₁, hρ₁, han, hL⟩ := exists_ball_localLog A
  set f : A → A := fun h ↦ localLog ℂ A (1 + h) with hf
  have hfan : AnalyticOnNhd ℂ f (Metric.ball 0 ρ₁) := fun h hh ↦ by
    have h1 : 1 + h ∈ Metric.ball (1 : A) ρ₁ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact mem_ball_zero_iff.1 hh
    exact (han _ h1).comp (analyticAt_const.add analyticAt_id)
  have hfM : ∀ h ∈ Metric.ball (0 : A) ρ₁, ‖f h‖ ≤ 2 := fun h hh ↦ by
    have hh' : ‖(1 + h) - 1‖ < ρ₁ := by
      rw [add_sub_cancel_left]
      exact mem_ball_zero_iff.1 hh
    refine ((hL _ hh').2).trans ?_
    rw [add_sub_cancel_left]
    have : ‖h‖ ≤ ρ₁ := (mem_ball_zero_iff.1 hh).le
    calc 2 / ρ₁ * ‖h‖ ≤ 2 / ρ₁ * ρ₁ := by gcongr
      _ = 2 := by field_simp
  have hf0 : f 0 = 0 := by
    simp only [hf, add_zero]
    exact (localLog_spec ℂ A).2.1
  have hd : fderiv ℂ f 0 = ContinuousLinearMap.id ℂ A := by
    have h1 : HasFDerivAt (fun h : A ↦ 1 + h) (ContinuousLinearMap.id ℂ A) 0 :=
      (hasFDerivAt_id (0 : A)).const_add 1
    have h2 : HasFDerivAt (localLog ℂ A) (ContinuousLinearMap.id ℂ A) ((fun h : A ↦ 1 + h) 0) := by
      simpa using (localLog_spec ℂ A).2.2.1
    exact (h2.comp (0 : A) h1).fderiv
  refine ⟨ρ₁ / 4, by positivity, 16 / ρ₁ ^ 2, by positivity, fun a ha ↦ ⟨?_, ?_⟩⟩
  · exact (hL a (by linarith)).1
  · have h := norm_sub_sub_fderiv_zero_le hρ₁ hfan hfM (ρ := ‖a - 1‖) ha le_rfl
      (by rw [norm_zero]; exact norm_nonneg _) (x := a - 1) (y := 0)
    rw [hf0, sub_zero, sub_zero, hd, ContinuousLinearMap.id_apply] at h
    have e : f (a - 1) = localLog ℂ A a := by simp [hf]
    rw [e] at h
    calc _ ≤ 8 * 2 / ρ₁ ^ 2 * ‖a - 1‖ * ‖a - 1‖ := h
      _ = 16 / ρ₁ ^ 2 * ‖a - 1‖ ^ 2 := by ring

/-- **The inverse near `1`**: `‖G⁻¹ - 1‖ ≤ a + 2 a²` for `‖G - 1‖ ≤ a ≤ 1/2`. -/
theorem norm_units_inv_sub_one_le_of_le {G : Aˣ} {a : ℝ} (h : ‖(G : A) - 1‖ ≤ a) (ha : a ≤ 1 / 2) :
    ‖((G⁻¹ : Aˣ) : A) - 1‖ ≤ a + 2 * a ^ 2 := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans h
  set x := ‖((G⁻¹ : Aˣ) : A) - 1‖ with hx
  have hx0 : 0 ≤ x := norm_nonneg _
  have e : ((G⁻¹ : Aˣ) : A) - 1 = ((G⁻¹ : Aˣ) : A) * -((G : A) - 1) := by
    rw [mul_neg, mul_sub, Units.inv_mul, mul_one, neg_sub]
  have hGn : ‖((G⁻¹ : Aˣ) : A)‖ ≤ x + 1 := by
    have := norm_sub_norm_le ((G⁻¹ : Aˣ) : A) 1
    have h1 : ‖(1 : A)‖ ≤ 1 := norm_one_le_one
    linarith
  have h₁ : x ≤ (x + 1) * a := by
    calc x = ‖((G⁻¹ : Aˣ) : A) * -((G : A) - 1)‖ := by rw [hx, ← e]
      _ ≤ ‖((G⁻¹ : Aˣ) : A)‖ * ‖-((G : A) - 1)‖ := norm_mul_le _ _
      _ ≤ (x + 1) * a := by
          rw [norm_neg]
          exact mul_le_mul hGn h (norm_nonneg _) (by positivity)
  have h₂ : x * a ≤ x * (1 / 2) := mul_le_mul_of_nonneg_left ha hx0
  have h₃ : x ≤ 2 * a := by nlinarith
  have h₄ : x * a ≤ 2 * a * a := mul_le_mul_of_nonneg_right h₃ ha0
  nlinarith

end Expansion

/-! ### The algebra of one step -/

section Algebra

/-- **The cancellation of the contour terms**: if `P (T R' T⁻¹) = Λ R (S R_s S⁻¹)` with `S`, `T`
contractive both ways, then `(P - 1) + T ℓ' T⁻¹ - ℓ` is `R_s - 1` up to `Λ - 1` and second-order
terms, `ℓ`, `ℓ'` first-order logarithms of `R`, `R'`. -/
theorem norm_gaugeGradient_step_le {P R R' Rs Λ S T : Aˣ} {ℓ ℓ' : A} {δ δL εΛ C₂ : ℝ}
    (hid : P * (T * R' * T⁻¹) = Λ * R * (S * Rs * S⁻¹))
    (hS : ‖(S : A)‖ ≤ 1 ∧ ‖((S⁻¹ : Aˣ) : A)‖ ≤ 1) (hT : ‖(T : A)‖ ≤ 1 ∧ ‖((T⁻¹ : Aˣ) : A)‖ ≤ 1)
    (hP : ‖(P : A) - 1‖ ≤ δ) (hR : ‖(R : A) - 1‖ ≤ δ) (hR' : ‖(R' : A) - 1‖ ≤ δ)
    (hRs : ‖(Rs : A) - 1‖ ≤ δL) (hδL : δL ≤ δ) (hδ : δ ≤ 1 / 4) (hΛ : ‖(Λ : A) - 1‖ ≤ εΛ)
    (hℓ : ‖ℓ - ((R : A) - 1)‖ ≤ C₂ * δ ^ 2) (hℓ' : ‖ℓ' - ((R' : A) - 1)‖ ≤ C₂ * δ ^ 2)
    (hεΛ : 0 ≤ εΛ) :
    ‖((P : A) - 1) + (T : A) * ℓ' * ((T⁻¹ : Aˣ) : A) - ℓ‖ ≤
      δL + 2 * εΛ + (2 + 2 * C₂) * δ ^ 2 := by
  have key0 : (P : A) * ((T : A) * R' * ((T⁻¹ : Aˣ) : A)) =
      (Λ : A) * R * ((S : A) * Rs * ((S⁻¹ : Aˣ) : A)) := by
    have := congrArg Units.val hid
    simp only [Units.val_mul] at this
    exact this
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hR
  have hδL0 : 0 ≤ δL := (norm_nonneg _).trans hRs
  set a : A := (P : A)
  set b : A := (T : A) * R' * ((T⁻¹ : Aˣ) : A) with hb
  set r : A := (R : A)
  set c : A := (S : A) * Rs * ((S⁻¹ : Aˣ) : A) with hc
  set la : A := (Λ : A)
  set x : A := (T : A) * (ℓ' - ((R' : A) - 1)) * ((T⁻¹ : Aˣ) : A) with hx
  set y : A := ℓ - (r - 1) with hy
  have key : a * b = la * r * c := key0
  have hTl : (T : A) * ℓ' * ((T⁻¹ : Aˣ) : A) = (b - 1) + x := by
    rw [hx, hb, mul_sub, mul_sub, sub_mul, sub_mul, mul_one, Units.mul_inv]
    abel
  have hident : (a - 1) + (T : A) * ℓ' * ((T⁻¹ : Aˣ) : A) - ℓ =
      (la - 1) + (c - 1) + ((la - 1) * (r - 1) + (la * r - 1) * (c - 1)) - (a - 1) * (b - 1) +
        x - y := by
    rw [hTl]
    have e : (la - 1) + (c - 1) + ((la - 1) * (r - 1) + (la * r - 1) * (c - 1)) -
        (a - 1) * (b - 1) + x - y =
        ((a - 1) + ((b - 1) + x) - ℓ) + (la * r * c - a * b) := by
      rw [hy]
      noncomm_ring
    rw [e, key, sub_self, add_zero]
  rw [hident]
  -- the norms
  have hcn : ‖c - 1‖ ≤ δL := by
    have e : c - 1 = (S : A) * ((Rs : A) - 1) * ((S⁻¹ : Aˣ) : A) := by
      rw [hc, mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [e]
    calc _ ≤ ‖(S : A)‖ * ‖(Rs : A) - 1‖ * ‖((S⁻¹ : Aˣ) : A)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * δL * 1 :=
          mul_le_mul (mul_le_mul hS.1 hRs (norm_nonneg _) zero_le_one) hS.2 (norm_nonneg _)
            (mul_nonneg zero_le_one hδL0)
      _ = δL := by ring
  have hbn : ‖b - 1‖ ≤ δ := by
    have e : b - 1 = (T : A) * ((R' : A) - 1) * ((T⁻¹ : Aˣ) : A) := by
      rw [hb, mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [e]
    calc _ ≤ ‖(T : A)‖ * ‖(R' : A) - 1‖ * ‖((T⁻¹ : Aˣ) : A)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * δ * 1 :=
          mul_le_mul (mul_le_mul hT.1 hR' (norm_nonneg _) zero_le_one) hT.2 (norm_nonneg _)
            (mul_nonneg zero_le_one hδ0)
      _ = δ := by ring
  have hxn : ‖x‖ ≤ C₂ * δ ^ 2 := by
    calc ‖x‖ ≤ ‖(T : A)‖ * ‖ℓ' - ((R' : A) - 1)‖ * ‖((T⁻¹ : Aˣ) : A)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * (C₂ * δ ^ 2) * 1 :=
          mul_le_mul (mul_le_mul hT.1 hℓ' (norm_nonneg _) zero_le_one) hT.2 (norm_nonneg _)
            (mul_nonneg zero_le_one ((norm_nonneg _).trans hℓ'))
      _ = C₂ * δ ^ 2 := by ring
  have hlr : ‖la * r - 1‖ ≤ εΛ + δ + εΛ * δ := by
    have h := norm_mul_sub_one_le la r
    nlinarith [norm_nonneg (la - 1), norm_nonneg (r - 1)]
  have hq₃ : ‖(la - 1) * (r - 1) + (la * r - 1) * (c - 1)‖ ≤ εΛ * δ + (εΛ + δ + εΛ * δ) * δL :=
    (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul hΛ hR (norm_nonneg _) hεΛ)) ((norm_mul_le _ _).trans
        (mul_le_mul hlr hcn (norm_nonneg _) (by positivity))))
  have hab : ‖(a - 1) * (b - 1)‖ ≤ δ * δ :=
    (norm_mul_le _ _).trans (mul_le_mul hP hbn (norm_nonneg _) hδ0)
  calc ‖(la - 1) + (c - 1) + ((la - 1) * (r - 1) + (la * r - 1) * (c - 1)) -
        (a - 1) * (b - 1) + x - y‖
      ≤ ‖la - 1‖ + ‖c - 1‖ + ‖(la - 1) * (r - 1) + (la * r - 1) * (c - 1)‖ +
          ‖(a - 1) * (b - 1)‖ + ‖x‖ + ‖y‖ := by
        refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
        exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ εΛ + δL + (εΛ * δ + (εΛ + δ + εΛ * δ) * δL) + δ * δ + C₂ * δ ^ 2 + C₂ * δ ^ 2 := by
        gcongr
    _ ≤ δL + 2 * εΛ + (2 + 2 * C₂) * δ ^ 2 := by
        have h1 : εΛ * δ ≤ εΛ / 4 := by nlinarith
        have h2 : (εΛ + δ + εΛ * δ) * δL ≤ εΛ / 4 + δ ^ 2 + εΛ / 16 := by
          have := mul_le_mul_of_nonneg_left hδL (by positivity : (0 : ℝ) ≤ εΛ + δ + εΛ * δ)
          nlinarith
        nlinarith

/-- `‖u x u⁻¹‖ ≤ ‖x‖` for `u` contractive both ways. -/
theorem norm_units_conj_le {u : Aˣ} (hu : ‖(u : A)‖ ≤ 1 ∧ ‖((u⁻¹ : Aˣ) : A)‖ ≤ 1) (x : A) :
    ‖(u : A) * x * ((u⁻¹ : Aˣ) : A)‖ ≤ ‖x‖ :=
  calc _ ≤ ‖(u : A)‖ * ‖x‖ * ‖((u⁻¹ : Aˣ) : A)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖x‖ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hu.1 (norm_nonneg _)) hu.2 (norm_nonneg _)
          (mul_nonneg zero_le_one (norm_nonneg _))
    _ = ‖x‖ := by ring

/-- `‖x y - y x‖ ≤ 2 ‖x - 1‖ ‖y - 1‖`. -/
theorem norm_commutator_le (x y : A) : ‖x * y - y * x‖ ≤ 2 * (‖x - 1‖ * ‖y - 1‖) := by
  have e : x * y - y * x = (x - 1) * (y - 1) - (y - 1) * (x - 1) := by noncomm_ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h₁ := norm_mul_le (x - 1) (y - 1)
  have h₂ := norm_mul_le (y - 1) (x - 1)
  linarith

/-- **Three factors near `1`**: `x D Z - 1` is `(x - 1) + (D - 1) + (Z - 1)` up to the products. -/
theorem norm_mul_mul_sub_one_sub_le (x D Z : A) {a b c : ℝ} (ha : ‖x - 1‖ ≤ a)
    (hb : ‖D - 1‖ ≤ b) (hc : ‖Z - 1‖ ≤ c) :
    ‖x * D * Z - 1 - ((x - 1) + (D - 1) + (Z - 1))‖ ≤ a * b + a * c + b * c + a * b * c := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have e : x * D * Z - 1 - ((x - 1) + (D - 1) + (Z - 1)) =
      (x - 1) * (D - 1) + (x - 1) * (Z - 1) + (D - 1) * (Z - 1) + (x - 1) * (D - 1) * (Z - 1) := by
    noncomm_ring
  rw [e]
  have h₁ : ‖(x - 1) * (D - 1)‖ ≤ a * b := (norm_mul_le _ _).trans (mul_le_mul ha hb
    (norm_nonneg _) ha0)
  have h₂ : ‖(x - 1) * (Z - 1)‖ ≤ a * c := (norm_mul_le _ _).trans (mul_le_mul ha hc
    (norm_nonneg _) ha0)
  have h₃ : ‖(D - 1) * (Z - 1)‖ ≤ b * c := (norm_mul_le _ _).trans (mul_le_mul hb hc
    (norm_nonneg _) hb0)
  have h₄ : ‖(x - 1) * (D - 1) * (Z - 1)‖ ≤ a * b * c := (norm_mul_le _ _).trans (mul_le_mul h₁ hc
    (norm_nonneg _) (mul_nonneg ha0 hb0))
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)

/-- **The commutator of `E` with `v`**: `‖v⁻¹ E v E⁻¹ - 1‖ ≤ 2 (1 + s) s ε`. -/
theorem norm_units_commutator_sub_one_le {v E : Aˣ} {s ε : ℝ} (hE : ‖((E⁻¹ : Aˣ) : A)‖ ≤ 1)
    (hEε : ‖(E : A) - 1‖ ≤ ε) (hv : ‖((v⁻¹ : Aˣ) : A) - 1‖ ≤ s) (hv' : ‖(v : A) - 1‖ ≤ s) :
    ‖((v⁻¹ : Aˣ) : A) * E * v * ((E⁻¹ : Aˣ) : A) - 1‖ ≤ 2 * (1 + s) * s * ε := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hv
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hEε
  have e : ((v⁻¹ : Aˣ) : A) * E * v * ((E⁻¹ : Aˣ) : A) - 1 =
      ((v⁻¹ : Aˣ) : A) * ((E : A) * v - v * E) * ((E⁻¹ : Aˣ) : A) := by
    have h : ((v⁻¹ : Aˣ) : A) * ((E : A) * v - v * E) * ((E⁻¹ : Aˣ) : A) =
        ((v⁻¹ : Aˣ) : A) * E * v * ((E⁻¹ : Aˣ) : A) -
          ((v⁻¹ : Aˣ) : A) * v * ((E : A) * ((E⁻¹ : Aˣ) : A)) := by
      noncomm_ring
    rw [h, Units.inv_mul, Units.mul_inv, one_mul]
  rw [e]
  have hwn : ‖((v⁻¹ : Aˣ) : A)‖ ≤ 1 + s := by
    have := norm_sub_norm_le ((v⁻¹ : Aˣ) : A) 1
    have h1 : ‖(1 : A)‖ ≤ 1 := norm_one_le_one
    linarith
  calc _ ≤ ‖((v⁻¹ : Aˣ) : A)‖ * ‖(E : A) * v - v * E‖ * ‖((E⁻¹ : Aˣ) : A)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 + s) * (2 * (ε * s)) * 1 := by
        refine mul_le_mul (mul_le_mul hwn ((norm_commutator_le _ _).trans ?_) (norm_nonneg _)
          (by positivity)) hE (norm_nonneg _) (by positivity)
        gcongr
    _ = 2 * (1 + s) * s * ε := by ring

/-- **Conjugation by `E` near `1`**: `‖E Y E⁻¹ - Y‖ ≤ 2 ε ‖Y - 1‖`. -/
theorem norm_units_conj_sub_le {E : Aˣ} {ε : ℝ} (hE : ‖((E⁻¹ : Aˣ) : A)‖ ≤ 1)
    (hEε : ‖(E : A) - 1‖ ≤ ε) (Y : A) :
    ‖(E : A) * Y * ((E⁻¹ : Aˣ) : A) - Y‖ ≤ 2 * ε * ‖Y - 1‖ := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hEε
  have e : (E : A) * Y * ((E⁻¹ : Aˣ) : A) - Y = ((E : A) * Y - Y * E) * ((E⁻¹ : Aˣ) : A) := by
    rw [sub_mul, mul_assoc Y, Units.mul_inv, mul_one]
  rw [e]
  calc _ ≤ ‖(E : A) * Y - Y * E‖ * ‖((E⁻¹ : Aˣ) : A)‖ := norm_mul_le _ _
    _ ≤ (2 * (ε * ‖Y - 1‖)) * 1 := by
        refine mul_le_mul ((norm_commutator_le _ _).trans ?_) hE (norm_nonneg _) (by positivity)
        gcongr
    _ = 2 * ε * ‖Y - 1‖ := by ring

/-- **The transported exponential**: for `Y = P (T e^{m'} T⁻¹)`,
`‖Y - 1 - (P - 1) - T m' T⁻¹‖ ≤ μ² + 2 δ μ` and `‖Y - 1‖ ≤ 2 (δ + μ)`. -/
theorem norm_mul_conj_exp_sub_le {T : Aˣ} {P m' : A} {μ δ : ℝ}
    (hT : ‖(T : A)‖ ≤ 1 ∧ ‖((T⁻¹ : Aˣ) : A)‖ ≤ 1) (hm' : ‖m'‖ ≤ μ) (hP : ‖P - 1‖ ≤ δ)
    (hμ : μ ≤ 1 / 8) :
    ‖P * ((T : A) * exp m' * ((T⁻¹ : Aˣ) : A)) - 1 - (P - 1) - T * m' * ((T⁻¹ : Aˣ) : A)‖ ≤
        μ ^ 2 + 2 * δ * μ ∧
      ‖P * ((T : A) * exp m' * ((T⁻¹ : Aˣ) : A)) - 1‖ ≤ 2 * (δ + μ) := by
  have hμ0 : 0 ≤ μ := (norm_nonneg _).trans hm'
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hP
  set ti : A := ((T⁻¹ : Aˣ) : A)
  have hTt : (T : A) * ti = 1 := Units.mul_inv T
  have hsq : ‖m'‖ ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm' 2
  have h2 := norm_exp_sub_one_sub_le_sq m' (by linarith)
  have ht : ‖(T : A) * exp m' * ti - 1‖ ≤ 2 * μ := by
    have e : (T : A) * exp m' * ti - 1 = (T : A) * (exp m' - 1) * ti := by
      rw [mul_sub, sub_mul, mul_one, hTt]
    rw [e]
    refine (norm_units_conj_le hT _).trans ?_
    have e' : exp m' - 1 = (exp m' - 1 - m') + m' := by abel
    rw [e']
    refine (norm_add_le _ _).trans ?_
    nlinarith
  have hPt : ‖(P - 1) * ((T : A) * exp m' * ti - 1)‖ ≤ δ * (2 * μ) :=
    (norm_mul_le _ _).trans (mul_le_mul hP ht (norm_nonneg _) hδ0)
  constructor
  · have e : P * ((T : A) * exp m' * ti) - 1 - (P - 1) - T * m' * ti =
        (T : A) * (exp m' - 1 - m') * ti + (P - 1) * ((T : A) * exp m' * ti - 1) +
          ((T : A) * ti - 1) := by
      noncomm_ring
    rw [e, hTt, sub_self, add_zero]
    refine (norm_add_le _ _).trans ?_
    have h₁ := (norm_units_conj_le hT (exp m' - 1 - m')).trans (h2.trans hsq)
    linarith
  · have e : P * ((T : A) * exp m' * ti) - 1 = (P - 1) + ((T : A) * exp m' * ti - 1) +
        (P - 1) * ((T : A) * exp m' * ti - 1) := by
      noncomm_ring
    rw [e]
    have h₁ := norm_add_le (P - 1) ((T : A) * exp m' * ti - 1)
    refine (norm_add_le _ _).trans ?_
    nlinarith

/-- The arithmetic of `norm_gaugeGradient_outer_le`. -/
theorem gaugeGradient_outer_arith {μ δ s ε : ℝ} (hμ0 : 0 ≤ μ) (hs0 : 0 ≤ s)
    (hε0 : 0 ≤ ε) (hμ : μ ≤ 1 / 8) (hδ : δ ≤ 1 / 8) :
    2 * μ * (4 * s * ε) + 2 * μ * (3 * (δ + μ)) + 4 * s * ε * (3 * (δ + μ)) +
        2 * μ * (4 * s * ε) * (3 * (δ + μ)) + μ ^ 2 + 4 * s * ε + 4 * (δ + μ) * ε +
          (μ ^ 2 + 2 * δ * μ) ≤
      12 * μ ^ 2 + 4 * δ ^ 2 + 9 * s * ε + 4 * (δ + μ) * ε := by
  have hS : 0 ≤ s * ε := mul_nonneg hs0 hε0
  have h₁ : μ * (s * ε) ≤ 1 / 8 * (s * ε) := mul_le_mul_of_nonneg_right hμ hS
  have h₂ : (δ + μ) * (s * ε) ≤ 1 / 4 * (s * ε) := mul_le_mul_of_nonneg_right (by linarith) hS
  have h₃ : μ * (δ + μ) * (s * ε) ≤ 1 / 32 * (s * ε) := by
    have : μ * (δ + μ) ≤ 1 / 32 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hS
  nlinarith [sq_nonneg (μ - δ)]

/-- **The outer factors**: for `G = e^{-m} v₀⁻¹ E T v₁ e^{m'} T⁻¹ E⁻¹` and
`P = v₀⁻¹ T v₁ T⁻¹`, `G - 1` is `-m + (P - 1) + T m' T⁻¹` up to second order in `m`, `m'`, `P - 1`
and the commutators of `E` with `v₀` and with `P T e^{m'} T⁻¹`. -/
theorem norm_gaugeGradient_outer_le {v₀ v₁ E T : Aˣ} {m m' : A} {μ δ s ε : ℝ}
    (hE : ‖((E⁻¹ : Aˣ) : A)‖ ≤ 1) (hEε : ‖(E : A) - 1‖ ≤ ε)
    (hT : ‖(T : A)‖ ≤ 1 ∧ ‖((T⁻¹ : Aˣ) : A)‖ ≤ 1)
    (hv : ‖((v₀⁻¹ : Aˣ) : A) - 1‖ ≤ s) (hv' : ‖(v₀ : A) - 1‖ ≤ s)
    (hm : ‖m‖ ≤ μ) (hm' : ‖m'‖ ≤ μ) (hP : ‖((v₀⁻¹ * T * v₁ * T⁻¹ : Aˣ) : A) - 1‖ ≤ δ)
    (hμ : μ ≤ 1 / 8) (hδ : δ ≤ 1 / 8) (hs : s ≤ 1) (hε : ε ≤ 1 / 4) :
    ‖exp (-m) * ((v₀⁻¹ : Aˣ) : A) * E * T * v₁ * exp m' * ((T⁻¹ : Aˣ) : A) *
        ((E⁻¹ : Aˣ) : A) - 1 -
      (-m + (((v₀⁻¹ * T * v₁ * T⁻¹ : Aˣ) : A) - 1) + T * m' * ((T⁻¹ : Aˣ) : A))‖ ≤
      12 * μ ^ 2 + 4 * δ ^ 2 + 9 * s * ε + 4 * (δ + μ) * ε := by
  have hμ0 : 0 ≤ μ := (norm_nonneg _).trans hm
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hP
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hv
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hEε
  have hfac : exp (-m) * ((v₀⁻¹ : Aˣ) : A) * E * T * v₁ * exp m' * ((T⁻¹ : Aˣ) : A) *
      ((E⁻¹ : Aˣ) : A) = exp (-m) * (((v₀⁻¹ : Aˣ) : A) * E * v₀ * ((E⁻¹ : Aˣ) : A)) *
        ((E : A) * (((v₀⁻¹ * T * v₁ * T⁻¹ : Aˣ) : A) * ((T : A) * exp m' * ((T⁻¹ : Aˣ) : A))) *
          ((E⁻¹ : Aˣ) : A)) := by
    simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left]
  rw [hfac]
  set P : A := ((v₀⁻¹ * T * v₁ * T⁻¹ : Aˣ) : A)
  set x : A := exp (-m)
  set D : A := ((v₀⁻¹ : Aˣ) : A) * E * v₀ * ((E⁻¹ : Aˣ) : A)
  set Y : A := P * ((T : A) * exp m' * ((T⁻¹ : Aˣ) : A)) with hY
  set Zc : A := (E : A) * Y * ((E⁻¹ : Aˣ) : A)
  obtain ⟨hY1, hYn⟩ := norm_mul_conj_exp_sub_le hT hm' hP hμ
  rw [← hY] at hY1 hYn
  have hx1 : ‖x - 1 + m‖ ≤ μ ^ 2 := by
    have h := norm_exp_sub_one_sub_le_sq (-m) (by rw [norm_neg]; linarith)
    rw [norm_neg, sub_neg_eq_add] at h
    exact h.trans (pow_le_pow_left₀ (norm_nonneg _) hm 2)
  have hx : ‖x - 1‖ ≤ 2 * μ := by
    have e : x - 1 = (x - 1 + m) - m := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    nlinarith
  have hDn : ‖D - 1‖ ≤ 4 * s * ε :=
    (norm_units_commutator_sub_one_le hE hEε hv hv').trans (by nlinarith [mul_nonneg hs0 hε0])
  have hZY : ‖Zc - Y‖ ≤ 4 * (δ + μ) * ε :=
    (norm_units_conj_sub_le hE hEε Y).trans (by nlinarith)
  have hZn : ‖Zc - 1‖ ≤ 3 * (δ + μ) := by
    have e : Zc - 1 = (Zc - Y) + (Y - 1) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    nlinarith
  have hid : x * D * Zc - 1 - (-m + (P - 1) + T * m' * ((T⁻¹ : Aˣ) : A)) =
      (x * D * Zc - 1 - ((x - 1) + (D - 1) + (Zc - 1))) + (x - 1 + m) + (D - 1) + (Zc - Y) +
        (Y - 1 - (P - 1) - T * m' * ((T⁻¹ : Aˣ) : A)) := by
    noncomm_ring
  rw [hid]
  have h₀ := norm_mul_mul_sub_one_sub_le x D Zc hx hDn hZn
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₀ hx1)) hDn)) hZY)) hY1).trans ?_
  exact gaugeGradient_outer_arith hμ0 hs0 hε0 hμ hδ

end Algebra

/-! ### The commutator of two routes -/

section Routes

/-- **The commutator of two routes**: `‖w⁻¹ V₁ (u H u⁻¹ H⁻¹) V₁⁻¹ w - 1‖ ≤ 16 s ε` for `V₁`, `H⁻¹`
contractive, `w`, `u` within `s ≤ 1` of `1` both ways and `‖H - 1‖ ≤ ε`. -/
theorem norm_routeCommutator_sub_one_le {w V₁ u H : Aˣ} {s ε : ℝ}
    (hV₁ : ‖(V₁ : A)‖ ≤ 1 ∧ ‖((V₁⁻¹ : Aˣ) : A)‖ ≤ 1) (hH : ‖((H⁻¹ : Aˣ) : A)‖ ≤ 1)
    (hHε : ‖(H : A) - 1‖ ≤ ε) (hw : ‖(w : A) - 1‖ ≤ s ∧ ‖((w⁻¹ : Aˣ) : A) - 1‖ ≤ s)
    (hu : ‖(u : A) - 1‖ ≤ s ∧ ‖((u⁻¹ : Aˣ) : A) - 1‖ ≤ s) (hs : s ≤ 1) :
    ‖((w⁻¹ * V₁ * (u * H * u⁻¹ * H⁻¹) * V₁⁻¹ * w : Aˣ) : A) - 1‖ ≤ 16 * s * ε := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hw.1
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hHε
  have hnorm {a : Aˣ} (h : ‖((a : Aˣ) : A) - 1‖ ≤ s) : ‖((a : Aˣ) : A)‖ ≤ 1 + s := by
    have := norm_sub_norm_le ((a : Aˣ) : A) 1
    have h1 : ‖(1 : A)‖ ≤ 1 := norm_one_le_one
    linarith
  -- the commutator of `u` and `H`
  have hK : ‖((u * H * u⁻¹ * H⁻¹ : Aˣ) : A) - 1‖ ≤ 2 * (1 + s) * s * ε := by
    have e : ((u * H * u⁻¹ * H⁻¹ : Aˣ) : A) - 1 =
        ((u : A) * H - H * u) * ((u⁻¹ : Aˣ) : A) * ((H⁻¹ : Aˣ) : A) := by
      have h : ((u : A) * H - H * u) * ((u⁻¹ : Aˣ) : A) * ((H⁻¹ : Aˣ) : A) =
          (u : A) * H * ((u⁻¹ : Aˣ) : A) * ((H⁻¹ : Aˣ) : A) -
            H * ((u : A) * ((u⁻¹ : Aˣ) : A)) * ((H⁻¹ : Aˣ) : A) := by
        noncomm_ring
      rw [h, Units.mul_inv, mul_one, Units.mul_inv]
      simp only [Units.val_mul]
    rw [e]
    calc _ ≤ ‖(u : A) * H - H * u‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖((H⁻¹ : Aˣ) : A)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (2 * (s * ε)) * (1 + s) * 1 := by
          refine mul_le_mul (mul_le_mul ((norm_commutator_le _ _).trans ?_) (hnorm hu.2)
            (norm_nonneg _) (by positivity)) hH (norm_nonneg _) (by positivity)
          gcongr
          exact hu.1
      _ = 2 * (1 + s) * s * ε := by ring
  set K : Aˣ := u * H * u⁻¹ * H⁻¹
  have e : ((w⁻¹ * V₁ * K * V₁⁻¹ * w : Aˣ) : A) - 1 =
      ((w⁻¹ : Aˣ) : A) * ((V₁ : A) * ((K : A) - 1) * ((V₁⁻¹ : Aˣ) : A)) * w := by
    have h : ((w⁻¹ : Aˣ) : A) * ((V₁ : A) * ((K : A) - 1) * ((V₁⁻¹ : Aˣ) : A)) * w =
        ((w⁻¹ * V₁ * K * V₁⁻¹ * w : Aˣ) : A) -
          ((w⁻¹ : Aˣ) : A) * ((V₁ : A) * ((V₁⁻¹ : Aˣ) : A)) * w := by
      simp only [Units.val_mul]
      noncomm_ring
    rw [h, Units.mul_inv, mul_one, Units.inv_mul]
  rw [e]
  calc _ ≤ ‖((w⁻¹ : Aˣ) : A)‖ * ‖(V₁ : A) * ((K : A) - 1) * ((V₁⁻¹ : Aˣ) : A)‖ * ‖(w : A)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 + s) * (2 * (1 + s) * s * ε) * (1 + s) :=
        mul_le_mul (mul_le_mul (hnorm hw.2) ((norm_units_conj_le hV₁ _).trans hK)
          (norm_nonneg _) (by positivity)) (hnorm hw.1) (norm_nonneg _) (by positivity)
    _ ≤ 16 * s * ε := by
        have h1 : (1 + s) ^ 3 ≤ 8 := by
          have : (1 + s) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
          linarith
        have h2 : (1 + s) * (2 * (1 + s) * s * ε) * (1 + s) = 2 * (1 + s) ^ 3 * (s * ε) := by
          ring
        rw [h2]
        nlinarith [mul_nonneg hs0 hε0]

end Routes

/-! ### The gauge gradient of the average -/

section Gradient

variable [Fintype ι] [LinearOrder ι] {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **The relative transport near the centre**: if the gauge gradient of `v` is at most `g` on the
links within `R` of `y`, then along a word `w` from `x` with `d(x, y) + |w| ≤ R`,
`‖R(x, w) - 1‖ ≤ (1 + g)^{|w|} - 1`. -/
theorem norm_relTransport_sub_one_le_of_torusDist {V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ}
    {v : (ι → ZMod (L * N)) → Aˣ} {y : ι → ZMod (L * N)} {g R : ℝ} (hg : 0 ≤ g)
    (hV : ∀ l, ‖((V l : Aˣ) : A)‖ ≤ 1 ∧ ‖(((V l)⁻¹ : Aˣ) : A)‖ ≤ 1)
    (hW : ∀ l : LatticeLink (ι → ZMod (L * N)) ι, torusDist l.site y ≤ R →
      ‖(((v l.site)⁻¹ * V l * v (l.target (Pi.single · 1)) * (V l)⁻¹ : Aˣ) : A) - 1‖ ≤ g ∧
      ‖((V l * (v (l.target (Pi.single · 1)))⁻¹ * (V l)⁻¹ * v l.site : Aˣ) : A) - 1‖ ≤ g)
    (x : ι → ZMod (L * N)) (w : List (ι × Bool)) (hx : torusDist x y + w.length ≤ R) :
    ‖((relTransport (Pi.single · 1) V v x w : Aˣ) : A) - 1‖ ≤ (1 + g) ^ w.length - 1 :=
  norm_relTransport_sub_one_le hV hg v x w fun l hl ↦ hW l <| by
    have := torusDist_triangle l.site x y
    have := torusDist_le_of_mem_pathLinks hl
    linarith

/-- `‖log a‖ ≤ 2 δ` from the second-order bound, for `‖a - 1‖ ≤ δ`, `C₂ δ ≤ 1`. -/
theorem norm_localLog_le_two_mul {ρ C₂ δ : ℝ}
    (hlog : ∀ a : A, ‖a - 1‖ ≤ ρ → ‖localLog ℂ A a - (a - 1)‖ ≤ C₂ * ‖a - 1‖ ^ 2)
    (hC₂ : 0 ≤ C₂) {a : A} (ha : ‖a - 1‖ ≤ δ) (hρ : δ ≤ ρ) (hC : C₂ * δ ≤ 1) :
    ‖localLog ℂ A a‖ ≤ 2 * δ := by
  have h := hlog a (ha.trans hρ)
  have hsq : ‖a - 1‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have e : localLog ℂ A a = (localLog ℂ A a - (a - 1)) + (a - 1) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans ha
  have : C₂ * ‖a - 1‖ ^ 2 ≤ C₂ * δ ^ 2 := mul_le_mul_of_nonneg_left hsq hC₂
  nlinarith

/-- **One contour of the coarse gauge gradient** (`norm_gaugeGradient_step_le` at the relative
transports): for `Γ ∈ F_n`, `str` the straight word of `L` steps along `μ` from `y`,
`T = V(y, str)` and `P = R(y, str)`,

  `‖(P - 1) + T log R(y + L e_μ, Γ) T⁻¹ - log R(y, Γ)‖ ≤
    ((1 + g)^L - 1) + 32 s ε_H + (2 + 2 C₂) δ²`. -/
theorem norm_gaugeGradient_contour_le {ρ C₂ : ℝ}
    (hlog : ∀ a : A, ‖a - 1‖ ≤ ρ → ‖localLog ℂ A a - (a - 1)‖ ≤ C₂ * ‖a - 1‖ ^ 2) (hC₂ : 0 ≤ C₂)
    (V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (v : (ι → ZMod (L * N)) → Aˣ)
    (y : ι → ZMod (L * N)) (μ : ι) {n : ι → ℤ} (hn : n ∈ blockOffsets L)
    {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n) {g s εH δ : ℝ} (hg : 0 ≤ g)
    (hV : ∀ l, ‖((V l : Aˣ) : A)‖ ≤ 1 ∧ ‖(((V l)⁻¹ : Aˣ) : A)‖ ≤ 1)
    (hW : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusDist l.site y ≤ Fintype.card ι * L + L →
      ‖(((v l.site)⁻¹ * V l * v (l.target (Pi.single · 1)) * (V l)⁻¹ : Aˣ) : A) - 1‖ ≤ g ∧
      ‖((V l * (v (l.target (Pi.single · 1)))⁻¹ * (V l)⁻¹ * v l.site : Aˣ) : A) - 1‖ ≤ g)
    (hv : ∀ x, torusDist x y ≤ Fintype.card ι * L + L →
      ‖((v x : Aˣ) : A) - 1‖ ≤ s ∧ ‖(((v x)⁻¹ : Aˣ) : A) - 1‖ ≤ s)
    (hH : ‖(((pathHolonomy (Pi.single · 1) V y (List.replicate L (μ, true) ++ Γ))⁻¹ *
          pathHolonomy (Pi.single · 1) V y (Γ ++ List.replicate L (μ, true)) : Aˣ) : A) - 1‖ ≤
        εH)
    (hδ : (1 + g) ^ (Fintype.card ι * L + L) - 1 ≤ δ) (hρ : δ ≤ ρ) (hδ' : δ ≤ 1 / 4)
    (hs : s ≤ 1) :
    ‖(((relTransport (Pi.single · 1) V v y (List.replicate L (μ, true)) : Aˣ) : A) - 1) +
        ((pathHolonomy (Pi.single · 1) V y (List.replicate L (μ, true)) : Aˣ) : A) *
          localLog ℂ A ((relTransport (Pi.single · 1) V v
            (pathEnd (Pi.single · 1) y (List.replicate L (μ, true))) Γ : Aˣ) : A) *
          (((pathHolonomy (Pi.single · 1) V y (List.replicate L (μ, true)))⁻¹ : Aˣ) : A) -
        localLog ℂ A ((relTransport (Pi.single · 1) V v y Γ : Aˣ) : A)‖ ≤
      ((1 + g) ^ L - 1) + 32 * s * εH + (2 + 2 * C₂) * δ ^ 2 := by
  set str := List.replicate L (μ, true) with hstr
  have hεH0 : 0 ≤ εH := (norm_nonneg _).trans hH
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hv y (by rw [torusDist_self]; positivity)).1
  have hlen : (Γ.length : ℝ) ≤ Fintype.card ι * L := by
    exact_mod_cast length_le_of_mem_contourFamily hn hΓ
  have hslen : (str.length : ℝ) = L := by simp [hstr]
  have hpow {k : ℕ} (hk : (k : ℝ) ≤ Fintype.card ι * L + L) : (1 + g) ^ k - 1 ≤ δ := by
    refine le_trans ?_ hδ
    gcongr
    · linarith
    · exact_mod_cast hk
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hdL : (0 : ℝ) ≤ Fintype.card ι * L := mul_nonneg hd0 hL0
  have hR (x : ι → ZMod (L * N)) (w : List (ι × Bool))
      (hx : torusDist x y + w.length ≤ Fintype.card ι * L + L) :=
    norm_relTransport_sub_one_le_of_torusDist hg hV hW x w hx
  have hy0 : torusDist y y = 0 := torusDist_self y
  have hend : torusDist (pathEnd (Pi.single · 1) y str) y ≤ L := by
    rw [← hslen]; exact torusDist_pathEnd_le y str
  have hendΓ : torusDist (pathEnd (Pi.single · 1) y Γ) y ≤ Fintype.card ι * L :=
    (torusDist_pathEnd_le y Γ).trans hlen
  -- the four relative transports
  have hP : ‖((relTransport (Pi.single · 1) V v y str : Aˣ) : A) - 1‖ ≤ (1 + g) ^ L - 1 := by
    have h := hR y str (by rw [hy0, hslen]; linarith)
    simpa [hstr] using h
  have hδL : (1 + g) ^ L - 1 ≤ δ := hpow (by linarith)
  have hR₀ : ‖((relTransport (Pi.single · 1) V v y Γ : Aˣ) : A) - 1‖ ≤ δ :=
    (hR y Γ (by rw [hy0]; linarith)).trans (hpow (by linarith))
  have hR₁ : ‖((relTransport (Pi.single · 1) V v (pathEnd (Pi.single · 1) y str) Γ : Aˣ) : A) -
      1‖ ≤ δ :=
    (hR _ Γ (by linarith)).trans (hpow (by linarith))
  have hRs : ‖((relTransport (Pi.single · 1) V v (pathEnd (Pi.single · 1) y Γ) str : Aˣ) : A) -
      1‖ ≤ (1 + g) ^ L - 1 := by
    have h := hR (pathEnd (Pi.single · 1) y Γ) str (by rw [hslen]; linarith)
    simpa [hstr] using h
  -- the two routes
  have hendeq : pathEnd (Pi.single · 1) y (str ++ Γ) = pathEnd (Pi.single · 1) y (Γ ++ str) := by
    rw [pathEnd_append, pathEnd_append, hstr, pathEnd_replicate, pathEnd_replicate,
      pathEnd_of_mem_contourFamily hΓ, pathEnd_of_mem_contourFamily hΓ]
    abel
  set Λ := relTransport (Pi.single · 1) V v y (str ++ Γ) *
    (relTransport (Pi.single · 1) V v y (Γ ++ str))⁻¹ with hΛdef
  have hΛ : ‖((Λ : Aˣ) : A) - 1‖ ≤ 16 * s * εH := by
    rw [hΛdef, relTransport_mul_inv_of_pathEnd_eq V v y hendeq]
    refine norm_routeCommutator_sub_one_le (norm_pathHolonomy_units_le le_rfl hV y _ |>.imp
      (fun h ↦ h.trans_eq (one_pow _)) (fun h ↦ h.trans_eq (one_pow _))) ?_ hH (hv y ?_)
      (hv _ ?_) hs
    · have h := (norm_pathHolonomy_units_le (e := (Pi.single · 1)) le_rfl hV y (Γ ++ str)).2
      have h' := (norm_pathHolonomy_units_le (e := (Pi.single · 1)) le_rfl hV y (str ++ Γ)).1
      rw [mul_inv_rev, inv_inv, Units.val_mul]
      refine (norm_mul_le _ _).trans ?_
      rw [one_pow] at h h'
      nlinarith [norm_nonneg ((((pathHolonomy (Pi.single · 1) V y (Γ ++ str))⁻¹ : Aˣ) : A)),
        norm_nonneg (((pathHolonomy (Pi.single · 1) V y (str ++ Γ) : Aˣ) : A))]
    · rw [hy0]; positivity
    · refine (torusDist_pathEnd_le y _).trans ?_
      rw [List.length_append, Nat.cast_add, hslen]
      linarith
  have hid : relTransport (Pi.single · 1) V v y str *
      (pathHolonomy (Pi.single · 1) V y str *
        relTransport (Pi.single · 1) V v (pathEnd (Pi.single · 1) y str) Γ *
        (pathHolonomy (Pi.single · 1) V y str)⁻¹) =
      Λ * relTransport (Pi.single · 1) V v y Γ *
        (pathHolonomy (Pi.single · 1) V y Γ *
          relTransport (Pi.single · 1) V v (pathEnd (Pi.single · 1) y Γ) str *
          (pathHolonomy (Pi.single · 1) V y Γ)⁻¹) := by
    have h₁ := relTransport_append (e := (Pi.single · 1)) V v y str Γ
    have h₂ := relTransport_append (e := (Pi.single · 1)) V v y Γ str
    rw [hΛdef, h₂, ← mul_assoc, ← mul_assoc, ← h₁]
    group
  have hsq {a : A} (ha : ‖a - 1‖ ≤ δ) : ‖localLog ℂ A a - (a - 1)‖ ≤ C₂ * δ ^ 2 := by
    exact (hlog a (ha.trans hρ)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ha 2) hC₂)
  have h := norm_gaugeGradient_step_le hid
    (norm_pathHolonomy_units_le le_rfl hV y Γ |>.imp
      (fun h ↦ h.trans_eq (one_pow _)) (fun h ↦ h.trans_eq (one_pow _)))
    (norm_pathHolonomy_units_le le_rfl hV y str |>.imp
      (fun h ↦ h.trans_eq (one_pow _)) (fun h ↦ h.trans_eq (one_pow _)))
    (hP.trans hδL) hR₀ hR₁ hRs hδL hδ' hΛ (hsq hR₀) (hsq hR₁) (by positivity)
  refine h.trans (le_of_eq ?_)
  ring

/-- **One step of the averages of gauge transformations, the gauge gradient** (CMP 98 (199) for
`v₁ = 1`): see the module documentation; here with the second-order constant `C₂` of the logarithm
and `K₀ = 54 + 2 C₂`. -/
theorem norm_gaugeTransformAverage_gradient_sub_one_le (hF : IsContourChoice F) {ρ C₂ : ℝ}
    (hlog : ∀ a : A, ‖a - 1‖ ≤ ρ → ‖localLog ℂ A a - (a - 1)‖ ≤ C₂ * ‖a - 1‖ ^ 2) (hC₂ : 0 ≤ C₂)
    (V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (v : (ι → ZMod (L * N)) → Aˣ)
    (z : ι → ZMod N) (μ : ι) {E Vc : Aˣ} {g s εH εE δ : ℝ} (hg : 0 ≤ g)
    (hV : ∀ l, ‖((V l : Aˣ) : A)‖ ≤ 1 ∧ ‖(((V l)⁻¹ : Aˣ) : A)‖ ≤ 1)
    (hW : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusDist l.site (torusBlockCenter L N z) ≤ Fintype.card ι * L + L →
      ‖(((v l.site)⁻¹ * V l * v (l.target (Pi.single · 1)) * (V l)⁻¹ : Aˣ) : A) - 1‖ ≤ g ∧
      ‖((V l * (v (l.target (Pi.single · 1)))⁻¹ * (V l)⁻¹ * v l.site : Aˣ) : A) - 1‖ ≤ g)
    (hv : ∀ x, torusDist x (torusBlockCenter L N z) ≤ Fintype.card ι * L + L →
      ‖((v x : Aˣ) : A) - 1‖ ≤ s ∧ ‖(((v x)⁻¹ : Aˣ) : A) - 1‖ ≤ s)
    (hH : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ‖(((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N z)
          (List.replicate L (μ, true) ++ Γ))⁻¹ * pathHolonomy (Pi.single · 1) V
            (torusBlockCenter L N z) (Γ ++ List.replicate L (μ, true)) : Aˣ) : A) - 1‖ ≤ εH)
    (hVc : Vc = E * pathHolonomy (Pi.single · 1) V (torusBlockCenter L N z)
      (List.replicate L (μ, true)))
    (hE : ‖((E⁻¹ : Aˣ) : A)‖ ≤ 1) (hEε : ‖(E : A) - 1‖ ≤ εE)
    (hδ : (1 + g) ^ (Fintype.card ι * L + L) - 1 ≤ δ) (hρ : δ ≤ ρ) (hδ' : δ ≤ 1 / 16)
    (hC : C₂ * δ ≤ 1) (hs : s ≤ 1) (hε : εE ≤ 1 / 4) :
    ‖(((gaugeTransformAverage F L N V v z)⁻¹ * Vc *
        gaugeTransformAverage F L N V v (z + Pi.single μ 1) * Vc⁻¹ : Aˣ) : A) - 1‖ ≤
      ((1 + g) ^ L - 1) + (54 + 2 * C₂) * (δ ^ 2 + s * εH + (s + δ) * εE) := by
  set y := torusBlockCenter L N z with hy
  set str := List.replicate L (μ, true) with hstr
  set T := pathHolonomy (Pi.single · 1) V y str with hT
  set y' := pathEnd (Pi.single · 1) y str with hy'
  have hcen : torusBlockCenter L N (z + Pi.single μ 1) = y' := by
    rw [torusBlockCenter_add_single, hy', hstr, pathEnd_replicate]
  set m := gaugeTransformAverageLog F L N V v z with hm
  set m' := gaugeTransformAverageLog F L N V v (z + Pi.single μ 1) with hm'
  have hεH0 : 0 ≤ εH := by
    obtain ⟨Γ, hΓ⟩ := (hF 0).1
    exact (norm_nonneg _).trans (hH 0 zero_mem_blockOffsets Γ hΓ)
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hv y (by rw [torusDist_self]; positivity)).1
  have hε0 : 0 ≤ εE := (norm_nonneg _).trans hEε
  have hδ0 : 0 ≤ δ := le_trans (by
    rw [sub_nonneg]; exact one_le_pow₀ (by linarith)) hδ
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hdL : (0 : ℝ) ≤ Fintype.card ι * L := mul_nonneg hd0 hL0
  have hslen : (str.length : ℝ) = L := by simp [hstr]
  have hpow {k : ℕ} (hk : (k : ℝ) ≤ Fintype.card ι * L + L) : (1 + g) ^ k - 1 ≤ δ := by
    refine le_trans ?_ hδ
    gcongr
    · linarith
    · exact_mod_cast hk
  have hδL : (1 + g) ^ L - 1 ≤ δ := hpow (by linarith)
  have hδL0 : 0 ≤ (1 + g) ^ L - 1 := by rw [sub_nonneg]; exact one_le_pow₀ (by linarith)
  -- the averaged logarithms
  have hR (x : ι → ZMod (L * N)) (w : List (ι × Bool))
      (hx : torusDist x y + w.length ≤ Fintype.card ι * L + L) :=
    norm_relTransport_sub_one_le_of_torusDist hg hV hW x w hx
  have hlogδ {a : A} (ha : ‖a - 1‖ ≤ δ) : ‖localLog ℂ A a‖ ≤ 2 * δ :=
    norm_localLog_le_two_mul hlog hC₂ ha hρ hC
  have hmn : ‖m‖ ≤ 2 * δ := norm_contourAverage_le hF fun n hn Γ hΓ ↦ hlogδ <| by
    have hlen : (Γ.length : ℝ) ≤ Fintype.card ι * L := by
      exact_mod_cast length_le_of_mem_contourFamily hn ((hF n).2 hΓ)
    exact (hR y Γ (by rw [torusDist_self]; linarith)).trans (hpow (by linarith))
  have hend : torusDist y' y ≤ L := by
    rw [← hslen]; exact torusDist_pathEnd_le y str
  have hmn' : ‖m'‖ ≤ 2 * δ := by
    rw [hm', gaugeTransformAverageLog, hcen]
    refine norm_contourAverage_le hF fun n hn Γ hΓ ↦ hlogδ ?_
    have hlen : (Γ.length : ℝ) ≤ Fintype.card ι * L := by
      exact_mod_cast length_le_of_mem_contourFamily hn ((hF n).2 hΓ)
    exact (hR y' Γ (by linarith)).trans (hpow (by linarith))
  have hP : ‖((relTransport (Pi.single · 1) V v y str : Aˣ) : A) - 1‖ ≤ (1 + g) ^ L - 1 := by
    have h := hR y str (by rw [torusDist_self, hslen]; linarith)
    simpa [hstr] using h
  -- the first-order part
  set Fo : A := -m + (((relTransport (Pi.single · 1) V v y str : Aˣ) : A) - 1) +
    (T : A) * m' * ((T⁻¹ : Aˣ) : A) with hFo
  have hFavg : Fo = contourAverage F L fun _ Γ ↦
      (((relTransport (Pi.single · 1) V v y str : Aˣ) : A) - 1) +
        (T : A) * localLog ℂ A ((relTransport (Pi.single · 1) V v y' Γ : Aˣ) : A) *
          ((T⁻¹ : Aˣ) : A) - localLog ℂ A ((relTransport (Pi.single · 1) V v y Γ : Aˣ) : A) := by
    rw [contourAverage_sub, contourAverage_add, contourAverage_const hF, ← mul_contourAverage_mul,
      hFo, hm, hm', gaugeTransformAverageLog, gaugeTransformAverageLog, hcen]
    abel
  have hFn : ‖Fo‖ ≤ ((1 + g) ^ L - 1) + 32 * s * εH + (2 + 2 * C₂) * δ ^ 2 := by
    rw [hFavg]
    exact norm_contourAverage_le hF fun n hn Γ hΓ ↦ norm_gaugeGradient_contour_le hlog hC₂ V v y μ
      hn ((hF n).2 hΓ) hg hV hW hv (hH n hn Γ hΓ) hδ hρ (by linarith) hs
  -- the outer factors
  have hG : (((gaugeTransformAverage F L N V v z)⁻¹ * Vc *
      gaugeTransformAverage F L N V v (z + Pi.single μ 1) * Vc⁻¹ : Aˣ) : A) =
        exp (-m) * (((v y)⁻¹ : Aˣ) : A) * E * T * (v y' : A) * exp m' *
          ((T⁻¹ : Aˣ) : A) * ((E⁻¹ : Aˣ) : A) := by
    rw [hVc, gaugeTransformAverage, gaugeTransformAverage, hcen]
    simp only [mul_inv_rev, Units.val_mul, coe_expUnit, coe_expUnit_inv, mul_assoc]
    rfl
  have hT : ‖(T : A)‖ ≤ 1 ∧ ‖((T⁻¹ : Aˣ) : A)‖ ≤ 1 :=
    norm_pathHolonomy_units_le le_rfl hV y str |>.imp
      (fun h ↦ h.trans_eq (one_pow _)) (fun h ↦ h.trans_eq (one_pow _))
  have hvy := hv y (by rw [torusDist_self]; positivity)
  have hPu : ‖(((v y)⁻¹ * T * v y' * T⁻¹ : Aˣ) : A) - 1‖ ≤ (1 + g) ^ L - 1 := hP
  have hout := norm_gaugeGradient_outer_le hE hEε hT hvy.2 hvy.1 hmn hmn' hPu
    (by linarith) (by linarith) hs hε
  rw [hG]
  have e : exp (-m) * (((v y)⁻¹ : Aˣ) : A) * E * T * (v y' : A) * exp m' * ((T⁻¹ : Aˣ) : A) *
      ((E⁻¹ : Aˣ) : A) - 1 =
      (exp (-m) * (((v y)⁻¹ : Aˣ) : A) * E * T * (v y' : A) * exp m' * ((T⁻¹ : Aˣ) : A) *
        ((E⁻¹ : Aˣ) : A) - 1 - Fo) + Fo := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hout' : ‖exp (-m) * (((v y)⁻¹ : Aˣ) : A) * E * T * (v y' : A) * exp m' *
      ((T⁻¹ : Aˣ) : A) * ((E⁻¹ : Aˣ) : A) - 1 - Fo‖ ≤
      12 * (2 * δ) ^ 2 + 4 * ((1 + g) ^ L - 1) ^ 2 + 9 * s * εE +
        4 * ((1 + g) ^ L - 1 + 2 * δ) * εE := hout
  have hq : ((1 + g) ^ L - 1) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hδL0 hδL 2
  have h₁ : ((1 + g) ^ L - 1) * εE ≤ δ * εE := mul_le_mul_of_nonneg_right hδL hε0
  have h₂ : 0 ≤ C₂ * (s * εH) := mul_nonneg hC₂ (mul_nonneg hs0 hεH0)
  have h₃ : 0 ≤ C₂ * ((s + δ) * εE) := mul_nonneg hC₂ (mul_nonneg (by linarith) hε0)
  have h₄ : 0 ≤ s * εE := mul_nonneg hs0 hε0
  have h₅ : 0 ≤ δ * εE := mul_nonneg hδ0 hε0
  have h₆ : 0 ≤ s * εH := mul_nonneg hs0 hεH0
  nlinarith

end Gradient

/-! ### Uniform constants -/

section Uniform

variable [Fintype ι] [LinearOrder ι]

/-- The smallness of `K₀ (δ² + s ε_H + (s + δ) ε_E)` for `δ, s, ε_H, ε_E ≤ r`,
`(K₀ + 1) r = 1/4`. -/
theorem gaugeGradient_smallness {K₀ δ s εH εE r : ℝ} (hK₀ : 0 ≤ K₀) (hδ0 : 0 ≤ δ) (hδ : δ ≤ r)
    (hs : s ≤ r) (hεH0 : 0 ≤ εH) (hεH : εH ≤ r) (hεE0 : 0 ≤ εE) (hεE : εE ≤ r)
    (hr : (K₀ + 1) * r = 1 / 4) :
    K₀ * (δ ^ 2 + s * εH + (s + δ) * εE) ≤ 1 / 4 := by
  have hr0 : 0 ≤ r := hδ0.trans hδ
  have h₁ : δ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
  have h₂ : s * εH ≤ r * r := mul_le_mul hs hεH hεH0 hr0
  have h₃ : (s + δ) * εE ≤ (r + r) * r := mul_le_mul (by linarith) hεE hεE0 (by positivity)
  have hQ : δ ^ 2 + s * εH + (s + δ) * εE ≤ 4 * r ^ 2 := by nlinarith
  have h₄ : K₀ * (δ ^ 2 + s * εH + (s + δ) * εE) ≤ K₀ * (4 * r ^ 2) :=
    mul_le_mul_of_nonneg_left hQ hK₀
  have h₅ : K₀ * r ≤ 1 / 4 := by nlinarith
  have h₆ : K₀ * (4 * r ^ 2) = 4 * (K₀ * r) * r := by ring
  have h₇ : 4 * (K₀ * r) * r ≤ 1 * r := by nlinarith
  have h₈ : r ≤ 1 / 4 := by nlinarith
  linarith

/-- The arithmetic of the inverse form. -/
theorem gaugeGradient_inv_arith {δL δ Q K₀ : ℝ} (hδL0 : 0 ≤ δL) (hδLδ : δL ≤ δ) (hδ : δ ≤ 1 / 16)
    (hδQ : δ ^ 2 ≤ Q) (hK₀ : 0 ≤ K₀) (hQ0 : 0 ≤ Q) (hKQ : K₀ * Q ≤ 1 / 4) :
    δL + K₀ * Q + 2 * (δL + K₀ * Q) ^ 2 ≤ δL + (3 * K₀ + 2) * Q := by
  have hKQ0 : 0 ≤ K₀ * Q := mul_nonneg hK₀ hQ0
  have h₂ : δL ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hδL0 hδLδ 2
  have h₃ : 2 * δL * (K₀ * Q) ≤ 1 / 8 * (K₀ * Q) :=
    mul_le_mul_of_nonneg_right (by linarith) hKQ0
  have h₄ : (K₀ * Q) * (K₀ * Q) ≤ 1 / 4 * (K₀ * Q) := mul_le_mul_of_nonneg_right hKQ hKQ0
  have e₁ : (δL + K₀ * Q) ^ 2 = δL ^ 2 + 2 * δL * (K₀ * Q) + (K₀ * Q) * (K₀ * Q) := by ring
  have e₂ : (3 * K₀ + 2) * Q = 3 * (K₀ * Q) + 2 * Q := by ring
  rw [e₁, e₂]
  linarith

variable (ι A) in
/-- **One step of the averages of gauge transformations, the gauge gradient, uniformly** (CMP 98
(199) for `v₁ = 1`): there are `ρ > 0` and `K`, depending on the algebra only, such that in every
volume, for every `L`, at every background contractive both ways and every coarse link `(z, μ)`,
both forms of the gauge gradient of `ṽ = gaugeTransformAverage F L N V v` at `V̄ = E V(y, str)` are
at most `((1 + g)^L - 1) + K (δ² + s ε_H + (s + δ) ε_E)` whenever `δ ≥ (1 + g)^{d L + L} - 1`,
`s`, `ε_H` and `ε_E` are at most `ρ` (the hypotheses of
`norm_gaugeTransformAverage_gradient_sub_one_le`). -/
theorem exists_norm_gaugeTransformAverage_gradient_sub_one_le :
    ∃ ρ > 0, ∃ K ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (L N : ℕ) [NeZero L] [NeZero N]
      (V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (v : (ι → ZMod (L * N)) → Aˣ)
      (z : ι → ZMod N) (μ : ι) (E Vc : Aˣ) (g s εH εE δ : ℝ), 0 ≤ g →
      (∀ l, ‖((V l : Aˣ) : A)‖ ≤ 1 ∧ ‖(((V l)⁻¹ : Aˣ) : A)‖ ≤ 1) →
      (∀ l : LatticeLink (ι → ZMod (L * N)) ι,
        torusDist l.site (torusBlockCenter L N z) ≤ Fintype.card ι * L + L →
        ‖(((v l.site)⁻¹ * V l * v (l.target (Pi.single · 1)) * (V l)⁻¹ : Aˣ) : A) - 1‖ ≤ g ∧
        ‖((V l * (v (l.target (Pi.single · 1)))⁻¹ * (V l)⁻¹ * v l.site : Aˣ) : A) - 1‖ ≤ g) →
      (∀ x, torusDist x (torusBlockCenter L N z) ≤ Fintype.card ι * L + L →
        ‖((v x : Aˣ) : A) - 1‖ ≤ s ∧ ‖(((v x)⁻¹ : Aˣ) : A) - 1‖ ≤ s) →
      (∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ‖(((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N z)
            (List.replicate L (μ, true) ++ Γ))⁻¹ * pathHolonomy (Pi.single · 1) V
              (torusBlockCenter L N z) (Γ ++ List.replicate L (μ, true)) : Aˣ) : A) - 1‖ ≤ εH) →
      Vc = E * pathHolonomy (Pi.single · 1) V (torusBlockCenter L N z)
        (List.replicate L (μ, true)) →
      ‖((E⁻¹ : Aˣ) : A)‖ ≤ 1 → ‖(E : A) - 1‖ ≤ εE →
      (1 + g) ^ (Fintype.card ι * L + L) - 1 ≤ δ → δ ≤ ρ → s ≤ ρ → εH ≤ ρ → εE ≤ ρ →
      ‖(((gaugeTransformAverage F L N V v z)⁻¹ * Vc *
          gaugeTransformAverage F L N V v (z + Pi.single μ 1) * Vc⁻¹ : Aˣ) : A) - 1‖ ≤
          ((1 + g) ^ L - 1) + K * (δ ^ 2 + s * εH + (s + δ) * εE) ∧
        ‖((Vc * (gaugeTransformAverage F L N V v (z + Pi.single μ 1))⁻¹ * Vc⁻¹ *
          gaugeTransformAverage F L N V v z : Aˣ) : A) - 1‖ ≤
          ((1 + g) ^ L - 1) + K * (δ ^ 2 + s * εH + (s + δ) * εE) := by
  obtain ⟨ρ₁, hρ₁, C₂, hC₂, hlog⟩ := exists_norm_localLog_sub_sub_le A
  set K₀ : ℝ := 54 + 2 * C₂ with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  set r : ℝ := 1 / (4 * (K₀ + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hrK : r * (K₀ + 1) = 1 / 4 := by rw [hr]; field_simp
  have hr16 : r ≤ 1 / 16 := by
    rw [hr, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨min ρ₁ r, lt_min hρ₁ hr0, 3 * K₀ + 2, by positivity, ?_⟩
  intro F hF L N _ _ V v z μ E Vc g s εH εE δ hg hV hW hv hH hVc hE hEε hδ hδρ hsρ hεHρ hεEρ
  have hδρ₁ : δ ≤ ρ₁ := hδρ.trans (min_le_left _ _)
  have hδr : δ ≤ r := hδρ.trans (min_le_right _ _)
  have hsr : s ≤ r := hsρ.trans (min_le_right _ _)
  have hεHr : εH ≤ r := hεHρ.trans (min_le_right _ _)
  have hεEr : εE ≤ r := hεEρ.trans (min_le_right _ _)
  have hδ0 : 0 ≤ δ := le_trans (by rw [sub_nonneg]; exact one_le_pow₀ (by linarith)) hδ
  have hs0 : 0 ≤ s := (norm_nonneg _).trans
    (hv _ (by rw [torusDist_self]; positivity)).1
  have hεH0 : 0 ≤ εH := by
    obtain ⟨Γ, hΓ⟩ := (hF 0).1
    exact (norm_nonneg _).trans (hH 0 zero_mem_blockOffsets Γ hΓ)
  have hεE0 : 0 ≤ εE := (norm_nonneg _).trans hEε
  have hC : C₂ * δ ≤ 1 := by
    have : C₂ * δ ≤ (K₀ + 1) * r := mul_le_mul (by linarith) hδr hδ0 (by positivity)
    linarith
  have hmain := norm_gaugeTransformAverage_gradient_sub_one_le hF (fun a ha ↦ (hlog a ha).2) hC₂ V v
    z μ hg hV hW hv hH hVc hE hEε hδ hδρ₁ (by linarith) hC (by linarith) (by linarith)
  rw [← hK₀] at hmain
  set Q : ℝ := δ ^ 2 + s * εH + (s + δ) * εE with hQ
  set δL : ℝ := (1 + g) ^ L - 1 with hδL
  have hQ0 : 0 ≤ Q := by positivity
  have hδQ : δ ^ 2 ≤ Q := by
    have : 0 ≤ s * εH + (s + δ) * εE := by positivity
    linarith
  have hδLδ : δL ≤ δ := by
    refine le_trans ?_ hδ
    rw [hδL]
    gcongr
    · linarith
    · omega
  have hδL0 : 0 ≤ δL := by rw [hδL, sub_nonneg]; exact one_le_pow₀ (by linarith)
  have hKQ : K₀ * Q ≤ 1 / 4 :=
    gaugeGradient_smallness hK₀0 hδ0 hδr hsr hεH0 hεHr hεE0 hεEr (by linarith)
  have hKQ0 : 0 ≤ K₀ * Q := mul_nonneg hK₀0 hQ0
  have hK : K₀ * Q ≤ (3 * K₀ + 2) * Q := mul_le_mul_of_nonneg_right (by linarith) hQ0
  refine ⟨hmain.trans (by linarith), ?_⟩
  have hinv : (Vc * (gaugeTransformAverage F L N V v (z + Pi.single μ 1))⁻¹ * Vc⁻¹ *
      gaugeTransformAverage F L N V v z) =
      ((gaugeTransformAverage F L N V v z)⁻¹ * Vc *
        gaugeTransformAverage F L N V v (z + Pi.single μ 1) * Vc⁻¹)⁻¹ := by
    group
  rw [hinv]
  exact (norm_units_inv_sub_one_le_of_le hmain (by linarith)).trans
    (gaugeGradient_inv_arith hδL0 hδLδ (by linarith) hδQ hK₀0 hQ0 hKQ)

end Uniform

end LatticeGauge
