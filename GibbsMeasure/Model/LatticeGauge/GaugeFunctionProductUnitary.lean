/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionProduct
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplex
public import GibbsMeasure.Mathlib.Analysis.Normed.Ring.UnitsConj

/-!
# The average of a unitary gauge transformation; a gauge transformation times a factor near `1`

T. Bałaban, CMP 98 (1985), §F, (178)–(179), p. 45 of the print (read as an image): the averages
`ũ′ʲ = (R₀u′u₁)‾ʲ ((R₀u₁)‾ʲ)⁻¹` of Proposition 10 (p. 50) divide the average of a product by the
average of the unitary factor `u₁`. Two facts used along that tower.

* `coe_gaugeTransformAverage_mem_unitary`: at a unitary background, the average (CMP 98 (78)) of
  a unitary gauge transformation is unitary when its relative transports from the centre of the
  block lie in a ball about `1` on which the local logarithm is `i` times the argument
  (`exists_ball_localLog_unitary`). The logarithms are then skew-adjoint, so is their average with
  real weights, and its exponential is unitary
  (`NormedSpace.exp_mem_unitary_of_mem_skewAdjoint`).
* `gaugeGradientLE_mul_and_gaugeValueLE_mul`: if the gauge gradient of `w` is at most `g ≤ 1` at a
  background contractive both ways, `w` is within `s ≤ 1` of `1` and `D` within `d ≤ 1` of `1`
  (with their inverses), then `w D` has gauge gradient at most `g + 6 d` and values within
  `s + 2 d` of `1` (`Units.norm_mul_mul_inv_sub_one_le` for the conjugate of `D` by the
  background).

**Weaker than the print, said first.** In the print the averages of a `G`-valued gauge
transformation are `G`-valued by construction; here the relative transports are asked to lie in
the ball of the local logarithm, the print's implicit smallness.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### A gauge transformation times a factor near `1` -/

section Product

/-- **A gauge transformation times a factor near `1`**: at a background `V` contractive both
ways, if the gauge gradient (CMP 98 (177)) of `w` is at most `g ≤ 1`, the values of `w` are within
`s ≤ 1` of `1` and those of `D` within `d ≤ 1` of `1` (CMP 98 (176), with the inverses), then the
gauge gradient of `w D` is at most `g + 6 d` and its values are within `s + 2 d` of `1`. The
proof writes `(w D)(x)⁻¹ V(l) (w D)(x + e_μ) V(l)⁻¹ = D(x)⁻¹ [w(x)⁻¹ V(l) w(x + e_μ) V(l)⁻¹]
[V(l) D(x + e_μ) V(l)⁻¹]` and likewise for the second form. -/
theorem gaugeGradientLE_mul_and_gaugeValueLE_mul {X : Type*} [AddCommGroup X] {e : ι → X}
    {V : LatticeLink X ι → Aˣ} (hV : ∀ l, ‖((V l : Aˣ) : A)‖ ≤ 1 ∧ ‖(((V l)⁻¹ : Aˣ) : A)‖ ≤ 1)
    {w D : X → Aˣ} {g s d : ℝ} (hw : GaugeGradientLE e V w g) (hws : GaugeValueLE w s)
    (hD : GaugeValueLE D d) (hg : g ≤ 1) (hs : s ≤ 1) (hd : d ≤ 1) :
    GaugeGradientLE e V (fun x ↦ w x * D x) (g + 6 * d) ∧
      GaugeValueLE (fun x ↦ w x * D x) (s + 2 * d) := by
  have hc (l : LatticeLink X ι) (y : X) :
      ‖((V l * D y * (V l)⁻¹ : Aˣ) : A) - 1‖ ≤ d ∧
        ‖((V l * (D y)⁻¹ * (V l)⁻¹ : Aˣ) : A) - 1‖ ≤ d := by
    have hVV : ‖((V l : Aˣ) : A)‖ * ‖(((V l)⁻¹ : Aˣ) : A)‖ ≤ 1 :=
      (mul_le_of_le_one_left (norm_nonneg _) (hV l).1).trans (hV l).2
    have h₁ := Units.norm_mul_mul_inv_sub_one_le (V l) ((D y : Aˣ) : A)
    have h₂ := Units.norm_mul_mul_inv_sub_one_le (V l) (((D y)⁻¹ : Aˣ) : A)
    constructor
    · rw [Units.val_mul, Units.val_mul]
      exact h₁.trans ((mul_le_mul hVV (hD y).1 (norm_nonneg _) zero_le_one).trans_eq (one_mul d))
    · rw [Units.val_mul, Units.val_mul]
      exact h₂.trans ((mul_le_mul hVV (hD y).2 (norm_nonneg _) zero_le_one).trans_eq (one_mul d))
  refine ⟨fun l ↦ ?_, fun x ↦ ?_⟩
  · have hd0 : 0 ≤ d := (norm_nonneg _).trans (hD l.site).1
    have k₁ : d * g ≤ d := mul_le_of_le_one_right hd0 hg
    have k₂ : d * d ≤ d := mul_le_of_le_one_right hd0 hd
    have k₃ : d * d * g ≤ d := (mul_le_of_le_one_right (mul_nonneg hd0 hd0) hg).trans k₂
    obtain ⟨hw₁, hw₂⟩ := hw l
    obtain ⟨hc₁, -⟩ := hc l (l.target e)
    obtain ⟨-, hc₂⟩ := hc l (l.target e)
    obtain ⟨hD₁, hD₂⟩ := hD l.site
    have e₁ : (w l.site * D l.site)⁻¹ * V l * (w (l.target e) * D (l.target e)) * (V l)⁻¹ =
        (D l.site)⁻¹ * ((w l.site)⁻¹ * V l * w (l.target e) * (V l)⁻¹) *
          (V l * D (l.target e) * (V l)⁻¹) := by group
    have e₂ : V l * (w (l.target e) * D (l.target e))⁻¹ * (V l)⁻¹ * (w l.site * D l.site) =
        V l * (D (l.target e))⁻¹ * (V l)⁻¹ * (V l * (w (l.target e))⁻¹ * (V l)⁻¹ * w l.site) *
          D l.site := by group
    have h₁ := norm_mul_sub_one_le_of_le (norm_mul_sub_one_le_of_le hD₂ hw₁) hc₁
    have h₂ := norm_mul_sub_one_le_of_le (norm_mul_sub_one_le_of_le hc₂ hw₂) hD₁
    rw [← Units.val_mul, ← Units.val_mul, ← e₁] at h₁
    rw [← Units.val_mul, ← Units.val_mul, ← e₂] at h₂
    constructor
    · refine h₁.trans ?_
      linear_combination 2 * k₁ + k₂ + k₃
    · refine h₂.trans ?_
      linear_combination 2 * k₁ + k₂ + k₃
  · obtain ⟨hw₁, hw₂⟩ := hws x
    obtain ⟨hD₁, hD₂⟩ := hD x
    have hd0 : 0 ≤ d := (norm_nonneg _).trans hD₁
    have k : s * d ≤ d := mul_le_of_le_one_left hd0 hs
    have k' : d * s ≤ d := by rw [mul_comm]; exact k
    have h₁ := norm_mul_sub_one_le_of_le hw₁ hD₁
    have h₂ := norm_mul_sub_one_le_of_le hD₂ hw₂
    rw [← Units.val_mul] at h₁
    rw [← Units.val_mul, ← mul_inv_rev] at h₂
    exact ⟨h₁.trans (by linarith), h₂.trans (by linarith)⟩

end Product

/-! ### The average of a unitary gauge transformation -/

section Unitary

variable [Fintype ι] [LinearOrder ι] {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ}

/-- **The average of a unitary gauge transformation is unitary** (CMP 98 (78); in the print the
averages of a `G`-valued gauge transformation are `G`-valued). WEAKER THAN THE PRINT, said first:
the relative transports of `v` from the centre of the block of `z` along the chosen contours are
asked to lie in a ball of radius `ρ` about `1` on which the local logarithm of a unitary is `i`
times its argument (`exists_ball_localLog_unitary` gives such a `ρ > 0`, a constant of the
algebra). At a unitary background `V`, for `v` with unitary values, the average
`gaugeTransformAverage F L N V v z = v(y) exp (average of the logarithms)` is then unitary: the
logarithms `i arg r` are skew-adjoint, the contour average has real weights, and the exponential
of a skew-adjoint element is unitary. -/
theorem coe_gaugeTransformAverage_mem_unitary {ρ : ℝ}
    (hρ : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = Complex.I • (Unitary.argSelfAdjoint u : A))
    {V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ} (hV : ∀ l, ((V l : Aˣ) : A) ∈ unitary A)
    {v : (ι → ZMod (L * N)) → Aˣ} (hv : ∀ x, ((v x : Aˣ) : A) ∈ unitary A) (z : ι → ZMod N)
    (hr : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ‖((relTransport (Pi.single · 1) V v (torusBlockCenter L N z) Γ : Aˣ) : A) - 1‖ < ρ) :
    ((gaugeTransformAverage F L N V v z : Aˣ) : A) ∈ unitary A := by
  obtain ⟨U, rfl⟩ : ∃ U : LatticeLink (ι → ZMod (L * N)) ι → unitary A,
      V = Unitary.toUnits ∘ U := ⟨fun l ↦ ⟨(V l : A), hV l⟩, funext fun l ↦ Units.ext rfl⟩
  obtain ⟨u, rfl⟩ : ∃ u : (ι → ZMod (L * N)) → unitary A, v = Unitary.toUnits ∘ u :=
    ⟨fun x ↦ ⟨(v x : A), hv x⟩, funext fun x ↦ Units.ext rfl⟩
  have hR (Γ : List (ι × Bool)) :
      relTransport (Pi.single · 1) (Unitary.toUnits ∘ U) (Unitary.toUnits ∘ u)
          (torusBlockCenter L N z) Γ =
        Unitary.toUnits ((u (torusBlockCenter L N z))⁻¹ *
          pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) Γ *
          u (pathEnd (Pi.single · 1) (torusBlockCenter L N z) Γ) *
          (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) Γ)⁻¹) := by
    simp only [relTransport, map_mul, map_inv, map_pathHolonomy, Function.comp_apply]
  have hsk : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      localLog ℂ A ((relTransport (Pi.single · 1) (Unitary.toUnits ∘ U) (Unitary.toUnits ∘ u)
        (torusBlockCenter L N z) Γ : Aˣ) : A) ∈ skewAdjoint A := by
    intro n hn Γ hΓ
    have h := hr n hn Γ hΓ
    rw [hR, Unitary.val_toUnits_apply] at h ⊢
    rw [hρ _ h]
    exact IsSelfAdjoint.smul_mem_skewAdjoint Complex.conj_I (Unitary.argSelfAdjoint _).prop
  have hm : gaugeTransformAverageLog F L N (Unitary.toUnits ∘ U) (Unitary.toUnits ∘ u) z ∈
      skewAdjoint A := by
    rw [gaugeTransformAverageLog, contourAverage]
    exact sum_mem fun n hn ↦ skewAdjoint.smul_mem _ (sum_mem fun Γ hΓ ↦
      skewAdjoint.smul_mem _ (hsk n hn Γ hΓ))
  rw [coe_gaugeTransformAverage, Function.comp_apply, Unitary.val_toUnits_apply]
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  exact mul_mem (u _).prop (exp_mem_unitary_of_mem_skewAdjoint hm)

end Unitary

end LatticeGauge
