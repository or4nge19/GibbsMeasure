/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.SetWeightedCauchy
public import GibbsMeasure.Mathlib.Analysis.Complex.Polydisc

/-!
# Mark derivatives of the absorbed activities, and the mixed decay

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms (l.18519-18761). The marks
`t = (t_c)_c` of the lattice probe are complex; the activities `t ↦ E^a(X; t)` are analytic, and
their absorbed norm eq:interacting-absorbed-activity (l.18481-18486) is bounded on `|t|_∞ ≤ t_x`.

* l.18487-18494, the Cauchy step: on `|t|_∞ ≤ t_x/2` the bound of `E^a` holds for `∂_c E^a` and
  for `∂_c ∂_{c'} E^a` multiplied by `q_x = 2/t_x` and by `q_x²` (the circles of radius `t_x/2`
  in one or two distinct mark variables, the circle integrals taken before the finite weighted
  sums): `setWeightedCoeffNorm_markDeriv_le` (one mark, at every `t` with `|t_c| ≤ t_x/2` and
  `|t|_∞ ≤ t_x`) and `setWeightedCoeffNorm_markDeriv_markDeriv_le` (two marks `c ≠ c'`), for every
  weight `W ≥ 0` on the sets of generators, through
  `ExteriorAlgebra.setWeightedCoeffNorm_le_div_of_hasDerivAt`. The weighted coefficient norm of
  eq:interacting-absorbed-activity is the product weight `W(s) = a_w^{|s|}` (monomial reading).
* l.18730-18745, the mixed decay: `𝒟(X) e^{-κ d_M(X)}` is at most
  `2 e^{-ϑ₀(d₀ - 2M - 2)} (e^{-(γ^F/4) d₁} + e^{-(γ^F/4) d₂}) e^{-(κ - 1) d_M(X)}` when
  `d₀ ≤ d₁ + d₂ + M d_M(X) + 2M + 2`, `ϑ₀ ≤ γ^F/8` and `ϑ₀ M ≤ 1`: `mixedDecay_mul_exp_neg_le`.

The two-mark statement takes the `t_c`-derivative along the `t_{c'}`-line as a family `D` whose
coefficients are holomorphic in `t_{c'}` (a regularity premise, which the analyticity of `E^a` in
`t` supplies); the marks, the activities and the derivatives are data.
-/

@[expose] public section

noncomputable section

open Function Metric Set Module ExteriorAlgebra

namespace AbelianGauge

variable {M I : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]

/-- **The Cauchy step in one mark** (QED3.tex 31a47c5 l.18487-18492): if the coefficients of
`t ↦ E(t)` are holomorphic on the closed polydisc `|t|_∞ ≤ t_x` and `‖E(t)‖_W ≤ B` there, then at
every `t` with `|t_c| ≤ t_x/2` and `|t|_∞ ≤ t_x` the derivative `∂_c E(t)` (the element whose
coefficients are the derivatives in `t_c`) has `‖∂_c E(t)‖_W ≤ q_x B`, `q_x = 2/t_x`. -/
theorem setWeightedCoeffNorm_markDeriv_le {C : Type*} [Finite C] [DecidableEq C]
    (b : Basis I ℂ M) {W : Finset I → ℝ} (hW : 0 ≤ W) {E : (C → ℂ) → ExteriorAlgebra ℂ M}
    {tx B : ℝ} (htx : 0 < tx)
    (hE : ∀ S, DifferentiableOn ℂ (fun t ↦ b.ExteriorAlgebra.repr (E t) S)
      (univ.pi fun _ ↦ closedBall 0 tx))
    (hB : ∀ t ∈ univ.pi (fun _ : C ↦ closedBall (0 : ℂ) tx), setWeightedCoeffNorm b W (E t) ≤ B)
    {t : C → ℂ} (c : C) (htc : ‖t c‖ ≤ tx / 2) (ht : ∀ c', ‖t c'‖ ≤ tx)
    {x : ExteriorAlgebra ℂ M}
    (hx : ∀ S, HasDerivAt (fun z ↦ b.ExteriorAlgebra.repr (E (update t c z)) S)
      (b.ExteriorAlgebra.repr x S) (t c)) :
    setWeightedCoeffNorm b W x ≤ 2 / tx * B := by
  have hP : t ∈ univ.pi (fun _ : C ↦ closedBall (0 : ℂ) tx) :=
    Set.mem_univ_pi.2 fun c' ↦ mem_closedBall_zero_iff.2 (ht c')
  have hmem : ∀ z ∈ closedBall (t c) (tx / 2),
      update t c z ∈ univ.pi (fun _ : C ↦ closedBall (0 : ℂ) tx) := by
    intro z hz
    have hzn : ‖z - t c‖ ≤ tx / 2 := by
      rw [← dist_eq_norm]
      exact mem_closedBall.1 hz
    refine Set.mem_univ_pi.2 fun c' ↦ mem_closedBall_zero_iff.2 ?_
    by_cases hc' : c' = c
    · rw [hc', update_self]
      calc ‖z‖ = ‖(z - t c) + t c‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - t c‖ + ‖t c‖ := norm_add_le _ _
        _ ≤ tx := by linarith
    · rw [update_of_ne hc']
      exact ht c'
  have hsub : closedBall (t c) (tx / 2) ⊆ closedBall (0 : ℂ) tx := fun z hz ↦ by
    have h := Set.mem_univ_pi.1 (hmem z hz) c
    rwa [update_self] at h
  have h := ExteriorAlgebra.setWeightedCoeffNorm_le_div_of_hasDerivAt b hW
    (F := fun z ↦ E (update t c z)) (c := t c) (half_pos htx)
    (fun S ↦ ((hE S).comp_update hP c).mono hsub) hx
    (fun z hz ↦ hB _ (hmem z (sphere_subset_closedBall hz)))
  calc setWeightedCoeffNorm b W x ≤ B / (tx / 2) := h
    _ = 2 / tx * B := by rw [div_div_eq_mul_div]; ring

/-- **The Cauchy step in two marks** (QED3.tex 31a47c5 l.18487-18492, `c ≠ c'`): under the
hypotheses of `setWeightedCoeffNorm_markDeriv_le`, let `D(z)` be the derivative in `t_c` at the
point `t` with `t_{c'}` replaced by `z`, for `|z - t_{c'}| ≤ t_x/2`, with coefficients holomorphic
in `z` there. If `|t_c| ≤ t_x/2`, `|t_{c'}| ≤ t_x/2` and `|t|_∞ ≤ t_x`, the derivative
`∂_{c'} ∂_c E(t)` of `D` at `t_{c'}` has `‖∂_{c'} ∂_c E(t)‖_W ≤ q_x² B`, `q_x = 2/t_x`. -/
theorem setWeightedCoeffNorm_markDeriv_markDeriv_le {C : Type*} [Finite C] [DecidableEq C]
    (b : Basis I ℂ M) {W : Finset I → ℝ} (hW : 0 ≤ W) {E : (C → ℂ) → ExteriorAlgebra ℂ M}
    {tx B : ℝ} (htx : 0 < tx)
    (hE : ∀ S, DifferentiableOn ℂ (fun t ↦ b.ExteriorAlgebra.repr (E t) S)
      (univ.pi fun _ ↦ closedBall 0 tx))
    (hB : ∀ t ∈ univ.pi (fun _ : C ↦ closedBall (0 : ℂ) tx), setWeightedCoeffNorm b W (E t) ≤ B)
    {t : C → ℂ} {c c' : C} (hcc : c ≠ c') (htc : ‖t c‖ ≤ tx / 2) (htc' : ‖t c'‖ ≤ tx / 2)
    (ht : ∀ c'', ‖t c''‖ ≤ tx) {D : ℂ → ExteriorAlgebra ℂ M}
    (hD : ∀ z ∈ closedBall (t c') (tx / 2), ∀ S,
      HasDerivAt (fun w ↦ b.ExteriorAlgebra.repr (E (update (update t c' z) c w)) S)
        (b.ExteriorAlgebra.repr (D z) S) (t c))
    (hDd : ∀ S, DifferentiableOn ℂ (fun z ↦ b.ExteriorAlgebra.repr (D z) S)
      (closedBall (t c') (tx / 2)))
    {x : ExteriorAlgebra ℂ M}
    (hx : ∀ S, HasDerivAt (fun z ↦ b.ExteriorAlgebra.repr (D z) S)
      (b.ExteriorAlgebra.repr x S) (t c')) :
    setWeightedCoeffNorm b W x ≤ (2 / tx) ^ 2 * B := by
  have hD1 : ∀ z ∈ closedBall (t c') (tx / 2),
      setWeightedCoeffNorm b W (D z) ≤ 2 / tx * B := by
    intro z hz
    have hzn : ‖z - t c'‖ ≤ tx / 2 := by
      rw [← dist_eq_norm]
      exact mem_closedBall.1 hz
    have hz' : ‖z‖ ≤ tx := by
      calc ‖z‖ = ‖(z - t c') + t c'‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - t c'‖ + ‖t c'‖ := norm_add_le _ _
        _ ≤ tx := by linarith
    have hupd : update t c' z c = t c := update_of_ne hcc z t
    refine setWeightedCoeffNorm_markDeriv_le b hW htx hE hB (t := update t c' z) c
      (by rw [hupd]; exact htc) (fun c'' ↦ ?_) (fun S ↦ ?_)
    · by_cases h : c'' = c'
      · rw [h, update_self]
        exact hz'
      · rw [update_of_ne h]
        exact ht c''
    · rw [hupd]
      exact hD z hz S
  have h := ExteriorAlgebra.setWeightedCoeffNorm_le_div_of_hasDerivAt b hW (half_pos htx) hDd
    hx (fun z hz ↦ hD1 z (sphere_subset_closedBall hz))
  calc setWeightedCoeffNorm b W x ≤ 2 / tx * B / (tx / 2) := h
    _ = (2 / tx) ^ 2 * B := by rw [div_div_eq_mul_div]; ring

/-- **The mixed decay** (QED3.tex 31a47c5 l.18736-18745): with
`𝒟 = e^{-(γ/2)(d₁ + d₂)} + e^{-(γ/2) d₀} (e^{-(γ/2) d₁} + e^{-(γ/2) d₂})` (l.18730-18734), the
triangle inequality through `X⁺`, `d₀ ≤ d₁ + d₂ + M d_M + 2M + 2`, and `ϑ ≤ γ/8`, `ϑ M ≤ 1`, give
`𝒟 e^{-κ d_M} ≤ 2 e^{-ϑ(d₀ - 2M - 2)} (e^{-(γ/4) d₁} + e^{-(γ/4) d₂}) e^{-(κ - 1) d_M}` for
nonnegative distances `d₀, d₁, d₂`, `d_M` and `M, ϑ ≥ 0`. -/
theorem mixedDecay_mul_exp_neg_le {γ ϑ κ M dM d₀ d₁ d₂ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (hd₂ : 0 ≤ d₂) (hdM : 0 ≤ dM) (hM : 0 ≤ M) (hϑ : 0 ≤ ϑ) (hϑγ : ϑ ≤ γ / 8)
    (hϑM : ϑ * M ≤ 1) (htri : d₀ ≤ d₁ + d₂ + M * dM + 2 * M + 2) :
    (Real.exp (-(γ / 2 * (d₁ + d₂))) + Real.exp (-(γ / 2 * d₀)) *
        (Real.exp (-(γ / 2 * d₁)) + Real.exp (-(γ / 2 * d₂)))) * Real.exp (-(κ * dM)) ≤
      2 * Real.exp (-(ϑ * (d₀ - 2 * M - 2))) *
        (Real.exp (-(γ / 4 * d₁)) + Real.exp (-(γ / 4 * d₂))) * Real.exp (-((κ - 1) * dM)) := by
  have hγ : 0 ≤ γ := by linarith
  have h1 : Real.exp (-(γ / 2 * (d₁ + d₂))) * Real.exp (-(κ * dM)) ≤
      Real.exp (-(ϑ * (d₀ - 2 * M - 2))) * Real.exp (-(γ / 4 * d₁)) *
        Real.exp (-((κ - 1) * dM)) := by
    simp only [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h0 : ϑ * (d₀ - 2 * M - 2) ≤ ϑ * (d₁ + d₂ + M * dM) :=
      mul_le_mul_of_nonneg_left (by linarith) hϑ
    have hMd : ϑ * M * dM ≤ dM := by
      have h := mul_le_mul_of_nonneg_right hϑM hdM
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hϑγ hd₁, mul_le_mul_of_nonneg_right hϑγ hd₂,
      mul_nonneg hγ hd₁, mul_nonneg hγ hd₂]
  have h2 : ∀ d : ℝ, 0 ≤ d → Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d)) *
      Real.exp (-(κ * dM)) ≤ Real.exp (-(ϑ * (d₀ - 2 * M - 2))) * Real.exp (-(γ / 4 * d)) *
        Real.exp (-((κ - 1) * dM)) := by
    intro d hd
    simp only [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_right hϑγ hd₀, mul_nonneg hγ hd₀, mul_nonneg hγ hd,
      mul_nonneg hϑ hM]
  have hA : 0 ≤ Real.exp (-(ϑ * (d₀ - 2 * M - 2))) * Real.exp (-(γ / 4 * d₂)) *
      Real.exp (-((κ - 1) * dM)) := by positivity
  have h21 := h2 d₁ hd₁
  have h22 := h2 d₂ hd₂
  calc (Real.exp (-(γ / 2 * (d₁ + d₂))) + Real.exp (-(γ / 2 * d₀)) *
        (Real.exp (-(γ / 2 * d₁)) + Real.exp (-(γ / 2 * d₂)))) * Real.exp (-(κ * dM))
      = Real.exp (-(γ / 2 * (d₁ + d₂))) * Real.exp (-(κ * dM)) +
        Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₁)) * Real.exp (-(κ * dM)) +
        Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₂)) * Real.exp (-(κ * dM)) := by ring
    _ ≤ _ := by linarith [h1, h21, h22, hA]

end AbelianGauge
