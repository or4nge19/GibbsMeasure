/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TorusHessianMatrixGaugeDirection

/-!
# The matrix `𝒦 = H D` is local and bounded by the current

T. Bałaban, CMP 99 (1985), 389, (3.116)–(3.117), pp. 418–419: the linear half of (3.117) pairs
the cross term `c⁽¹⁾` of the gauge chart with the current `J = D* η⁻² Im ∂U` (at `η = 1`); the
print bounds the error terms through `J` ("the function `J` ... is small, if `U` satisfies the
condition (3.36)", p. 419). Here every object is on all links and plaquettes of the torus
`(ℤ/n)^ι` (the print's operators are on a domain with Dirichlet conditions, p. 417).

* `fderiv_plaquetteAction_selfAdjointPart_gaugeChartCross`: **the first variation at the cross
  term is the current pairing**, `S′(0)(c⁽¹⁾(Y, ω)) = ∑_l τ (c⁽¹⁾(Y, ω)(l) J(l))`, for a trace
  `τ` with `τ (a⋆) = τ a` and a projection `proj` in `J` that commutators do not see;
* `torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_eq_zero`: **`𝒦` is local**, its
  entry at the link `l` and the site `x` vanishes unless `x` is an end of `l`;
* `norm_torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_le`: **`𝒦` is bounded by
  the current at the link**, `‖𝒦_{(l, c), (x, a)}‖ ≤ 2 ‖τ‖ ‖b_c‖ ‖b_a‖ ‖J(l)‖`.
-/

@[expose] public section

open Complex Finset Matrix

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]

section Action

variable {X : Type*} [Fintype X] [AddCommGroup X] (e : ι → X)

/-- **The first variation at the cross term is the current pairing** (T. Bałaban, CMP 99 (1985),
389, (3.116)–(3.117), pp. 418–419, at `η = 1`; the source's operator is on a domain with
Dirichlet conditions, p. 417, here all plaquettes of a finite lattice): for a trace `τ` with
`τ (a⋆) = τ a` and a projection `proj` that commutators do not see (`proj = id` for `U(n)`),
`S′(0)(c⁽¹⁾(Y, ω)) = ∑_l τ (c⁽¹⁾(Y, ω)(l) J(l))`, `S(Z) = ∑_p τ (1 - U_p (exp (i Z) W))`,
`c⁽¹⁾` the cross term of (3.116) (`gaugeChartCross`) and `J = current e proj 1 W`. -/
theorem fderiv_plaquetteAction_selfAdjointPart_gaugeChartCross (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hτs : ∀ a, τ (star a) = τ a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A)
    (ω : X → selfAdjoint A) :
    fderiv ℝ (fun Z ↦ plaquetteAction e τ univ (twistField W Z)) 0
        (fun l ↦ selfAdjointPart ℝ (gaugeChartCross e W (fun l ↦ (Y l : A))
          (fun x ↦ (ω x : A)) l)) =
      ∑ l, τ (gaugeChartCross e W (fun l ↦ (Y l : A)) (fun x ↦ (ω x : A)) l *
        current e proj 1 W l) := by
  obtain ⟨K, hK⟩ : ∃ K : LatticeLink X ι → selfAdjoint A, K = fun l ↦ selfAdjointPart ℝ
      (gaugeChartCross e W (fun l ↦ (Y l : A)) (fun x ↦ (ω x : A)) l) := ⟨_, rfl⟩
  rw [← hK]
  have hKc (l : LatticeLink X ι) :
      (K l : A) = gaugeChartCross e W (fun l ↦ (Y l : A)) (fun x ↦ (ω x : A)) l := by
    rw [hK]
    exact (isSelfAdjoint_gaugeChartCross e W Y ω l).coe_selfAdjointPart_apply ℝ
  have hsmul (c : ℂ) (u y : A) : c • ⁅u, y⁆ = ⁅c • u, y⁆ := by
    simp only [Ring.lie_def, smul_sub, smul_mul_assoc, mul_smul_comm]
  have hKp (l : LatticeLink X ι) (z : A) : τ ((K l : A) * proj z) = τ ((K l : A) * z) := by
    rw [hKc, gaugeChartCross, hsmul]
    exact hproj _ _ z
  have hF := (analyticAt_plaquetteAction_twistField e τ univ W 0).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ t • K) K 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const K
  have h₁ := (hF.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique
    (hasDerivAt_plaquetteAction_twistField_current e τ hτ hτs proj one_ne_zero W K hKp)
  rw [h₁, one_pow, one_mul]
  exact sum_congr rfl fun l _ ↦ by rw [hKc]

end Action

variable {n : ℕ} [NeZero n]

/-- **`𝒦` is local** (T. Bałaban, CMP 99 (1985), 389, (3.116)–(3.117), pp. 418–419; the
source's operator is on a domain with Dirichlet conditions, p. 417, here all links and
plaquettes of the torus): the entry of `𝒦 = H D` (`D` the covariant differences at `Ad W`) at the
row `(l, c)` and the column `(x, a)` vanishes unless `x` is an end of `l`, at every background:
`c⁽¹⁾(δ_l b_c, δ_x b_a)` is supported on `l` and sees `δ_x` only at the ends of `l`. -/
theorem torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_eq_zero
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (W : LatticeLink (ι → ZMod n) ι → unitary A) {p : ((ι → ZMod n) × ι) × κ}
    {g : (ι → ZMod n) × κ} (h₁ : p.1.1 ≠ g.1) (h₂ : p.1.1 + Pi.single p.1.2 1 ≠ g.1) :
    (torusHessianMatrix b τ W *
        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))) p g = 0 := by
  rw [torusHessianMatrix_mul_torusDiffMatrix_adjointColour b hτ hb W, of_apply]
  have h0 : (fun l ↦ selfAdjointPart ℝ (gaugeChartCross (Pi.single · 1) W
      (fun l ↦ ((Pi.single (⟨p.1.1, p.1.2⟩ : LatticeLink (ι → ZMod n) ι) (b p.2) :
        LatticeLink (ι → ZMod n) ι → selfAdjoint A) l : A))
      (fun x ↦ ((Pi.single g.1 (b g.2) : (ι → ZMod n) → selfAdjoint A) x : A)) l)) = 0 := by
    funext l
    have hc : gaugeChartCross (Pi.single · 1) W
        (fun l ↦ ((Pi.single (⟨p.1.1, p.1.2⟩ : LatticeLink (ι → ZMod n) ι) (b p.2) :
          LatticeLink (ι → ZMod n) ι → selfAdjoint A) l : A))
        (fun x ↦ ((Pi.single g.1 (b g.2) : (ι → ZMod n) → selfAdjoint A) x : A)) l = 0 := by
      by_cases hl : l = ⟨p.1.1, p.1.2⟩
      · subst hl
        simp [gaugeChartCross, Ring.lie_def, Pi.single_eq_of_ne h₁, Pi.single_eq_of_ne h₂]
      · simp [gaugeChartCross, Ring.lie_def, Pi.single_eq_of_ne hl]
    simp only [hc, map_zero, Pi.zero_apply]
  rw [h0, map_zero, Complex.ofReal_zero]

/-- **`𝒦` is bounded by the current at the link** (T. Bałaban, CMP 99 (1985), 389,
(3.116)–(3.117), pp. 418–419, at `η = 1`; the source's operator is on a domain with Dirichlet
conditions, p. 417, here all links and plaquettes of the torus): for a trace `τ` with
`τ (a⋆) = τ a`, `b` orthonormal for `τ` and a projection `proj` that commutators do not see, the
entry of `𝒦 = H D` at the row `(l, c)` and the column `(x, a)` is at most
`2 ‖τ‖ ‖b_c‖ ‖b_a‖ ‖J(l)‖`, `J = current e proj 1 W`, at every background. -/
theorem norm_torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_le
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    (W : LatticeLink (ι → ZMod n) ι → unitary A) (p : ((ι → ZMod n) × ι) × κ)
    (g : (ι → ZMod n) × κ) :
    ‖(torusHessianMatrix b τ W *
        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))) p g‖ ≤
      2 * ‖τ‖ * ‖(b p.2 : A)‖ * ‖(b g.2 : A)‖ *
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W ⟨p.1.1, p.1.2⟩‖ := by
  rw [torusHessianMatrix_mul_torusDiffMatrix_adjointColour b hτ hb W, of_apply,
    Complex.norm_real, Real.norm_eq_abs,
    fderiv_plaquetteAction_selfAdjointPart_gaugeChartCross (Pi.single · 1) τ hτ hτs proj hproj W
      (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single g.1 (b g.2)),
    sum_trace_gaugeChartCross_mul τ hτ, Finset.sum_eq_single (⟨p.1.1, p.1.2⟩ : LatticeLink _ ι)]
  · simp only [Pi.single_eq_same]
    have hω (x : ι → ZMod n) :
        ‖((Pi.single g.1 (b g.2) : (ι → ZMod n) → selfAdjoint A) x : A)‖ ≤ ‖(b g.2 : A)‖ := by
      by_cases hx : x = g.1
      · rw [hx, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hx]
        simp
    set J := current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W
    set y := currentLinkInsertion (Pi.single · 1) W J
      (fun x ↦ ((Pi.single g.1 (b g.2) : (ι → ZMod n) → selfAdjoint A) x : A)) ⟨p.1.1, p.1.2⟩
      with hy
    have hk : ‖y‖ ≤ 2 * ‖(b g.2 : A)‖ * ‖J ⟨p.1.1, p.1.2⟩‖ :=
      norm_currentLinkInsertion_le_of_le (Pi.single · 1) W J _ hω ⟨p.1.1, p.1.2⟩
    have h1 : |τ ((b p.2 : A) * y)| ≤ ‖τ‖ * (‖(b p.2 : A)‖ * ‖y‖) := by
      rw [← Real.norm_eq_abs]
      exact (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    refine h1.trans (le_of_le_of_eq (b := ‖τ‖ * (‖(b p.2 : A)‖ *
      (2 * ‖(b g.2 : A)‖ * ‖J ⟨p.1.1, p.1.2⟩‖))) (by gcongr) (by ring))
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · exact fun h ↦ absurd (mem_univ _) h

end LatticeGauge
