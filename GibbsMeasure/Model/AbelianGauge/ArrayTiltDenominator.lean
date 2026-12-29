/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ArrayTiltedLaw

/-!
# The denominator of the tilted functional

The normalizing denominator of the tilted functional `μᵗ(G) = Z[e^{tV} G] / Z[e^{tV}]` is bounded
below through the positive bosonic measure alone ([LP1, eq:diag-tilt-denominator]): for a real
character expression `V` with `|V| ≤ K` and `t ≥ 0`, for the Pauli doubling `γ = diag(σ, -σ)`,

`Z[e^{tV}] ≥ e^{-tK} Z[1] > 0`

in the order of `ℂ` (`chamberFunctional_one_pos`, `exp_neg_mul_chamberFunctional_one_le`): both
sides are real and positive. It makes no positivity assertion about a Grassmann integrand. A
character expression is bounded by its coefficient sum (`AddMonoidAlgebra.norm_map_lift_le` at the
evaluation), and the whole-torus array tilt by the number of copies times the coefficient sum of
the array (`AffineSignedPerm.norm_lift_arrayTilt_le`): LP1's `K = Nᵢ |O|₁`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.3, eq:diag-tilt-denominator.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm RandomField
open scoped ComplexOrder


namespace AffineSignedPerm

variable {ι α : Type*} [LinearOrder ι] [Fintype ι] {nf : α → ι → ℤ} {A : α → ℤ} {W : ℤ}
  {p : α → ℤ} [Fintype (torusWallGroup nf A W p)]

/-- **The whole-torus array tilt is bounded by the number of copies times the coefficient sum of
the array**: `|V| ≤ N |O|₁`. -/
theorem norm_lift_arrayTilt_le (k : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ))
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice nf p) ι k → ℝ) :
    ‖AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom (arrayTilt nf A W p k cO) u‖ ≤
      Fintype.card (torusWallGroup nf A W p) * AddMonoidAlgebra.l1Norm cO := by
  rw [lift_arrayTilt_apply, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  have h := AddMonoidAlgebra.norm_map_lift_le RandomField.charMonoidHom
    (BoundedContinuousFunction.evalCLM ℂ (periodicExtension QuotientAddGroup.mk k
      (torusAct k q u))) cO (M := 1) fun β _ ↦ (RandomField.norm_char_apply _ _).le
  rwa [mul_one] at h

end AffineSignedPerm

namespace AbelianGauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {t : Type*}
  [DecidableEq t] [Fintype t] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × (t ⊕ t))]
  (p : (Fin (n + 1) → ℤ) →+ X) {σ : Fin (n + 1) → Matrix t t ℂ} (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- **The partition function of the Pauli doubling is positive**: it is the total mass of the
photon–fermion weight, a positive real. -/
theorem chamberFunctional_one_pos (hσ : ∀ μ, (σ μ).IsHermitian) (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) :
    0 < chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r 1 := by
  have h : (1 : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2 → ℂ)) =
      fun _ ↦ algebraMap ℂ _ 1 := funext fun _ ↦ (map_one _).symm
  rw [h, chamberFunctional_algebraMap_fromBlocks p w ρ M τ r hσ]
  simp only [mul_one]
  rw [integral_complex_ofReal]
  exact Complex.zero_lt_real.2 (integral_photonFermionWeight_pos p σ w ρ M τ hr hσσ hw hρ)

theorem chamberFunctional_one_ne_zero (hσ : ∀ μ, (σ μ).IsHermitian) (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) :
    chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r 1 ≠ 0 :=
  (chamberFunctional_one_pos p w ρ M τ hσ hr hσσ hw hρ).ne'

/-- **The denominator of the tilted functional** ([LP1, eq:diag-tilt-denominator]): for a real
character expression `V` with `|V| ≤ K` and `s ≥ 0`, `e^{-sK} Z[1] ≤ Z[e^{sV}]` in the order of `ℂ`,
both sides real and positive. Only the positive bosonic measure enters:
`Z[e^{sV}] = Z[1] ∫ e^{sV ∘ F} d𝒫` with the chamber law `𝒫` a probability measure. -/
theorem exp_neg_mul_chamberFunctional_one_le (hσ : ∀ μ, (σ μ).IsHermitian) (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ))
    {V : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℝ}
    (hV : ∀ F, AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV F = V F) {K : ℝ}
    (hK : ∀ F, |V F| ≤ K) {s : ℝ} (hs : 0 ≤ s) :
    (Real.exp (-(s * K)) : ℂ) *
        chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r 1 ≤
      chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r (fun c ↦
        NormedSpace.exp ((s : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV)
          (fieldStrength _ r 1 c) • 1) := by
  have hVc : Continuous V := by
    have h : V = fun F ↦ (AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV F).re :=
      funext fun F ↦ by rw [hV, Complex.ofReal_re]
    rw [h]
    exact Complex.continuous_re.comp (BoundedContinuousFunction.continuous _)
  have hden : (fun c ↦ NormedSpace.exp ((s : ℂ) • AddMonoidAlgebra.lift ℂ _ _
      RandomField.charMonoidHom cV) (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c) •
        (1 : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2 → ℂ))) =
      fun c ↦ algebraMap ℂ _ ((Real.exp (s * V (fieldStrength _ r 1 c)) : ℝ) : ℂ) :=
    funext fun c ↦ by
      rw [BoundedContinuousFunction.exp_apply, BoundedContinuousFunction.smul_apply, hV,
        smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_exp, Algebra.smul_def, mul_one]
  have hZ1 := chamberFunctional_one_pos p w ρ M τ hσ hr hσσ hw hρ
  have hP := isProbabilityMeasure_chamberLaw p σ w ρ M τ hr hσσ hw hρ
  set g : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℝ :=
    fun c ↦ Real.exp (s * V (fieldStrength _ r 1 c))
  have hgm : Measurable g :=
    Real.measurable_exp.comp (measurable_const.mul (hVc.measurable.comp measurable_fieldStrength))
  have hgle : ∀ c, Real.exp (-(s * K)) ≤ g c := fun c ↦ by
    have h1 := (abs_le.1 (hK (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c))).1
    exact Real.exp_le_exp.2 (by nlinarith)
  have hgint : Integrable g (chamberLaw p σ w ρ M τ r) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable (Real.exp (s * K))
      (Filter.Eventually.of_forall fun c ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hK _)) hs)
  have hint : Real.exp (-(s * K)) ≤ ∫ c, g c ∂chamberLaw p σ w ρ M τ r := by
    have h := integral_mono (integrable_const (Real.exp (-(s * K)))) hgint hgle
    rwa [integral_const, probReal_univ, one_smul] at h
  have e := integral_chamberLaw_eq_chamberFunctional_div p w ρ M τ r hσ (fun c ↦ (g c : ℂ))
  rw [integral_complex_ofReal, eq_div_iff hZ1.ne'] at e
  rw [hden, ← e]
  exact mul_le_mul_of_nonneg_right (Complex.real_le_real.2 hint) hZ1.le

/-- **The tilted partition function is positive**: `0 < Z[e^{sV}]`. -/
theorem chamberFunctional_exp_pos (hσ : ∀ μ, (σ μ).IsHermitian) (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ))
    {V : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℝ}
    (hV : ∀ F, AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV F = V F) {K : ℝ}
    (hK : ∀ F, |V F| ≤ K) {s : ℝ} (hs : 0 ≤ s) :
    0 < chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r (fun c ↦
        NormedSpace.exp ((s : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV)
          (fieldStrength _ r 1 c) • 1) :=
  (mul_pos (Complex.zero_lt_real.2 (Real.exp_pos _))
    (chamberFunctional_one_pos p w ρ M τ hσ hr hσσ hw hρ)).trans_le
      (exp_neg_mul_chamberFunctional_one_le p w ρ M τ hσ hr hσσ hw hρ cV hV hK hs)

end AbelianGauge
