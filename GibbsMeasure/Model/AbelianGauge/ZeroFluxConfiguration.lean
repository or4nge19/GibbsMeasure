/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ZeroFlux
public import GibbsMeasure.Model.AbelianGauge.FluxSector

/-!
# The zero-flux sector as an integral over the configurations

The configuration integral of an abelian lattice gauge field (`AbelianGauge.Measure`, [Q] (2.4))
restricted to the configurations of zero flux sector (`AbelianGauge.fluxSector`) is the box sum
over the closed integer fluxes of zero period, and that sum converges absolutely
([RR1] §3.3, "Both sides converge absolutely"). With the unfolding of
`Model/AbelianGauge/ZeroFlux.lean` this gives [RR1] eq:external-zero-unfolding in the form
`Z_n^{(0)}[Φ] = ∫_{Conf} 1{w(c) = 0} Φ(F) e^{-‖F‖²/2} W(c)`.

* **Gaussian integrability, any width**
  (`AbelianGauge.lintegral_exp_neg_mul_sum_sq_fieldStrength_le`):
  `∫ e^{-ε ‖F‖²} ≤ r^{#k-cells} (2 + √(π/ε) / r)^{#(k+1)-cells}` for `ε > 0`, `r > 0`
  ([RR1] §3.3, `C_q(ε)`); a function bounded by a multiple of `e^{-ε ‖F‖²}` is integrable
  (`AbelianGauge.integrable_of_norm_le_exp_neg_mul_sum_sq_fieldStrength`).
* **The zero-flux sector as a box sum**
  (`AbelianGauge.integral_indicator_fluxSector_eq_tsum`): for integrable `Ψ`,
  `∫_{Conf} 1{w(c) = 0} Ψ(c) = ∑_{z closed, w(z) = 0} ∫_{[0, r)^{k-cells}} Ψ(A, z) dA`.
* **Absolute convergence** (`AbelianGauge.tsum_lintegral_enorm_fluxSector_lt_top`,
  `AbelianGauge.summable_integral_norm_fluxSector`): the series of absolute box integrals over
  the zero-flux sector converges.
* **The photon weight** (`AbelianGauge.integral_indicator_fluxSector_eq_harmonicAverage`): for
  `Ψ(c) = Φ(F(c)) e^{-‖F(c)‖²/2} W(phase c)` on the three-dimensional product torus, with `Φ`
  measurable, `‖Φ u‖ ≤ C e^{C ‖u‖}`, and `W` a bounded measurable function of the link phases
  `A mod r` invariant under real gauge transformations,
  `∫_{Conf} 1{w(c) = 0} Ψ(c) = r^{V+2} (det′Δ₀)^{1/2} ∫_{[-π, π]³} dθ/(2π)³
    ∫_F Φ(d f y) e^{-‖d f y‖²/2} W(phase (f y + H_θ)) dy`
  for every linear isometry `f` from a Euclidean space onto the transverse cochains. The weight
  `W` is a function of the phases, so its invariance under `A ↦ A + r m` is automatic; the
  chamber determinant `det (D^ch[q A] + μ)` has this shape ([RR1]
  eq:external-determinant-invariances).

## References

* [RR1] *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), §3.3.
* [Q] the comprehensive edition, (2.4)–(2.6).
-/

@[expose] public section

open MeasureTheory CubicalCochain Set Real
open scoped ENNReal

namespace AbelianGauge

/-! ### Gaussian integrability of the field strength at any width -/

section Gaussian

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ}

omit [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] in
/-- **The flux sum at fixed background, width `ε`**: for real `a` on a finite set of cells and
distinct integer cochains `v z`, `∑_z e^{-ε ∑_σ (a σ + r v z σ)²} ≤ (2 + √(π/ε) / r)^{#cells}`. -/
theorem tsum_ofReal_exp_neg_mul_sum_add_mul_sq_le {κ ζ : Type*} [Fintype κ] {ε : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (a : κ → ℝ) {v : ζ → κ → ℤ} (hv : Function.Injective v) :
    ∑' z, ENNReal.ofReal (exp (-(ε * ∑ σ, (a σ + r * (v z σ : ℝ)) ^ 2))) ≤
      ENNReal.ofReal (2 + √(π / ε) / r) ^ Fintype.card κ := by
  have hprod : ∀ w : κ → ℤ, ENNReal.ofReal (exp (-(ε * ∑ σ, (a σ + r * (w σ : ℝ)) ^ 2))) =
      ∏ σ, ENNReal.ofReal (exp (-ε * (a σ + r * (w σ : ℝ)) ^ 2)) := fun w ↦ by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (exp_pos _).le, ← exp_sum]
    congr 2
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp only [neg_mul]
  calc ∑' z, ENNReal.ofReal (exp (-(ε * ∑ σ, (a σ + r * (v z σ : ℝ)) ^ 2)))
      ≤ ∑' w : κ → ℤ, ENNReal.ofReal (exp (-(ε * ∑ σ, (a σ + r * (w σ : ℝ)) ^ 2))) :=
        ENNReal.tsum_comp_le_tsum_of_injective hv fun w : κ → ℤ ↦
          ENNReal.ofReal (exp (-(ε * ∑ σ, (a σ + r * (w σ : ℝ)) ^ 2)))
    _ = ∑' w : κ → ℤ, ∏ σ, ENNReal.ofReal (exp (-ε * (a σ + r * (w σ : ℝ)) ^ 2)) := by
        simp only [hprod]
    _ ≤ ∏ σ, ∑' j : ℤ, ENNReal.ofReal (exp (-ε * (a σ + r * j) ^ 2)) :=
        ENNReal.tsum_pi_prod_le_prod_tsum fun σ (j : ℤ) ↦
          ENNReal.ofReal (exp (-ε * (a σ + r * j) ^ 2))
    _ ≤ ∏ _σ : κ, ENNReal.ofReal (2 + √(π / ε) / r) := Finset.prod_le_prod fun σ _ ↦
        ENNReal.tsum_ofReal_exp_neg_mul_add_mul_intCast_sq_le hε hr (a σ)
    _ = ENNReal.ofReal (2 + √(π / ε) / r) ^ Fintype.card κ := by
        rw [Finset.prod_const, Finset.card_univ]

theorem measurable_exp_neg_mul_sum_sq_fieldStrength (ε : ℝ) :
    Measurable fun c : Configuration e r k ↦ exp (-(ε * ∑ σ, fieldStrength e r k c σ ^ 2)) :=
  measurable_exp.comp ((measurable_const.mul (Finset.measurable_sum _ fun σ _ ↦
    ((measurable_pi_apply σ).comp measurable_fieldStrength).pow_const 2)).neg)

/-- **The Gaussian weight of width `ε`**:
`∫ e^{-ε ‖F‖²} ≤ r^{#k-cells} (2 + √(π/ε) / r)^{#(k+1)-cells}`. -/
theorem lintegral_exp_neg_mul_sum_sq_fieldStrength_le {ε : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∫⁻ c : Configuration e r k,
        ENNReal.ofReal (exp (-(ε * ∑ σ, fieldStrength e r k c σ ^ 2))) ≤
      ENNReal.ofReal r ^ Fintype.card (CubicalCell X ι k) *
        ENNReal.ofReal (2 + √(π / ε) / r) ^ Fintype.card (CubicalCell X ι (k + 1)) := by
  have hΦ : Measurable fun c : Configuration e r k ↦
      ENNReal.ofReal (exp (-(ε * ∑ σ, fieldStrength e r k c σ ^ 2))) :=
    ENNReal.measurable_ofReal.comp (measurable_exp_neg_mul_sum_sq_fieldStrength ε)
  rw [lintegral_eq_tsum hΦ]
  calc ∑' z : cocycles ℤ e (k + 1), ∫⁻ (A : CubicalCell X ι k → ℝ) in univ.pi fun _ ↦ Ico 0 r,
        ENNReal.ofReal (exp (-(ε * ∑ σ,
          fieldStrength e r k ((A, z) : Configuration e r k) σ ^ 2)))
      = ∫⁻ (A : CubicalCell X ι k → ℝ) in univ.pi fun _ ↦ Ico 0 r, ∑' z : cocycles ℤ e (k + 1),
        ENNReal.ofReal (exp (-(ε * ∑ σ,
          fieldStrength e r k ((A, z) : Configuration e r k) σ ^ 2))) :=
        (lintegral_tsum fun z ↦
          (hΦ.comp (measurable_mk.comp measurable_prodMk_right)).aemeasurable).symm
    _ ≤ ∫⁻ _ in univ.pi fun _ ↦ Ico 0 r,
          ENNReal.ofReal (2 + √(π / ε) / r) ^ Fintype.card (CubicalCell X ι (k + 1)) := by
        refine lintegral_mono fun A ↦ ?_
        simp only [fieldStrength_mk, Pi.add_apply]
        exact tsum_ofReal_exp_neg_mul_sum_add_mul_sq_le hε hr (coboundary e k A)
          Subtype.val_injective
    _ = ENNReal.ofReal r ^ Fintype.card (CubicalCell X ι k) *
          ENNReal.ofReal (2 + √(π / ε) / r) ^ Fintype.card (CubicalCell X ι (k + 1)) := by
        rw [setLIntegral_const, Real.volume_pi_Ico, mul_comm]
        simp only [sub_zero, Finset.prod_const, Finset.card_univ]

theorem integrable_exp_neg_mul_sum_sq_fieldStrength {ε : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    Integrable fun c : Configuration e r k ↦ exp (-(ε * ∑ σ, fieldStrength e r k c σ ^ 2)) := by
  refine ⟨(measurable_exp_neg_mul_sum_sq_fieldStrength ε).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (exp_pos _).le)]
  exact (lintegral_exp_neg_mul_sum_sq_fieldStrength_le hε hr).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))

/-- A function on the configurations bounded by a multiple of `e^{-ε ‖F‖²}` is integrable. -/
theorem integrable_of_norm_le_exp_neg_mul_sum_sq_fieldStrength {E : Type*}
    [NormedAddCommGroup E] {Ψ : Configuration e r k → E} (hΨ : AEStronglyMeasurable Ψ)
    {ε C : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hle : ∀ c, ‖Ψ c‖ ≤ C * exp (-(ε * ∑ σ, fieldStrength e r k c σ ^ 2))) :
    Integrable Ψ :=
  ((integrable_exp_neg_mul_sum_sq_fieldStrength hε hr).const_mul C).mono' hΨ
    (ae_of_all _ hle)

end Gaussian

/-! ### The zero-flux sector of the product torus -/

section ZeroSector

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {n : ι → ℕ} [∀ i, NeZero (n i)] {r : ℝ}
  {k : ℕ}

theorem measurableSet_fluxSector_eq_zero :
    MeasurableSet {c : Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k |
      fluxSector n r k c = 0} := by
  refine measurableSet_quotient.2 ?_
  have h : (QuotientAddGroup.mk : (CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) ×
      cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1) →
        Configuration _ r k) ⁻¹' {c | fluxSector n r k c = 0} =
      univ ×ˢ {z : cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1) |
        periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) = 0} := by
    ext ⟨A, z⟩
    simp
  change MeasurableSet (QuotientAddGroup.mk ⁻¹' _)
  rw [h]
  exact MeasurableSet.univ.prod (MeasurableSet.of_discrete)

/-- **The zero-flux sector as a box sum**: for an integrable `Ψ` on the configurations,
`∫ 1{w(c) = 0} Ψ(c) = ∑_{z closed, w(z) = 0} ∫_{[0, r)^{k-cells}} Ψ(A, z) dA`. -/
theorem integral_indicator_fluxSector_eq_tsum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {Ψ : Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k → E}
    (hΨ : Integrable Ψ) :
    ∫ c, {c | fluxSector n r k c = 0}.indicator Ψ c =
      ∑' z : {z : cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1) //
          periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) = 0},
        ∫ (A : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) in univ.pi fun _ ↦ Ico 0 r,
          Ψ ((A, z.1) : Configuration _ r k) := by
  rw [integral_eq_tsum (hΨ.indicator measurableSet_fluxSector_eq_zero)]
  refine (tsum_congr fun z ↦ ?_).trans (tsum_subtype
    {z : cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1) |
      periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) = 0}
    fun z ↦ ∫ (A : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) in univ.pi fun _ ↦ Ico 0 r,
      Ψ ((A, z) : Configuration _ r k)).symm
  by_cases hz : periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) = 0
  · rw [indicator_of_mem (by exact hz)]
    refine integral_congr_ae (ae_of_all _ fun A ↦ ?_)
    exact indicator_of_mem (by simpa using hz) _
  · rw [indicator_of_notMem (by exact hz)]
    refine (integral_congr_ae (ae_of_all _ fun A ↦ ?_)).trans (integral_zero _ _)
    exact indicator_of_notMem (by simpa using hz) _

/-- **Absolute convergence of the zero-flux box sum**: for integrable `Ψ`,
`∑_{z closed, w(z) = 0} ∫_{[0, r)^{k-cells}} ‖Ψ(A, z)‖ dA < ∞`. -/
theorem tsum_lintegral_enorm_fluxSector_lt_top {E : Type*} [NormedAddCommGroup E]
    {Ψ : Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k → E}
    (hΨ : Integrable Ψ) (hΨm : StronglyMeasurable Ψ) :
    ∑' z : {z : cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1) //
        periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) = 0},
      ∫⁻ (A : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) in univ.pi fun _ ↦ Ico 0 r,
        ‖Ψ ((A, z.1) : Configuration _ r k)‖ₑ < ∞ := by
  refine lt_of_le_of_lt (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun z : cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1) ↦
      ∫⁻ (A : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) in univ.pi fun _ ↦ Ico 0 r,
        ‖Ψ ((A, z) : Configuration _ r k)‖ₑ)) ?_
  rw [← lintegral_eq_tsum hΨm.enorm]
  exact hΨ.2

/-- **Absolute convergence of the zero-flux box sum**, real form: the absolute box integrals
are summable. -/
theorem summable_integral_norm_fluxSector {E : Type*} [NormedAddCommGroup E]
    {Ψ : Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k → E}
    (hΨ : Integrable Ψ) (hΨm : StronglyMeasurable Ψ) :
    Summable fun z : {z : cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1) //
        periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) = 0} ↦
      ∫ (A : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) in univ.pi fun _ ↦ Ico 0 r,
        ‖Ψ ((A, z.1) : Configuration _ r k)‖ := by
  have hm : ∀ z : cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1),
      StronglyMeasurable fun A : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ ↦
        Ψ ((A, z) : Configuration _ r k) := fun z ↦
    hΨm.comp_measurable (measurable_mk.comp measurable_prodMk_right)
  refine (ENNReal.summable_toReal (tsum_lintegral_enorm_fluxSector_lt_top hΨ hΨm).ne).congr
    fun z ↦ ?_
  rw [integral_norm_eq_lintegral_enorm (hm z.1).aestronglyMeasurable]

end ZeroSector

/-! ### The photon weight -/

section Photon

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {n : ι → ℕ} [∀ i, NeZero (n i)] {r : ℝ}

omit [∀ i, NeZero (n i)] in
theorem measurable_phase_one :
    Measurable (phase (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r 1) := by
  refine measurable_from_quotient.2 ?_
  change Measurable fun p : (CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ) ×
      cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (1 + 1) ↦
    fun b ↦ (p.1 b : AddCircle r)
  exact measurable_pi_iff.2 fun b ↦ AddCircle.measurable_mk'.comp
    ((measurable_pi_apply b).comp measurable_fst)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **[RR1] eq:external-zero-unfolding as a configuration integral**: on the three-dimensional
product torus with `V` sites, for `Φ` measurable with `‖Φ u‖ ≤ C e^{C ‖u‖}` and `W` a bounded
measurable function of the link phases invariant under real gauge transformations, the zero-flux
part of `∫ Φ(F) e^{-‖F‖²/2} W(phase)` is
`r^{V+2} (det′Δ₀)^{1/2} ∫_{[-π, π]³} dθ/(2π)³ ∫_F Φ(d f y) e^{-‖d f y‖²/2} W(f y + H_θ mod r) dy`
for every linear isometry `f` from a Euclidean space `F` onto the transverse cochains. -/
theorem integral_indicator_fluxSector_eq_harmonicAverage (hι : Fintype.card ι = 3)
    (hr : 0 < r) {Φ : (CubicalCell (∀ i, ZMod (n i)) ι 2 → ℝ) → ℂ} (hΦm : Measurable Φ) {C : ℝ}
    (hΦ : ∀ u, ‖Φ u‖ ≤ C * Real.exp (C * √(∑ p, u p ^ 2)))
    {W : (CubicalCell (∀ i, ZMod (n i)) ι 1 → AddCircle r) → ℂ} (hWm : Measurable W) {M : ℝ}
    (hW : ∀ a, ‖W a‖ ≤ M)
    (hWd : ∀ a (χ : CubicalCell (∀ i, ZMod (n i)) ι 0 → ℝ),
      W (a + fun b ↦ ((coboundary (R := ℝ) (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0
        χ b : ℝ) : AddCircle r)) = W a)
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell (∀ i, ZMod (n i)) ι 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1,
      ∑ c, u c * x.ofLp c = 0) :
    ∫ c, {c | fluxSector n r 1 c = 0}.indicator (fun c ↦
        Φ (fieldStrength _ r 1 c) *
          (Real.exp (-(∑ p, fieldStrength _ r 1 c p ^ 2) / 2) : ℂ) * W (phase _ r 1 c)) c =
      (r ^ (Fintype.card (∀ i, ZMod (n i)) + 2) *
          √(scalarReducedDet (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))))) •
        ∫ θ in univ.pi fun _ : ι ↦ Icc (-π) π, ((2 * π) ^ 3)⁻¹ • ∫ y,
          Φ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp) *
            (Real.exp (-(∑ p, coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1
              (f y).ofLp p ^ 2) / 2) : ℂ) *
            W (fun b ↦ (((f y).ofLp + twistConnection n r θ) b : AddCircle r)) := by
  set e₀ : ι → ∀ i, ZMod (n i) := fun i ↦ Pi.single i 1
  set Ψ : Configuration e₀ r 1 → ℂ := fun c ↦ Φ (fieldStrength _ r 1 c) *
    (Real.exp (-(∑ p, fieldStrength _ r 1 c p ^ 2) / 2) : ℂ) * W (phase _ r 1 c)
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hΦ 0)
    by_contra hc
    push Not at hc
    nlinarith [Real.exp_pos (C * √(∑ p, (0 : CubicalCell (∀ i, ZMod (n i)) ι 2 → ℝ) p ^ 2))]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hW 0)
  have hΨm : Measurable Ψ := by
    have hF := measurable_fieldStrength (e := e₀) (r := r) (k := 1)
    refine ((hΦm.comp hF).mul (Complex.measurable_ofReal.comp
      (Real.measurable_exp.comp ((Finset.measurable_sum _ fun σ _ ↦
        ((measurable_pi_apply σ).comp hF).pow_const 2).neg.div_const 2)))).mul
      (hWm.comp measurable_phase_one)
  have hΨ : Integrable Ψ := by
    refine integrable_of_norm_le_exp_neg_mul_sum_sq_fieldStrength (ε := 1 / 4)
      (C := C * Real.exp (C ^ 2) * M) hΨm.aestronglyMeasurable (by norm_num) hr fun c ↦ ?_
    set S := ∑ p, fieldStrength e₀ r 1 c p ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS
    simp only [Ψ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖Φ (fieldStrength e₀ r 1 c)‖ * Real.exp (-S / 2) * ‖W (phase e₀ r 1 c)‖
        ≤ C * Real.exp (C * √S) * Real.exp (-S / 2) * M := by
          gcongr
          · exact hΦ _
          · exact hW _
      _ = C * M * Real.exp (C * √S - S / 2) := by
          rw [sub_eq_add_neg, Real.exp_add, neg_div]
          ring
      _ ≤ C * M * Real.exp (C ^ 2 - S / 4) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [sq_nonneg (√S / 2 - C)]))
            (mul_nonneg hC hM)
      _ = C * Real.exp (C ^ 2) * M * Real.exp (-(1 / 4 * S)) := by
          rw [sub_eq_add_neg, Real.exp_add]
          ring_nf
  rw [integral_indicator_fluxSector_eq_tsum hΨ]
  have h := integral_zeroFlux_eq_harmonicAverage_of_norm_le hι hr hΦm hΦ
    (W := fun A ↦ W (fun b ↦ (A b : AddCircle r)))
    (hWm.comp (measurable_pi_iff.2 fun b ↦
      AddCircle.measurable_mk'.comp (measurable_pi_apply b)))
    (fun A ↦ hW _)
    (fun A m ↦ by
      simp only [Pi.add_apply]
      congr 1
      funext b
      rw [AddCircle.coe_add, add_eq_left]
      exact (AddCircle.coe_eq_zero_iff r).2 ⟨m b, by rw [zsmul_eq_mul, mul_comm]⟩)
    (fun A χ ↦ by
      simp only [Pi.add_apply, AddCircle.coe_add]
      exact hWd _ χ) f hf
  refine Eq.trans ?_ h
  refine tsum_congr fun z ↦ integral_congr_ae (ae_of_all _ fun A ↦ ?_)
  simp only [Ψ, fieldStrength_mk, phase_mk]
  rfl

end Photon

end AbelianGauge
