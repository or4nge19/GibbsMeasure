/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ZeroFluxGaussianDomination

/-!
# The zero-flux chamber integral as a harmonic average

The chamber weight `|det 𝒟̄|²` of a configuration (`chamberWeight`) is a function of its link
phases `A mod r` only (`chamberPhaseWeight`), bounded, measurable, and invariant under real gauge
transformations `A ↦ A + dχ`. With the identification of the configurations of the chamber law on
the rectangular torus with those of the unit steps (`configurationCongr`), the zero-flux part of
the chamber integral `∫ 1[k = 0] Φ(F) e^{-‖F‖²/2} |det 𝒟̄|²` ([TP] `μ̄` before normalization) is
the harmonic average of [RR1] eq:external-zero-unfolding
(`integral_zeroFluxIndicator_mul_chamberWeight_eq_harmonicAverage`).

## Main results

* `chamberPhaseWeight`: `|det 𝒟̄|²` as a function of the link phases `a : cells → ℝ ⧸ rℤ`;
  `chamberWeight_eq_chamberPhaseWeight`: the chamber weight of a configuration is the phase weight
  of its phases.
* `measurable_chamberPhaseWeight`, `exists_chamberPhaseWeight_le`,
  `chamberPhaseWeight_add_coboundary`: measurable, bounded, real gauge invariant
  (`chamberPhaseWeight_cubicProjHom_add_coboundary`: for the unit steps of the rectangular torus).
* `integral_configurationCongr`: the identification of configurations over equal steps preserves
  the integral.
* `integral_zeroFluxIndicator_mul_chamberWeight_eq_harmonicAverage`: **the zero-flux chamber
  integral as a harmonic average** on the three-dimensional rectangular torus.
* `integral_zeroFluxLaw`: `μ̄(g) = Z₀⁻¹ ∫ 1[k = 0] g e^{-‖F‖²/2} |det 𝒟̄|²`, and
  `integral_zeroFluxLaw_eq_div_harmonicAverage`: **the zero-flux law `zeroFluxLaw` (the law of
  Gaussian domination and of `eq:interacting-zero-flux-Gaussian`) is the normalized
  harmonic-average law**, `μ̄(Φ(F)) = H(Φ) / H(1)`.

## References

* [RR1] *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), §3.3,
  eq:external-zero-unfolding, eq:external-determinant-invariances.
* [TP] *Terminal measure and pressure* (paper host, `TPM1`), §2.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Matrix AffineSignedPerm Set

namespace AbelianGauge

/-! ### The chamber weight as a function of the link phases -/

section PhaseWeight

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (σ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (r : ℝ)

/-- **The chamber weight of the link phases**: `|det 𝒟̄|²` in the link field `τ · e^{2πi a / r}`
of phases `a : cells → ℝ ⧸ rℤ`. The chamber weight of a configuration is the phase weight of its
phases (`chamberWeight_eq_chamberPhaseWeight`). -/
noncomputable def chamberPhaseWeight (a : CubicalCell X (Fin (n + 1)) 1 → AddCircle r) : ℝ :=
  Complex.normSq (det (chamberDirac p σ w ρ M (τ * fun b ↦ (a b).toCircle)))

/-- The chamber weight of a configuration is the phase weight of its phases. -/
theorem chamberWeight_eq_chamberPhaseWeight
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    chamberWeight p σ w ρ M τ c = chamberPhaseWeight p σ w ρ M τ r (phase _ r 1 c) :=
  rfl

theorem continuous_chamberPhaseWeight : Continuous (chamberPhaseWeight p σ w ρ M τ r) :=
  Complex.continuous_normSq.comp ((continuous_chamberDirac p σ w ρ M).comp
    (continuous_const.mul (continuous_pi fun b ↦
      AddCircle.continuous_toCircle.comp (continuous_apply b)))).matrix_det

theorem measurable_chamberPhaseWeight : Measurable (chamberPhaseWeight p σ w ρ M τ r) :=
  (continuous_chamberPhaseWeight p σ w ρ M τ r).measurable

theorem chamberPhaseWeight_nonneg (a : CubicalCell X (Fin (n + 1)) 1 → AddCircle r) :
    0 ≤ chamberPhaseWeight p σ w ρ M τ r a :=
  Complex.normSq_nonneg _

/-- The phase weight is bounded: the chamber determinant is bounded on the torus of link
fields. -/
theorem exists_chamberPhaseWeight_le :
    ∃ K, ∀ a : CubicalCell X (Fin (n + 1)) 1 → AddCircle r,
      chamberPhaseWeight p σ w ρ M τ r a ≤ K := by
  obtain ⟨K, hK⟩ := exists_normSq_det_chamberDirac_le p σ w ρ M
  exact ⟨K, fun a ↦ hK _⟩

/-- **Real gauge invariance of the phase weight** ([RR1] eq:external-determinant-invariances):
`a ↦ a + dχ mod r` leaves `|det 𝒟̄|²` unchanged (`det_chamberDirac_of_bondPhase_eq`,
`bondPhase_exp_add_coboundary`). -/
theorem chamberPhaseWeight_add_coboundary (a : CubicalCell X (Fin (n + 1)) 1 → AddCircle r)
    (χ : CubicalCell X (Fin (n + 1)) 0 → ℝ) :
    chamberPhaseWeight p σ w ρ M τ r (a + fun b ↦
      ((coboundary (R := ℝ) (fun μ ↦ p (Pi.single μ 1)) 0 χ b : ℝ) : AddCircle r)) =
      chamberPhaseWeight p σ w ρ M τ r a := by
  obtain ⟨A, rfl⟩ : ∃ A : CubicalCell X (Fin (n + 1)) 1 → ℝ,
      (fun b ↦ (A b : AddCircle r)) = a :=
    ⟨fun b ↦ (QuotientAddGroup.mk_surjective (a b)).choose,
      funext fun b ↦ (QuotientAddGroup.mk_surjective (a b)).choose_spec⟩
  have h : ((fun b ↦ (A b : AddCircle r)) + fun b ↦
      ((coboundary (R := ℝ) (fun μ ↦ p (Pi.single μ 1)) 0 χ b : ℝ) : AddCircle r)) =
      fun b ↦ (((A + coboundary (fun μ ↦ p (Pi.single μ 1)) 0 χ) b : ℝ) : AddCircle r) := by
    funext b
    simp
  rw [h, chamberPhaseWeight, chamberPhaseWeight]
  simp only [AddCircle.toCircle_apply_mk]
  congr 1
  refine det_chamberDirac_of_bondPhase_eq p σ w ρ M
    (fun k ↦ Circle.exp (2 * Real.pi / r * χ (vertexEquiv k))) fun x i ↦ ?_
  rw [bondPhase_mul, bondPhase_mul, bondPhase_exp_add_coboundary]
  ac_rfl

end PhaseWeight

section RectangularTorus

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [DecidableEq s]
  [Fintype s] (σ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → Circle) (r : ℝ)

/-- **Real gauge invariance on the rectangular torus**, for the unit steps `Pi.single i 1` (the
steps `cubicProjHom m (Pi.single i 1)` of the chamber law, `cubicProjHom_steps`): the hypothesis
of `integral_indicator_fluxSector_eq_harmonicAverage`. -/
theorem chamberPhaseWeight_cubicProjHom_add_coboundary
    (a : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → AddCircle r)
    (χ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 0 → ℝ) :
    chamberPhaseWeight (cubicProjHom m) σ w ρ M τ r (a + fun b ↦
      ((coboundary (R := ℝ) (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (m i))) 0 χ b : ℝ) :
        AddCircle r)) =
      chamberPhaseWeight (cubicProjHom m) σ w ρ M τ r a := by
  have h := chamberPhaseWeight_add_coboundary (cubicProjHom m) σ w ρ M τ r a χ
  rwa [cubicProjHom_steps m] at h

end RectangularTorus

/-! ### Configurations over equal steps -/

section Congr

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e₁ e₂ : ι → X}
  {r : ℝ} {k : ℕ}

/-- **The configuration integrals over equal steps agree**: the identification
`configurationCongr` of the configurations over equal steps preserves the integral. -/
theorem integral_configurationCongr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : e₁ = e₂) (G : Configuration e₂ r k → E) :
    ∫ c, G (configurationCongr r k h c) = ∫ c, G c := by
  subst h
  rfl

end Congr

/-! ### The zero-flux chamber integral -/

section Harmonic

variable {m : Fin 3 → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **The zero-flux chamber integral as a harmonic average** ([RR1] eq:external-zero-unfolding
for the chamber weight; [TP] `μ̄` before normalization): on the three-dimensional rectangular
torus `∏ᵢ ℤ/mᵢ` with `V` sites, for `Φ` measurable with `‖Φ u‖ ≤ C e^{C ‖u‖}`, any background `τ`
and any chamber data `σ, w, ρ, M`,
`∫ 1[k(c) = 0] Φ(F) e^{-‖F‖²/2} |det 𝒟̄|² = r^{V+2} (det′Δ₀)^{1/2} ∫_{[-π, π]³} dθ/(2π)³
  ∫_F Φ(d f y) e^{-‖d f y‖²/2} |det 𝒟̄|²(f y + H_θ mod r) dy`
for every linear isometry `f` from a Euclidean space `F` onto the transverse cochains. -/
theorem integral_zeroFluxIndicator_mul_chamberWeight_eq_harmonicAverage (hr : 0 < r)
    {Φ : (CubicalCell (∀ i, ZMod (m i)) (Fin 3) 2 → ℝ) → ℂ} (hΦm : Measurable Φ) {C : ℝ}
    (hΦ : ∀ u, ‖Φ u‖ ≤ C * Real.exp (C * √(∑ q, u q ^ 2)))
    (σ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)
    (τ : CubicalCell (∀ i, ZMod (m i)) (Fin 3) 1 → Circle)
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell (∀ i, ZMod (m i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔
      ∀ u ∈ cocycles ℝ (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (m i))) 1, ∑ c, u c * x.ofLp c = 0) :
    ∫ c : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1,
        (zeroFluxIndicator m r c : ℂ) * (Φ (fieldStrength _ r 1 c) *
          (Real.exp (-(∑ q, fieldStrength _ r 1 c q ^ 2) / 2) : ℂ) *
          (chamberWeight (cubicProjHom m) σ w ρ M τ c : ℂ)) =
      (r ^ (Fintype.card (∀ i, ZMod (m i)) + 2) *
          √(scalarReducedDet (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (m i))))) •
        ∫ θ in univ.pi fun _ : Fin 3 ↦ Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ y,
          Φ (coboundary (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (m i))) 1 (f y).ofLp) *
            (Real.exp (-(∑ q, coboundary (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (m i))) 1
              (f y).ofLp q ^ 2) / 2) : ℂ) *
            (chamberPhaseWeight (cubicProjHom m) σ w ρ M τ r
              (fun b ↦ (((f y).ofLp + twistConnection m r θ) b : AddCircle r)) : ℂ) := by
  obtain ⟨K, hK⟩ := exists_chamberPhaseWeight_le (cubicProjHom m) σ w ρ M τ r
  have h := integral_indicator_fluxSector_eq_harmonicAverage (by simp) hr hΦm hΦ
    (W := fun a ↦ (chamberPhaseWeight (cubicProjHom m) σ w ρ M τ r a : ℂ))
    (Complex.measurable_ofReal.comp (measurable_chamberPhaseWeight _ σ w ρ M τ r))
    (fun a ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (chamberPhaseWeight_nonneg _ σ w ρ M τ r a)]
      exact hK a)
    (fun a χ ↦ congrArg _ (chamberPhaseWeight_cubicProjHom_add_coboundary σ w ρ M τ r a χ)) f hf
  refine Eq.trans ?_ h
  rw [← integral_configurationCongr (cubicProjHom_steps m)]
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  dsimp only
  rw [zeroFluxIndicator]
  by_cases hc : configurationCongr r 1 (cubicProjHom_steps m) c ∈
    {c' : Configuration (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (m i))) r 1 | fluxSector m r 1 c' = 0}
  · rw [indicator_of_mem hc, indicator_of_mem hc, Pi.one_apply, Complex.ofReal_one, one_mul,
      fieldStrength_configurationCongr, phase_configurationCongr,
      chamberWeight_eq_chamberPhaseWeight]
  · rw [indicator_of_notMem hc, indicator_of_notMem hc, Complex.ofReal_zero, zero_mul]

end Harmonic

/-! ### The zero-flux law as a harmonic-average law -/

section Law

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {r : ℝ}

/-- **Integrals against the zero-flux law**: `μ̄(g) = Z₀⁻¹ ∫ 1[k = 0] g e^{-‖F‖²/2} |det 𝒟̄|²`,
`Z₀` the zero-flux partition function. -/
theorem integral_zeroFluxLaw (σ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (g : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 → ℂ) :
    ∫ c, g c ∂zeroFluxLaw σ w ρ M r =
      ((RandomField.shiftedPartition volume
        (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)
        (fun x ↦ chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x *
          zeroFluxIndicator m r x) 0).toReal : ℂ)⁻¹ *
        ∫ c, (zeroFluxIndicator m r c : ℂ) * (g c *
          (Real.exp (-(∑ q, fieldStrength _ r 1 c q ^ 2) / 2) : ℂ) *
          (chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) c : ℂ)) := by
  set Z0 := (RandomField.shiftedPartition volume
    (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)
    (fun x ↦ chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x *
      zeroFluxIndicator m r x) 0).toReal
  have hW := measurable_normSq_det_chamberDirac_linkField (cubicProjHom m) σ w ρ M
    (cubicBackground m 1) (r := r)
  have hd : Measurable fun x : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 ↦
      ENNReal.ofReal (Real.exp (-(∑ b, fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1))
        r 1 x b ^ 2) / 2) * (chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x *
          zeroFluxIndicator m r x) / Z0) :=
    ENNReal.measurable_ofReal.comp (((Real.measurable_exp.comp ((Finset.measurable_sum _
      fun b _ ↦ ((measurable_pi_apply b).comp measurable_fieldStrength).pow_const
        2).neg.div_const 2)).mul (hW.mul measurable_zeroFluxIndicator)).div_const _)
  rw [zeroFluxLaw, integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hZ0 : 0 ≤ Z0 := ENNReal.toReal_nonneg
  rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg
    (Complex.normSq_nonneg _) (zeroFluxIndicator_nonneg x))) hZ0), Complex.real_smul]
  push_cast
  ring

/-- **The zero-flux law is the normalized harmonic-average law** ([TP] `μ̄`, [RR1]
eq:external-zero-unfolding): on the three-dimensional rectangular torus with the antiperiodic
background, for `Φ` measurable with `‖Φ u‖ ≤ C e^{C ‖u‖}` and every linear isometry `f` from a
Euclidean space onto the transverse cochains,
`μ̄(Φ(F)) = H(Φ) / H(1)`, `H(Φ) = ∫_{[-π, π]³} dθ/(2π)³ ∫ Φ(d f y) e^{-‖d f y‖²/2}
|det 𝒟̄|²(f y + H_θ mod r) dy`: the law of
`isGaussianDominated_map_fieldStrength_zeroFlux_cubicBackground` is that of
`integral_indicator_fluxSector_eq_harmonicAverage`. -/
theorem integral_zeroFluxLaw_eq_div_harmonicAverage {m : Fin 3 → ℕ} [∀ i, NeZero (m i)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {σ : Fin 3 → Matrix s s ℂ}
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, w i ≠ 0) {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) (M : ℝ) (hr : 0 < r)
    {Φ : (CubicalCell (∀ i, ZMod (m i)) (Fin 3) 2 → ℝ) → ℂ} (hΦm : Measurable Φ) {C : ℝ}
    (hΦ : ∀ u, ‖Φ u‖ ≤ C * Real.exp (C * √(∑ q, u q ^ 2)))
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell (∀ i, ZMod (m i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔
      ∀ u ∈ cocycles ℝ (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (m i))) 1, ∑ c, u c * x.ofLp c = 0) :
    ∫ c, Φ (fieldStrength _ r 1 c) ∂zeroFluxLaw σ w ρ M r =
      (∫ θ in univ.pi fun _ : Fin 3 ↦ Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ y,
          Φ (coboundary (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (m i))) 1 (f y).ofLp) *
            (Real.exp (-(∑ q, coboundary (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (m i))) 1
              (f y).ofLp q ^ 2) / 2) : ℂ) *
            (chamberPhaseWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) r
              (fun b ↦ (((f y).ofLp + twistConnection m r θ) b : AddCircle r)) : ℂ)) /
      ∫ θ in univ.pi fun _ : Fin 3 ↦ Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ y,
          (1 : ℂ) *
            (Real.exp (-(∑ q, coboundary (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (m i))) 1
              (f y).ofLp q ^ 2) / 2) : ℂ) *
            (chamberPhaseWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) r
              (fun b ↦ (((f y).ofLp + twistConnection m r θ) b : AddCircle r)) : ℂ) := by
  set Z0 := RandomField.shiftedPartition volume
    (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)
    (fun x ↦ chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x *
      zeroFluxIndicator m r x) 0
  have hZ0 : Z0.toReal ≠ 0 := ENNReal.toReal_ne_zero.2
    ⟨shiftedPartition_zeroFlux_zero_ne_zero hσσ hw hρ M hr,
      (shiftedPartition_zeroFlux_lt_top σ w ρ M hr 0).ne⟩
  have h1 := integral_zeroFluxIndicator_mul_chamberWeight_eq_harmonicAverage hr
    (Φ := fun _ ↦ (1 : ℂ)) measurable_const (C := 1)
    (fun u ↦ by simp [Real.one_le_exp (Real.sqrt_nonneg (∑ q, u q ^ 2))])
    σ w ρ M (cubicBackground m 1) f hf
  have hΦ' := integral_zeroFluxIndicator_mul_chamberWeight_eq_harmonicAverage hr hΦm hΦ
    σ w ρ M (cubicBackground m 1) f hf
  have hK : (Z0.toReal : ℂ) = ∫ c, (zeroFluxIndicator m r c : ℂ) * ((fun _ ↦ (1 : ℂ))
      (fieldStrength _ r 1 c) * (Real.exp (-(∑ q, fieldStrength _ r 1 c q ^ 2) / 2) : ℂ) *
      (chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) c : ℂ)) := by
    have hW := measurable_normSq_det_chamberDirac_linkField (cubicProjHom m) σ w ρ M
      (cubicBackground m 1) (r := r)
    have hm : Measurable fun x : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 ↦
        Real.exp (-(∑ b, fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 x b ^ 2) /
          2) * (chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x *
            zeroFluxIndicator m r x) :=
      (Real.measurable_exp.comp ((Finset.measurable_sum _ fun b _ ↦ ((measurable_pi_apply
        b).comp measurable_fieldStrength).pow_const 2).neg.div_const 2)).mul
        (hW.mul measurable_zeroFluxIndicator)
    rw [show (∫ c, (zeroFluxIndicator m r c : ℂ) * ((fun _ ↦ (1 : ℂ)) (fieldStrength _ r 1 c) *
        (Real.exp (-(∑ q, fieldStrength _ r 1 c q ^ 2) / 2) : ℂ) *
        (chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) c : ℂ))) =
        ∫ c, ((Real.exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) *
          (chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) c *
            zeroFluxIndicator m r c) : ℝ) : ℂ) from
      integral_congr_ae (ae_of_all _ fun c ↦ by push_cast; ring), integral_complex_ofReal,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (Complex.normSq_nonneg _) (zeroFluxIndicator_nonneg x)))
        hm.aestronglyMeasurable]
    simp only [Z0, RandomField.shiftedPartition, Pi.zero_apply, add_zero]
  have key : ∀ Z c HΦ H1 : ℂ, Z ≠ 0 → Z = c * H1 → Z⁻¹ * (c * HΦ) = HΦ / H1 := by
    intro Z c HΦ H1 hZ hc
    subst hc
    have hc0 : c ≠ 0 := left_ne_zero_of_mul hZ
    have hH1 : H1 ≠ 0 := right_ne_zero_of_mul hZ
    field_simp
  rw [integral_zeroFluxLaw, hΦ', Complex.real_smul]
  rw [Complex.real_smul] at h1
  exact key _ _ _ _ (Complex.ofReal_ne_zero.2 hZ0) (hK.trans h1)
end Law

end AbelianGauge
