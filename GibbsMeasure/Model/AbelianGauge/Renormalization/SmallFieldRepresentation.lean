/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallFieldMeasure
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPrintedUnitsMass

/-!
# The small-field representation

QED3.tex 31a47c5, prop:interacting-complement, eq:interacting-small-field-representation
(l.19081–19084): `ν̄^{a(t)}(𝔊) / ν̄(F_N) = ∫ e^{𝒢(t; θ, A)} v_sf(dθ dA)`, proved at l.19147–19150 by
"integration of the exact terminal identity over `θ`, followed by eq:interacting-terminal-ratio".

* Weaker than the print, first: a REDUCTION on two premises, the stop density at an external
  connection (eq:term-iterated-density, l.14140–14148, at the external field of the marks) and the
  logarithm `𝒢` of the terminal ratio (prop:interacting-factor, l.18094–18106), both in an abstract
  binder form (a stop density `Ystop`, its evaluation point `P θ A`, the terminal image `𝒞 t`); the
  density is the carrier's iterated box density `towerFineDensity` in printed units; the marks run
  over the open polydisc `‖t_c‖ < t_x`; the clause at base field `0` is in the carrier's periodic
  normalisation of record.
* `integral_indicator_towerFineDensity_prod_eq_div`: eq:term-Borel-observable at `Φ = 1` integrated
  over the twist, at every complex external field.
* `twistAverage_div_eq_integral_cexp_of_stop`: the representation for every measure with the
  density of eq:interacting-small-field-measure.
* `exists_smallFieldMeasure_representation_of_stop`: the measure of the proposition with its mass
  and the representation, at base field `0`.

## References

* QED3.tex 31a47c5 prop:interacting-complement l.19067–19155, prop:interacting-factor
  l.18078–18107, thm:term-density l.14140–14163.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]

/-- **eq:term-Borel-observable at `Φ = 1`, integrated over the twist** (QED3.tex 31a47c5
l.14153–14158 in the printed units of `setIntegral_towerGood_fineWeight_eq_printedUnits`; the
integration over `θ` of l.19147–19148). Weaker than the print, first: `Y = towerFineDensity` (its
identification with `Y_*^x` is owed). For every complex external field `a` and every `z`:
`∫ 1_{[-π,π]³ × {χ_* = 1}} (2π)^{-3} Y_a(c_k (A + c_θ)) / z d(vol|_{[-π,π]³} ⊗ m_*)` equals
`(∫ dθ/(2π)³ ∫_𝔊 w_N(A(F) + H_θ + a) dγ_{N'}(F)) / z`. -/
theorem integral_indicator_towerFineDensity_prod_eq_div (hL : Odd L) (k N : ℕ) [NeZero N]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (qb : Fin k → ℝ) (εv q M m : ℝ)
    (a : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ) (p : ℝ) (z : ℂ) :
    ∫ x, ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p).indicator (fun x ↦ ((2 * Real.pi) ^ 3)⁻¹ •
          towerFineDensity L γ w ρ b k N qb εv q M m a (towerCurlScale L (Fin 3) k •
            (x.2 + fun l ↦ x.1 l.dir / (q * towerCurlScale L (Fin 3) k * N))) / z) x
      ∂((volume.restrict (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)).prod
        ((towerTerminalLaw (Fin 3) L k N).map fun A ↦ (towerCurlScale L (Fin 3) k)⁻¹ • A)) =
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
        ((2 * Real.pi) ^ 3)⁻¹ • ∫ F in towerGood (Fin 3) L b k N qb
            (towerCurlScale L (Fin 3) k * p),
          fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N F l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + a)
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) / z := by
  have hBm : MeasurableSet (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hSm := (isClosed_terminalSmall (ι := Fin 3) N p).measurableSet
  have hTm := hBm.prod hSm
  have : IsFiniteMeasure (volume.restrict
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)) :=
    isFiniteMeasure_restrict.2 (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top.ne
  have := isProbabilityMeasure_towerTerminalLaw (ι := Fin 3) (L := L) k N
  have hc0 : (0 : ℝ) ≤ ((2 * Real.pi) ^ 3)⁻¹ := by positivity
  have hYc : Continuous fun x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
      towerFineDensity L γ w ρ b k N qb εv q M m a (towerCurlScale L (Fin 3) k •
        (x.2 + fun l ↦ x.1 l.dir / (q * towerCurlScale L (Fin 3) k * N))) :=
    (continuous_towerFineDensity γ w ρ b k N qb εv q M m a).comp (by fun_prop)
  obtain ⟨C, hC⟩ := exists_norm_towerFineDensity_le γ w ρ b k N qb εv q M m a
  generalize hfD : (fun x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
    ((2 * Real.pi) ^ 3)⁻¹ • towerFineDensity L γ w ρ b k N qb εv q M m a
      (towerCurlScale L (Fin 3) k •
        (x.2 + fun l ↦ x.1 l.dir / (q * towerCurlScale L (Fin 3) k * N))) / z) = fD
  have hfDc : Continuous fD := by
    rw [← hfD]
    exact ((continuous_const : Continuous fun _ : (Fin 3 → ℝ) ×
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦ ((2 * Real.pi) ^ 3)⁻¹).smul hYc).div_const _
  have hfDb : ∀ x, ‖fD x‖ ≤ ((2 * Real.pi) ^ 3)⁻¹ * C / ‖z‖ := by
    intro x
    subst hfD
    beta_reduce
    rw [norm_div, norm_smul, Real.norm_of_nonneg hc0]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC _) hc0) (norm_nonneg _)
  have hDint : Integrable (fun x ↦ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
      terminalSmall (Fin 3) N p).indicator fD x)
      ((volume.restrict (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)).prod
        ((towerTerminalLaw (Fin 3) L k N).map fun A ↦ (towerCurlScale L (Fin 3) k)⁻¹ • A)) := by
    refine Integrable.of_bound (hfDc.measurable.indicator hTm).aestronglyMeasurable
      (((2 * Real.pi) ^ 3)⁻¹ * C / ‖z‖) (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p
    · rw [Set.indicator_of_mem hx]
      exact hfDb x
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact (norm_nonneg _).trans (hfDb x)
  rw [integral_prod _ hDint, ← integral_div]
  refine setIntegral_congr_fun hBm fun θ hθ ↦ ?_
  beta_reduce
  have hB := setIntegral_towerGood_fineWeight_eq_printedUnits hL k N γ w ρ b qb p
    (fun _ ↦ (1 : ℂ)) measurable_const (CΦ := 1) (fun _ ↦ by simp) εv q M m a θ
  simp only [one_mul] at hB
  rw [hB, ← integral_indicator hSm, ← integral_smul, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun A ↦ ?_)
  beta_reduce
  by_cases hA : A ∈ terminalSmall (Fin 3) N p
  · rw [Set.indicator_of_mem (Set.mk_mem_prod hθ hA), Set.indicator_of_mem hA]
    subst hfD
    rfl
  · have hθA : ((θ, A) : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)) ∉
        (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
          terminalSmall (Fin 3) N p := fun h ↦ hA h.2
    rw [Set.indicator_of_notMem hθA, Set.indicator_of_notMem hA, smul_zero, zero_div]

/-- REDUCTION, premises first: `hstop`, the stop density at the external connection of the marks
(QED3.tex 31a47c5 eq:term-iterated-density l.14140–14148 at `𝒞_* = 𝒞(t)`, the form of the
conclusion of
`exists_chargeCeiling_chamberTerminalDensity_tunedStop_twist_eq_mul_tower_of_external`:
`Ystop(P θ A, 𝒞 t) = c(θ, A) · Y_{ext t}(c_k (A + c_θ))` for small mean-zero `A`, with `c ≠ 0`
independent of the mark); `hG`, the logarithm of the terminal ratio (prop:interacting-factor
l.18094–18106: `Ystop(P θ A, 𝒞 t) = Ystop(P θ A, 𝒞 0) e^{𝒢(t; θ, A)}`). Weaker than the print,
said next: `Ystop`, `P`, `𝒞` are abstract; `Y = towerFineDensity` in printed units; the marks are
those of the open polydisc `‖t_c‖ < t_x`; the base field is `ext 0`.
**The small-field representation for a measure of density
`1_{[-π,π]³ × {χ_* = 1}} (2π)^{-3} Y_{ext 0}(c_k (A + c_θ)) / z`**
(eq:interacting-small-field-representation l.19081–19084, proof l.19147–19150): for every mark of
the polydisc,
`(∫ dθ/(2π)³ ∫_𝔊 w_N(A(F) + H_θ + ext t) dγ_{N'}(F)) / z = ∫ e^{𝒢(t; θ, A)} v(dθ dA)`.
The premise on the logarithm of the terminal ratio (`hG`, the premise read as `Ystop (P θ A) (𝒞 t) =
Ystop (P θ A) (𝒞 0) * exp (G t (θ, A))`, prop:interacting-factor l.18094–18106) is asked only at `θ
∈ [-π, π]³`, the box of `Ω_sf`, which is all the proof reads (the premise is read at `x ∈ [-π, π]³ ×
{χ_* = 1}` in `twistAverage_div_eq_integral_cexp_of_stop` and at `x ∈ Ω_sf` in
`exists_rpow_abs_centeredMixedDeriv_le_of_stopIdentity_flowStop`); the premise at every `θ` gives it
by restriction.
JOINT WITNESS: its instance at the leaf's data is reached from
`forall_order_referenceRoot_le_leafData_of_stopRows` (ReferenceStopFieldJoinTheta) through
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_compl_freeLog_box_mixed`, where the
frame's premises come from the carrier's statements at the leaf's data and the four named premises
of the join (owed; ruling 452 as ruling 473 applies it). -/
theorem twistAverage_div_eq_integral_cexp_of_stop (hL : Odd L) (k N : ℕ) [NeZero N]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (qb : Fin k → ℝ) (εv q M m p : ℝ)
    {σ' Cext : Type*} {Ystop : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Cext → ℂ}
    {P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ}
    {𝒞 : (σ' → ℂ) → Cext}
    {ext : (σ' → ℂ) → LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ}
    {G : (σ' → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ} {tx : ℝ}
    (hstop : ∃ c : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
      (∀ θ A, c θ A ≠ 0) ∧ ∀ t : σ' → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ,
        ∀ A ∈ terminalSmall (Fin 3) N p, dirMean A = 0 →
          Ystop (P θ A) (𝒞 t) = c θ A * towerFineDensity L γ w ρ b k N qb εv q M m (ext t)
            (towerCurlScale L (Fin 3) k •
              (A + fun l ↦ θ l.dir / (q * towerCurlScale L (Fin 3) k * N))))
    (hG : ∀ t : σ' → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ ∈ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-Real.pi)
        Real.pi),
      ∀ A ∈ terminalSmall (Fin 3) N p, dirMean A = 0 →
        Ystop (P θ A) (𝒞 t) = Ystop (P θ A) (𝒞 0) * Complex.exp (G t (θ, A)))
    (htx : 0 < tx) {z : ℂ}
    {v : Measure ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))}
    (hv : ∀ g : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
      ∫ x, g x ∂v = ∫ x, ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p).indicator (fun x ↦ ((2 * Real.pi) ^ 3)⁻¹ •
          towerFineDensity L γ w ρ b k N qb εv q M m (ext 0) (towerCurlScale L (Fin 3) k •
            (x.2 + fun l ↦ x.1 l.dir / (q * towerCurlScale L (Fin 3) k * N))) / z) x * g x
        ∂((volume.restrict (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)).prod
          ((towerTerminalLaw (Fin 3) L k N).map fun A ↦ (towerCurlScale L (Fin 3) k)⁻¹ • A)))
    {t : σ' → ℂ} (ht : ∀ i, ‖t i‖ < tx) :
    (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
        ((2 * Real.pi) ^ 3)⁻¹ • ∫ F in towerGood (Fin 3) L b k N qb
            (towerCurlScale L (Fin 3) k * p),
          fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N F l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + ext t)
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) / z =
      ∫ x, Complex.exp (G t x) ∂v := by
  obtain ⟨c, hc0, hc⟩ := hstop
  have := isProbabilityMeasure_towerTerminalLaw (ι := Fin 3) (L := L) k N
  have h0 : ∀ i, ‖(0 : σ' → ℂ) i‖ < tx := fun i ↦ by simpa using htx
  have hdm : Continuous fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦ dirMean A := by
    refine continuous_pi fun μ ↦ ?_
    simp only [dirMean]
    exact continuous_const.mul (continuous_finsetSum _ fun y _ ↦ continuous_apply _)
  have hmS : ∀ᵐ A ∂((towerTerminalLaw (Fin 3) L k N).map
      fun A ↦ (towerCurlScale L (Fin 3) k)⁻¹ • A), dirMean A = 0 := by
    refine (ae_map_iff (measurable_const_smul _).aemeasurable
      (isClosed_eq hdm continuous_const).measurableSet).2 ?_
    filter_upwards [ae_dirMean_eq_zero_towerTerminalLaw hL k N] with A hA
    rw [dirMean_smul, hA, smul_zero]
  have hae : ∀ᵐ x ∂((volume.restrict
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)).prod
        ((towerTerminalLaw (Fin 3) L k N).map fun A ↦ (towerCurlScale L (Fin 3) k)⁻¹ • A)),
      dirMean x.2 = 0 := Measure.quasiMeasurePreserving_snd.ae hmS
  rw [hv, ← integral_indicator_towerFineDensity_prod_eq_div hL k N γ w ρ b qb εv q M m (ext t) p
    z]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  by_cases hxT : x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
      terminalSmall (Fin 3) N p
  · rw [Set.indicator_of_mem hxT, Set.indicator_of_mem hxT]
    have h1 := hc t ht x.1 x.2 hxT.2 hx
    have h2 := hc 0 h0 x.1 x.2 hxT.2 hx
    have h3 := hG t ht x.1 hxT.1 x.2 hxT.2 hx
    rw [Prod.mk.eta] at h3
    have hY : towerFineDensity L γ w ρ b k N qb εv q M m (ext t) (towerCurlScale L (Fin 3) k •
        (x.2 + fun l ↦ x.1 l.dir / (q * towerCurlScale L (Fin 3) k * N))) =
        towerFineDensity L γ w ρ b k N qb εv q M m (ext 0) (towerCurlScale L (Fin 3) k •
          (x.2 + fun l ↦ x.1 l.dir / (q * towerCurlScale L (Fin 3) k * N))) *
          Complex.exp (G t x) := by
      apply mul_left_cancel₀ (hc0 x.1 x.2)
      rw [← h1, h3, h2, mul_assoc]
    rw [hY]
    simp only [Complex.real_smul]
    ring
  · rw [Set.indicator_of_notMem hxT, Set.indicator_of_notMem hxT, zero_mul]

/-- REDUCTION, premises first: `hstop`, the stop density at the external connection of the marks
(QED3.tex 31a47c5 eq:term-iterated-density l.14140–14148 at `𝒞_* = 𝒞(t)`, the form of the
conclusion of `exists_chargeCeiling_chamberTerminalDensity_tunedStop_twist_eq_mul_tower_of_external`
with the external field `a(t)` of the marks); `hG`, the logarithm of the terminal ratio
(prop:interacting-factor l.18094–18106); `a(0) = 0`. Weaker than the print, said next: in the
carrier's periodic normalisation of record at base field `0` (the premise of the stop statement
named above has its right side at the antiperiodic base, the reading of the external family plus
the seam field: at the base `0` that statement does not supply `hstop`, and the identification
of the two twist averages is owed); `Ystop`, `P`, `𝒞` abstract; `Y = towerFineDensity` in printed
units; the marks run over the open polydisc `‖t_c‖ < t_x`; the hypotheses of
`exists_smallFieldMeasure_mass_mem` (weaker than the print as there); "`L` entire" and the jet
bound of the proposition are not stated here.
**The small-field measure and the representation of prop:interacting-complement** (QED3.tex
31a47c5 l.19078–19084, with l.19151–19152): there is a finite measure `v_sf`, null off
`[-π, π]³ × {χ_* = 1}`, of mass `μ̄(𝔊)`, with `1 - ϖ₀ ≤ μ̄(𝔊) ≤ 1`, such that for every mark `t` of
the polydisc `ν̄^{a(t)}(𝔊) / ν̄(F_N) = ∫ e^{𝒢(t; θ, A)} v_sf(dθ dA)`. -/
theorem exists_smallFieldMeasure_representation_of_stop (hL : Odd L) (hL2 : 2 ≤ L) (k N : ℕ)
    [NeZero N] {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : |ρ| < 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i) (hm : 0 ≤ m)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0)
    {l : List (Fin 3)} (hl : l.Nodup) (hk : 2 + 1 < 2 + l.length)
    (hside : ∀ μ ∈ l, 2 ≤ towerSize L N k) {v : ℝ} (hv : 3 ≤ v) {p₀ : ℕ}
    (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {p : ℝ} (hp : 1 ≤ p)
    {σ' Cext : Type*} {Ystop : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Cext → ℂ}
    {P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ}
    {𝒞 : (σ' → ℂ) → Cext}
    {a : (σ' → ℂ) → LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ}
    {G : (σ' → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ} {tx : ℝ}
    (hstop : ∃ c : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
      (∀ θ A, c θ A ≠ 0) ∧ ∀ t : σ' → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ,
        ∀ A ∈ terminalSmall (Fin 3) N p, dirMean A = 0 →
          Ystop (P θ A) (𝒞 t) = c θ A * towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
            w ρ b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q M₀ m (a t)
            (towerCurlScale L (Fin 3) k •
              (A + fun l ↦ θ l.dir / (q * towerCurlScale L (Fin 3) k * N))))
    (hG : ∀ t : σ' → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ,
      ∀ A ∈ terminalSmall (Fin 3) N p, dirMean A = 0 →
        Ystop (P θ A) (𝒞 t) = Ystop (P θ A) (𝒞 0) * Complex.exp (G t (θ, A)))
    (ha0 : a 0 = 0) (htx : 0 < tx) :
    ∃ vsf : Measure ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)),
      IsFiniteMeasure vsf ∧
      vsf ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p)ᶜ = 0 ∧
      vsf.real Set.univ =
        (zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m)
          (2 * Real.pi / q)).real
        ((fun x ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
            (Pi.single ν 1)) (2 * Real.pi / q) 1 x))) ⁻¹'
          towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
            (towerCurlScale L (Fin 3) k * p)) ∧
      1 - (18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) ≤ vsf.real Set.univ ∧
      vsf.real Set.univ ≤ 1 ∧
      ∀ t : σ' → ℂ, (∀ i, ‖t i‖ < tx) →
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
            ((2 * Real.pi) ^ 3)⁻¹ • ∫ F in towerGood (Fin 3) L b k N
                (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
                (towerCurlScale L (Fin 3) k * p),
              fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
                w ρ εv q M₀ m ((fun l ↦ ((towerTransversePotential (Fin 3) L k N F l +
                  θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + a t)
            ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
              (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
          (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
            ((2 * Real.pi) ^ 3)⁻¹ • ∫ F, fineWeight (ZMod.torusCast (towerSize L N k))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
              (fun l ↦ ((towerTransversePotential (Fin 3) L k N F l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
            ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
              (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) =
          ∫ x, Complex.exp (G t x) ∂vsf := by
  obtain ⟨vsf, hfin, hsupp, -, hdens, hreal, hlo, hhi, -⟩ := exists_smallFieldMeasure_mass_mem hL
    hL2 k N b hq hσ hσσ hw hρ0 hρ1 M₀ m εv hM₀ hm f hf hl hk hside hv h28 hC₀ hp
  refine ⟨vsf, hfin, hsupp, hreal, hlo, hhi, fun t ht ↦ ?_⟩
  refine twistAverage_div_eq_integral_cexp_of_stop hL k N _ w ρ b _ εv q M₀ m p hstop
    (fun t ht θ _ A hA h0 ↦ hG t ht θ A hA h0) htx (fun g ↦ ?_) ht
  rw [ha0]
  exact hdens g

end AbelianGauge
