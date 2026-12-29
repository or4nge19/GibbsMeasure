/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityRecursion

/-!
# The small-field mass of the terminal measure

QED3.tex 31a47c5 prop:term-partition-bounds, eq:term-small-field-mass (l.15016–15025, proof
l.15040–15054): for a controlled real pair,
`e^{-ε_k^v ℓ_*³} R^tw_θ (1 - ε₁)(1 - ε₄) ≤ ν^θ(𝔊) ≤ e^{-ε_k^v ℓ_*³} R^tw_θ (1 + ε₁)`.
The print's proof applies eq:term-Borel-observable at `Φ = 1`, inserts eq:term-density-remainder
(`Y_*(A + c_θ) = e^{-ε_k^v ℓ_*³} R^tw_θ (1 + r_*)`, `|r_*| ≤ ε₁`) and uses
`1 - ε₄ ≤ m_*(χ_*) ≤ 1` (prop:term-complement, l.14438–14441).

This file states it at the carrier's measure `ν^{θ,a}`, the fine-weight integral over the
small-field event `𝔊` of `setIntegral_towerGood_fineWeight_eq`, as a **REDUCTION, NOT the
source statement**:

* weaker than the print, first: the statement is in the lattice units of the carrier's Borel
  identity (the terminal field `A` is the tower field and the threshold of `χ_*` is `c_k s`, the
  curl scale `towerCurlScale` times `s`); its premise is eq:term-density-remainder for the
  iterated box density `towerFineDensity`, whose identification with `Y_*` is
  eq:term-iterated-density (`towerFineDensity_eq_of_integratedStep`, a reduction, instance owed);
  the bounds are for the real part (the print's "the last integral equals its real part" is not
  used); `ε₄ = 2 #P e^{-s²/2}` is the carrier's complement bound (the print's
  `6 ℓ_*³ e^{-p_*²/(2C_0²)}`, `#P = 3 ℓ_*³`, at `s = p_*/C_0`);
* `continuous_towerFineDensity`: the iterated box density is continuous in the terminal field
  (the continuity clause of thm:term-density, l.14149–14150, on its right side), which gives the
  measurability that the integral needs;
* `one_sub_le_measureReal_terminalSmall`: `m_*(χ_* = 1) ≥ 1 - ε₄` from
  `towerTerminalLaw_complement_le`;
* `re_setIntegral_towerGood_fineWeight_bounds`: the reduction;
* `re_setIntegral_towerGood_fineWeight_bounds_charge_zero`: its instance at charge zero and
  `m = 0`, where the fine weight is a constant, every premise discharged with `ε₁ = 0`.

## References

* QED3.tex 31a47c5 thm:term-density l.14140–14163, prop:term-complement l.14435–14445,
  prop:term-remainder l.14961–14972, prop:term-partition-bounds l.15016–15095.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

section Continuity

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
  (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin (n + 1)) L))

/-- **The tower field is jointly continuous** in the terminal field and the basis coordinates
(it is the sum of a linear map of each). -/
theorem continuous_towerFieldOfBasis_uncurry (k N : ℕ) [NeZero N] :
    Continuous fun x : (LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) ×
        (TowerBasisIndex (Fin (n + 1)) L κ N k → ℝ) ↦
      towerFieldOfBasis (Fin (n + 1)) L b k N x.1 x.2 := by
  let g : (LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) →ₗ[ℝ]
      LatticeLink (Fin (n + 1) → ZMod (towerSize L N k)) (Fin (n + 1)) → ℝ :=
    { toFun := fun A ↦ towerField (Fin (n + 1)) L k N A 0
      map_add' := fun A B ↦ by
        rw [← towerField_add, add_zero]
      map_smul' := fun c A ↦ by
        rw [RingHom.id_apply, ← towerField_smul, smul_zero] }
  have hg : Continuous g := LinearMap.continuous_of_finiteDimensional g
  have hsplit : ∀ A z, towerFieldOfBasis (Fin (n + 1)) L b k N A z =
      g A + towerFieldOfBasis (Fin (n + 1)) L b k N 0 z := by
    intro A z
    rw [show g A = towerField (Fin (n + 1)) L k N A 0 from rfl]
    unfold towerFieldOfBasis towerFieldOfFluct
    rw [← towerField_add, add_zero, zero_add]
  have h : (fun x : (LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) ×
        (TowerBasisIndex (Fin (n + 1)) L κ N k → ℝ) ↦
      towerFieldOfBasis (Fin (n + 1)) L b k N x.1 x.2) =
      fun x ↦ g x.1 + towerFieldOfBasis (Fin (n + 1)) L b k N 0 x.2 :=
    funext fun x ↦ hsplit x.1 x.2
  rw [h]
  exact (hg.comp continuous_fst).add
    ((continuous_towerFieldOfBasis b k N 0).comp continuous_snd)

/-- **The iterated box density is continuous in the terminal field** (QED3.tex 31a47c5
thm:term-density, the continuity of l.14149–14150, on the right side of
eq:term-iterated-density): the integrand is jointly continuous and the box is compact. -/
theorem continuous_towerFineDensity (k N : ℕ) [NeZero N] (qb : Fin k → ℝ) (εv q M m : ℝ)
    (a : LatticeLink (Fin (n + 1) → ZMod (towerSize L N k)) (Fin (n + 1)) → ℂ) :
    Continuous (towerFineDensity L γ w ρ b k N qb εv q M m a) := by
  have hf : Continuous fun x : (LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) ×
      (TowerBasisIndex (Fin (n + 1)) L κ N k → ℝ) ↦
        fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
          ((fun l ↦ (towerFieldOfBasis (Fin (n + 1)) L b k N x.1 x.2 l : ℂ)) + a) :=
    (continuous_fineWeight _ γ w ρ εv q M m).comp ((continuous_pi fun l ↦
      Complex.continuous_ofReal.comp ((continuous_apply l).comp
        (continuous_towerFieldOfBasis_uncurry b k N))).add continuous_const)
  have hbox : IsCompact (towerBox (Fin (n + 1)) L (κ := κ) k N qb) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  unfold towerFineDensity
  exact continuous_parametric_integral_of_continuous hf hbox

end Continuity

section Mass

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- `m_*` is a probability measure (the image of a standard Gaussian). -/
theorem isProbabilityMeasure_towerTerminalLaw (k N : ℕ) [NeZero N] :
    IsProbabilityMeasure (towerTerminalLaw ι L k N) := by
  unfold towerTerminalLaw
  infer_instance

/-- **The terminal small-field mass** (QED3.tex 31a47c5 prop:term-complement, the bound
`m_*(χ_* = 0) ≤ ε₄`, l.14438–14441, in the form that eq:term-small-field-mass uses): at the
threshold `c_k s`, `m_*(|curl A| ≤ c_k s) ≥ 1 - 2 #P e^{-s²/2}`. -/
theorem one_sub_le_measureReal_terminalSmall (k N : ℕ) [NeZero N] (hL : Odd L) {s : ℝ}
    (hs : 0 ≤ s) :
    1 - Fintype.card (LatticePlaquette (ι → ZMod N) ι) * (2 * Real.exp (-s ^ 2 / 2)) ≤
      (towerTerminalLaw ι L k N).real (terminalSmall ι N (towerCurlScale L ι k * s)) := by
  have := isProbabilityMeasure_towerTerminalLaw (ι := ι) (L := L) k N
  have hm : MeasurableSet (terminalSmall ι N (towerCurlScale L ι k * s)) :=
    (isClosed_terminalSmall (ι := ι) N _).measurableSet
  have hc : (terminalSmall ι N (towerCurlScale L ι k * s))ᶜ =
      {A | ∃ p, towerCurlScale L ι k * s < |LatticeGauge.Abelian.curl (Pi.single · 1) A p|} := by
    ext A
    simp [terminalSmall]
  have h := towerTerminalLaw_complement_le (ι := ι) k N hL hs
  rw [← hc, measureReal_compl hm, probReal_univ] at h
  linarith

end Mass

section SmallFieldMass

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
  (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin (n + 1)) L))

/-- The terminal field has mean zero `m_*`-almost everywhere. -/
theorem ae_dirMean_eq_zero_towerTerminalLaw (hL : Odd L) (k N : ℕ) [NeZero N] :
    ∀ᵐ A ∂(towerTerminalLaw (Fin (n + 1)) L k N), dirMean A = 0 := by
  have hdm : Continuous fun A : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ ↦
      dirMean A := by
    refine continuous_pi fun μ ↦ ?_
    simp only [dirMean]
    exact continuous_const.mul (continuous_finsetSum _ fun z _ ↦ continuous_apply _)
  have hmeas : MeasurableSet {A : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ |
      dirMean A = 0} :=
    (isClosed_eq hdm continuous_const).measurableSet
  rw [towerTerminalLaw_eq k N hL,
    ae_map_iff (continuous_towerTerminalField k N).aemeasurable hmeas]
  exact ae_of_all _ fun x ↦ dirMean_towerTerminalRoot_mulVec k _

/-- **REDUCTION of QED3.tex 31a47c5 prop:term-partition-bounds, eq:term-small-field-mass
(l.15019–15025; proof l.15040–15054) on eq:term-density-remainder, NOT the source statement**,
at the carrier's measure `ν^{θ,a}(𝔊) = ∫_𝔊 w_N(A(F) + H_θ + a) dγ_N(F)`. Weaker than the print:
lattice units of the Borel identity (threshold `c_k s` of the terminal curl), the premise is
eq:term-density-remainder for the iterated box density (the identification with `Y_*` is the
owed instance of eq:term-iterated-density), the bounds are for the real part, and
`ε₄ = 2 #P e^{-s²/2}`. Premise, first: `hrem`, for every small mean-zero terminal field `A`,
`Y(A + c_θ) = P (1 + r)` with `‖r‖ ≤ ε₁` (`P = e^{-ε_k^v ℓ_*³} R^tw_θ`, l.14964–14969). Then
`P (1 - ε₁)(1 - ε₄) ≤ Re ν^{θ,a}(𝔊) ≤ P (1 + ε₁)`. -/
theorem re_setIntegral_towerGood_fineWeight_bounds (hL : Odd L) (k N : ℕ) [NeZero N]
    (qb : Fin k → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (εv q M m : ℝ)
    (a : LatticeLink (Fin (n + 1) → ZMod (towerSize L N k)) (Fin (n + 1)) → ℂ)
    (c : Fin (n + 1) → ℝ) {P ε₁ : ℝ}
    (hrem : ∀ A ∈ terminalSmall (Fin (n + 1)) N (towerCurlScale L (Fin (n + 1)) k * τ),
      dirMean A = 0 → ∃ r : ℂ, towerFineDensity L γ w ρ b k N qb εv q M m a
        (A + fun l ↦ c l.dir) = (P : ℂ) * (1 + r) ∧ ‖r‖ ≤ ε₁)
    (hP : 0 ≤ P) (hε₁ : 0 ≤ ε₁) (hε₁' : ε₁ ≤ 1) :
    P * ((1 - ε₁) * (1 - Fintype.card (LatticePlaquette (Fin (n + 1) → ZMod N) (Fin (n + 1))) *
        (2 * Real.exp (-τ ^ 2 / 2)))) ≤
      (∫ F in towerGood (Fin (n + 1)) L b k N qb (towerCurlScale L (Fin (n + 1)) k * τ),
        fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
          ((fun l ↦ ((towerTransversePotential (Fin (n + 1)) L k N F l +
            ((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ)) + a)
        ∂((stdGaussian (exactCurvatureSpace (Fin (n + 1)) (towerSize L N k))).map
          (exactCurvatureSpace (Fin (n + 1)) (towerSize L N k)).subtypeL)).re ∧
      (∫ F in towerGood (Fin (n + 1)) L b k N qb (towerCurlScale L (Fin (n + 1)) k * τ),
        fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
          ((fun l ↦ ((towerTransversePotential (Fin (n + 1)) L k N F l +
            ((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ)) + a)
        ∂((stdGaussian (exactCurvatureSpace (Fin (n + 1)) (towerSize L N k))).map
          (exactCurvatureSpace (Fin (n + 1)) (towerSize L N k)).subtypeL)).re ≤ P * (1 + ε₁) := by
  have := isProbabilityMeasure_towerTerminalLaw (ι := Fin (n + 1)) (L := L) k N
  have hB := setIntegral_towerGood_fineWeight_eq γ w ρ b hL k N qb
    (towerCurlScale L (Fin (n + 1)) k * τ) (fun _ _ ↦ (1 : ℂ)) measurable_const (CΦ := 1)
    (fun _ _ ↦ by simp) εv q M m a c
  simp only [one_mul, ← towerFineDensity.eq_1] at hB
  rw [hB]
  set S := terminalSmall (Fin (n + 1)) N (towerCurlScale L (Fin (n + 1)) k * τ) with hSdef
  set μ := towerTerminalLaw (Fin (n + 1)) L k N with hμdef
  set Y : (LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) → ℂ :=
    fun A ↦ towerFineDensity L γ w ρ b k N qb εv q M m a (A + fun l ↦ c l.dir) with hYdef
  have hS : MeasurableSet S := (isClosed_terminalSmall (ι := Fin (n + 1)) N _).measurableSet
  have hYc : Continuous Y := (continuous_towerFineDensity γ w ρ b k N qb εv q M m a).comp
    (continuous_id.add continuous_const)
  have hpt : ∀ᵐ A ∂μ, A ∈ S → P * (1 - ε₁) ≤ (Y A).re ∧ (Y A).re ≤ P * (1 + ε₁) ∧
      ‖Y A‖ ≤ P * (1 + ε₁) := by
    filter_upwards [ae_dirMean_eq_zero_towerTerminalLaw hL k N] with A hA hAS
    obtain ⟨r, hr, hr1⟩ := hrem A hAS hA
    have hYA : Y A = (P : ℂ) * (1 + r) := hr
    have hre : |r.re| ≤ ε₁ := (Complex.abs_re_le_norm r).trans hr1
    rw [abs_le] at hre
    rw [hYA, Complex.re_ofReal_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hP]
    have h1 : (1 + r).re = 1 + r.re := by simp
    have h2 : ‖1 + r‖ ≤ 1 + ε₁ := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    rw [h1]
    refine ⟨mul_le_mul_of_nonneg_left (by linarith) hP,
      mul_le_mul_of_nonneg_left (by linarith) hP, mul_le_mul_of_nonneg_left h2 hP⟩
  have hint : IntegrableOn Y S μ := by
    refine Integrable.of_bound hYc.aestronglyMeasurable (P * (1 + ε₁)) ?_
    exact (ae_restrict_iff' hS).2 (hpt.mono fun A h hA ↦ (h hA).2.2)
  have hre : (∫ A in S, Y A ∂μ).re = ∫ A in S, (Y A).re ∂μ := by
    rw [← RCLike.re_to_complex, ← integral_re hint]
    rfl
  have hreI : IntegrableOn (fun A ↦ (Y A).re) S μ := hint.re
  have hmass := one_sub_le_measureReal_terminalSmall (ι := Fin (n + 1)) (L := L) k N hL hτ
  have hS1 : μ.real S ≤ 1 := by
    have := measureReal_mono (μ := μ) (Set.subset_univ S)
    rwa [probReal_univ] at this
  have hlow : ∫ A in S, P * (1 - ε₁) ∂μ ≤ ∫ A in S, (Y A).re ∂μ :=
    setIntegral_mono_on_ae (integrable_const _).integrableOn hreI hS
      (hpt.mono fun A h hA ↦ (h hA).1)
  have hup : ∫ A in S, (Y A).re ∂μ ≤ ∫ A in S, P * (1 + ε₁) ∂μ :=
    setIntegral_mono_on_ae hreI (integrable_const _).integrableOn hS
      (hpt.mono fun A h hA ↦ (h hA).2.1)
  rw [setIntegral_const, smul_eq_mul] at hlow hup
  have hc1 : 0 ≤ P * (1 - ε₁) := mul_nonneg hP (by linarith)
  have hc2 : 0 ≤ P * (1 + ε₁) := mul_nonneg hP (by linarith)
  rw [hre]
  constructor
  · calc P * ((1 - ε₁) * (1 - Fintype.card (LatticePlaquette (Fin (n + 1) → ZMod N)
          (Fin (n + 1))) * (2 * Real.exp (-τ ^ 2 / 2))))
        = P * (1 - ε₁) * (1 - Fintype.card (LatticePlaquette (Fin (n + 1) → ZMod N)
          (Fin (n + 1))) * (2 * Real.exp (-τ ^ 2 / 2))) := by ring
      _ ≤ μ.real S * (P * (1 - ε₁)) := by
          rw [mul_comm (μ.real S)]
          exact mul_le_mul_of_nonneg_left hmass hc1
      _ ≤ _ := hlow
  · calc ∫ A in S, (Y A).re ∂μ ≤ μ.real S * (P * (1 + ε₁)) := hup
      _ ≤ 1 * (P * (1 + ε₁)) := mul_le_mul_of_nonneg_right hS1 hc2
      _ = P * (1 + ε₁) := one_mul _

end SmallFieldMass

section ChargeZero

open AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **At charge zero and `m = 0` the fine weight is a constant**:
`w_N(B) = e^{-ε^v |X|} det 𝒟[0] / det 𝒟[0]`. -/
theorem fineWeight_charge_zero_mass_zero (εv M : ℝ) (B : LatticeLink X (Fin (n + 1)) → ℂ) :
    fineWeight p γ w ρ εv 0 M 0 B = (Real.exp (-(εv * Fintype.card X)) : ℂ) *
      (det (chamberDiracC p γ w ρ M 1) / det (chamberDiracC p γ w ρ M 1)) := by
  have h1 : linkPhaseC (n := n) (X := X) 0 B = 1 := by
    funext b
    simp [linkPhaseC]
  rw [fineWeight, h1, add_zero, mul_div_assoc]

/-- At charge zero and `m = 0` the fine weight is the nonnegative real number of its value at
the zero field. -/
theorem fineWeight_charge_zero_mass_zero_eq_re (εv M : ℝ) (B : LatticeLink X (Fin (n + 1)) → ℂ) :
    fineWeight p γ w ρ εv 0 M 0 B = ((fineWeight p γ w ρ εv 0 M 0 0).re : ℂ) ∧
      0 ≤ (fineWeight p γ w ρ εv 0 M 0 0).re := by
  rw [fineWeight_charge_zero_mass_zero, fineWeight_charge_zero_mass_zero]
  by_cases hd : det (chamberDiracC p γ w ρ M 1) = 0
  · simp [hd]
  · rw [div_self hd, mul_one, Complex.ofReal_re]
    exact ⟨rfl, (Real.exp_pos _).le⟩

end ChargeZero

section Witness

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
  (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin (n + 1)) L))

/-- **Witness of `re_setIntegral_towerGood_fineWeight_bounds`**: at charge zero and `m = 0`, with
`a = 0` and `ε₁ = 0`, every premise holds with `P` the Gaussian mass of the box times the constant
weight `w₀`. The conclusion reads `(1 - ε₄) μ(Box) w₀ ≤ w₀ γ_N(𝔊) ≤ μ(Box) w₀`. -/
theorem re_setIntegral_towerGood_fineWeight_bounds_charge_zero (hL : Odd L) (k N : ℕ)
    [NeZero N] (qb : Fin k → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (εv M : ℝ) (c : Fin (n + 1) → ℝ) :
    (Measure.pi fun _ ↦ gaussianReal 0 1).real (towerBox (Fin (n + 1)) L (κ := κ) k N qb) *
        (fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv 0 M 0 0).re *
        ((1 - 0) * (1 - Fintype.card (LatticePlaquette (Fin (n + 1) → ZMod N) (Fin (n + 1))) *
          (2 * Real.exp (-τ ^ 2 / 2)))) ≤
      (∫ F in towerGood (Fin (n + 1)) L b k N qb (towerCurlScale L (Fin (n + 1)) k * τ),
        fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv 0 M 0
          ((fun l ↦ ((towerTransversePotential (Fin (n + 1)) L k N F l +
            ((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ)) + 0)
        ∂((stdGaussian (exactCurvatureSpace (Fin (n + 1)) (towerSize L N k))).map
          (exactCurvatureSpace (Fin (n + 1)) (towerSize L N k)).subtypeL)).re ∧
      (∫ F in towerGood (Fin (n + 1)) L b k N qb (towerCurlScale L (Fin (n + 1)) k * τ),
        fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv 0 M 0
          ((fun l ↦ ((towerTransversePotential (Fin (n + 1)) L k N F l +
            ((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ)) + 0)
        ∂((stdGaussian (exactCurvatureSpace (Fin (n + 1)) (towerSize L N k))).map
          (exactCurvatureSpace (Fin (n + 1)) (towerSize L N k)).subtypeL)).re ≤
        (Measure.pi fun _ ↦ gaussianReal 0 1).real (towerBox (Fin (n + 1)) L (κ := κ) k N qb) *
          (fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv 0 M 0 0).re * (1 + 0) := by
  have hw0 := (fineWeight_charge_zero_mass_zero_eq_re (ZMod.torusCast (towerSize L N k)) γ w ρ εv
    M 0).2
  refine re_setIntegral_towerGood_fineWeight_bounds γ w ρ b hL k N qb hτ εv 0 M 0 0 c ?_
    (mul_nonneg measureReal_nonneg hw0) le_rfl zero_le_one
  intro A _ _
  refine ⟨0, ?_, by simp⟩
  have hc : ∀ z, fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv 0 M 0
      ((fun l ↦ (towerFieldOfBasis (Fin (n + 1)) L b k N (A + fun l ↦ c l.dir) z l : ℂ)) + 0) =
      ((fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv 0 M 0 0).re : ℂ) :=
    fun z ↦ (fineWeight_charge_zero_mass_zero_eq_re _ γ w ρ εv M _).1
  rw [towerFineDensity]
  simp only [hc]
  rw [setIntegral_const, Complex.real_smul, Complex.ofReal_mul, add_zero, mul_one]

end Witness

end AbelianGauge
