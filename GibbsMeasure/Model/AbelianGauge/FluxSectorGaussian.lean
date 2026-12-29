/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ZeroFluxGaussianDomination
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.TorusHodge

/-!
# Gaussian suppression of magnetic flux sectors

This file owns the harmonic representative of an integer flux sector on a cubic three-torus.
Flux quantization and the torus Hodge decomposition identify its pairing and squared norm. The
all-sector Gaussian-domination estimate then gives the sector bound in VTM1 Proposition 4.1
(`prop:transfer-flux-defect`, lines 870--890).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain Real
open scoped BigOperators

namespace AbelianGauge

/-- The constant curvature with flux `w` on the cubic torus of side `n`. -/
def fluxHarmonic (n : ℕ) [NeZero n] (r : ℝ)
    (w : Set.powersetCard (Fin 3) 2 → ℤ) :
    CubicalCell (Fin 3 → ZMod n) (Fin 3) 2 → ℝ :=
  fun σ ↦ r * w σ.dirs / n ^ 2

/-- The finitely supported source associated with the constant flux curvature. -/
def fluxHarmonicSource (n : ℕ) [NeZero n] (r : ℝ)
    (w : Set.powersetCard (Fin 3) 2 → ℤ) :
    CubicalCell (Fin 3 → ZMod n) (Fin 3) 2 →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm (fluxHarmonic n r w)

@[simp]
theorem fluxHarmonicSource_apply (n : ℕ) [NeZero n] (r : ℝ)
    (w : Set.powersetCard (Fin 3) 2 → ℤ)
    (σ : CubicalCell (Fin 3 → ZMod n) (Fin 3) 2) :
    fluxHarmonicSource n r w σ = fluxHarmonic n r w σ := by
  simp [fluxHarmonicSource]

/-- The periods of the constant representative are exactly `r w`. -/
theorem periods_fluxHarmonic (n : ℕ) [NeZero n] (r : ℝ)
    (w : Set.powersetCard (Fin 3) 2 → ℤ) (x : Fin 3 → ZMod n) :
    periods x (fluxHarmonic n r w) = fun I ↦ r * w I := by
  funext I
  change periods x (LinearMap.funLeft ℝ ℝ CubicalCell.dirs
    (fun J ↦ r * (w J : ℝ) / n ^ 2)) I = r * w I
  rw [periods_funLeft_dirs]
  simp only [Finset.prod_const, Set.powersetCard.card_eq, pow_two]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]

/-- A field strength minus the constant representative of its sector is exact. -/
theorem fieldStrength_sub_fluxHarmonic_mem_coboundaries (n : ℕ) [NeZero n]
    (r : ℝ) (c : Configuration
      (fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → ZMod n)) r 1) :
    fieldStrength (fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → ZMod n)) r 1 c -
        fluxHarmonic n r (fluxSector (fun _ : Fin 3 ↦ n) r 1 c) ∈
      coboundaries ℝ (fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → ZMod n)) 2 := by
  have hclosed : fieldStrength
        (fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → ZMod n)) r 1 c -
      fluxHarmonic n r (fluxSector (fun _ : Fin 3 ↦ n) r 1 c) ∈
        cocycles ℝ (fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → ZMod n)) 2 := by
    rw [mem_cocycles_iff, map_sub, coboundary_fieldStrength]
    have hh := coboundary_funLeft_dirs
      (n := fun _ : Fin 3 ↦ n) (k := 2)
      (fun I ↦ r * (fluxSector (fun _ : Fin 3 ↦ n) r 1 c I : ℝ) / n ^ 2)
    change 0 - coboundary _ 2 (fluxHarmonic n r _) = 0
    rw [show fluxHarmonic n r _ = LinearMap.funLeft ℝ ℝ CubicalCell.dirs
      (fun I ↦ r * (fluxSector (fun _ : Fin 3 ↦ n) r 1 c I : ℝ) / n ^ 2) from rfl,
      hh, sub_zero]
  rw [mem_coboundaries_iff_periods_eq_zero hclosed]
  rw [map_sub, periods_fieldStrength, periods_fluxHarmonic]
  ext I
  simp

/-- The harmonic source pairs with a field in its sector by its squared norm. -/
theorem pairing_fluxHarmonicSource_fieldStrength (n : ℕ) [NeZero n]
    (r : ℝ) (c : Configuration
      (fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → ZMod n)) r 1) :
    RandomField.pairing
        (fluxHarmonicSource n r (fluxSector (fun _ : Fin 3 ↦ n) r 1 c))
        (fieldStrength (fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → ZMod n)) r 1 c) =
      RandomField.normSq
        (fluxHarmonicSource n r (fluxSector (fun _ : Fin 3 ↦ n) r 1 c)) := by
  obtain ⟨v, hv⟩ := LinearMap.mem_range.1
    (fieldStrength_sub_fluxHarmonic_mem_coboundaries n r c)
  rw [RandomField.pairing_eq_sum_mul, RandomField.normSq_eq_sum_sq]
  simp only [fluxHarmonicSource_apply]
  have horth := sum_coboundary_mul_funLeft_dirs
    (n := fun _ : Fin 3 ↦ n) v
    (fun I ↦ r * (fluxSector (fun _ : Fin 3 ↦ n) r 1 c I : ℝ) / n ^ 2)
  have hfield : fieldStrength
      (fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → ZMod n)) r 1 c =
        coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → ZMod n)) 1 v +
          fluxHarmonic n r (fluxSector (fun _ : Fin 3 ↦ n) r 1 c) := by
    rw [← sub_eq_iff_eq_add, ← hv, coboundaryₗ_apply]
  rw [hfield]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [show (∑ x, fluxHarmonic n r _ x * coboundary _ 1 v x) = 0 by
    simpa [fluxHarmonic, mul_comm] using horth, zero_add]
  simp [pow_two]

/-- The squared norm of the sector curvature is `r² |w|² / n`. -/
theorem normSq_fluxHarmonicSource (n : ℕ) [NeZero n] (r : ℝ)
    (w : Set.powersetCard (Fin 3) 2 → ℤ) :
    RandomField.normSq (fluxHarmonicSource n r w) =
      r ^ 2 / n * ∑ I, (w I : ℝ) ^ 2 := by
  rw [RandomField.normSq_eq_sum_sq]
  simp only [fluxHarmonicSource_apply]
  rw [← Equiv.sum_comp
    (CubicalCell.equivProd (X := Fin 3 → ZMod n) (ι := Fin 3) (k := 2)).symm
    (fun σ ↦ fluxHarmonic n r w σ ^ 2), Fintype.sum_prod_type]
  simp only [CubicalCell.equivProd_symm_apply, fluxHarmonic]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const]
  simp only [Finset.card_univ, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
  push_cast
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [hn]
  rw [← Finset.sum_div]
  field_simp [hn]
  rw [Finset.mul_sum]

/-- The flux-`w` sector of the chamber-law configuration space. -/
def fluxSectorSet (n : ℕ) [NeZero n] (r : ℝ)
    (w : Set.powersetCard (Fin 3) 2 → ℤ) :
    Set (Configuration
      (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single ν 1)) r 1) :=
  configurationCongr r 1 (cubicProjHom_steps (fun _ : Fin 3 ↦ n)).symm ⁻¹'
    {c | fluxSector (fun _ : Fin 3 ↦ n) r 1 c = w}

/-- The probability of one flux sector under a measure on chamber configurations. -/
def fluxSectorProbability (n : ℕ) [NeZero n] (r : ℝ)
    (μ : Measure (Configuration
      (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single ν 1)) r 1))
    (w : Set.powersetCard (Fin 3) 2 → ℤ) : ℝ :=
  (μ (fluxSectorSet n r w)).toReal

/-- Gaussian domination suppresses a sector by its harmonic Maxwell energy. -/
theorem measure_fluxSectorSet_le_exp (n : ℕ) [NeZero n] (r : ℝ)
    (w : Set.powersetCard (Fin 3) 2 → ℤ)
    (μ : Measure (Configuration
      (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single ν 1)) r 1))
    (hμ : RandomField.IsGaussianDominated (1 / 2)
      (μ.map (fieldStrength
        (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single ν 1)) r 1))) :
    μ (fluxSectorSet n r w) ≤
      ENNReal.ofReal (Real.exp
        (-(r ^ 2 / n * ∑ I, (w I : ℝ) ^ 2) / 2)) := by
  let β := fluxHarmonicSource n r w
  let F := fieldStrength
    (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single ν 1)) r 1
  have hevent : MeasurableSet
      {u | RandomField.normSq β ≤ RandomField.pairing β u} :=
    measurableSet_le measurable_const (RandomField.measurable_pairing β)
  have hsubset : fluxSectorSet n r w ⊆
      F ⁻¹' {u | RandomField.normSq β ≤ RandomField.pairing β u} := by
    intro c hc
    change RandomField.normSq β ≤ RandomField.pairing β (F c)
    let c' := configurationCongr r 1
      (cubicProjHom_steps (fun _ : Fin 3 ↦ n)).symm c
    have hp := pairing_fluxHarmonicSource_fieldStrength n r c'
    have hc' : fluxSector (fun _ : Fin 3 ↦ n) r 1 c' = w := hc
    rw [hc'] at hp
    rw [fieldStrength_configurationCongr
      (cubicProjHom_steps (fun _ : Fin 3 ↦ n)).symm c] at hp
    exact hp.ge
  calc
    μ (fluxSectorSet n r w) ≤
        μ (F ⁻¹' {u | RandomField.normSq β ≤ RandomField.pairing β u}) :=
      measure_mono hsubset
    _ = (μ.map F) {u | RandomField.normSq β ≤ RandomField.pairing β u} := by
      rw [Measure.map_apply measurable_fieldStrength hevent]
    _ ≤ ENNReal.ofReal
        (Real.exp ((1 / 2 : ℝ) * RandomField.normSq β -
          RandomField.normSq β)) := by
      simpa using
        hμ.measure_le_exp_sub_of_le_pairing β (RandomField.normSq β)
    _ = ENNReal.ofReal (Real.exp
        (-(r ^ 2 / n * ∑ I, (w I : ℝ) ^ 2) / 2)) := by
      rw [show RandomField.normSq β =
        r ^ 2 / n * ∑ I, (w I : ℝ) ^ 2 by
          exact normSq_fluxHarmonicSource n r w]
      norm_num
      ring_nf

/-- Real-valued form of `measure_fluxSectorSet_le_exp`. -/
theorem fluxSectorProbability_le_exp (n : ℕ) [NeZero n] (r : ℝ)
    (w : Set.powersetCard (Fin 3) 2 → ℤ)
    (μ : Measure (Configuration
      (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single ν 1)) r 1))
    (hμ : RandomField.IsGaussianDominated (1 / 2)
      (μ.map (fieldStrength
        (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single ν 1)) r 1))) :
    fluxSectorProbability n r μ w ≤
      Real.exp (-(r ^ 2 / n * ∑ I, (w I : ℝ) ^ 2) / 2) := by
  rw [fluxSectorProbability]
  calc
    (μ (fluxSectorSet n r w)).toReal ≤
        (ENNReal.ofReal (Real.exp
          (-(r ^ 2 / n * ∑ I, (w I : ℝ) ^ 2) / 2))).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (measure_fluxSectorSet_le_exp n r w μ hμ)
    _ = _ := ENNReal.toReal_ofReal (Real.exp_pos _).le

/-- The sector estimate at the physical period `r_q = 2π/q`. -/
theorem fluxSectorProbability_le_exp_charge (n : ℕ) [NeZero n] {q : ℝ}
    (hq : 0 < q) (w : Set.powersetCard (Fin 3) 2 → ℤ)
    (μ : Measure (Configuration
      (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single ν 1))
        (2 * Real.pi / q) 1))
    (hμ : RandomField.IsGaussianDominated (1 / 2)
      (μ.map (fieldStrength
        (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single ν 1))
          (2 * Real.pi / q) 1))) :
    fluxSectorProbability n (2 * Real.pi / q) μ w ≤
      Real.exp (-(2 * Real.pi ^ 2 / (q ^ 2 * n) *
        ∑ I, (w I : ℝ) ^ 2)) := by
  have h := fluxSectorProbability_le_exp n (2 * Real.pi / q) w μ hμ
  convert h using 1
  congr 2
  field_simp [hq.ne', Nat.cast_ne_zero.mpr (NeZero.ne n)]

/-- The physical sector estimate for the chamber law, obtained from its slab Gaussian
domination without an additional analytic hypothesis. -/
theorem chamberLaw_fluxSectorProbability_le_exp_charge
    {s : Type*} [Fintype s] [DecidableEq s] (n : ℕ) [NeZero n]
    (hn : 2 ≤ n) {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0)
    {weight : Fin 4 → ℝ} (hw : ∀ i, weight i ≠ 0)
    (hw0 : 0 ≤ weight 0) (hw3 : 0 ≤ weight (Fin.last 3))
    {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    (sector : Set.powersetCard (Fin 3) 2 → ℤ) :
    fluxSectorProbability n (2 * Real.pi / q)
        (chamberLaw (cubicProjHom fun _ : Fin 3 ↦ n) σ weight ρ M
          (cubicBackground (fun _ : Fin 3 ↦ n) 1) (2 * Real.pi / q)) sector ≤
      Real.exp (-(2 * Real.pi ^ 2 / (q ^ 2 * n) *
        ∑ I, (sector I : ℝ) ^ 2)) := by
  apply fluxSectorProbability_le_exp_charge n hq sector
  exact isGaussianDominated_map_fieldStrength_chamberLaw_cubicBackground
    (n := 2) (m := fun _ : Fin 3 ↦ n) hσ hσσ hw hw0 hw3 hρ M
    (div_pos (mul_pos two_pos Real.pi_pos) hq) (l := [0, 1, 2]) (by simp)
    (by norm_num) (by intro _ _; exact hn)

end AbelianGauge
