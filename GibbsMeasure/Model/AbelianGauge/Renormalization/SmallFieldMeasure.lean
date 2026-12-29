/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensityPositivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TwistAverageSmallFieldRatio

/-!
# The small-field measure

QED3.tex 31a47c5, proof of prop:interacting-complement: the measure
eq:interacting-small-field-measure (l.19114–19119),
`v_sf(dθ dA) = χ_*(A) Y_*^x(A + c_θ; 0) / ν̄(F_N) · dθ/(2π)³ · dm_*(A)`, a finite positive measure
on `[-π, π]³ × {χ_* = 1}` (l.19078–19080) whose mass at zero mark is `μ̄(𝔊) ∈ [1 - ϖ₀, 1]`
(l.19151–19152). The clause of the print is existential: the measure is the witness of the
statements below, a density measure on `vol|_{[-π,π]³} ⊗ m_*`.

* Weaker than the print, first: `Y_*^x` is the carrier's iterated box density `towerFineDensity`
  in the printed units of `setIntegral_towerGood_fineWeight_eq_printedUnits` (its identification
  with the terminal function is eq:term-iterated-density, not stated here); the fine weight is the
  carrier's `fineWeight` (periodic normalisation) at a real base external field `r`; the mass
  bounds are at `r = 0`, under the hypotheses of `twistAverage_towerGood_div_eq_measureReal`; the
  support of `m_*` is read as the range of the terminal field (the print's `V_t(T_*^0)`,
  l.13908–13912, is not used).
* `exists_smallFieldMeasure_of_real`: a finite measure, null off `[-π, π]³ × {χ_* = 1}`, of density
  `1_{[-π,π]³ × {χ_* = 1}} (2π)^{-3} Y_r(c_k (A + c_θ)) / ν̄_r(F_N)`, nonnegative at every point of
  the support of `m_*`, of mass `ν̄_r(𝔊) / ν̄_r(F_N)`.
* `exists_smallFieldMeasure_mass_mem`: at `r = 0` the mass is `μ̄(𝔊)`, in `[1 - ϖ₀, 1]`, and the
  tail eq:interacting-small-field-tail holds.

## References

* QED3.tex 31a47c5 prop:interacting-complement l.19067–19155, thm:term-density l.14140–14163.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]

/-- **The small-field measure at a real base field** (QED3.tex 31a47c5
eq:interacting-small-field-measure l.19114–19119; the measure of prop:interacting-complement,
l.19078–19080; the positivity of its density, l.19120–19141; its mass, l.19147–19152). Weaker than
the print, first: `Y = towerFineDensity` in printed units (its identification with `Y_*^x` is
owed), the carrier's periodic `fineWeight` at the real base external field `r`, the support of
`m_*` read as the range of `c_k⁻¹ A_*`. For the doubled spins of Hermitian `σ`, nonnegative
weights, `ρ ≥ 0`, `M - ρ/2 Σw > 0`, `m ≥ 0` and `p_* > 0`: there is a finite measure `v`, null off
`[-π, π]³ × {χ_* = 1}`, with `∫ g dv = ∫ D g d(vol|_{[-π,π]³} ⊗ m_*)` for EVERY `g`, where
`D(θ, A) = 1_{[-π,π]³ × {χ_* = 1}} (2π)^{-3} Y_r(c_k (A + c_θ)) / ν̄_r(F_N)` and
`ν̄_r(Φ) = ∫ dθ/(2π)³ ∫ Φ w_N(A(G) + H_θ + r) dγ_{N'}(G)`; `D ≥ 0` at every point whose field lies
in the range of the terminal field; the mass of `v` is `ν̄_r(𝔊) / ν̄_r(F_N)`. -/
theorem exists_smallFieldMeasure_of_real (hL : Odd L) (k N : ℕ) [NeZero N]
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : 0 ≤ ρ) {M m : ℝ} (hM : 0 < M - ρ / 2 * ∑ i, w i)
    (hm : 0 ≤ m) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (qb : Fin k → ℝ) (εv q : ℝ)
    (r : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ v : Measure ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)),
      IsFiniteMeasure v ∧
      v ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p)ᶜ = 0 ∧
      (∀ x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ),
        x.2 ∈ Set.range (fun y ↦
          (towerCurlScale L (Fin 3) k)⁻¹ • towerTerminalField (Fin 3) L k N y) →
        0 ≤ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
          terminalSmall (Fin 3) N p).indicator (fun x ↦ ((2 * Real.pi) ^ 3)⁻¹ •
            towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N qb εv q M m
              (fun l ↦ (r l : ℂ)) (towerCurlScale L (Fin 3) k •
                (x.2 + fun l ↦ x.1 l.dir / (q * towerCurlScale L (Fin 3) k * N))) /
            (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
              ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
                (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
                ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                  θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ (r l : ℂ))
              ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
                (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))) x) ∧
      (∀ g : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
        ∫ x, g x ∂v = ∫ x, ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
          terminalSmall (Fin 3) N p).indicator (fun x ↦ ((2 * Real.pi) ^ 3)⁻¹ •
            towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N qb εv q M m
              (fun l ↦ (r l : ℂ)) (towerCurlScale L (Fin 3) k •
                (x.2 + fun l ↦ x.1 l.dir / (q * towerCurlScale L (Fin 3) k * N))) /
            (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
              ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
                (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
                ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                  θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ (r l : ℂ))
              ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
                (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))) x * g x
          ∂((volume.restrict (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)).prod
            ((towerTerminalLaw (Fin 3) L k N).map fun A ↦ (towerCurlScale L (Fin 3) k)⁻¹ • A))) ∧
      ((v.real Set.univ : ℝ) : ℂ) =
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in towerGood (Fin 3) L b k N qb
              (towerCurlScale L (Fin 3) k * p),
            fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
              w ρ εv q M m ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ (r l : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ (r l : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) := by
  have hBm : MeasurableSet (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hSm := (isClosed_terminalSmall (ι := Fin 3) N p).measurableSet
  have hTm := hBm.prod hSm
  have : IsFiniteMeasure (volume.restrict
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)) :=
    isFiniteMeasure_restrict.2 (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top.ne
  have := isProbabilityMeasure_towerTerminalLaw (ι := Fin 3) (L := L) k N
  have hc0 : (0 : ℝ) ≤ ((2 * Real.pi) ^ 3)⁻¹ := by positivity
  have hcnn : ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (g : Ω → ℂ),
      (∀ y, 0 ≤ g y) → 0 ≤ ∫ y, g y ∂ν := by
    intro Ω _ ν g hg
    have hgr : ∀ y, g y = ((g y).re : ℂ) := fun y ↦
      Complex.eq_re_of_ofReal_le (by rw [Complex.ofReal_zero]; exact hg y)
    rw [integral_congr_ae (ae_of_all _ hgr), integral_complex_ofReal]
    exact Complex.zero_le_real.2 (integral_nonneg fun y ↦ (Complex.nonneg_iff.1 (hg y)).1)
  have hfw : ∀ (θ : Fin 3 → ℝ)
      (G : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3))),
      0 ≤ fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
        w ρ εv q M m ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
          θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ (r l : ℂ)) := by
    intro θ G
    have e : ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
        θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ (r l : ℂ)) =
        fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
          θ l.dir / (q * (towerSize L N k : ℕ)) + r l : ℝ) : ℂ) := by
      funext l
      simp
    rw [e]
    exact (fineWeight_ofReal_pos (towerSize L N k) hσ hw hρ hM (by linarith) εv q _).le
  have hF0 : (0 : ℂ) ≤ ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
      ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
        ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
          θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ (r l : ℂ))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
    refine hcnn _ _ fun θ ↦ ?_
    rw [Complex.real_smul]
    exact mul_nonneg (Complex.zero_le_real.2 hc0) (hcnn _ _ fun G ↦ hfw θ G)
  revert hF0
  generalize (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
      ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
        ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
          θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ (r l : ℂ))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) = nf
  intro hF0
  obtain ⟨n, rfl⟩ : ∃ n : ℝ, nf = n :=
    ⟨nf.re, Complex.eq_re_of_ofReal_le (by rw [Complex.ofReal_zero]; exact hF0)⟩
  have hn0 : 0 ≤ n := Complex.zero_le_real.1 hF0
  have hYc : Continuous fun x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
      towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N qb εv q M m
        (fun l ↦ (r l : ℂ)) (towerCurlScale L (Fin 3) k •
          (x.2 + fun l ↦ x.1 l.dir / (q * towerCurlScale L (Fin 3) k * N))) :=
    (continuous_towerFineDensity _ w ρ b k N qb εv q M m _).comp (by fun_prop)
  obtain ⟨C, hC⟩ := exists_norm_towerFineDensity_le (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b
    k N qb εv q M m (fun l ↦ (r l : ℂ))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  generalize hfD : (fun x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
    ((2 * Real.pi) ^ 3)⁻¹ • towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N qb
      εv q M m (fun l ↦ (r l : ℂ)) (towerCurlScale L (Fin 3) k •
        (x.2 + fun l ↦ x.1 l.dir / (q * towerCurlScale L (Fin 3) k * N))) / (n : ℂ)) = fD
  have hfDc : Continuous fD := by
    rw [← hfD]
    exact ((continuous_const : Continuous fun _ : (Fin 3 → ℝ) ×
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦ ((2 * Real.pi) ^ 3)⁻¹).smul hYc).div_const _
  have hfDb : ∀ x, ‖fD x‖ ≤ ((2 * Real.pi) ^ 3)⁻¹ * C / n := by
    intro x
    subst hfD
    beta_reduce
    rw [norm_div, norm_smul, Real.norm_of_nonneg hc0, Complex.norm_of_nonneg hn0]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC _) hc0) hn0
  have hfDpos : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
      terminalSmall (Fin 3) N p, x.2 ∈ Set.range (fun y ↦
        (towerCurlScale L (Fin 3) k)⁻¹ • towerTerminalField (Fin 3) L k N y) → 0 ≤ fD x := by
    intro x hx hx2
    subst hfD
    beta_reduce
    rw [Complex.real_smul, div_eq_mul_inv, ← Complex.ofReal_inv]
    exact mul_nonneg (mul_nonneg (Complex.zero_le_real.2 hc0)
      (towerFineDensity_nonneg_of_mem_terminalSmall hL k N hσ hw hρ hM hm b qb εv q r hp x.1
        hx.2 hx2)) (Complex.zero_le_real.2 (inv_nonneg.2 hn0))
  have hind0 : ∀ x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ),
      x.2 ∈ Set.range (fun y ↦
        (towerCurlScale L (Fin 3) k)⁻¹ • towerTerminalField (Fin 3) L k N y) →
      0 ≤ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p).indicator fD x := by
    intro x hx2
    by_cases hx : x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p
    · rw [Set.indicator_of_mem hx]
      exact hfDpos x hx hx2
    · rw [Set.indicator_of_notMem hx]
  have hDm : Measurable fun x ↦ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
      terminalSmall (Fin 3) N p).indicator fD x := hfDc.measurable.indicator hTm
  have hDb : ∀ x, ‖((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
      terminalSmall (Fin 3) N p).indicator fD x‖ ≤ ((2 * Real.pi) ^ 3)⁻¹ * C / n := by
    intro x
    by_cases hx : x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p
    · rw [Set.indicator_of_mem hx]
      exact hfDb x
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact div_nonneg (mul_nonneg hc0 hC0) hn0
  have hDint : Integrable (fun x ↦ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
      terminalSmall (Fin 3) N p).indicator fD x)
      ((volume.restrict (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)).prod
        ((towerTerminalLaw (Fin 3) L k N).map fun A ↦ (towerCurlScale L (Fin 3) k)⁻¹ • A)) :=
    Integrable.of_bound hDm.aestronglyMeasurable _ (ae_of_all _ hDb)
  have hDrem : Measurable fun x ↦ (((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
      terminalSmall (Fin 3) N p).indicator fD x).re := Complex.measurable_re.comp hDm
  have hDre : Integrable (fun x ↦ (((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
      terminalSmall (Fin 3) N p).indicator fD x).re)
      ((volume.restrict (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)).prod
        ((towerTerminalLaw (Fin 3) L k N).map fun A ↦ (towerCurlScale L (Fin 3) k)⁻¹ • A)) :=
    Integrable.of_bound hDrem.aestronglyMeasurable (((2 * Real.pi) ^ 3)⁻¹ * C / n)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (hDb x))
  have hTmeas : Measurable fun y : EuclideanSpace ℝ (TowerCoord (Fin 3) L N k) ↦
      (towerCurlScale L (Fin 3) k)⁻¹ • towerTerminalField (Fin 3) L k N y :=
    ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (TowerCoord (Fin 3) L N k) ↦
      (towerCurlScale L (Fin 3) k)⁻¹).smul
        (continuous_towerTerminalField (ι := Fin 3) (L := L) k N)).measurable
  have hmap : (towerTerminalLaw (Fin 3) L k N).map (fun A ↦ (towerCurlScale L (Fin 3) k)⁻¹ • A) =
      (stdGaussian (EuclideanSpace ℝ (TowerCoord (Fin 3) L N k))).map
        (fun y ↦ (towerCurlScale L (Fin 3) k)⁻¹ • towerTerminalField (Fin 3) L k N y) := by
    rw [towerTerminalLaw_eq k N hL, Measure.map_map (measurable_const_smul _)
      (continuous_towerTerminalField (ι := Fin 3) (L := L) k N).measurable]
    rfl
  have hae : ∀ᵐ x ∂((volume.restrict
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)).prod
        ((towerTerminalLaw (Fin 3) L k N).map fun A ↦ (towerCurlScale L (Fin 3) k)⁻¹ • A)),
      0 ≤ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p).indicator fD x := by
    have hmeas : MeasurableSet {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
        0 ≤ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
          terminalSmall (Fin 3) N p).indicator fD x} :=
      measurableSet_le measurable_const hDm
    refine (Measure.ae_prod_iff_ae_ae hmeas).2 (ae_of_all _ fun θ ↦ ?_)
    rw [hmap]
    exact (ae_map_iff hTmeas.aemeasurable (hmeas.preimage measurable_prodMk_left)).2
      (ae_of_all _ fun y ↦ hind0 _ ⟨y, rfl⟩)
  have hdens : ∀ g : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
      ∫ x, g x ∂(((volume.restrict
        (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)).prod
          ((towerTerminalLaw (Fin 3) L k N).map fun A ↦
            (towerCurlScale L (Fin 3) k)⁻¹ • A)).withDensity fun x ↦
          ENNReal.ofReal (((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
            terminalSmall (Fin 3) N p).indicator fD x).re) =
        ∫ x, ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
            terminalSmall (Fin 3) N p).indicator fD x * g x
          ∂((volume.restrict (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)).prod
            ((towerTerminalLaw (Fin 3) L k N).map fun A ↦
              (towerCurlScale L (Fin 3) k)⁻¹ • A)) := by
    intro g
    have hfm : Measurable fun x ↦ (((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p).indicator fD x).re.toNNReal := hDrem.real_toNNReal
    refine (integral_withDensity_eq_integral_smul hfm g).trans (integral_congr_ae ?_)
    filter_upwards [hae] with x hx
    have hxr : ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p).indicator fD x =
        ((((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
          terminalSmall (Fin 3) N p).indicator fD x).re : ℂ) :=
      Complex.eq_re_of_ofReal_le (by rw [Complex.ofReal_zero]; exact hx)
    rw [NNReal.smul_def, Real.coe_toNNReal _ (Complex.nonneg_iff.1 hx).1, Complex.real_smul,
      ← hxr]
  refine ⟨((volume.restrict (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)).prod
      ((towerTerminalLaw (Fin 3) L k N).map fun A ↦
        (towerCurlScale L (Fin 3) k)⁻¹ • A)).withDensity fun x ↦
      ENNReal.ofReal (((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p).indicator fD x).re,
    isFiniteMeasure_withDensity_ofReal hDre.hasFiniteIntegral, ?_, hind0, hdens, ?_⟩
  · rw [withDensity_apply _ hTm.compl]
    refine setLIntegral_eq_zero hTm.compl fun x hx ↦ ?_
    have hx' : x ∉ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p := hx
    simp only [Set.indicator_of_notMem hx', Complex.zero_re, ENNReal.ofReal_zero, Pi.zero_apply]
  · have h1 := hdens fun _ ↦ 1
    simp only [integral_const, Complex.real_smul, mul_one] at h1
    refine h1.trans ?_
    rw [integral_prod _ hDint, ← integral_div]
    refine setIntegral_congr_fun hBm fun θ hθ ↦ ?_
    beta_reduce
    have hB := setIntegral_towerGood_fineWeight_eq_printedUnits hL k N
      (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b qb p (fun _ ↦ (1 : ℂ)) measurable_const
      (CΦ := 1) (fun _ ↦ by simp) εv q M m (fun l ↦ (r l : ℂ)) θ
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

/-- **The small-field measure, its mass and its tail** (QED3.tex 31a47c5 prop:interacting-complement
l.19078–19080: "a finite positive measure `v_sf` on `[-π,π]³ × {A ∈ V_t(T_*^0) : χ_*(A) = 1}`, of
mass in `[1 - ϖ₀, 1]`"; the measure eq:interacting-small-field-measure l.19114–19119; "at `t = 0`
the mass is `μ̄(𝔊)`, which lies in `[1 - ϖ₀, 1]`", l.19151–19152; the tail
eq:interacting-small-field-tail l.19095–19097). Weaker than the print, first: as
`exists_smallFieldMeasure_of_real` at the base field `0`, and under the hypotheses of
`twistAverage_towerGood_div_eq_measureReal` and `zeroFlux_tower_complement_sub_one_le_printed`
(weaker than the print as there); `ϖ₀ = 18 ℓ_*³ e^{-p_{0*}/2} + 6 ℓ_*³ e^{-(p_*-1)²/(2C₀²)}`
(eq:interacting-complement-constants l.19053–19054), `ℓ_* = N`, `p_{0*} = v^{p₀}`, `p_* = p`. There
is a finite measure `v_sf`, null off `[-π, π]³ × {χ_* = 1}`, of density
`1_{[-π,π]³ × {χ_* = 1}} (2π)^{-3} Y_0(c_k (A + c_θ)) / ν̄(F_N)` against `vol|_{[-π,π]³} ⊗ m_*`,
nonnegative on the support of `m_*`, whose mass is `μ̄(𝔊)`, with `1 - ϖ₀ ≤ μ̄(𝔊) ≤ 1` and
`μ̄(F_N \ 𝔊⁻) ≤ ϖ₀`. -/
theorem exists_smallFieldMeasure_mass_mem (hL : Odd L) (hL2 : 2 ≤ L) (k N : ℕ) [NeZero N]
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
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
    (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {p : ℝ} (hp : 1 ≤ p) :
    ∃ vsf : Measure ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)),
      IsFiniteMeasure vsf ∧
      vsf ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p)ᶜ = 0 ∧
      (∀ x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ),
        x.2 ∈ Set.range (fun y ↦
          (towerCurlScale L (Fin 3) k)⁻¹ • towerTerminalField (Fin 3) L k N y) →
        0 ≤ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
          terminalSmall (Fin 3) N p).indicator (fun x ↦ ((2 * Real.pi) ^ 3)⁻¹ •
            towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N
              (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q M₀ m 0
              (towerCurlScale L (Fin 3) k •
                (x.2 + fun l ↦ x.1 l.dir / (q * towerCurlScale L (Fin 3) k * N))) /
            (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
              ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
                (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
                (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                  θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
              ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
                (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))) x) ∧
      (∀ g : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
        ∫ x, g x ∂vsf = ∫ x, ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
          terminalSmall (Fin 3) N p).indicator (fun x ↦ ((2 * Real.pi) ^ 3)⁻¹ •
            towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N
              (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q M₀ m 0
              (towerCurlScale L (Fin 3) k •
                (x.2 + fun l ↦ x.1 l.dir / (q * towerCurlScale L (Fin 3) k * N))) /
            (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
              ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
                (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
                (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                  θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
              ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
                (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))) x * g x
          ∂((volume.restrict (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)).prod
            ((towerTerminalLaw (Fin 3) L k N).map fun A ↦ (towerCurlScale L (Fin 3) k)⁻¹ • A))) ∧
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
      ((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m)
          (2 * Real.pi / q)).map
        (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
          (2 * Real.pi / q) 1))
        {F | plaquetteRelabel 2 _ (WithLp.toLp 2 F) ∈
          (towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀ - 1)
            (towerCurlScale L (Fin 3) k * (p - 1)))ᶜ} ≤
        ENNReal.ofReal (18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
          6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨vsf, hfin, hsupp, hpos, hdens, hmass⟩ := exists_smallFieldMeasure_of_real hL k N hσ
    (fun i ↦ (hw i).le) hρ0 hM₀ hm b (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
    0 hp0
  have h0 : (fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
      (((0 : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ) l : ℝ) : ℂ)) = 0 := by
    funext l
    simp
  rw [h0] at hpos hdens hmass
  simp only [add_zero] at hpos hdens hmass
  obtain ⟨hC1, hC2, hC3⟩ := twistAverage_towerGood_div_eq_measureReal hL hL2 k N b hq hσ hσσ hw
    hρ0 hρ1 M₀ m εv hM₀ f hf hl hk hside hv h28 hC₀ hp
  have hSg := (isClosed_towerGood (ι := Fin 3) (L := L) b k N
    (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
    (towerCurlScale L (Fin 3) k * p)).measurableSet
  have hnum : (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
      ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p),
        fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
          w ρ εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
            θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) =
      ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
        ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, (((towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)).indicator 1 G : ℝ) : ℂ) *
          fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
            w ρ εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    beta_reduce
    rw [← integral_indicator hSg]
    refine congrArg (fun z : ℂ ↦ ((2 * Real.pi) ^ 3)⁻¹ • z)
      (integral_congr_ae (ae_of_all _ fun G ↦ ?_))
    beta_reduce
    by_cases hG : G ∈ towerGood (Fin 3) L b k N
        (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k * p)
    · simp [hG]
    · simp [hG]
  have hreal : vsf.real Set.univ =
      (zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m)
        (2 * Real.pi / q)).real
      ((fun x ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
        (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
          (Pi.single ν 1)) (2 * Real.pi / q) 1 x))) ⁻¹'
        towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)) :=
    Complex.ofReal_injective (hmass.trans (by rw [hnum]; exact hC1))
  refine ⟨vsf, hfin, hsupp, hpos, hdens, hreal, ?_, ?_, ?_⟩
  · rw [hreal]
    exact hC2
  · rw [hreal]
    exact hC3
  · exact zeroFlux_tower_complement_sub_one_le_printed hL hL2 k N b hσ hσσ hw hρ1 (M₀ + m)
      (div_pos (mul_pos two_pos Real.pi_pos) hq) hl hk hside hv h28 hC₀ hp

end AbelianGauge
