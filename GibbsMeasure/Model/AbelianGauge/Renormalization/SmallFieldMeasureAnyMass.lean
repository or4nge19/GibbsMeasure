/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallFieldSeam

/-!
# The small-field measure at every real mass

QED3.tex 31a47c5, prop:interacting-complement (l.19078–19084, proof l.19114–19152), at every real
mass `m`: the print makes no sign assumption on the mass ("a positive determinant integral for
every real `M`, without a sign assumption on `m`", l.905–906; the tuned mass has a bound and no
sign, l.13765–13768). The fine weight `w_N(B) = e^{-ε^v |X|} det 𝒟_{M+m}[e^{iqB}] / det 𝒟_M[1]` is
nonnegative at every real field and every real `m` (its numerator is `|det 𝒟̄|²`, its denominator
positive for `M - ρ/2 Σw > 0`), and that nonnegativity is all that the positivity of the density,
the measure, its mass and the representation use: no strict positivity of a normaliser at a mass
of either sign is used.

* `fineWeight_ofReal_nonneg`: `w_N(B) ≥ 0` at every real field and every real `m`.
* `towerFineDensity_nonneg_of_mem_terminalSmall'`, `exists_smallFieldMeasure_of_real'`,
  `exists_smallFieldMeasure_mass_mem'`, `exists_smallFieldMeasure_representation_of_stop'`,
  `exists_smallFieldMeasure_representation_of_seamStop'`: the statements of the same names
  without the prime, without the hypothesis `0 ≤ m`.

## References

* QED3.tex 31a47c5 l.905–906, l.13765–13768, prop:interacting-complement l.19067–19155.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The fine weight is nonnegative at every real field and every real mass** (QED3.tex 31a47c5
l.19122–19123, "for real marks, the original fine law is nonnegative", with l.905–906: no sign
assumption on the mass `m`): for the doubled spins `diag(σ_μ, -σ_μ)` of Hermitian `σ`,
nonnegative weights, `ρ ≥ 0` and `M - ρ/2 Σw > 0`, `w_N(B) ≥ 0` for every real link field `B`
and every real `m`. The numerator `det 𝒟_{M+m}[e^{iqB}] = |det 𝒟̄|²` is nonnegative at every mass
(`det_chamberDirac_fromBlocks_neg_nonneg`); the denominator `det 𝒟_M[1]` is positive. -/
theorem fineWeight_ofReal_nonneg (T : ℕ) [NeZero T] {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {M : ℝ} (hM : 0 < M - ρ / 2 * ∑ i, w i) (m εv q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) :
    0 ≤ fineWeight (ZMod.torusCast T) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
      (fun l ↦ (B l : ℂ)) := by
  have hnum : 0 ≤ det (chamberDiracC (ZMod.torusCast T) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
      w ρ (M + m) (linkPhaseC q fun l ↦ (B l : ℂ))) := by
    rw [linkPhaseC_ofReal_eq_circle, chamberDiracC_coe]
    exact det_chamberDirac_fromBlocks_neg_nonneg (ZMod.torusCast T) w ρ (M + m) _ hσ
  have hden := det_chamberDiracC_one_pos T hσ hw hρ hM
  have hnum' := Complex.eq_re_of_ofReal_le (Complex.ofReal_zero.trans_le hnum)
  rw [fineWeight, hnum', ← ofReal_re_eq_of_pos hden, ← Complex.ofReal_mul,
    ← Complex.ofReal_div]
  exact Complex.zero_le_real.2 (div_nonneg (mul_nonneg (Real.exp_pos _).le
    (Complex.nonneg_iff.1 hnum).1) (Complex.pos_iff.1 hden).1.le)

variable {L : ℕ} [NeZero L]

/-- **The density of the small-field measure is nonnegative at real marks, at every real mass**
(QED3.tex 31a47c5 l.19120–19141; the print assumes no sign of the mass, l.905–906, and bounds
the tuned mass without a sign, l.13765–13768). Weaker than the print, first: as in
`towerFineDensity_nonneg_of_mem_terminalSmall`, whose statement this is without `0 ≤ m` (the
iterated box density `towerFineDensity` in printed units at a real fine external field `r`, its
identification with `Y_*^x(·; 𝒞(t))` owed; the points of `{χ_* = 1}` in the range of
`c_k⁻¹ A_*`; strict positivity not stated): `0 ≤ Y_r(c_k (A + c_θ))`. The proof is that of the
statement named, with the nonnegativity of the fine weight at every mass
(`fineWeight_ofReal_nonneg`) where that statement uses its positivity. -/
theorem towerFineDensity_nonneg_of_mem_terminalSmall' (hL : Odd L) (k N : ℕ) [NeZero N]
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : 0 ≤ ρ) {M m : ℝ} (hM : 0 < M - ρ / 2 * ∑ i, w i)
    {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (qb : Fin k → ℝ) (εv q : ℝ)
    (r : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ) {p : ℝ} (hp : 0 < p)
    (θ : Fin 3 → ℝ) {A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ}
    (hA : A ∈ terminalSmall (Fin 3) N p)
    (hA' : A ∈ Set.range fun x ↦
      (towerCurlScale L (Fin 3) k)⁻¹ • towerTerminalField (Fin 3) L k N x) :
    0 ≤ towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N qb εv q M m
      (fun l ↦ (r l : ℂ))
      (towerCurlScale L (Fin 3) k •
        (A + fun l ↦ θ l.dir / (q * towerCurlScale L (Fin 3) k * N))) := by
  have := isProbabilityMeasure_towerTerminalLaw (ι := Fin 3) (L := L) k N
  have hfc : Continuous fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N qb εv q M m
        (fun l ↦ (r l : ℂ))
        (towerCurlScale L (Fin 3) k •
          (A + fun l ↦ θ l.dir / (q * towerCurlScale L (Fin 3) k * N))) :=
    (continuous_towerFineDensity _ w ρ b k N qb εv q M m _).comp
      ((continuous_const_smul _).comp (continuous_id.add continuous_const))
  obtain ⟨C, hC⟩ := exists_norm_towerFineDensity_le (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b
    k N qb εv q M m (fun l ↦ (r l : ℂ))
  have hS := (isClosed_terminalSmall (ι := Fin 3) N p).measurableSet
  have hcnn : ∀ (ν : Measure (EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)))) (g : _ → ℂ),
      (∀ F, 0 ≤ g F) → 0 ≤ ∫ F, g F ∂ν := by
    intro ν g hg
    have hgr : ∀ F, g F = ((g F).re : ℂ) := fun F ↦
      Complex.eq_re_of_ofReal_le (by rw [Complex.ofReal_zero]; exact hg F)
    rw [integral_congr_ae (ae_of_all _ hgr), integral_complex_ofReal]
    exact Complex.zero_le_real.2 (integral_nonneg fun F ↦ (Complex.nonneg_iff.1 (hg F)).1)
  have hnn : ∀ X : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ,
      0 ≤ fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
        w ρ εv q M m ((fun l ↦ (X l : ℂ)) + fun l ↦ (r l : ℂ)) := fun X ↦ by
    have e : ((fun l ↦ (X l : ℂ)) + fun l ↦ (r l : ℂ)) = fun l ↦ ((X l + r l : ℝ) : ℂ) := by
      funext l
      simp
    rw [e]
    exact fineWeight_ofReal_nonneg (towerSize L N k) hσ hw hρ hM m εv q _
  refine Set.mem_Ici.1 ((hfc.continuousWithinAt (x := A)).mem_of_ae_restrict_mem isClosed_Ici hS
    (measure_inter_terminalSmall_ne_zero hL k N hp hA hA') ?_)
  refine Filter.Eventually.mono ?_ fun y hy ↦ Set.mem_Ici.2 hy
  refine ae_restrict_nonneg_of_forall_setIntegral_nonneg (Integrable.of_bound
    hfc.aestronglyMeasurable C (ae_of_all _ fun A ↦ hC _)) fun t ht ↦ ?_
  have hΦm : Measurable fun y : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      ((t.indicator (fun _ ↦ (1 : ℝ)) y : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_const.indicator ht)
  have hΦC : ∀ y : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ,
      ‖((t.indicator (fun _ ↦ (1 : ℝ)) y : ℝ) : ℂ)‖ ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ t <;> simp [hy]
  have hB := setIntegral_towerGood_fineWeight_eq_printedUnits hL k N
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b qb p _ hΦm hΦC εv q M m (fun l ↦ (r l : ℂ)) θ
  rw [Set.inter_comm, ← setIntegral_indicator ht]
  refine LE.le.trans_eq ?_ ((integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans hB.symm).symm
  · refine hcnn _ _ fun F ↦ ?_
    exact mul_nonneg (Complex.zero_le_real.2 (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      (hnn _)
  · by_cases hy : y ∈ t <;> simp [hy]

/-- **The small-field measure at a real base field, at every real mass** (QED3.tex 31a47c5
eq:interacting-small-field-measure l.19114–19119, l.19078–19080, l.19120–19141, l.19147–19152;
no sign assumption on the mass, l.905–906, l.13765–13768). Weaker than the print, first: as in
`exists_smallFieldMeasure_of_real`, whose statement this is without `0 ≤ m` (`Y` the iterated
box density `towerFineDensity` in printed units, its identification with `Y_*^x` owed; the
periodic `fineWeight` at the real base field `r`; the support of `m_*` read as the range of
`c_k⁻¹ A_*`): a finite measure `v`, null off `[-π, π]³ × {χ_* = 1}`, of density
`1_{[-π,π]³ × {χ_* = 1}} (2π)^{-3} Y_r(c_k (A + c_θ)) / ν̄_r(F_N)` against
`vol|_{[-π,π]³} ⊗ m_*`, nonnegative at every point whose field lies in the range of the terminal
field, of mass `ν̄_r(𝔊) / ν̄_r(F_N)`. The normaliser `ν̄_r(F_N)` enters only through
`ν̄_r(F_N) ≥ 0`. -/
theorem exists_smallFieldMeasure_of_real' (hL : Odd L) (k N : ℕ) [NeZero N]
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : 0 ≤ ρ) {M m : ℝ} (hM : 0 < M - ρ / 2 * ∑ i, w i)
    {κ : Type*} [Fintype κ]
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
    exact fineWeight_ofReal_nonneg (towerSize L N k) hσ hw hρ hM m εv q _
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
      (towerFineDensity_nonneg_of_mem_terminalSmall' hL k N hσ hw hρ hM b qb εv q r hp x.1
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

/-- **The small-field measure, its mass and its tail, at every real mass** (QED3.tex 31a47c5
prop:interacting-complement l.19078–19080, l.19114–19119, l.19151–19152, the tail
eq:interacting-small-field-tail l.19095–19097; no sign assumption on the mass, l.905–906,
l.13765–13768). Weaker than the print, first: as in `exists_smallFieldMeasure_mass_mem`, whose
statement this is without `0 ≤ m` (at the base field `0`, under the hypotheses of
`twistAverage_towerGood_div_eq_measureReal` and `zeroFlux_tower_complement_sub_one_le_printed`,
`ϖ₀ = 18 ℓ_*³ e^{-p_{0*}/2} + 6 ℓ_*³ e^{-(p_*-1)²/(2C₀²)}`, `ℓ_* = N`, `p_{0*} = v^{p₀}`,
`p_* = p`): a finite measure `v_sf`, null off `[-π, π]³ × {χ_* = 1}`, of the density of
`exists_smallFieldMeasure_of_real'` at `r = 0`, nonnegative on the support of `m_*`, of mass
`μ̄(𝔊)` with `1 - ϖ₀ ≤ μ̄(𝔊) ≤ 1`, and `μ̄(F_N \ 𝔊⁻) ≤ ϖ₀`. -/
theorem exists_smallFieldMeasure_mass_mem' (hL : Odd L) (hL2 : 2 ≤ L) (k N : ℕ) [NeZero N]
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : |ρ| < 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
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
  obtain ⟨vsf, hfin, hsupp, hpos, hdens, hmass⟩ := exists_smallFieldMeasure_of_real' hL k N hσ
    (fun i ↦ (hw i).le) hρ0 hM₀ b (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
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

/-- REDUCTION, premises first: `hstop`, the stop density at the external connection of the marks
(QED3.tex 31a47c5 eq:term-iterated-density l.14140–14148 at `𝒞_* = 𝒞(t)`), `hG`, the logarithm
of the terminal ratio (prop:interacting-factor l.18094–18106), and `a(0) = 0`, in the binder
forms of `exists_smallFieldMeasure_representation_of_stop`, whose statement this is without
`0 ≤ m` (the print assumes no sign of the mass, l.905–906, l.13765–13768). Weaker than the
print, said next: as there (the periodic normalisation of record at base field `0`; `Ystop`, `P`,
`𝒞` abstract; `Y = towerFineDensity` in printed units; the open polydisc `‖t_c‖ < t_x`; the
hypotheses of `exists_smallFieldMeasure_mass_mem'`; "`L` entire" and the jet bound not stated).
**The small-field measure and the representation of prop:interacting-complement** (l.19078–19084,
l.19151–19152): a finite measure `v_sf`, null off `[-π, π]³ × {χ_* = 1}`, of mass `μ̄(𝔊)` with
`1 - ϖ₀ ≤ μ̄(𝔊) ≤ 1`, such that `ν̄^{a(t)}(𝔊) / ν̄(F_N) = ∫ e^{𝒢(t; θ, A)} v_sf(dθ dA)` for every
mark `t` of the polydisc. -/
theorem exists_smallFieldMeasure_representation_of_stop' (hL : Odd L) (hL2 : 2 ≤ L) (k N : ℕ)
    [NeZero N] {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : |ρ| < 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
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
  obtain ⟨vsf, hfin, hsupp, -, hdens, hreal, hlo, hhi, -⟩ := exists_smallFieldMeasure_mass_mem' hL
    hL2 k N b hq hσ hσσ hw hρ0 hρ1 M₀ m εv hM₀ f hf hl hk hside hv h28 hC₀ hp
  refine ⟨vsf, hfin, hsupp, hreal, hlo, hhi, fun t ht ↦ ?_⟩
  refine twistAverage_div_eq_integral_cexp_of_stop hL k N _ w ρ b _ εv q M₀ m p hstop
    (fun t ht θ _ A hA h0 ↦ hG t ht θ A hA h0) htx (fun g ↦ ?_) ht
  rw [ha0]
  exact hdens g

/-- REDUCTION, premises first: `hstop`, the stop density at the external connection of the marks
in the form of the conclusion of
`exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower` (QED3.tex
31a47c5 eq:term-iterated-density l.14140–14148 at `𝒞_* = 𝒞(t)`; its right side at the
antiperiodic base `a(t) + A_χ`, `α_χ = π/q`, l.948–949, with a factor `c(θ, A) ≠ 0` independent
of the mark), `hG`, the logarithm of the terminal ratio (prop:interacting-factor
l.18094–18106), and `a(0) = 0`, in the binder forms of
`exists_smallFieldMeasure_representation_of_seamStop`, whose statement this is without `0 ≤ m`:
the mass `m` is any real number, so the tuned mass, which the print bounds without a sign
(l.13765–13768; no sign assumption on the mass, l.905–906), is admitted. Weaker than the print,
said next: as there (`Ystop`, `P`, `𝒞` abstract, the membership of the levels of `a(t)` and the
data of the stop statement the consumer's; `Y = towerFineDensity` in printed units; the open
polydisc `‖t_c‖ < t_x`; the hypotheses of `exists_smallFieldMeasure_mass_mem'`; "`L` entire"
and the jet bound not stated).
**The small-field measure and the representation of prop:interacting-complement from the stop
density at the seam** (l.19078–19084, l.19114–19119, l.19147–19152): a finite measure `v_sf`,
null off `[-π, π]³ × {χ_* = 1}`, of mass `μ̄(𝔊)` with `1 - ϖ₀ ≤ μ̄(𝔊) ≤ 1`, such that
`ν̄^{a(t)}(𝔊) / ν̄(F_N) = ∫ e^{𝒢(t; θ, A)} v_sf(dθ dA)` for every mark `t` of the polydisc; its
density is that of `exists_smallFieldMeasure_of_real'` at the real base `A_χ`.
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
theorem exists_smallFieldMeasure_representation_of_seamStop' (hL : Odd L) (hL2 : 2 ≤ L) (k N : ℕ)
    [NeZero N] {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : |ρ| < 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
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
            w ρ b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q M₀ m
            (a t + chamberSeamField (towerSize L N k) fun _ ↦ Real.pi / q)
            (towerCurlScale L (Fin 3) k •
              (A + fun l ↦ θ l.dir / (q * towerCurlScale L (Fin 3) k * N))))
    (hG : ∀ t : σ' → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ ∈ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-Real.pi)
        Real.pi),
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
  have hp0 : 0 < p := by linarith
  have hX : Measurable (towerTransversePotential (Fin 3) L k N) :=
    (continuous_towerTransversePotential k N).measurable
  obtain ⟨vsf, hfin, hsupp, -, hdens, hmass⟩ := exists_smallFieldMeasure_of_real' hL k N hσ
    (fun i ↦ (hw i).le) hρ0 hM₀ b (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
    (fun l ↦ CubicalCochain.seam (n := fun _ : Fin 3 ↦ towerSize L N k)
      (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) (LatticeLink.equivCubicalCell l)) hp0
  obtain ⟨vsf0, -, -, -, hdens0, hreal0, hlo0, hhi0, -⟩ := exists_smallFieldMeasure_mass_mem' hL
    hL2 k N b hq hσ hσσ hw hρ0 hρ1 M₀ m εv hM₀ f hf hl hk hside hv h28 hC₀ hp
  have hG0 := twistAverage_fineWeight_add_chamberSeamField (towerSize L N k) hq.ne'
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv M₀ m
    (((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
      (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL).restrict
      (towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
        (towerCurlScale L (Fin 3) k * p))) hX 0
  have hF0 := twistAverage_fineWeight_add_chamberSeamField (towerSize L N k) hq.ne'
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv M₀ m
    ((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
      (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) hX 0
  simp only [zero_add, add_zero] at hG0 hF0
  have h1 := hdens0 fun _ ↦ 1
  simp only [integral_const, mul_one] at h1
  rw [Complex.real_smul, mul_one] at h1
  rw [integral_indicator_towerFineDensity_prod_eq_div hL k N _ w ρ b _ εv q M₀ m 0 p] at h1
  simp only [add_zero] at h1
  have hmeq : vsf.real Set.univ = vsf0.real Set.univ := by
    refine Complex.ofReal_injective ?_
    rw [h1, ← hG0, ← hF0]
    exact hmass
  refine ⟨vsf, hfin, hsupp, hmeq.trans hreal0, (by rw [hmeq]; exact hlo0),
    (by rw [hmeq]; exact hhi0), fun t ht ↦ ?_⟩
  rw [← twistAverage_fineWeight_add_chamberSeamField (towerSize L N k) hq.ne'
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv M₀ m
    (((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
      (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL).restrict
      (towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
        (towerCurlScale L (Fin 3) k * p))) hX (a t), ← hF0]
  exact twistAverage_div_eq_integral_cexp_of_stop hL k N _ w ρ b _ εv q M₀ m p
    (ext := fun t ↦ a t + chamberSeamField (towerSize L N k) fun _ ↦ Real.pi / q) hstop hG htx
    (fun g ↦ by simp only [ha0, zero_add]; exact hdens g) ht

end AbelianGauge
