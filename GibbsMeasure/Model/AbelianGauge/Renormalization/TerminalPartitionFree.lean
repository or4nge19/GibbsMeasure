/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalTwistMeasure
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalSmallFieldMass

/-!
# The partition-free bound at the terminal measure

QED3.tex 31a47c5 prop:term-partition-bounds (l.15016–15095), eq:term-partition-free-bound
(l.15031–15037) at the carrier objects, in the normalisation of record (the print's antiperiodic
`D₀^ap = det(D^ch[0] + m̄η)`, l.14085–14090, l.14568–14570; rulings 39, 40), as a REDUCTION.

* Weaker than the print, first: the premises eq:term-density-remainder (prop:term-remainder, at
  the iterated box density `towerFineDensity`, lattice units; its identification with `Y_*` is the
  owed instance of eq:term-iterated-density), eq:term-penalty-twist-bound (prop:term-block-twist)
  and the first half of eq:term-complement-bound; `R` integrable; the first inequality only; the
  small-field masses are real parts; `ε₄ = 2 #P e^{-τ²/2}` is the carrier's bound of `m_*(χ_* = 0)`.
* `abs_log_matterPartition_sub_log_freeMatterPartition_le`: the bound, from
  `abs_log_partition_sub_le_of_twistAverage` at the normalized twist measure `volume[|[-π, π]³]`.
* `abs_log_matterPartition_sub_log_freeMatterPartition_le_of_tower`: the same with the complement
  bound discharged (`zeroFlux_tower_complement_le_ofReal`, `ε₃ = Σ_{j,Υ} 2 e^{-qb_j²/2} + ε₄`);
  `partitionFreeBound_hypotheses_witness`: its hypotheses at Pauli spins, standard weights,
  `ρ = 1/2`, `M₀ = 1 + ρ/2 Σw` and the inclusion isometry (ruling 4).
* `matterPartition_eq_and_twistAverage_good_bounds`: eq:term-matter-normalization with `D₀^ap`
  and eq:term-full-mass (a reduction on the complement bound).
* `smallFieldMass_antiperiodic_bounds`: eq:term-small-field-mass at the print's `ν^θ` (the seam in
  `a`, the constant `c_ap = D₀^ap / D₀^tow` in the remainder; a reduction on the remainder).
* `twistAverage_fineWeight_add_eq`, `re_twistAverage_fineWeight_eq_integral_cond_add`: the twist
  average of the tower's integrals is shift invariant (`fineWeight_twist_add_two_pi`).
* `setIntegral_towerGood_fineWeight_seam_eq_integral_indicator`: the small-field mass of
  `re_setIntegral_towerGood_fineWeight_bounds` with the seam in `a`, in the twist-average form.
* `det_chamberDiracC_one_pos`, `ofReal_re_eq_of_pos`, `integral_ofReal_indicator_comp`,
  `re_integral_twistBox_smul_eq_integral_cond`, `one_sub_le_measureReal_preimage_of_map_compl_le`:
  `D₀^tow > 0`, complex indicators, real parts of twist averages, the full mass of a pushforward.

## References

* QED3.tex 31a47c5 §subsec:term-partition-bounds l.15000–15095.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The fine weight is `2π`-periodic in each twist coordinate** at a real connection: on the
cubic torus `(ℤ/N)³`, `w_N(A + H_{θ + 2π e_j}) = w_N(A + H_θ)`, `H_{θ,l} = θ_{dir l}/(qN)`, for
`q ≠ 0` (the twist `e^{2πi/N}` along `j` is the gauge `x ↦ e^{2πi x_j/N}`). -/
theorem fineWeight_twist_add_two_pi (N : ℕ) [NeZero N] {q : ℝ} (hq : q ≠ 0)
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ εv M m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (θ : Fin 3 → ℝ) (j : Fin 3) :
    fineWeight (ZMod.torusCast N) γ w ρ εv q M m
        (fun l ↦ ((A l + (θ + Pi.single j (2 * Real.pi) : Fin 3 → ℝ) l.dir / (q * N) : ℝ) :
          ℂ)) =
      fineWeight (ZMod.torusCast N) γ w ρ εv q M m
        (fun l ↦ ((A l + θ l.dir / (q * N) : ℝ) : ℂ)) := by
  have h1 := det_chamberDirac_circleExp_mul_constantLink N hq γ w ρ (M + m) A
    (θ + Pi.single j (2 * Real.pi) : Fin 3 → ℝ)
  have h2 := det_chamberDirac_circleExp_mul_constantLink N hq γ w ρ (M + m) A θ
  rw [det_chamberDirac_mul_constantLink_add_two_pi] at h1
  rw [fineWeight, fineWeight, ← h1, h2]

/-- **The periodic free determinant of the doubled spins is positive**: `D₀^tow = det 𝒟_{M₀}[1]`,
the denominator of `fineWeight`, for Hermitian `σ`, nonnegative weights, `0 ≤ ρ` and a free
diagonal above the Wilson term (`M₀ - ρ/2 Σw > 0`, the print's `m̄η > 0`). -/
theorem det_chamberDiracC_one_pos (N : ℕ) [NeZero N] {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    {M₀ : ℝ} (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i) :
    0 < det (chamberDiracC (ZMod.torusCast N) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1) := by
  have h1 : (1 : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) =
      fun b ↦ (((1 : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle) b : Circle) : ℂ) := by
    funext b
    simp
  rw [h1, chamberDiracC_coe]
  exact det_chamberDirac_fromBlocks_neg_pos (ZMod.torusCast N) w ρ M₀ hσ hρ0 hw hM₀ 1

/-- A positive complex number is the real number of its real part. -/
theorem ofReal_re_eq_of_pos {z : ℂ} (hz : 0 < z) : ((z.re : ℝ) : ℂ) = z :=
  Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact (Complex.pos_iff.1 hz).2)

/-- The integral of the complex indicator `1_S ∘ g` is the measure of `g⁻¹ S`. -/
theorem integral_ofReal_indicator_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {g : α → β} (hg : Measurable g) {S : Set β} (hS : MeasurableSet S) :
    ∫ x, ((S.indicator 1 (g x) : ℝ) : ℂ) ∂μ = ((μ.real (g ⁻¹' S) : ℝ) : ℂ) := by
  rw [integral_complex_ofReal, ← integral_indicator_one (hg hS)]
  congr 1

/-- The real part of a twist average `∫_{[-π, π]³} h dθ/(2π)³` of a continuous complex function
is the integral of `Re h` for the normalized twist measure `volume[|[-π, π]³]`. -/
theorem re_integral_twistBox_smul_eq_integral_cond {h : (Fin 3 → ℝ) → ℂ} (hh : Continuous h) :
    (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
        ((2 * Real.pi) ^ 3)⁻¹ • h θ).re =
      ∫ θ, (h θ).re ∂(volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]) := by
  have hi : IntegrableOn h (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) :=
    hh.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  rw [(integral_cond_twistBox fun θ ↦ (h θ).re).2, integral_smul, Complex.smul_re, smul_eq_mul,
    ← RCLike.re_to_complex, ← integral_re hi]
  rfl

/-- **The full mass from the complement bound of a pushforward**: for a probability measure `μ`,
measurable `g`, `h` and a measurable `S`, `(μ.map g) {y | h y ∈ Sᶜ} ≤ ε` gives
`1 - ε ≤ μ((h ∘ g)⁻¹ S) ≤ 1`. -/
theorem one_sub_le_measureReal_preimage_of_map_compl_le {α β δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace δ] (μ : Measure α) [IsProbabilityMeasure μ] {g : α → β}
    (hg : Measurable g) {h : β → δ} (hh : Measurable h) {S : Set δ} (hS : MeasurableSet S)
    {ε : ℝ} (hε : 0 ≤ ε) (hc : (μ.map g) {y | h y ∈ Sᶜ} ≤ ENNReal.ofReal ε) :
    1 - ε ≤ μ.real ((h ∘ g) ⁻¹' S) ∧ μ.real ((h ∘ g) ⁻¹' S) ≤ 1 := by
  have hc' : μ (g ⁻¹' (h ⁻¹' Sᶜ)) ≤ ENNReal.ofReal ε :=
    (Measure.map_apply hg (hh hS.compl)).symm.trans_le hc
  have h1 : μ.real ((h ∘ g) ⁻¹' S)ᶜ ≤ ε := ENNReal.toReal_le_of_le_ofReal hε hc'
  have h2 := measureReal_compl (μ := μ) ((hh.comp hg) hS)
  rw [probReal_univ] at h2
  have h3 : 0 ≤ μ.real ((h ∘ g) ⁻¹' S)ᶜ := measureReal_nonneg
  constructor <;> linarith

section Tower

variable {L : ℕ} [NeZero L]

/-- **The twist average of the tower's fine-weight integrals is shift invariant**: for bounded
measurable `Φ` and every real shift `φ`, the average over `[-π, π]³` of
`θ ↦ ∫ Φ(G) w_N(A(G) + H_{θ+φ}) dγ_{N'}(G)` equals the one at `H_θ` (`H_{θ,l} = θ_{dir l}/(qN')`,
`N' = L^k N`, `q ≠ 0`): the integrand is continuous and `2π`-periodic in each twist coordinate
(`fineWeight_twist_add_two_pi`). -/
theorem twistAverage_fineWeight_add_eq (k N : ℕ) [NeZero N] {q : ℝ} (hq : q ≠ 0)
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ εv M m : ℝ)
    {Φ : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) → ℂ}
    (hΦm : Measurable Φ) {C : ℝ} (hΦ : ∀ G, ‖Φ G‖ ≤ C) (φ : Fin 3 → ℝ) :
    ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
        Φ G * fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
          (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
            (θ + φ) l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
      ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
        Φ G * fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
          (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
            θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
  refine integral_pi_Icc_add_eq_of_periodic (F := fun θ : Fin 3 → ℝ ↦
      ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, Φ G *
        fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
          (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
            θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))
    (by linarith [Real.pi_pos])
    ((continuous_const_smul ((2 * Real.pi) ^ 3)⁻¹).comp
      (continuous_integral_mul_fineWeight k N γ w ρ εv q M m hΦm hΦ))
    (fun j θ ↦ ?_) φ
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
  simp only [fineWeight_twist_add_two_pi (towerSize L N k) hq]

/-- **The real part of the tower's twist average, at a shifted twist, for the normalized twist
measure**: for bounded measurable `Φ` and every real `φ`, the real part of
`∫_{[-π,π]³} dθ/(2π)³ ∫ Φ w_N(A(G) + H_θ) dγ_{N'}` is the `volume[|[-π, π]³]`-integral of
`θ ↦ Re ∫ Φ w_N(A(G) + H_{θ+φ}) dγ_{N'}`. -/
theorem re_twistAverage_fineWeight_eq_integral_cond_add (k N : ℕ) [NeZero N] {q : ℝ}
    (hq : q ≠ 0) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ εv M m : ℝ)
    {Φ : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) → ℂ}
    (hΦm : Measurable Φ) {C : ℝ} (hΦ : ∀ G, ‖Φ G‖ ≤ C) (φ : Fin 3 → ℝ) :
    (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
        Φ G * fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
          (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
            θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)).re =
      ∫ θ, (∫ G, Φ G * fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
          (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
            (θ + φ) l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)).re
        ∂(volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]) := by
  rw [← twistAverage_fineWeight_add_eq k N hq γ w ρ εv M m hΦm hΦ φ]
  exact re_integral_twistBox_smul_eq_integral_cond
    ((continuous_integral_mul_fineWeight k N γ w ρ εv q M m hΦm hΦ).comp
      (continuous_id.add continuous_const))

/-- **The small-field mass with the seam in `a`, in the twist-average form**: the fine-weight
integral over `𝔊` at `A(F) + L^{-k} c_θ + a_ap`, `c_θ = θ/(qN)` and the constant antiperiodic
connection `a_ap = π/(qN')` (`e^{iq a_ap} = e^{iπ/N'}`, the print's antiperiodic spinors,
l.14568–14570), is the integral of `1_𝔊` times the fine weight at `A(F) + H_{θ + π1}`. -/
theorem setIntegral_towerGood_fineWeight_seam_eq_integral_indicator (k N : ℕ) [NeZero N]
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    (qb : Fin k → ℝ) (t : ℝ) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ εv q M m : ℝ)
    (θ : Fin 3 → ℝ) :
    ∫ F in towerGood (Fin 3) L b k N qb t,
        fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
          ((fun l ↦ ((towerTransversePotential (Fin 3) L k N F l +
            ((L : ℝ) ^ k)⁻¹ * (fun μ ↦ θ μ / (q * N)) l.dir : ℝ) : ℂ)) +
            fun _ ↦ ((Real.pi / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
      ∫ G, (((towerGood (Fin 3) L b k N qb t).indicator 1 G : ℝ) : ℂ) *
        fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
          (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
            (θ + fun _ ↦ Real.pi : Fin 3 → ℝ) l.dir /
              (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
  have hN' : ((towerSize L N k : ℕ) : ℝ) = (L : ℝ) ^ k * N := by
    rw [towerSize_eq]
    push_cast
    ring
  have hm : MeasurableSet (towerGood (Fin 3) L b k N qb t) :=
    (isClosed_towerGood (ι := Fin 3) (L := L) b k N qb t).measurableSet
  rw [← integral_indicator hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
  have harg : ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
      ((L : ℝ) ^ k)⁻¹ * (fun μ ↦ θ μ / (q * N)) l.dir : ℝ) : ℂ)) +
        fun _ ↦ ((Real.pi / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ) :
        LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ) =
      fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
        (θ + fun _ ↦ Real.pi : Fin 3 → ℝ) l.dir /
          (q * (towerSize L N k : ℕ)) : ℝ) : ℂ) := by
    funext l
    simp only [Pi.add_apply]
    rw [← Complex.ofReal_add]
    congr 1
    rw [hN']
    ring
  dsimp only
  by_cases hG : G ∈ towerGood (Fin 3) L b k N qb t
  · rw [Set.indicator_of_mem hG, Set.indicator_of_mem hG, Pi.one_apply, harg]
    simp
  · rw [Set.indicator_of_notMem hG, Set.indicator_of_notMem hG]
    simp

/-- **eq:term-matter-normalization and eq:term-full-mass at the tower's measure IN THE
NORMALISATION OF RECORD** (QED3.tex 31a47c5 l.15007–15010 and l.15028, proof l.15055–15058;
rulings 39, 40): REDUCTION on the first half of eq:term-complement-bound (l.14439), NOT the source
statement. Weaker than the print, first: the premise `hcompl` (`μ̄(𝔊ᶜ) ≤ ε₃` for the zero-flux
law of the curvature); the real parts of the twist averages. On the tower torus of side
`N' = L^k N`, with `D₀^ap = Re det 𝒟_{M₀}[e^{iπ/N'}]` (the print's antiperiodic
`det(D^ch[0] + m̄η)`), `D₀^tow = Re det 𝒟_{M₀}[1]` (the denominator of `fineWeight`),
`ν̄(Φ) = (D₀^tow / D₀^ap) ∫_{[-π,π]³} dθ/(2π)³ ∫ Φ w_N(A(F) + H_θ) dγ_{N'}`, `ν₁ = Re ν̄(1)` and
`ν_𝔊 = Re ν̄(1_𝔊)`: `0 < ν₁`, `z_{r,N'} = e^{ε^v N'³} D₀^ap ν₁` and `(1 - ε₃) ν₁ ≤ ν_𝔊 ≤ ν₁`. -/
theorem matterPartition_eq_and_twistAverage_good_bounds (hL : Odd L) (k N : ℕ) [NeZero N]
    {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 ≠ 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    (qb : Fin k → ℝ) (t : ℝ) {ε₃ ν₁ νG : ℝ} (hε₃ : 0 ≤ ε₃)
    (hcompl : ((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m)
        (2 * Real.pi / q)).map (fieldStrength (fun ν ↦ cubicProjHom
          (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1)) (2 * Real.pi / q) 1))
      {F | plaquetteRelabel 2 _ (WithLp.toLp 2 F) ∈ (towerGood (Fin 3) L b k N qb t)ᶜ} ≤
        ENNReal.ofReal ε₃)
    (hν₁ : ν₁ = (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)).re /
      (det (chamberDirac (ZMod.torusCast (towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
        (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re *
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
      ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
        (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
          θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)).re)
    (hνG : νG = (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)).re /
      (det (chamberDirac (ZMod.torusCast (towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
        (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re *
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
      ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, (((towerGood (Fin 3) L b k N qb t).indicator 1 G : ℝ) : ℂ) *
        fineWeight (ZMod.torusCast (towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
        (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
          θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)).re) :
    0 < ν₁ ∧
      matterPartition (towerSize L N k) q σ w ρ (M₀ + m) =
        Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) *
          (det (chamberDirac (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
            (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re * ν₁ ∧
      (1 - ε₃) * ν₁ ≤ νG ∧ νG ≤ ν₁ := by
  have arith : ∀ {z e Da Dt p a c ν νc ε : ℝ}, 0 < z → 0 < e → 0 < Da → 0 < Dt →
      z = e * Dt * a → z * p = e * Dt * c → 1 - ε ≤ p → p ≤ 1 → ν = Dt / Da * a →
      νc = Dt / Da * c → 0 < ν ∧ z = e * Da * ν ∧ (1 - ε) * ν ≤ νc ∧ νc ≤ ν := by
    intro z e Da Dt p a c ν νc ε hz he hDa hDt h1 h2 hp1 hp2 hν hνc
    have hu : 0 < e * Dt := mul_pos he hDt
    have hua : 0 < e * Dt * a := by
      rw [← h1]
      exact hz
    have ha : 0 < a := pos_of_mul_pos_right hua hu.le
    have hc : c = p * a := mul_left_cancel₀ hu.ne' (by rw [← h2, h1]; ring)
    have hk : 0 < Dt / Da := div_pos hDt hDa
    have key : ∀ x y u v : ℝ, y ≠ 0 → x * u * v = x * y * (u / y * v) := fun x y u v hy ↦ by
      field_simp
    subst hν hνc
    refine ⟨mul_pos hk ha, h1.trans (key e Da Dt a hDa.ne'), ?_, ?_⟩
    · rw [hc, show (1 - ε) * (Dt / Da * a) = Dt / Da * ((1 - ε) * a) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp1 ha.le) hk.le
    · rw [hc]
      refine mul_le_mul_of_nonneg_left ?_ hk.le
      calc p * a ≤ 1 * a := mul_le_mul_of_nonneg_right hp2 ha.le
        _ = a := one_mul a
  have hr : 0 < 2 * Real.pi / q := div_pos (mul_pos two_pos Real.pi_pos) hq
  have hprob : IsProbabilityMeasure (zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ
      (M₀ + m) (2 * Real.pi / q)) :=
    isProbabilityMeasure_zeroFluxLaw hσσ (fun i ↦ (hw i).ne') hρ (M₀ + m) hr
  have hz := matterPartition_pos (towerSize L N k) hq hσσ (fun i ↦ (hw i).ne') hρ (M₀ + m)
  have hD := det_chamberDiracC_one_pos (towerSize L N k) hσ (fun i ↦ (hw i).le) hρ0 hM₀
  have hDa := (Complex.pos_iff.1 (det_chamberDirac_fromBlocks_neg_pos
    (ZMod.torusCast (towerSize L N k)) w ρ M₀ hσ hρ0 (fun i ↦ (hw i).le) hM₀
    (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).1
  have hmG : MeasurableSet (towerGood (Fin 3) L b k N qb t) :=
    (isClosed_towerGood (ι := Fin 3) (L := L) b k N qb t).measurableSet
  have hrel : Measurable fun F : CubicalCell (∀ i : Fin 3,
      ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 2 → ℝ ↦
        plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F) :=
    ((plaquetteRelabel 2 (towerSize L N k)).continuous.comp
      (PiLp.continuous_toLp 2 _)).measurable
  have hfs := measurable_fieldStrength
    (e := fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
    (r := 2 * Real.pi / q) (k := 1)
  have h1 := matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight hL k N hq hσ hσσ hw hρ0 hρ
    M₀ m εv hM₀ (Φ := fun _ ↦ (1 : ℂ)) measurable_const (C := 1) (fun _ ↦ by simp) f hf
  simp only [one_mul, integral_const, probReal_univ, one_smul, mul_one] at h1
  rw [← ofReal_re_eq_of_pos hD, ← Complex.ofReal_mul] at h1
  have h1re := congrArg Complex.re h1
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h1re
  have hnorm : ∀ G : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)),
      ‖(((towerGood (Fin 3) L b k N qb t).indicator 1 G : ℝ) : ℂ)‖ ≤ 1 := fun G ↦ by
    by_cases hG : G ∈ towerGood (Fin 3) L b k N qb t <;> simp [hG]
  have hΦm : Measurable fun G : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) ↦
        (((towerGood (Fin 3) L b k N qb t).indicator 1 G : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_one.indicator hmG)
  have h2 := matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight hL k N hq hσ hσσ hw hρ0 hρ
    M₀ m εv hM₀ hΦm (C := 1) hnorm f hf
  have hgm : Measurable fun x ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
      (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
        (2 * Real.pi / q) 1 x)) := hrel.comp hfs
  rw [integral_ofReal_indicator_comp _ hgm hmG, ← ofReal_re_eq_of_pos hD,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h2
  have h2re := congrArg Complex.re h2
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h2re
  obtain ⟨hp1, hp2⟩ := one_sub_le_measureReal_preimage_of_map_compl_le _ hfs hrel hmG hε₃ hcompl
  exact arith hz (Real.exp_pos _) hDa (Complex.pos_iff.1 hD).1 h1re h2re hp1 hp2 hν₁ hνG

/-- **eq:term-small-field-mass IN THE NORMALISATION OF RECORD** (QED3.tex 31a47c5 l.15019–15025,
proof l.15040–15054; rulings 39, 40): REDUCTION on eq:term-density-remainder (l.14964–14969),
NOT the source statement. The print's `ν^θ = w_N(A(F) + H_θ) dγ_{N'}` with its antiperiodic
fine weight is, on the carrier, `(D₀^tow / D₀^ap) · fineWeight(A(F) + H_θ + a_ap) dγ_{N'}`: the
seam is in `a`, `a_ap = π/(qN')` (`e^{iq a_ap} = e^{iπ/N'}`), `D₀^ap = Re det 𝒟_{M₀}[e^{iπ/N'}]`,
`D₀^tow = Re det 𝒟_{M₀}[1]`. Weaker than the print, first: the lattice units of the Borel
identity (terminal twist `c_θ = θ/(qN)`, threshold `c_k τ`); the premise is the remainder for the
iterated box density `towerFineDensity` (its identification with `Y_*` is the owed instance of
eq:term-iterated-density); the bounds are for the real part; `ε₄ = 2 #P e^{-τ²/2}`. Premise,
first: `hrem`, `Y(A + c_θ) = c_ap e^{-V_k} R_θ (1 + r)`, `‖r‖ ≤ ε₁`, with the constant
`c_ap = D₀^ap / D₀^tow` of ruling 40 (the prefactor of `re_setIntegral_towerGood_fineWeight_bounds`
at the instance). Conclusion, for `G_θ = (D₀^tow / D₀^ap) Re ∫ 1_𝔊 w_N(A(G) + H_{θ+π1}) dγ_{N'}`
(the print's `ν^θ(𝔊)`): `e^{-V_k} R_θ (1 - ε₁)(1 - ε₄) ≤ G_θ ≤ e^{-V_k} R_θ (1 + ε₁)`. -/
theorem smallFieldMass_antiperiodic_bounds (hL : Odd L) (k N : ℕ) [NeZero N] {q : ℝ}
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (M₀ m εv : ℝ) (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    (qb : Fin k → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {Vk Rθ ε₁ Gθ : ℝ} (θ : Fin 3 → ℝ) (hR : 0 < Rθ)
    (hε₁ : 0 ≤ ε₁) (hε₁' : ε₁ ≤ 1)
    (hrem : ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * τ), dirMean A = 0 →
      ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N qb εv q M₀ m
        (fun _ ↦ ((Real.pi / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        (A + fun l ↦ θ l.dir / (q * N)) =
        (((det (chamberDirac (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
            (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re /
          (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)).re *
          (Real.exp (-Vk) * Rθ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ ε₁)
    (hG : Gθ = (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)).re /
      (det (chamberDirac (ZMod.torusCast (towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
        (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re *
      (∫ G, (((towerGood (Fin 3) L b k N qb (towerCurlScale L (Fin 3) k * τ)).indicator 1 G :
          ℝ) : ℂ) *
        fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
          εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
            (θ + fun _ ↦ Real.pi : Fin 3 → ℝ) l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)).re) :
    Real.exp (-Vk) * Rθ * (1 - ε₁) *
        (1 - Fintype.card (LatticePlaquette (Fin 3 → ZMod N) (Fin 3)) *
          (2 * Real.exp (-τ ^ 2 / 2))) ≤ Gθ ∧
      Gθ ≤ Real.exp (-Vk) * Rθ * (1 + ε₁) := by
  have arith : ∀ {Da Dt Y X K₁ K₂ K' : ℝ}, 0 < Da → 0 < Dt → Da / Dt * Y * (K₁ * K₂) ≤ X →
      X ≤ Da / Dt * Y * K' → Y * K₁ * K₂ ≤ Dt / Da * X ∧ Dt / Da * X ≤ Y * K' := by
    intro Da Dt Y X K₁ K₂ K' hDa hDt h1 h2
    have hc : 0 < Dt / Da := div_pos hDt hDa
    have hcc : Dt / Da * (Da / Dt) = 1 := by
      rw [div_mul_div_comm, mul_comm Dt Da, div_self (mul_pos hDa hDt).ne']
    constructor
    · calc Y * K₁ * K₂ = Dt / Da * (Da / Dt) * (Y * K₁ * K₂) := by rw [hcc, one_mul]
        _ = Dt / Da * (Da / Dt * Y * (K₁ * K₂)) := by ring
        _ ≤ Dt / Da * X := mul_le_mul_of_nonneg_left h1 hc.le
    · calc Dt / Da * X ≤ Dt / Da * (Da / Dt * Y * K') := mul_le_mul_of_nonneg_left h2 hc.le
        _ = Dt / Da * (Da / Dt) * (Y * K') := by ring
        _ = Y * K' := by rw [hcc, one_mul]
  have hDa := (Complex.pos_iff.1 (det_chamberDirac_fromBlocks_neg_pos
    (ZMod.torusCast (towerSize L N k)) w ρ M₀ hσ hρ0 (fun i ↦ (hw i).le) hM₀
    (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).1
  have hDt := (Complex.pos_iff.1 (det_chamberDiracC_one_pos (towerSize L N k) hσ
    (fun i ↦ (hw i).le) hρ0 hM₀)).1
  have h := re_setIntegral_towerGood_fineWeight_bounds (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
    b hL k N qb hτ εv q M₀ m (fun _ ↦ ((Real.pi / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
    (fun μ ↦ θ μ / (q * N)) hrem
    (mul_pos (div_pos hDa hDt) (mul_pos (Real.exp_pos _) hR)).le hε₁ hε₁'
  rw [setIntegral_towerGood_fineWeight_seam_eq_integral_indicator k N b qb _ _ w ρ εv q M₀ m θ]
    at h
  rw [hG]
  exact arith hDa hDt h.1 h.2

/-- **eq:term-partition-free-bound at the carrier objects, in the normalisation of record**
(QED3.tex 31a47c5 prop:term-partition-bounds, the first inequality of l.15031–15037; proof
l.15040–15091; rulings 39, 40): REDUCTION, NOT the source statement. Weaker than the print,
first: three premises, `hrem` = eq:term-density-remainder (l.14964–14969, prop:term-remainder,
for the iterated box density `towerFineDensity` in the lattice units of the Borel identity: its
identification with `Y_*` is the owed instance of eq:term-iterated-density), `hpen` =
eq:term-penalty-twist-bound (l.14737–14742, prop:term-block-twist) and `hcompl` = the first half of
eq:term-complement-bound (l.14439); `R` is assumed integrable; only the first inequality (the
second, `≤ 2 e_*^{1/4-9ε}`, needs the errors at the stop); `ε₄ = 2 #P e^{-τ²/2}` is the
carrier's bound of `m_*(χ_* = 0)`; the small-field masses are real parts. The objects, token by
token: `z_{r,n} = matterPartition N' q σ w ρ (M₀ + m)` on the tower torus of side `N' = L^k N`
(mass `m̄η + m_in`, `M₀ - ρ/2 Σw = m̄η > 0`, both signs of `m`); `z^free_{r,n} =
freeMatterPartition N' γ' w ρ M₀ τ_ap` with `γ' = diag(σ, -σ)` and `τ_ap = e^{iπ/N'}` (as printed,
l.14552–14558); `ε_in^v n³ = ε^v N'³`; `ε_k^v ℓ_*³ = V_k`; the print's measure `ν^θ` carries the
seam in `a` (`a_ap = π/(qN')`) and the remainder carries `c_ap = D₀^ap / D₀^tow` (ruling 40);
`hpen` is the printed bound with the antiperiodic determinants. Then
`|log z_{r,n} - log z^free_{r,n} - ε^v N'³ + V_k| ≤ 2ε₁ + ε₂ + 2ε₃ + 2ε₄`. -/
theorem abs_log_matterPartition_sub_log_freeMatterPartition_le (hL : Odd L) (k N : ℕ)
    [NeZero N] {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 ≠ 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    (qb : Fin k → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {Vk ε₁ ε₂ ε₃ : ℝ} {R : (Fin 3 → ℝ) → ℝ}
    (hrem : ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * τ),
      dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k
        N qb εv q M₀ m (fun _ ↦ ((Real.pi / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        (A + fun l ↦ θ l.dir / (q * N)) =
        (((det (chamberDirac (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
            (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re /
          (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)).re *
          (Real.exp (-Vk) * R θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ ε₁)
    (hpen : ∀ θ : Fin 3 → ℝ, |Real.log (R θ) -
      Real.log ((det (chamberDirac (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
          ((constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)) *
            constantLink fun μ ↦ θ μ / ((towerSize L N k : ℕ) : ℝ)))).re /
        (det (chamberDirac (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
          (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re)| ≤ ε₂)
    (hcompl : ((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m)
        (2 * Real.pi / q)).map (fieldStrength (fun ν ↦ cubicProjHom
          (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1)) (2 * Real.pi / q) 1))
      {F | plaquetteRelabel 2 _ (WithLp.toLp 2 F) ∈
        (towerGood (Fin 3) L b k N qb (towerCurlScale L (Fin 3) k * τ))ᶜ} ≤ ENNReal.ofReal ε₃)
    (hR : ∀ θ, 0 < R θ)
    (hRi : Integrable R (volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]))
    (hε₁ : 0 ≤ ε₁) (hε₁' : ε₁ ≤ 1 / 2) (hε₃ : 0 ≤ ε₃) (hε₃' : ε₃ ≤ 1 / 2)
    (hε₄ : Fintype.card (LatticePlaquette (Fin 3 → ZMod N) (Fin 3)) *
      (2 * Real.exp (-τ ^ 2 / 2)) ≤ 1 / 2) :
    |Real.log (matterPartition (towerSize L N k) q σ w ρ (M₀ + m)) -
        Real.log (freeMatterPartition (towerSize L N k) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w
          ρ M₀ (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ))) -
        εv * ((towerSize L N k : ℕ) : ℝ) ^ 3 + Vk| ≤
      2 * ε₁ + ε₂ + 2 * ε₃ + 2 * (Fintype.card (LatticePlaquette (Fin 3 → ZMod N) (Fin 3)) *
        (2 * Real.exp (-τ ^ 2 / 2))) := by
  have hprobμ := (integral_cond_twistBox fun _ ↦ (0 : ℝ)).1
  have hDa := (Complex.pos_iff.1 (det_chamberDirac_fromBlocks_neg_pos
    (ZMod.torusCast (towerSize L N k)) w ρ M₀ hσ hρ0 (fun i ↦ (hw i).le) hM₀
    (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).1
  have hmG : MeasurableSet (towerGood (Fin 3) L b k N qb (towerCurlScale L (Fin 3) k * τ)) :=
    (isClosed_towerGood (ι := Fin 3) (L := L) b k N qb _).measurableSet
  have hnorm : ∀ G : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)),
      ‖(((towerGood (Fin 3) L b k N qb (towerCurlScale L (Fin 3) k * τ)).indicator 1 G : ℝ) :
        ℂ)‖ ≤ 1 := fun G ↦ by
    by_cases hG : G ∈ towerGood (Fin 3) L b k N qb (towerCurlScale L (Fin 3) k * τ) <;>
      simp [hG]
  have hΦm : Measurable fun G : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) ↦
        (((towerGood (Fin 3) L b k N qb (towerCurlScale L (Fin 3) k * τ)).indicator 1 G : ℝ) :
          ℂ) :=
    Complex.measurable_ofReal.comp (measurable_one.indicator hmG)
  obtain ⟨-, hz, hFl, hFu⟩ := matterPartition_eq_and_twistAverage_good_bounds hL k N hq hσ hσσ hw
    hρ0 hρ M₀ m εv hM₀ f hf b qb (towerCurlScale L (Fin 3) k * τ) hε₃ hcompl rfl rfl
  refine abs_log_partition_sub_le_of_twistAverage
    (volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]) ?_ hRi ?_ hR ?_ hDa
    hε₁ hε₁' hε₃ hε₃' (by positivity) hε₄
    (fun θ ↦ smallFieldMass_antiperiodic_bounds hL k N hσ hw hρ0 M₀ m εv hM₀ b qb hτ θ (hR θ) hε₁
      (by linarith) (hrem θ) rfl) hpen ?_ hFl hFu hz ?_
  · exact integrable_cond_twistBox_of_continuous (continuous_const.mul (Complex.continuous_re.comp
      ((continuous_integral_mul_fineWeight k N (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀
        m hΦm hnorm).comp (continuous_id.add continuous_const))))
  · exact integrable_cond_twistBox_of_continuous (Complex.continuous_re.comp
      (continuous_det_chamberDirac_mul_constantLink (towerSize L N k) _ w ρ M₀ _))
  · exact fun θ ↦ (Complex.pos_iff.1 (det_chamberDirac_fromBlocks_neg_pos
      (ZMod.torusCast (towerSize L N k)) w ρ M₀ hσ hρ0 (fun i ↦ (hw i).le) hM₀ _)).1
  · rw [integral_const_mul, re_twistAverage_fineWeight_eq_integral_cond_add k N hq.ne' _ w ρ εv
      M₀ m hΦm hnorm (fun _ ↦ Real.pi)]
  · unfold freeMatterPartition
    rw [(integral_cond_twistBox _).2, ← integral_const_mul]

/-- **The complement bound of the zero-flux law in the units of the partition-free bound**
([TP1] Proposition 3.2 in lattice units, `zeroFlux_tower_complement_le`, at the terminal threshold
`c_k τ`): `μ̄(𝔊ᶜ) ≤ ε₃` with `ε₃ = Σ_{j,Υ} 2 e^{-qb_j²/2} + 2 #P e^{-τ²/2}`. -/
theorem zeroFlux_tower_complement_le_ofReal (hL : Odd L) (k N : ℕ) [NeZero N]
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ1 : |ρ| < 1) (Mch : ℝ) {r : ℝ} (hr : 0 < r)
    {l : List (Fin 3)} (hl : l.Nodup) (hk : 2 + 1 < 2 + l.length)
    (hm : ∀ μ ∈ l, 2 ≤ towerSize L N k) (qb : Fin k → ℝ) (hqb : ∀ i, 0 ≤ qb i) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    ((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ Mch r).map
        (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
          r 1))
      {F | plaquetteRelabel 2 _ (WithLp.toLp 2 F) ∈
        (towerGood (Fin 3) L b k N qb (towerCurlScale L (Fin 3) k * τ))ᶜ} ≤
      ENNReal.ofReal (∑ c : TowerBasisIndex (Fin 3) L κ N k, 2 * Real.exp (-qb c.1 ^ 2 / 2) +
        Fintype.card (LatticePlaquette (Fin 3 → ZMod N) (Fin 3)) *
          (2 * Real.exp (-τ ^ 2 / 2))) := by
  have hc0 : towerCurlScale L (Fin 3) k ≠ 0 := (towerCurlScale_pos (L := L) (ι := Fin 3) k).ne'
  have hexp : -(towerCurlScale L (Fin 3) k * τ) ^ 2 / (2 * towerCurlScale L (Fin 3) k ^ 2) =
      -τ ^ 2 / 2 := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hc0)) two_ne_zero]
    ring
  have h := zeroFlux_tower_complement_le hL k N b hσ hσσ (fun i ↦ (hw i).ne') (hw 0).le
    (hw (Fin.last 3)).le hρ1 Mch hr hl hk hm qb hqb
    (mul_nonneg (towerCurlScale_pos (L := L) (ι := Fin 3) k).le hτ)
  rw [hexp] at h
  refine h.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg (Fintype.card (LatticePlaquette (Fin 3 → ZMod N) (Fin 3)))),
    ENNReal.ofReal_natCast]

/-- **eq:term-partition-free-bound with the complement bound discharged** (QED3.tex 31a47c5
l.15031–15037, first inequality; the first half of eq:term-complement-bound, l.14439, by
`zeroFlux_tower_complement_le`, [TP1] Proposition 3.2 in lattice units): REDUCTION on
eq:term-density-remainder (`hrem`) and eq:term-penalty-twist-bound (`hpen`), NOT the source
statement. As `abs_log_matterPartition_sub_log_freeMatterPartition_le`, with `hcompl` replaced by
the hypotheses of the zero-flux Gaussian domination (`|ρ| < 1`, a list `l` of at least two
distinct directions on a torus of side at least two) and nonnegative thresholds `qb`, and with
`ε₃ = Σ_{j,Υ} 2 e^{-qb_j²/2} + 2 #P e^{-τ²/2}` explicit. Weaker than the print: as there, and
`ε₃ ≤ 1/2` is a hypothesis (the print's stop conditions give it). -/
theorem abs_log_matterPartition_sub_log_freeMatterPartition_le_of_tower (hL : Odd L) (k N : ℕ)
    [NeZero N] {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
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
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    (qb : Fin k → ℝ) (hqb : ∀ i, 0 ≤ qb i) {τ : ℝ} (hτ : 0 ≤ τ) {l : List (Fin 3)}
    (hl : l.Nodup) (hk : 2 + 1 < 2 + l.length) (hm : ∀ μ ∈ l, 2 ≤ towerSize L N k)
    {Vk ε₁ ε₂ : ℝ} {R : (Fin 3 → ℝ) → ℝ}
    (hrem : ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * τ),
      dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k
        N qb εv q M₀ m (fun _ ↦ ((Real.pi / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        (A + fun l ↦ θ l.dir / (q * N)) =
        (((det (chamberDirac (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
            (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re /
          (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)).re *
          (Real.exp (-Vk) * R θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ ε₁)
    (hpen : ∀ θ : Fin 3 → ℝ, |Real.log (R θ) -
      Real.log ((det (chamberDirac (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
          ((constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)) *
            constantLink fun μ ↦ θ μ / ((towerSize L N k : ℕ) : ℝ)))).re /
        (det (chamberDirac (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
          (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re)| ≤ ε₂)
    (hR : ∀ θ, 0 < R θ)
    (hRi : Integrable R (volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]))
    (hε₁ : 0 ≤ ε₁) (hε₁' : ε₁ ≤ 1 / 2)
    (hε₃ : ∑ c : TowerBasisIndex (Fin 3) L κ N k, 2 * Real.exp (-qb c.1 ^ 2 / 2) +
      Fintype.card (LatticePlaquette (Fin 3 → ZMod N) (Fin 3)) * (2 * Real.exp (-τ ^ 2 / 2)) ≤
        1 / 2)
    (hε₄ : Fintype.card (LatticePlaquette (Fin 3 → ZMod N) (Fin 3)) *
      (2 * Real.exp (-τ ^ 2 / 2)) ≤ 1 / 2) :
    |Real.log (matterPartition (towerSize L N k) q σ w ρ (M₀ + m)) -
        Real.log (freeMatterPartition (towerSize L N k) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w
          ρ M₀ (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ))) -
        εv * ((towerSize L N k : ℕ) : ℝ) ^ 3 + Vk| ≤
      2 * ε₁ + ε₂ + 2 * (∑ c : TowerBasisIndex (Fin 3) L κ N k, 2 * Real.exp (-qb c.1 ^ 2 / 2) +
        Fintype.card (LatticePlaquette (Fin 3 → ZMod N) (Fin 3)) * (2 * Real.exp (-τ ^ 2 / 2))) +
      2 * (Fintype.card (LatticePlaquette (Fin 3 → ZMod N) (Fin 3)) *
        (2 * Real.exp (-τ ^ 2 / 2))) := by
  have hρ : ρ ^ 2 ≠ 1 := fun h ↦ by
    have h1 : |ρ| ^ 2 = 1 := by rw [sq_abs]; exact h
    nlinarith [abs_nonneg ρ]
  have hr : 0 < 2 * Real.pi / q := div_pos (mul_pos two_pos Real.pi_pos) hq
  exact abs_log_matterPartition_sub_log_freeMatterPartition_le hL k N hq hσ hσσ hw hρ0 hρ M₀ m εv
    hM₀ f hf b qb hτ hrem hpen (zeroFlux_tower_complement_le_ofReal hL k N b hσ hσσ hw hρ1
      (M₀ + m) hr hl hk hm qb hqb hτ) hR hRi hε₁ hε₁' (by positivity) hε₃ hε₄

/-- **Witness of the hypotheses of the bridge theorems and of the partition-free bound**
(ruling 4): on the tower torus of side `N' = L^k N ≥ 2`, the inclusion of the `1`-cochains
orthogonal to the closed ones is an isometry with the required range (the witness of
`matterPartition_twistAverage_hypotheses_witness`), the Pauli matrices are Hermitian with the
Clifford relations, the standard weights `(6, 6√2, 6√2, 6)` are positive, `ρ = 1/2` has `0 ≤ ρ`,
`ρ² ≠ 1` and `|ρ| < 1`, `M₀ = 1 + ρ/2 Σw` has `M₀ - ρ/2 Σw = 1 > 0`, and the list `[0, 1]` of
directions meets the hypotheses of the zero-flux Gaussian domination. -/
theorem partitionFreeBound_hypotheses_witness (k N : ℕ) [NeZero N]
    (hN : 2 ≤ towerSize L N k) :
    (∃ V : Submodule ℝ (EuclideanSpace ℝ
        (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1)),
      ∀ x, x ∈ Set.range V.subtypeₗᵢ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
          ∑ c, u c * x.ofLp c = 0) ∧
      (∀ μ, (pauli μ).IsHermitian) ∧
      (∀ μ ν, pauli μ * pauli ν + pauli ν * pauli μ = if μ = ν then 2 else 0) ∧
      (∀ i, 0 < (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) ∧
      (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ^ 2 ≠ 1 ∧ |(1 / 2 : ℝ)| < 1 ∧
      0 < (1 + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) -
        1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i ∧
      ([0, 1] : List (Fin 3)).Nodup ∧ 2 + 1 < 2 + ([0, 1] : List (Fin 3)).length ∧
      ∀ μ ∈ ([0, 1] : List (Fin 3)), 2 ≤ towerSize L N k := by
  obtain ⟨hV, hσ, hσσ, -, -⟩ := matterPartition_twistAverage_hypotheses_witness (towerSize L N k)
  refine ⟨hV, hσ, hσσ, standardWeights_pos, by norm_num, by norm_num, ?_, ?_, by decide,
    by decide, fun _ _ ↦ hN⟩
  · rw [abs_of_pos (by norm_num)]
    norm_num
  · rw [add_sub_cancel_right]
    exact one_pos

end Tower

end AbelianGauge
