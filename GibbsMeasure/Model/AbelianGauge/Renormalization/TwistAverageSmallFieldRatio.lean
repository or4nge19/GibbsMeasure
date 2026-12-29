/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerLoweredComplement
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalBackgroundBridge
public import GibbsMeasure.Model.AbelianGauge.ZeroFluxWick
public import GibbsMeasure.Model.AbelianGauge.MatterPartition

/-!
# The mass of the small-field measure at zero mark

QED3.tex 31a47c5, proof of prop:interacting-complement, l.19151–19152: "At `t = 0` the mass is
`μ̄(𝔊)`, which lies in `[1 - ϖ₀, 1]`". The mass of the measure eq:interacting-small-field-measure
(l.19114–19119) at `t = 0` is `ν̄(𝔊)/ν̄(F_N)`, the twist-averaged tower measure of the small-field
event divided by its total mass.

* Weaker than the print, first: in the carrier's normalisation of record (the periodic
  `fineWeight` at zero external field, the measure of
  `matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight`; the antiperiodic constant cancels in
  the ratio); `Φ` bounded measurable; the zero-flux law is the
  carrier's `zeroFluxLaw` at the mass `M₀ + m` and `r = 2π/q`; the bounds carry the hypotheses of
  `zeroFlux_tower_complement_le_smallFieldTail` (weaker than the print as there). The measure
  `v_sf` itself is not constructed here.
* `twistAverage_mul_fineWeight_div_eq_integral_zeroFluxLaw`: `ν̄(Φ)/ν̄(1) = μ̄(Φ)` for bounded
  measurable `Φ` of the curvature.
* `one_sub_le_measureReal_towerGood_zeroFluxLaw`: `1 - ϖ₀ ≤ μ̄(𝔊) ≤ 1`.
* `twistAverage_towerGood_div_eq_measureReal`: the mass at zero mark, `ν̄(𝔊)/ν̄(F_N) = μ̄(𝔊)`, in
  `[1 - ϖ₀, 1]`.

## References

* QED3.tex 31a47c5 prop:interacting-complement l.19067–19152, prop:term-partition-bounds
  l.15016–15058.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]

/-- **The normalized twist average of the tower measure is the zero-flux expectation** (QED3.tex
31a47c5 l.19151, the mass of the small-field measure as `μ̄`; eq:term-matter-normalization,
l.15004–15010, in the carrier's normalisation of record). Weaker than the print, first: `Φ` is
bounded measurable; the fine weight is the carrier's periodic `fineWeight` at zero external field.
For the doubled spins of Hermitian `σ` with the Clifford relations, positive weights, `0 ≤ ρ`,
`ρ² ≠ 1`, `M₀ - ρ/2 Σw > 0`: `ν̄(Φ)/ν̄(1) = ∫ Φ(F) dμ̄(F)`, `ν̄(Φ)` the twist average of
`∫ Φ(G) w_N(A(G) + H_θ) dγ_{N'}(G)`, `μ̄` the zero-flux law at mass `M₀ + m`. -/
theorem twistAverage_mul_fineWeight_div_eq_integral_zeroFluxLaw (hL : Odd L) (k N : ℕ)
    [NeZero N] {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 ≠ 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {Φ : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) → ℂ}
    (hΦm : Measurable Φ) {C : ℝ} (hΦ : ∀ G, ‖Φ G‖ ≤ C)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0) :
    (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, Φ G *
            fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
              w ρ εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
            fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
              w ρ εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) =
      ∫ x, Φ (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
            (Pi.single ν 1)) (2 * Real.pi / q) 1 x)))
        ∂(zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m)
          (2 * Real.pi / q)) := by
  have hA := matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight hL k N hq hσ hσσ hw hρ0 hρ
    M₀ m εv hM₀ hΦm hΦ f hf
  have hA1 := matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight hL k N hq hσ hσσ hw hρ0 hρ
    M₀ m εv hM₀ (Φ := fun _ ↦ (1 : ℂ)) measurable_const (C := 1) (fun _ ↦ by simp) f hf
  have hr : 0 < 2 * Real.pi / q := div_pos (mul_pos two_pos Real.pi_pos) hq
  have := isProbabilityMeasure_zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) hσσ
    (fun i ↦ (hw i).ne') hρ (M₀ + m) hr
  simp only [integral_const, probReal_univ, one_smul, one_mul] at hA1
  have hz : (matterPartition (towerSize L N k) q σ w ρ (M₀ + m) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (matterPartition_pos (towerSize L N k) hq hσσ (fun i ↦ (hw i).ne')
      hρ (M₀ + m)).ne'
  have hK : (Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) *
      det (chamberDiracC (ZMod.torusCast (towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
      (det_chamberDiracC_one_pos (towerSize L N k) hσ (fun i ↦ (hw i).le) hρ0 hM₀).ne'
  have alg : ∀ z K a b e : ℂ, z ≠ 0 → K ≠ 0 → z * e = K * a → z * 1 = K * b → a / b = e := by
    intro z K a b e hz hK h1 h2
    have hb : b ≠ 0 := by
      rintro rfl
      exact hz (by simpa using h2)
    rw [div_eq_iff hb]
    apply mul_left_cancel₀ hK
    linear_combination -h1 + e * h2
  exact alg _ _ _ _ _ hz hK hA hA1

/-- **The small-field event has zero-flux probability in `[1 - ϖ₀, 1]`** (QED3.tex 31a47c5
l.19151–19152, from eq:interacting-small-field-tail l.19095–19097 and `𝔊⁻ ⊆ 𝔊`). Weaker than the
print, first: the hypotheses of `zeroFlux_tower_complement_le_smallFieldTail` (the zero-flux
domination adds `|ρ| < 1` and a list of two directions of side at least two); the thresholds are
the carrier's. `1 - ϖ₀ ≤ μ̄(𝔊) ≤ 1` with `ϖ₀ = 18 ℓ_*³ e^{-p_{0*}/2} + 6 ℓ_*³ e^{-(p_*-1)²/(2C₀²)}`
(eq:interacting-complement-constants, l.19053–19054). -/
theorem one_sub_le_measureReal_towerGood_zeroFluxLaw (hL : Odd L) (hL2 : 2 ≤ L) (k N : ℕ)
    [NeZero N] {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ1 : |ρ| < 1) (Mch : ℝ) {r : ℝ} (hr : 0 < r)
    {l : List (Fin 3)} (hl : l.Nodup) (hk : 2 + 1 < 2 + l.length)
    (hm : ∀ μ ∈ l, 2 ≤ towerSize L N k) {v : ℝ} (hv : 3 ≤ v) {p₀ : ℕ}
    (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {p : ℝ} (hp : 1 ≤ p) :
    1 - (18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) ≤
      (zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ Mch r).real
        ((fun x ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
            (Pi.single ν 1)) r 1 x))) ⁻¹'
          towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
            (towerCurlScale L (Fin 3) k * p)) ∧
      (zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ Mch r).real
        ((fun x ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
            (Pi.single ν 1)) r 1 x))) ⁻¹'
          towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
            (towerCurlScale L (Fin 3) k * p)) ≤ 1 := by
  have hρ2 : ρ ^ 2 ≠ 1 := by
    intro h
    obtain ⟨h1, h2⟩ := abs_lt.1 hρ1
    nlinarith
  have := isProbabilityMeasure_zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) hσσ
    (fun i ↦ (hw i).ne') hρ2 Mch hr
  have hc := zeroFlux_tower_complement_le_smallFieldTail hL hL2 k N b hσ hσσ hw hρ1 Mch hr hl hk
    hm hv h28 hC₀ hp
  exact one_sub_le_measureReal_preimage_of_map_compl_le _ measurable_fieldStrength
    ((plaquetteRelabel 2 (towerSize L N k)).continuous.comp (PiLp.continuous_toLp 2 _)).measurable
    (isClosed_towerGood b k N _ _).measurableSet (by positivity) hc

/-- **The mass of the small-field measure at zero mark** (QED3.tex 31a47c5 l.19151–19152: "at
`t = 0` the mass is `μ̄(𝔊)`, which lies in `[1 - ϖ₀, 1]`"; the mass of
eq:interacting-small-field-measure, l.19114–19119, is `ν̄(𝔊)/ν̄(F_N)`). Weaker than the print,
first: in the carrier's normalisation of record (as in
`twistAverage_mul_fineWeight_div_eq_integral_zeroFluxLaw`) and under the hypotheses of
`one_sub_le_measureReal_towerGood_zeroFluxLaw` at the zero-flux law of mass `M₀ + m`,
`r = 2π/q`; the measure `v_sf` is not constructed here. `ν̄(𝔊)/ν̄(F_N) = μ̄(𝔊)` and
`1 - ϖ₀ ≤ μ̄(𝔊) ≤ 1`. -/
theorem twistAverage_towerGood_div_eq_measureReal (hL : Odd L) (hL2 : 2 ≤ L) (k N : ℕ)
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
    (hm : ∀ μ ∈ l, 2 ≤ towerSize L N k) {v : ℝ} (hv : 3 ≤ v) {p₀ : ℕ}
    (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {p : ℝ} (hp : 1 ≤ p) :
    (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, (((towerGood (Fin 3) L b k N
            (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
            (towerCurlScale L (Fin 3) k * p)).indicator 1 G : ℝ) : ℂ) *
            fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
              w ρ εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
            fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
              w ρ εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) =
      (((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m)
          (2 * Real.pi / q)).real
        ((fun x ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
            (Pi.single ν 1)) (2 * Real.pi / q) 1 x))) ⁻¹'
          towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
            (towerCurlScale L (Fin 3) k * p)) : ℝ) : ℂ) ∧
    1 - (18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) ≤
      (zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m) (2 * Real.pi / q)).real
        ((fun x ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
            (Pi.single ν 1)) (2 * Real.pi / q) 1 x))) ⁻¹'
          towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
            (towerCurlScale L (Fin 3) k * p)) ∧
      (zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m) (2 * Real.pi / q)).real
        ((fun x ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
            (Pi.single ν 1)) (2 * Real.pi / q) 1 x))) ⁻¹'
          towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
            (towerCurlScale L (Fin 3) k * p)) ≤ 1 := by
  have hρ2 : ρ ^ 2 ≠ 1 := by
    intro h
    obtain ⟨h1, h2⟩ := abs_lt.1 hρ1
    nlinarith
  have hr : 0 < 2 * Real.pi / q := div_pos (mul_pos two_pos Real.pi_pos) hq
  have hS := (isClosed_towerGood (ι := Fin 3) (L := L) b k N
    (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
    (towerCurlScale L (Fin 3) k * p)).measurableSet
  have hΦm : Measurable fun G : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) ↦
      (((towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
        (towerCurlScale L (Fin 3) k * p)).indicator 1 G : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_one.indicator hS)
  have hΦC : ∀ G : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)),
      ‖(((towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
        (towerCurlScale L (Fin 3) k * p)).indicator 1 G : ℝ) : ℂ)‖ ≤ 1 := fun G ↦ by
    by_cases hG : G ∈ towerGood (Fin 3) L b k N
      (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k * p)
    · simp [hG]
    · simp [hG]
  have hgm : Measurable fun x ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
      (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
        (Pi.single ν 1)) (2 * Real.pi / q) 1 x)) :=
    ((plaquetteRelabel 2 (towerSize L N k)).continuous.comp
      (PiLp.continuous_toLp 2 _)).measurable.comp measurable_fieldStrength
  exact ⟨(twistAverage_mul_fineWeight_div_eq_integral_zeroFluxLaw hL k N hq hσ hσσ hw hρ0 hρ2 M₀ m
      εv hM₀ hΦm hΦC f hf).trans (integral_ofReal_indicator_comp _ hgm hS),
    one_sub_le_measureReal_towerGood_zeroFluxLaw hL hL2 k N b hσ hσσ hw hρ1 (M₀ + m) hr hl hk hm
      hv h28 hC₀ hp⟩

end AbelianGauge
