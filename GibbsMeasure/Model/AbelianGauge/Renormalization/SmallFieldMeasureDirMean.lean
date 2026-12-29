/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallFieldMeasureAnyMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalSmallFieldMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPrintedUnitsMass

/-!
# The small-field measure is carried by fields of zero directional mean

QED3.tex 31a47c5, prop:interacting-complement (l.19078–19084) and
eq:interacting-small-field-measure (l.19114–19119): the small-field measure `v_sf(dθ dA)` has a
density against `dθ / (2π)³ ⊗ m_*`, and the carrier's terminal law `m_*` is carried by fields of
zero directional mean (`ae_dirMean_eq_zero_towerTerminalLaw`). Here: the representation of the
small-field measure at every real mass, with the further conjunct that `v_sf`-almost every
`(θ, A)` has `dirMean A = 0`.

* `exists_smallFieldMeasure_representation_of_stop_dirMean'`.

## References

* QED3.tex 31a47c5 prop:interacting-complement l.19067–19155.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]

/-- REDUCTION, premises first: `hstop`, `hG` and `a(0) = 0`, as in
`exists_smallFieldMeasure_representation_of_stop'`, whose statement this is with one more
conjunct; weaker than the print as there (the periodic normalisation of record at base field `0`;
`Ystop`, `P`, `𝒞` abstract; `Y = towerFineDensity` in printed units; the open polydisc
`‖t_c‖ < t_x`; the hypotheses of `exists_smallFieldMeasure_mass_mem'`; "`L` entire" and the jet
bound not stated).
**The small-field measure of the representation is carried by fields of zero directional mean**
(QED3.tex 31a47c5 l.19078–19084, eq:interacting-small-field-measure l.19114–19119): a finite
measure `v_sf`, null off `[-π, π]³ × {χ_* = 1}`, with `dirMean A = 0` for `v_sf`-almost every
`(θ, A)`, of mass `μ̄(𝔊)` with `1 - ϖ₀ ≤ μ̄(𝔊) ≤ 1`, such that
`ν̄^{a(t)}(𝔊) / ν̄(F_N) = ∫ e^{𝒢(t; θ, A)} v_sf(dθ dA)` for every mark `t` of the polydisc, at
every real mass `m`. -/
theorem exists_smallFieldMeasure_representation_of_stop_dirMean' (hL : Odd L) (hL2 : 2 ≤ L)
    (k N : ℕ)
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
      (∀ᵐ x ∂vsf, dirMean x.2 = 0) ∧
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
  have := isProbabilityMeasure_towerTerminalLaw (ι := Fin 3) (L := L) k N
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
  have hSm : MeasurableSet {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
      ¬dirMean x.2 = 0} :=
    ((isClosed_eq hdm continuous_const).measurableSet.preimage measurable_snd).compl
  have hz : ∫ x, {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
      ¬dirMean x.2 = 0}.indicator (fun _ ↦ (1 : ℂ)) x ∂vsf = 0 := by
    refine (hdens _).trans (integral_eq_zero_of_ae ?_)
    filter_upwards [hae] with x hx
    have hxS : x ∉ {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
        ¬dirMean x.2 = 0} := fun h ↦ h hx
    simp only [Set.indicator_of_notMem hxS, mul_zero, Pi.zero_apply]
  rw [integral_indicator_const _ hSm, Complex.real_smul, mul_one, Complex.ofReal_eq_zero] at hz
  have := hfin
  refine ⟨vsf, hfin, hsupp, ae_iff.2 ((measureReal_eq_zero_iff (measure_ne_top vsf _)).1 hz),
    hreal, hlo, hhi, fun t ht ↦ ?_⟩
  refine twistAverage_div_eq_integral_cexp_of_stop hL k N _ w ρ b _ εv q M₀ m p hstop
    (fun t ht θ _ A hA h0 ↦ hG t ht θ A hA h0) htx (fun g ↦ ?_) ht
  rw [ha0]
  exact hdens g

end AbelianGauge
