/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeReferenceThetaAnyMass

/-!
# The reference error with the stop at the antiperiodic base on fields of zero directional mean

QED3.tex 31a47c5, thm:interacting-reference-error, eq:interacting-Theta-bound (l.19335–19345)
for `Θ_m^{(0)}`, with the small-field measure of the stop at the antiperiodic base `a(t) + A_χ`
(l.948–949) and the premises at a field asked only at the fields `(θ, A)` of
`[-π, π]³ × {χ_* = 1}` with `dirMean A = 0`: the small-field measure has a density against
`dθ / (2π)³ ⊗ m_*` (eq:interacting-small-field-measure l.19114–19119) and the terminal law
`m_*` is carried by fields of zero directional mean.

* `rpow_abs_centeredMixedDeriv_le_of_smallFieldMeasure_of_seamStop_of_dirMean'` (namespace
  `AbelianGauge`): a REDUCTION on the directional-mean clause at the antiperiodic base.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open Finset MvPolynomial
open scoped ComplexOrder

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]

/-- REDUCTION, premise first: `hdm`, the representation of the small-field measure of the stop
at the antiperiodic base with the further conjunct that `v_sf`-almost every `(θ, A)` has
`dirMean A = 0`, in its text: the hypotheses of
`exists_smallFieldMeasure_representation_of_seamStop'` (the stop identity `hstop` at
`a(t) + A_χ`, `α_χ = π/q`, l.948–949) imply its conclusion with that conjunct, the conjunct of
`exists_smallFieldMeasure_representation_of_stop_dirMean'` at the periodic base
(prop:interacting-complement l.19078–19084, eq:interacting-small-field-measure l.19114–19119:
`v_sf` has a density against `dθ / (2π)³ ⊗ m_*`, and `m_*` is carried by fields of zero
directional mean).
WEAKER THAN THE PRINT, said next: as
`rpow_abs_centeredMixedDeriv_le_of_smallFieldMeasure_of_seamStop_of_terminalSmall'` (`Ystop`,
`P`, `𝒞` abstract, the marks in `‖t_c‖ < t_x`, the items of
`rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation`), with the premises at a field
asked only at the fields `(θ, A)` of `[-π, π]³ × {χ_* = 1}` with `dirMean A = 0`, the fields at
which `hstop` and `hG` are asked.
**thm:interacting-reference-error, eq:interacting-Theta-bound for `Θ_d^{(0)}` with the stop at
the antiperiodic base and the field premises on fields of zero directional mean** (QED3.tex
31a47c5 l.19335–19345), a REDUCTION. PREMISES, named first: `hdm`; `hstop`, `hG` (antecedents
of `hdm`); `hΦ`, `hLa`, `hL4` (l.19085–19088); `hmix`, `hϖ` (eq:interacting-mixed-logarithm
l.18974–18978) and `hw1`, `hw1M` (eq:interacting-one-cell-error l.18213–18215) at the fields of
that set. DISCHARGED: the measure of mass at most one, the representation on the polydisc
`|t|_∞ < t_x/2` and the null complement of the set. Conclusion: as
`rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation`. -/
theorem rpow_abs_centeredMixedDeriv_le_of_smallFieldMeasure_of_seamStop_of_dirMean'
    (hL : Odd L) (hL2 : 2 ≤ L) (k N : ℕ)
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
    [Fintype σ'] [DecidableEq σ']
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
    (hG : ∀ t : σ' → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ,
      ∀ A ∈ terminalSmall (Fin 3) N p, dirMean A = 0 →
        Ystop (P θ A) (𝒞 t) = Ystop (P θ A) (𝒞 0) * Complex.exp (G t (θ, A)))
    (ha0 : a 0 = 0) (htx : 0 < tx)
    (hdm : (Odd L) → (2 ≤ L) → (0 < q) → (∀ μ, (σ μ).IsHermitian) → (∀ μ ν, σ μ * σ ν + σ ν * σ μ =
      if μ = ν then 2 else 0) → (∀ i, 0 < w i) → (0 ≤ ρ) → (|ρ| < 1) → (0 < M₀ - ρ / 2 * ∑ i, w i) →
      (∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ :
      Fin 3 ↦ towerSize L N k) i))) 1, ∑ c, u c * x.ofLp c = 0) → (l.Nodup) → (2 + 1 < 2 + l.length)
      → (∀ μ ∈ l, 2 ≤ towerSize L N k) → (3 ≤ v) → (28 ≤ p₀ * v ^ (p₀ - 1)) → (1 ≤ C₀) → (1 ≤ p) →
      (∃ c : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ, (∀ θ A, c θ A ≠ 0) ∧ ∀ t
      : σ' → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N p, dirMean A = 0
      → Ystop (P θ A) (𝒞 t) = c θ A * towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b
      k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q M₀ m (a t + chamberSeamField
      (towerSize L N k) fun _ ↦ Real.pi / q) (towerCurlScale L (Fin 3) k • (A + fun l ↦ θ l.dir / (q
      * towerCurlScale L (Fin 3) k * N)))) → (∀ t : σ' → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀ A
      ∈ terminalSmall (Fin 3) N p, dirMean A = 0 → Ystop (P θ A) (𝒞 t) = Ystop (P θ A) (𝒞 0) *
      Complex.exp (G t (θ, A))) → (a 0 = 0) → (0 < tx) → ∃ vsf : Measure ((Fin 3 → ℝ) × (LatticeLink
      (Fin 3 → ZMod N) (Fin 3) → ℝ)), IsFiniteMeasure vsf ∧ vsf ((Set.univ.pi fun _ : Fin 3 ↦
      Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) N p)ᶜ = 0 ∧ (∀ᵐ x ∂vsf, dirMean x.2 = 0)
      ∧ vsf.real Set.univ = (zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m) (2 *
      Real.pi / q)).real ((fun x ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
      (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1)) (2 *
      Real.pi / q) 1 x))) ⁻¹' towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L
      / 2) ^ p₀) (towerCurlScale L (Fin 3) k * p)) ∧ 1 - (18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2)
      + 6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) ≤ vsf.real Set.univ ∧ vsf.real
      Set.univ ≤ 1 ∧ ∀ t : σ' → ℂ, (∀ i, ‖t i‖ < tx) → (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc
      (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ F in towerGood (Fin 3) L b k N (fun j ↦ (v + ((j
      : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k * p), fineWeight
      (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m ((fun l
      ↦ ((towerTransversePotential (Fin 3) L k N F l + θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) :
      ℂ)) + a t) ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
      (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) / (∫ θ in Set.univ.pi fun _ : Fin 3
      ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ F, fineWeight (ZMod.torusCast
      (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m (fun l ↦
      ((towerTransversePotential (Fin 3) L k N F l + θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) :
      ℂ)) ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map (exactCurvatureSpace
      (Fin 3) (towerSize L N k)).subtypeL)) = ∫ x, Complex.exp (G t x) ∂vsf)
    {Φ Rsf Lc : (σ' → ℂ) → ℂ} {ℓ₀ : ℂ → ℂ}
    {wc : σ' → ℂ → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ}
    {ρt B r R M₁ κ₁ sκ ϖ ϖp ν : ℝ} {d : ℕ}
    (hRsf : ∀ t : σ' → ℂ, Rsf t =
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
                (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)))
    (hΦ : ∀ t ∈ Set.univ.pi fun _ : σ' ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + Lc t)
    (hLa : DifferentiableOn ℂ Lc (Set.univ.pi fun _ : σ' ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hL4 : weightedCoeffNorm r
      (∑ β ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : σ' ↦ 4),
        monomial β ((∑ n ∈ range (4 * Fintype.card σ' + 1), ∑ v : Fin n → σ',
          C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n Lc 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff β)) ≤
        ν ^ Fintype.card σ')
    (hmix : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ (terminalSmall (Fin 3)
      N p ∩ {A | dirMean A = 0}), ∀ S : Finset σ', 2 ≤ S.card → ∀ t : σ' → ℂ, (∀ c, ‖t c‖ ≤ tx / 2)
      → ‖Function.variableSetComponent (fun t ↦ G t x) S t‖ ≤ ϖ)
    (hϖ : ϖ ≤ ϖp)
    (hw1 : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ (terminalSmall (Fin 3)
      N p ∩ {A | dirMean A = 0}), ∀ c, DiffContOnCl ℂ (fun sκ ↦ wc c sκ x) (Metric.ball 0 R))
    (hw1M : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ (terminalSmall (Fin 3)
      N p ∩ {A | dirMean A = 0}), ∀ c, ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖wc c z x‖ ≤ M₁)
    {ψ : (σ' → ℝ) → ℝ}
    (hψ : ∀ x : σ' → ℝ, (∀ i, |x i| < tx / 2) → (ψ x : ℂ) = Φ fun i ↦ (x i : ℂ))
    {c₀ : ℝ} (hc₀ : (c₀ : ℂ) = iteratedDeriv d (fun sκ ↦ Complex.exp (ℓ₀ sκ)) 0)
    {cs : List σ'} (hcs : cs.Nodup) (hcsu : ∀ i, i ∈ cs)
    (hΦa : DifferentiableOn ℂ Φ (Set.univ.pi fun _ : σ' ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGa : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ (terminalSmall (Fin 3)
      N p ∩ {A | dirMean A = 0}), DifferentiableOn ℂ (fun t ↦ G t x) (Set.univ.pi fun _ : σ' ↦
      Metric.ball (0 : ℂ) (tx / 2)))
    (hGc : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ (terminalSmall (Fin 3)
      N p ∩ {A | dirMean A = 0}), ContinuousOn (fun t ↦ G t x) (Set.univ.pi fun _ : σ' ↦
      Metric.closedBall (0 : ℂ) (tx / 2)))
    (hGm : ∀ t, Measurable fun x ↦ G t x) (hρ : 0 < ρt) (hρx : ρt < tx / 2)
    (hGb : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ (terminalSmall (Fin 3)
      N p ∩ {A | dirMean A = 0}), ∀ t : σ' → ℂ, (∀ c, ‖t c‖ = ρt) → ‖Complex.exp (G t x)‖ ≤ B)
    (hG0 : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ (terminalSmall (Fin 3)
      N p ∩ {A | dirMean A = 0}), G 0 x = 0) (hℓ₀0 : ℓ₀ 0 = 0)
    (hwc : ∀ c sκ x, wc c sκ x = G (Pi.single c sκ) x - ℓ₀ sκ)
    (hℓ₀ : DifferentiableOn ℂ ℓ₀ (Metric.ball (0 : ℂ) (tx / 2)))
    (hN : DiffContOnCl ℂ (fun sκ ↦ Complex.exp (ℓ₀ sκ)) (Metric.ball 0 (4 * r)))
    (hN1 : ∀ z ∈ Metric.sphere (0 : ℂ) (4 * r), ‖Complex.exp (ℓ₀ z) - 1‖ ≤ 1 / 2)
    (hr : 0 < r) (hrR : 2 * r ≤ R) (hrx : 2 * r ≤ tx / 2) (hκ0 : 0 ≤ κ₁) (hM₁ : 2 * M₁ ≤ κ₁)
    (hκ1 : κ₁ ≤ 1) (hs0 : 0 ≤ sκ) (hjet : 2 * ϖp ≤ κ₁ ^ Fintype.card σ')
    (hNκ : (Fintype.card σ' : ℝ) * κ₁ ^ (1 - sκ) ≤ 1 / 2) (hN2 : 2 ≤ Fintype.card σ') (hν : 0 ≤ ν)
    (hνκ : ν ≤ κ₁ ^ sκ) (hd0 : d ≠ 0) (hd4 : d ≤ 4) :
    |ProbabilityTheory.centeredMixedDeriv d c₀ cs ψ| ^ (1 / (Fintype.card σ' : ℝ)) ≤
        (d.factorial : ℝ) / r ^ d * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ∧
      (d.factorial : ℝ) / r ^ d * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ≤
        8 * (d.factorial : ℝ) / r ^ d * κ₁ ^ sκ := by
  obtain ⟨vsf, hfin, hsupp, hdm0, -, -, hhi, hrep⟩ := hdm hL hL2 hq hσ hσσ hw hρ0 hρ1 hM₀ hf hl hk
    hside hv h28 hC₀ hp hstop hG ha0 htx
  have := hfin
  have hΩ : vsf ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
      (terminalSmall (Fin 3) N p ∩ {A | dirMean A = 0}))ᶜ = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hsupp (ae_iff.1 hdm0))
    by_cases h1 : x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p
    · refine Set.mem_union_right _ (show ¬dirMean x.2 = 0 from fun h2 ↦ ?_)
      exact (Set.mem_compl_iff _ _).1 hx
        (Set.mem_prod.2 ⟨(Set.mem_prod.1 h1).1, Set.mem_inter (Set.mem_prod.1 h1).2 h2⟩)
    · exact Set.mem_union_left _ ((Set.mem_compl_iff _ _).2 h1)
  refine rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation_of_null_compl (μ := vsf) hhi
    (fun t ht ↦ ?_) hΦ hLa hL4 hmix hϖ hw1 hw1M hΩ hψ hc₀ hcs hcsu htx hΦa hGa hGc hGm hρ hρx
    hGb hG0 hℓ₀0 hwc hℓ₀ hN hN1 hr hrR hrx hκ0 hM₁ hκ1 hs0 hjet hNκ hN2 hν hνκ hd0 hd4
  rw [hRsf]
  exact hrep t fun i ↦ (mem_ball_zero_iff.1 (Set.mem_univ_pi.1 ht i)).trans (by linarith)

end AbelianGauge
