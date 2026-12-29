/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeReferenceThetaStop

/-!
# The reference error of the interacting response with the field premises on a set of full measure

QED3.tex 31a47c5, thm:interacting-reference-error, eq:interacting-Theta-bound (l.19335–19345) for
`Θ_m^{(0)}` (l.17907–17913), with every premise at a field `(θ, A)` asked only on a set whose
complement is null for the small-field measure (the print: `v_sf` lives on
`[-π, π]³ × {A : χ_*(A) = 1}`, l.19078–19080).

* `AbelianGauge.rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation_of_null_compl`: a
  REDUCTION, for any finite measure and any set of full measure.
* `AbelianGauge.rpow_abs_centeredMixedDeriv_le_of_smallFieldMeasure_of_stop_of_terminalSmall`:
  a REDUCTION, for the small-field measure of the stop and the set `[-π, π]³ × {χ_* = 1}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open Finset MvPolynomial
open scoped ComplexOrder

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: as
`rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation` (a parameter `κ ≤ 1` with `2 M_1 ≤ κ`
in place of `κ̄_1 = 6 e_*^{1/4-9ε}` and of the constant `3` of eq:interacting-one-cell-error, the
one-cell error on a circle `|t| = R` with `2r ≤ R`, the derivative order `d` any of `1, …, 4`, the
measurability, the torus bound and the continuity of `𝒢` as hypotheses, `v` any finite measure of
mass at most one, `ψ = Φ̊` on the real box and `c_d` real as hypotheses). Its premises and
hypotheses at a field `(θ, A)` (eq:interacting-mixed-logarithm `hmix`, the one-cell error `hw1`,
`hw1M`, the holomorphy, the continuity and the torus bound of `𝒢(·; θ, A)` and `𝒢(0; θ, A) = 0`)
are asked here only at the fields of a set `Ω_sf` whose complement is `v`-null (the print: `v_sf`
lives on `[-π, π]³ × {χ_* = 1}`, l.19078–19080); the measurability of `𝒢(t; ·)` and the relation
`w_c(t) = 𝒢(t e_c) - ℓ_0(t)` stay at every field.
**thm:interacting-reference-error, eq:interacting-Theta-bound for `Θ_d^{(0)}` with the field
premises on a set of full measure** (QED3.tex 31a47c5 l.19335–19345), a REDUCTION. PREMISES,
named first: `hμ1`, `hsf`, `hΦ`, `hLa`, `hL4`, `hmix` (on `Ω_sf`), `hϖ`, `hw1`, `hw1M` (on
`Ω_sf`). Conclusion: as `rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation`,
`Θ ≤ d! r^{-d} (2 e κ^s + λ_L) ≤ 8 d! r^{-d} κ^s`. -/
theorem rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation_of_null_compl
    {σ Ω : Type*} [Fintype σ] [DecidableEq σ] [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ] {Ωsf : Set Ω}
    {G : (σ → ℂ) → Ω → ℂ} {Φ Rsf L : (σ → ℂ) → ℂ} {ℓ₀ : ℂ → ℂ} {w : σ → ℂ → Ω → ℂ}
    {tx ρ B r R M₁ κ s ϖ ϖp ν : ℝ} {d : ℕ}
    (hμ1 : μ.real Set.univ ≤ 1)
    (hsf : ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2),
      Rsf t = ∫ x, Complex.exp (G t x) ∂μ)
    (hΦ : ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + L t)
    (hLa : DifferentiableOn ℂ L (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hL4 : weightedCoeffNorm r
      (∑ β ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ 4),
        monomial β ((∑ n ∈ range (4 * Fintype.card σ + 1), ∑ v : Fin n → σ,
          C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n L 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff β)) ≤
        ν ^ Fintype.card σ)
    (hmix : ∀ x ∈ Ωsf, ∀ S : Finset σ, 2 ≤ S.card → ∀ t : σ → ℂ, (∀ c, ‖t c‖ ≤ tx / 2) →
      ‖Function.variableSetComponent (fun t ↦ G t x) S t‖ ≤ ϖ) (hϖ : ϖ ≤ ϖp)
    (hw1 : ∀ x ∈ Ωsf, ∀ c, DiffContOnCl ℂ (fun s ↦ w c s x) (Metric.ball 0 R))
    (hw1M : ∀ x ∈ Ωsf, ∀ c, ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖w c z x‖ ≤ M₁)
    (hΩ : μ Ωsfᶜ = 0)
    {ψ : (σ → ℝ) → ℝ}
    (hψ : ∀ x : σ → ℝ, (∀ i, |x i| < tx / 2) → (ψ x : ℂ) = Φ fun i ↦ (x i : ℂ))
    {c₀ : ℝ} (hc₀ : (c₀ : ℂ) = iteratedDeriv d (fun s ↦ Complex.exp (ℓ₀ s)) 0)
    {cs : List σ} (hcs : cs.Nodup) (hcsu : ∀ i, i ∈ cs)
    (htx : 0 < tx)
    (hΦa : DifferentiableOn ℂ Φ (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGa : ∀ x ∈ Ωsf, DifferentiableOn ℂ (fun t ↦ G t x)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGc : ∀ x ∈ Ωsf, ContinuousOn (fun t ↦ G t x)
      (Set.univ.pi fun _ : σ ↦ Metric.closedBall (0 : ℂ) (tx / 2)))
    (hGm : ∀ t, Measurable fun x ↦ G t x) (hρ : 0 < ρ) (hρx : ρ < tx / 2)
    (hGb : ∀ x ∈ Ωsf, ∀ t : σ → ℂ, (∀ c, ‖t c‖ = ρ) → ‖Complex.exp (G t x)‖ ≤ B)
    (hG0 : ∀ x ∈ Ωsf, G 0 x = 0) (hℓ₀0 : ℓ₀ 0 = 0)
    (hw : ∀ c s x, w c s x = G (Pi.single c s) x - ℓ₀ s)
    (hℓ₀ : DifferentiableOn ℂ ℓ₀ (Metric.ball (0 : ℂ) (tx / 2)))
    (hN : DiffContOnCl ℂ (fun s ↦ Complex.exp (ℓ₀ s)) (Metric.ball 0 (4 * r)))
    (hN1 : ∀ z ∈ Metric.sphere (0 : ℂ) (4 * r), ‖Complex.exp (ℓ₀ z) - 1‖ ≤ 1 / 2)
    (hr : 0 < r) (hrR : 2 * r ≤ R) (hrx : 2 * r ≤ tx / 2) (hκ0 : 0 ≤ κ) (hM₁ : 2 * M₁ ≤ κ)
    (hκ1 : κ ≤ 1) (hs0 : 0 ≤ s) (hjet : 2 * ϖp ≤ κ ^ Fintype.card σ)
    (hNκ : (Fintype.card σ : ℝ) * κ ^ (1 - s) ≤ 1 / 2) (hN2 : 2 ≤ Fintype.card σ) (hν : 0 ≤ ν)
    (hνκ : ν ≤ κ ^ s) (hd0 : d ≠ 0) (hd4 : d ≤ 4) :
    |ProbabilityTheory.centeredMixedDeriv d c₀ cs ψ| ^ (1 / (Fintype.card σ : ℝ)) ≤
        (d.factorial : ℝ) / r ^ d * (2 * Real.exp 1 * κ ^ s + ν) ∧
      (d.factorial : ℝ) / r ^ d * (2 * Real.exp 1 * κ ^ s + ν) ≤
        8 * (d.factorial : ℝ) / r ^ d * κ ^ s := by
  obtain ⟨T, hTm, hTS, hTc⟩ : ∃ T : Set Ω, MeasurableSet T ∧ T ⊆ Ωsf ∧ μ Tᶜ = 0 := by
    refine ⟨(toMeasurable μ Ωsfᶜ)ᶜ, (measurableSet_toMeasurable μ _).compl, fun x hx ↦ ?_, ?_⟩
    · by_contra h
      exact (Set.mem_compl_iff _ _).1 hx (subset_toMeasurable μ _ ((Set.mem_compl_iff _ _).2 h))
    · rw [compl_compl, measure_toMeasurable]
      exact hΩ
  have hae : ∀ᵐ x ∂μ, x ∈ T := mem_ae_iff.2 hTc
  have hint : ∀ f : Ω → ℂ, ∫ y : T, f y ∂(μ.comap Subtype.val) = ∫ x, f x ∂μ := fun f ↦ by
    rw [integral_subtype_comap hTm f, Measure.restrict_eq_self_of_ae_mem hae]
  have hμT : (μ.comap Subtype.val : Measure T).real Set.univ ≤ 1 := by
    rw [measureReal_def, (MeasurableEmbedding.subtype_coe hTm).comap_apply,
      Subtype.coe_image_univ, ← measureReal_def]
    exact (measureReal_mono (Set.subset_univ T)).trans hμ1
  exact rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation (Ω := ↥T)
    (μ := μ.comap Subtype.val) (G := fun t (y : T) ↦ G t y) (w := fun c z (y : T) ↦ w c z y)
    hμT (fun t ht ↦ (hsf t ht).trans (hint fun x ↦ Complex.exp (G t x)).symm) hΦ hLa hL4
    (fun y ↦ hmix y (hTS y.2)) hϖ (fun y ↦ hw1 y (hTS y.2)) (fun y ↦ hw1M y (hTS y.2)) hψ hc₀
    hcs hcsu htx hΦa (fun y ↦ hGa y (hTS y.2)) (fun y ↦ hGc y (hTS y.2))
    (fun t ↦ (hGm t).comp measurable_subtype_coe) hρ hρx (fun y ↦ hGb y (hTS y.2))
    (fun y ↦ hG0 y (hTS y.2)) hℓ₀0 (fun c z y ↦ hw c z y) hℓ₀ hN hN1 hr hrR hrx hκ0 hM₁ hκ1
    hs0 hjet hNκ hN2 hν hνκ hd0 hd4

variable {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]

/-- WEAKER THAN THE PRINT, said first: as
`rpow_abs_centeredMixedDeriv_le_of_smallFieldMeasure_of_stop` (the carrier's periodic
normalisation at base field `0`, the stop density `Ystop`, `P`, `𝒞` abstract, the marks in
`‖t_c‖ < t_x`, and the items of `rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation`).
The premises and hypotheses at a field are asked at the fields `(θ, A)` of
`[-π, π]³ × {χ_* = 1}` (`terminalSmall`), off which the small-field measure is null
(l.19078–19080), also at those with `dirMean A ≠ 0`, where `hstop` and `hG` say nothing: that
`v_sf` is null on them is not a clause of `exists_smallFieldMeasure_representation_of_stop`.
**thm:interacting-reference-error, eq:interacting-Theta-bound for `Θ_d^{(0)}` with the
small-field measure of the stop and the field premises on its set** (QED3.tex 31a47c5
l.19335–19345; prop:interacting-complement l.19078–19084), a REDUCTION. PREMISES, named first:
`hstop`, `hG` (of `exists_smallFieldMeasure_representation_of_stop`); `hΦ`, `hLa`, `hL4`
(l.19085–19088); `hmix`, `hϖ` (eq:interacting-mixed-logarithm l.18974–18978) and `hw1`, `hw1M`
(eq:interacting-one-cell-error l.18213–18215) at the fields of that set. DISCHARGED: the measure
of mass at most one, the representation on the polydisc `|t|_∞ < t_x/2` and the null complement
of the set. Conclusion: as `rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation`. -/
theorem rpow_abs_centeredMixedDeriv_le_of_smallFieldMeasure_of_stop_of_terminalSmall
    (hL : Odd L) (hL2 : 2 ≤ L) (k N : ℕ)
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
            w ρ b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q M₀ m (a t)
            (towerCurlScale L (Fin 3) k •
              (A + fun l ↦ θ l.dir / (q * towerCurlScale L (Fin 3) k * N))))
    (hG : ∀ t : σ' → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ,
      ∀ A ∈ terminalSmall (Fin 3) N p, dirMean A = 0 →
        Ystop (P θ A) (𝒞 t) = Ystop (P θ A) (𝒞 0) * Complex.exp (G t (θ, A)))
    (ha0 : a 0 = 0) (htx : 0 < tx)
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
    (hmix : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p, ∀ S : Finset σ', 2 ≤ S.card → ∀ t : σ' → ℂ,
      (∀ c, ‖t c‖ ≤ tx / 2) → ‖Function.variableSetComponent (fun t ↦ G t x) S t‖ ≤ ϖ)
    (hϖ : ϖ ≤ ϖp)
    (hw1 : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p, ∀ c, DiffContOnCl ℂ (fun sκ ↦ wc c sκ x) (Metric.ball 0 R))
    (hw1M : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p, ∀ c, ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖wc c z x‖ ≤ M₁)
    {ψ : (σ' → ℝ) → ℝ}
    (hψ : ∀ x : σ' → ℝ, (∀ i, |x i| < tx / 2) → (ψ x : ℂ) = Φ fun i ↦ (x i : ℂ))
    {c₀ : ℝ} (hc₀ : (c₀ : ℂ) = iteratedDeriv d (fun sκ ↦ Complex.exp (ℓ₀ sκ)) 0)
    {cs : List σ'} (hcs : cs.Nodup) (hcsu : ∀ i, i ∈ cs)
    (hΦa : DifferentiableOn ℂ Φ (Set.univ.pi fun _ : σ' ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGa : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p, DifferentiableOn ℂ (fun t ↦ G t x)
      (Set.univ.pi fun _ : σ' ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGc : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p, ContinuousOn (fun t ↦ G t x)
      (Set.univ.pi fun _ : σ' ↦ Metric.closedBall (0 : ℂ) (tx / 2)))
    (hGm : ∀ t, Measurable fun x ↦ G t x) (hρ : 0 < ρt) (hρx : ρt < tx / 2)
    (hGb : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p, ∀ t : σ' → ℂ, (∀ c, ‖t c‖ = ρt) → ‖Complex.exp (G t x)‖ ≤ B)
    (hG0 : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p, G 0 x = 0) (hℓ₀0 : ℓ₀ 0 = 0)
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
  obtain ⟨vsf, hfin, hsupp, -, -, hhi, hrep⟩ := exists_smallFieldMeasure_representation_of_stop hL
    hL2 k N b hq hσ hσσ hw hρ0 hρ1 M₀ m εv hM₀ hm f hf hl hk hside hv h28 hC₀ hp hstop hG ha0 htx
  have := hfin
  refine rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation_of_null_compl (μ := vsf) hhi
    (fun t ht ↦ ?_) hΦ hLa hL4 hmix hϖ hw1 hw1M hsupp hψ hc₀ hcs hcsu htx hΦa hGa hGc hGm hρ hρx
    hGb hG0 hℓ₀0 hwc hℓ₀ hN hN1 hr hrR hrx hκ0 hM₁ hκ1 hs0 hjet hNκ hN2 hν hνκ hd0 hd4
  rw [hRsf]
  exact hrep t fun i ↦ (mem_ball_zero_iff.1 (Set.mem_univ_pi.1 ht i)).trans (by linarith)

end AbelianGauge
