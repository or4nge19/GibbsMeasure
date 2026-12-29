/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ComplementEntire

/-!
# The split of the generating function and the bound `|L| ≤ M_L`

QED3.tex 31a47c5, proof of prop:interacting-complement, l.19205–19207: "since `L` is the
difference between the full generating function and the small-field integral, `|L| ≤ M_L` on
that polydisc", `M_L = 2 + e^{𝐃/2}` (l.19058); with it, the fourth jet of `L` with the constants
`ϖ_L`, `M_L`, `λ_L` of eq:interacting-complement-constants (l.19053–19060).

* `twistAverage_setIntegral_add_compl_fineWeight`: the twist average of the fine weight over an
  event and over its complement add to the twist average over everything.
* `norm_twistAverage_setIntegral_compl_div_le_two_add_exp`: `|L| ≤ 2 + e^{𝐃/2}`.
* `weightedCoeffNorm_complementJet_le_pow_of_towerGood_constants`: the fourth jet of `L` with the
  printed constants.

## References

* QED3.tex 31a47c5 l.19053–19089, l.19180–19207, l.19248–19259.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian Finset MvPolynomial
open scoped ComplexOrder

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The twist average splits over an event and its complement** (QED3.tex 31a47c5
l.19205–19207: `L` is the difference between the full generating function and the small-field
integral): on `(ℤ/T)³`, for every finite measure `ν`, every measurable real field `X`, every
measurable set `S` and every complex external field `a`,
`∫ dθ/(2π)³ ∫_S w_T(X + H_θ + a) dν + ∫ dθ/(2π)³ ∫_{Sᶜ} w_T(X + H_θ + a) dν =
∫ dθ/(2π)³ ∫ w_T(X + H_θ + a) dν`, `H_θ = θ/(qT)`. -/
theorem twistAverage_setIntegral_add_compl_fineWeight (T : ℕ) [NeZero T] (q : ℝ)
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ εv M m : ℝ) {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] {X : E → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ}
    (hX : Measurable X) {S : Set E} (hS : MeasurableSet S)
    (a : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ •
        ∫ x in S, fineWeight (ZMod.torusCast T) γ w ρ εv q M m
          ((fun l ↦ ((X x l + θ l.dir / (q * T) : ℝ) : ℂ)) + a) ∂ν) +
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ •
        ∫ x in Sᶜ, fineWeight (ZMod.torusCast T) γ w ρ εv q M m
          ((fun l ↦ ((X x l + θ l.dir / (q * T) : ℝ) : ℂ)) + a) ∂ν) =
      ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ •
        ∫ x, fineWeight (ZMod.torusCast T) γ w ρ εv q M m
          ((fun l ↦ ((X x l + θ l.dir / (q * T) : ℝ) : ℂ)) + a) ∂ν := by
  obtain ⟨C, hC⟩ := exists_norm_fineWeight_le (ZMod.torusCast T) γ w ρ εv q M m a
  have hmeas : ∀ θ : Fin 3 → ℝ, Measurable fun x ↦ fineWeight (ZMod.torusCast T) γ w ρ εv q M m
      ((fun l ↦ ((X x l + θ l.dir / (q * T) : ℝ) : ℂ)) + a) := fun θ ↦ by
    refine (continuous_fineWeight (ZMod.torusCast T) γ w ρ εv q M m).measurable.comp ?_
    refine Measurable.add_const (Measurable.of_eval fun l ↦ ?_) a
    exact Complex.measurable_ofReal.comp ((hX.eval (a := l)).add_const _)
  have hcont : ∀ (μ : Measure E) [IsFiniteMeasure μ], Continuous fun θ : Fin 3 → ℝ ↦
      ((2 * Real.pi) ^ 3)⁻¹ • ∫ x, fineWeight (ZMod.torusCast T) γ w ρ εv q M m
        ((fun l ↦ ((X x l + θ l.dir / (q * T) : ℝ) : ℂ)) + a) ∂μ := by
    intro μ _
    refine (continuous_const_smul ((2 * Real.pi) ^ 3)⁻¹).comp ?_
    refine continuous_of_dominated (bound := fun _ ↦ C) (fun θ ↦ (hmeas θ).aestronglyMeasurable)
      (fun θ ↦ Filter.Eventually.of_forall fun x ↦ hC fun l ↦ X x l + θ l.dir / (q * T))
      (integrable_const C) ?_
    refine Filter.Eventually.of_forall fun x ↦
      (continuous_fineWeight (ZMod.torusCast T) γ w ρ εv q M m).comp ?_
    refine Continuous.add (continuous_pi fun l ↦ ?_) continuous_const
    exact Complex.continuous_ofReal.comp
      (continuous_const.add ((continuous_apply _).div_const _))
  have hK : IsCompact (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  rw [← integral_add ((hcont (ν.restrict S)).continuousOn.integrableOn_compact (μ := volume) hK)
    ((hcont (ν.restrict Sᶜ)).continuousOn.integrableOn_compact (μ := volume) hK)]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [← smul_add, integral_add_compl hS ((integrable_const C).mono' (hmeas θ).aestronglyMeasurable
    (ae_of_all _ fun x ↦ hC fun l ↦ X x l + θ l.dir / (q * T)))]

variable {L : ℕ} [NeZero L]

/-- REDUCTION, premises first: `hR`, the small-field part has modulus at most two
(l.19191–19204: `|e^{𝒢}| ≤ 2` and the mass is at most one); `hIm`, `|d Im a|² ≤ 𝐃` (on
`|t|_∞ ≤ t_2` the print's `(v_η/e²) ∑_c (Im t_c)² ≤ 𝐃`, l.19180–19190, is not stated here).
Weaker than the print, said next: at every complex external field `a` on the tower torus and
every measurable event `S`; the hypotheses of `norm_twistAverage_fineWeight_div_le_exp`.
**The normalized complement is at most `M_L`** (QED3.tex 31a47c5 l.19205–19207,
`M_L = 2 + e^{𝐃/2}` l.19058): `‖ν̄^a(F_N \ S) / ν̄(F_N)‖ ≤ 2 + e^{𝐃/2}`, since
`ν̄^a(F_N \ S) = ν̄^a(F_N) - ν̄^a(S)` and `‖ν̄^a(F_N) / ν̄(F_N)‖ ≤ e^{|d Im a|²/2}`. -/
theorem norm_twistAverage_setIntegral_compl_div_le_two_add_exp (hL : Odd L) (k N : ℕ) [NeZero N]
    {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : |ρ| < 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i) {l : List (Fin 3)} (hl : l.Nodup)
    (hk : 2 + 1 < 2 + l.length) (hside : ∀ μ ∈ l, 2 ≤ towerSize L N k)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0)
    {S : Set (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)))}
    (hS : MeasurableSet S) (a : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ)
    {D : ℝ}
    (hR : ‖(∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in S, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + a)
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))‖ ≤ 2)
    (hIm : ∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦
        (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
          (fun b ↦ (a (LatticeLink.equivCubicalCell.symm b)).im) p ^ 2 ≤ D) :
    ‖(∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in Sᶜ, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + a)
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))‖ ≤ 2 + Real.exp (D / 2) := by
  have hX : Measurable (towerTransversePotential (Fin 3) L k N) :=
    (continuous_towerTransversePotential k N).measurable
  have hsplit := twistAverage_setIntegral_add_compl_fineWeight (towerSize L N k) q
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv M₀ m
    ((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
      (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) hX hS a
  have hΦ := norm_twistAverage_fineWeight_div_le_exp hL k N hq hσ hσσ hw hρ0 hρ1 M₀ m εv hM₀ hl hk
    hside f hf a
  rw [eq_sub_of_add_eq' hsplit, sub_div]
  exact (norm_sub_le _ _).trans ((add_comm _ _).le.trans
    (add_le_add hR (hΦ.trans (Real.exp_le_exp.2 (by linarith)))))

/-- REDUCTION, premises first: `hG1`, `hGD` at every real point of the polydisc `|x_c| < t_2`
(the curvature of the real field of the marks has norm at most one and square at most `𝐃`);
`hR`, the small-field part of the marks has modulus at most two on that polydisc
(l.19191–19204); `hIm`, `|d Im a(z)|² ≤ 𝐃` there (l.19180–19190). Weaker than the print, said
next: as `weightedCoeffNorm_complementJet_le_pow_of_towerGood` and
`norm_twistAverage_setIntegral_compl_div_le_two_add_exp`; `ϖ₀ ≤ 1/4` is the third condition of
eq:interacting-jet-conditions (l.19076).
**The fourth jet of the normalized complement with the printed constants** (QED3.tex 31a47c5
prop:interacting-complement l.19087–19089, proof l.19248–19259, eq:interacting-complement-constants
l.19053–19060): for a linear real field of the marks on a finite mark type of `N_* ≥ 1` marks,
with `ϖ_L = √ϖ₀ e^{𝐃/2}`, `M_L = 2 + e^{𝐃/2}` and `λ_L` by their equations, the truncation of the
Taylor polynomial of `L` of order `4 N_*` to exponents at most four in every mark has
coefficient norm at radius `r = t_x/4` at most `λ_L^{N_*}`. -/
theorem weightedCoeffNorm_complementJet_le_pow_of_towerGood_constants (hL : Odd L) (hL2 : 2 ≤ L)
    (k N : ℕ) [NeZero N] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) {q : ℝ} (hq : 0 < q)
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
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
    {σ' : Type*} [Fintype σ'] [DecidableEq σ']
    (â : σ' → LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ) {D r tx t₂ lamL : ℝ}
    (hG1 : ∀ x : σ' → ℝ, (∀ i, |x i| < t₂) →
      ‖plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 (coboundary
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
          (fun b ↦ ∑ u, x u * â u (LatticeLink.equivCubicalCell.symm b))))‖ ≤ 1)
    (hGD : ∀ x : σ' → ℝ, (∀ i, |x i| < t₂) →
      ‖plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 (coboundary
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
          (fun b ↦ ∑ u, x u * â u (LatticeLink.equivCubicalCell.symm b))))‖ ^ 2 ≤ D)
    (hR : ∀ z : σ' → ℂ, (∀ i, ‖z i‖ < t₂) →
      ‖(∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in towerGood (Fin 3) L b k N
              (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
              (towerCurlScale L (Fin 3) k * p), fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ ∑ u, z u * (â u l : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))‖ ≤ 2)
    (hIm : ∀ z : σ' → ℂ, (∀ i, ‖z i‖ < t₂) →
      ∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦
        (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
          (fun b ↦ (∑ u, z u * (â u (LatticeLink.equivCubicalCell.symm b) : ℂ)).im) p ^ 2 ≤ D)
    (hϖ₀ : 18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2)) ≤ 1 / 4)
    (hN : 1 ≤ Fintype.card σ') (hr : r = tx / 4) (ht₂ : 0 < t₂)
    (h8 : 8 * (Fintype.card σ' : ℝ) * t₂ ≤ tx)
    (hlamL : lamL = ((√(18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) *
        Real.exp (D / 2)) ^ (1 / 3 : ℝ) * (2 + Real.exp (D / 2)) ^ (2 / 3 : ℝ)) ^
          (1 / Fintype.card σ' : ℝ) * 5 * (2 * Fintype.card σ' * r / t₂) ^ 4) :
    weightedCoeffNorm r (∑ β ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : σ' ↦ 4),
      monomial β ((∑ n ∈ range (4 * Fintype.card σ' + 1), ∑ vv : Fin n → σ',
        C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n (fun z : σ' → ℂ ↦
          (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in (towerGood (Fin 3) L b k N
              (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
              (towerCurlScale L (Fin 3) k * p))ᶜ, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ ∑ u, z u * (â u l : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))) 0
          (fun l ↦ Pi.single (vv l) 1)) * ∏ l, X (vv l)).coeff β)) ≤ lamL ^ Fintype.card σ' := by
  have hSg : MeasurableSet (towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)) :=
    (isClosed_towerGood b k N _ _).measurableSet
  have h1 : √(18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith)).trans Real.sqrt_one.le
  refine weightedCoeffNorm_complementJet_le_pow_of_towerGood hL hL2 k N b hq hσ hσσ hw hρ0 hρ1 M₀
    m εv hM₀ f hf hl hk hside hv h28 hC₀ hp â hG1 hGD (fun z hz ↦ ?_) ?_ hN hr ht₂ h8 hlamL
  · exact norm_twistAverage_setIntegral_compl_div_le_two_add_exp hL k N hq hσ hσσ hw hρ0 hρ1 M₀ m
      εv hM₀ hl hk hside f hf hSg (fun l ↦ ∑ u, z u * (â u l : ℂ)) (hR z hz) (hIm z hz)
  · exact (mul_le_of_le_one_left (Real.exp_pos _).le h1).trans (by linarith)

end AbelianGauge
