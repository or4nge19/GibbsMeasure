/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ComplementEventForm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ComplementFourthJet

/-!
# The normalized complement is entire, and its fourth jet

QED3.tex 31a47c5, prop:interacting-complement l.19085–19089, proof l.19172–19176,
l.19205–19214, l.19248–19259: for a linear real field of the marks `a(t) = ∑_c t_c â_c`, the
normalized complement `L(t) = ν̄^{a(t)}(F_N \ 𝔊) / ν̄(F_N)` is entire; at real marks it is at
most `ϖ_L = √ϖ₀ e^{𝐃/2}` when the curvature `G` of `a(x)` has `‖G‖ ≤ 1` and `‖G‖² ≤ 𝐃`; and its
fourth jet has coefficient norm at radius `r` at most `λ_L^{N_*}`.

* `analyticOnNhd_twistAverage_transverse_mul_det`: the transverse integral of a bounded
  measurable observable of the curvature is entire in the external field.
* `analyticOnNhd_twistAverage_setIntegral_fineWeight_div_marks`: `L` is entire.
* `norm_twistAverage_setIntegral_compl_towerGood_div_le_of_real`: `|L| ≤ ϖ_L` at real marks.
* `weightedCoeffNorm_complementJet_le_pow_of_towerGood`: the fourth jet of `L`.

## References

* QED3.tex 31a47c5 l.16873–16878, l.19053–19089, l.19157–19214, l.19248–19259.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian Finset MvPolynomial
open scoped ComplexOrder

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The transverse integral of a bounded observable of the curvature is entire in the external
field** (QED3.tex 31a47c5 l.19208–19214: the complement "is entire because the finite determinant
density is entire and is bounded on compact mark sets uniformly in the real photon field and real
twist"; eq:external-averaged-source l.16873–16878 with an observable): on the rectangular torus,
for every background `τ`, every Euclidean parametrisation `f` of the transverse space and every
measurable `Φ` of the curvature with `‖Φ‖ ≤ B`, the function
`a ↦ ∫ dθ/(2π)³ ∫ Φ(d f y) e^{-‖d f y‖²/2} det 𝒟[τ e^{2πi(f y + H_θ)/r} e^{2πia/r}] dy` of the
complex external field `a` is analytic everywhere. -/
theorem analyticOnNhd_twistAverage_transverse_mul_det {n : Fin 3 → ℕ} [∀ i, NeZero (n i)]
    {r : ℝ} (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)
    (τ : CubicalCell (∀ i, ZMod (n i)) (Fin 3) 1 → Circle)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell (∀ i, ZMod (n i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1, ∑ c, u c * x.ofLp c = 0)
    {Φ : (CubicalCell (∀ i, ZMod (n i)) (Fin 3) 2 → ℝ) → ℂ} (hΦm : Measurable Φ) {B : ℝ}
    (hΦ : ∀ u, ‖Φ u‖ ≤ B) :
    AnalyticOnNhd ℂ (fun a : CubicalCell (∀ i, ZMod (n i)) (Fin 3) 1 → ℂ ↦
      ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ y,
        Φ (coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp) *
          (Real.exp (-(∑ p, coboundary (fun i : Fin 3 ↦
            (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp p ^ 2) / 2) : ℂ) *
          (chamberDiracC (cubicProjHom n) γ w ρ M (fun b ↦
            ((τ * fun b ↦ Circle.exp (2 * Real.pi / r *
              ((f y).ofLp + twistConnection n r θ) b)) b : ℂ) *
                expLinkC (2 * Real.pi / r) a b)).det) Set.univ := by
  let ν : Measure (Fin 3 → ℝ) := volume.restrict
    (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top⟩
  let U := fun q : (Fin 3 → ℝ) × F ↦ τ * fun b ↦ Circle.exp
    (2 * Real.pi / r * ((f q.2).ofLp + twistConnection n r q.1) b)
  let D := fun (a : CubicalCell (∀ i, ZMod (n i)) (Fin 3) 1 → ℂ)
    (q : (Fin 3 → ℝ) × F) ↦
      (chamberDiracC (cubicProjHom n) γ w ρ M
        (fun b ↦ (U q b : ℂ) * expLinkC (2 * Real.pi / r) a b)).det
  let g := fun q : (Fin 3 → ℝ) × F ↦
    Φ (coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f q.2).ofLp) *
    (Real.exp (-(∑ p, coboundary (fun i : Fin 3 ↦
      (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f q.2).ofLp p ^ 2) / 2) : ℂ)
  have hU : Continuous U := by
    refine continuous_const.mul (continuous_pi fun b ↦ ?_)
    apply Circle.exp.continuous.comp
    apply Continuous.const_mul
    exact ((continuous_apply b).comp ((PiLp.continuous_ofLp 2 (fun _ ↦ ℝ)).comp
      (f.continuous.comp continuous_snd))).add
      ((continuous_apply b).comp ((twistConnection n r).continuous_of_finiteDimensional.comp
        continuous_fst))
  have hm (a) : AEStronglyMeasurable (D a) (ν.prod volume) :=
    ((continuous_det_chamberDiracC_mul_expLinkC (cubicProjHom n) γ w ρ M
      (2 * Real.pi / r) a).comp hU).aestronglyMeasurable
  have hi : Integrable g (ν.prod volume) := by
    have hquarter := integrable_exp_neg_sum_coboundary_sq_div_four f hf
    have hc : Continuous fun y : F ↦ coboundary (R := ℝ)
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp :=
      ((coboundaryₗ ℝ (R := ℝ) (fun i : Fin 3 ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) 1).continuous_of_finiteDimensional).comp
          ((PiLp.continuous_ofLp 2 (fun _ ↦ ℝ)).comp f.continuous)
    have hhalf : Integrable (fun y ↦ (Real.exp (-(∑ p, coboundary
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp p ^ 2) / 2) : ℂ)) := by
      refine hquarter.mono' (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_finsetSum _ fun p _ ↦ ((continuous_apply p).comp hc).pow 2).neg.div_const
          2))).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have hS : 0 ≤ ∑ p, coboundary (fun i : Fin 3 ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp p ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    exact (hhalf.bdd_mul (hΦm.comp hc.measurable).aestronglyMeasurable
      (ae_of_all _ fun y ↦ hΦ _)).comp_snd ν
  have hd : ∀ᵐ q ∂ν.prod volume, Differentiable ℂ (fun a ↦ D a q) := ae_of_all _ fun q ↦
    differentiable_det_chamberDiracC_mul_expLinkC (cubicProjHom n) γ w ρ M
      (2 * Real.pi / r) (U q)
  have hb : ∀ R > 0, ∃ K : ℝ, ∀ᵐ q ∂ν.prod volume, ∀ a, ‖a‖ ≤ R → ‖D a q‖ ≤ K := by
    intro R hR
    exact ⟨_, ae_of_all _ fun q a ha ↦
      norm_det_chamberDiracC_mul_expLinkC_le (cubicProjHom n) γ w ρ M
        (2 * Real.pi / r) hR.le (U q)
        (fun b ↦ (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm a b).trans ha))⟩
  have ha := analyticOnNhd_integral_mul_of_locally_bounded hi hm hd hb
  have heq : (fun a : CubicalCell (∀ i, ZMod (n i)) (Fin 3) 1 → ℂ ↦
      ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ y,
        Φ (coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp) *
          (Real.exp (-(∑ p, coboundary (fun i : Fin 3 ↦
            (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp p ^ 2) / 2) : ℂ) *
          (chamberDiracC (cubicProjHom n) γ w ρ M (fun b ↦
            ((τ * fun b ↦ Circle.exp (2 * Real.pi / r *
              ((f y).ofLp + twistConnection n r θ) b)) b : ℂ) *
                expLinkC (2 * Real.pi / r) a b)).det) =
      fun a ↦ (((2 * Real.pi) ^ 3)⁻¹ : ℝ) • ∫ q, g q * D a q ∂ν.prod volume := by
    funext a
    rw [integral_smul, integral_prod]
    obtain ⟨K, hK⟩ := hb (‖a‖ + 1) (by positivity)
    exact hi.mul_bdd (hm a) (hK.mono fun q hq ↦ hq a (by linarith))
  rw [heq]
  exact ha.const_smul (c := (((2 * Real.pi) ^ 3)⁻¹ : ℝ))

variable {L : ℕ} [NeZero L]

/-- Weaker than the print, first: for a linear real field of the marks `a(t) = ∑_c t_c â_c` on a
finite mark type (the print's `â_c` are the periodized cell sources, l.17154–17159; here any
real fields), in the periodic normalisation of the fine weight.
**The normalized complement is entire** (QED3.tex 31a47c5 prop:interacting-complement
l.19085–19087, proof l.19208–19214): on the tower torus of side `N' = L^k N`, under the
hypotheses of `twistAverage_transverse_indicator_eq_mul_setIntegral_fineWeight`, for every
measurable set `S` of relabelled curvatures, `t ↦ ν̄^{a(t)}(S) / ν̄(F_N)` is analytic on all of
`ℂ^{marks}`; at `S = F_N \ 𝔊` it is `L`. -/
theorem analyticOnNhd_twistAverage_setIntegral_fineWeight_div_marks (hL : Odd L) (k N : ℕ)
    [NeZero N] {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0)
    {S : Set (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)))}
    (hS : MeasurableSet S) {σ' : Type*} [Fintype σ']
    (â : σ' → LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ) :
    AnalyticOnNhd ℂ (fun t : σ' → ℂ ↦
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in S, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ ∑ u, t u * (â u l : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))) Set.univ := by
  have hrel : Measurable fun u : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 2 → ℝ ↦
      plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 u) :=
    ((plaquetteRelabel 2 (towerSize L N k)).continuous.comp (PiLp.continuous_toLp 2 _)).measurable
  have hΦm : Measurable fun u : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 2 → ℝ ↦
      ((S.indicator 1 (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 u)) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((measurable_one.indicator hS).comp hrel)
  have hΦ : ∀ u : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 2 → ℝ,
      ‖((S.indicator 1 (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 u)) : ℝ) : ℂ)‖ ≤ 1 :=
    fun u ↦ by
      rw [Complex.norm_real]
      by_cases h : plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 u) ∈ S
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
  have hD := analyticOnNhd_twistAverage_transverse_mul_det (n := fun _ : Fin 3 ↦ towerSize L N k)
    (r := 2 * Real.pi / q) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (M₀ + m)
    (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) f hf hΦm hΦ
  have h𝒢 : 0 < ∫ y, Real.exp (-(∑ p, coboundary (R := ℝ)
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
        (f y).ofLp p ^ 2) / 2) := by
    rw [integral_exp_neg_sum_coboundary_sq_div_two_of_orthogonal
      (closure_range_single_zmod (fun _ : Fin 3 ↦ towerSize L N k)) f hf]
    exact Real.sqrt_pos.2 (div_pos (by positivity)
      (pow_pos (scalarReducedDet_pos (closure_range_single_zmod _)) _))
  have hD₀ := (det_chamberDiracC_one_pos (towerSize L N k) hσ hw hρ0 hM₀).ne'
  have h𝒢K : ((∫ y, Real.exp (-(∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦
          (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
            (f y).ofLp p ^ 2) / 2) : ℝ) : ℂ) *
        ((Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) *
          det (chamberDiracC (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 h𝒢.ne')
      (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hD₀)
  have key : ∀ t : σ' → ℂ, (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in S, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ ∑ u, t u * (â u l : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) =
      (((∫ y, Real.exp (-(∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦
          (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
            (f y).ofLp p ^ 2) / 2) : ℝ) : ℂ) *
        ((Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) *
          det (chamberDiracC (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)))⁻¹ *
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
      ((2 * Real.pi) ^ 3)⁻¹ • ∫ y,
      ((S.indicator 1 (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 (coboundary (R := ℝ)
          (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
            (f y).ofLp))) : ℝ) : ℂ) *
        (Real.exp (-(∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦
          (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
            (f y).ofLp p ^ 2) / 2) : ℂ) *
        (chamberDiracC (cubicProjHom fun _ : Fin 3 ↦ towerSize L N k)
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (M₀ + m) (fun b ↦
            ((cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * fun b ↦
              Circle.exp (2 * Real.pi / (2 * Real.pi / q) * ((f y).ofLp +
                twistConnection (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ) b)) b : ℂ) *
              expLinkC (2 * Real.pi / (2 * Real.pi / q))
                (fun b ↦ ∑ u, t u *
                  ((â u (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ)) b)).det) /
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) := fun t ↦ by
    have hA : (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
      ((2 * Real.pi) ^ 3)⁻¹ • ∫ y,
      ((S.indicator 1 (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 (coboundary (R := ℝ)
          (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
            (f y).ofLp))) : ℝ) : ℂ) *
        (Real.exp (-(∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦
          (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
            (f y).ofLp p ^ 2) / 2) : ℂ) *
        (chamberDiracC (cubicProjHom fun _ : Fin 3 ↦ towerSize L N k)
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (M₀ + m) (fun b ↦
            ((cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * fun b ↦
              Circle.exp (2 * Real.pi / (2 * Real.pi / q) * ((f y).ofLp +
                twistConnection (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ) b)) b : ℂ) *
              expLinkC (2 * Real.pi / (2 * Real.pi / q))
                (fun b ↦ ∑ u, t u *
                  ((â u (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ)) b)).det) = _ :=
      twistAverage_transverse_indicator_eq_mul_setIntegral_fineWeight hL k N hq hσ hw hρ0 M₀ m εv
        hM₀ f hf hS (fun l ↦ ∑ u, t u * (â u l : ℂ))
    rw [hA, inv_mul_cancel_left₀ h𝒢K]
  intro t _
  have hlin : AnalyticAt ℂ (fun t : σ' → ℂ ↦ fun b : CubicalCell (∀ i : Fin 3,
      ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1 ↦
        ∑ u, t u * ((â u (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ)) t :=
    AnalyticAt.pi fun b ↦ Finset.analyticAt_fun_sum _ fun u _ ↦
      ((ContinuousLinearMap.proj (R := ℂ) u).analyticAt t).mul analyticAt_const
  have hT := (hD _ (Set.mem_univ _)).comp hlin
  exact AnalyticAt.congr ((analyticAt_const (v :=
      (((∫ y, Real.exp (-(∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦
          (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
            (f y).ofLp p ^ 2) / 2) : ℝ) : ℂ) *
        ((Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) *
          det (chamberDiracC (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)))⁻¹)).mul hT).div_const
    (Filter.Eventually.of_forall fun t ↦ (key t).symm)

/-- REDUCTION, premises first: `hG1`, `hGD`, the curvature `G(x)` of the real field `a(x)` of the
marks has `‖G(x)‖ ≤ 1` and `‖G(x)‖² ≤ 𝐃` (the print's `‖G_z‖² = v_η |z|² ≤ 1/4` and `v_η ≤ 𝐃`,
l.19065, l.19158–19160, are not stated). Weaker than the print, said next: the hypotheses of
`twistAverage_setIntegral_compl_towerGood_div_eq_and_le_sqrt`.
**The normalized complement at real marks is at most `ϖ_L`** (QED3.tex 31a47c5
eq:interacting-real-complement l.19173–19176, `ϖ_L = √ϖ₀ e^{𝐃/2}` l.19057): for a linear real
field of the marks `a(t) = ∑_c t_c â_c` on a finite mark type and real marks `x`,
`‖ν̄^{a(x)}(F_N \ 𝔊) / ν̄(F_N)‖ ≤ √ϖ₀ e^{𝐃/2}`. -/
theorem norm_twistAverage_setIntegral_compl_towerGood_div_le_of_real (hL : Odd L) (hL2 : 2 ≤ L)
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
    {σ' : Type*} [Fintype σ']
    (â : σ' → LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ) {D : ℝ} (x : σ' → ℝ)
    (hG1 : ‖plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 (coboundary
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
          (fun b ↦ ∑ u, x u * â u (LatticeLink.equivCubicalCell.symm b))))‖ ≤ 1)
    (hGD : ‖plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 (coboundary
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
          (fun b ↦ ∑ u, x u * â u (LatticeLink.equivCubicalCell.symm b))))‖ ^ 2 ≤ D) :
    ‖(∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in (towerGood (Fin 3) L b k N
              (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
              (towerCurlScale L (Fin 3) k * p))ᶜ, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
              fun l ↦ ∑ u, ((x u : ℝ) : ℂ) * (â u l : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))‖ ≤
      √(18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) * Real.exp (D / 2) := by
  obtain ⟨h1, h2, h3⟩ := twistAverage_setIntegral_compl_towerGood_div_eq_and_le_sqrt hL hL2 k N b
    hq hσ hσσ hw hρ0 hρ1 M₀ m εv hM₀ f hf hl hk hside hv h28 hC₀ hp
    (fun l ↦ ∑ u, x u * â u l) (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 (coboundary
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
          (fun b ↦ ∑ u, x u * â u (LatticeLink.equivCubicalCell.symm b))))) rfl hG1
  have hcast : (fun l ↦ ∑ u, ((x u : ℝ) : ℂ) * (â u l : ℂ)) =
      fun l ↦ ((∑ u, x u * â u l : ℝ) : ℂ) := by
    funext l
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hcast, h1, Complex.norm_real, Real.norm_of_nonneg h2]
  refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _))
  linarith

/-- REDUCTION, premises first: `hG1`, `hGD` at every real point of the polydisc `|x_c| < t_2`
(the curvature of the real field of the marks has norm at most one and square at most `𝐃`);
`hM`, `|L| ≤ M_L` on that polydisc (l.19205–19207). Weaker than the print, said next: as
`norm_twistAverage_setIntegral_compl_towerGood_div_le_of_real` and
`weightedCoeffNorm_complementJet_le_pow` (`M_L` any real with `ϖ_L ≤ M_L`; its equation
`M_L = 2 + e^{𝐃/2}`, l.19058, is not used).
**The fourth jet of the normalized complement** (QED3.tex 31a47c5 prop:interacting-complement
l.19087–19089, proof l.19248–19259): for a linear real field of the marks on a finite mark type
of `N_* ≥ 1` marks, with `ϖ_L = √ϖ₀ e^{𝐃/2}` (l.19057) and `λ_L` by its equation
(l.19059–19060), the truncation of the Taylor polynomial of `L` of order `4 N_*` to exponents at
most four in every mark has coefficient norm at radius `r = t_x/4` at most `λ_L^{N_*}`; `L` is
entire (`analyticOnNhd_twistAverage_setIntegral_fineWeight_div_marks`). -/
theorem weightedCoeffNorm_complementJet_le_pow_of_towerGood (hL : Odd L) (hL2 : 2 ≤ L)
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
    (â : σ' → LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ) {D r tx t₂ ML lamL : ℝ}
    (hG1 : ∀ x : σ' → ℝ, (∀ i, |x i| < t₂) →
      ‖plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 (coboundary
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
          (fun b ↦ ∑ u, x u * â u (LatticeLink.equivCubicalCell.symm b))))‖ ≤ 1)
    (hGD : ∀ x : σ' → ℝ, (∀ i, |x i| < t₂) →
      ‖plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 (coboundary
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
          (fun b ↦ ∑ u, x u * â u (LatticeLink.equivCubicalCell.symm b))))‖ ^ 2 ≤ D)
    (hM : ∀ z : σ' → ℂ, (∀ i, ‖z i‖ < t₂) →
      ‖(∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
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
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))‖ ≤ ML)
    (hϖM : √(18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) * Real.exp (D / 2) ≤ ML)
    (hN : 1 ≤ Fintype.card σ') (hr : r = tx / 4) (ht₂ : 0 < t₂)
    (h8 : 8 * (Fintype.card σ' : ℝ) * t₂ ≤ tx)
    (hlamL : lamL = ((√(18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) *
        Real.exp (D / 2)) ^ (1 / 3 : ℝ) *
      ML ^ (2 / 3 : ℝ)) ^ (1 / Fintype.card σ' : ℝ) * 5 * (2 * Fintype.card σ' * r / t₂) ^ 4) :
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
  have hS : MeasurableSet (towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p))ᶜ :=
    (isClosed_towerGood b k N _ _).measurableSet.compl
  refine weightedCoeffNorm_complementJet_le_pow ?_ hM ?_ hϖM hN hr ht₂ h8 hlamL
  · exact (analyticOnNhd_twistAverage_setIntegral_fineWeight_div_marks hL k N hq hσ
      (fun i ↦ (hw i).le) hρ0 M₀ m εv hM₀ f hf hS â).differentiableOn.mono (Set.subset_univ _)
  · intro x hx
    exact norm_twistAverage_setIntegral_compl_towerGood_div_le_of_real hL hL2 k N b hq hσ hσσ hw
      hρ0 hρ1 M₀ m εv hM₀ f hf hl hk hside hv h28 hC₀ hp â x (hG1 x hx) (hGD x hx)

end AbelianGauge
