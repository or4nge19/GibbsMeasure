/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberExternalPartition
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ExternalPartitionTower
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallFieldRealComplement

/-!
# The event form of the bridge and the real complement in the tower's measure

QED3.tex 31a47c5, proof of prop:interacting-complement, l.19161–19176: at a real source the
normalized complement `L = ν̄^a(F_N \ 𝔊) / ν̄(F_N)` is
`e^{-‖G‖²/2} μ̄(1_{(F_N \ 𝔊) + G} e^{⟨G, F⟩})` ("the real source shift gives") and
`0 ≤ L ≤ √ϖ₀ e^{‖G‖²/2}` (eq:interacting-real-complement), `G` the relabelled curvature of the
source. The event is inserted at the external field: the Gaussian change and the seam removal
of eq:external-averaged-source (l.16873–16878) carry an observable of the curvature, and a real
source is a change of the background of the zero-sector unfolding.

* `twistAverage_transverse_indicator_eq_mul_setIntegral_fineWeight`: the transverse integral of
  an event at a complex external field is `𝒢_{N'} e^{ε^v N'³} D₀` times the tower's twist
  average of the fine weight over the event.
* `twistAverage_setIntegral_fineWeight_div_eq_configuration`: at a real source the tower ratio
  `ν̄^a(S) / ν̄(F_N)` is the zero-sector configuration ratio `Z_S(a) / Z(0)`.
* `twistAverage_setIntegral_compl_towerGood_div_eq_and_le_sqrt`: eq:interacting-real-complement
  in the tower's measure.

## References

* QED3.tex 31a47c5 l.16788–16800, l.16873–16878, l.19053–19054, l.19157–19178.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder RealInnerProductSpace

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]

/-- **The transverse integral of an event at a complex external field is the tower's twist
average over the event** (QED3.tex 31a47c5 eq:external-averaged-source l.16873–16878 with the
observable `1_S(F)` of the curvature, eq:external-Gaussian-change l.16788–16800 and the fine
weight eq:term-fine-weight l.14085–14090): on the tower torus of side `N' = L^k N`, at
`r = 2π/q`, the antiperiodic background and the mass `M₀ + m`, for the doubled spins of
Hermitian `σ`, nonnegative weights, `ρ ≥ 0`, `M₀ - ρ/2 Σw > 0`, every Euclidean parametrisation
`f` of the transverse space, every measurable set `S` of relabelled curvatures and every complex
external field `a` on the links:
`∫ dθ/(2π)³ ∫ 1_S(d f y) e^{-‖d f y‖²/2} det 𝒟[τ e^{iq(f y + H_θ)} e^{iqa}] dy` equals
`𝒢_{N'} e^{ε^v N'³} D₀ ∫ dθ/(2π)³ ∫_S w_{N'}(A(F) + H_θ + a) dγ_{N'}(F)`, in the periodic
normalisation of the fine weight (`D₀ = det 𝒟_{M₀}[1]`). -/
theorem twistAverage_transverse_indicator_eq_mul_setIntegral_fineWeight (hL : Odd L)
    (k N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (M₀ m εv : ℝ) (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0)
    {S : Set (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)))}
    (hS : MeasurableSet S) (a : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ) :
    ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ y,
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
                (fun b ↦ a (LatticeLink.equivCubicalCell.symm b)) b)).det =
      ((∫ y, Real.exp (-(∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦
          (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
            (f y).ofLp p ^ 2) / 2) : ℝ) : ℂ) *
        ((Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) *
          det (chamberDiracC (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)) *
        ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in S, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + a)
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq0
  have hN' : ((towerSize L N k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have hr : 2 * Real.pi / (2 * Real.pi / q) = q := by field_simp
  have hD₀ := (det_chamberDiracC_one_pos (towerSize L N k) hσ hw hρ0 hM₀).ne'
  have hX : Measurable (towerTransversePotential (Fin 3) L k N) :=
    (continuous_towerTransversePotential k N).measurable
  have hbg : ∀ b : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1,
      ((cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 b : Circle) : ℂ) =
        linkPhaseC q (chamberSeamField (towerSize L N k) fun _ ↦ Real.pi / q) b := by
    intro b
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
    have hχ : ∀ _ν : Fin 3, Complex.exp (Complex.I * q * ((Real.pi / q : ℝ) : ℂ)) = -1 :=
      fun _ ↦ by
        rw [show Complex.I * q * ((Real.pi / q : ℝ) : ℂ) = Real.pi * Complex.I by
          push_cast
          field_simp
          try ring]
        exact Complex.exp_pi_mul_I
    rw [cubicBackground_linkEquiv, OddCover.linkPhaseC_chamberSeamField_linkEquiv q
      (fun _ ↦ Real.pi / q) hχ x ν]
    split_ifs <;> simp
  have hlink : ∀ (A : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ)
      (θ : Fin 3 → ℝ),
      (fun b ↦ ((cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * fun b ↦
          Circle.exp (2 * Real.pi / (2 * Real.pi / q) *
            ((A ∘ LatticeLink.equivCubicalCell.symm) + twistConnection
              (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ) b)) b : ℂ) *
          expLinkC (2 * Real.pi / (2 * Real.pi / q))
            (fun b ↦ a (LatticeLink.equivCubicalCell.symm b)) b) =
        linkPhaseC q ((fun l ↦ ((A l + θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
          (a + chamberSeamField (towerSize L N k) fun _ ↦ Real.pi / q)) := by
    intro A θ
    funext b
    have htw := congrFun (circleExp_twistConnection_eq_constantLink
      (N := towerSize L N k) hq0 θ) b
    beta_reduce at htw
    have f1 : linkPhaseC q (fun l ↦ ((A l + θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) b =
        ((Circle.exp (q * A (LatticeLink.equivCubicalCell.symm b)) : Circle) : ℂ) *
          ((Circle.exp (2 * Real.pi / (2 * Real.pi / q) * twistConnection
            (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ b) : Circle) : ℂ) := by
      rw [htw]
      obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
      have hl : LatticeLink.equivCubicalCell.symm (linkEquiv (x, ν)) =
          (⟨x, ν⟩ : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) := by
        rw [Equiv.symm_apply_eq, LatticeLink.equivCubicalCell_apply]
      rw [linkPhaseC_linkEquiv, hl, constantLink_linkEquiv, Circle.coe_exp, Circle.coe_exp,
        ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      try ring
    have f2 : expLinkC (2 * Real.pi / (2 * Real.pi / q))
        (fun b ↦ a (LatticeLink.equivCubicalCell.symm b)) b = linkPhaseC q a b := by
      rw [expLinkC, linkPhaseC, hr]
    rw [linkPhaseC_add]
    simp only [Pi.mul_apply]
    rw [linkPhaseC_add_chamberSeamField, ← hbg b, f1, f2, Circle.coe_mul, Pi.add_apply,
      Function.comp_apply, mul_add, Circle.exp_add, Circle.coe_mul, hr]
    ring
  have hpt : ∀ θ : Fin 3 → ℝ, ((2 * Real.pi) ^ 3)⁻¹ • ∫ y,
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
                (fun b ↦ a (LatticeLink.equivCubicalCell.symm b)) b)).det =
      ((∫ y, Real.exp (-(∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦
          (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
            (f y).ofLp p ^ 2) / 2) : ℝ) : ℂ) *
        (((Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) *
          det (chamberDiracC (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)) *
        (((2 * Real.pi) ^ 3)⁻¹ • ∫ G in S, fineWeight (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
          ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
            θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
            (a + chamberSeamField (towerSize L N k) fun _ ↦ Real.pi / q))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))) := fun θ ↦ by
    rw [mul_smul_comm, mul_smul_comm]
    congr 1
    refine (integral_congr_ae (ae_of_all _ fun y ↦ mul_right_comm _ _ _)).trans
      ((integral_mul_exp_eq_mul_integral_stdGaussian hL k N f hf
        (fun u A ↦ ((S.indicator 1 (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 u)) :
          ℝ) : ℂ) * (chamberDiracC (cubicProjHom fun _ : Fin 3 ↦ towerSize L N k)
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (M₀ + m) (fun b ↦
            ((cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * fun b ↦
              Circle.exp (2 * Real.pi / (2 * Real.pi / q) * (A +
                twistConnection (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ) b)) b : ℂ) *
              expLinkC (2 * Real.pi / (2 * Real.pi / q))
                (fun b ↦ a (LatticeLink.equivCubicalCell.symm b)) b)).det)).trans ?_)
    congr 1
    rw [← integral_const_mul, ← integral_indicator hS]
    refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
    dsimp only
    simp only [LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_ofLp]
    by_cases hG : G ∈ S
    · simp only [Set.indicator_of_mem hG, Pi.one_apply, Complex.ofReal_one, one_mul]
      rw [hlink (towerTransversePotential (Fin 3) L k N G) θ, ← torusCast_eq_cubicProjHom]
      exact det_chamberDiracC_linkPhaseC_eq_fineWeight (towerSize L N k) _ w ρ εv q M₀ m hD₀ _
    · simp only [Set.indicator_of_notMem hG, Complex.ofReal_zero, zero_mul]
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun θ _ ↦ hpt θ,
    integral_const_mul, integral_const_mul,
    twistAverage_fineWeight_add_chamberSeamField (towerSize L N k) hq0
      (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv M₀ m
      (((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL).restrict S) hX a]
  ring

/-- Weaker than the print, first: in the periodic normalisation of the fine weight (the constant
`𝒢_{N'} e^{ε^v N'³} D₀` cancels in the ratio) and at every real source `a` on the links, not at
the field `a(t)` of the marks.
**The event form of the bridge at a real source** (QED3.tex 31a47c5 l.19161–19166, the
normalized complement in the tower's measure read in the zero-sector configuration form;
eq:external-averaged-source l.16873–16878 with the observable `1_S(F)`): on the tower torus of
side `N' = L^k N`, at `r = 2π/q`, under the hypotheses of
`twistAverage_transverse_indicator_eq_mul_setIntegral_fineWeight`, for every measurable set `S`
of relabelled curvatures and every real source `a`: `ν̄^a(S) / ν̄(F_N) = Z_S(a) / Z(0)`, with
`ν̄^a(S) = ∫ dθ/(2π)³ ∫_S w_{N'}(A(F) + H_θ + a) dγ_{N'}(F)` and `Z_S(a)` the zero-sector
configuration integral of `e^{-|F|²/2} det 𝒟[τ e^{i(c + (a, 0))}]` over `{F ∈ S}`, `Z(0)` the
same integral at `a = 0` over everything. -/
theorem twistAverage_setIntegral_fineWeight_div_eq_configuration (hL : Odd L) (k N : ℕ)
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
    (hS : MeasurableSet S) (a : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ) :
    (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in S, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ (a l : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) =
      (∫ c : Configuration (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦
          towerSize L N k) i))) (2 * Real.pi / q) 1,
        {c | fluxSector (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) 1 c = 0}.indicator
          (fun c ↦ (Real.exp (-((∑ p, fieldStrength _ (2 * Real.pi / q) 1 c p ^ 2) / 2)) : ℂ) *
            (chamberDirac (cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (M₀ + m)
              (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * linkField (c +
                ((fun b ↦ a (LatticeLink.equivCubicalCell.symm b), (0 : cocycles ℤ
                  (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦
                    towerSize L N k) i))) (1 + 1))) : Configuration _ (2 * Real.pi / q) 1)))).det *
            (({F' : CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3)
                2 → ℝ | plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F') ∈ S}.indicator 1
                  (fieldStrength _ (2 * Real.pi / q) 1 c) : ℝ) : ℂ)) c) /
      (∫ c : Configuration (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦
          towerSize L N k) i))) (2 * Real.pi / q) 1,
        {c | fluxSector (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) 1 c = 0}.indicator
          (fun c ↦ (Real.exp (-((∑ p, fieldStrength _ (2 * Real.pi / q) 1 c p ^ 2) / 2)) : ℂ) *
            (chamberDirac (cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (M₀ + m)
              (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * linkField c)).det) c) := by
  have hr : 0 < 2 * Real.pi / q := div_pos Real.two_pi_pos hq
  have hrel : Measurable fun u : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 2 → ℝ ↦
      plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 u) :=
    ((plaquetteRelabel 2 (towerSize L N k)).continuous.comp (PiLp.continuous_toLp 2 _)).measurable
  have hΦm : Measurable fun u : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 2 → ℝ ↦
      ((S.indicator 1 (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 u)) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((measurable_one.indicator hS).comp hrel)
  have hΦ : ∀ u : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 2 → ℝ,
      ‖((S.indicator 1 (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 u)) : ℝ) : ℂ)‖ ≤
        1 * Real.exp (1 * √(∑ p, u p ^ 2)) := fun u ↦ by
    rw [one_mul, one_mul, Complex.norm_real]
    refine le_trans ?_ (Real.one_le_exp (Real.sqrt_nonneg _))
    by_cases h : plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 u) ∈ S
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  have hH := integral_indicator_fluxSector_det_eq_harmonicAverage
    (fun _ : Fin 3 ↦ towerSize L N k) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (M₀ + m)
    (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * fun b ↦
          Circle.exp (2 * Real.pi / (2 * Real.pi / q) * a (LatticeLink.equivCubicalCell.symm b)))
    hr hΦm hΦ f hf
  have hWx : ∀ x : CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3)
      1 → ℝ, chamberDetWeight (fun _ : Fin 3 ↦ towerSize L N k)
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (M₀ + m)
        (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * fun b ↦
          Circle.exp (2 * Real.pi / (2 * Real.pi / q) * a (LatticeLink.equivCubicalCell.symm b)))
        (2 * Real.pi / q) (fun b ↦ ((x b : ℝ) : AddCircle (2 * Real.pi / q))) =
      (chamberDiracC (cubicProjHom fun _ : Fin 3 ↦ towerSize L N k)
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (M₀ + m) (fun b ↦
          ((cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * fun b ↦
            Circle.exp (2 * Real.pi / (2 * Real.pi / q) * x b)) b : ℂ) *
          expLinkC (2 * Real.pi / (2 * Real.pi / q))
            (fun b ↦ ((a (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ)) b)).det := by
    intro x
    rw [chamberDiracC_mul_expLinkC_ofReal]
    simp only [chamberDetWeight, AddCircle.toCircle_apply_mk]
    congr 2
    funext b
    simp only [Pi.mul_apply]
    ac_rfl
  simp only [hWx] at hH
  have hlf : ∀ c : Configuration (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦
          towerSize L N k) i))) (2 * Real.pi / q) 1,
      cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * linkField (c +
        ((fun b ↦ a (LatticeLink.equivCubicalCell.symm b), (0 : cocycles ℤ
          (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦
            towerSize L N k) i))) (1 + 1))) : Configuration _ (2 * Real.pi / q) 1)) =
        (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * fun b ↦
          Circle.exp (2 * Real.pi / (2 * Real.pi / q) * a (LatticeLink.equivCubicalCell.symm b))) *
          linkField c := by
    intro c
    rw [linkField_add, linkField_mk]
    funext b
    simp only [Pi.mul_apply]
    ac_rfl
  have hW : ∀ c : Configuration (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦
          towerSize L N k) i))) (2 * Real.pi / q) 1,
      chamberDetWeight (fun _ : Fin 3 ↦ towerSize L N k) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
        w ρ (M₀ + m) (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * fun b ↦
          Circle.exp (2 * Real.pi / (2 * Real.pi / q) * a (LatticeLink.equivCubicalCell.symm b)))
        (2 * Real.pi / q) (phase _ (2 * Real.pi / q) 1 c) =
      (chamberDirac (cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (M₀ + m)
        ((cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * fun b ↦
          Circle.exp (2 * Real.pi / (2 * Real.pi / q) * a (LatticeLink.equivCubicalCell.symm b))) *
          linkField c)).det := fun _ ↦ rfl
  have hconf : (∫ c : Configuration (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦
          towerSize L N k) i))) (2 * Real.pi / q) 1,
        {c | fluxSector (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) 1 c = 0}.indicator
          (fun c ↦ (Real.exp (-((∑ p, fieldStrength _ (2 * Real.pi / q) 1 c p ^ 2) / 2)) : ℂ) *
            (chamberDirac (cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (M₀ + m)
              (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * linkField (c +
                ((fun b ↦ a (LatticeLink.equivCubicalCell.symm b), (0 : cocycles ℤ
                  (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦
                    towerSize L N k) i))) (1 + 1))) : Configuration _ (2 * Real.pi / q) 1)))).det *
            (({F' : CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3)
                2 → ℝ | plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F') ∈ S}.indicator 1
                  (fieldStrength _ (2 * Real.pi / q) 1 c) : ℝ) : ℂ)) c) =
      ∫ c, {c | fluxSector (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) 1 c = 0}.indicator
        (fun c ↦ ((S.indicator 1 (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
          (fieldStrength _ (2 * Real.pi / q) 1 c))) : ℝ) : ℂ) *
          (Real.exp (-(∑ p, fieldStrength _ (2 * Real.pi / q) 1 c p ^ 2) / 2) : ℂ) *
          chamberDetWeight (fun _ : Fin 3 ↦ towerSize L N k) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
            w ρ (M₀ + m) (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * fun b ↦
          Circle.exp (2 * Real.pi / (2 * Real.pi / q) * a (LatticeLink.equivCubicalCell.symm b)))
            (2 * Real.pi / q) (phase _ (2 * Real.pi / q) 1 c)) c := by
    refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
    by_cases hc : c ∈ {c | fluxSector (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) 1 c = 0}
    · rw [Set.indicator_of_mem hc, Set.indicator_of_mem hc]
      dsimp only
      rw [hlf c, hW c, neg_div]
      by_cases hF : plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
          (fieldStrength _ (2 * Real.pi / q) 1 c)) ∈ S
      · rw [Set.indicator_of_mem hF, Set.indicator_of_mem (show fieldStrength _
          (2 * Real.pi / q) 1 c ∈
            {F' | plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F') ∈ S} from hF)]
        simp only [Pi.one_apply, Complex.ofReal_one]
        ring
      · rw [Set.indicator_of_notMem hF, Set.indicator_of_notMem (show fieldStrength _
          (2 * Real.pi / q) 1 c ∉
            {F' | plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F') ∈ S} from hF)]
        simp only [Complex.ofReal_zero, mul_zero, zero_mul]
    · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hc]
  have hA := twistAverage_transverse_indicator_eq_mul_setIntegral_fineWeight hL k N hq hσ hw hρ0
    M₀ m εv hM₀ f hf hS (fun l ↦ (a l : ℂ))
  have hZ0 := integral_indicator_fluxSector_det_chamberDiracC_external_eq_harmonicAverage
    (n := fun _ : Fin 3 ↦ towerSize L N k) (r := 2 * Real.pi / q)
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (M₀ + m)
    (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) f hr hf 0
  simp only [expLinkC, Pi.zero_apply, mul_zero, Complex.exp_zero, mul_one, chamberDiracC_coe]
    at hZ0
  have hP0 : chamberExternalPartition (r := 2 * Real.pi / q) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
        w ρ (M₀ + m) (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) f 0 =
      ((∫ y, Real.exp (-(∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦
          (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
            (f y).ofLp p ^ 2) / 2) : ℝ) : ℂ) *
        ((Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) *
          det (chamberDiracC (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)) *
        ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
    have h := chamberExternalPartition_eq_mul_twistAverage_fineWeight hL k N hq hσ hw hρ0 M₀ m εv
      hM₀ f hf 0
    simp only [add_zero] at h
    exact h
  have hJ : (((2 * Real.pi / q) ^ (Fintype.card (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦
      towerSize L N k) i)) + 2) * √(scalarReducedDet (fun i : Fin 3 ↦
        (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)))) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (pow_pos hr _) (Real.sqrt_pos.mpr
      (scalarReducedDet_pos (closure_range_single_zmod (fun _ : Fin 3 ↦ towerSize L N k))))).ne'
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
  rw [hconf, hH, hA, hZ0, hP0, Complex.real_smul, Complex.real_smul]
  exact ((mul_div_mul_left _ _ hJ).trans (mul_div_mul_left _ _ h𝒢K)).symm

/-- Weaker than the print, first: at every real source `a` on the links whose relabelled
curvature `G` has `‖G‖ ≤ 1`; the print's `G_z = ∑_c z_c d â_c` of the marks and
`‖G_z‖² = v_η |z|²` (l.19158–19160) are not stated, nor the last inequality `≤ ϖ_L` of the
display; the hypotheses of `realComplement_div_eq_and_le_sqrt` (weaker than the print as there)
at the mass `M₀ + m` and `r = 2π/q`.
**eq:interacting-real-complement in the tower's measure** (QED3.tex 31a47c5 l.19161–19176): on
the tower torus of side `N' = L^k N`, the normalized complement
`L = ν̄^a(F_N \ 𝔊) / ν̄(F_N)` (the tower's twist averages of the fine weight at the external field
`a` over the complement of the small-field event `𝔊`, and at zero field over everything) is
`e^{-‖G‖²/2} μ̄(1_{F - G ∉ 𝔊} e^{⟨G, F⟩})`, and this real number lies in
`[0, √ϖ₀ e^{‖G‖²/2}]`, `ϖ₀ = 18 ℓ_*³ e^{-p_{0*}/2} + 6 ℓ_*³ e^{-(p_*-1)²/(2C₀²)}`
(l.19053–19054), `ℓ_* = N`. -/
theorem twistAverage_setIntegral_compl_towerGood_div_eq_and_le_sqrt (hL : Odd L) (hL2 : 2 ≤ L)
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
    (a : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ)
    (G : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)))
    (hGa : plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 (coboundary
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
        (fun b ↦ a (LatticeLink.equivCubicalCell.symm b)))) = G)
    (hG : ‖G‖ ≤ 1) :
    (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ F in (towerGood (Fin 3) L b k N
              (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
              (towerCurlScale L (Fin 3) k * p))ᶜ, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N F l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ (a l : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ F, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N F l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) =
      ((Real.exp (-‖G‖ ^ 2 / 2) * ∫ F, {F | F - G ∉ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)}.indicator 1 F * Real.exp ⟪G, F⟫
        ∂(((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m)
          (2 * Real.pi / q)).map
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
            (2 * Real.pi / q) 1)).map fun F ↦
              plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F)) : ℝ) : ℂ) ∧
      0 ≤ Real.exp (-‖G‖ ^ 2 / 2) * ∫ F, {F | F - G ∉ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)}.indicator 1 F * Real.exp ⟪G, F⟫
        ∂(((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m)
          (2 * Real.pi / q)).map
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
            (2 * Real.pi / q) 1)).map fun F ↦
              plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F)) ∧
      Real.exp (-‖G‖ ^ 2 / 2) * ∫ F, {F | F - G ∉ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)}.indicator 1 F * Real.exp ⟪G, F⟫
        ∂(((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m)
          (2 * Real.pi / q)).map
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
            (2 * Real.pi / q) 1)).map fun F ↦
              plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F)) ≤
        √(18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) * Real.exp (‖G‖ ^ 2 / 2) := by
  have hr : 0 < 2 * Real.pi / q := div_pos Real.two_pi_pos hq
  have hS : MeasurableSet (towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p))ᶜ :=
    (isClosed_towerGood b k N _ _).measurableSet.compl
  obtain ⟨h1, h2, h3⟩ := realComplement_div_eq_and_le_sqrt hL hL2 k N b hσ hσσ hw hρ1 (M₀ + m) hr
    hl hk hside hv h28 hC₀ hp (fun b ↦ a (LatticeLink.equivCubicalCell.symm b)) G hGa hG
  exact ⟨(twistAverage_setIntegral_fineWeight_div_eq_configuration hL k N hq hσ
    (fun i ↦ (hw i).le) hρ0 M₀ m εv hM₀ f hf hS a).trans h1, h2, h3⟩

end AbelianGauge
