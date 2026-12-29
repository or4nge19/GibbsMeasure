/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallFieldSeam
public import GibbsMeasure.Model.AbelianGauge.ChamberExternalModulus
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverSeamPullback
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelZeroMatch
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepFirstVertex

/-!
# The external partition function as the tower's twist average

QED3.tex 31a47c5: the normalized generating function of the marks is
`Φ̊(t) = Z^x(a(t)) / Z^x(0)` (eq:external-reference-partition, l.17017–17024), with
`Z^x_n(a) = ∫ dθ/(2π)³ ∫_{V_t} e^{-‖dA‖²/2} det_n(D_{A+H_θ+a} + μ) dσ(A)`
(eq:external-averaged-source, l.16873–16878), while prop:interacting-complement reads the full
generating function in the tower's measure, `ν̄^{a(t)}(F_N) / ν̄(F_N)` (l.19205–19206). On the tower
torus the two agree at EVERY complex external field `a`: the Gaussian change
eq:external-Gaussian-change (l.16788–16800) moves the transverse integral to `γ_{N'}`, the
antiperiodic background is the seam phase `e^{iqA_χ}` (`α_χ = π/q`, l.948–949), the chamber
determinant is `e^{ε^v N'³} D₀` times the fine weight, and the twist average does not see `A_χ`.

* `chamberExternalPartition_eq_mul_twistAverage_fineWeight`:
  `Z^x_{N'}(a) = 𝒢_{N'} e^{ε^v N'³} D₀ ν̄^a(F_N)`.
* `chamberExternalPartition_div_eq_twistAverage_fineWeight_div`:
  `Z^x_{N'}(a) / Z^x_{N'}(0) = ν̄^a(F_N) / ν̄(F_N)`.
* `norm_twistAverage_fineWeight_div_le_exp`: `‖ν̄^a(F_N) / ν̄(F_N)‖ ≤ exp(|d Im a|²/2)`, the
  modulus bound of l.19180–19185 in the tower's measure.

## References

* QED3.tex 31a47c5 l.948–949, l.16788–16800, l.16873–16878, l.17017–17024, l.19180–19185,
  l.19205–19206.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]

/-- **The external partition function at a complex external field is the tower's twist average
of the fine weight** (QED3.tex 31a47c5 eq:external-averaged-source l.16873–16878 at `Φ = 1`, with
eq:external-Gaussian-change l.16788–16800 and the fine weight eq:term-fine-weight
l.14085–14090): on the tower torus of side `N' = L^k N`, at `r = 2π/q`, the antiperiodic
background `cubicBackground 1` (l.948–949) and the mass `M₀ + m`, for the doubled spins of
Hermitian `σ`, nonnegative weights, `ρ ≥ 0`, `M₀ - ρ/2 Σw > 0`, every real `m` and `ε^v`, every
Euclidean parametrisation `f` of the transverse space and EVERY complex external field `a` on the
links: `Z^x_{N'}(a) = 𝒢_{N'} e^{ε^v N'³} D₀ ν̄^a(F_N)`, with
`ν̄^a(F_N) = ∫ dθ/(2π)³ ∫ w_{N'}(A(F) + H_θ + a) dγ_{N'}(F)` the tower's twist average at the
external field `a` (the periodic normalisation of `fineWeight`, `D₀ = det 𝒟_{M₀}[1]`) and
`𝒢_{N'} = ∫ e^{-‖d f y‖²/2} dy`. The background is the seam phase `e^{iqA_χ}`, `α_χ = π/q`, and the
twist average does not see `A_χ` (`twistAverage_fineWeight_add_chamberSeamField`). -/
theorem chamberExternalPartition_eq_mul_twistAverage_fineWeight (hL : Odd L) (k N : ℕ)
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
    (a : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ) :
    chamberExternalPartition (r := 2 * Real.pi / q) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
        w ρ (M₀ + m) (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) f
        (fun b ↦ a (LatticeLink.equivCubicalCell.symm b)) =
      ((∫ y, Real.exp (-(∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦
          (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
            (f y).ofLp p ^ 2) / 2) : ℝ) : ℂ) *
        ((Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) *
          det (chamberDiracC (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)) *
        ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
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
  have hpt : ∀ θ : Fin 3 → ℝ, ((2 * Real.pi) ^ 3)⁻¹ • ∫ y, (Real.exp (-(∑ p, coboundary (R := ℝ)
          (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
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
        (((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
          ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
            θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
            (a + chamberSeamField (towerSize L N k) fun _ ↦ Real.pi / q))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))) := fun θ ↦ by
    rw [mul_smul_comm, mul_smul_comm]
    congr 1
    refine (integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)).trans
      ((integral_mul_exp_eq_mul_integral_stdGaussian hL k N f hf
        (fun _ A ↦ (chamberDiracC (cubicProjHom fun _ : Fin 3 ↦ towerSize L N k)
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (M₀ + m) (fun b ↦
            ((cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * fun b ↦
              Circle.exp (2 * Real.pi / (2 * Real.pi / q) * (A +
                twistConnection (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ) b)) b : ℂ) *
              expLinkC (2 * Real.pi / (2 * Real.pi / q))
                (fun b ↦ a (LatticeLink.equivCubicalCell.symm b)) b)).det)).trans ?_)
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
    dsimp only
    rw [hlink (towerTransversePotential (Fin 3) L k N G) θ, ← torusCast_eq_cubicProjHom]
    exact det_chamberDiracC_linkPhaseC_eq_fineWeight (towerSize L N k) _ w ρ εv q M₀ m hD₀ _
  unfold chamberExternalPartition
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun θ _ ↦ hpt θ,
    integral_const_mul, integral_const_mul,
    twistAverage_fineWeight_add_chamberSeamField (towerSize L N k) hq0
      (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv M₀ m
      ((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) hX a]
  ring

/-- **`Φ̊ = Z^x(a) / Z^x(0)` is the ratio of the tower's twist averages** (QED3.tex 31a47c5
eq:external-reference-partition l.17017–17024, `Φ̊(t) = Z^x(a(t)) / Z^x(0)`; the full generating
function of prop:interacting-complement, l.19205–19206). Weaker than the print, first: at every
complex external field `a` on the tower torus (the print's `a = a(t)` of the marks is not formed
here). Under the hypotheses of `chamberExternalPartition_eq_mul_twistAverage_fineWeight`:
`Z^x_{N'}(a) / Z^x_{N'}(0) = ν̄^a(F_N) / ν̄(F_N)`; the constant `𝒢_{N'} e^{ε^v N'³} D₀ ≠ 0`
cancels (`𝒢_{N'} > 0` by the transverse Gaussian integral, `D₀ > 0`). -/
theorem chamberExternalPartition_div_eq_twistAverage_fineWeight_div (hL : Odd L) (k N : ℕ)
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
    (a : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ) :
    chamberExternalPartition (r := 2 * Real.pi / q) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
        w ρ (M₀ + m) (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) f
        (fun b ↦ a (LatticeLink.equivCubicalCell.symm b)) /
      chamberExternalPartition (r := 2 * Real.pi / q) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
          w ρ (M₀ + m) (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) f
          0 =
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
            ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
              ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + a)
            ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
              (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
            ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
              ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)))
            ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
              (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) := by
  have h𝒢 : 0 < ∫ y, Real.exp (-(∑ p, coboundary (R := ℝ)
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
        (f y).ofLp p ^ 2) / 2) := by
    rw [integral_exp_neg_sum_coboundary_sq_div_two_of_orthogonal
      (closure_range_single_zmod (fun _ : Fin 3 ↦ towerSize L N k)) f hf]
    exact Real.sqrt_pos.2 (div_pos (by positivity)
      (pow_pos (scalarReducedDet_pos (closure_range_single_zmod _)) _))
  have hD₀ := (det_chamberDiracC_one_pos (towerSize L N k) hσ hw hρ0 hM₀).ne'
  have h1 := chamberExternalPartition_eq_mul_twistAverage_fineWeight hL k N hq hσ hw hρ0 M₀ m εv
    hM₀ f hf a
  have h0 : chamberExternalPartition (r := 2 * Real.pi / q) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
          w ρ (M₀ + m) (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) f
          0 =
      ((∫ y, Real.exp (-(∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦
            (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
              (f y).ofLp p ^ 2) / 2) : ℝ) : ℂ) *
          ((Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) *
            det (chamberDiracC (ZMod.torusCast (towerSize L N k))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)) *
          ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
            ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
              ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + 0)
            ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
              (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) :=
    chamberExternalPartition_eq_mul_twistAverage_fineWeight hL k N hq hσ hw hρ0 M₀ m εv hM₀ f hf 0
  simp only [add_zero] at h0
  rw [h1, h0]
  exact mul_div_mul_left _ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 h𝒢.ne')
    (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hD₀))

/-- **The modulus of the normalized generating function in the tower's measure** (QED3.tex
31a47c5 l.19180–19185: `|Φ̊(t)| ≤ exp(v_η/(2e²) ∑_c (Im t_c)²)` from the source shift). Weaker
than the print, first: at every complex external field `a` on the tower torus, not at `a = a(t)`
(the identity `|d Im a(t)|² = v_η e^{-2} ∑_c (Im t_c)²` of l.19158–19160 is not stated); under the
hypotheses of `norm_chamberExternalPartition_div_le_exp` (the Clifford relations, `|ρ| < 1`, a
list of two directions of side at least two) and of
`chamberExternalPartition_eq_mul_twistAverage_fineWeight` with positive weights:
`‖ν̄^a(F_N) / ν̄(F_N)‖ ≤ exp(|d Im a|²/2)`, `ν̄^a` the tower's twist average at the external field
`a` (`chamberExternalPartition_div_eq_twistAverage_fineWeight_div`). -/
theorem norm_twistAverage_fineWeight_div_le_exp (hL : Odd L) (k N : ℕ) [NeZero N]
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
    (a : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ) :
    ‖(∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + a)
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))‖ ≤
      Real.exp ((∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦
        (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
          (fun b ↦ (a (LatticeLink.equivCubicalCell.symm b)).im) p ^ 2) / 2) := by
  rw [← chamberExternalPartition_div_eq_twistAverage_fineWeight_div hL k N hq hσ
    (fun i ↦ (hw i).le) hρ0 M₀ m εv hM₀ f hf a]
  exact norm_chamberExternalPartition_div_le_exp (m := towerSize L N k) hσ hσσ
    (fun i ↦ (hw i).ne') (hw 0).le (hw (Fin.last 3)).le hρ1 (M₀ + m)
    (div_pos Real.two_pi_pos hq) hl hk hside f hf _

end AbelianGauge
