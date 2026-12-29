/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.MatterPartition
public import GibbsMeasure.Model.AbelianGauge.ZeroFluxWick
public import GibbsMeasure.Model.ChamberDirac.FreeCoercivity
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli

/-!
# The matter factor as the twist average and the zero-flux law

QED3.tex 31a47c5 eq:external-photon-factor, eq:external-matter-factor,
eq:external-zero-factorization (l.16805–16826), eq:external-density-zero-sector (l.16846–16860)
and eq:term-matter-normalization (l.15004–15010), at the carrier's matter factor
`z_{r,n} = matterPartition n` (`Z_n^(0) / Z_n^ph`), on the cubic torus `(ℤ/n)³` with the
antiperiodic background `cubicBackground`, in the transverse coordinates of the zero-sector
unfolding: a Euclidean space `F` with a linear isometry `f` onto the `1`-cochains orthogonal to
the closed ones (`V_t`), `u = d (f y)`, `A(u) = f y`.

* `photonPartition_eq_mul_integral`: `Z_n^ph = 𝒩_n 𝒢_n`, with the zero-sector Jacobian
  `𝒩_n = r^{V+2} (det′Δ₀)^{1/2}` and the transverse Gaussian `𝒢_n = ∫_F e^{-‖d f y‖²/2} dy`
  (eq:external-photon-factor; `integral_exp_neg_sum_coboundary_sq_div_two_of_orthogonal`).
* `zeroFluxChamberPartition_mul_integral_zeroFluxLaw`: `Z_n^(0) E_{μ̄}[Φ(F)]` is the zero-sector
  configuration integral of `Φ(F) e^{-‖F‖²/2} det(D^ch[τ u] + μ)` (doubled spins).
* `matterPartition_mul_integral_zeroFluxLaw_eq` (**route A23(c)**, eq:external-density-zero-sector
  divided by its value at `Φ = 1`): for every measurable `Φ` of exponential growth,
  `z_{r,n} E_{μ̄}[Φ(F)] = 𝒢_n⁻¹ ∫ dθ/(2π)³ ∫_F Φ(d f y) e^{-‖d f y‖²/2}
  det(D^ch[τ e^{iq(f y + H_θ)}] + μ) dy`: the twist average of the measures
  `det(D_{A(u)+H_θ} + μ) dγ_n(u)` is `z_{r,n}` times the zero-flux curvature law `μ̄`.
* `ofReal_matterPartition_eq_twistAverage` (eq:external-matter-factor with
  eq:external-zero-factorization): `z_{r,n} = 𝒢_n⁻¹ ∫ dθ/(2π)³ ∫_F e^{-‖d f y‖²/2} det(…) dy`.
* `ofReal_matterPartition_eq_exp_mul_det_mul_twistAverage` (**eq:term-matter-normalization**):
  `z_{r,n} = e^{ε n³} det(D^ch[0] + m̄η) ν̄(1)`, `ν̄(1)` the twist average of the density
  eq:external-matter-density against the transverse Gaussian, `D^ch[0]` antiperiodic.

Weaker than the print: everything is in the transverse coordinates `y ∈ F` of the lattice
torus with the background `cubicBackground`; the print's `γ_n` on the exact curvatures is the
law of `u = d (f y)` under `𝒢_n⁻¹ e^{-‖d f y‖²/2} dy` (eq:external-Gaussian-change, l.16788–16796,
not compiled here), and the identification with the coordinates of the photon tower
(`towerTransversePotential`, `fineWeight` without background) is not part of this file.

## References

* QED3.tex 31a47c5 §subsec:external-Gaussian-law l.16784–16867, §subsec:term-partition-bounds
  l.15002–15010.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
open scoped NNReal

namespace AbelianGauge

variable {s : Type*} [Fintype s] [DecidableEq s]

/-- The cubic torus `(ℤ/n)³` has `n³` sites. -/
theorem card_cubicTorus (n : ℕ) [NeZero n] :
    Fintype.card (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ n) i)) = n ^ 3 := by
  rw [Fintype.card_pi]
  simp [ZMod.card]

section Transverse

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **The photon factor is the zero-sector Jacobian times the transverse Gaussian** (QED3.tex
31a47c5 eq:external-photon-factor, l.16810–16811; eq:external-transverse-Gaussian l.16625):
`Z_n^ph = r^{V+2} (det′Δ₀)^{1/2} ∫_F e^{-‖d f y‖²/2} dy`, `r = 2π/q`, for every linear isometry
`f` onto the `1`-cochains orthogonal to the closed ones. -/
theorem photonPartition_eq_mul_integral (n : ℕ) [NeZero n] (q : ℝ)
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ n) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1,
        ∑ c, u c * x.ofLp c = 0) :
    photonPartition n q =
      (2 * Real.pi / q) ^ (Fintype.card (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ n) i)) + 2) *
        √(scalarReducedDet (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i)))) *
        ∫ y, Real.exp (-(∑ p, coboundary (R := ℝ)
          (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
            (f y).ofLp p ^ 2) / 2) := by
  have hG := integral_exp_neg_sum_coboundary_sq_div_two_of_orthogonal
    (closure_range_single_zmod (fun _ : Fin 3 ↦ n)) f hf
  set d := scalarReducedDet (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i)))
    with hd
  have hd0 : 0 < d := scalarReducedDet_pos (closure_range_single_zmod _)
  have hs : √d * √d = d := Real.mul_self_sqrt hd0.le
  have hs0 : 0 < √d := Real.sqrt_pos.2 hd0
  have hP : photonPartition n q = (2 * Real.pi / q) ^ (n ^ 3 + 2) * (2 * Real.pi) ^ (n ^ 3 - 1) *
      Real.exp (-Real.log d / 2) := rfl
  have hsq : Real.exp (-Real.log d / 2) = (√d)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hd0, ← Real.exp_neg]
    congr 1
    ring
  have hinv : (√d)⁻¹ = √d / d := by
    rw [eq_div_iff hd0.ne']
    calc (√d)⁻¹ * d = (√d)⁻¹ * (√d * √d) := by rw [hs]
      _ = √d := by field_simp
  rw [hG, card_cubicTorus, Fintype.card_fin,
    show (3 - 1) * (n ^ 3 - 1) = (n ^ 3 - 1) * 2 by omega, pow_mul, show 3 - 1 = 2 by rfl,
    ← div_pow, Real.sqrt_sq (div_nonneg (by positivity) hd0.le), hP, hsq, hinv]
  ring

/-- **The zero-flux partition times the zero-flux expectation is the zero-sector integral**:
`Z_n^(0) E_{μ̄}[Φ(F)] = ∫_{k = 0} Φ(F) e^{-‖F‖²/2} det(D^ch[τ u] + μ)`, for the doubled spins
`diag(σ, -σ)` of Hermitian `σ` (`det = |det 𝒟̄|²`), any `Φ`. -/
theorem zeroFluxChamberPartition_mul_integral_zeroFluxLaw (n : ℕ) [NeZero n] {q : ℝ}
    (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, w i ≠ 0) {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) (M : ℝ)
    (Φ : (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ n) i)) (Fin 3) 2 → ℝ) → ℂ) :
    (zeroFluxChamberPartition n q σ w ρ M : ℂ) *
        ∫ x, Φ (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single ν 1))
          (2 * Real.pi / q) 1 x) ∂(zeroFluxLaw (m := fun _ : Fin 3 ↦ n) σ w ρ M (2 * Real.pi / q)) =
      ∫ c : Configuration (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i)))
          (2 * Real.pi / q) 1,
        {c | fluxSector (fun _ : Fin 3 ↦ n) (2 * Real.pi / q) 1 c = 0}.indicator (fun c ↦
          Φ (fieldStrength _ (2 * Real.pi / q) 1 c) *
            (Real.exp (-(∑ p, fieldStrength _ (2 * Real.pi / q) 1 c p ^ 2) / 2) : ℂ) *
            chamberDetWeight (fun _ : Fin 3 ↦ n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
              (cubicBackground (fun _ : Fin 3 ↦ n) 1) (2 * Real.pi / q)
              (phase _ (2 * Real.pi / q) 1 c)) c := by
  set r := 2 * Real.pi / q with hrdef
  set Z0 := zeroFluxChamberPartition n q σ w ρ M with hZ0def
  have hZ0 : 0 < Z0 := zeroFluxChamberPartition_pos n hq hσσ hw hρ M
  set Fs := fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single ν 1)) r 1
    with hFs
  set W := chamberWeight (cubicProjHom fun _ : Fin 3 ↦ n) σ w ρ M
    (cubicBackground (fun _ : Fin 3 ↦ n) 1) (r := r) with hW
  set Z := zeroFluxIndicator (fun _ : Fin 3 ↦ n) r with hZ
  set G : Configuration (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i)))
      r 1 → ℂ := fun c ↦
    {c | fluxSector (fun _ : Fin 3 ↦ n) r 1 c = 0}.indicator (fun c ↦
      Φ (fieldStrength _ r 1 c) * (Real.exp (-(∑ p, fieldStrength _ r 1 c p ^ 2) / 2) : ℂ) *
        chamberDetWeight (fun _ : Fin 3 ↦ n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ n) 1) r (phase _ r 1 c)) c with hG
  set dens : Configuration (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single ν 1)) r 1 → ℝ :=
    fun x ↦ Real.exp (-(∑ b, Fs x b ^ 2) / 2) * (W x * Z x) / Z0 with hdens
  have hlaw : zeroFluxLaw (m := fun _ : Fin 3 ↦ n) σ w ρ M r =
      volume.withDensity fun x ↦ ((dens x).toNNReal : ENNReal) := rfl
  have hZm : Measurable Z := by
    rw [hZ, zeroFluxIndicator_eq_indicator]
    exact measurable_const.indicator measurableSet_zeroFluxSet
  have hWm : Measurable fun x ↦ Real.exp (-(∑ b, Fs x b ^ 2) / 2) * W x :=
    measurable_photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ n) σ w ρ M
      (cubicBackground (fun _ : Fin 3 ↦ n) 1) (r := r)
  have hdm : Measurable fun x ↦ (dens x).toNNReal := by
    have h : dens = fun x ↦ Real.exp (-(∑ b, Fs x b ^ 2) / 2) * W x * Z x / Z0 :=
      funext fun x ↦ by rw [hdens, mul_assoc]
    rw [h]
    exact ((hWm.mul hZm).div_const Z0).real_toNNReal
  have hpt : ∀ x, (dens x).toNNReal • Φ (Fs x) =
      (Z0 : ℂ)⁻¹ * G (configurationCongr r 1 (cubicProjHom_steps (fun _ : Fin 3 ↦ n)).symm x) := by
    intro x
    have hW0 : 0 ≤ W x := Complex.normSq_nonneg _
    have hdet : chamberDetWeight (fun _ : Fin 3 ↦ n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
        (cubicBackground (fun _ : Fin 3 ↦ n) 1) r
        (phase _ r 1 (configurationCongr r 1 (cubicProjHom_steps (fun _ : Fin 3 ↦ n)).symm x)) =
        (W x : ℂ) := by
      rw [phase_configurationCongr]
      exact det_chamberDirac_fromBlocks_neg_eq_normSq _ w ρ M _ hσ
    have hF : fieldStrength _ r 1
        (configurationCongr r 1 (cubicProjHom_steps (fun _ : Fin 3 ↦ n)).symm x) = Fs x :=
      fieldStrength_configurationCongr _ x
    by_cases hx : x ∈ zeroFluxSet (fun _ : Fin 3 ↦ n) r
    · have hZx : Z x = 1 := by
        rw [hZ, zeroFluxIndicator_eq_indicator, Set.indicator_of_mem hx, Pi.one_apply]
      have hdx : 0 ≤ dens x := by
        rw [hdens]
        positivity
      have hGx : G (configurationCongr r 1 (cubicProjHom_steps (fun _ : Fin 3 ↦ n)).symm x) =
          Φ (Fs x) * (Real.exp (-(∑ p, Fs x p ^ 2) / 2) : ℂ) * (W x : ℂ) := by
        rw [hG]
        simp only
        rw [Set.indicator_of_mem (by exact hx), hdet, hF]
      rw [hGx, NNReal.smul_def, Real.coe_toNNReal _ hdx, Complex.real_smul, hdens]
      dsimp only
      rw [hZx, div_eq_mul_inv]
      push_cast
      ring
    · have hZx : Z x = 0 := by
        rw [hZ, zeroFluxIndicator_eq_indicator, Set.indicator_of_notMem hx]
      have hGx :
          G (configurationCongr r 1 (cubicProjHom_steps (fun _ : Fin 3 ↦ n)).symm x) = 0 := by
        rw [hG]
        simp only
        rw [Set.indicator_of_notMem (by exact hx)]
      rw [hGx, hdens]
      dsimp only
      rw [hZx]
      simp
  rw [hlaw, integral_withDensity_eq_integral_smul hdm]
  simp_rw [hpt]
  rw [integral_const_mul, integral_configurationCongr _ G, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hZ0.ne'), one_mul]

/-- **Route A23(c): the twist average of the matter measures is `z_{r,n}` times the zero-flux
law** (QED3.tex 31a47c5 eq:external-zero-sector, eq:external-density-zero-sector divided by its
value at `Φ = 1`, l.16768–16772, l.16846–16860): for the doubled spins of Hermitian `σ` with the
Clifford relations, nonzero weights, `ρ² ≠ 1`, `q > 0`, every measurable `Φ` of the field
strength with `‖Φ u‖ ≤ C e^{C ‖u‖}` and every linear isometry `f` onto `V_t`,
`z_{r,n} E_{μ̄}[Φ(F)] = 𝒢_n⁻¹ ∫ dθ/(2π)³ ∫_F Φ(d f y) e^{-‖d f y‖²/2}
det(D^ch[τ e^{2πi(f y + H_θ)/r}] + μ) dy`, `𝒢_n = ∫_F e^{-‖d f y‖²/2} dy`, `τ` the
antiperiodic background, `μ̄ = zeroFluxLaw` the zero-flux curvature law. In the transverse
coordinates `y` (not the print's `γ_n`, see the module docstring). -/
theorem matterPartition_mul_integral_zeroFluxLaw_eq (n : ℕ) [NeZero n] {q : ℝ} (hq : 0 < q)
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, w i ≠ 0) {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) (M : ℝ)
    {Φ : (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ n) i)) (Fin 3) 2 → ℝ) → ℂ}
    (hΦm : Measurable Φ) {C : ℝ} (hΦ : ∀ u, ‖Φ u‖ ≤ C * Real.exp (C * √(∑ p, u p ^ 2)))
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ n) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1,
        ∑ c, u c * x.ofLp c = 0) :
    (matterPartition n q σ w ρ M : ℂ) *
        ∫ x, Φ (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single ν 1))
          (2 * Real.pi / q) 1 x) ∂(zeroFluxLaw (m := fun _ : Fin 3 ↦ n) σ w ρ M (2 * Real.pi / q)) =
      ((∫ y, Real.exp (-(∑ p, coboundary (R := ℝ)
          (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
            (f y).ofLp p ^ 2) / 2) : ℝ) : ℂ)⁻¹ *
        ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ y,
          Φ (coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
              (f y).ofLp) *
            (Real.exp (-(∑ p, coboundary
              (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
                (f y).ofLp p ^ 2) / 2) : ℂ) *
            chamberDetWeight (fun _ : Fin 3 ↦ n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
              (cubicBackground (fun _ : Fin 3 ↦ n) 1) (2 * Real.pi / q)
              (fun b ↦ (((f y).ofLp + twistConnection (fun _ : Fin 3 ↦ n) (2 * Real.pi / q) θ) b :
                AddCircle (2 * Real.pi / q))) := by
  have hr : 0 < 2 * Real.pi / q := div_pos (mul_pos two_pos Real.pi_pos) hq
  have h1 := zeroFluxChamberPartition_mul_integral_zeroFluxLaw n hq hσ hσσ hw hρ M Φ
  rw [integral_indicator_fluxSector_det_eq_harmonicAverage (fun _ : Fin 3 ↦ n)
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M (cubicBackground (fun _ : Fin 3 ↦ n) 1) hr hΦm
    hΦ f hf, Complex.real_smul] at h1
  have hP := photonPartition_eq_mul_integral n q f hf
  set J := (2 * Real.pi / q) ^ (Fintype.card (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ n) i)) + 2) *
    √(scalarReducedDet (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))))
    with hJ
  set 𝒢 := ∫ y, Real.exp (-(∑ p, coboundary (R := ℝ)
    (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1 (f y).ofLp p ^ 2) / 2)
    with h𝒢
  have hJ0 : 0 < J := mul_pos (pow_pos hr _)
    (Real.sqrt_pos.2 (scalarReducedDet_pos (closure_range_single_zmod _)))
  have h𝒢0 : 0 < 𝒢 := by
    rw [h𝒢, integral_exp_neg_sum_coboundary_sq_div_two_of_orthogonal
      (closure_range_single_zmod (fun _ : Fin 3 ↦ n)) f hf]
    exact Real.sqrt_pos.2 (div_pos (by positivity)
      (pow_pos (scalarReducedDet_pos (closure_range_single_zmod _)) _))
  have hJc : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hJ0.ne'
  have h𝒢c : (𝒢 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h𝒢0.ne'
  rw [matterPartition, hP]
  rw [Complex.ofReal_div, Complex.ofReal_mul, div_mul_eq_mul_div, h1]
  field_simp

/-- **eq:external-matter-factor with eq:external-zero-factorization** (QED3.tex 31a47c5
l.16812–16826) at the carrier: `z_{r,n} = matterPartition n` is the twist average of the
transverse Gaussian expectation of the (doubled-spin) chamber determinant,
`z_{r,n} = 𝒢_n⁻¹ ∫ dθ/(2π)³ ∫_F e^{-‖d f y‖²/2} det(D^ch[τ e^{2πi(f y + H_θ)/r}] + μ) dy`;
`Φ = 1` in `matterPartition_mul_integral_zeroFluxLaw_eq`, `μ̄` being a probability measure. -/
theorem ofReal_matterPartition_eq_twistAverage (n : ℕ) [NeZero n] {q : ℝ} (hq : 0 < q)
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, w i ≠ 0) {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) (M : ℝ)
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ n) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1,
        ∑ c, u c * x.ofLp c = 0) :
    (matterPartition n q σ w ρ M : ℂ) =
      ((∫ y, Real.exp (-(∑ p, coboundary (R := ℝ)
          (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
            (f y).ofLp p ^ 2) / 2) : ℝ) : ℂ)⁻¹ *
        ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ y,
          (Real.exp (-(∑ p, coboundary
              (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
                (f y).ofLp p ^ 2) / 2) : ℂ) *
            chamberDetWeight (fun _ : Fin 3 ↦ n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
              (cubicBackground (fun _ : Fin 3 ↦ n) 1) (2 * Real.pi / q)
              (fun b ↦ (((f y).ofLp + twistConnection (fun _ : Fin 3 ↦ n) (2 * Real.pi / q) θ) b :
                AddCircle (2 * Real.pi / q))) := by
  have hr : 0 < 2 * Real.pi / q := div_pos (mul_pos two_pos Real.pi_pos) hq
  have := isProbabilityMeasure_zeroFluxLaw (m := fun _ : Fin 3 ↦ n) hσσ hw hρ M hr
  have h := matterPartition_mul_integral_zeroFluxLaw_eq n hq hσ hσσ hw hρ M
    (Φ := fun _ ↦ (1 : ℂ)) measurable_const (C := 1)
    (fun u ↦ by simp) f hf
  rw [integral_const, probReal_univ, one_smul, mul_one] at h
  rw [h]
  simp only [one_mul]

/-- Label (review RV118, ruling 39): "algebraic rescaling of
`ofReal_matterPartition_eq_twistAverage`, true for every D₀ ≠ 0 and every ε; it does not use that
D₀ is the print's det(D^ch[0]+m̄η) and does not state positivity".

**eq:term-matter-normalization** (QED3.tex 31a47c5 l.15004–15010) at the carrier: with the
density `dens^θ = e^{-ε n³} det(D^ch[τ e^{2πi(f y + H_θ)/r}] + μ) / D₀` of
eq:external-matter-density (l.16834–16841), `D₀ = det(D^ch[0] + m̄η) ≠ 0` (any nonzero `D₀`),
and `ν̄(1) = ∫ dθ/(2π)³ ∫_F 𝒢_n⁻¹ e^{-‖d f y‖²/2} dens^θ dy`,
`z_{r,n} = e^{ε n³} D₀ ν̄(1)`. In the transverse coordinates `y` (module docstring). -/
theorem ofReal_matterPartition_eq_exp_mul_det_mul_twistAverage (n : ℕ) [NeZero n] {q : ℝ}
    (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, w i ≠ 0) {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) (M εv : ℝ) {D₀ : ℂ} (hD₀ : D₀ ≠ 0)
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ n) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1,
        ∑ c, u c * x.ofLp c = 0) :
    (matterPartition n q σ w ρ M : ℂ) =
      (Real.exp (εv * (n : ℝ) ^ 3) : ℂ) * D₀ *
        ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ y,
          ((∫ y, Real.exp (-(∑ p, coboundary (R := ℝ)
              (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
                (f y).ofLp p ^ 2) / 2) : ℝ) : ℂ)⁻¹ *
            (Real.exp (-(∑ p, coboundary
              (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
                (f y).ofLp p ^ 2) / 2) : ℂ) *
            ((Real.exp (-(εv * (n : ℝ) ^ 3)) : ℂ) *
              chamberDetWeight (fun _ : Fin 3 ↦ n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
                (cubicBackground (fun _ : Fin 3 ↦ n) 1) (2 * Real.pi / q)
                (fun b ↦ (((f y).ofLp + twistConnection (fun _ : Fin 3 ↦ n) (2 * Real.pi / q) θ) b :
                  AddCircle (2 * Real.pi / q))) / D₀) := by
  rw [ofReal_matterPartition_eq_twistAverage n hq hσ hσσ hw hρ M f hf]
  set 𝒢 : ℂ := ((∫ y, Real.exp (-(∑ p, coboundary (R := ℝ)
    (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1 (f y).ofLp p ^ 2) /
      2) : ℝ) : ℂ) with h𝒢
  set c : ℂ := (Real.exp (-(εv * (n : ℝ) ^ 3)) : ℂ) / D₀ with hc
  have hpt : ∀ (θ : Fin 3 → ℝ) (y : F),
      𝒢⁻¹ * (Real.exp (-(∑ p, coboundary
          (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
            (f y).ofLp p ^ 2) / 2) : ℂ) *
        ((Real.exp (-(εv * (n : ℝ) ^ 3)) : ℂ) *
          chamberDetWeight (fun _ : Fin 3 ↦ n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
            (cubicBackground (fun _ : Fin 3 ↦ n) 1) (2 * Real.pi / q)
            (fun b ↦ (((f y).ofLp + twistConnection (fun _ : Fin 3 ↦ n) (2 * Real.pi / q) θ) b :
              AddCircle (2 * Real.pi / q))) / D₀) =
      (c * 𝒢⁻¹) * ((Real.exp (-(∑ p, coboundary
          (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
            (f y).ofLp p ^ 2) / 2) : ℂ) *
          chamberDetWeight (fun _ : Fin 3 ↦ n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
            (cubicBackground (fun _ : Fin 3 ↦ n) 1) (2 * Real.pi / q)
            (fun b ↦ (((f y).ofLp + twistConnection (fun _ : Fin 3 ↦ n) (2 * Real.pi / q) θ) b :
              AddCircle (2 * Real.pi / q)))) := by
    intro θ y
    rw [hc]
    ring
  simp_rw [hpt, integral_const_mul, ← mul_smul_comm]
  rw [integral_const_mul, hc]
  have he : (Real.exp (εv * (n : ℝ) ^ 3) : ℂ) * (Real.exp (-(εv * (n : ℝ) ^ 3)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hkey : (Real.exp (εv * (n : ℝ) ^ 3) : ℂ) * D₀ *
      ((Real.exp (-(εv * (n : ℝ) ^ 3)) : ℂ) / D₀ * 𝒢⁻¹) = 𝒢⁻¹ := by
    calc _ = ((Real.exp (εv * (n : ℝ) ^ 3) : ℂ) * (Real.exp (-(εv * (n : ℝ) ^ 3)) : ℂ)) *
          (D₀ / D₀) * 𝒢⁻¹ := by ring
      _ = 𝒢⁻¹ := by rw [he, div_self hD₀, one_mul, one_mul]
  rw [← mul_assoc, hkey]

end Transverse

/-- **Witness of the hypotheses of `matterPartition_mul_integral_zeroFluxLaw_eq`**: on every
cubic torus a linear isometry onto the `1`-cochains orthogonal to the closed ones exists (the
inclusion of that subspace), and the Pauli matrices, the standard weights `(6, 6√2, 6√2, 6)` and
`ρ = 1/2` satisfy the spin, weight and Wilson hypotheses. -/
theorem matterPartition_twistAverage_hypotheses_witness (n : ℕ) [NeZero n] :
    (∃ V : Submodule ℝ (EuclideanSpace ℝ
        (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ n) i)) (Fin 3) 1)),
      ∀ x, x ∈ Set.range V.subtypeₗᵢ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1,
          ∑ c, u c * x.ofLp c = 0) ∧
      (∀ μ, (pauli μ).IsHermitian) ∧
      (∀ μ ν, pauli μ * pauli ν + pauli ν * pauli μ = if μ = ν then 2 else 0) ∧
      (∀ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i ≠ 0) ∧ ((1 / 2 : ℝ) ^ 2 ≠ 1) := by
  set e := (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) with he
  let V : Submodule ℝ (EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ n) i)) (Fin 3) 1)) :=
    { carrier := {x | ∀ u ∈ cocycles ℝ e 1, ∑ c, u c * x.ofLp c = 0}
      add_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        intro u hu
        simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, hx u hu,
          hy u hu, add_zero]
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        intro u _
        simp
      smul_mem' := fun a {x} hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        intro u hu
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm (u _),
          ← Finset.mul_sum, hx u hu, mul_zero] }
  refine ⟨⟨V, fun x ↦ ?_⟩, isHermitian_pauli, pauli_mul_add_pauli_mul,
    fun i ↦ (standardWeights_pos i).ne', by norm_num⟩
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

end AbelianGauge
