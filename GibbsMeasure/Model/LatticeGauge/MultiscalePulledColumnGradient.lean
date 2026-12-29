/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenSchauder
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledCoarseKernel

/-!
# The covariant differences of the columns and of the solutions of the pulled form

T. Bałaban, CMP 99 (1985), 389. The coarse kernel of the pulled form reads the columns
`𝒲ᴴ H_m e_c` of the adjoint gauge defect `𝒲ᴴ = R G′ (H D)ᴴ` on the density kernel `H_m` of the
constrained minimiser (`exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le`), and
the correction of the constrained minimiser reads the solutions of `u = s + Θ u` with these
sources (`exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub`). Here their covariant
differences `D` (written `grad` in the names) are bounded one power of the scale lower, at the
three layers of the value bounds: every uniformly averaging frame family, the print's objects with
the numeric regime as hypotheses, and the print's objects with the rate and the constants chosen
before the plaquette constant.

* `IsUniformAveragingFrame.exists_norm_grad_gaugeDefect_conjTranspose_column_le`: the covariant
  differences of the columns `𝒲ᴴ H m g` at every uniformly averaging frame family of the adjoint
  representation, a class of rows and a Hermitian part in the sup form (the value bound of `H m g`
  read by `IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le`);
  `exists_norm_grad_gaugeDefect_conjTranspose_column_le_contourFrame_const_univ`: its joint witness.
* `IsUniformAveragingFrame.exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_rows`: the covariant
  differences of the solutions of `u = s + Θ₀ u` and `u = s + Θ u` at every such frame family, the
  bounds of `T⁻¹` and `G̃` discharged by the class of rows;
  `exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_rows_contourFrame_const_univ`: its joint
  witness.
* `exists_norm_grad_gaugeDefect_conjTranspose_column_le_of_plaquette`,
  `exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_plaquette` (REDUCTIONS to the numeric regime of
  the class theorems): the same at the print's objects.
* `exists_rate_norm_grad_gaugeDefect_conjTranspose_column_le`,
  `exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub`: the same at every rate `μ ≤ μ₀`, uniformly
  in `ε ≤ ε_*` (and `ε_J ≤ ε_*` for the solutions);
  `grad_gaugeDefect_conjTranspose_column_le_curved_witness`,
  `grad_le_of_eq_add_gaugeDefect_sub_curved_witness`: their hypotheses and conclusions together at
  a curved background of depth `1`.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35), with the smallness of the current as in the class of rows; the averages of the
`1`-forms are a READING of `Q_j(U)` of (3.15).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.111)–(3.132), pp. 417–422.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

section ClassColumns

open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **The covariant differences of the columns of the adjoint gauge defect on the density kernel of
the constrained minimiser, at every uniformly averaging frame family of the adjoint representation,
a class of rows and a Hermitian part in the sup form** (REDUCTION, to the hypotheses of
`IsUniformAveragingFrame.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows` and of
`IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le` and to
`r / 32 ≤ λ₀`; the gradient form of
`IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le`, the
same hypotheses with `C_W` and `λ₀` the constant and the largest rate of the covariant differences
`D 𝒲ᴴ : X_0 → X_{-2}`; T. Bałaban, CMP 99 (1985), 389, pp. 418–422; AGAINST THE PRINT, FIRST: the
torus in the place of the domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; the plaquettes only): for
every `g` living on one coarse bond `u`, every site `z` and every direction `ν`,
`‖(D 𝒲ᴴ H m g)(z, ν)‖ ≤ C_W ε_J K_H e^{(r/4) d} m_u^{-d} ‖g‖ ℓ(z)⁻² e^{-(r/32) D(z, a_u)}`,
`𝒲ᴴ = R G′ (H D)ᴴ`, where `K_H` and `r / 4` are the constant and the rate of the value bound of
the density kernel `H m` of the first theorem (`r = min (μ/8) (t_C/2)`), `m_u = L^{j(u)}` and `a_u`
the anchor of `u`. VALUE norms of `H m g` only. Proof: the value bound of `H m g`, its corner
replaced by the site (`Multiscale.exp_layerDist_layerCorner_le_mul`, the factor `e^{(r/4) d}`) and
its rate lowered to `r / 32`, read by the bound of `D 𝒲ᴴ` at `q = 0`. -/
theorem IsUniformAveragingFrame.exists_norm_grad_gaugeDefect_conjTranspose_column_le
    [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖) [Nonempty ι]
    (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₀ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ,
    ∃ K₀' c_g' c_K' lam' lamK' ϱK' εK' : ℝ, ∃ CW lamW ϱW εW : ℝ, ∃ νW : ℕ,
    0 < K₀ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧
    0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧ 0 < K₀' ∧ 0 ≤ c_g' ∧ 0 ≤ c_K' ∧
    0 < lam' ∧ 0 < lamK' ∧ 1 < ϱK' ∧ 0 < εK' ∧ 0 ≤ CW ∧ 0 < lamW ∧ 0 < εW ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N →
      4 * L ^ k ≤ towerSize L N K → ν₀ ≤ N → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱK ≤ ϱ →
      12 * L ^ (k + 1) + 2 ≤ towerSize L N K → ϱK' ≤ ϱ →
      2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ → 4 * Fintype.card ι * L ≤ ϱ →
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      ε ≤ εK' →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ R : ℕ, 2 * ((R : ℝ) + 1) * L ≤ ϱ → ∀ σ : ℝ, 0 < σ →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      4 * ν ≤ lam' → 4 * ν ≤ lamK' →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (q₂ KQ : ℝ), 0 ≤ q₂ → 0 ≤ KQ →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) →
          (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0) →
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
              ((Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦
                (levelLineSumMatrix univ o L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                  (φ (U l))) *ᵥ v) (c, i))‖ ^ 2 ≤
            q₂ ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ b ∈ univ.filter (fun b : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) ≤
                  (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (b, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ)) →
      ∀ (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), 0 ≤ e → E.IsHermitian →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (E *ᵥ v) b‖ ≤ e / layerScale L k Ω b.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 b.1 : ℝ) ≤
              (R : ℝ) * layerScale L k Ω b.1}, ‖euclideanField v b'.1‖) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * e ≤ (4 * K₀)⁻¹ →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * e ≤ (4 * K₀')⁻¹ →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * e * Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀)⁻¹ / 4 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 +
              (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K' * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * e * Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀')⁻¹ / 4 →
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * e) *
            Real.exp (μ / 4 * ((R : ℝ) * L + 2 * Fintype.card ι))) ≤ 1 / 2 →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) →
      ∀ δ₁ δ₂ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)))) →
      δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) → δ₁ + δ₂ < 1 →
      ∀ ν' : ℝ, 0 < ν' → 2 * ν' ≤ t → 2 * Fintype.card ι * Real.log L ≤ ν' / 2 * (ϱ - 1) →
      ∀ cC y₀ a₀ : ℝ,
      cC = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) →
      y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν' + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ) →
      a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
        layerSumConst (Fintype.card ι) L ν' →
      |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤
        min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2 →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 2 / 2 * (ϱ - 1) →
      νW ≤ N → ϱW ≤ ϱ → ε ≤ εW →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (fun l ↦ φ (U l)) l‖ ≤ εJ / layerScale L k Ω l.site ^ 3) →
      min (μ / 8) (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 32 ≤ lamW →
      let T := multiscaleOneFormOperator univ L k Ω
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a +
        E.submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * (((R : ℝ) + 1) * L + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
                Real.exp (σ * (((R : ℝ) + 1) * L + Fintype.card ι))) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      let rH : ℝ := min (μ / 8) (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2)
      let KH : ℝ := 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (rH / 2))
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = u) → ∀ (z : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
        fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                  torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                    fun b' ↦ ((constrainedMinimizer T⁻¹
                      (Q.submatrix id (Subtype.val :
                        BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
                      diagonal (fun r :
                        LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
                      ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) (z, ν₁)‖ ≤
        CW * εJ * (KH * Real.exp (rH / 4 * Fintype.card ι) *
          (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ r, ‖g r‖ ^ 2)) *
          layerScale L k Ω z ^ (-2 : ℤ) *
          Real.exp (-(rH / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK, hεK, hK₀', hcg', hcK', hlam', hlamK', hϱK', hεK',
    H1⟩ := hΦ.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨CW, lamW, ϱW, εW, νW, hCW, hlamW, hεW, H2⟩ :=
    hΦ.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le b hτ hτs hb proj hproj hγ hε₁
      hC₀ hL ha 0
  refine ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    CW, lamW, ϱW, εW, νW, hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK, hεK, hK₀', hcg', hcK', hlam',
    hlamK', hϱK', hεK', hCW, hlamW, hεW,
    fun N K _ k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ h12 hϱ' hϱA hϱA₂ hϱA₃ hsep F hF U ε hε hεε
      hεε' hU R hR σ hσ hcond ν hν hνl hνK hθ hνl' hνK' hcondν Q q₂ KQ hq₂ hKQ hB1 hB2a hB2b E e
      he hH hE1 hβe hβe' t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂
      hδ₁ hδ₂ hδ ν' hν' hν't hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hνW hϱW hεW' εJ hεJ hJ
      hrW ↦ ?_⟩
  have hϱ1 : 1 < ϱ := hϱK.trans_le hϱ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hθ0 : 0 ≤ Real.log L / (ϱ - 1) := div_nonneg (Real.log_nonneg hL1) (by linarith)
  have hr0 : 0 ≤ min (μ / 8) (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) :=
    le_trans (mul_nonneg (by norm_num) hθ0) hθH
  have hsepW : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱW * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱW (pow_nonneg (Nat.cast_nonneg L) j))
      (hsep j hj hjk x hx y hy)
  have h1 := (H1 N K k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ h12 hϱ' hϱA hϱA₂ hϱA₃ hsep F hF U ε
    hε hεε hεε' hU R hR σ hσ hcond ν hν hνl hνK hθ hνl' hνK' hcondν Q q₂ KQ hq₂ hKQ hB1 hB2a hB2b
    E e he hH hE1 hβe hβe' t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁
    δ₂ hδ₁ hδ₂ hδ ν' hν' hν't hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH).2
  intro T F₀ rH KH u g hg z ν₁
  have hrH0 : 0 ≤ rH := hr0
  have hcorner : ∀ x a₁ : ι → ZMod (towerSize L N K),
      Real.exp (-(rH / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) a₁)) ≤
        Real.exp (rH / 4 * Fintype.card ι) *
          Real.exp (-(rH / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x a₁)) := by
    intro x a₁
    have hc₁ := (exp_layerDist_layerCorner_le_mul hgeom (-(rH / 4)) a₁ x).1
    have hc₂ : Real.exp (-(rH / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) a₁)) ≤
        Real.exp (rH / 4 * Fintype.card ι) *
          Real.exp (-(rH / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x a₁)) := by
      simpa only [neg_mul, abs_neg, abs_of_nonneg (div_nonneg hrH0 (by norm_num : (0 : ℝ) ≤ 4))]
        using hc₁
    have hD0 : 0 ≤ layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x a₁ :=
      layerDist_nonneg (Nat.cast_nonneg L) x a₁
    refine hc₂.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hrH0]) hD0)
  have hA : ∀ l : (ι → ZMod (towerSize L N K)) × ι,
      ‖euclideanField (fun b' ↦ ((constrainedMinimizer T⁻¹
          (Q.submatrix id (Subtype.val :
            BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b', Or.inl (mem_univ _)⟩) l‖ ≤
        KH * Real.exp (rH / 4 * Fintype.card ι) *
          (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ r, ‖g r‖ ^ 2) *
          layerScale L k Ω l.1 ^ (0 : ℤ) *
          Real.exp (-(rH / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) := by
    intro l
    have hv : ‖euclideanField (fun b' ↦ ((constrainedMinimizer T⁻¹
          (Q.submatrix id (Subtype.val :
            BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b', Or.inl (mem_univ _)⟩) l‖ ≤
        KH * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(rH / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω l.1)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖g r‖ ^ 2) := (h1 u g hg l.1 l.2).1
    have hc₃ := hcorner l.1 (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
      else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K)))
    have hv' := hv.trans_eq (show _ = KH * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        √(∑ r, ‖g r‖ ^ 2) *
          Real.exp (-(rH / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω l.1)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) by ring)
    have hK0 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hv') (Real.exp_pos _)
    rw [zpow_zero, mul_one]
    exact (hv'.trans (mul_le_mul_of_nonneg_left hc₃ hK0)).trans_eq (by ring)
  have h2 := H2 N K k Ω hgeom hkK hM' hνW hsepW o ho ho' F hF U ε hε hεW' hU εJ hεJ hJ (rH / 32)
    (div_nonneg hrH0 (by norm_num)) hrW _ _ _ hA z ν₁
  rw [show (0 : ℤ) - 2 = -2 by norm_num] at h2
  exact h2

open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_norm_grad_gaugeDefect_conjTranspose_column_le`, jointly**: at the
contour frames of the tower for the adjoint representation
(`exists_isUniformAveragingFrame_contourFrame`, with the linear bound
`selfAdjoint.norm_adjointColour_sub_one_le_mul_norm`), the constant domains, the flat field
(plaquettes at `1`, `ε = 0`; current `0`: every `ε_J ≥ 0` is admissible), the line-sum rows at
`R = d + 1`, `q₂ = 0`, `K_Q = 1`, `E = 0`, `e = 0`, `δ₁ = δ₂ = 0`, `σ = ν`, `ν' = t/2`,
`μ = min t (min (δ/8) (256 λ₀))` (so that `r / 32 ≤ μ / 256 ≤ λ₀` for `r = min (μ/8) (t_C/2)`,
`λ₀` the largest rate of the covariant differences of `𝒲ᴴ`) and a separation `ϱ` above every
threshold, all the hypotheses hold together, for every depth `k`, ordering `o` and contour family
`F`; the conclusion is stated:
`‖(D 𝒲ᴴ H m g)(z, ν)‖ ≤ C_W ε_J K m_u^{-d} ‖g‖ ℓ(z)⁻² e^{-r₀ D(z, a_u)}` for every `g` living on
one coarse bond `u`.
Exercises: (i) premise satisfiability only. At the flat field the background is critical and the
bound is not exercised; the smallness of `q₂`, `e`, `ε`, `ε_J`, `t`, `μ` and `r`, the rate
condition `r / 32 ≤ λ₀`, the size of `ϱ` and of the volume are regime-dependent. -/
theorem exists_norm_grad_gaugeDefect_conjTranspose_column_le_contourFrame_const_univ
    [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) [Nonempty ι] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    ∃ ν₀ : ℕ, ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → 12 * L + 2 ≤ N → ∀ (k : ℕ) (o : List ι),
      o.Nodup → (∀ μ, μ ∈ o) → ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      let T := multiscaleOneFormOperator univ L k (fun _ ↦ univ)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
          (cellKernelMatrix L k (fun _ ↦ univ) (fun c x ↦ contourFrame _ L N k F
            (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
            (layer k (fun _ ↦ univ) c) x
            (selfAdjoint.adjointColour b τ hτ hb)))
          (levelLineSumMatrix univ o L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) a +
        (0 : Matrix (((ι → ZMod (towerSize L N k)) × ι) × κ)
          (((ι → ZMod (towerSize L N k)) × ι) × κ) ℂ).submatrix Subtype.val Subtype.val
      ∃ CW KW r₀ : ℝ, 0 ≤ CW ∧ 0 < r₀ ∧ ∀ εJ : ℝ, 0 ≤ εJ →
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N k))) L k (fun _ ↦ univ))
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N k))) L k (fun _ ↦ univ) × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = u) → ∀ (z : ι → ZMod (towerSize L N k)) (ν₁ : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) *ᵥ
        fun w : (ι → ZMod (towerSize L N k)) × κ ↦
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
              fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                  ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ
                    (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                  torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                    ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ
                    fun b' ↦ ((constrainedMinimizer T⁻¹
                      (Matrix.submatrix (levelLineSumMatrix univ o L k (fun _ ↦ univ)
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))
                        id (Subtype.val :
                          BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ → _)) *
                      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N k))) L k
                          (fun _ ↦ univ) × κ ↦
                          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
                      ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) (z, ν₁)‖ ≤
        CW * εJ * (KW * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ r, ‖g r‖ ^ 2)) *
          layerScale L k (fun _ ↦ univ) z ^ (-2 : ℤ) *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) z
            (if layer k (fun _ ↦ univ) u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N k))))) := by
  by_contra hne₀
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ :=
    ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  have hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖ := fun u ↦ by
    rw [hCρdef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) (selfAdjoint.adjointColour b τ hτ hb)
      hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    CW, lamW, ϱW, εW, νW, hK₀, -, hδ, -, hcK, hlam, hlamK, -, hεK, hK₀', -, hcK', hlam', hlamK',
    -, hεK', hCW, hlamW, hεW, H⟩ :=
    hΦ.exists_norm_grad_gaugeDefect_conjTranspose_column_le b hτ hτs hb proj hproj hγ hε₀
      hC hCρ hρ hL ha
  apply hne₀
  refine ⟨max ν₀ νW, fun N _ hN₀₁ h12N k o ho ho' F hF ↦ ?_⟩
  intro T
  by_contra hne
  have hN : ν₀ ≤ N := (le_max_left _ _).trans hN₀₁
  have hNW : νW ≤ N := (le_max_right _ _).trans hN₀₁
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L N k := ⟨N, towerSize_eq k⟩
  have h4 : 4 ≤ N := by omega
  have h4L : 4 * L ^ k ≤ towerSize L N k := by
    rw [towerSize_eq]
    exact (Nat.mul_comm 4 (L ^ k)).le.trans (Nat.mul_le_mul_left _ h4)
  have hn : 12 * L ^ (k + 1) + 2 ≤ towerSize L N k := by
    have h1 : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 := Nat.mul_le_mul_left (L ^ k) h12N
    rw [towerSize_eq, pow_succ]
    nlinarith
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hd' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hd
  have hL1' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hlog : 0 < Real.log L := Real.log_pos hL1'
  have hm : 0 < min (min lam lam') (min lamK lamK') :=
    lt_min (lt_min hlam hlam') (lt_min hlamK hlamK')
  obtain ⟨ν, hν, hνl₀, hνK₀, hθ₂, hcond₂⟩ := Multiscale.exists_rate_of_one_add_le hd hL1'
    (lt_min hlam hlam') (lt_min hlamK hlamK')
    (ϱ := 1 + 16 * Fintype.card ι * Real.log L / min (min lam lam') (min lamK lamK')) le_rfl
  have hνl : 4 * ν ≤ lam := hνl₀.trans (min_le_left _ _)
  have hνl' : 4 * ν ≤ lam' := hνl₀.trans (min_le_right _ _)
  have hνK : 4 * ν ≤ lamK := hνK₀.trans (min_le_left _ _)
  have hνK' : 4 * ν ≤ lamK' := hνK₀.trans (min_le_right _ _)
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hK4 : (0 : ℝ) < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  have hK4' : (0 : ℝ) < (4 * K₀')⁻¹ := inv_pos.2 (by positivity)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = Real.exp (2 * Fintype.card ι * ν) *
      (2 * Fintype.card ι + 2 / ν) := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = (√(2 * a * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((ν + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  obtain ⟨m₁', hm₁'⟩ : ∃ m₁' : ℝ, m₁' = (√(2 * a * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((ν + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K' * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    positivity
  have hm₁0 : 0 ≤ m₁ := by
    rw [hm₁]
    positivity
  have hm₁0' : 0 ≤ m₁' := by
    rw [hm₁']
    positivity
  have hC1 : 0 < 2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
      (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹) := by positivity
  have hC1' : 0 < 2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
      (Cρ * 0) + c₁ * (m₁' + (4 * K₀')⁻¹) := by positivity
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = min (min (1 / 2) (ν / 2)) (min ((4 * K₀)⁻¹ /
      (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
        (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹)))) ((4 * K₀')⁻¹ /
      (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
        (Cρ * 0) + c₁ * (m₁' + (4 * K₀')⁻¹))))) := ⟨_, rfl⟩
  have ht : 0 < t := by
    rw [ht_def]
    exact lt_min (lt_min (by norm_num) (half_pos hν))
      (lt_min (div_pos hK4 (by positivity)) (div_pos hK4' (by positivity)))
  have ht1 : t ≤ 1 / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have htν : t ≤ ν / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have htB : t ≤ (4 * K₀)⁻¹ / (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹))) := by
    rw [ht_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have htB' : t ≤ (4 * K₀')⁻¹ / (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * 0) + c₁ * (m₁' + (4 * K₀')⁻¹))) := by
    rw [ht_def]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have he₀ : (L : ℝ) * √(Fintype.card κ) * 0 *
      Real.exp (2 * ν * ((((Fintype.card ι + 1 : ℕ) : ℝ)) * L + 2 * Fintype.card ι)) *
        layerSumConst (Fintype.card ι) L ν ≤ (4 * K₀)⁻¹ := by
    rw [mul_zero, zero_mul, zero_mul]
    exact hK4.le
  have he₀' : (L : ℝ) * √(Fintype.card κ) * 0 *
      Real.exp (2 * ν * ((((Fintype.card ι + 1 : ℕ) : ℝ)) * L + 2 * Fintype.card ι)) *
        layerSumConst (Fintype.card ι) L ν ≤ (4 * K₀')⁻¹ := by
    rw [mul_zero, zero_mul, zero_mul]
    exact hK4'.le
  have hbud := conjugationBudget_le_of_le (Nat.cast_nonneg (Fintype.card ι))
    (sq_nonneg (L : ℝ)) hCρ hc₁0 le_rfl he₀ ht.le (ht1.trans (by norm_num)) hC1 htB
  have hbud' := conjugationBudget_le_of_le (Nat.cast_nonneg (Fintype.card ι))
    (sq_nonneg (L : ℝ)) hCρ hc₁0 le_rfl he₀' ht.le (ht1.trans (by norm_num)) hC1' htB'
  rw [hc₁, hm₁] at hbud
  rw [hc₁, hm₁'] at hbud'
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (min (δ / 8) (256 * lamW)) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht (lt_min (by positivity) (by positivity))
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμ8 : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hμl : μ ≤ 256 * lamW := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hν' : 0 < t / 2 := half_pos ht
  have h4ν' : 0 < 4 * (t / 2) := by positivity
  have hκνpos := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  have hκν'pos := layerSumConst_pos (Fintype.card ι) L (by omega) hν'
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)))) := ⟨_, rfl⟩
  obtain ⟨δ₂, hδ₂⟩ : ∃ δ₂ : ℝ, δ₂ = 0 * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) := ⟨_, rfl⟩
  have hδ : δ₁ + δ₂ < 1 := by
    rw [hδ₁, hδ₂]
    norm_num
  have hδpos : 0 < 1 - (δ₁ + δ₂) := by linarith only [hδ]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact mul_pos two_pos (mul_pos (by positivity) (pow_pos (inv_pos.2 hδpos) 2))
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hy₀pos : 0 < y₀ := by
    rw [hy₀]
    positivity
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have ha₀pos : 0 < a₀ := by
    rw [ha₀]
    positivity
  obtain ⟨tC, htC⟩ : ∃ tC : ℝ,
      tC = min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) := ⟨_, rfl⟩
  have htCpos : 0 < tC := by
    rw [htC]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨r₀, hr₀_def⟩ : ∃ r₀ : ℝ, r₀ = min (μ / 8) (tC / 2) := ⟨_, rfl⟩
  have hr₀ : 0 < r₀ := by
    rw [hr₀_def]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨ϱ, hϱ_def⟩ : ∃ ϱ : ℝ, ϱ = max ϱW (max ϱK (max ϱK' (max (1 + 16 * Fintype.card ι *
      Real.log L /
      min (min lam lam') (min lamK lamK')) (max (1 + 32 * Fintype.card ι * Real.log L / μ)
        (max (1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)))
          (max (2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)
            (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
              (max (4 * Fintype.card ι * (L : ℝ))
                (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
                  (max (1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2))
                    (1 + 8 * (Fintype.card ι + 1) * Real.log L / r₀))))))))))) := ⟨_, rfl⟩
  have hall : ϱW ≤ ϱ ∧ ϱK ≤ ϱ ∧ ϱK' ≤ ϱ ∧
      1 + 16 * Fintype.card ι * Real.log L / min (min lam lam') (min lamK lamK') ≤ ϱ ∧
      1 + 32 * Fintype.card ι * Real.log L / μ ≤ ϱ ∧
      1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)) ≤ ϱ ∧
      2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L ≤ ϱ ∧
      2 * Fintype.card ι * ((L : ℝ) + 2) + 3 ≤ ϱ ∧ 4 * Fintype.card ι * (L : ℝ) ≤ ϱ ∧
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ ∧
      1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2) ≤ ϱ ∧
      1 + 8 * (Fintype.card ι + 1) * Real.log L / r₀ ≤ ϱ := by
    rw [hϱ_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [le_max_iff, le_refl, true_or, or_true]
  obtain ⟨hϱWϱ, hϱK1, hϱK3, hϱ₂, hϱμ32, hϱμ, hϱR, hϱ5, hϱA₂, hϱA₃, hϱθ, hϱr⟩ := hall
  have hϱA : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ := by linarith only [hϱ5]
  have hϱ₂1 : 0 < 16 * (Fintype.card ι : ℝ) * Real.log L / min (min lam lam') (min lamK lamK') :=
    div_pos (by positivity) hm
  have hθ : Real.log L / (ϱ - 1) ≤ ν :=
    (div_le_div_of_nonneg_left hlog.le (by linarith only [hϱ₂1]) (by linarith only [hϱ₂])).trans hθ₂
  have hcondν : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) :=
    hcond₂.trans (mul_le_mul_of_nonneg_left (by linarith only [hϱ₂]) (by positivity))
  have hdl : 0 ≤ Fintype.card ι * Real.log L / μ :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog.le) hμ.le
  have hϱμ16 : 1 + 16 * Fintype.card ι * Real.log L / μ ≤ ϱ := by
    have e16 : 16 * (Fintype.card ι : ℝ) * Real.log L / μ =
        16 * (Fintype.card ι * Real.log L / μ) := by ring
    have e32 : 32 * (Fintype.card ι : ℝ) * Real.log L / μ =
        32 * (Fintype.card ι * Real.log L / μ) := by ring
    rw [e16]
    rw [e32] at hϱμ32
    linarith only [hϱμ32, hdl]
  have hcond8 : 2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) := by
    have h1 : 32 * (Fintype.card ι : ℝ) * Real.log L / μ ≤ ϱ - 1 := by linarith only [hϱμ32]
    have h2 : 32 * (Fintype.card ι : ℝ) * Real.log L ≤ (ϱ - 1) * μ := (div_le_iff₀ hμ).1 h1
    linarith only [h2]
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1' hμ hϱμ16
  have hcond' : 2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) := by
    have h := (Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1' h4ν' hϱμ).2
    have e4 : 4 * (t / 2) / 4 / 2 = t / 2 / 2 := by ring
    rwa [e4] at h
  have hϱ1 : 0 < ϱ - 1 := by linarith only [hϱ₂, hϱ₂1]
  have hθC : |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤ tC / 2 := by
    have hs : 0 < tC / 2 := half_pos htCpos
    have h1 : (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L ≤ tC / 2 * (ϱ - 1) := by
      have h2 := (div_le_iff₀ hs).1 (show (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L /
        (tC / 2) ≤ ϱ - 1 by linarith only [hϱθ])
      linarith only [h2]
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hlog.le).trans h1
  have hr8 : 8 * (Fintype.card ι + 1) * Real.log L ≤ (ϱ - 1) * r₀ :=
    (div_le_iff₀ hr₀).1 (by linarith only [hϱr])
  have hdlog : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog.le
  have hθH : 8 * (Real.log L / (ϱ - 1)) ≤ r₀ := by
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    linarith only [hr8, hdlog]
  have hcondH : 2 * Fintype.card ι * Real.log L ≤ r₀ / 2 / 2 * (ϱ - 1) := by
    linarith only [hr8, hlog]
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ
  have h0 : ∀ b : (ι → ZMod (towerSize L N k)) × ι,
      euclideanField (0 : ((ι → ZMod (towerSize L N k)) × ι) × κ → ℂ) b = 0 := fun b ↦ by
    rw [euclideanField]
    exact WithLp.toLp_zero 2
  rw [htC] at hθC hr₀_def
  rw [hr₀_def] at hθH hcondH
  have h1 : (fun l ↦ (MonoidHom.id (unitary B))
      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) = 1 := rfl
  have hJ : ∀ εJ : ℝ, 0 ≤ εJ → ∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k))) proj 1
        (fun l ↦ (MonoidHom.id (unitary B))
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) l‖ ≤
        εJ / layerScale L k (fun _ ↦ univ) l.site ^ 3 := fun εJ hεJ l ↦ by
    rw [h1, current_one, norm_zero]
    exact div_nonneg hεJ (pow_nonneg (layerScale_pos hL1 _).le 3)
  have hrl : min (μ / 8) (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) / 2)
      / 32 ≤ lamW := by
    have h := min_le_left (μ / 8)
      (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) / 2)
    linarith only [h, hμl]
  have hr32 : 0 < min (μ / 8) (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) / 2)
      / 32 := by
    rw [← hr₀_def]
    exact div_pos hr₀ (by norm_num)
  exact hne ⟨CW, _, _, hCW, hr32, fun εJ hεJ u g hg z ν₁ ↦ H N k k (fun _ ↦ univ) o hgeom le_rfl
    (Nat.zero_le _) h4L hN ho ho' ϱ hϱK1 hn hϱK3 hϱA
    hϱA₂ hϱA₃ hsep F hF 1 0 le_rfl hεK.le hεK'.le
    (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) (Fintype.card ι + 1) hϱR ν hν hcondν
    ν hν hνl hνK hθ hνl' hνK' hcondν
    (levelLineSumMatrix univ o L k (fun _ ↦ univ)
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) 0 1
    le_rfl zero_le_one
    (fun c b h ↦ levelLineSumMatrix_block_eq_zero_of_lt_dist o hgeom _ c b (by
      push_cast at h
      exact h))
    (fun c ↦ ⟨1, fun w ↦ by simp⟩) (fun c b ↦ norm_levelLineSumMatrix_block_le o _ c b) 0 0
    le_rfl isHermitian_zero
    (fun w b ↦ by
      rw [zero_mulVec, h0 b, norm_zero]
      exact mul_nonneg (div_nonneg le_rfl (sq_nonneg _))
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    (by simpa using hK4.le) (by simpa using hK4'.le) t ht.le ht1 htν hbud hbud' μ hμ hμt
    (by linarith only [hμ8]) (by linarith only [hμt, htν]) hθμ hcondμ (by norm_num) hcond8 δ₁ δ₂
    hδ₁ hδ₂ hδ (t / 2) hν'
    (by linarith only []) hcond' c y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH
    hNW hϱWϱ hεW.le εJ hεJ (hJ εJ hεJ) hrl u g hg z ν₁⟩

open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **The covariant differences of the solutions of `u = s + Θ₀ u` and `u = s + Θ u` in weighted sup
norms, at every uniformly averaging frame family of the adjoint representation, a class of rows and
a Hermitian part in the sup form** (`Θ₀`, `Θ` and the constants of
`IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows`, of which this
is the gradient form; REDUCTION, to the hypotheses of
`IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows` and of
`IsUniformAveragingFrame.exists_norm_torusDiffMatrix_le_of_eq_add_gaugeDefect_sub`; T. Bałaban,
CMP 99 (1985), 389, pp. 418–419; AGAINST THE PRINT, FIRST: the torus in the place of the domain
`Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; the plaquettes only). For `|p - 1| ≤ 3` and the rate
`r₀ = r/32 ≤ λ₀`: if `θ₀ = C₁ ε_J + C₂ ε_J² e^{2 r₀ d} C_G ≤ 1/2`, every solution of
`u = s + Θ₀ u` with `‖s(y)‖ ≤ A ℓ(y)^p e^{-r₀ D(y, c₀)}` and
`‖(D s)(y, ξ)‖ ≤ A₁ ℓ(y)^{p-1} e^{-r₀ D(y, c₀)}` has
`‖(D u)(z, ξ)‖ ≤ (A₁ + A) ℓ(z)^{p-1} e^{-r₀ D(z, c₀)}`, `D` the covariant differences; the same for
`Θ` with `C_G̃`. An a priori bound: the existence of the solution operators is not stated here.
Proof: the bounds of `G = T⁻¹` and of `G̃` from their class bounds at `p - 1`, as in the value
form, read by the gradient class at `G = T⁻¹` and at `G = G̃`. -/
theorem IsUniformAveragingFrame.exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_rows
    [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖) [Nonempty ι]
    (hL : 2 ≤ L) (ha : 0 < a) (p : ℤ) (hp : (p - 1).natAbs ≤ 3) :
    ∃ K₀ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ,
    ∃ K₀' c_g' c_K' lam' lamK' ϱK' εK' : ℝ, ∃ C₁ C₂ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₁ : ℕ,
    0 < K₀ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧
    0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧ 0 < K₀' ∧ 0 ≤ c_g' ∧ 0 ≤ c_K' ∧
    0 < lam' ∧ 0 < lamK' ∧ 1 < ϱK' ∧ 0 < εK' ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N →
      4 * L ^ k ≤ towerSize L N K → ν₀ ≤ N → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱK ≤ ϱ →
      12 * L ^ (k + 1) + 2 ≤ towerSize L N K → ϱK' ≤ ϱ →
      2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ → 4 * Fintype.card ι * L ≤ ϱ →
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      ε ≤ εK' →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ R : ℕ, 2 * ((R : ℝ) + 1) * L ≤ ϱ → ∀ σ : ℝ, 0 < σ →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      4 * ν ≤ lam' → 4 * ν ≤ lamK' →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (q₂ KQ : ℝ), 0 ≤ q₂ → 0 ≤ KQ →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) →
          (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0) →
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
              ((Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦
                (levelLineSumMatrix univ o L k Ω
                    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ v) (c, i))‖ ^ 2 ≤
            q₂ ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ b ∈ univ.filter (fun b : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) ≤
                  (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (b, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ)) →
      ∀ (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), 0 ≤ e → E.IsHermitian →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (E *ᵥ v) b‖ ≤ e / layerScale L k Ω b.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 b.1 : ℝ) ≤
              (R : ℝ) * layerScale L k Ω b.1}, ‖euclideanField v b'.1‖) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * e ≤ (4 * K₀)⁻¹ →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * e ≤ (4 * K₀')⁻¹ →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * e * Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀)⁻¹ / 4 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 +
              (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K' * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * e * Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀')⁻¹ / 4 →
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * e) *
            Real.exp (μ / 4 * ((R : ℝ) * L + 2 * Fintype.card ι))) ≤ 1 / 2 →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) →
      ∀ δ₁ δ₂ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)))) →
      δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) → δ₁ + δ₂ < 1 →
      ∀ ν' : ℝ, 0 < ν' → 2 * ν' ≤ t → 2 * Fintype.card ι * Real.log L ≤ ν' / 2 * (ϱ - 1) →
      ∀ cC y₀ a₀ : ℝ,
      cC = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) →
      y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν' + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ) →
      a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
        layerSumConst (Fintype.card ι) L ν' →
      |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤
        min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2 →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 2 / 2 * (ϱ - 1) →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 / 2 / 2 * (ϱ - 1) →
      3 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64 →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64 / 2 * (ϱ - 1) →
      ν₁ ≤ N → ϱ₀ ≤ ϱ → ε ≤ ε₂ →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (fun l ↦ φ (U l)) l‖ ≤ εJ / layerScale L k Ω l.site ^ 3) →
      let T := multiscaleOneFormOperator univ L k Ω
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a +
        E.submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * (((R : ℝ) + 1) * L + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
                Real.exp (σ * (((R : ℝ) + 1) * L + Fintype.card ι))) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      let Gt : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
          (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ :=
        (1 - constrainedMinimizer T⁻¹
          (Q.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          Q.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹
      let r : ℝ := min (μ / 8) (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2)
      let CG : ℝ := 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          (L : ℝ) ^ (p - 1).natAbs * layerSumConst (Fintype.card ι) L (r / 64)
      let CGt : ℝ :=
        (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ +
          2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (r / 2)) *
          (Fintype.card ι * (2 * R + 1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 *
            Real.exp (μ / 4 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (r / 4 / 2))) *
          (L : ℝ) ^ (p - 1).natAbs * layerSumConst (Fintype.card ι) L (r / 64)
      r / 32 ≤ lam₀ →
      ∀ c₀ : ι → ZMod (towerSize L N K),
      (C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r / 32 + r / 32) * Fintype.card ι) * CG) ≤ 1 / 2 →
      ∀ (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A A₁ : ℝ),
      u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
                    ((multiscaleOperator L k Ω
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                        (multiscaleLandauProjection univ L k Ω
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                              fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  fun l' ↦ (T⁻¹ *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                    ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ
                      ((multiscaleOperator L k Ω
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                          (multiscaleLandauProjection univ L k Ω
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                                fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      (∀ (y : ι → ZMod (towerSize L N K)) (ξ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
          s) (y, ξ)‖ ≤
          A₁ * layerScale L k Ω y ^ (p - 1) *
          Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (z : ι → ZMod (towerSize L N K)) (ξ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
          u) (z, ξ)‖ ≤
          (A₁ + A) * layerScale L k Ω z ^ (p - 1) *
          Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) ∧
      (C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r / 32 + r / 32) * Fintype.card ι) * CGt) ≤ 1 / 2 →
      ∀ (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A A₁ : ℝ),
      u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
                    ((multiscaleOperator L k Ω
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                        (multiscaleLandauProjection univ L k Ω
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                              fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                    ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ
                      ((multiscaleOperator L k Ω
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                          (multiscaleLandauProjection univ L k Ω
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                                fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      (∀ (y : ι → ZMod (towerSize L N K)) (ξ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
          s) (y, ξ)‖ ≤
          A₁ * layerScale L k Ω y ^ (p - 1) *
          Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (z : ι → ZMod (towerSize L N K)) (ξ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
          u) (z, ξ)‖ ≤
          (A₁ + A) * layerScale L k Ω z ^ (p - 1) *
          Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) := by
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK, hεK, hK₀', hcg', hcK', hlam', hlamK', hϱK', hεK',
    H66⟩ := hΦ.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨C₁, C₂, lam₀, ϱ₀, ε₂, ν₁, hC₁, hC₂, hlam₀, hε₂, HN⟩ :=
    hΦ.exists_norm_torusDiffMatrix_le_of_eq_add_gaugeDefect_sub b hτ hτs hb proj hproj hγ hε₁ hC₀
      hL ha p
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hF₀ : ∀ (t μ σ ν q₂ KQ : ℝ) (R : ℕ), 0 ≤ KQ →
      0 ≤ 1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) * (√a * KQ *
          √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) * Real.exp (2 *
          μ * (((R : ℝ) + 1) * L + Fintype.card ι)) * (2 * Fintype.card ι *
          layerSumConst (Fintype.card ι) L σ * Real.exp (σ * (((R : ℝ) + 1) * L +
          Fintype.card ι))) + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K *
          layerSumConst (Fintype.card ι) L ν) * (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2 + a) * layerSumConst (Fintype.card ι) L (μ / 2) *
          √((L : ℝ) ^ (Fintype.card ι + 2)) := by
    intro t μ σ ν q₂ KQ R hKQ
    have h1 := layerSumConst_nonneg (Fintype.card ι) L σ
    have h2 := layerSumConst_nonneg (Fintype.card ι) L ν
    have h3 := layerSumConst_nonneg (Fintype.card ι) L μ
    have h4 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
    positivity
  have hcC : ∀ (cC δ₁ δ₂ ε : ℝ), cC = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) → 0 ≤ cC := by
    intro cC δ₁ δ₂ ε h
    rw [h]
    positivity
  have hCG : ∀ (X μ r : ℝ), 0 ≤ X → 0 ≤ 2 * c_p * layerSumConst (Fintype.card ι) L μ * X *
      (L : ℝ) ^ (p - 1).natAbs * layerSumConst (Fintype.card ι) L r := by
    intro X μ r hX
    have h1 := layerSumConst_nonneg (Fintype.card ι) L μ
    have h2 := layerSumConst_nonneg (Fintype.card ι) L r
    positivity
  have hCGt : ∀ (X KQ cC μ r : ℝ) (R : ℕ), 0 ≤ X → 0 ≤ KQ → 0 ≤ cC → 0 ≤ (X + X *
      layerSumConst (Fintype.card ι) L (μ / 8) * (KQ * Real.exp (μ / 8 * (((R : ℝ) + 1) * L +
      Fintype.card ι))) * (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 * (2 *
      Fintype.card ι * layerSumConst (Fintype.card ι) L (r / 2)) * (Fintype.card ι * (2 * R +
      1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 * Real.exp (μ / 4 * (((R : ℝ) + 1) * L +
      Fintype.card ι))) * X * (L : ℝ) ^ 2 * (2 * Fintype.card ι *
      layerSumConst (Fintype.card ι) L (r / 4 / 2))) * (L : ℝ) ^ (p - 1).natAbs *
      layerSumConst (Fintype.card ι) L (r / 64) := by
    intro X KQ cC μ r R hX hKQ hcC0
    have h1 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
    have h2 := layerSumConst_nonneg (Fintype.card ι) L (r / 2)
    have h3 := layerSumConst_nonneg (Fintype.card ι) L (r / 4 / 2)
    have h4 := layerSumConst_nonneg (Fintype.card ι) L (r / 64)
    positivity
  refine ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    C₁, C₂, lam₀, ϱ₀, ε₂, ν₁, hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK, hεK, hK₀', hcg', hcK',
    hlam', hlamK', hϱK', hεK', hC₁, hC₂, hlam₀, hε₂,
    fun N K _ k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ h12 hϱ' hϱA hϱA₂ hϱA₃ hsep F hF U ε hε hεε
      hεε' hU R hR σ hσ hcond ν hν hνl hνK hθ hνl' hνK' hcondν Q q₂ KQ hq₂ hKQ hB1 hB2a hB2b E e he
      hH hE1 hβe hβe' t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁
      hδ₂ hδ ν' hν' hν't hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64 hN₁ hϱ₀ hεε₂
          εJ hεJ hJ ↦ ?_⟩
  have h66 := H66 N K k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ h12 hϱ' hϱA hϱA₂ hϱA₃ hsep F hF U ε hε
    hεε hεε' hU R hR σ hσ hcond ν hν hνl hνK hθ hνl' hνK' hcondν Q q₂ KQ hq₂ hKQ hB1 hB2a hB2b E e
    he hH hE1 hβe hβe' t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁
    hδ₂ hδ ν' hν' hν't hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64
  have hθ0 : 0 < Real.log L / (ϱ - 1) :=
    div_pos (Real.log_pos hL1) (by linarith only [hϱK, hϱ])
  have hr0 : 0 ≤ min (μ / 8) (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 *
      a₀))) / 2) / 32 := by
    linarith only [hθ0, h3θ]
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun j hj hjk x hx y hy ↦ (mul_le_mul_of_nonneg_right hϱ₀
      (pow_nonneg (Nat.cast_nonneg L) j)).trans_lt (hsep j hj hjk x hx y hy)
  have hcC0 := hcC cC δ₁ δ₂ ε hc
  intro T F₀ Gt r CG CGt hr₀l c₀
  have hF₀' : 0 ≤ F₀ := hF₀ t μ σ ν q₂ KQ R hKQ
  have hX : 0 ≤ 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hcp) (layerSumConst_nonneg _ _ _)) hF₀'
  have hCG0 : 0 ≤ CG := hCG F₀ (μ / 4) (r / 64) hF₀'
  have hCGt0 : 0 ≤ CGt := hCGt _ KQ cC μ r R hX hKQ hcC0
  have hT1 : ∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ),
      r / 32 ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ f ⟨l', Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            B * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ (T⁻¹ *ᵥ f) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CG * B * layerScale L k Ω x ^ (p - 1 + 2) *
              Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) c₀)) :=
    fun f B r₁ hr hf x ν ↦ ((h66.2 (p - 1) hp c₀ f B r₁ hr hf x ν).1).1
  have hT2 : ∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ),
      r / 32 ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ f ⟨l', Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            B * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ (Gt *ᵥ f) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CGt * B * layerScale L k Ω x ^ (p - 1 + 2) *
              Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) c₀)) :=
    fun f B r₁ hr hf x ν ↦ ((h66.2 (p - 1) hp c₀ f B r₁ hr hf x ν).2).1
  exact ⟨HN N K k Ω hgeom hkK hM' hN₁ hsep₀ o ho ho' F hF U ε hε hεε₂ hU εJ hεJ hJ c₀ T⁻¹ CG
      (r / 32) hCG0 hr0 hr₀l hT1,
    HN N K k Ω hgeom hkK hM' hN₁ hsep₀ o ho ho' F hF U ε hε hεε₂ hU εJ hεJ hJ c₀ Gt CGt
      (r / 32) hCGt0 hr0 hr₀l hT2⟩

open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_rows`, jointly**: at the
data of `exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows_contourFrame_const_univ` (the
contour frames, the constant domains, the flat field, the line-sum rows, `E = 0`, `ε = ε_J = 0`,
`μ ≤ 256 λ₀` with `λ₀` the largest rate of the gradient class) all the hypotheses hold together,
`θ₀ = θ = 0 ≤ 1/2` included; the conclusion's first conjunct is stated: every solution of
`u = s + Θ₀ u` with the weighted bounds of `s` and `D s` at the rate `r/32` has
`‖(D u)(z, ξ)‖ ≤ (A₁ + A) ℓ(z)^{p-1} e^{-(r/32) D(z, c₀)}`.
Exercises: (i) premise satisfiability only. At the flat field the background is critical and the
bound is not exercised; the smallness of `q₂`, `e`, `ε`, `ε_J`, `t`, `μ` and `r`, the size of `ϱ`
and of the volume are regime-dependent. -/
theorem exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_rows_contourFrame_const_univ
    [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) [Nonempty ι] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) (p : ℤ) (hp : (p - 1).natAbs ≤ 3) :
    ∃ ν₀ : ℕ, ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → 12 * L + 2 ≤ N → ∀ (k : ℕ) (o : List ι),
      o.Nodup → (∀ μ, μ ∈ o) → ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      let T := multiscaleOneFormOperator univ L k (fun _ ↦ univ)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
          (cellKernelMatrix L k (fun _ ↦ univ) (fun c x ↦ contourFrame _ L N k F
            (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
            (layer k (fun _ ↦ univ) c) x
            (selfAdjoint.adjointColour b τ hτ hb)))
          (levelLineSumMatrix univ o L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) a +
        (0 : Matrix (((ι → ZMod (towerSize L N k)) × ι) × κ)
          (((ι → ZMod (towerSize L N k)) × ι) × κ) ℂ).submatrix Subtype.val Subtype.val
      ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ c₀ : ι → ZMod (towerSize L N k),
      (∀ (u s : (ι → ZMod (towerSize L N k)) × κ → ℂ) (A A₁ : ℝ),
      u = s + (fun w : (ι → ZMod (towerSize L N k)) × κ ↦
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ)
                (fun c z ↦ contourFrame _ L N k F
                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                      (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
              fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                  (cellKernelMatrix L k (fun _ ↦ univ)
                      (fun c z ↦ contourFrame _ L N k F
                          (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                            (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb)))
                              a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ
                      (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                    torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ
                  (torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) *ᵥ
                    ((multiscaleOperator L k (fun _ ↦ univ)
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                            ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                        (cellKernelMatrix L k (fun _ ↦ univ)
                            (fun c z ↦ contourFrame _ L N k F
                                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                  (layer k (fun _ ↦ univ) c) z
                                    (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                        (multiscaleLandauProjection univ L k (fun _ ↦ univ)
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                            (cellKernelMatrix L k (fun _ ↦ univ)
                                (fun c z ↦ contourFrame _ L N k F
                                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                      (layer k (fun _ ↦ univ) c) z
                                        (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
                              fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ)
                (fun c z ↦ contourFrame _ L N k F
                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                      (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
              fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                  (cellKernelMatrix L k (fun _ ↦ univ)
                      (fun c z ↦ contourFrame _ L N k F
                          (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                            (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb)))
                              a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ
                      (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                    torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ
                  fun l' ↦ (T⁻¹ *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ ↦
                    ((torusHessianMatrix b τ
                          (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                        torusDiffMatrix
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) *ᵥ
                      ((multiscaleOperator L k (fun _ ↦ univ)
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                          (cellKernelMatrix L k (fun _ ↦ univ)
                              (fun c z ↦ contourFrame _ L N k F
                                  (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                    (layer k (fun _ ↦ univ) c) z
                                      (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                                  ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                              (cellKernelMatrix L k (fun _ ↦ univ)
                                  (fun c z ↦ contourFrame _ L N k F
                                      (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                        (layer k (fun _ ↦ univ) c) z
                                          (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
                                fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k (fun _ ↦ univ) y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) y c₀))) →
      (∀ (y : ι → ZMod (towerSize L N k)) (ξ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) *ᵥ s) (y, ξ)‖ ≤
          A₁ * layerScale L k (fun _ ↦ univ) y ^ (p - 1) *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) y c₀))) →
      ∀ (z : ι → ZMod (towerSize L N k)) (ξ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) *ᵥ u) (z, ξ)‖ ≤
          (A₁ + A) * layerScale L k (fun _ ↦ univ) z ^ (p - 1) *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) z c₀))) := by
  by_contra hne₀
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ :=
    ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  have hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖ := fun u ↦ by
    rw [hCρdef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) (selfAdjoint.adjointColour b τ hτ hb)
      hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    C₁, C₂, lam₀, ϱ₀, ε₂, ν₁, hK₀, -, hδ, -, hcK, hlam, hlamK, -, hεK, hK₀', -, hcK', hlam', hlamK',
    -, hεK', -, -, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_rows b hτ hτs hb proj hproj hγ hε₀ hC hCρ
      hρ hL ha p hp
  apply hne₀
  refine ⟨max ν₀ ν₁, fun N _ hN₀₁ h12N k o ho ho' F hF ↦ ?_⟩
  intro T
  by_contra hne
  have hN : ν₀ ≤ N := (le_max_left _ _).trans hN₀₁
  have hN₁ : ν₁ ≤ N := (le_max_right _ _).trans hN₀₁
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L N k := ⟨N, towerSize_eq k⟩
  have h4 : 4 ≤ N := by omega
  have h4L : 4 * L ^ k ≤ towerSize L N k := by
    rw [towerSize_eq]
    exact (Nat.mul_comm 4 (L ^ k)).le.trans (Nat.mul_le_mul_left _ h4)
  have hn : 12 * L ^ (k + 1) + 2 ≤ towerSize L N k := by
    have h1 : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 := Nat.mul_le_mul_left (L ^ k) h12N
    rw [towerSize_eq, pow_succ]
    nlinarith
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hd' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hd
  have hL1' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hlog : 0 < Real.log L := Real.log_pos hL1'
  have hm : 0 < min (min lam lam') (min lamK lamK') :=
    lt_min (lt_min hlam hlam') (lt_min hlamK hlamK')
  obtain ⟨ν, hν, hνl₀, hνK₀, hθ₂, hcond₂⟩ := Multiscale.exists_rate_of_one_add_le hd hL1'
    (lt_min hlam hlam') (lt_min hlamK hlamK')
    (ϱ := 1 + 16 * Fintype.card ι * Real.log L / min (min lam lam') (min lamK lamK')) le_rfl
  have hνl : 4 * ν ≤ lam := hνl₀.trans (min_le_left _ _)
  have hνl' : 4 * ν ≤ lam' := hνl₀.trans (min_le_right _ _)
  have hνK : 4 * ν ≤ lamK := hνK₀.trans (min_le_left _ _)
  have hνK' : 4 * ν ≤ lamK' := hνK₀.trans (min_le_right _ _)
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hK4 : (0 : ℝ) < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  have hK4' : (0 : ℝ) < (4 * K₀')⁻¹ := inv_pos.2 (by positivity)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = Real.exp (2 * Fintype.card ι * ν) *
      (2 * Fintype.card ι + 2 / ν) := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = (√(2 * a * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((ν + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  obtain ⟨m₁', hm₁'⟩ : ∃ m₁' : ℝ, m₁' = (√(2 * a * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((ν + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K' * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    positivity
  have hm₁0 : 0 ≤ m₁ := by
    rw [hm₁]
    positivity
  have hm₁0' : 0 ≤ m₁' := by
    rw [hm₁']
    positivity
  have hC1 : 0 < 2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
      (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹) := by positivity
  have hC1' : 0 < 2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
      (Cρ * 0) + c₁ * (m₁' + (4 * K₀')⁻¹) := by positivity
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = min (min (1 / 2) (ν / 2)) (min ((4 * K₀)⁻¹ /
      (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
        (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹)))) ((4 * K₀')⁻¹ /
      (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
        (Cρ * 0) + c₁ * (m₁' + (4 * K₀')⁻¹))))) := ⟨_, rfl⟩
  have ht : 0 < t := by
    rw [ht_def]
    exact lt_min (lt_min (by norm_num) (half_pos hν))
      (lt_min (div_pos hK4 (by positivity)) (div_pos hK4' (by positivity)))
  have ht1 : t ≤ 1 / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have htν : t ≤ ν / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have htB : t ≤ (4 * K₀)⁻¹ / (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹))) := by
    rw [ht_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have htB' : t ≤ (4 * K₀')⁻¹ / (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * 0) + c₁ * (m₁' + (4 * K₀')⁻¹))) := by
    rw [ht_def]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have he₀ : (L : ℝ) * √(Fintype.card κ) * 0 *
      Real.exp (2 * ν * ((((Fintype.card ι + 1 : ℕ) : ℝ)) * L + 2 * Fintype.card ι)) *
        layerSumConst (Fintype.card ι) L ν ≤ (4 * K₀)⁻¹ := by
    rw [mul_zero, zero_mul, zero_mul]
    exact hK4.le
  have he₀' : (L : ℝ) * √(Fintype.card κ) * 0 *
      Real.exp (2 * ν * ((((Fintype.card ι + 1 : ℕ) : ℝ)) * L + 2 * Fintype.card ι)) *
        layerSumConst (Fintype.card ι) L ν ≤ (4 * K₀')⁻¹ := by
    rw [mul_zero, zero_mul, zero_mul]
    exact hK4'.le
  have hbud := conjugationBudget_le_of_le (Nat.cast_nonneg (Fintype.card ι))
    (sq_nonneg (L : ℝ)) hCρ hc₁0 le_rfl he₀ ht.le (ht1.trans (by norm_num)) hC1 htB
  have hbud' := conjugationBudget_le_of_le (Nat.cast_nonneg (Fintype.card ι))
    (sq_nonneg (L : ℝ)) hCρ hc₁0 le_rfl he₀' ht.le (ht1.trans (by norm_num)) hC1' htB'
  rw [hc₁, hm₁] at hbud
  rw [hc₁, hm₁'] at hbud'
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (min (δ / 8) (256 * lam₀)) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht (lt_min (by positivity) (by positivity))
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμ8 : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hμl : μ ≤ 256 * lam₀ := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hν' : 0 < t / 2 := half_pos ht
  have h4ν' : 0 < 4 * (t / 2) := by positivity
  have hκνpos := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  have hκν'pos := layerSumConst_pos (Fintype.card ι) L (by omega) hν'
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)))) := ⟨_, rfl⟩
  obtain ⟨δ₂, hδ₂⟩ : ∃ δ₂ : ℝ, δ₂ = 0 * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) := ⟨_, rfl⟩
  have hδ : δ₁ + δ₂ < 1 := by
    rw [hδ₁, hδ₂]
    norm_num
  have hδpos : 0 < 1 - (δ₁ + δ₂) := by linarith only [hδ]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact mul_pos two_pos (mul_pos (by positivity) (pow_pos (inv_pos.2 hδpos) 2))
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hy₀pos : 0 < y₀ := by
    rw [hy₀]
    positivity
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have ha₀pos : 0 < a₀ := by
    rw [ha₀]
    positivity
  obtain ⟨tC, htC⟩ : ∃ tC : ℝ,
      tC = min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) := ⟨_, rfl⟩
  have htCpos : 0 < tC := by
    rw [htC]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨r₀, hr₀_def⟩ : ∃ r₀ : ℝ, r₀ = min (μ / 8) (tC / 2) := ⟨_, rfl⟩
  have hr₀ : 0 < r₀ := by
    rw [hr₀_def]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨ϱ, hϱ_def⟩ : ∃ ϱ : ℝ, ϱ = max ϱ₀ (max ϱK (max ϱK' (max (1 + 16 * Fintype.card ι *
      Real.log L /
      min (min lam lam') (min lamK lamK')) (max (1 + 32 * Fintype.card ι * Real.log L / μ)
        (max (1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)))
          (max (2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)
            (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
              (max (4 * Fintype.card ι * (L : ℝ))
                (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
                  (max (1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2))
                    (1 + 256 * (Fintype.card ι + 1) * Real.log L / r₀))))))))))) := ⟨_, rfl⟩
  have hall : ϱ₀ ≤ ϱ ∧ ϱK ≤ ϱ ∧ ϱK' ≤ ϱ ∧
      1 + 16 * Fintype.card ι * Real.log L / min (min lam lam') (min lamK lamK') ≤ ϱ ∧
      1 + 32 * Fintype.card ι * Real.log L / μ ≤ ϱ ∧
      1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)) ≤ ϱ ∧
      2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L ≤ ϱ ∧
      2 * Fintype.card ι * ((L : ℝ) + 2) + 3 ≤ ϱ ∧ 4 * Fintype.card ι * (L : ℝ) ≤ ϱ ∧
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ ∧
      1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2) ≤ ϱ ∧
      1 + 256 * (Fintype.card ι + 1) * Real.log L / r₀ ≤ ϱ := by
    rw [hϱ_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [le_max_iff, le_refl, true_or, or_true]
  obtain ⟨hϱ₀ϱ, hϱK1, hϱK3, hϱ₂, hϱμ32, hϱμ, hϱR, hϱ5, hϱA₂, hϱA₃, hϱθ, hϱr⟩ := hall
  have hϱA : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ := by linarith only [hϱ5]
  have hϱ₂1 : 0 < 16 * (Fintype.card ι : ℝ) * Real.log L / min (min lam lam') (min lamK lamK') :=
    div_pos (by positivity) hm
  have hθ : Real.log L / (ϱ - 1) ≤ ν :=
    (div_le_div_of_nonneg_left hlog.le (by linarith only [hϱ₂1]) (by linarith only [hϱ₂])).trans hθ₂
  have hcondν : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) :=
    hcond₂.trans (mul_le_mul_of_nonneg_left (by linarith only [hϱ₂]) (by positivity))
  have hdl : 0 ≤ Fintype.card ι * Real.log L / μ :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog.le) hμ.le
  have hϱμ16 : 1 + 16 * Fintype.card ι * Real.log L / μ ≤ ϱ := by
    have e16 : 16 * (Fintype.card ι : ℝ) * Real.log L / μ =
        16 * (Fintype.card ι * Real.log L / μ) := by ring
    have e32 : 32 * (Fintype.card ι : ℝ) * Real.log L / μ =
        32 * (Fintype.card ι * Real.log L / μ) := by ring
    rw [e16]
    rw [e32] at hϱμ32
    linarith only [hϱμ32, hdl]
  have hcond8 : 2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) := by
    have h1 : 32 * (Fintype.card ι : ℝ) * Real.log L / μ ≤ ϱ - 1 := by linarith only [hϱμ32]
    have h2 : 32 * (Fintype.card ι : ℝ) * Real.log L ≤ (ϱ - 1) * μ := (div_le_iff₀ hμ).1 h1
    linarith only [h2]
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1' hμ hϱμ16
  have hcond' : 2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) := by
    have h := (Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1' h4ν' hϱμ).2
    have e4 : 4 * (t / 2) / 4 / 2 = t / 2 / 2 := by ring
    rwa [e4] at h
  have hϱ1 : 0 < ϱ - 1 := by linarith only [hϱ₂, hϱ₂1]
  have hθC : |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤ tC / 2 := by
    have hs : 0 < tC / 2 := half_pos htCpos
    have h1 : (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L ≤ tC / 2 * (ϱ - 1) := by
      have h2 := (div_le_iff₀ hs).1 (show (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L /
        (tC / 2) ≤ ϱ - 1 by linarith only [hϱθ])
      linarith only [h2]
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hlog.le).trans h1
  have hr8 : 256 * (Fintype.card ι + 1) * Real.log L ≤ (ϱ - 1) * r₀ :=
    (div_le_iff₀ hr₀).1 (by linarith only [hϱr])
  have hdlog : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog.le
  have hθH : 8 * (Real.log L / (ϱ - 1)) ≤ r₀ := by
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    linarith only [hr8, hdlog, hlog]
  have hcondH : 2 * Fintype.card ι * Real.log L ≤ r₀ / 2 / 2 * (ϱ - 1) := by
    linarith only [hr8, hlog, hdlog]
  have hθG : 8 * (Real.log L / (ϱ - 1)) ≤ r₀ / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    linarith only [hr8, hdlog, hlog]
  have hcondG : 2 * Fintype.card ι * Real.log L ≤ r₀ / 4 / 2 / 2 * (ϱ - 1) := by
    linarith only [hr8, hlog, hdlog]
  have h3θ : 3 * (Real.log L / (ϱ - 1)) ≤ r₀ / 64 := by
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    linarith only [hr8, hdlog, hlog]
  have h64 : 2 * Fintype.card ι * Real.log L ≤ r₀ / 64 / 2 * (ϱ - 1) := by
    linarith only [hr8, hlog, hdlog]
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ
  have h0 : ∀ b : (ι → ZMod (towerSize L N k)) × ι,
      euclideanField (0 : ((ι → ZMod (towerSize L N k)) × ι) × κ → ℂ) b = 0 := fun b ↦ by
    rw [euclideanField]
    exact WithLp.toLp_zero 2
  rw [htC] at hθC hr₀_def
  rw [hr₀_def] at hθH hcondH hθG hcondG h3θ h64
  have h1 : (fun l ↦ (MonoidHom.id (unitary B))
      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) = 1 := rfl
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k))) proj 1
        (fun l ↦ (MonoidHom.id (unitary B))
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) l‖ ≤
        0 / layerScale L k (fun _ ↦ univ) l.site ^ 3 := fun l ↦ by
    rw [h1, current_one, norm_zero]
    exact div_nonneg le_rfl (pow_nonneg (layerScale_pos hL1 _).le 3)
  have hrl : min (μ / 8) (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) / 2)
      / 32 ≤ lam₀ := by
    have h := min_le_left (μ / 8)
      (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) / 2)
    linarith only [h, hμl]
  have hr32 : 0 < min (μ / 8) (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) / 2)
      / 32 := by
    rw [← hr₀_def]
    exact div_pos hr₀ (by norm_num)
  have hθz : ∀ X : ℝ, C₁ * 0 + C₂ * 0 ^ 2 * X ≤ 1 / 2 := fun X ↦ by norm_num
  refine hne ⟨_, hr32, fun c₀ ↦ ?_⟩
  have key := H N k k (fun _ ↦ univ) o hgeom le_rfl (Nat.zero_le _) h4L hN ho ho' ϱ hϱK1 hn hϱK3 hϱA
    hϱA₂ hϱA₃ hsep F hF 1 0 le_rfl hεK.le hεK'.le
    (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) (Fintype.card ι + 1) hϱR ν hν hcondν
    ν hν hνl hνK hθ hνl' hνK' hcondν
    (levelLineSumMatrix univ o L k (fun _ ↦ univ)
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) 0 1
    le_rfl zero_le_one
    (fun c b h ↦ levelLineSumMatrix_block_eq_zero_of_lt_dist o hgeom _ c b (by
      push_cast at h
      exact h))
    (fun c ↦ ⟨1, fun w ↦ by simp⟩) (fun c b ↦ norm_levelLineSumMatrix_block_le o _ c b) 0 0
    le_rfl isHermitian_zero
    (fun w b ↦ by
      rw [zero_mulVec, h0 b, norm_zero]
      exact mul_nonneg (div_nonneg le_rfl (sq_nonneg _))
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    (by simpa using hK4.le) (by simpa using hK4'.le) t ht.le ht1 htν hbud hbud' μ hμ hμt
    (by linarith only [hμ8]) (by linarith only [hμt, htν]) hθμ hcondμ (by norm_num) hcond8 δ₁ δ₂
    hδ₁ hδ₂ hδ (t / 2) hν'
    (by linarith only []) hcond' c y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64
    hN₁ hϱ₀ϱ hε₂.le 0 le_rfl hJ hrl c₀
  exact key.1 (hθz _)

end ClassColumns

end LatticeGauge

namespace LatticeGauge.Multiscale

open scoped ComplexOrder Real

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

open scoped Matrix.Norms.L2Operator in
/-- Said first: a REDUCTION to the numeric regime of the class theorem
`IsUniformAveragingFrame.exists_norm_grad_gaugeDefect_conjTranspose_column_le` (the rates `ν`, `t`,
`μ`, the budgets, the bootstrap smallness, `δ₁ + δ₂ < 1`, the counting and rate conditions in the
separation, `r₃/32 ≤ λ₀`: regime-dependent; all of them are discharged together, for every
`ε ≤ ε_*`, in the proof of `exists_rate_norm_grad_gaugeDefect_conjTranspose_column_le`); the
print's averages (3.15) at the contour family are read as the carrier's tower block-sum averages (a
READING of `Q_j(U)` of T. Bałaban, CMP 99 (1985), 389); all links of the torus stand in the place of
a domain with Dirichlet conditions (p. 417) and the plaquette bound in the place of (3.35); `L ≥ 3`;
the regime fixes `R = 2 (d + 1) L`, `σ = ν`, `ν' = t/2` and `e = c_H ε`.

**The covariant differences of the columns of the adjoint gauge defect on the density kernel at the
print's objects** (the gradient form of
`exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le_of_plaquette`, with the same
constants except `C_W` and `λ₀`, the constant and the largest rate of the covariant differences of
`𝒲ᴴ`): under the hypotheses of the value form, for every rate `λ ≤ r₃/32`, every bond-colour `c`,
every site `z` and every direction `ν`,
`‖(D 𝒲ᴴ H_m e_c)(z, ν)‖ ≤ C_W ε_J K_H e^{(r₃/4) d} (L^{j(c)})^{-d} ℓ(z)⁻² e^{-λ D(z, a_c)}`,
`H_m = H(T_c⁻¹) diag(L^{j})`, `T_c = G⁻¹(Qb) + Δ'`, `a_c` the anchor of the bond of `c`. Proof: as
the value form, with the class theorem above in the place of the value class. -/
theorem exists_norm_grad_gaugeDefect_conjTranspose_column_le_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Cρ KQ cH : ℝ, 0 ≤ Cρ ∧ 0 ≤ KQ ∧ 0 ≤ cH ∧
    ∃ K₃ c_p₃ δ₃ c_g₃ c_K₃ lam₃ lamK₃ K₃' c_g₃' c_K₃' lam₃' lamK₃' CW lamW : ℝ,
    0 < K₃ ∧ 0 ≤ c_p₃ ∧ 0 < δ₃ ∧ 0 ≤ c_g₃ ∧ 0 ≤ c_K₃ ∧ 0 < lam₃ ∧ 0 < lamK₃ ∧ 0 < K₃' ∧
    0 ≤ c_g₃' ∧ 0 ≤ c_K₃' ∧ 0 < lam₃' ∧ 0 < lamK₃' ∧ 0 ≤ CW ∧ 0 < lamW ∧
    ∀ q₂ : ℝ, 0 < q₂ → ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam₃ → 4 * ν ≤ lamK₃ → 4 * ν ≤ lam₃' → 4 * ν ≤ lamK₃' →
      Real.log L / (ϱ - 1) ≤ ν → 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * (cH * ε) ≤ (4 * K₃)⁻¹ →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * (cH * ε) ≤ (4 * K₃')⁻¹ →
      ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
              (c_g₃ * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K₃ * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * (cH * ε) * Real.exp (2 * ν * (((2 * (Fintype.card ι + 1)
                  * L : ℕ) : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₃)⁻¹ / 4 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
              (c_g₃' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K₃' * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * (cH * ε) * Real.exp (2 * ν * (((2 * (Fintype.card ι + 1)
                  * L : ℕ) : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₃')⁻¹ / 4 →
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ₃ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p₃ * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * (cH * ε)) *
            Real.exp (μ / 4 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L + 2
                * Fintype.card ι))) ≤ 1 / 2 →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) →
      ∀ δ₁ δ₂ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)))) →
      δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) → δ₁ + δ₂ < 1 →
      2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) →
      ∀ cC y₀ a₃ : ℝ,
      cC = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) →
      y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp (((t / 2) + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
            + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) →
      a₃ = 2 * (4 * K₃') * Real.exp (2 * Fintype.card ι * t) *
        layerSumConst (Fintype.card ι) L (t / 2) →
      |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤
        min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₃))) / 2 →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₃))) / 2) →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₃))) / 2) / 2 / 2
              * (ϱ - 1) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      let F₃ : ℝ := 1 + √(Fintype.card ι) * (2 / (4 * K₃)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                  + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι))) +
            c_p₃ * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K₃ * layerSumConst (Fintype.card ι) L ν) *
            (c_g₃ * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      let r₃ : ℝ := min (μ / 8) (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2
          * a₃))) / 2)
      let KH : ℝ := 2 * c_p₃ * layerSumConst (Fintype.card ι) L (μ / 4) * F₃ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
              + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (r₃ / 2))
      r₃ / 32 ≤ lamW →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ lam : ℝ, lam ≤ r₃ / 32 → ∀ (c₁ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L
          k Ω × κ) (z : ι → ZMod (towerSize L N K)) (ν₁ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun b' ↦
            ((constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c
                    z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix
                  id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                  (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
                Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) (z, ν₁)‖ ≤
          CW * εJ * (KH * Real.exp (r₃ / 4 * Fintype.card ι) *
            (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) * layerScale L k Ω z ^ (-2 : ℤ) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z
              (if layer k Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
                else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hL2 : 2 ≤ L := by omega
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hd' : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  refine (hΦ.exists_norm_grad_gaugeDefect_conjTranspose_column_le b
    (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hCad hρ hL2
    ha).elim fun K₃ h ↦ h.elim fun c_p₃ h ↦ h.elim fun δ₃ h ↦ h.elim fun c_g₃ h ↦
      h.elim fun c_K₃ h ↦ h.elim fun lam₃ h ↦ h.elim fun lamK₃ h ↦ h.elim fun ϱK h ↦
      h.elim fun εK h ↦ h.elim fun ν₀ h ↦ h.elim fun K₃' h ↦ h.elim fun c_g₃' h ↦
      h.elim fun c_K₃' h ↦ h.elim fun lam₃' h ↦ h.elim fun lamK₃' h ↦ h.elim fun ϱK' h ↦
      h.elim fun εK' h ↦ h.elim fun CW h ↦ h.elim fun lamW h ↦ h.elim fun ϱW h ↦
      h.elim fun εW h ↦ h.elim fun νW hTc ↦ ?_
  refine (exists_towerLevelLineSum_rows_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL ha).elim
    fun KQ h ↦ h.elim fun _CΞ hQc ↦ ?_
  have hKQ := hQc.1
  have H7 := hQc.2.2
  refine ⟨4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖, KQ,
    4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))), hCad, hKQ, by positivity,
    K₃, c_p₃, δ₃, c_g₃, c_K₃, lam₃, lamK₃, K₃', c_g₃', c_K₃', lam₃', lamK₃', CW, lamW,
    hTc.1, hTc.2.1, hTc.2.2.1, hTc.2.2.2.1, hTc.2.2.2.2.1, hTc.2.2.2.2.2.1, hTc.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have hϱK := hTc.2.2.2.2.2.2.2.1
  have hεK := hTc.2.2.2.2.2.2.2.2.1
  have hϱK' := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hεK' := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hεW := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have HW := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  intro q₂ hq₂
  refine (H7 q₂ hq₂).elim fun α₁ h ↦ h.elim fun ϱ₂ h ↦ h.elim fun ν₂ h7 ↦ ?_
  have hα₁ := h7.1
  have H7q := h7.2
  refine ⟨min (min εK εK') (min εW α₁),
    max (max (max ϱK ϱK') (max ϱW ϱ₂)) (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
      (max (4 * Fintype.card ι * (L : ℝ)) (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
        (2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)))),
    max (max ν₀ νW) (max ν₂ (12 * L + 16 * Fintype.card ι + 16)),
    lt_min (lt_min hεK hεK') (lt_min hεW hα₁), ?_⟩
  intro N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW ν hν hνl hνK hνl' hνK' hθ hcondν hβe hβe'
    t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁ hδ₂ hδ hcond' cC y₀
    a₃ hc hy₀ ha₃ hθC hθH hcondH εJ hεJ hJ F₃ r₃ KH hrW Qb hQb lam hlam c₁ z ν₁
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs
  obtain ⟨⟨⟨hϱK1, hϱK'1⟩, ⟨hϱW1, hϱ₂1⟩⟩, hϱA5, hϱA₂, hϱA₃, hϱR⟩ := hϱ
  obtain ⟨⟨hN₀, hNW⟩, ⟨hN₂, hN12⟩⟩ := hN
  obtain ⟨⟨hεK1, hεK'1⟩, ⟨hεW1, hα₁1⟩⟩ := hεs
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN12
  have hϱA : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ := by linarith only [hϱA5]
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hα₁1 (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₂1 hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 Qb hQb
  have hR2 : (2 : ℝ) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    have h2 : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
      rw [mul_assoc]
      omega
    exact_mod_cast h2
  have h4L : 4 * (L : ℝ) ≤ ϱ :=
    (mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 4 * Fintype.card ι by linarith only [hd'])
      (Nat.cast_nonneg L)).trans hϱA₂
  have he : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) * ε := mul_nonneg (by positivity) hε0
  have hE1 : ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (x : (ι → ZMod (towerSize L N K)) × ι),
      ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ v) x‖ ≤
        4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) * ε / layerScale L k Ω x.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 x.1 : ℝ) ≤
              ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * layerScale L k Ω x.1},
            ‖euclideanField v b'.1‖ := fun v x ↦
    (norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette L k Ω b τ htr hb W
      (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) hε0 (by omega) hgeom.nested hsep h4L hR2
      hW v x).trans_eq (by ring)
  have hW' := HW N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 hN₀ (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK1 hV.2.2.2 hϱK'1 hϱA hϱA₂ hϱA₃ hsep contourFamily
    isContourChoice_contourFamily W ε hε0 hεK1 hεK'1 hW (2 * (Fintype.card ι + 1) * L) hϱR ν hν
    hcondν ν hν hνl hνK hθ hνl' hνK' hcondν Qb q₂ KQ hq₂.le hKQ Hc.1 Hc.2.1 Hc.2.2.1
    (hessianCurlDefect b τ htr hb W) _ he (isHermitian_hessianCurlDefect b τ htr hb W) hE1 hβe
    hβe' t ht.le ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁ hδ₂ hδ
    (t / 2) (half_pos ht) (le_of_eq (by ring)) hcond' cC y₀ a₃ hc hy₀ ha₃ hθC hθH hcondH hNW
    hϱW1 hεW1 εJ hεJ hJ hrW
  have hg : ∀ r' : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ, (Pi.single c₁
      1 : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) r' ≠ 0 → r'.1 =
          c₁.1 := by
    intro r' hr'
    by_contra hne
    exact hr' (Pi.single_eq_of_ne (fun h ↦ hne (congrArg Prod.fst h)) 1)
  have h1 := hW' c₁.1 (Pi.single c₁ 1) hg z ν₁
  have hs : √(∑ r', ‖(Pi.single c₁ 1 : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k
      Ω × κ → ℂ) r'‖ ^ 2) = 1 := by
    rw [Fintype.sum_eq_single c₁ fun r' hr' ↦ by simp [Pi.single_eq_of_ne hr']]
    simp
  have hX := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (Real.exp_pos _)
  rw [hs, mul_one] at hX
  refine h1.trans (le_of_eq_of_le (by rw [hs, mul_one])
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hlam
      (layerDist_nonneg (Nat.cast_nonneg L) _ _)))) hX))

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35); `L ≥ 3`; the current is bounded by `ε_J ℓ⁻³` as in the class of rows.

**The covariant differences of the columns of the adjoint gauge defect on the density kernel at the
print's objects, with the rate and the constants chosen before the plaquette constant** (the
gradient form of `exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le`): for `L ≥ 3`
and `a > 0` there is `μ₀ > 0` such that for every rate `0 < μ ≤ μ₀` there are `C_B ≥ 0`, `ε_* > 0`,
`ϱ_*` and `ν_*`, depending on `d`, `L`, `a`, `μ` and the colour algebra with `b`, `τ`, `proj`,
bound before the volume, the depth, the geometry, the separation and the background, such that on
every multiscale geometry `(k, Ω)` of the tower torus with `k ≤ K`, `N ≥ ν_*`, separated at
`ϱ ≥ ϱ_*`, at every background `W` with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at
most `ε_J ℓ⁻³`, with `Qb` the print's averages on the bonds of the levels, for every bond-colour
`c`, site `z` and direction `ν`:
`‖(D 𝒲ᴴ H_m e_c)(z, ν)‖ ≤ C_B ε_J (L^{j(c)})^{-d} ℓ(z)⁻² e^{-(μ/256) D(z, a_c)}`,
`H_m = H(T_c⁻¹) diag(L^{j})`, `T_c = G⁻¹(Qb) + Δ'`, `a_c` the anchor of the bond of `c`. Proof:
`exists_norm_grad_gaugeDefect_conjTranspose_column_le_of_plaquette` with its regime discharged as
in the value form (`μ ≤ 4 t_*`: the rate of the class is `μ / 8` for every `ε ≤ ε_*`;
`μ ≤ 256 λ₀`), and its constant at `c(ε) ≤ c_*` and the rate `μ / 8`
(`le_mul_mul_of_rate_eq_of_le`). -/
theorem exists_rate_norm_grad_gaugeDefect_conjTranspose_column_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ CB εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ CB ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ (c₁ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L
          k Ω × κ) (z : ι → ZMod (towerSize L N K)) (ν₁ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun b' ↦
            ((constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c
                    z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix
                  id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                  (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
                Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) (z, ν₁)‖ ≤
          CB * εJ * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            layerScale L k Ω z ^ (-2 : ℤ) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z
              (if layer k Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
                else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1n : 1 ≤ L := by omega
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  refine (exists_norm_grad_gaugeDefect_conjTranspose_column_le_of_plaquette b τ htr hb
    (ι := ι) hL ha proj hproj).elim fun Cρ h ↦ h.elim fun KQ h ↦ h.elim fun cH hX ↦ ?_
  have hCρ := hX.1
  have hKQ := hX.2.1
  have hcH := hX.2.2.1
  refine hX.2.2.2.elim fun K₃ h ↦ h.elim fun c_p₃ h ↦ h.elim fun δ₃ h ↦ h.elim fun c_g₃ h ↦
    h.elim fun c_K₃ h ↦ h.elim fun lam₃ h ↦ h.elim fun lamK₃ h ↦ h.elim fun K₃' h ↦
    h.elim fun c_g₃' h ↦ h.elim fun c_K₃' h ↦ h.elim fun lam₃' h ↦ h.elim fun lamK₃' h ↦
    h.elim fun CW h ↦ h.elim fun lamW hY ↦ ?_
  have hK₃ := hY.1
  have hcp := hY.2.1
  have hδ₃ := hY.2.2.1
  have hcg := hY.2.2.2.1
  have hcK := hY.2.2.2.2.1
  have hlam := hY.2.2.2.2.2.1
  have hlamK := hY.2.2.2.2.2.2.1
  have hK₃' := hY.2.2.2.2.2.2.2.1
  have hcg' := hY.2.2.2.2.2.2.2.2.1
  have hcK' := hY.2.2.2.2.2.2.2.2.2.1
  have hlam' := hY.2.2.2.2.2.2.2.2.2.2.1
  have hlamK' := hY.2.2.2.2.2.2.2.2.2.2.2.1
  have hCW := hY.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlamW := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have H := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨ν, ϱν, hν, hνl, hνK, hϱν1, Hν⟩ :=
    exists_rate_forall_log_div_sub_one_le hd hL1 (lt_min hlam hlam') (lt_min hlamK hlamK')
  have hK4 : 0 < min (4 * K₃)⁻¹ (4 * K₃')⁻¹ :=
    lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκν' := layerSumConst_pos (Fintype.card ι) L hL1n hν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν Cρ
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH (le_refl (0 : ℝ))
    hqr
  refine (H q₂ hq₂).elim fun εP h ↦ h.elim fun ϱP h ↦ h.elim fun νP hZ ↦ ?_
  have hεP := hZ.1
  have H' := hZ.2
  have hεc : 0 < min (min εP ε₃) ε₅ := lt_min (lt_min hεP hε₃) hε₅
  have hYB : 0 ≤ (c_g₃ * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K₃ * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hYB' : 0 ≤ (c_g₃' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K₃' * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hP : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by positivity
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := min ((4 * K₃)⁻¹ / 4) ((4 * K₃')⁻¹ / 4)) (ε₀ := min (min εP ε₃) ε₅)
    (e₀ := cH * min (min εP ε₃) ε₅) (β := 4 * Fintype.card ι * (L : ℝ) ^ 2) (C := Cρ)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      ((c_g₃ * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K₃ * layerSumConst (Fintype.card ι) L ν) +
        (c_g₃' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K₃' * layerSumConst (Fintype.card ι) L ν)))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν
    (lt_min (div_pos (inv_pos.2 (by positivity)) four_pos)
      (div_pos (inv_pos.2 (by positivity)) four_pos))
    hεc.le (mul_nonneg hcH hεc.le) (by positivity) hCρ hP (by positivity) (by positivity)
    (by positivity) hκν
  have hR := HR _ hεc.le (min_le_right _ _)
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCρ ha hq₂.le
    (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hR)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεc.le).2.1.trans_le (Hcs 0 le_rfl hεc.le).2.2
  have hκt := layerSumConst_pos (Fintype.card ι) L hL1n (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₃, ha₃⟩ : ∃ a₃ : ℝ, a₃ = 2 * (4 * K₃') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₃0 : 0 < a₃ := by
    rw [ha₃]
    positivity
  have hZ0 : 0 < y₀ ^ 2 * a₃ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₃))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  refine ⟨min t (min (δ₃ / 8) (min (ν / 2) (min (4 * min (t / 2 / 2)
      (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₃)))) (256 * lamW)))),
    lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν) (lt_min (by positivity)
      (by positivity)))), fun μ hμ hμ₀ ↦ ?_⟩
  have hμt : μ ≤ t := hμ₀.trans (min_le_left _ _)
  have hμδ : μ ≤ δ₃ / 8 := hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμν : μ ≤ ν / 2 :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμS : μ ≤ 4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₃))) :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hμW : μ ≤ 256 * lamW := hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hμ8 : 0 < μ / 8 := div_pos hμ (by norm_num)
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ1 := layerSumConst_nonneg (Fintype.card ι) L μ
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκμ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hPn : 0 ≤ 2 * c_p₃ * layerSumConst (Fintype.card ι) L (μ / 4) * (1 + √(Fintype.card ι)
      * (2 / (4 * K₃)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                  + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι))) +
            c_p₃ * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K₃ * layerSumConst (Fintype.card ι) L ν) *
            (c_g₃ * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
        layerSumConst (Fintype.card ι) L (μ / 8) *
        (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι))) := by positivity
  have hLp : 0 ≤ (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| :=
    Real.rpow_nonneg (Nat.cast_nonneg L) _
  have hdd : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 2) :=
    mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCρ
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH (le_refl (0 : ℝ))
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L + 2 * Fintype.card ι))
  refine ⟨CW * (2 * c_p₃ * layerSumConst (Fintype.card ι) L (μ / 4) * (1 + √(Fintype.card ι)
      * (2 / (4 * K₃)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                  + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι))) +
            c_p₃ * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K₃ * layerSumConst (Fintype.card ι) L ν) *
            (c_g₃ * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
        layerSumConst (Fintype.card ι) L (μ / 8) *
        (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι))) * (2 * cs * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
      (2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 2)) *
      Real.exp (μ / 8 / 4 * Fintype.card ι)), min (min (min εP ε₃) ε₅) ε₄,
    max (max (max ϱP ϱν) (max (1 + 16 * Fintype.card ι * Real.log L / μ)
        (1 + 4 * Fintype.card ι * Real.log L / (μ / 8))))
      (max (max (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 2))
          (1 + 4 * Fintype.card ι * Real.log L / (t / 2)))
        (max (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
            min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₃))))
          (1 + 2 * 8 * Real.log L / (μ / 4)))),
    νP, mul_nonneg hCW (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hPn
      (mul_nonneg (mul_nonneg two_pos.le hcs.le) hLp)) (sq_nonneg _)) hdd) (Real.exp_pos _).le),
    lt_min hεc hε₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hJ Qb hQb c₁ z ν₁ ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨⟨⟨hϱP, hϱν⟩, hϱμ, hϱ8⟩, ⟨hϱH, hϱ'⟩, hϱS, hϱ8θ⟩ := hϱ
  have hε' : ε ≤ min (min εP ε₃) ε₅ := hεs.trans (min_le_left _ _)
  have hεP' : ε ≤ εP := hε'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₃' : ε ≤ ε₃ := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₄' : ε ≤ ε₄ := hεs.trans (min_le_right _ _)
  have hϱ1 : 1 < ϱ := hϱν1.trans_le hϱν
  obtain ⟨hθ, hcondν⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have hcond8 := counting_le_of_one_add_le (Fintype.card ι) hμ8 hϱ8
  have hcH8 := counting_le_of_one_add_le (Fintype.card ι) (half_pos hμ8) hϱH
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱ'
  have hθS := mul_log_div_sub_one_le_half_of_one_add_le htS hϱ1 hϱS
  have h8a : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ four_pos) hϱ1 hϱ8θ).trans_eq
      (by ring)
  have hHc := Hcs ε hε0 hε'
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ0
  have hμ8C := (show μ / 8 ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * cs * (y₀ ^ 2 * a₃))) / 2 by linarith only [hμS]).trans
    (div_le_div_of_nonneg_right hst (by norm_num))
  have hrH := min_eq_left hμ8C
  have key := H' N K k Ω hgeom hkK hN ϱ hϱP hsep W ε hε0 hεP' hW ν hν
    (hνl.trans (min_le_left _ _)) (hνK.trans (min_le_left _ _)) (hνl.trans (min_le_right _ _))
    (hνK.trans (min_le_right _ _)) hθ hcondν
    (by simpa only [zero_mul, add_zero] using
      (HQ ε 0 hε0 hε₃' le_rfl hB₀.le).trans (min_le_left _ _))
    (by simpa only [zero_mul, add_zero] using
      (HQ ε 0 hε0 hε₃' le_rfl hB₀.le).trans (min_le_right _ _))
    t ht0 ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_right hYB') _)
      (min_le_left _ _) (HB ε (cH * ε) hε0 hε' (mul_nonneg hcH hε0)
        (mul_le_mul_of_nonneg_left hε' hcH)))
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_left hYB) _)
      (min_le_right _ _) (HB ε (cH * ε) hε0 hε' (mul_nonneg hcH hε0)
        (mul_le_mul_of_nonneg_left hε' hcH)))
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ
    (by simpa only [zero_mul, add_zero] using HS ε 0 hε0 hε₄' le_rfl hB₄.le) hcond8
    _ _ rfl rfl hHc.1 hcond' _ y₀ a₃ rfl hy₀ ha₃
    (hθS.trans (div_le_div_of_nonneg_right hst (by norm_num))) (le_min h8a (h8a.trans hμ8C))
    (by rw [hrH]; exact hcH8) εJ hεJ0 hJ (by rw [hrH]; linarith only [hμW]) Qb hQb
    (μ / 8 / 32) (le_of_eq (by rw [hrH])) c₁ z ν₁
  exact le_mul_mul_of_rate_eq_of_le (layerSumConst (Fintype.card ι) L) hrH hHc.2.2 hCW hεJ0 hPn
    hLp (sq_nonneg _) hdd (inv_nonneg.2 (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _))
    (zpow_nonneg (layerScale_pos hL1n _).le _) (Real.exp_pos _).le key

open scoped Matrix.Norms.L2Operator in
/-- Said first: a REDUCTION to the numeric regime of the class theorem
`IsUniformAveragingFrame.exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_rows` at `p = -1` (the
rates `ν`, `t`, `μ`, the budgets, the bootstrap smallness, `δ₁ + δ₂ < 1`, the counting and rate
conditions in the separation: regime-dependent; all of them are discharged together, for every
`ε ≤ ε_*`, in the proof of `exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub`) and to the
smallness of the current `C₁ ε_J + C₂ ε_J² e^{(r/16) d} C_G̃ ≤ 1/2`; the print's averages (3.15)
at the contour family are read as the carrier's tower block-sum averages (a READING of `Q_j(U)` of
T. Bałaban, CMP 99 (1985), 389); all links of the torus stand in the place of a domain with
Dirichlet conditions (p. 417) and the plaquette bound in the place of (3.35); `L ≥ 3`; the regime
fixes `R = 2 (d + 1) L`, `σ = ν`, `ν' = t/2` and `e = c_H ε`.

**The covariant differences of the solutions of `u = s + Θ u` at the print's objects** (the gradient
form of `exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette`, with the constants of the
gradient class): under the hypotheses of the value form, every solution of `u = s + Θ u`
(`Θ = Pᴴ (Δ P) - (Δ P)ᴴ G̃ (Δ P)` in functional form, `G̃ = (1 - H(T_c⁻¹) Qb) T_c⁻¹`,
`T_c = G⁻¹(Qb) + Δ'`) with `‖s(y)‖ ≤ A ℓ(y)⁻¹ e^{-(r/32) D(y, c₀)}` and
`‖(D s)(y, ξ)‖ ≤ A₁ ℓ(y)⁻² e^{-(r/32) D(y, c₀)}` has
`‖(D u)(z, ξ)‖ ≤ (A₁ + A) ℓ(z)⁻² e^{-(r/32) D(z, c₀)}` (the exponent `-2` written `(-1) - 1`, as
the class theorem reads `p - 1` at `p = -1`). Proof: the class theorem at the frame family of the
print's average in the adjoint representation, as in the value form. -/
theorem exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_plaquette [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Cρ KQ cH : ℝ, 0 ≤ Cρ ∧ 0 ≤ KQ ∧ 0 ≤ cH ∧
    ∃ K₀ c_p δ c_g c_K lam lamK K₀' c_g' c_K' lam' lamK' C₁ C₂ lam₀ : ℝ,
    0 < K₀ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 0 < K₀' ∧ 0 ≤ c_g' ∧
    0 ≤ c_K' ∧ 0 < lam' ∧ 0 < lamK' ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧
    ∀ q₂ : ℝ, 0 < q₂ → ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → 4 * ν ≤ lam' → 4 * ν ≤ lamK' →
      Real.log L / (ϱ - 1) ≤ ν → 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * (cH * ε) ≤ (4 * K₀)⁻¹ →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * (cH * ε) ≤ (4 * K₀')⁻¹ →
      ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * (cH * ε) * Real.exp (2 * ν * (((2 * (Fintype.card ι + 1)
                  * L : ℕ) : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀)⁻¹ / 4 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
              (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K' * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * (cH * ε) * Real.exp (2 * ν * (((2 * (Fintype.card ι + 1)
                  * L : ℕ) : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀')⁻¹ / 4 →
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * (cH * ε)) *
            Real.exp (μ / 4 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L + 2
                * Fintype.card ι))) ≤ 1 / 2 →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) →
      ∀ δ₁ δ₂ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)))) →
      δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) → δ₁ + δ₂ < 1 →
      2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) →
      ∀ cC y₀ a₀ : ℝ,
      cC = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) →
      y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp (((t / 2) + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
            + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) →
      a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
        layerSumConst (Fintype.card ι) L (t / 2) →
      |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤
        min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2 →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 2 / 2
              * (ϱ - 1) →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 / 2 / 2
              * (ϱ - 1) →
      3 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64 →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64 / 2
              * (ϱ - 1) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      let r : ℝ := min (μ / 8) (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2
          * a₀))) / 2)
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                  + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι))) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      let CGt : ℝ :=
        (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ +
          2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
              + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (r / 2)) *
          (Fintype.card ι * (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) ^ Fintype.card ι
              * KQ * (L : ℝ) ^ 2 *
            Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                + Fintype.card ι))) *
          (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (r / 4 / 2))) *
          (L : ℝ) ^ ((-1 : ℤ) - 1).natAbs * layerSumConst (Fintype.card ι) L (r / 64)
      r / 32 ≤ lam₀ →
      C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r / 32 + r / 32) * Fintype.card ι) * CGt) ≤ 1 / 2 →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ)
          (A' A₁ : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                          contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ ((multiscaleLandauProjection univ L k Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                    contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                            contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ (-1 : ℤ) *
          Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        (∀ (y : ι → ZMod (towerSize L N K)) (ξ : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ s) (y, ξ)‖ ≤
            A₁ * layerScale L k Ω y ^ ((-1 : ℤ) - 1) *
            Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ (z : ι → ZMod (towerSize L N K)) (ξ : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ u) (z, ξ)‖ ≤
            (A₁ + A') * layerScale L k Ω z ^ ((-1 : ℤ) - 1) *
            Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  have hL2 : 2 ≤ L := by omega
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hd' : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  refine (hΦ.exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_rows b
    (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hCad hρ hL2 ha (-1)
    (by decide)).elim fun K₀ h ↦ h.elim fun c_p h ↦ h.elim fun δ h ↦ h.elim fun c_g h ↦
      h.elim fun c_K h ↦ h.elim fun lam h ↦ h.elim fun lamK h ↦ h.elim fun ϱK h ↦
      h.elim fun εK h ↦ h.elim fun ν₀ h ↦ h.elim fun K₀' h ↦ h.elim fun c_g' h ↦
      h.elim fun c_K' h ↦ h.elim fun lam' h ↦ h.elim fun lamK' h ↦ h.elim fun ϱK' h ↦
      h.elim fun εK' h ↦ h.elim fun C₁ h ↦ h.elim fun C₂ h ↦ h.elim fun lam₀ h ↦
      h.elim fun ϱ₀ h ↦ h.elim fun ε₂ h ↦ h.elim fun ν₁ hTc ↦ ?_
  refine (exists_towerLevelLineSum_rows_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL ha).elim
    fun KQ h ↦ h.elim fun _CΞ hQc ↦ ?_
  have hKQ := hQc.1
  have H7 := hQc.2.2
  refine ⟨4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖, KQ,
    4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))), hCad, hKQ, by positivity,
    K₀, c_p, δ, c_g, c_K, lam, lamK, K₀', c_g', c_K', lam', lamK', C₁, C₂, lam₀,
    hTc.1, hTc.2.1, hTc.2.2.1, hTc.2.2.2.1, hTc.2.2.2.2.1, hTc.2.2.2.2.2.1, hTc.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have hϱK := hTc.2.2.2.2.2.2.2.1
  have hεK := hTc.2.2.2.2.2.2.2.2.1
  have hϱK' := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hεK' := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hε₂ := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have HT := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  intro q₂ hq₂
  refine (H7 q₂ hq₂).elim fun α₁ h ↦ h.elim fun ϱ₂ h ↦ h.elim fun ν₂ h7 ↦ ?_
  have hα₁ := h7.1
  have H7q := h7.2
  refine ⟨min (min εK εK') (min ε₂ α₁),
    max (max (max ϱK ϱK') (max ϱ₀ ϱ₂)) (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
      (max (4 * Fintype.card ι * (L : ℝ)) (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
        (2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)))),
    max (max ν₀ ν₁) (max ν₂ (12 * L + 16 * Fintype.card ι + 16)),
    lt_min (lt_min hεK hεK') (lt_min hε₂ hα₁), ?_⟩
  intro N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW ν hν hνl hνK hνl' hνK' hθ hcondν hβe hβe'
    t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁ hδ₂ hδ hcond' cC y₀
    a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64 εJ hεJ hJ r F₀ CGt hrl hθJ Qb hQb
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs
  obtain ⟨⟨⟨hϱK1, hϱK'1⟩, ⟨hϱ₀1, hϱ₂1⟩⟩, hϱA5, hϱA₂, hϱA₃, hϱR⟩ := hϱ
  obtain ⟨⟨hN₀, hN₁⟩, ⟨hN₂, hN12⟩⟩ := hN
  obtain ⟨⟨hεK1, hεK'1⟩, ⟨hε₂1, hα₁1⟩⟩ := hεs
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN12
  have hϱA : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ := by linarith only [hϱA5]
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hα₁1 (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₂1 hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 Qb hQb
  have hR2 : (2 : ℝ) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    have h2 : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
      rw [mul_assoc]
      omega
    exact_mod_cast h2
  have h4L : 4 * (L : ℝ) ≤ ϱ :=
    (mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 4 * Fintype.card ι by linarith only [hd'])
      (Nat.cast_nonneg L)).trans hϱA₂
  have he : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) * ε := mul_nonneg (by positivity) hε0
  have hE1 : ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (x : (ι → ZMod (towerSize L N K)) × ι),
      ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ v) x‖ ≤
        4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) * ε / layerScale L k Ω x.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 x.1 : ℝ) ≤
              ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * layerScale L k Ω x.1},
            ‖euclideanField v b'.1‖ := fun v x ↦
    (norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette L k Ω b τ htr hb W
      (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) hε0 (by omega) hgeom.nested hsep h4L hR2
      hW v x).trans_eq (by ring)
  have hT' := HT N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 hN₀ (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK1 hV.2.2.2 hϱK'1 hϱA hϱA₂ hϱA₃ hsep contourFamily
    isContourChoice_contourFamily W ε hε0 hεK1 hεK'1 hW (2 * (Fintype.card ι + 1) * L) hϱR ν hν
    hcondν ν hν hνl hνK hθ hνl' hνK' hcondν Qb q₂ KQ hq₂.le hKQ Hc.1 Hc.2.1 Hc.2.2.1
    (hessianCurlDefect b τ htr hb W) _ he (isHermitian_hessianCurlDefect b τ htr hb W) hE1 hβe
    hβe' t ht.le ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁ hδ₂ hδ
    (t / 2) (half_pos ht) (le_of_eq (by ring)) hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG
    hcondG h3θ h64 hN₁ hϱ₀1 hε₂1 εJ hεJ hJ hrl
  exact fun c₀ ↦ (hT' c₀).2 hθJ

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35); `L ≥ 3`; the current is bounded by `ε_J ℓ⁻³` as in the class of rows, with the
same threshold as the plaquette constant.

**The covariant differences of the solutions of `u = s + Θ u` at the print's objects, with the rate
and the constants chosen before the plaquette constant** (the gradient form of
`exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub`): for `L ≥ 3` and `a > 0` there is
`μ₀ > 0` such that for every rate `0 < μ ≤ μ₀` there are `ε_* > 0`, `ϱ_*` and `ν_*`, depending on
`d`, `L`, `a`, `μ` and the colour algebra with `b`, `τ`, `proj`, bound before the volume, the
depth, the geometry, the separation and the background, such that on every multiscale geometry
`(k, Ω)` of the tower torus with `k ≤ K`, `N ≥ ν_*`, separated at `ϱ ≥ ϱ_*`, at every background
`W` with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²` and current at most `ε_J ℓ⁻³`, `0 ≤ ε, ε_J ≤ ε_*`, with `Qb` the
print's averages on the bonds of the levels: every solution of `u = s + Θ u` with
`‖s(y)‖ ≤ A ℓ(y)⁻¹ e^{-(μ/256) D(y, c₀)}` and `‖(D s)(y, ξ)‖ ≤ A₁ ℓ(y)⁻² e^{-(μ/256) D(y, c₀)}`
has `‖(D u)(z, ξ)‖ ≤ (A₁ + A) ℓ(z)⁻² e^{-(μ/256) D(z, c₀)}` (the exponent `-2` written `(-1) - 1`).
Proof: `exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_plaquette` with its regime discharged as
in the value form (one rate `ν`, `q₂` and the budgets, one decay rate `t`, the energy
`c(ε) ≤ c_*`, `μ ≤ 4 t_*`, the bootstrap smallness, the smallness of the current and the rate
conditions from a large separation). -/
theorem exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ)
          (A' A₁ : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                          contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ ((multiscaleLandauProjection univ L k Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                    contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                            contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ (-1 : ℤ) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        (∀ (y : ι → ZMod (towerSize L N K)) (ξ : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ s) (y, ξ)‖ ≤
            A₁ * layerScale L k Ω y ^ ((-1 : ℤ) - 1) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ (z : ι → ZMod (towerSize L N K)) (ξ : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ u) (z, ξ)‖ ≤
            (A₁ + A') * layerScale L k Ω z ^ ((-1 : ℤ) - 1) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  refine (exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_plaquette b τ htr hb (ι := ι) hL
    ha proj hproj).elim fun Cρ h ↦ h.elim fun KQ h ↦ h.elim fun cH hX ↦ ?_
  have hCρ := hX.1
  have hKQ := hX.2.1
  have hcH := hX.2.2.1
  refine hX.2.2.2.elim fun K₀ h ↦ h.elim fun c_p h ↦ h.elim fun δ h ↦ h.elim fun c_g h ↦
    h.elim fun c_K h ↦ h.elim fun lam h ↦ h.elim fun lamK h ↦ h.elim fun K₀' h ↦
    h.elim fun c_g' h ↦ h.elim fun c_K' h ↦ h.elim fun lam' h ↦ h.elim fun lamK' h ↦
    h.elim fun C₁ h ↦ h.elim fun C₂ h ↦ h.elim fun lam₀ hY ↦ ?_
  have hK₀ := hY.1
  have hcp := hY.2.1
  have hδ := hY.2.2.1
  have hcg := hY.2.2.2.1
  have hcK := hY.2.2.2.2.1
  have hlam := hY.2.2.2.2.2.1
  have hlamK := hY.2.2.2.2.2.2.1
  have hK₀' := hY.2.2.2.2.2.2.2.1
  have hcg' := hY.2.2.2.2.2.2.2.2.1
  have hcK' := hY.2.2.2.2.2.2.2.2.2.1
  have hlam' := hY.2.2.2.2.2.2.2.2.2.2.1
  have hlamK' := hY.2.2.2.2.2.2.2.2.2.2.2.1
  have hC₁ := hY.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC₂ := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlam₀ := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have H := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨ν, ϱν, hν, hνl, hνK, hϱν1, Hν⟩ :=
    exists_rate_forall_log_div_sub_one_le hd hL1 (lt_min hlam hlam') (lt_min hlamK hlamK')
  have hK4 : 0 < min (4 * K₀)⁻¹ (4 * K₀')⁻¹ :=
    lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκν' := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν Cρ
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH (le_refl (0 : ℝ))
    hqr
  refine (H q₂ hq₂).elim fun εP h ↦ h.elim fun ϱP h ↦ h.elim fun νP hZ ↦ ?_
  have hεP := hZ.1
  have H' := hZ.2
  have hεc : 0 < min (min εP ε₃) ε₅ := lt_min (lt_min hεP hε₃) hε₅
  have hYB : 0 ≤ (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hYB' : 0 ≤ (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K' * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hP : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by positivity
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := min ((4 * K₀)⁻¹ / 4) ((4 * K₀')⁻¹ / 4)) (ε₀ := min (min εP ε₃) ε₅)
    (e₀ := cH * min (min εP ε₃) ε₅) (β := 4 * Fintype.card ι * (L : ℝ) ^ 2) (C := Cρ)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
        (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K' * layerSumConst (Fintype.card ι) L ν)))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν
    (lt_min (div_pos (inv_pos.2 (by positivity)) four_pos)
      (div_pos (inv_pos.2 (by positivity)) four_pos))
    hεc.le (mul_nonneg hcH hεc.le) (by positivity) hCρ hP (by positivity) (by positivity)
    (by positivity) hκν
  have hR := HR _ hεc.le (min_le_right _ _)
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCρ ha hq₂.le
    (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hR)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεc.le).2.1.trans_le (Hcs 0 le_rfl hεc.le).2.2
  have hκt := layerSumConst_pos (Fintype.card ι) L (by omega) (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₀0 : 0 < a₀ := by
    rw [ha₀]
    positivity
  have hZ0 : 0 < y₀ ^ 2 * a₀ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  refine ⟨min t (min (δ / 8) (min (ν / 2) (min (4 * min (t / 2 / 2)
      (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀)))) (256 * lam₀)))),
    lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν) (lt_min (by positivity)
      (by positivity)))), fun μ hμ hμ₀ ↦ ?_⟩
  have hμt : μ ≤ t := hμ₀.trans (min_le_left _ _)
  have hμδ : μ ≤ δ / 8 := hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμν : μ ≤ ν / 2 :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμS : μ ≤ 4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hμl : μ ≤ 256 * lam₀ := hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hμ8 : 0 < μ / 8 := div_pos hμ (by norm_num)
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ1 := layerSumConst_nonneg (Fintype.card ι) L μ
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκμ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hA : 0 ≤ 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (1 + √(Fintype.card ι)
      * (2 / (4 * K₀)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                  + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι))) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι
              + 2))) := by positivity
  have hU : 0 ≤ (Fintype.card ι * (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)
      + 1) ^ Fintype.card ι
              * KQ * (L : ℝ) ^ 2 *
            Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                + Fintype.card ι))) := by positivity
  have hQ : 0 ≤ KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
      Fintype.card ι)) := mul_nonneg hKQ (Real.exp_pos _).le
  have hLp : 0 ≤ (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| :=
    Real.rpow_nonneg (Nat.cast_nonneg L) _
  have hd1 : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 2) :=
    mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  have hd2 : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 4 / 2) :=
    mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  have hLm : 0 ≤ (L : ℝ) ^ ((-1 : ℤ) - 1).natAbs := pow_nonneg (Nat.cast_nonneg L) _
  obtain ⟨εJs, hεJs, HJ⟩ := exists_pos_currentSmallness_le (layerSumConst (Fintype.card ι) L)
    (e := (Fintype.card ι : ℝ)) (cs := cs) hC₁ hC₂ hA hκμ8 hQ hLp (sq_nonneg (L : ℝ)) hd1 hU hd2
    hLm (layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 64))
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCρ
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH (le_refl (0 : ℝ))
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L + 2 * Fintype.card ι))
  refine ⟨min (min (min εP ε₃) ε₅) (min ε₄ εJs),
    max (max (max ϱP ϱν) (max (1 + 16 * Fintype.card ι * Real.log L / μ)
        (1 + 4 * Fintype.card ι * Real.log L / (μ / 8))))
      (max (max (max (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 2))
          (1 + 4 * Fintype.card ι * Real.log L / (t / 2)))
        (max (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
            min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))))
          (1 + 2 * 8 * Real.log L / (μ / 4))))
        (max (max (1 + 2 * 8 * Real.log L / (μ / 16))
            (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 4 / 2)))
          (max (1 + 2 * 3 * Real.log L / (μ / 8 / 32))
            (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 64))))),
    νP, lt_min hεc (lt_min hε₄ hεJs),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJs' hJ Qb hQb ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨⟨⟨hϱP, hϱν⟩, hϱμ, hϱ8⟩, ⟨⟨hϱH, hϱ'⟩, hϱS, hϱ8θ⟩, ⟨hϱ8G, hϱG⟩, hϱ3, hϱ64⟩ := hϱ
  have hε' : ε ≤ min (min εP ε₃) ε₅ := hεs.trans (min_le_left _ _)
  have hεP' : ε ≤ εP := hε'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₃' : ε ≤ ε₃ := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₄' : ε ≤ ε₄ := hεs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεJ' : εJ ≤ εJs := hεJs'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱ1 : 1 < ϱ := hϱν1.trans_le hϱν
  obtain ⟨hθ, hcondν⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have hcond8 := counting_le_of_one_add_le (Fintype.card ι) hμ8 hϱ8
  have hcH8 := counting_le_of_one_add_le (Fintype.card ι) (half_pos hμ8) hϱH
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱ'
  have hθS := mul_log_div_sub_one_le_half_of_one_add_le htS hϱ1 hϱS
  have h8a : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ four_pos) hϱ1 hϱ8θ).trans_eq
      (by ring)
  have h8G : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 4 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱ8G).trans_eq
      (by ring)
  have hcG := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ8 four_pos) two_pos) hϱG
  have h3 : 3 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 64 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ8 (by norm_num)) hϱ1 hϱ3).trans_eq
      (by ring)
  have hc64 := counting_le_of_one_add_le (Fintype.card ι) (div_pos hμ8 (by norm_num)) hϱ64
  have hHc := Hcs ε hε0 hε'
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ0
  have hμ8C := (show μ / 8 ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * cs * (y₀ ^ 2 * a₀))) / 2 by linarith only [hμS]).trans
    (div_le_div_of_nonneg_right hst (by norm_num))
  have hrH := min_eq_left hμ8C
  have key := H' N K k Ω hgeom hkK hN ϱ hϱP hsep W ε hε0 hεP' hW ν hν
    (hνl.trans (min_le_left _ _)) (hνK.trans (min_le_left _ _)) (hνl.trans (min_le_right _ _))
    (hνK.trans (min_le_right _ _)) hθ hcondν
    (by simpa only [zero_mul, add_zero] using
      (HQ ε 0 hε0 hε₃' le_rfl hB₀.le).trans (min_le_left _ _))
    (by simpa only [zero_mul, add_zero] using
      (HQ ε 0 hε0 hε₃' le_rfl hB₀.le).trans (min_le_right _ _))
    t ht0 ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_right hYB') _)
      (min_le_left _ _) (HB ε (cH * ε) hε0 hε' (mul_nonneg hcH hε0)
        (mul_le_mul_of_nonneg_left hε' hcH)))
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_left hYB) _)
      (min_le_right _ _) (HB ε (cH * ε) hε0 hε' (mul_nonneg hcH hε0)
        (mul_le_mul_of_nonneg_left hε' hcH)))
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ
    (by simpa only [zero_mul, add_zero] using HS ε 0 hε0 hε₄' le_rfl hB₄.le) hcond8
    _ _ rfl rfl hHc.1 hcond' _ y₀ a₀ rfl hy₀ ha₀
    (hθS.trans (div_le_div_of_nonneg_right hst (by norm_num))) (le_min h8a (h8a.trans hμ8C))
    (by rw [hrH]; exact hcH8) (by rw [hrH]; exact h8G) (by rw [hrH]; exact hcG)
    (by rw [hrH]; exact h3) (by rw [hrH]; exact hc64) εJ hεJ0 hJ
    (by rw [hrH]; linarith only [hμl]) (HJ εJ _ _ hεJ0 hεJ' hHc.2.2 hrH) Qb hQb
  exact hrH ▸ key

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: a WITNESS, with the data of
`gaugeDefect_conjTranspose_constrainedMinimizer_le_curved_witness` (the `2 × 2` matrices, depth
`K = k = 1`, the curved background of `exists_curved_plaquette_current_depth_one` at the theorem's
`ε_*`), at the theorem's largest rate `μ = μ₀`.

**The hypotheses of `exists_rate_norm_grad_gaugeDefect_conjTranspose_column_le` hold together at a
curved background, and its conclusion holds there**: for `L ≥ 3`, directions `μ₀ < ν₀` and `a > 0`
there are a rate `μ > 0` of the theorem with its constant `C_B`, a base `N + 1`, a geometry `Ω` of
depth `1` with a coarse bond, a background `W` of `2 × 2` unitaries whose plaquette in the plane
`(μ₀, ν₀)` is not `1` at any site, `ε > 0` and `ε_J ≥ 0`, the plaquettes within `ε ℓ(p)⁻²` of `1`
and the current at most `ε_J ℓ⁻³`, such that the covariant differences of the columns
`𝒲ᴴ H_m e_c` obey the bound of the theorem at every bond-colour `c`, site `z` and direction `ν`.
The theorem is applied at `N = ν_*`, `ϱ = ϱ_*` and `ε ≤ ε_*` (it asks no smallness of `ε_J`). Its
proof applies `exists_norm_grad_gaugeDefect_conjTranspose_column_le_of_plaquette` with every
numeric hypothesis discharged, so this is also a joint witness of that reduction.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background; the
theorem's hypotheses are on the objects only, its numeric regime is compiled in its proof;
(iii) non-degeneracy: the curvature, `ε > 0` and a coarse bond are stated in the same example.
Not (ii). NOT shown: `ε_J > 0`, a nonzero column, or a lower bound. -/
theorem grad_gaugeDefect_conjTranspose_column_le_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ CB : ℝ, 0 < μ ∧ 0 ≤ CB ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩,
                p.2) :
              ℝ) : ℂ))) →
      ∀ (c₁ : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L
          1 Ω × κ) (z : ι → ZMod (towerSize L (N + 1) 1)) (ν₁ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun w : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
          ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c
              z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
                      gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun b' ↦
            ((constrainedMinimizer (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1
                    Ω W c
                    z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix
                  id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ →
                      _)) *
              diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω
                  × κ ↦
                  (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
                Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) (z, ν₁)‖ ≤
          CB * εJ * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            layerScale L 1 Ω z ^ (-2 : ℤ) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω z
              (if layer 1 Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
                else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_rate_norm_grad_gaugeDefect_conjTranspose_column_le b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun CB h' ↦ h'.elim fun εs h' ↦ h'.elim fun ϱs h' ↦
    h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, -, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs H.2.1 proj
  exact ⟨μ, CB, h.1, H.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le hεs hW εJ
      hJ0 hJ⟩

/-- Said first: a WITNESS, with the data of `le_two_mul_of_eq_add_gaugeDefect_sub_curved_witness`
(the `2 × 2` matrices, depth `K = k = 1`, the curved background of
`exists_curved_plaquette_current_depth_one` at the theorem's `ε_*`), at the theorem's largest rate
`μ = μ₀`.

**The hypotheses of `exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub` hold together at a curved
background, and its conclusion holds there**: for `L ≥ 3`, directions `μ₀ < ν₀` and `a > 0` there
are a rate `μ > 0` of the theorem, a base `N + 1`, a geometry `Ω` of depth `1` with a coarse bond, a
background `W` of `2 × 2` unitaries whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site,
`ε > 0` and `ε_J ≥ 0`, the plaquettes within `ε ℓ(p)⁻²` of `1` and the current at most `ε_J ℓ⁻³`,
such that every solution of `u = s + Θ u` with the weighted bounds of `s` and `D s` has
`‖(D u)(z, ξ)‖ ≤ (A₁ + A) ℓ(z)⁻² e^{-(μ/256) D(z, c₀)}`. The theorem is applied at `N = ν_*`,
`ϱ = ϱ_*` and `ε, ε_J ≤ ε_*`. Its proof applies
`exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_plaquette` with every numeric hypothesis
discharged, so this is also a joint witness of that reduction.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background; the
theorem's hypotheses are on the objects only, its numeric regime is compiled in its proof;
(iii) non-degeneracy: the curvature, `ε > 0` and a coarse bond are stated in the same example.
Not (ii). NOT shown: `ε_J > 0`, `Θ ≠ 0` at this background, or a solution `u ≠ 0`. -/
theorem grad_le_of_eq_add_gaugeDefect_sub_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ : ℝ, 0 < μ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩,
                p.2) :
              ℝ) : ℂ))) →
      ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1)) (u s : (ι → ZMod (towerSize L (N + 1) 1)) × κ → ℂ)
          (A' A₁ : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
          ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c
              z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
                      gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N +
                                          1) 1
                                          contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ ((multiscaleLandauProjection univ L 1 Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                    contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c
              z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
                      gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                    contourFamily 1
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        (N + 1) 1))) κ → _)))
                            * (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                                    contourFamily 1 Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                            contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L (N
                                + 1) 1)) × κ ↦
                  ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1
                      Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)
                          *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L 1 Ω y ^ (-1 : ℤ) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
        (∀ (y : ι → ZMod (towerSize L (N + 1) 1)) (ξ : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ s) (y, ξ)‖ ≤
            A₁ * layerScale L 1 Ω y ^ ((-1 : ℤ) - 1) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
        ∀ (z : ι → ZMod (towerSize L (N + 1) 1)) (ξ : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ u) (z, ξ)‖ ≤
            (A₁ + A') * layerScale L 1 Ω z ^ ((-1 : ℤ) - 1) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω z c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub b τ htr hb (ι := ι) (κ := κ) hL
    ha proj hproj).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun εs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs H.1 proj
  exact ⟨μ, h.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le hεs hW εJ hJ0
      hJs hJ⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_grad_gaugeDefect_conjTranspose_column_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_grad_gaugeDefect_conjTranspose_column_le

/-- info:
'LatticeGauge.exists_norm_grad_gaugeDefect_conjTranspose_column_le_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_grad_gaugeDefect_conjTranspose_column_le_contourFrame_const_univ

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_rows

/-- info:
'LatticeGauge.exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_rows_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_rows_contourFrame_const_univ

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_gaugeDefect_conjTranspose_column_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_grad_gaugeDefect_conjTranspose_column_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_rate_norm_grad_gaugeDefect_conjTranspose_column_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_rate_norm_grad_gaugeDefect_conjTranspose_column_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_grad_le_of_eq_add_gaugeDefect_sub_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub

/-- info:
'LatticeGauge.Multiscale.grad_gaugeDefect_conjTranspose_column_le_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.grad_gaugeDefect_conjTranspose_column_le_curved_witness

/-- info:
'LatticeGauge.Multiscale.grad_le_of_eq_add_gaugeDefect_sub_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.grad_le_of_eq_add_gaugeDefect_sub_curved_witness
