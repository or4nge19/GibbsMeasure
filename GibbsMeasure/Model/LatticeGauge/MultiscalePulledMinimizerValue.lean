/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledLineCovarianceCurved

/-!
# Value bounds at the print's objects, uniform in the plaquette constant

T. Bałaban, CMP 99 (1985), 389. The value bounds of the operators that build the constrained
minimiser of the pulled form `G⁻¹ = Δ_π + D R D* + Q* a Q` (below (3.122), (3.126), p. 420) at the
print's averages, the part `Δ' = Δ - ½ Cᴴ C` and small plaquettes, with every numeric premise of
the class theorems discharged: the rates and the constants are chosen before the plaquette
constant, the volume, the depth, the geometry, the separation and the background.

* `exists_norm_gaugeDefect_conjTranspose_hessianCurlDefect_le`: the columns
  `𝒲ᴴ H_m e_c` of the adjoint gauge defect on the density kernel,
  `‖(𝒲ᴴ H_m e_c)(z)‖ ≤ C ε_J m_c^{-d} ℓ(z)⁻¹ e^{-λ D(z, a_c)}`, `ε_J` the bound of the current.
  `norm_gaugeDefect_conjTranspose_hessianCurlDefect_curved_witness`: its hypotheses and its
  conclusion at a curved background.
* `exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow`: the constrained Green operator
  `G̃ : X_p → X_{p+2}`, `|p| ≤ 3`, at every rate `μ ≤ μ₀`, output rate `μ / 256` for every input
  rate `≥ μ / 256`; `norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow_curved_witness`: its
  hypotheses and its conclusion at a curved background.
* `exists_norm_wardCorrection_hessianCurlDefect_le`: the correction `(A - G̃ 𝒲) t` of the Green
  operators on the solutions of `t = s + Θ t` with sources at the weight `ℓ⁻¹`, at every rate
  `μ ≤ μ₀`, with the bound `ε_J` of the current small.
* `le_of_le_of_gaugeDefect_rate_eq`, `le_of_le_of_constrainedGreen_rate_eq`: the arithmetic steps
  that read the constants of the class theorems at the rate `μ / 8` and an energy `c ≤ c_*`.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35), with the bound of the current; the averages of the `1`-forms are a READING of
`Q_j(U)` of (3.15).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.111)–(3.133), pp. 417–422.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The constant of the columns at the rate `μ / 8` and the energy `c ≤ c_*`**: a bound
`n ≤ C_W ε_J (X (2 c L_p) L₂ (δ κ(r/2)) e^{(r/4) d} m) ℓ e` with `r = μ / 8` and `c ≤ c_*` gives
`n ≤ C_W (X (2 c_* L_p) L₂ (δ κ(μ/16)) e^{(μ/32) d}) ε_J m ℓ e` (the shape of the bound of the
columns of the adjoint gauge defect on the density kernel at the print's objects, `r` the rate of
the class, `c` its energy constant). -/
theorem le_of_le_of_gaugeDefect_rate_eq (κf : ℝ → ℝ) {n CW εJ X c cs Lp L₂ dd d r μ m l e : ℝ}
    (hr : r = μ / 8) (hc : c ≤ cs) (hCW : 0 ≤ CW) (hεJ : 0 ≤ εJ) (hX : 0 ≤ X) (hLp : 0 ≤ Lp)
    (hL₂ : 0 ≤ L₂) (hdd : 0 ≤ dd * κf (μ / 8 / 2)) (hm : 0 ≤ m) (hl : 0 ≤ l) (he : 0 ≤ e)
    (h : n ≤ CW * εJ * (X * (2 * c * Lp) * L₂ * (dd * κf (r / 2)) * Real.exp (r / 4 * d) * m) *
      l * e) :
    n ≤ CW * (X * (2 * cs * Lp) * L₂ * (dd * κf (μ / 8 / 2)) * Real.exp (μ / 8 / 4 * d)) * εJ *
      m * l * e := by
  subst hr
  have hK : X * (2 * c * Lp) * L₂ * (dd * κf (μ / 8 / 2)) ≤
      X * (2 * cs * Lp) * L₂ * (dd * κf (μ / 8 / 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hLp) hX) hL₂) hdd
  calc n ≤ _ := h
    _ = CW * (X * (2 * c * Lp) * L₂ * (dd * κf (μ / 8 / 2)) * Real.exp (μ / 8 / 4 * d)) * εJ *
        m * l * e := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK
          (Real.exp_pos _).le) hCW) hεJ) hm) hl) he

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

/-- **The constant of `G̃ : X_p → X_{p+2}` at the rate `μ / 8` and the energy `c ≤ c_*`**: a bound
`n ≤ (X + X k₈ Q (2 c L_p) L₂ (δ κ(r/2)) Y X L₂ (δ κ(r/8))) L_q κ(r/64) B ℓ e^{-(r/32) D}` with
`r = μ / 8` and `c ≤ c_*` gives the bound with `c_*`, the rate `μ / 8` and the factor `κ(μ/512)`
moved next to the constant (the shape of the bound of the constrained Green operator of the class
of rows in the scale-weighted norms, `r` the rate of the class, `c` its energy constant). -/
theorem le_of_le_of_constrainedGreen_rate_eq (κf : ℝ → ℝ)
    {n X k8 Q c cs Lp L₂ dd Y Lq r μ B l D : ℝ} (hr : r = μ / 8) (hc : c ≤ cs) (hX : 0 ≤ X)
    (hk8 : 0 ≤ k8) (hQ : 0 ≤ Q) (hLp : 0 ≤ Lp) (hL₂ : 0 ≤ L₂) (h2 : 0 ≤ dd * κf (μ / 8 / 2))
    (hY : 0 ≤ Y) (h4 : 0 ≤ dd * κf (μ / 8 / 4 / 2)) (hLq : 0 ≤ Lq) (h64 : 0 ≤ κf (μ / 8 / 64))
    (hB : 0 ≤ B) (hl : 0 ≤ l)
    (h : n ≤ (X + X * k8 * Q * (2 * c * Lp) * L₂ * (dd * κf (r / 2)) * Y * X * L₂ *
      (dd * κf (r / 4 / 2))) * Lq * κf (r / 64) * B * l * Real.exp (-(r / 32 * D))) :
    n ≤ (X + X * k8 * Q * (2 * cs * Lp) * L₂ * (dd * κf (μ / 8 / 2)) * Y * X * L₂ *
      (dd * κf (μ / 8 / 4 / 2))) * κf (μ / 8 / 64) * Lq * B * l *
        Real.exp (-(μ / 8 / 32 * D)) := by
  subst hr
  have hP : X * k8 * Q * (2 * c * Lp) * L₂ * (dd * κf (μ / 8 / 2)) * Y * X * L₂ *
      (dd * κf (μ / 8 / 4 / 2)) ≤ X * k8 * Q * (2 * cs * Lp) * L₂ * (dd * κf (μ / 8 / 2)) * Y *
        X * L₂ * (dd * κf (μ / 8 / 4 / 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
          (by norm_num)) hLp) (mul_nonneg (mul_nonneg hX hk8) hQ)) hL₂) h2) hY) hX) hL₂) h4
  calc n ≤ _ := h
    _ = (X + X * k8 * Q * (2 * c * Lp) * L₂ * (dd * κf (μ / 8 / 2)) * Y * X * L₂ *
        (dd * κf (μ / 8 / 4 / 2))) * κf (μ / 8 / 64) * Lq * B * l *
          Real.exp (-(μ / 8 / 32 * D)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl hP) h64) hLq)
          hB) hl) (Real.exp_pos _).le

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35), with the bound `ε_J ℓ⁻³` of the current; `L ≥ 3`; VALUE norms only, in the
carrier's normalisation (the density weights `m = L^{j}`).

**The columns of the adjoint gauge defect on the density kernel at the print's objects, with the
rate and the constant chosen before the plaquette constant** (the columns read by the correction
of the coarse kernel of the pulled form, (3.126), p. 420, whose kernel (3.132), p. 422, bounds):
for `L ≥ 3` and `a > 0` there are a rate `λ₂ > 0`, `C₂ ≥ 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, depending
on `d`, `L`, `a` and the colour algebra with `b`, `τ`, `π`, bound before the volume, the depth, the
geometry, the separation and the background, such that at every background with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, for every bond-colour `c`
and every site `z`: `‖(𝒲ᴴ H_m e_c)(z)‖ ≤ C₂ ε_J m_c^{-d} ℓ(z)⁻¹ e^{-λ₂ D(z, a_c)}`,
`𝒲ᴴ = R G′⁻¹ (Δ D)ᴴ`, `H_m = H(T_c⁻¹) diag(L^{j})`, `T_c = G⁻¹(Qb) + Δ'`, `m_c = L^{j(c)}`, `a_c`
the anchor of the bond of `c`. Proof:
`exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le_of_plaquette` with its numeric
regime discharged as in
`exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le`: a rate `ν` before the
separation (`exists_rate_forall_log_div_sub_one_le`), the comparison parameter `q₂` of the rows and
the first budgets (`exists_pos_rowsRightInverse_smallness`, `exists_pos_rowsBudget_smallness`), one
decay rate `t` for the two sets of constants (`exists_pos_decayRate_smallness`,
`decayBudget_le_of_le`), the energy `c(ε) ≤ c_*` (`exists_forall_rowsRightInverseEnergy_le`),
`μ ≤ min(t, δ/8, ν/2, 4 t_*, 256 λ_W)`, so that the rate of the class is `μ / 8` for every
`ε ≤ ε_*` (`min_div_four_mul_mul_le_of_le`) and `μ/256 ≤ λ_W`; the smallness of the bootstrap
(`exists_pos_bootstrapSmallness_local_le`); the separation conditions from one threshold;
`λ₂ = μ / 256`. -/
theorem exists_norm_gaugeDefect_conjTranspose_hessianCurlDefect_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ lam₂ C₂ : ℝ, 0 < lam₂ ∧ 0 ≤ C₂ ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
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
      ∀ (c₁ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (z : ι → ZMod (towerSize L N K)),
        ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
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
                Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
          C₂ * εJ * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            layerScale L k Ω z ^ (-1 : ℤ) *
            Real.exp (-(lam₂ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z
              (if layer k Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
                else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  refine (exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun Cρ h ↦ h.elim fun KQ h ↦ h.elim fun cH hPc ↦ ?_
  have hCρ := hPc.1
  have hKQ := hPc.2.1
  have hcH := hPc.2.2.1
  refine hPc.2.2.2.elim fun K₃ h ↦ h.elim fun c_p₃ h ↦ h.elim fun δ₃ h ↦ h.elim fun c_g₃ h ↦
    h.elim fun c_K₃ h ↦ h.elim fun lam₃ h ↦ h.elim fun lamK₃ h ↦ h.elim fun K₃' h ↦
    h.elim fun c_g₃' h ↦ h.elim fun c_K₃' h ↦ h.elim fun lam₃' h ↦ h.elim fun lamK₃' h ↦
    h.elim fun CW h ↦ h.elim fun lamW hT ↦ ?_
  have hK₃ := hT.1
  have hcp := hT.2.1
  have hδ₃ := hT.2.2.1
  have hcg := hT.2.2.2.1
  have hcK := hT.2.2.2.2.1
  have hlam := hT.2.2.2.2.2.1
  have hlamK := hT.2.2.2.2.2.2.1
  have hK₃' := hT.2.2.2.2.2.2.2.1
  have hcg' := hT.2.2.2.2.2.2.2.2.1
  have hcK' := hT.2.2.2.2.2.2.2.2.2.1
  have hlam' := hT.2.2.2.2.2.2.2.2.2.2.1
  have hlamK' := hT.2.2.2.2.2.2.2.2.2.2.2.1
  have hCW := hT.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlamW := hT.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have H2 := hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨ν, ϱν, hν, hνl, hνK, hϱν1, Hν⟩ :=
    exists_rate_forall_log_div_sub_one_le hd hL1 (lt_min hlam hlam') (lt_min hlamK hlamK')
  have hK4 : 0 < min (4 * K₃)⁻¹ (4 * K₃')⁻¹ :=
    lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκν' := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν Cρ
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH le_rfl hqr
  refine (H2 q₂ hq₂).elim fun εs₂ h ↦ h.elim fun ϱs₂ h ↦ h.elim fun νs₂ hQ2 ↦ ?_
  have hεs₂ := hQ2.1
  have H2q := hQ2.2
  have hεc : 0 < min ε₃ ε₅ := lt_min hε₃ hε₅
  have hYB : 0 ≤ (c_g₃ * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K₃ * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hYB' : 0 ≤ (c_g₃' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K₃' * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hP : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by positivity
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := min ((4 * K₃)⁻¹ / 4) ((4 * K₃')⁻¹ / 4)) (ε₀ := min ε₃ ε₅) (e₀ := cH * min ε₃ ε₅)
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2) (C := Cρ)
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
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCρ ha
    hq₂.le (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hR)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεc.le).2.1.trans_le (Hcs 0 le_rfl hεc.le).2.2
  have hκt := layerSumConst_pos (Fintype.card ι) L (by omega) (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp (((t / 2) + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₃') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₀0 : 0 < a₀ := by
    rw [ha₀]
    positivity
  have hZ : 0 < y₀ ^ 2 * a₀ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (min (δ₃ / 8) (min (ν / 2) (min
      (4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))))
      (256 * lamW)))) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν)
      (lt_min (by positivity) (by positivity))))
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμδ : μ ≤ δ₃ / 8 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hμν : μ ≤ ν / 2 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμS : μ ≤ 4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) := by
    rw [hμ_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hμW : μ ≤ 256 * lamW := by
    rw [hμ_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκμ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hκμ16 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 2)
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCρ
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH le_rfl
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * L + 2 * Fintype.card ι))
  have hX : 0 ≤ 2 * c_p₃ * layerSumConst (Fintype.card ι) L (μ / 4) *
      (1 + √(Fintype.card ι) * (2 / (4 * K₃)⁻¹ *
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
      (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
        + Fintype.card ι))) := by
    positivity
  have hLp : 0 ≤ (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| :=
    Real.rpow_nonneg (Nat.cast_nonneg L) _
  have hdd : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hκμ16
  refine ⟨μ / 8 / 32, CW * (2 * c_p₃ * layerSumConst (Fintype.card ι) L (μ / 4) *
      (1 + √(Fintype.card ι) * (2 / (4 * K₃)⁻¹ *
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
      (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
        + Fintype.card ι))) *
      (2 * cs * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (μ / 8 / 2)) *
      Real.exp (μ / 8 / 4 * Fintype.card ι)),
    div_pos (div_pos hμ (by norm_num)) (by norm_num),
    mul_nonneg hCW (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hX
      (mul_nonneg (mul_nonneg (by norm_num) hcs.le) hLp)) (sq_nonneg _)) hdd)
      (Real.exp_pos _).le),
    min (min εs₂ (min ε₃ ε₅)) ε₄,
    max (max ϱs₂ ϱν) (max (max (1 + 4 * Fintype.card ι * Real.log L / (t / 2))
        (1 + 16 * Fintype.card ι * Real.log L / μ))
      (max (max (1 + 4 * Fintype.card ι * Real.log L / (μ / 8))
          (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 2)))
        (max (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
            min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))))
          (1 + 2 * 8 * Real.log L / (μ / 4))))),
    νs₂, lt_min (lt_min hεs₂ hεc) hε₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs' hW εJ hεJ hJ Qb hQb c₁ z ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨⟨hϱ₂, hϱν⟩, ⟨hϱ', hϱμ⟩, ⟨hϱ8, hϱH⟩, hϱS, hϱ8θ⟩ := hϱ
  have hϱ1 : 1 < ϱ := hϱν1.trans_le hϱν
  have hεc' : ε ≤ min ε₃ ε₅ := hεs'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεs₂' : ε ≤ εs₂ := hεs'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεε₄ : ε ≤ ε₄ := hεs'.trans (min_le_right _ _)
  have hεε₃ : ε ≤ ε₃ := hεc'.trans (min_le_left _ _)
  obtain ⟨hrl, hrc⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have hcond8 := counting_le_of_one_add_le (Fintype.card ι) (div_pos hμ (by norm_num)) hϱ8
  have hcH8 := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ (by norm_num)) (by norm_num)) hϱH
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱ'
  have hθS := mul_log_div_sub_one_le_half_of_one_add_le htS hϱ1 hϱS
  have h8a : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱ8θ).trans_eq
      (by ring)
  have hHc := Hcs ε hε0 hεc'
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ
  have hμ8C := (show μ / 8 ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * cs * (y₀ ^ 2 * a₀))) / 2 by linarith only [hμS]).trans
    (div_le_div_of_nonneg_right hst (by norm_num))
  have hrH := min_eq_left hμ8C
  have he1 : cH * ε ≤ cH * min ε₃ ε₅ := mul_le_mul_of_nonneg_left hεc' hcH
  have hβ := (HQ ε 0 hε0 hεε₃ le_rfl hB₀.le)
  rw [mul_zero, add_zero] at hβ
  have hsm := HS ε 0 hε0 hεε₄ le_rfl hB₄.le
  rw [mul_zero, add_zero] at hsm
  have key := H2q N K k Ω hgeom hkK hN ϱ hϱ₂ hsep W ε hε0 hεs₂' hW ν hν
    (hνl.trans (min_le_left _ _)) (hνK.trans (min_le_left _ _)) (hνl.trans (min_le_right _ _))
    (hνK.trans (min_le_right _ _)) hrl hrc (hβ.trans (min_le_left _ _))
    (hβ.trans (min_le_right _ _)) t ht0 ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_right hYB') _)
      (min_le_left _ _) (HB ε _ hε0 hεc' (mul_nonneg hcH hε0) he1))
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_left hYB) _)
      (min_le_right _ _) (HB ε _ hε0 hεc' (mul_nonneg hcH hε0) he1))
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ hsm hcond8 _ _ rfl rfl
    hHc.1 hcond' _ y₀ a₀ rfl hy₀ ha₀
    (hθS.trans (div_le_div_of_nonneg_right hst (by norm_num))) (le_min h8a (h8a.trans hμ8C))
    (hcH8.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (le_min le_rfl hμ8C) (by norm_num)) (by norm_num))
      (by linarith only [hϱ1])))
    εJ hεJ hJ
    ((div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans
      (by linarith only [hμW]))
    Qb hQb (μ / 8 / 32)
    (div_le_div_of_nonneg_right (le_min le_rfl hμ8C) (by norm_num)) c₁ z
  exact le_of_le_of_gaugeDefect_rate_eq (layerSumConst (Fintype.card ι) L) hrH hHc.2.2 hCW hεJ
    hX hLp (sq_nonneg _) hdd (inv_nonneg.2 (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _))
    (zpow_nonneg (layerScale_pos (k := k) (Ω := Ω) (by omega) z).le _) (Real.exp_pos _).le key

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35); `L ≥ 3`; the part `E` of the class is `Δ' = Δ - ½ Cᴴ C` (`hessianCurlDefect`), so
that the operator is `Δ_a` of (3.111), p. 417; VALUE norms only.

**The constrained Green operator `G̃ = (1 - H Qb) T⁻¹` in the scale-weighted norms at the print's
objects, at every small enough rate, with the constant chosen before the plaquette constant** (the
constrained Green operator of T. Bałaban, CMP 99 (1985), 389, pp. 418–422, in scale-weighted sup
norms, here `X_p → X_{p+2}`, `|p| ≤ 3`): for `L ≥ 3` and `a > 0` there is `μ₀ > 0`,
depending on `d`, `L`, `a` and the colour algebra with `b`, `τ`, such that for every
`0 < μ ≤ μ₀` there are `C ≥ 0`, `ε_* > 0`, `ϱ_*` and
`ν_*`, bound before the volume, the depth, the geometry, the separation and the background, with:
for every source `f` on the bonds with colour vectors `‖f(z, ν)‖ ≤ B ℓ(z)^p e^{-r₁ D(r(z), c)}`,
`r₁ ≥ μ / 256`, `‖(G̃ f)(x, ν)‖ ≤ C L^{|p|} B ℓ(x)^{p+2} e^{-(μ/256) D(r(x), c)}` at every
background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`. The output rate is the smallest input
rate: the form in which a bound of `G̃` is read by the correction `(A - G̃ 𝒲) t` of the Green
operators on the solutions of `t = s + Θ t` at a given rate
(`IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub`). Proof:
`IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows` at the
contour frame of the adjoint representation, with the regime of
`exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le`; `μ₀ = min(t, δ/8, ν/2, 4 t_*)`,
so that the rate of the class is `μ / 8` for every `ε ≤ ε_*`; the four further separation
conditions of the class (`8 θ ≤ μ/32`, `3 θ ≤ μ/512` and the counting conditions at `μ/64` and
`μ/512`) from one threshold. -/
theorem exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ p : ℤ, p.natAbs ≤ 3 → ∀ (c : ι → ZMod (towerSize L N K))
      (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ),
      μ / 8 / 32 ≤ r₁ →
      (∀ (z : ι → ZMod (towerSize L N K)) (ν₂ : ι),
        ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν₂)‖ ≤
          B * layerScale L k Ω z ^ p *
            Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω z) c))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ‖euclideanField (fun b' ↦ (((1 - constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qb.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          Qb.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ f)
          ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
        C * (L : ℝ) ^ p.natAbs * B * layerScale L k Ω x ^ (p + 2) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  have hL2 : 2 ≤ L := by omega
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK1, hεK, hK₀', hcg', hcK', hlam', hlamK', -, hεK',
    H⟩ := hΦ.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows hγ hε₀ hC hCad hρ hL2 ha
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ :=
    exists_rate_forall_log_div_sub_one_le hd hL1 (lt_min hlam hlam') (lt_min hlamK hlamK')
  obtain ⟨cH, CΞ, hcH, hCΞ, α₁, ϱ₂, ν₁', hα₁, HE⟩ :=
    exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL
  have hK4 : 0 < min (4 * K₀)⁻¹ (4 * K₀')⁻¹ :=
    lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκν' := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH hCΞ hqr
  obtain ⟨KQ, _CΞ', hKQ, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₂, ϱ₃, ν₂, hα₂, H7q⟩ := H7 q₂ hq₂
  have hεc : 0 < min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) :=
    lt_min (lt_min (lt_min hεK hεK') hα₁) (lt_min hα₂ (lt_min hε₃ hε₅))
  have hYB : 0 ≤ (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hYB' : 0 ≤ (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K' * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hP : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by positivity
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := min ((4 * K₀)⁻¹ / 4) ((4 * K₀')⁻¹ / 4))
    (ε₀ := min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)))
    (e₀ := cH * min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) + CΞ * 0)
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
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
    hεc.le (add_nonneg (mul_nonneg hcH hεc.le) (mul_nonneg hCΞ le_rfl)) (by positivity) hCad
    hP (by positivity) (by positivity) (by positivity) hκν
  have hR := HR _ hεc.le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCad ha
    hq₂.le (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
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
  have hZ : 0 < y₀ ^ 2 * a₀ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  refine ⟨min t (min (δ / 8) (min (ν / 2)
      (4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀)))))),
    lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν) (by positivity))),
    fun μ hμ hμ₀ ↦ ?_⟩
  have hμt : μ ≤ t := hμ₀.trans (min_le_left _ _)
  have hμδ : μ ≤ δ / 8 := hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμν : μ ≤ ν / 2 :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμS : μ ≤ 4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκμ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hκμ16 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 2)
  have hκμ1 := layerSumConst_nonneg (Fintype.card ι) L μ
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCad
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH hCΞ
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * L + 2 * Fintype.card ι))
  have hLp : 0 ≤ (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| := Real.rpow_nonneg (Nat.cast_nonneg L) _
  obtain ⟨X₀, hX₀d⟩ : ∃ X₀ : ℝ, X₀ = 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
        (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
            Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
              Fintype.card ι)) *
            (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
              Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                Fintype.card ι))) +
          c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
          (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) := ⟨_, rfl⟩
  have hX₀ : 0 ≤ X₀ := by
    rw [hX₀d]
    positivity
  have hQ₀ : 0 ≤ KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
      Fintype.card ι)) := mul_nonneg hKQ (Real.exp_pos _).le
  have hY₀ : 0 ≤ Fintype.card ι * (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) ^
      Fintype.card ι * KQ * (L : ℝ) ^ 2 * Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) :
        ℝ) + 1) * L + Fintype.card ι)) := by
    positivity
  have h2 : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hκμ16
  have hκμ32 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 4 / 2)
  have h4 : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 4 / 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hκμ32
  have h64 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 64)
  refine ⟨(X₀ + X₀ * layerSumConst (Fintype.card ι) L (μ / 8) *
      (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι))) * (2 * cs * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (μ / 8 / 2)) *
      (Fintype.card ι * (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) ^ Fintype.card ι *
        KQ * (L : ℝ) ^ 2 * Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) *
          L + Fintype.card ι))) * X₀ * (L : ℝ) ^ 2 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (μ / 8 / 4 / 2))) *
      layerSumConst (Fintype.card ι) L (μ / 8 / 64),
    min (min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅))) ε₄,
    max (max (max ϱK ϱK') (max ϱν (max ϱ₂ ϱ₃)))
      (max (max (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L)
          (2 * Fintype.card ι * ((L : ℝ) + 2) + 3))
        (max (max (4 * Fintype.card ι * (L : ℝ)) (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L))
          (max (max (1 + 4 * Fintype.card ι * Real.log L / (t / 2))
              (1 + 16 * Fintype.card ι * Real.log L / μ))
            (max (max (1 + 4 * Fintype.card ι * Real.log L / (μ / 8))
                (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 2)))
              (max (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
                  min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))))
                (max (1 + 2 * 8 * Real.log L / (μ / 4))
                  (max (max (1 + 2 * 8 * Real.log L / (μ / 16))
                      (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 4 / 2)))
                    (max (1 + 2 * 3 * Real.log L / (μ / 8 / 32))
                      (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 64)))))))))),
    max (max ν₀ ν₁') (max ν₂ (12 * L + 16 * Fintype.card ι + 16)), ?_, lt_min hεc hε₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs' hW Qb hQb p hp c f B r₁ hr₁ hf x ν₁ ↦ ?_⟩
  · have hcs2 : 0 ≤ 2 * cs * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| :=
      mul_nonneg (mul_nonneg (by norm_num) hcs.le) hLp
    exact mul_nonneg (add_nonneg hX₀ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hX₀ hκμ8) hQ₀) hcs2)
        (sq_nonneg _)) h2) hY₀) hX₀) (sq_nonneg _)) h4)) h64
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨⟨hϱK, hϱK'⟩, hϱν, hϱ₂, hϱ₃⟩, ⟨hϱR, hϱA⟩, ⟨hϱA₂, hϱA₃⟩, ⟨hϱ', hϱμ⟩, ⟨hϱ8, hϱH⟩,
    hϱS, hϱ8θ, ⟨hϱG, hϱGc⟩, hϱ3, hϱ64⟩ := hϱ
  obtain ⟨⟨hN₀, hN₁⟩, hN₂, hN₃⟩ := hN
  have hϱ1 : 1 < ϱ := hϱK1.trans_le hϱK
  have hε' : ε ≤ min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) := hεs'.trans (min_le_left _ _)
  have hεε₄ : ε ≤ ε₄ := hεs'.trans (min_le_right _ _)
  have hεK1 : ε ≤ εK := hε'.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hεK2 : ε ≤ εK' := hε'.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hεα₁ : ε ≤ α₁ := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεα₂ : ε ≤ α₂ := hε'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₃ : ε ≤ ε₃ :=
    hε'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hW2 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεα₂ (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₃ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW2 Qb hQb
  have He := HE N K k Ω hgeom hkK hN₁ ϱ hϱ₂ hsep W ε hε0 hεα₁ hW (fun _ _ ↦ 0) 0 le_rfl
    (fun c i ↦ by simp) (fun c i ↦ by simp) 0 (by ext p q; simp)
  rw [sub_zero] at He
  obtain ⟨hrl, hrc⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have hcond8 := counting_le_of_one_add_le (Fintype.card ι) (div_pos hμ (by norm_num)) hϱ8
  have hcH8 := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ (by norm_num)) (by norm_num)) hϱH
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱ'
  have hθS := mul_log_div_sub_one_le_half_of_one_add_le htS hϱ1 hϱS
  have h8a : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱ8θ).trans_eq
      (by ring)
  have hθG' : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 4 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱG).trans_eq
      (by ring)
  have hcG' := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos (div_pos hμ (by norm_num)) (by norm_num)) (by norm_num)) hϱGc
  have h3θ' : 3 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 64 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos (div_pos hμ (by norm_num))
      (by norm_num)) hϱ1 hϱ3).trans_eq (by ring)
  have h64' := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ (by norm_num)) (by norm_num)) hϱ64
  have hHc := Hcs ε hε0 hε'
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ
  have hμ8C := (show μ / 8 ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * cs * (y₀ ^ 2 * a₀))) / 2 by linarith only [hμS]).trans
    (div_le_div_of_nonneg_right hst (by norm_num))
  have hrH := min_eq_left hμ8C
  have he0 : 0 ≤ cH * ε + CΞ * 0 := add_nonneg (mul_nonneg hcH hε0) (mul_nonneg hCΞ le_rfl)
  have he1 : cH * ε + CΞ * 0 ≤ cH * min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) + CΞ * 0 :=
    add_le_add_left (mul_le_mul_of_nonneg_left hε' hcH) _
  have key := H N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 hN₀ (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK hV.2.2.2 hϱK' (by linarith only [hϱA]) hϱA₂ hϱA₃
    hsep contourFamily isContourChoice_contourFamily W ε hε0 hεK1 hεK2 hW
    (2 * (Fintype.card ι + 1) * L) hϱR ν hν hrc ν hν (hνl.trans (min_le_left _ _))
    (hνK.trans (min_le_left _ _)) hrl (hνl.trans (min_le_right _ _))
    (hνK.trans (min_le_right _ _)) hrc Qb q₂ KQ hq₂.le hKQ Hc.1 Hc.2.1 Hc.2.2.1
    (hessianCurlDefect b τ htr hb W) (cH * ε + CΞ * 0) he0 He.1 He.2
    ((HQ ε 0 hε0 hεε₃ le_rfl hB₀.le).trans (min_le_left _ _))
    ((HQ ε 0 hε0 hεε₃ le_rfl hB₀.le).trans (min_le_right _ _)) t ht0.le ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_right hYB') _)
      (min_le_left _ _) (HB ε _ hε0 hε' he0 he1))
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_left hYB) _)
      (min_le_right _ _) (HB ε _ hε0 hε' he0 he1))
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ
    (HS ε 0 hε0 hεε₄ le_rfl hB₄.le) hcond8 _ _ rfl rfl hHc.1 (t / 2) (half_pos ht0)
    (by linarith only []) hcond' _ y₀ a₀ rfl hy₀ ha₀
    (hθS.trans (div_le_div_of_nonneg_right hst (by norm_num))) (le_min h8a (h8a.trans hμ8C))
    (hcH8.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (le_min le_rfl hμ8C) (by norm_num)) (by norm_num))
      (by linarith only [hϱ1])))
    (by rw [hrH]; exact hθG') (by rw [hrH]; exact hcG') (by rw [hrH]; exact h3θ')
    (by rw [hrH]; exact h64')
  have hB0 : 0 ≤ B := by
    have h1 := (norm_nonneg _).trans (hf x ν₁)
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h1 (Real.exp_pos _))
      (zpow_pos (layerScale_pos (k := k) (Ω := Ω) (by omega) x) _)
  subst hX₀d
  exact le_of_le_of_constrainedGreen_rate_eq (layerSumConst (Fintype.card ι) L) hrH hHc.2.2
    hX₀ hκμ8 hQ₀ hLp (sq_nonneg _) h2 hY₀ h4 (pow_nonneg (Nat.cast_nonneg L) _) h64 hB0
    (zpow_nonneg (layerScale_pos (k := k) (Ω := Ω) (by omega) x).le _)
    (key.2 p hp c f B r₁ ((div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans hr₁)
      hf x ν₁).2.1

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35), with the bound `ε_J ℓ⁻³` of the current; `L ≥ 3`; VALUE norms only; the sources
`s` at the weight `ℓ⁻¹` (the columns `𝒲ᴴ H_m e_c` of
`exists_norm_gaugeDefect_conjTranspose_hessianCurlDefect_le`).

**The correction `(A - G̃ 𝒲) t` of the Green operators on the solutions of `t = s + Θ t` at the
print's objects, at every small enough rate, with the constants chosen before the plaquette
constant and the bound of the current** (`A = D G′⁻¹ R`, `𝒲 = Δ D G′⁻¹ R`,
`Θ = 𝒲ᴴ A - 𝒲ᴴ G̃ 𝒲`, `G̃ = (1 - H Qb) T_c⁻¹`, `T_c = G⁻¹(Qb) + Δ'`; the two terms of the correction
of the constrained minimiser of the pulled form, (3.126), p. 420): for `L ≥ 3` and `a > 0` there
is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are `C₃, C₄ ≥ 0`, `ε_* > 0`, `ε_J* > 0`,
`ϱ_*` and `ν_*`, depending on `d`, `L`, `a`, `μ` and the colour algebra with `b`, `τ`, `π`, bound
before the volume, the depth, the geometry, the separation and the background, such that at every
background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`,
`0 ≤ ε_J ≤ ε_J*`, every solution of `t = s + Θ t` with
`‖s(y)‖ ≤ A' ℓ(y)⁻¹ e^{-(μ/256) D(y, c₀)}` has `‖(A t)(x, ν)‖ ≤ C₃ A' e^{-(μ/256) D(x, c₀)}` and
`‖(G̃ 𝒲 t)(x, ν)‖ ≤ C₄ ε_J A' e^{-(μ/256) D(x, c₀)}`. Proof:
`IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub` at the contour
frame of the adjoint representation and `p = -1`, the bound of `G̃ : X_{-2} → X_0` from
`exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow` at its rate `μ/256`
(`μ₀ = min(μ₀(G̃), 256 λ₀)`), `τ_r(a⋆) = τ_r(a)` from `map_star_of_forall_mul_star_nonneg`, and the
smallness `C₁ ε_J + C₂ ε_J² X ≤ 1/2` at `ε_J ≤ min 1 (1/(4 (C₁ + C₂ X + 1)))`. -/
theorem exists_norm_wardCorrection_hessianCurlDefect_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₃ C₄ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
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
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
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
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦
              (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ fun y ↦ u y.1)
                ⟨q, mem_univ _⟩)) (x, ν)‖ ≤
            C₃ * A' * Real.exp (-(μ / 8 / 32 *
              layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) ∧
          ‖euclideanField (fun l' ↦ (((1 - constrainedMinimizer
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                  (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                  (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                  (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                  (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
            fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
                ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                  (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ fun y ↦ u y.1)
                    ⟨q, mem_univ _⟩)) j.1)
            ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            C₄ * εJ * A' * Real.exp (-(μ / 8 / 32 *
              layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  have hL2 : 2 ≤ L := by omega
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
  refine (hΦ.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub b
    (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hL2 ha (-1)).elim
    fun C₁ h ↦ h.elim fun C₂ h ↦ h.elim fun C₃ h ↦ h.elim fun C₄ h ↦ h.elim fun lam₀ h ↦
      h.elim fun ϱ₀ h ↦ h.elim fun ε₂ h ↦ h.elim fun ν₀ h4 ↦ ?_
  have hC₁ := h4.1
  have hC₂ := h4.2.1
  have hC₃ := h4.2.2.1
  have hC₄ := h4.2.2.2.1
  have hlam₀ := h4.2.2.2.2.1
  have hε₂ := h4.2.2.2.2.2.1
  have H4 := h4.2.2.2.2.2.2
  have hsmall : ∀ X : ℝ, 0 ≤ X → ∃ e : ℝ, 0 < e ∧ ∀ x : ℝ, 0 ≤ x → x ≤ e →
      C₁ * x + C₂ * x ^ 2 * X ≤ 1 / 2 := fun X hX ↦
    ⟨min 1 (1 / (4 * (C₁ + C₂ * X + 1))), lt_min one_pos (by positivity), fun x hx0 hx ↦ by
      have hb : x * (4 * (C₁ + C₂ * X + 1)) ≤ 1 :=
        (le_div_iff₀ (by positivity)).1 (hx.trans (min_le_right _ _))
      have hm := mul_le_mul_of_nonneg_left
        (pow_le_of_le_one hx0 (hx.trans (min_le_left _ _)) two_ne_zero) (mul_nonneg hC₂ hX)
      nlinarith [hm, hb, hx0]⟩
  obtain ⟨μ₃, hμ₃, H3⟩ := exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow b τ htr hb
    (ι := ι) (κ := κ) hL ha
  refine ⟨min μ₃ (256 * lam₀), lt_min hμ₃ (by positivity), fun μ hμ hμ₀ ↦ ?_⟩
  obtain ⟨C, εs₃, ϱs₃, νs₃, hC0, hεs₃, H3'⟩ := H3 μ hμ (hμ₀.trans (min_le_left _ _))
  have hμl : μ / 8 / 32 ≤ lam₀ := by linarith only [hμ₀.trans (min_le_right _ _)]
  have hCG : 0 ≤ C * (L : ℝ) ^ ((-1 : ℤ) - 1).natAbs :=
    mul_nonneg hC0 (pow_nonneg (Nat.cast_nonneg L) _)
  have hX : 0 ≤ Real.exp ((μ / 8 / 32 + μ / 8 / 32) * Fintype.card ι) *
      (C * (L : ℝ) ^ ((-1 : ℤ) - 1).natAbs) := mul_nonneg (Real.exp_pos _).le hCG
  obtain ⟨eJ, heJ, HJ⟩ := hsmall _ hX
  refine ⟨2 * C₃, 2 * Real.exp ((μ / 8 / 32 + μ / 8 / 32) * Fintype.card ι) *
      (C * (L : ℝ) ^ ((-1 : ℤ) - 1).natAbs) * C₄, min ε₂ εs₃,
    eJ, max ϱ₀ ϱs₃, max ν₀ νs₃,
    mul_nonneg (by norm_num) hC₃,
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hCG) hC₄,
    lt_min hε₂ hεs₃, heJ,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb c₀ u s A' hu hs
      x ν ↦ ?_⟩
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hϱ)
      (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y hy)
  have key := H4 N K k Ω hgeom hkK (Nat.zero_le _) ((le_max_left _ _).trans hN) hsep₀
    univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W ε hε0 (hεs.trans (min_le_left _ _)) hW εJ hεJ hJ c₀ _
    (C * (L : ℝ) ^ ((-1 : ℤ) - 1).natAbs) (μ / 8 / 32) hCG
    (div_nonneg (div_nonneg hμ.le (by norm_num)) (by norm_num)) hμl
    (fun f B r₁ hr₁ hf x' ν' ↦ H3' N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ
      ((le_max_right _ _).trans hϱ) hsep W ε hε0 (hεs.trans (min_le_right _ _)) hW Qb hQb
      ((-1 : ℤ) - 1) (by decide) c₀ f B r₁ hr₁ hf x' ν')
    (HJ εJ hεJ hεJs) u s A' hu hs
  have hk := key.2 x ν
  refine ⟨hk.1.trans_eq ?_, hk.2.trans_eq ?_⟩
  · rw [show ((-1 : ℤ) + 1) = 0 by norm_num, zpow_zero]
    ring
  · rw [show ((-1 : ℤ) - 1 + 2) = 0 by norm_num, zpow_zero]
    ring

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

/-- Said first: a WITNESS, at the colour algebra of the complex `2 × 2` matrices with `b`, `τ` as
in `norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_curved_witness` and any `π` with the
trace property of the current; depth `K = k = 1`; the data of
`towerLevelLineSum_rows_of_plaquette_witness` at the theorem's `ε_*`; the bound of the current is
read off the background, `ε_J = ∑_l ‖J(l)‖ ℓ(l)³`.

**The hypotheses of `exists_norm_gaugeDefect_conjTranspose_hessianCurlDefect_le` hold together at a
curved background, and its conclusion holds there**: for `L ≥ 3`, directions `μ₀ < ν₀` and
`a > 0`, with the theorem's rate `λ₂ > 0` and `C₂`, there are a base `N + 1`, a geometry `Ω` with a
coarse bond, a background `W` of `2 × 2` unitaries whose plaquette in the plane `(μ₀, ν₀)` is not
`1` at any site, and `ε_J ≥ 0` bounding its current by `ε_J ℓ⁻³`, such that the bound of the
columns `𝒲ᴴ H_m e_c` holds for every bond-colour `c` and every site. The theorem is applied at
`N = ν_*`, `ϱ = ϱ_*` and `ε = ε_*`.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background; its
regime-dependent hypotheses (the budgets, the rates, the separation and counting conditions, the
smallness of the bootstrap) are compiled implications inside the theorem; (iii) non-degeneracy:
the curvature and a coarse bond are stated in the same example. Not (ii). NOT shown: `ε_J > 0`,
or a lower bound of the columns. -/
theorem norm_gaugeDefect_conjTranspose_hessianCurlDefect_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ lam₂ C₂ : ℝ, 0 < lam₂ ∧ 0 ≤ C₂ ∧ ∃ (N : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧ 0 ≤ εJ ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      ∀ (c₁ : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (z : ι → ZMod (towerSize L (N + 1) 1)),
        ‖euclideanField (fun w : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
          ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ
            fun y ↦ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
              ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun b' ↦
                ((constrainedMinimizer (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
                    (cellKernelMatrix L 1 Ω (fun c z ↦
                      gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
                    (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
                  (Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
                  diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))
                    L 1 Ω × κ ↦ (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
                  Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
          C₂ * εJ * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            layerScale L 1 Ω z ^ (-1 : ℤ) *
            Real.exp (-(lam₂ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω z
              (if layer 1 Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
                else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L (N + 1) 1)))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨lam₂, C₂, hlam₂, hC₂, εs, ϱs, νs, hεs, H⟩ :=
    exists_norm_gaugeDefect_conjTranspose_hessianCurlDefect_le b τ htr hb (ι := ι) (κ := κ) hL
      ha proj hproj
  obtain ⟨Ω, W, -, hgeom, hsep, -, -, hW, -, -, hcurv, hne, -⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs one_pos
  have hL1 : 1 ≤ L := by omega
  have hJ0 : ∀ l ∈ (univ : Finset (LatticeLink (ι → ZMod (towerSize L (νs + 1) 1)) ι)),
      0 ≤ ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 1) 1))) proj 1 W l‖ *
        layerScale L 1 Ω l.site ^ 3 := fun l _ ↦
    mul_nonneg (norm_nonneg _) (pow_nonneg (layerScale_pos (k := 1) (Ω := Ω) hL1 _).le 3)
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L (νs + 1) 1)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 1) 1))) proj 1 W l‖ ≤
        (∑ l' : LatticeLink (ι → ZMod (towerSize L (νs + 1) 1)) ι,
          ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 1) 1))) proj 1 W l'‖ *
            layerScale L 1 Ω l'.site ^ 3) / layerScale L 1 Ω l.site ^ 3 := fun l ↦ by
    rw [le_div_iff₀ (pow_pos (layerScale_pos (k := 1) (Ω := Ω) hL1 _) 3)]
    exact single_le_sum hJ0 (mem_univ l)
  refine ⟨lam₂, C₂, hlam₂, hC₂, νs, Ω, W, _, hcurv, hne, sum_nonneg hJ0, hJ, ?_⟩
  intro Qb c₁ z
  exact H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl hW
    _ (sum_nonneg hJ0) hJ Qb rfl c₁ z

/-- Said first: a WITNESS, at the colour algebra of the complex `2 × 2` matrices with `b`, `τ` as
in `norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_curved_witness`; depth `K = k = 1`; the
data of `towerLevelLineSum_rows_of_plaquette_witness` at the theorem's `ε_*`; the rate at its
largest value `μ = μ₀`.

**The hypotheses of `exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow` hold together
at a curved background, and its conclusion holds there**: for `L ≥ 3`, directions `μ₀ < ν₀` and
`a > 0`, with the theorem's `μ₀ > 0` and its constant `C` at `μ₀`, there are a base `N + 1`, a
geometry `Ω` with a coarse bond and a background `W` of `2 × 2` unitaries whose plaquette in the
plane `(μ₀, ν₀)` is not `1` at any site, such that the bound of `G̃ : X_p → X_{p+2}` holds for
every `|p| ≤ 3`, every source and every input rate `r₁ ≥ μ₀ / 256`. The theorem is applied at
`N = ν_*`, `ϱ = ϱ_*` and `ε = ε_*`.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background; its
regime-dependent hypotheses (the budgets, the rates, the separation and counting conditions, the
smallness of the bootstrap) are compiled implications inside the theorem; (iii) non-degeneracy:
the curvature and a coarse bond are stated in the same example. Not (ii). NOT shown: a lower bound
of `G̃ f`. -/
theorem norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧ ∃ (N : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      ∀ p : ℤ, p.natAbs ≤ 3 → ∀ (c : ι → ZMod (towerSize L (N + 1) 1))
        (f : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → ℂ) (B r₁ : ℝ),
        r₀ / 8 / 32 ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L (N + 1) 1)) (ν₂ : ι),
          ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν₂)‖ ≤
            B * layerScale L 1 Ω z ^ p *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω z) c))) →
        ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν₁ : ι),
        ‖euclideanField (fun b' ↦ (((1 - constrainedMinimizer
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ f)
            ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
          C * (L : ℝ) ^ p.natAbs * B * layerScale L 1 Ω x ^ (p + 2) *
            Real.exp (-(r₀ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω x) c))) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨r₀, hr₀, H⟩ := exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨C, εs, ϱs, νs, hC, hεs, H'⟩ := H r₀ hr₀ le_rfl
  obtain ⟨Ω, W, -, hgeom, hsep, -, -, hW, -, -, hcurv, hne, -⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs one_pos
  refine ⟨r₀, C, hr₀, hC, νs, Ω, W, hcurv, hne, ?_⟩
  intro Qb p hp c f B r₁ hr₁ hf x ν₁
  exact H' (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl
    hW Qb rfl p hp c f B r₁ hr₁ hf x ν₁

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.le_of_le_of_gaugeDefect_rate_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.le_of_le_of_gaugeDefect_rate_eq

/-- info:
'LatticeGauge.Multiscale.le_of_le_of_constrainedGreen_rate_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.le_of_le_of_constrainedGreen_rate_eq

/-- info:
'LatticeGauge.Multiscale.exists_norm_gaugeDefect_conjTranspose_hessianCurlDefect_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_gaugeDefect_conjTranspose_hessianCurlDefect_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow

/-- info:
'LatticeGauge.Multiscale.exists_norm_wardCorrection_hessianCurlDefect_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_wardCorrection_hessianCurlDefect_le

/-- info:
'LatticeGauge.Multiscale.norm_gaugeDefect_conjTranspose_hessianCurlDefect_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_gaugeDefect_conjTranspose_hessianCurlDefect_curved_witness

/-- info:
'LatticeGauge.Multiscale.norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow_curved_witness
