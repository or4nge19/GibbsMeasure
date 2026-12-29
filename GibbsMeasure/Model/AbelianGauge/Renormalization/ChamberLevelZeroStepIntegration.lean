/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepBackground
public import GibbsMeasure.Model.ChamberDirac.BlockScaling

/-!
# The block Gaussian integration of the step at level zero

Route step A3 of `thm:rgnl-current-step` at `k = 0` (QED3.tex 31a47c5
prop:rg-step-density-identity, proof l.10812–10850, at `k = 0`; l.12730–12741), a NEW statement
and not the `k ≥ 1` one with its restriction dropped: the level-zero density lives on the chamber
modes with the weight `48⁻¹` in its quadratic form, and its operator is the fine operator
`D_0(B) = D_B + μ` itself, not the coarse operator of a previous step. The print: "For `k = 0`
both formulas follow directly from `b̄_0 = b_L`, `H_0 = 1`, `Σ_0^+ = Γ_0`, `𝒬_0^+ = 𝒜_0`"
(eq:rg-step-compressed-identities, l.10435–10438), with eq:rg-step-unscaled-coarse
(l.10416–10419, `D_1^0 = b_L - b_L² 𝒜_0 Γ_0 𝒜_0♯`) and eq:rg-step-coarse-scaling (l.10467–10472,
`D_1^0 R_L = L⁻¹ R_L D_1(B')`, `b_L H_0 Γ_0 𝒜_0♯ R_L = R_L H_1(B')`); the block integration "at
`k = 0` is the identity `∫ dΨ e^{-⟨Ψ̄, F_0(𝒯) Ψ⟩^ch} G = det F_0(𝒯) ∫ dμ_I(W) G(W̄, Γ_0(𝒯) W)` on
the entire `192 n_0`-mode space" (l.10838–10849).

* `AffineSignedPerm.blockPenaltyCoeff_one`: `b_1 = 1`, hence `b̄_0 = b_1 / L = b_L`.
* `AbelianGauge.chamberSitePhase_level_zero_eq_one`,
  `AbelianGauge.chamberSitePhase_zero_add_one_siteCast`,
  `AbelianGauge.torusBlockIndex_pow_zero_add_one_siteCast`: `H_0 = 1` on the phases and blocks:
  the nested phase of depth `0` is one, that of depth `1` is the one-step block phase `χ_B` of
  level zero, and the blocks of side `L^{0+1}` are the chamber blocks of `(EX₀)`.
* `AbelianGauge.terminalCoarseMaps_levelZero_eq_smul_coarseOperatorC` (a THEOREM, no premise):
  `D_1^0(B) = b_L - b_L² 𝒜_0 Γ_0 𝒜_0♯ = L⁻¹ D_1(B)`, `D_1` the level-one coarse operator (blocks of
  side `L`, mesh `L⁻¹`, penalty `b_1`, mass `L μ`) of the same connection on the same torus;
  `AbelianGauge.terminalFieldMaps_levelZero_eq_meanFieldC`: `b_L Γ_0 𝒜_0♯ = H_1`;
  `AbelianGauge.terminalCoarseMaps_levelZero_step`: at the composite connection
  `L^{1/2} H_1^ph A' + 𝒞'_L + A_χ` of the step, `D_1` is the operator of the OUTPUT density on
  `(ℤ/L L^0 N)³` (charge `L^{1/2} q`, character `L^{-1/2} α_χ`): the level-zero twin of
  `terminalCoarseMaps_coarseOperatorC_step`, which needs `1 ≤ k`, `F_∞` and `K_k` invertible.
* `AffineSignedPerm.berezinPartial_exp_blockAction_smul_mul_map_pairMap`: the block formula for
  a weighted fine operator `a R` (the chamber weight `a = 48⁻¹` of the counting generators).
* `AbelianGauge.val_blockIntegral_chamberLevelZeroDensity` (A3₀): the block integral of the
  level-zero density at the gauge-free averages of a background `B` is
  `e^c det F_0(B) / det D_0(A_χ)` times `e^{-⟨Ψ̄', D_1(B) Ψ'⟩}` times the Gaussian integral of the
  fluctuation exponent at the substituted fields. The `48`s cancel: `K_0 = 48⁻¹ F_0` in the
  counting generators (F8 (b)). The premise is the print's domain ("`Γ_0(B)` exists for `k = 0`",
  l.10341–10345), not a reduction; witness
  `isUnit_det_terminalFineMaps_levelZero_chamberSeamField`.

## References

* QED3.tex 31a47c5: l.10341–10345 (the domain), l.10360–10440 (the two-level identities),
  l.10444–10472 (the scaling), prop:rg-step-density-identity proof l.10800–10850.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra

namespace AffineSignedPerm

/-- **The level-one penalty is `b = 1`** (QED3.tex 31a47c5 l.6893–6894, l.10371:
`b_k = b(1 - L⁻¹)/(1 - L^{-k})`; at `k = 1` this is `b`, so `b̄_0 = b_1 / L = b_L`, l.10436):
`b_1 = (1 - L⁻¹)/(1 - L⁻¹) = 1` for `L ≠ 1`. -/
theorem blockPenaltyCoeff_one {L : ℝ} (hL : L ≠ 1) : blockPenaltyCoeff L 1 = 1 := by
  rw [blockPenaltyCoeff, pow_one]
  exact div_self (sub_ne_zero.2 fun h ↦ hL (inv_eq_one.1 h.symm))

section Weighted

variable {V B s G : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Fintype s]
  [DecidableEq s] [LinearOrder (V × s)] [LinearOrder (B × s)] [Fintype G] [LinearOrder G]
  (β : V → B) (ψ : V → ℂˣ) {N : ℕ}

/-- **The block formula for a weighted fine operator** (QED3.tex 31a47c5 l.10838–10849 at the
chamber weight): if the fine matrix of the block action is `𝒟 = a R` and the coefficient of the
block pairing is `a b_L N` (`N` sites in each block), the block integral of an interaction in
substituted generators is `det (a F)` times the Gaussian of `c² N a D⁰` times the Gaussian integral
at the fields `(a F)^{-T} P₀ W + c (P₀ᵀ H)ᵀ Ψ'`, `P₁ W̄ + c (P₁ᵀ H̄)ᵀ Ψ̄'`, where `F = R + b_L 𝒜♯𝒜`,
`D⁰ = b_L - b_L² 𝒜 F⁻¹ 𝒜♯` and `H = b_L F⁻¹ 𝒜♯` are the operators of `R` at the penalty `b_L`
(the weight scales `F` and `D⁰` and leaves `H` unchanged, `ChamberDirac.terminalFineMaps_smul`).
Domain: `F` invertible. -/
theorem berezinPartial_exp_blockAction_smul_mul_map_pairMap
    [Module ℚ (ExteriorAlgebra ℂ ((B × s) ×ₗ Fin 2 → ℂ))]
    [Module ℚ (ExteriorAlgebra ℂ (((V × s) ×ₗ Fin 2 → ℂ) × ((B × s) ×ₗ Fin 2 → ℂ)))]
    (hN0 : N ≠ 0) (hN : ∀ e, #{v | β v = e} = N) {a : ℝ} (ha : a ≠ 0)
    (R 𝒟 : Matrix (V × s) (V × s) ℂ) (h𝒟 : 𝒟 = (a : ℂ) • R) (bL : ℝ) (b c : ℂ)
    (hb : b = ((a * bL : ℝ) : ℂ) * N)
    (hF : IsUnit (ChamberDirac.terminalFineMaps R (blockAverageUnits (s := s) β ψ)
      (blockLiftUnits (s := s) β ψ) bL).det) (P₀ P₁ : Matrix (V × s) G ℂ)
    (y : ExteriorAlgebra ℂ (G ×ₗ Fin 2 → ℂ)) :
    berezinPartial (Pi.basisFun ℂ ((V × s) ×ₗ Fin 2))
        (IsNilpotent.exp (blockAction 𝒟 (blockAverageUnits (s := s) β ψ)
          (blockAverageUnits (s := s) β fun v ↦ (ψ v)⁻¹) b
          (fun z ↦ c • (Pi.single (toLex (z, 0)) 1 : (B × s) ×ₗ Fin 2 → ℂ))
          (fun z ↦ c • (Pi.single (toLex (z, 1)) 1 : (B × s) ×ₗ Fin 2 → ℂ))) *
          ExteriorAlgebra.map (LinearMap.inl ℂ _ _) (ExteriorAlgebra.map (pairMap P₀ P₁) y)) =
      ((a : ℂ) • ChamberDirac.terminalFineMaps R (blockAverageUnits (s := s) β ψ)
          (blockLiftUnits (s := s) β ψ) bL).det •
        (IsNilpotent.exp (gaussianForm ((c ^ 2 * N * a) • ChamberDirac.terminalCoarseMaps R
            (blockAverageUnits (s := s) β ψ) (blockLiftUnits (s := s) β ψ) bL)) *
          berezinPartial (Pi.basisFun ℂ ((V × s) ×ₗ Fin 2))
            (ExteriorAlgebra.map (LinearMap.inl ℂ _ _) (IsNilpotent.exp (gaussianForm 1)) *
              ExteriorAlgebra.map (LinearMap.inl ℂ _ ((B × s) ×ₗ Fin 2 → ℂ) ∘ₗ
                  pairMap (((a : ℂ) • ChamberDirac.terminalFineMaps R
                    (blockAverageUnits (s := s) β ψ) (blockLiftUnits (s := s) β ψ) bL)⁻¹ᵀ *
                    P₀) P₁ +
                LinearMap.inr ℂ ((V × s) ×ₗ Fin 2 → ℂ) _ ∘ₗ
                  (c • pairMap (P₀ᵀ * ChamberDirac.terminalFieldMaps R
                    (blockAverageUnits (s := s) β ψ) (blockLiftUnits (s := s) β ψ) bL)ᵀ
                    (P₁ᵀ * ChamberDirac.terminalFieldMaps Rᵀ
                      (blockAverageUnits (s := s) β fun v ↦ (ψ v)⁻¹)
                      (blockLiftUnits (s := s) β fun v ↦ (ψ v)⁻¹) bL)ᵀ)) y)) := by
  subst h𝒟 hb
  have hK : IsUnit (ChamberDirac.terminalFineMaps ((a : ℂ) • R)
      (blockAverageUnits (s := s) β ψ) (blockLiftUnits (s := s) β ψ) (a * bL)).det := by
    rw [ChamberDirac.terminalFineMaps_smul, Matrix.det_smul]
    exact ((Complex.ofReal_ne_zero.2 ha).isUnit.pow _).mul hF
  have key := berezinPartial_exp_blockAction_mul_map_pairMap_of_decidableEq β ψ hN0 hN
    ((a : ℂ) • R) (a * bL) c P₀ P₁ y hK
  rw [ChamberDirac.terminalFineMaps_smul, ChamberDirac.terminalCoarseMaps_smul _ _ _ _ _ ha,
    ChamberDirac.terminalFieldMaps_smul _ _ _ _ _ ha, Matrix.transpose_smul,
    ChamberDirac.terminalFieldMaps_smul _ _ _ _ _ ha, smul_smul] at key
  exact key

end Weighted

end AffineSignedPerm

namespace ExteriorAlgebra.WeightedEven

/-- **Separating the background quadratic term of a density without interaction**: the Gaussian
density with quadratic action `A` and interaction `0` is the density with action `B` and
interaction `-⟨Ψ̄, (A - B) Ψ⟩` (`gaussianDensity_eq_gaussianDensity_add` at `V = 0`). -/
theorem gaussianDensity_zero_eq_gaussianDensity_gaussianFormEven {κ : Type*} [Fintype κ]
    [LinearOrder κ] [DecidableEq κ] (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)]
    (D₀ A B : Matrix κ κ ℂ) (c : ℂ) :
    gaussianDensity w D₀ A c 0 = gaussianDensity w D₀ B c (gaussianFormEven w (A - B)) := by
  rw [gaussianDensity_eq_gaussianDensity_add w D₀ A B c 0, zero_add]

end ExteriorAlgebra.WeightedEven

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

/-! ### `H_0 = 1`: the phases and blocks of depth `0` and `1` -/

section Phases

variable (L N : ℕ)

/-- **The nested phase of depth zero is one** (QED3.tex 31a47c5 l.10630, `H_0 = 1`; l.7640–7643:
`τ_0 = 0`, no block centre below the site): `chamberSitePhase L 0 q B = 1` for every link field. -/
theorem chamberSitePhase_level_zero_eq_one {T : ℕ} (q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) : chamberSitePhase L 0 q B = 1 := by
  funext x
  ext
  simp [chamberSitePhase, coe_expPhaseC, nestedPhaseMap_apply, nestedContourSumₗ,
    LinearMap.complexExtend_apply]

variable [NeZero L] [NeZero N]

/-- **The blocks of side `L^{0+1}` are the chamber blocks of level zero**: on a torus
`T = L N = L^{0+1} N`, `⌊x / L^{0+1}⌋ = ⌊x / L⌋`. -/
theorem torusBlockIndex_pow_zero_add_one_siteCast {T : ℕ} (h₀ : T = L * N)
    (h : T = L ^ (0 + 1) * N) (x : Fin 3 → ZMod T) :
    torusBlockIndex (L ^ (0 + 1)) N (siteCast h x) = torusBlockIndex L N (siteCast h₀ x) := by
  have hv : ∀ {M : ℕ} (e : T = M) (μ : Fin 3), (siteCast e x μ).val = (x μ).val := fun e μ ↦ by
    subst e
    rw [siteCast_rfl]
  funext μ
  apply ZMod.val_injective
  rw [val_torusBlockIndex, val_torusBlockIndex, hv h, hv h₀, zero_add, pow_one]

/-- **The nested phase of depth one is the one-step block phase of level zero** (QED3.tex
31a47c5 l.10362–10367 at `k = 0`, `𝒬_1 = Q 𝒬_0`, `𝒬_0^+ = 𝒜_0 = Q(B) J*`, l.10435–10438): on the
level-zero torus `T = L^0 (L N)`, `ψ_1(x) = ψ_0(x) χ_B(⌊x/L^0⌋) = χ_B(x)`. -/
theorem chamberSitePhase_zero_add_one_siteCast {T : ℕ} [NeZero T] (hT : T = L ^ 0 * (L * N))
    (h₀ : T = L * N) (q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (x : Fin 3 → ZMod T) :
    chamberSitePhase L (0 + 1) q B x = chamberBlockPhase L 0 N q B (siteCast h₀ x) := by
  have hv : ∀ {M : ℕ} (e : T = M) (μ : Fin 3), (siteCast e x μ).val = (x μ).val := fun e μ ↦ by
    subst e
    rw [siteCast_rfl]
  have hx : torusBlockIndex (L ^ 0) (L * N) (siteCast hT x) = siteCast h₀ x := by
    funext μ
    apply ZMod.val_injective
    rw [val_torusBlockIndex, hv hT, hv h₀, pow_zero, Nat.div_one]
  rw [chamberSitePhase_succ L 0 N hT q B x, chamberSitePhase_level_zero_eq_one, Pi.one_apply,
    one_mul, hx]

end Phases

/-! ### The coarse operator and the field maps of the step at level zero -/

section LevelZero

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- **A3 at level zero: the coarse operator of the step** (QED3.tex 31a47c5
eq:rg-step-unscaled-coarse l.10416–10419 and eq:rg-step-coarse-scaling l.10467–10469 at `k = 0`,
"both formulas follow directly from `b̄_0 = b_L`, `H_0 = 1`, `Σ_0^+ = Γ_0`, `𝒬_0^+ = 𝒜_0`",
l.10435–10438): on the level-zero torus `T = L^0 (L N)`, for every complex connection `B`, the
coarse operator `D_1^0 = b_L - b_L² 𝒜_0 Γ_0 𝒜_0♯` of the fine operator `D_0(B) = D_B + μ` with
the one-step average `𝒜_0 = Q(χ_B)` of the chamber blocks and `b_L = 1/L` is `L⁻¹ D_1(B)`, with
`D_1` the level-one coarse operator of the same connection (blocks of side `L^{0+1}`, mesh
`L^{-(0+1)}`, penalty `b_{0+1} = 1`, mass `L μ`, phases `ψ_{0+1} = χ_B`). A THEOREM WITHOUT
PREMISE: at level zero there is no previous Schur complement, and the identity is the homogeneity
`ChamberDirac.terminalCoarseMaps_smul` of the coarse operator (the `k ≥ 1` twin
`terminalCoarseMaps_coarseOperatorC_chamber` needs `1 ≤ k`, `F_∞` and `K_k` invertible). -/
theorem terminalCoarseMaps_levelZero_eq_smul_coarseOperatorC {T : ℕ} [NeZero T] (hL : 1 < L)
    (h₀ : T = L * N) (hT : T = L ^ 0 * (L * N)) (h : T = L ^ (0 + 1) * N)
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ μ q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    ChamberDirac.terminalCoarseMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := s) (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (blockLiftUnits (s := s) (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (1 / (L : ℝ)) =
      (((L : ℝ) : ℂ))⁻¹ • coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast h x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (0 + 1)) (L * μ) (linkPhaseC q B)
        (chamberSitePhase L (0 + 1) q B) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hC : coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast h x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L (0 + 1)) (L * μ) (linkPhaseC q B) (chamberSitePhase L (0 + 1) q B) =
      ChamberDirac.terminalCoarseMaps (((L : ℝ) : ℂ) •
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ (linkPhaseC q B) i + (μ : ℂ) • 1))
        (blockAverageUnits (s := s) (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (blockLiftUnits (s := s) (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        ((L : ℝ) * (1 / (L : ℝ))) := by
    have hR : (((((L ^ (0 + 1) : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))⁻¹ •
        ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ (linkPhaseC q B) i +
          (((L : ℝ) * μ : ℝ) : ℂ) • 1 = ((L : ℝ) : ℂ) •
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ (linkPhaseC q B) i +
          (μ : ℂ) • 1) := by
      rw [show ((L ^ (0 + 1) : ℕ) : ℝ) = (L : ℝ) by rw [zero_add, pow_one], Complex.ofReal_inv,
        inv_inv, smul_add, smul_smul, Complex.ofReal_mul]
    have hb : blockPenaltyCoeff (L : ℝ) (0 + 1) = (L : ℝ) * (1 / (L : ℝ)) := by
      rw [zero_add, blockPenaltyCoeff_one (by exact_mod_cast hL.ne'), mul_one_div_cancel hL0]
    unfold coarseOperatorC
    rw [hR, hb]
    congr 1
    · simp only [torusBlockIndex_pow_zero_add_one_siteCast L N h₀ h,
        chamberSitePhase_zero_add_one_siteCast L N hT h₀ q B]
    · simp only [torusBlockIndex_pow_zero_add_one_siteCast L N h₀ h,
        chamberSitePhase_zero_add_one_siteCast L N hT h₀ q B]
  rw [hC, ChamberDirac.terminalCoarseMaps_smul _ _ _ _ _ hL0, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hL0), one_smul]

/-- **The mean field of the step at level zero** (QED3.tex 31a47c5 eq:rg-step-coarse-scaling
l.10470–10471 at `k = 0` with `H_0 = 1`, `b_L Γ_0 𝒜_0♯ = H_1`; eq:rg-step-mean-fields
l.10477–10481): on the level-zero torus, for every complex connection `B`, the field map
`b_L F_0⁻¹ 𝒜_0♯` of `D_0(B)` with the one-step average of the chamber blocks is the level-one
mean field `H_1(B)` (`meanFieldC` at the data of
`terminalCoarseMaps_levelZero_eq_smul_coarseOperatorC`). A THEOREM WITHOUT PREMISE
(`ChamberDirac.terminalFieldMaps_smul`; the `k ≥ 1` twin `meanFieldC_mul_terminalFieldMaps_chamber`
needs `1 ≤ k`, `F_∞` and `K_k` invertible). -/
theorem terminalFieldMaps_levelZero_eq_meanFieldC {T : ℕ} [NeZero T] (hL : 1 < L)
    (h₀ : T = L * N) (hT : T = L ^ 0 * (L * N)) (h : T = L ^ (0 + 1) * N)
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ μ q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := s) (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (blockLiftUnits (s := s) (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (1 / (L : ℝ)) =
      meanFieldC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast h x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (0 + 1)) (L * μ) (linkPhaseC q B)
        (chamberSitePhase L (0 + 1) q B) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hM : meanFieldC (n := 2) (ZMod.torusCast T) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast h x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L (0 + 1)) (L * μ) (linkPhaseC q B) (chamberSitePhase L (0 + 1) q B) =
      ChamberDirac.terminalFieldMaps (((L : ℝ) : ℂ) •
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ (linkPhaseC q B) i + (μ : ℂ) • 1))
        (blockAverageUnits (s := s) (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (blockLiftUnits (s := s) (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        ((L : ℝ) * (1 / (L : ℝ))) := by
    have hR : (((((L ^ (0 + 1) : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))⁻¹ •
        ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ (linkPhaseC q B) i +
          (((L : ℝ) * μ : ℝ) : ℂ) • 1 = ((L : ℝ) : ℂ) •
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ (linkPhaseC q B) i +
          (μ : ℂ) • 1) := by
      rw [show ((L ^ (0 + 1) : ℕ) : ℝ) = (L : ℝ) by rw [zero_add, pow_one], Complex.ofReal_inv,
        inv_inv, smul_add, smul_smul, Complex.ofReal_mul]
    have hb : blockPenaltyCoeff (L : ℝ) (0 + 1) = (L : ℝ) * (1 / (L : ℝ)) := by
      rw [zero_add, blockPenaltyCoeff_one (by exact_mod_cast hL.ne'), mul_one_div_cancel hL0]
    unfold meanFieldC
    rw [hR, hb]
    congr 1
    · simp only [torusBlockIndex_pow_zero_add_one_siteCast L N h₀ h,
        chamberSitePhase_zero_add_one_siteCast L N hT h₀ q B]
    · simp only [torusBlockIndex_pow_zero_add_one_siteCast L N h₀ h,
        chamberSitePhase_zero_add_one_siteCast L N hT h₀ q B]
  rw [hM, ChamberDirac.terminalFieldMaps_smul _ _ _ _ _ hL0]

/-- **The coarse operator of the step at level zero is the output density's operator** (QED3.tex
31a47c5 eq:rg-step-coarse-scaling l.10467–10469 at `k = 0`, at the data of eq:rgnl-exact-step
l.12702–12706): at the gauge-free composite connection `𝒯 + A_χ = L^{1/2} H_1^ph A' + 𝒞'_L + A_χ`
of the level-zero torus `(ℤ/L^0 (L N))³`, `D_1^0 = b_L - b_L² 𝒜_0 Γ_0 𝒜_0♯` is `L⁻¹` times `D_1`
of the output density on `(ℤ/L L^0 N)³` (charge `L^{1/2} q`, character `L^{-1/2} α_χ`, mass
`L μ`; `coarseOperatorC_step` at `k = 0`). A THEOREM WITHOUT PREMISE: the level-zero twin of
`terminalCoarseMaps_coarseOperatorC_step` (premises `1 ≤ k`, `F_∞` and `K_k` invertible). -/
theorem terminalCoarseMaps_levelZero_step (hL : 1 < L) (hT' : L * L ^ 0 * N = L ^ (0 + 1) * N)
    (h₀ : L ^ 0 * (L * N) = L * N) (h : L ^ 0 * (L * N) = L ^ (0 + 1) * N)
    (e : L * L ^ 0 * N = L ^ 0 * (L * N)) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * N)) (Fin 3) → ℂ) :
    ChamberDirac.terminalCoarseMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) γ w ρ
          (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) N h A' +
            (connectionScale L (L ^ 0) N (C', 0)).1 + chamberSeamField (L ^ 0 * (L * N)) αχ)) i +
          (μ : ℂ) • 1)
        (blockAverageUnits (s := s)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (0 + 1) N h A' + (connectionScale L (L ^ 0) N (C', 0)).1 +
              chamberSeamField (L ^ 0 * (L * N)) αχ) (siteCast h₀ v.1))
        (blockLiftUnits (s := s)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (0 + 1) N h A' + (connectionScale L (L ^ 0) N (C', 0)).1 +
              chamberSeamField (L ^ 0 * (L * N)) αχ) (siteCast h₀ v.1))
        (1 / (L : ℝ)) =
      (((L : ℝ) : ℂ))⁻¹ • coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ 0 * N)) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast hT' x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (0 + 1)) (L * μ)
        (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (0 + 1) N hT' A' + C' +
          chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
        (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
          (chamberPhotonField L (0 + 1) N hT' A' + C' +
            chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))) := by
  rw [terminalCoarseMaps_levelZero_eq_smul_coarseOperatorC L N hL h₀ rfl h γ w ρ μ q _,
    coarseOperatorC_step L 0 N (0 + 1) hT' h e γ w ρ _ _ _ q αχ A' C']

/-- **A3 at level zero: the block Gaussian integration of the level-zero density** (QED3.tex
31a47c5 prop:rg-step-density-identity, proof l.10812–10850 at `k = 0`: "translation by the means
and the block formula give `δZ_k(𝒯) e^{-⟨Ψ̄', D_{k+1}(𝒯') Ψ'⟩_1} ∫ dμ_I(W) e^{𝓡(Ψ^f)}`"; "at `k = 0`
it is the identity `∫ dΨ e^{-⟨Ψ̄, F_0(𝒯) Ψ⟩^ch} G = det F_0(𝒯) ∫ dμ_I(W) G(W̄, Γ_0(𝒯) W)` on the
entire `192 n_0`-mode space", l.10838–10849; `K_0 = F_0`, l.10265–10271): on the level-zero
torus `T = L^0 (L N)`, at every background connection `B` where `F_0(B) = D_0(B) + b_L 𝒜_0♯ 𝒜_0`
is invertible (the print's domain, "`Γ_0(B)` exists for `k = 0`", l.10341–10345), the block
integral of `chamberLevelZeroDensity` at the photon field `(A, C)` with the averages
`𝒜_0(±B)` of the chamber blocks, the coefficient `b_L L³` (`b_L = 1/L`) and the outgoing fields
`L⁻¹ Ψ'`, `L⁻¹ Ψ̄'` (the data of `stepTransform_chamberLevelZeroDensity_eq_blockTransform`) is
`e^c det F_0(B) / det D_0(A_χ)` times `exp(-⟨Ψ̄', D_1(B) Ψ'⟩)`, `D_1` the level-one coarse operator
of `terminalCoarseMaps_levelZero_eq_smul_coarseOperatorC`, times the Gaussian integral
`∫ e^{-W̄ W}` of `e^{𝓡}` at the substituted fields `(48⁻¹ F_0)^{-T} W + L⁻¹ Hᵀ Ψ'`,
`W̄ + L⁻¹ H̄ᵀ Ψ̄'`, `H = b_L F_0⁻¹ 𝒜_0♯` (`= H_1`, `terminalFieldMaps_levelZero_eq_meanFieldC`),
where `𝓡 = -⟨Ψ̄, 48⁻¹ (D_0(A + C + A_χ) + m - D_0(B)) Ψ⟩`. In the counting generators (label L9)
`K_0 = 48⁻¹ F_0` (F8 (b)); the weights `48⁻¹` of `det K_0` and of the reference cancel. -/
theorem val_blockIntegral_chamberLevelZeroDensity {T : ℕ} [NeZero T] (hL : 1 < L)
    (h₀ : T = L * N) (hT : T = L ^ 0 * (L * N)) (h : T = L ^ (0 + 1) * N) (ρ μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) {Cb : Type*} (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    (A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (C B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (hF : IsUnit (ChamberDirac.terminalFineMaps
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (linkPhaseC q B) i + (μ : ℂ) • 1)
      (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
      (1 / (L : ℝ))).det) :
    WeightedEven.val _ 1 (WeightedEven.blockIntegral 1 1
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 1)) 1)
        (chamberLevelZeroDensity ρ μ T q αχ εv m Pol 𝔓 A C)) =
      (Complex.exp (-(εv * (T : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X C) *
          (ChamberDirac.terminalFineMaps
            (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
              (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
              fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
              (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
              fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
            (1 / (L : ℝ))).det /
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i +
              (μ : ℂ) • 1).det) •
        (IsNilpotent.exp (gaussianForm (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast h x))
            ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (0 + 1)) (L * μ) (linkPhaseC q B)
            (chamberSitePhase L (0 + 1) q B))) *
          berezinPartial (Pi.basisFun ℂ ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (ExteriorAlgebra.map (LinearMap.inl ℂ _ _) (IsNilpotent.exp (gaussianForm 1)) *
              ExteriorAlgebra.map (LinearMap.inl ℂ _
                  (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ∘ₗ
                  pairMap (((48 : ℂ)⁻¹ • ChamberDirac.terminalFineMaps
                    (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
                      ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
                    (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
                      (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
                      fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
                    (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
                      (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
                      fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
                    (1 / (L : ℝ)))⁻¹ᵀ) 1 +
                LinearMap.inr ℂ (((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)) _ ∘ₗ
                  ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
                    (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
                      ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
                    (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
                      (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
                      fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
                    (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
                      (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
                      fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
                    (1 / (L : ℝ)))ᵀ
                    (ChamberDirac.terminalFieldMaps
                    (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
                      ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)ᵀ
                    (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
                      (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
                      fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
                    (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
                      (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
                      fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
                    (1 / (L : ℝ)))ᵀ))
              (WeightedEven.val _ 1 (NormedSpace.exp (WeightedEven.gaussianFormEven 1
                ((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q ((fun l ↦ (A l : ℂ)) + C +
                    chamberSeamField T αχ)) i + ((μ : ℂ) + m) • 1) -
                  (48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1))))))) := by
  have h48 : (((48 : ℝ)⁻¹ : ℝ) : ℂ) = (48 : ℂ)⁻¹ := by norm_num
  have hy : ∀ y : ExteriorAlgebra ℂ (((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      ExteriorAlgebra.map (pairMap (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2))
        (ChamberSite T × (Fin 2 ⊕ Fin 2)) ℂ) 1) y = y := fun y ↦ by
    rw [pairMap_one_one, ExteriorAlgebra.map_id, AlgHom.id_apply]
  have hb : (((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3 =
      ((((48 : ℝ)⁻¹ * (1 / (L : ℝ)) : ℝ)) : ℂ) * ((L ^ 3 * 48 : ℕ) : ℂ) := by
    push_cast
    ring
  have hsc : (L : ℂ)⁻¹ ^ 2 * ((L ^ 3 * 48 : ℕ) : ℂ) * (48 : ℂ)⁻¹ * (((L : ℝ) : ℂ))⁻¹ = 1 := by
    have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    push_cast
    field_simp
  have key := AffineSignedPerm.berezinPartial_exp_blockAction_smul_mul_map_pairMap
    (s := Fin 2 ⊕ Fin 2) (G := ChamberSite T × (Fin 2 ⊕ Fin 2))
    (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
    (fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1)) (N := L ^ 3 * 48)
    (mul_ne_zero (pow_ne_zero 3 (NeZero.ne L)) (by norm_num))
    (card_filter_chamberSite_torusBlockIndex_siteCast L N h₀) (a := (48 : ℝ)⁻¹) (by norm_num)
    (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (linkPhaseC q B) i + (μ : ℂ) • 1)
    ((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)) (by rw [h48])
    (1 / (L : ℝ)) ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3) ((L : ℂ)⁻¹) hb hF 1 1
  rw [h48, terminalCoarseMaps_levelZero_eq_smul_coarseOperatorC L N hL h₀ hT h chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ μ q B, smul_smul, hsc, one_smul] at key
  simp only [hy, Matrix.mul_one, Matrix.transpose_one, Matrix.one_mul] at key
  unfold chamberLevelZeroDensity
  rw [WeightedEven.gaussianDensity_zero_eq_gaussianDensity_gaussianFormEven _ _ _
      ((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)),
    WeightedEven.val_blockIntegral_gaussianDensity, key, smul_smul,
    inv_det_smul_mul_det_smul (a := (48 : ℂ)⁻¹) (by norm_num)]

/-- **Witness of the premise of A3 at level zero** (prop:rg-step-real-inverses l.10297–10302): at
the boundary character `A_χ`, `ρ > 0`, `μ > 0` and the penalty `1/L`, the level-zero operator
`F_0 = D_0(A_χ) + b_L 𝒜_0♯ 𝒜_0` of a torus `T = L N` with the chamber blocks and the block
phases of the seam field is invertible (the F8 witness
`isUnit_det_levelZeroDiracAt_blockMeanUnits_chamberSeamField` through
`levelZeroDiracAt_blockMeanUnits_eq_blockedOperatorC`). -/
theorem isUnit_det_terminalFineMaps_levelZero_chamberSeamField {T : ℕ} [NeZero T]
    (h₀ : T = L * N) {ρ : ℝ} (hρ : 0 < ρ) {μ : ℝ} (hμ : 0 < μ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    IsUnit (ChamberDirac.terminalFineMaps
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i + (μ : ℂ) • 1)
      (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q (chamberSeamField T αχ) (siteCast h₀ v.1))
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q (chamberSeamField T αχ) (siteCast h₀ v.1))
      (1 / (L : ℝ))).det := by
  subst h₀
  have H := isUnit_det_levelZeroDiracAt_blockMeanUnits_chamberSeamField L N hρ hμ q αχ 0
  rw [levelZeroDiracAt_blockMeanUnits_eq_blockedOperatorC] at H
  unfold blockedOperatorC at H
  simp only [siteCast_rfl]
  simpa only [Complex.ofReal_one, inv_one, one_smul] using H

end LevelZero

end AbelianGauge
