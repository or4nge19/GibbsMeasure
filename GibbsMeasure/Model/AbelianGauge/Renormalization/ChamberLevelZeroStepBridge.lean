/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepObjects
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionScaling
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StepMap
public import GibbsMeasure.Model.ChamberDirac.LevelZeroPolymer

/-!
# The level-zero bridge of the step: the two-level operator and the weighted Berezin factor

The operator and normalisation identities of the level-zero case of `thm:rgnl-current-step`
(QED3.tex 31a47c5 l.12730–12741) between the carrier's level-zero objects and the printed ones
(review RV115, section E, O3 and O4). They are not statements of the print; nothing here states
the level-zero exact or integrated identity.

* **F8 (a)** (`sum_bondDifferenceC_add_smul_one_eq_levelZeroDiracAt`): the matrix
  `D_0(B) = Σᵢ Δᵢ(z) + μ` of `chamberLevelZeroDensity` (l.10265–10271, `𝒟_0(B) = D_B + μ`) is
  FBM1's level-zero operator `levelZeroDiracAt` without penalty and without `γ₅` term, at the mass
  `ρ/2 Σ w + μ` of `chamberDiracC`.
* **F8 (b)** (`inv_smul_add_smul_transpose_mul_eq_inv_smul_levelZeroDiracAt`, at the level-zero
  blocks `inv_smul_add_smul_transpose_mul_eq_inv_smul_levelZeroDiracAt_siteCast`): the quadratic
  form of the level-zero density, `48⁻¹ (D_0(B) + m)`, plus the cross term of the block quadratic
  form of `stepTransform`, `b_L L³ 𝒜(χ⁻¹)ᵀ 𝒜(χ)` (l.10666–10676), is `48⁻¹ (F_0 + m)`, with
  `F_0 = D_B + μ + b_L Π_L = levelZeroDiracAt … Π_L b_L 0` the printed `K_0 = F_0` (l.10265–10271):
  the blocks hold `48 L³` chamber sites, so the cross term is `b_L / 48` times the block mean; the
  penalty is `b_L` with no stray power of `48` (O3). `F_0` is the carrier's `blockedOperatorC` at
  unit mesh (`levelZeroDiracAt_blockMeanUnits_eq_blockedOperatorC`). Witness: at the boundary
  character `F_0` is invertible (`isUnit_det_levelZeroDiracAt_blockMeanUnits_chamberSeamField`).
* **E6** (`stepTransform_gaussianDensity_eq_stepTransform_chamberLevelZeroDensity`): the printed
  block transformation `T_0^x` integrates with the weighted Berezin functional of incoming mode
  measure `1/48` (l.7934–7946, l.10683–10685), which is `48^{|I|}` times the counting one; so the
  printed `T_0^x 𝓕_0^x` is `stepTransform (48^{|I|})` of the printed element, and this is
  `stepTransform 1` of `chamberLevelZeroDensity` (`= 48^{|I|} 𝓕_0^x`, label L9): `c_0 = 1`, no
  additional vacuum normalisation (O4, l.12862–12865). The counts: `|I| = 192 n_0`, outgoing
  `4 n_1` (`card_chamberSite_prod`, `card_outgoing_prod`, l.12730–12732).
* **`b = 1`** (`stepTransform_inv_pow_div_of_eq_one`): the print keeps the letter `b = 1`
  (l.6893, l.10245–10246) with `b_L = b/L` and `c_k = b^{-4 n_{k+1}}` (l.10696–10698); at `b = 1`
  these are the carrier's `c_k = 1`, `b_L = 1/L`.

## References

* QED3.tex 31a47c5: l.6888–6895 (`b`), l.7934–7946 (weighted Berezin), l.10236–10290 (the step
  operators), l.10660–10700 (the block transformation, `c_k`), l.12730–12741 (level zero).
* FBM1 (blocked-zero-operator): `F_y(A) = D_A + b_L Π_L + i y γ₅`.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

/-! ### F8: the level-zero two-level operator -/

/-- **The algebra of F8 (b)** in a complex module: if `D' + (b · 48 k³) M = D' + b P` with
`D' = D + (μ + m) I`, then `48⁻¹ D' + (b k³) M = 48⁻¹ (D + μ I + b P + (0 · i) G + m I)`. -/
theorem inv_smul_add_smul_eq_of_add_smul_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    (D I P M G : E) (μ m b : ℂ) (k : ℕ)
    (hkey : D + (μ + m) • I + (b * ((k ^ 3 * 48 : ℕ) : ℂ)) • M = D + (μ + m) • I + b • P) :
    (48 : ℂ)⁻¹ • (D + (μ + m) • I) + (b * (k : ℂ) ^ 3) • M =
      (48 : ℂ)⁻¹ • (D + μ • I + b • P + (((0 : ℝ) : ℂ) * Complex.I) • G + m • I) := by
  have hP : b • P = (b * ((k ^ 3 * 48 : ℕ) : ℂ)) • M := (add_left_cancel hkey).symm
  rw [hP]
  push_cast
  module

/-- **F8 (a): the matrix of the level-zero density is FBM1's level-zero operator** (QED3.tex
31a47c5 l.10265–10271, `𝒟_0(B) = D_B + μ`; FBM1 (blocked-zero-operator) at `b_L = 0`, `y = 0`):
`Σᵢ Δᵢ(z) + μ = levelZeroDiracAt z Γ 0 0 0` at the mass `ρ/2 Σ w + μ` of `chamberDiracC`, for the
printed weights and every spin matrix `Γ`. -/
theorem sum_bondDifferenceC_add_smul_one_eq_levelZeroDiracAt (T : ℕ) [NeZero T] (ρ μ : ℝ)
    (z : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ z i +
        (μ : ℂ) • 1 =
      levelZeroDiracAt (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) z Γ 0 0 0 := by
  rw [levelZeroDiracAt, chamberDiracC_eq_sum_bondDifferenceC_add_mass (n := 2)
    (ZMod.torusCast T) chamberGamma _ ρ μ z sum_smul_bondDirection_standard]
  simp only [Complex.ofReal_zero, zero_mul, zero_smul, add_zero]

/-- **F8 (b): the level-zero density and the block quadratic form combine into `F_0`** (QED3.tex
31a47c5 l.10265–10271, `K_0 = F_0 = D_B + μ + b_L J P_L J*`; l.10666–10676, `𝒬_bl`; review RV115,
section E, O3): for a block map `β` of the photon sites whose blocks hold `L³ · 48` chamber sites
and phases `ψ`, `48⁻¹ (D_0 + m) + b_L L³ 𝒜(ψ⁻¹)ᵀ 𝒜(ψ) = 48⁻¹ (F_0 + m)`, `F_0` FBM1's level-zero
operator at the block mean `Π = 𝒜♯ 𝒜` and the penalty `b_L`: the Grassmann quadratic form of
`stepTransform` (coefficient `b_L L³`) at the level-zero density (matrix `48⁻¹ (D_0 + m)`) is
`48⁻¹ (F_0 + m)`, the penalty `b_L` without a power of `48`. -/
theorem inv_smul_add_smul_transpose_mul_eq_inv_smul_levelZeroDiracAt (T : ℕ) [NeZero T] (L : ℕ)
    [NeZero L] {B' : Type*} [DecidableEq B'] [Fintype B'] (β : (Fin 3 → ZMod T) → B')
    (ψ : (Fin 3 → ZMod T) → ℂˣ) (hN : ∀ e, #{v : ChamberSite T | β v.1 = e} = L ^ 3 * 48)
    (ρ μ bL : ℝ) (m : ℂ) (z : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    (48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ z i + ((μ : ℂ) + m) • 1) +
      ((bL : ℂ) * (L : ℂ) ^ 3) •
        ((blockAverageUnits (s := Fin 2 ⊕ Fin 2) (fun v : ChamberSite T ↦ β v.1)
          fun v ↦ (ψ v.1)⁻¹)ᵀ *
          blockAverageUnits (s := Fin 2 ⊕ Fin 2) (fun v : ChamberSite T ↦ β v.1) fun v ↦ ψ v.1) =
      (48 : ℂ)⁻¹ • (levelZeroDiracAt (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
        z Γ (blockMeanUnits (s := Fin 2 ⊕ Fin 2) (fun v : ChamberSite T ↦ β v.1) fun v ↦ ψ v.1)
        bL 0 + m • 1) := by
  have hN0 : L ^ 3 * 48 ≠ 0 := mul_ne_zero (pow_ne_zero 3 (NeZero.ne L)) (by norm_num)
  have key := add_smul_transpose_mul_eq_terminalFineMaps (s := Fin 2 ⊕ Fin 2)
    (fun v : ChamberSite T ↦ β v.1) (fun v ↦ ψ v.1) hN0 hN
    (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ z i +
      ((μ : ℂ) + m) • 1) bL
  rw [ChamberDirac.terminalFineMaps, blockLiftUnits_mul_blockAverageUnits] at key
  rw [levelZeroDiracAt, chamberDiracC_eq_sum_bondDifferenceC_add_mass (n := 2)
    (ZMod.torusCast T) chamberGamma _ ρ μ z sum_smul_bondDirection_standard]
  exact inv_smul_add_smul_eq_of_add_smul_eq _ _ _ _ _ _ _ _ L key

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]

/-- **F8 (b) at the level-zero blocks** (QED3.tex 31a47c5 l.10252–10258, `𝒜_0 = Q(B) J*`): on the
level-zero torus `T = L N` with the chamber blocks `x ↦ ⌊x / L⌋` of `(EX₀)` and every phase `χ`
(at `χ₀ = chamberStepBlockPhase L 0 N …`, `coe_chamberStepBlockPhase_zero`), the quadratic form of
the level-zero density and of the block quadratic form is `48⁻¹ (F_0 + m)` (the fibre count
`card_filter_chamberSite_torusBlockIndex_siteCast`). -/
theorem inv_smul_add_smul_transpose_mul_eq_inv_smul_levelZeroDiracAt_siteCast {T : ℕ}
    [NeZero T] (hT : T = L * N) (χ : (Fin 3 → ZMod (L * N)) → ℂˣ) (ρ μ bL : ℝ) (m : ℂ)
    (z : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    (48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ z i + ((μ : ℂ) + m) • 1) +
      ((bL : ℂ) * (L : ℂ) ^ 3) •
        ((blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast hT v.1))
          fun v ↦ (χ (siteCast hT v.1))⁻¹)ᵀ *
          blockAverageUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast hT v.1))
            fun v ↦ χ (siteCast hT v.1)) =
      (48 : ℂ)⁻¹ • (levelZeroDiracAt (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
        z Γ (blockMeanUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast hT v.1))
          fun v ↦ χ (siteCast hT v.1)) bL 0 + m • 1) :=
  inv_smul_add_smul_transpose_mul_eq_inv_smul_levelZeroDiracAt T L
    (fun x ↦ torusBlockIndex L N (siteCast hT x)) (fun x ↦ χ (siteCast hT x))
    (card_filter_chamberSite_torusBlockIndex_siteCast L N hT) ρ μ bL m z Γ

/-- **`F_0` is the carrier's blocked operator at unit mesh** (QED3.tex 31a47c5 l.10265–10271,
`K_0 = F_0`; prop:rg-step-real-inverses l.10297–10302): FBM1's level-zero operator at the block
mean `Π = 𝒜♯ 𝒜` of a block map `β` with phases `ψ`, the penalty `b_L` and `y = 0` is
`blockedOperatorC` at the mesh `η = 1`. -/
theorem levelZeroDiracAt_blockMeanUnits_eq_blockedOperatorC (T : ℕ) [NeZero T] {B' : Type*}
    [DecidableEq B'] [Fintype B'] (β : (Fin 3 → ZMod T) → B') (ψ : (Fin 3 → ZMod T) → ℂˣ)
    (ρ μ bL : ℝ) (z : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    levelZeroDiracAt (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) z Γ
        (blockMeanUnits (s := Fin 2 ⊕ Fin 2) (fun v : ChamberSite T ↦ β v.1) fun v ↦ ψ v.1)
        bL 0 =
      blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ β 1
        bL μ z ψ := by
  rw [levelZeroDiracAt, blockedOperatorC, ChamberDirac.terminalFineMaps,
    blockLiftUnits_mul_blockAverageUnits, chamberDiracC_eq_sum_bondDifferenceC_add_mass (n := 2)
    (ZMod.torusCast T) chamberGamma _ ρ μ z sum_smul_bondDirection_standard]
  simp only [Complex.ofReal_zero, zero_mul, zero_smul, add_zero, Complex.ofReal_one, inv_one,
    one_smul]

/-- **Witness for F8**: at the boundary character, `μ > 0` and the penalty `1/L`, the level-zero
operator `F_0` of F8 (b) at the chamber blocks of `(ℤ/L N)³` and the block phases of the seam field
is invertible (`isUnit_det_levelZero_chamberSeamField`, prop:rg-step-real-inverses
l.10297–10302). -/
theorem isUnit_det_levelZeroDiracAt_blockMeanUnits_chamberSeamField {ρ : ℝ} (hρ : 0 < ρ)
    {μ : ℝ} (hμ : 0 < μ) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    IsUnit (levelZeroDiracAt (n := 2) (ZMod.torusCast (L * N)) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
      (linkPhaseC q (chamberSeamField (L * N) αχ)) Γ
      (blockMeanUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L * N) ↦ torusBlockIndex L N v.1)
        fun v ↦ chamberBlockPhase L 0 N q (chamberSeamField (L * N) αχ) v.1)
      (1 / (L : ℝ)) 0).det := by
  rw [levelZeroDiracAt_blockMeanUnits_eq_blockedOperatorC]
  have hγ : ∀ μ, (chamberGamma μ).IsHermitian := fun μ ↦
    (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg
  exact (isUnit_det_levelZero_chamberSeamField hγ (fun i ↦ (standardWeights_pos i).le)
    sum_smul_bondDirection_standard hρ.le L N hμ q αχ).2

/-! ### E6: the weighted Berezin factor and `b = 1` -/

section Transform

variable {s : Type*} [DecidableEq s] [Fintype s] {B : Type*} [Fintype B]
  [LinearOrder (B × s)] {B' : Type*} [DecidableEq B'] [Fintype B'] [LinearOrder (B' × s)]
  {Λ : Type*} [Fintype Λ]

omit [NeZero L] in
/-- **A scalar of the family moves into the constant of the block transformation**:
`T_{c_k}(c F) = T_{c_k c} F` (`stepTransform` is `c_k` times a field integral of a linear block
integral). -/
theorem stepTransform_smul (ck c : ℂ) (p₀ : ℝ) (π : B → B') (χ : B → ℂˣ) (bL : ℝ)
    (ω : B' → ℂˣ) (F : (Λ → ℝ) → WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :
    stepTransform ck p₀ π χ bL L ω (fun ζ ↦ c • F ζ) = stepTransform (ck * c) p₀ π χ bL L ω F := by
  simp only [stepTransform, WeightedEven.blockTransform, map_smul, integral_smul, smul_smul]

omit [NeZero L] in
/-- **`b = 1`** (QED3.tex 31a47c5 l.6893, "b = 1, b_L = b/L"; l.10245–10246, "Keep b = 1 as a
letter"; l.10696–10698, `c_k^{-1} = b^{4 n_{k+1}}`): the print's block transformation at the letter
`b`, with `c_k = b^{-4 n_{k+1}}` (`4 n_{k+1} = |B' × s|` outgoing pairs) and `b_L = b/L`, is the
carrier's `stepTransform 1 … (1/L)` at the printed `b = 1`. -/
theorem stepTransform_inv_pow_div_of_eq_one {b : ℝ} (hb : b = 1) (p₀ : ℝ) (π : B → B')
    (χ : B → ℂˣ) (ω : B' → ℂˣ) (F : (Λ → ℝ) → WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :
    stepTransform (((b : ℂ) ^ Fintype.card (B' × s))⁻¹) p₀ π χ (b / L) L ω F =
      stepTransform 1 p₀ π χ (1 / L) L ω F := by
  subst hb
  simp only [Complex.ofReal_one, one_pow, inv_one]

end Transform

/-- **The incoming pairs at level zero** (QED3.tex 31a47c5 l.12730–12731, "all `192 n_0` incoming
pairs of generators"): the chamber modes of the level-zero torus `(ℤ/T)³` are `192 T³`. -/
theorem card_chamberSite_prod (T : ℕ) [NeZero T] :
    Fintype.card (ChamberSite T × (Fin 2 ⊕ Fin 2)) = 192 * T ^ 3 := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    AbelianGauge.card_signedPerm_fin_three, Fintype.card_sum, Fintype.card_fin]
  ring

/-- **The outgoing pairs** (QED3.tex 31a47c5 l.12731–12732, "leaves `4 n_1` outgoing pairs"):
the modes of the block torus `(ℤ/N)³` with four spin components are `4 N³`. -/
theorem card_outgoing_prod :
    Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) = 4 * N ^ 3 := by
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_fin]
  ring

omit [NeZero L] in
/-- **E6: the printed level-zero transformation is `stepTransform 1` of the level-zero density**
(QED3.tex 31a47c5 l.7934–7946, the weighted Berezin functional `∫ dW` = the top coefficient times
`Π_t ν(t)⁻¹`; l.10683–10685, incoming mode measure `1/48` at `k = 0`; l.12862–12865, "There is no
removed multiplicity or additional vacuum normalization"; review RV115, section E, O4): for every
family of photon fields `A(ζ)` and every block data, `stepTransform (48^{|I|})` of the printed
element `𝓕_0^x(A(ζ), C)` (the Gaussian density at the reference `D_0(A_χ)`, written without the
weight) equals `stepTransform 1` of `chamberLevelZeroDensity` (`= 48^{|I|} 𝓕_0^x`,
`chamberLevelZeroDensity_eq_smul_gaussianDensity`, label L9), `|I| = 192 T³`
(`card_chamberSite_prod`). READING (RV115 O4, inferred): the left side is the print's
`T_0^x 𝓕_0^x` at `c_0 = 1`, its weighted incoming integral written as `48^{|I|}` times the counting
one. -/
theorem stepTransform_gaussianDensity_eq_stepTransform_chamberLevelZeroDensity (ρ μ : ℝ)
    (T : ℕ) [NeZero T] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) {Cb : Type*}
    (Pol : Finset (Finset Cb)) (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))] {B' : Type*} [DecidableEq B'] [Fintype B']
    [LinearOrder (B' × (Fin 2 ⊕ Fin 2))] {Λ : Type*} [Fintype Λ] (p₀ : ℝ)
    (π : ChamberSite T → B') (χ : ChamberSite T → ℂˣ) (bL : ℝ) (ω : B' → ℂˣ)
    (A : (Λ → ℝ) → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    stepTransform ((48 : ℂ) ^ Fintype.card (ChamberSite T × (Fin 2 ⊕ Fin 2))) p₀ π χ bL L ω
        (fun ζ ↦ WeightedEven.gaussianDensity 1
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i + (μ : ℂ) • 1)
          ((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC q ((fun l ↦ (A ζ l : ℂ)) + C + chamberSeamField T αχ)) i +
              ((μ : ℂ) + m) • 1))
          (-(εv * (T : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X C) 0) =
      stepTransform 1 p₀ π χ bL L ω
        (fun ζ ↦ chamberLevelZeroDensity ρ μ T q αχ εv m Pol 𝔓 (A ζ) C) := by
  simp only [chamberLevelZeroDensity_eq_smul_gaussianDensity]
  rw [stepTransform_smul, one_mul]

end AbelianGauge
