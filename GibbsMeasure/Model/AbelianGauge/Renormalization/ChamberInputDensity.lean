/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDensityScaling
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DensityGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PairTransport
public import GibbsMeasure.Model.ChamberDirac.NestedPhase
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLandau

/-!
# The input density and the terminal density at the step data

The densities of `thm:rgnl-current-step` (QED3.tex 31a47c5 l.12695–12742) at a positive level `k`:
the input density `𝓕_k^x[ε^v, m, 𝓔](A, C; Ψ)` of eq:rg-step-input-density (l.10650–10658) and its
integral `y_k^x(A; C) = ∫ dΨ 𝓕_k^x` (l.12715), at the carrier objects of the step.

**The reference determinant** (`AffineSignedPerm.inputDensityAt`,
`AffineSignedPerm.terminalDensityAt`): the generic densities of the carrier, `inputDensity` and
`terminalDensity`, normalise by `det D_k` at the trivial periodic phases `(1, 1)`. The printed
`det D_k(0)⁻¹` is the determinant on the antiperiodic spinor space `𝒱_k = 𝒮(1, ℓ)`
(l.10248–10251, l.10653; the same zero in eq:rg-step-zero-normalization l.10522–10524 and in
`δZ_k(𝒯)/δZ_k(0)`, l.12820–12825), i.e. at `B = A_χ` in the carrier's periodic-plus-seam
representation. The forms with a reference pair `(z₀, ψ₀)` are added here alongside; at `(1, 1)`
they are the carrier's (`inputDensityAt_one`, `terminalDensityAt_one`), and the chamber densities
are their instances at the reference `(linkPhaseC q A_χ, chamberSitePhase … A_χ)`.

**Conventions** (RV70 F2, F3; recorded, not divergences from the print):
* all connections are LINK variables (`η_k ×` the printed field) and the charge is `q = e_k`, so
  that the phases `e^{i q B(b)}` are the printed `e^{i e_k η_k B}` (l.6455, l.7102–7103);
  `chamberPhotonField` is `η_k H_k^ph A` (`lineLandauMinimizer_dirConst`: `H_k(c) = L^{-k} c`,
  while the printed `H_k^ph` preserves constants, l.4357);
* in link variables the printed scaling `A_L(b) = L^{-1/2} A(b/L)` (l.9503–9505) is the factor
  `L^{1/2}` of `Extraction.connectionScale`;
* CAUTION: the docstrings of `pairTransport` (R/PairTransport) and `nestedPhaseMap`
  (ChamberDirac/NestedPhase) say `q = e_k η_k`, the printed-field convention; with the link field
  `chamberPhotonField` the charge is `q = e_k` (otherwise `η_k` is counted twice);
* the reference mass `μ_k` is the printed one at mesh `η_k`; the determinant term of
  `chamberExternalStep` takes the unit-mesh mass `m`, the same model iff `μ_k = L^k m`.

**The fine side** (RV70 F4): every definition takes the side `T` of the level-`k` torus with a
proof `hT : T = L^k N`, so that the level-`k+1` density can be read on the torus
`(ℤ/L L^k (M K'))³` of `Extraction.connectionScale`, `chamberExternalStep` and C9's
`chamberScaledCorrection` without a transport (at level `k` take `T = L^k N`, `hT = rfl`).

Definitions: `chamberSeamField` (`A_χ`), `chamberPhotonField`, `chamberSitePhase`,
`chamberPairQuotient`, `chamberStepInteraction` (`I_k^x[m, 𝓔](A, C; Ψ)`, l.10636–10639),
`chamberInputDensity` (`𝓕_k^x`), `chamberTerminalDensity` (`y_k^x`).
Identities: `chamberStepInteraction_mem_even`, `chamberStepInteraction_congr_cube` (the cube map
does not enter); `chamberInputDensity_eq_exp_smul` (`𝓕_k^x[ε^v, 𝔓] = e^{-ε^v n_k + ∑ 𝔓}
𝓕_k^x[0, 0]`); `chamberTerminalDensity_eq_terminalDensityAt`; `chamberTerminalDensity_eq_exp_mul`;
`chamberInputDensity_zero_character`, `chamberTerminalDensity_zero_character` (at `α_χ = 0` the
periodic instances of the carrier's `inputDensity`, `terminalDensity`); witnesses
`exists_ne_zero_even_chamberActivity`, `nonempty_linearOrder_of_finite`.

Not here: the level-zero density (`D_0 = D_B + μ` on the `192 n_0` chamber modes of measure
`1/48`, l.10630, l.10685) and the identities eq:rgnl-exact-step, eq:rgnl-integrated-step.

## References

* QED3.tex 31a47c5 (NL1 §RG step): l.10560–10701, thm:rgnl-current-step l.12695–12742.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian EuclideanSpace ZMod
  AffineSignedPerm

namespace AffineSignedPerm

/-- The link field of the zero connection is one. -/
theorem linkPhaseC_zero {n : ℕ} {X : Type*} (q : ℝ) :
    linkPhaseC (n := n) (X := X) q 0 = fun _ ↦ 1 := by
  funext b
  simp [linkPhaseC]

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) [LinearOrder (B × s)]

/-- **The input density at a reference connection** `(z₀, ψ₀)`: `(det D_k(z₀, ψ₀))⁻¹
exp {-⟨Ψ̄, D_k(z, ψ) Ψ⟩ + V - ε^v ℓ³ + 𝔓}` ([NL1, eq:rg-step-input-density] with its `D_k(0)` at
the reference). At `(z₀, ψ₀) = (1, 1)` it is the carrier's `inputDensity`
(`inputDensityAt_one`). -/
def inputDensityAt (εv : ℂ) (ℓ : ℕ) (ext : ℂ) (z₀ : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (ψ₀ : X → ℂˣ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)
    (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :
    WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1 :=
  WeightedEven.gaussianDensity 1 (coarseOperatorC p γ w ρ β η b μ z₀ ψ₀)
    (coarseOperatorC p γ w ρ β η b μ z ψ) (-(εv * (ℓ : ℂ) ^ 3) + ext) V

/-- At the trivial periodic reference the input density is the carrier's `inputDensity`. -/
theorem inputDensityAt_one (εv : ℂ) (ℓ : ℕ) (ext : ℂ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (ψ : X → ℂˣ) (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :
    inputDensityAt p γ w ρ β η b μ εv ℓ ext (fun _ ↦ 1) 1 z ψ V =
      inputDensity p γ w ρ β η b μ εv ℓ ext z ψ V :=
  rfl

/-- **The terminal function at a reference connection** `(z₀, ψ₀)` ([TP1, eq:term-Y-density] with
its `D_k(0)` at the reference): `(det D_k(z₀, ψ₀))⁻¹ exp(-ε^v ℓ³ + 𝔓) ∫ e^{-⟨Ψ̄, D_k(z, ψ) Ψ⟩} e^V`,
for complex `ε^v`. -/
def terminalDensityAt (εv : ℂ) (ℓ : ℕ) (ext : ℂ) (z₀ : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (ψ₀ : X → ℂˣ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)
    (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) : ℂ :=
  berezinDensity (coarseOperatorC p γ w ρ β η b μ z₀ ψ₀)
    (coarseOperatorC p γ w ρ β η b μ z ψ) (-(εv * (ℓ : ℂ) ^ 3) + ext) V

/-- At the trivial periodic reference and real `ε^v` the terminal function is the carrier's
`terminalDensity`. -/
theorem terminalDensityAt_one (εv : ℝ) (ℓ : ℕ) (ext : ℂ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (ψ : X → ℂˣ) (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :
    terminalDensityAt p γ w ρ β η b μ εv ℓ ext (fun _ ↦ 1) 1 z ψ V =
      terminalDensity p γ w ρ β η b μ εv ℓ ext z ψ V := by
  simp only [terminalDensityAt, terminalDensity, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_natCast]

/-- **The integrated input density is the terminal function**, at any reference connection and
complex `ε^v`. -/
theorem berezin_val_inputDensityAt (εv : ℂ) (ℓ : ℕ) (ext : ℂ)
    (z₀ : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ₀ : X → ℂˣ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)
    (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :
    berezin (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (inputDensityAt p γ w ρ β η b μ εv ℓ ext z₀ ψ₀ z ψ V)) =
      terminalDensityAt p γ w ρ β η b μ εv ℓ ext z₀ ψ₀ z ψ V := by
  rw [inputDensityAt, WeightedEven.berezin_val_gaussianDensity, terminalDensityAt]
  rfl

/-- **The vacuum and external terms of the input density factor out**: `𝓕[ε^v, 𝔓] =
e^{-ε^v ℓ³ + 𝔓} 𝓕[0, 0]`, at any reference connection. -/
theorem inputDensityAt_eq_exp_smul (εv : ℂ) (ℓ : ℕ) (ext : ℂ)
    (z₀ : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ₀ : X → ℂˣ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)
    (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :
    inputDensityAt p γ w ρ β η b μ εv ℓ ext z₀ ψ₀ z ψ V =
      Complex.exp (-(εv * (ℓ : ℂ) ^ 3) + ext) •
        inputDensityAt p γ w ρ β η b μ 0 ℓ 0 z₀ ψ₀ z ψ V := by
  simp only [inputDensityAt, WeightedEven.gaussianDensity, smul_smul, zero_mul, neg_zero,
    add_zero, Complex.exp_zero, mul_one]
  congr 1
  ring

/-- **The vacuum and external terms of the input density factor out**: `𝓕[ε^v, 𝔓] =
e^{-ε^v ℓ³ + 𝔓} 𝓕[0, 0]` (the scalar `exp {-ε^v n_k + ∑_X 𝔓_k(X, C)}` of
[NL1, eq:rg-step-input-density]). -/
theorem inputDensity_eq_exp_smul (εv : ℂ) (ℓ : ℕ) (ext : ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)
    (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :
    inputDensity p γ w ρ β η b μ εv ℓ ext z ψ V =
      Complex.exp (-(εv * (ℓ : ℂ) ^ 3) + ext) • inputDensity p γ w ρ β η b μ 0 ℓ 0 z ψ V :=
  inputDensityAt_eq_exp_smul p γ w ρ β η b μ εv ℓ ext (fun _ ↦ 1) 1 z ψ V

end AffineSignedPerm

namespace AbelianGauge

open Extraction

/-- **The boundary character as a connection** `A_χ` on the links of `(ℤ/T)³`: the seam cochain
`seam α_χ` (the value `α_χ{ν}` on the links `-1 → 0` of direction `ν`, zero elsewhere),
complexified. It carries the character `χ_ν = e^{i q α_χ{ν}}` of the spinors in the carrier's
periodic-plus-seam representation (QED3.tex 31a47c5 l.6428–6431; the step uses the antiperiodic
character, l.12927–12929), as in `chamberDeterminantTerm` and C9's `chamberScaledCorrection`. -/
def chamberSeamField (T : ℕ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ :=
  fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ T) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)

/-- The trivial character is the zero connection. -/
theorem chamberSeamField_zero (T : ℕ) : chamberSeamField T 0 = 0 := by
  funext l
  simp [chamberSeamField]

section Density

variable (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T]

/-- **The photon field of a block field** `H_k^ph A` (QED3.tex 31a47c5 l.10567, l.10654), in link
variables: the Landau minimiser of the `k`-step straight-line average (`lineLandauMinimizer L N k`:
the minimiser of `‖curl ·‖²` on `{Q_k · = A}` in the Landau gauge, l.4339–4345) of a real field
`A` on the block lattice `(ℤ/N)³`, read on the level-`k` torus `(ℤ/T)³`, `T = L^k N`
(`towerSize_eq`), and complexified. It is `η_k H_k^ph A` in the print's normalisation
(`lineLandauMinimizer_dirConst`: `H_k(c) = L^{-k} c`; the printed `H_k^ph` preserves constants,
l.4357). -/
def chamberPhotonField (hT : T = L ^ k * N) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ :=
  fun l ↦ (linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k A) l : ℂ)

/-- **The block phases of a total connection at level `k`** (QED3.tex 31a47c5 l.7640–7643:
`φ_B(z, c) = e^{i e_k η_k (τ_k B)(z, c)}`): `x ↦ e^{i q (τ_k B)(x)}` for a link field `B` and
`q = e_k`, FBM1's nested phase map `nestedPhaseMap` (the six-path averages summed along the nested
block centres up to the blocks of side `L^k`, at the lift `torusLift` of the photon site); it does
not depend on the chamber label, which is read at `1`. -/
def chamberSitePhase (q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    (Fin 3 → ZMod T) → ℂˣ :=
  fun x ↦ expPhaseC q (nestedPhaseMap (torusCast T) L k torusLift)
    (fun b ↦ B (LatticeLink.equivCubicalCell.symm b)) (x, 1)

omit [NeZero L] [NeZero T] in
/-- The block phases of the zero connection are one. -/
theorem chamberSitePhase_zero (q : ℝ) :
    chamberSitePhase L k q (0 : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) = 1 := by
  funext x
  ext
  simp only [chamberSitePhase, coe_expPhaseC, Pi.one_apply, Units.val_one]
  rw [show (fun b : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 ↦
      (0 : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (LatticeLink.equivCubicalCell.symm b)) = 0
    from rfl, map_zero]
  simp

/-- At the trivial character the reference link field is the periodic one. -/
theorem linkPhaseC_chamberSeamField_zero (T : ℕ) (q : ℝ) :
    linkPhaseC q (chamberSeamField T 0) = fun _ ↦ 1 := by
  rw [chamberSeamField_zero]
  exact linkPhaseC_zero q

omit [NeZero L] [NeZero T] in
/-- At the trivial character the reference block phases are the periodic ones. -/
theorem chamberSitePhase_chamberSeamField_zero (q : ℝ) :
    chamberSitePhase L k q (chamberSeamField T 0) = 1 := by
  rw [chamberSeamField_zero]
  exact chamberSitePhase_zero L k q

/-- **The covariant Hölder quotients at the pair legs** (QED3.tex 31a47c5 l.10622–10629,
`χ = δ_{α, B} H_k(B) Ψ`; the pair legs of l.8549–8570): for a pair `(x, x')` at sup distance at most
`sc` (the printed cutoff `sc = L^k M`, l.8563–8564), `d_X(x, x')^{-α} (U_B(x, x') ψ(x') - ψ(x))`
with `d_X = max(|c - c'|_∞, η_k)`, `η_k = L^{-k}`, and the transport `U_B = pairTransport q B` of
the photon sites, `q = e_k`, `B` a link field (the barred quotient is the one at `-B`). -/
def chamberPairQuotient (sc : ℕ) (q α : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    Matrix (HolderPair T sc × (Fin 2 ⊕ Fin 2)) (ChamberSite T × (Fin 2 ⊕ Fin 2)) ℂ :=
  Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) (fun x : HolderPair T sc ↦ x.1.1)
    (fun x ↦ x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α)
    (fun x ↦ pairTransport q B x.1.1.1 x.1.2.1)

variable (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]

/-- **The evaluated interaction at the step data** `I_k^x[m, 𝓔](𝒜, C; Ψ)` for `k ≥ 1` (QED3.tex
31a47c5 eq:rg-step-interaction-action l.10636–10639, l.10645–10646): `stepInteraction` at the
level-`k` operators (`p = torusCast`, `γ = chamberGamma`, `w = (6, 6√2, 6√2, 6)`, `ρ`, the blocks
`torusBlockIndex (L^k) N` of the fine sites, `η_k = L^{-k}`, `b_k = blockPenaltyCoeff L k`, the
reference mass `μ_k`) of the total connection `B = 𝒜 + C + A_χ` (link variables, `q = e_k`; link
phases `linkPhaseC q B`, block phases `chamberSitePhase`, the Hölder quotients
`chamberPairQuotient` at `±B`), the chamber pairing of site measure `η_k³/48` with the mass `m`,
and the activities `𝓔(X; 𝒜, C)` of the polymers `Pol`, read without the seam (as in C9's chain).
The cube map `cube` does not enter the value (`chamberStepInteraction_congr_cube`: the mass
pairing is over all sites); the printed instance is `Cb = Fin 3 → ZMod (N/M)` (the `M`-cubes) and
`Pol = 𝒫_k` (l.8551). At `k = 0` it is a junk value (`b_0 = 0`, where the print has the identity
field maps, l.10630). -/
def chamberStepInteraction (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (𝒜 C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) :=
  stepInteraction (n := 2) (torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μk cube (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
    (chamberPairQuotient L k sc q α (𝒜 + C + chamberSeamField T αχ))
    (chamberPairQuotient L k sc q α (-(𝒜 + C + chamberSeamField T αχ)))
    (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
    (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)) m Pol fun X ↦ 𝓔 X (𝒜, C)

omit [NeZero L] [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))] in
/-- **The evaluated interaction is even** when the activities are. -/
theorem chamberStepInteraction_mem_even (hT : T = L ^ k * N) (cube : ChamberSite T → Cb)
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) (Pol : Finset (Finset Cb))
    {𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (𝒜 C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 𝒜 C ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
        ℂ)) :=
  stepInteraction_mem_even _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun X _ ↦ h𝓔 X _

omit [NeZero L] [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))] in
/-- **The cube map does not enter the evaluated interaction**: the mass pairing is over all
chamber sites (RV70 F5). -/
theorem chamberStepInteraction_congr_cube (hT : T = L ^ k * N) (cube cube' : ChamberSite T → Cb)
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (𝒜 C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 𝒜 C =
      chamberStepInteraction ρ μk L k N sc hT cube' q α αχ m Pol 𝓔 𝒜 C := by
  simp only [chamberStepInteraction, stepInteraction, diagBilin, sitesOver, mem_univ,
    filter_true]

/-- **The input density at the step data** `𝓕_k^x[ε^v, m, 𝓔](A, C; Ψ)` for `k ≥ 1` (QED3.tex
31a47c5 eq:rg-step-input-density l.10650–10658): `(det D_k(0))⁻¹ exp {-⟨Ψ̄, D_k(B) Ψ⟩ +
I_k^x[m, 𝓔] - ε^v n_k + ∑_{X ∈ Pol} 𝔓_k(X, C)}` at the photon field `𝒜 = H_k^ph A` of the real
block field `A` (`chamberPhotonField`), `B = 𝒜 + C + A_χ` (link variables, `q = e_k`), `n_k = N³`
(l.8154), with `D_k` the coarse operator `coarseOperatorC` of the level-`k` data and
`I_k^x = chamberStepInteraction`.
The normalising `D_k(0)` is the coarse operator at the boundary character, `B = A_χ`
(`AffineSignedPerm.inputDensityAt` at the reference `(linkPhaseC q A_χ, chamberSitePhase … A_χ)`):
the printed `det D_k(0)` is the determinant on the antiperiodic spinor space `𝒱_k = 𝒮(1, ℓ)`
(l.10248–10251, l.10653, l.12820–12825), which the carrier represents as the periodic operator at
the seam connection `A_χ`. The carrier's `inputDensity` normalises at the periodic phases `(1, 1)`
instead; the two agree at `α_χ = 0` (`chamberInputDensity_zero_character`) and otherwise differ by
the constant factor `det D_k(A_χ) / det D_k(1)` of their normalisations (RV70 F1: with the
periodic reference eq:rgnl-exact-step would carry the extra constant `δZ_k(A_χ)/δZ_k(0_per)`).
For `k ≥ 1`: at `k = 0` the printed density is the chamber one (`D_0 = D_B + μ`, mode measure
`1/48`, l.10630, l.10685), not this definition. -/
def chamberInputDensity (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1 :=
  inputDensityAt (n := 2) (torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μk εv N (∑ X ∈ Pol, 𝔓 X C)
    (linkPhaseC q (chamberSeamField T αχ)) (chamberSitePhase L k q (chamberSeamField T αχ))
    (linkPhaseC q (chamberPhotonField L k N hT A + C + chamberSeamField T αχ))
    (chamberSitePhase L k q (chamberPhotonField L k N hT A + C + chamberSeamField T αχ))
    ⟨chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 (chamberPhotonField L k N hT A) C,
      chamberStepInteraction_mem_even ρ μk L k N sc hT cube q α αχ m Pol h𝓔 _ C⟩

/-- **The integrated density at the step data** `y_k^x(A; C) = ∫ dΨ 𝓕_k^x` (QED3.tex 31a47c5
l.12715): the Berezin integral of `chamberInputDensity` (weight `1`, `k ≥ 1`). -/
def chamberTerminalDensity (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) : ℂ :=
  berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
    (WeightedEven.val _ 1
      (chamberInputDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A C))

/-- **The vacuum and external terms factor out of the input density** (QED3.tex 31a47c5
l.10653–10656): `𝓕_k^x[ε^v, 𝔓] = e^{-ε^v n_k + ∑_X 𝔓_k(X, C)} 𝓕_k^x[0, 0]`, `n_k = N³`. -/
theorem chamberInputDensity_eq_exp_smul (hT : T = L ^ k * N) (cube : ChamberSite T → Cb)
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberInputDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A C =
      Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X C) •
        chamberInputDensity ρ μk L k N sc hT cube q α αχ 0 m Pol 0 𝓔 h𝓔 A C := by
  rw [chamberInputDensity, chamberInputDensity]
  simp only [Pi.zero_apply, sum_const_zero]
  exact inputDensityAt_eq_exp_smul _ _ _ _ _ _ _ _ εv N _ _ _ _ _ _

/-- **The integrated density is the terminal function at the step data** (QED3.tex 31a47c5
l.12715 and [TP1, eq:term-Y-density]): for complex `ε^v`, `y_k^x(A; C)` is `terminalDensityAt` of
the level-`k` data at `B = H_k^ph A + C + A_χ` with the reference at the character `A_χ` and the
interaction `I_k^x[m, 𝓔](H_k^ph A, C)`. -/
theorem chamberTerminalDensity_eq_terminalDensityAt (hT : T = L ^ k * N)
    (cube : ChamberSite T → Cb) (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ)
    (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A C =
      terminalDensityAt (n := 2) (torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μk εv N (∑ X ∈ Pol, 𝔓 X C)
        (linkPhaseC q (chamberSeamField T αχ)) (chamberSitePhase L k q (chamberSeamField T αχ))
        (linkPhaseC q (chamberPhotonField L k N hT A + C + chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N hT A + C + chamberSeamField T αχ))
        ⟨chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 (chamberPhotonField L k N hT A)
          C, chamberStepInteraction_mem_even ρ μk L k N sc hT cube q α αχ m Pol h𝓔 _ C⟩ :=
  berezin_val_inputDensityAt _ _ _ _ _ _ _ _ εv N _ _ _ _ _ _

/-- **The vacuum and external terms factor out of the integrated density**:
`y_k^x[ε^v, 𝔓](A; C) = e^{-ε^v n_k + ∑_X 𝔓_k(X, C)} y_k^x[0, 0](A; C)`. -/
theorem chamberTerminalDensity_eq_exp_mul (hT : T = L ^ k * N) (cube : ChamberSite T → Cb)
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A C =
      Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X C) *
        chamberTerminalDensity ρ μk L k N sc hT cube q α αχ 0 m Pol 0 𝓔 h𝓔 A C := by
  rw [chamberTerminalDensity, chamberTerminalDensity,
    chamberInputDensity_eq_exp_smul ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A C,
    _root_.map_smul, _root_.map_smul, smul_eq_mul]

/-- **At the trivial character the input density is the periodic instance of the carrier's
`inputDensity`** (the definition of C9-B r4): at `α_χ = 0` the reference `A_χ = 0` has the phases
`(1, 1)`. -/
theorem chamberInputDensity_zero_character (hT : T = L ^ k * N) (cube : ChamberSite T → Cb)
    (q α : ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberInputDensity ρ μk L k N sc hT cube q α 0 εv m Pol 𝔓 𝓔 h𝓔 A C =
      inputDensity (n := 2) (torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μk εv N (∑ X ∈ Pol, 𝔓 X C)
        (linkPhaseC q (chamberPhotonField L k N hT A + C + chamberSeamField T 0))
        (chamberSitePhase L k q (chamberPhotonField L k N hT A + C + chamberSeamField T 0))
        ⟨chamberStepInteraction ρ μk L k N sc hT cube q α 0 m Pol 𝓔 (chamberPhotonField L k N hT A)
          C, chamberStepInteraction_mem_even ρ μk L k N sc hT cube q α 0 m Pol h𝓔 _ C⟩ := by
  rw [chamberInputDensity, linkPhaseC_chamberSeamField_zero, chamberSitePhase_chamberSeamField_zero]
  rfl

/-- **At the trivial character and real `ε^v` the integrated density is the periodic instance of
TP1's `terminalDensity`** (the statement `chamberTerminalDensity_eq_terminalDensity` of C9-B r4,
retargeted). -/
theorem chamberTerminalDensity_zero_character (hT : T = L ^ k * N) (cube : ChamberSite T → Cb)
    (q α : ℝ) (εv : ℝ) (m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberTerminalDensity ρ μk L k N sc hT cube q α 0 εv m Pol 𝔓 𝓔 h𝓔 A C =
      terminalDensity (n := 2) (torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μk εv N (∑ X ∈ Pol, 𝔓 X C)
        (linkPhaseC q (chamberPhotonField L k N hT A + C + chamberSeamField T 0))
        (chamberSitePhase L k q (chamberPhotonField L k N hT A + C + chamberSeamField T 0))
        ⟨chamberStepInteraction ρ μk L k N sc hT cube q α 0 m Pol 𝓔 (chamberPhotonField L k N hT A)
          C, chamberStepInteraction_mem_even ρ μk L k N sc hT cube q α 0 m Pol h𝓔 _ C⟩ := by
  rw [chamberTerminalDensity_eq_terminalDensityAt, linkPhaseC_chamberSeamField_zero,
    chamberSitePhase_chamberSeamField_zero]
  exact terminalDensityAt_one _ _ _ _ _ _ _ _ εv N _ _ _ _

end Density

open AffineSignedPerm in
/-- **At zero mass the evaluated interaction is the sum of the substituted activities**
(QED3.tex 31a47c5 eq:rg-step-interaction-action l.10636–10639 at `m = 0`, the form
`∑_X E^a(X; t)[H_*^#(𝒜 + 𝒞(t)) Ψ]` of eq:interacting-tree-interaction l.18499–18502): the
interaction of `chamberStepInteraction` at `m = 0` is `∑_{X ∈ Pol}` of the activities `𝓔(X; 𝒜, C)`
substituted by the field maps of the total connection `𝒜 + C + A_χ`. Only at `m = 0` (the native
stop, l.13647–13651): at `m_* ≠ 0` the frame's `∑_X E^a(X)[H Ψ]` needs the activities with the
mass absorbed into the single-cube terms, `E^a = 𝓔_* - 1_{M-cube} m_*⟨ψ̄, ψ⟩` (l.18466–18471):
that form at every mass is `chamberStepInteraction_eq_sum_map_localInteraction`
(StopActivityTerminalMass.lean, `E^a` the carrier's `localInteraction`). -/
theorem chamberStepInteraction_zero_eq_sum_map (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ)
    [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (𝒜 C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberStepInteraction ρ μk L k N sc hT cube q α αχ 0 Pol 𝓔 𝒜 C =
      ∑ X ∈ Pol, ExteriorAlgebra.map (pairMap
        (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μk (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
          (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)))
          (chamberPairQuotient L k sc q α (𝒜 + C + chamberSeamField T αχ)))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
          (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)))
          (chamberPairQuotient L k sc q α (-(𝒜 + C + chamberSeamField T αχ))))) (𝓔 X (𝒜, C)) := by
  rw [chamberStepInteraction, stepInteraction, zero_smul, neg_zero, zero_add, map_sum]

/-! ### Witnesses -/

/-- **A nonzero even activity family** (witness of the hypothesis `h𝓔`): the scalar activity `1`
on every polymer and connection pair. -/
theorem exists_ne_zero_even_chamberActivity {Cb D G : Type*} [Nonempty D] :
    ∃ 𝓔 : Finset Cb → D → ExteriorAlgebra ℂ (G → ℂ), 𝓔 ≠ 0 ∧
      ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ)) := by
  refine ⟨fun _ _ ↦ 1, fun h ↦ ?_, fun _ _ ↦ Subalgebra.one_mem _⟩
  have h1 : (1 : ExteriorAlgebra ℂ (G → ℂ)) = 0 := congrFun (congrFun h ∅) (Classical.arbitrary D)
  have h2 := congrArg (ExteriorAlgebra.algebraMapInv (R := ℂ) (M := G → ℂ)) h1
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2

/-- **The linear orders of the generators exist** (witness of the instance hypotheses of the
densities): every finite type carries a linear order. -/
theorem nonempty_linearOrder_of_finite (α : Type*) [Finite α] : Nonempty (LinearOrder α) := by
  have := Fintype.ofFinite α
  exact ⟨LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective⟩

end AbelianGauge

/-- info: 'AbelianGauge.chamberStepInteraction_zero_eq_sum_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberStepInteraction_zero_eq_sum_map
