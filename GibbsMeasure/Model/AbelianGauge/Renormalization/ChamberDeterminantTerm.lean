/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CharacterSmallFieldGain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.NormalizedCharge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CalibrationConstants
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ContractionNatural
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberActivitySpace
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrection

/-!
# The local determinant terms at the data of the renormalization step

[NL1, §RGNL step] (QED3.tex 31a47c5 l.12637–12693) builds the determinant part of the step map
from the local determinant terms `E^d_k` of `prop:local-determinant-expansion`
(eq:local-determinant-definition, l.8255–8271): `δE_k^det(X; 𝒜, 𝒞) = E^d_k(X, 𝒜 + 𝒞) - E^d_k(X, 𝒞)`
and `E_k^det(X, 𝒞) = E^d_k(X, 𝒞) - E^d_k(X, 0)` (l.12639–12645), reblocked by `𝓛`. This file
defines `Ẽ_k` and `E^d_k` at the data of the step, at every level `k`, and instantiates the
step-map terms (`Extraction.determinantShift`, `Extraction.externalDeterminant`) at them.

**The step data** are those of the fluctuation part `chamberScaledCorrection` (C9): the level-`k`
torus `(ℤ/L^k (L M K'))³` of mesh `L^{-k}`, polymers of `M`-cubes (side `L^k M` sites, `L K'` per
side), FBM1's doubled Pauli matrices `γ_μ = diag(σ_μ, -σ_μ)`, `γ₅ = (0 1; 1 0)`, the weights
`(6, 6√2, 6√2, 6)`, the coefficients `b = 1`, `b_L = 1/L` and the running `b_k` at `k ≥ 1`, the
charge `q = e_k`, and a boundary character `χ_ν = e^{i q α_χ {ν}}` (l.6428–6431; the step uses
the antiperiodic one, `e α_χ = π`, l.948–949), carried by the seam connection `A_χ = seam α_χ`.

* `chamberLocalDeterminant`: FBM1's `Ẽ_k(X, B)` on the periodic level-`k` torus at the total
  connection `B` (level zero: `localDeterminantZero` of `F₀(B) = D_B + μ + b_L P_L(B)` and the
  level-zero polymer propagators; `k ≥ 1`: `localDeterminantC` at the transported coarse mean
  `P_L(B)`).
* `chamberDeterminantTerm`: `E^d_k(X, A) = ¼ (Ẽ_k(X, A) + Ẽ_k(X, -A) + conj Ẽ_k(X, Ā) +
  conj Ẽ_k(X, -Ā))` on the lattice links (`LatticeLink.equivCubicalCell`), `Ẽ_k` the term at the
  character (`B ↦ chamberLocalDeterminant (B + A_χ)`): the printed fixed-character
  symmetrisation.
* `chamberDeterminantTerm_neg`, `conj_chamberDeterminantTerm_star`: `E^d_k` is even and real
  (`prop:local-determinant-expansion`, last sentence), with no condition on the character.
* `isChargeConjugate_determinantShift_chamberDeterminantTerm`,
  `isRealFamily_determinantShift_chamberDeterminantTerm`: hence the charge and reality clauses of
  `K_k^x` for the scalar activity `δE_k^det` (l.12675–12676: "Evenness of `E_k^d` gives charge
  conjugation, and its conjugation identity gives reality"), from the generic
  `Extraction.isRealFamily_determinantShift`;
  `Extraction.isLocal_algebraMap`, `Extraction.repr_algebraMap_eq_zero_of_card_ne`: a scalar
  activity has no legs and is balanced (l.12670: "There are no legs").
* `chamberDeterminantTerm_eq_add_seam`: at a real character (`χ_ν = ±1`) `E^d_k(X, A)` is the
  carrier's total-connection symmetrisation at `A + A_χ`
  (`symmetrizedTerm_localDeterminantZero_add_seam`, `symmetrizedTerm_localDeterminantC_add_seam`).
* **`exists_chargeCeiling_norm_determinantShift_chamberDeterminantTerm_le`**: the pointwise gain
  eq:determinant-small-field-gain (l.8444–8450) for `δE_k^det` at the step data, at every level
  `k` with one tuple of constants, on the level-`k` domain `R̃_k × 𝔛_k` of `K_k^x`, with the
  printed `C_d` (`determinantCalibConst`, l.8271–8274 and eq:constants L21016–21018) — a corollary
  of `exists_chargeCeiling_norm_symmetrizedTerm_add_seam_sub_le_forall_level`, hence on the
  carrier's cornered convention (NOT the source statement; Divergences DEF-W111-CHAR (a),
  QED3-CHAR-EVENNESS, DEF-W111-SCALE).
* **`exists_chargeCeiling_activityNorm_reblockFamily_determinantShift_le`**:
  eq:rgnl-reblocked-determinant (l.12678–12690) at the step data, at every level: with the
  constants of the gain and the printed rate condition `L(κ - κ₀ - 1) ≥ κ`,
  `‖𝓛δE_k^det‖_{k+1}^x ≤ 8 c_rb L³ C_d M³ e_k^{1/4}` on `R̃_{k+1} × 𝔛_{k+1}` (the scaled-domain
  inclusion `connectionScale_mem` and eq:polymer-reblock-sum `sum_le_reblock`), which is
  `≤ e_k^{1/4-2ε}` under the printed charge condition `8 c_rb L³ C_d M³ e_k^{2ε} ≤ 1`, and
  `e_k^{1/4-2ε} ≤ e_{k+1}^{1/4-2ε}` — a reduction through the gain (same divergences).
* `exists_chamberDeterminantStep_data`, `exists_ne_zero_mem_connectionDomain`: witnesses of the
  data hypotheses (block scale, charge, torus) and of a nonzero connection pair of the domain.
* `Extraction.determinantShift_zero_snd`, `reblockFamily_determinantShift_chamberDeterminantTerm`:
  `δE^det(X; 𝒜, 0) = E^det(X, 𝒜)` (the restriction to `𝒞 = 0`, l.12691–12692) and the reblocked
  term `𝓛δE_k^det(Y; ζ) = ∑_{X̄^L = LY} δE_k^det(X; ζ_L)` at the connection scaling of the step.

Home (later): `Extraction.isRealFamily_determinantShift`, `Extraction.determinantShift_zero_snd`
next to `isChargeConjugate_determinantShift` (`Renormalization/FluctuationActivity`);
`Extraction.isLocal_algebraMap`, `Extraction.repr_algebraMap_eq_zero_of_card_ne` next to
`IsLocal` (`Renormalization/Activity`).

## References

* [NL1] QED3.tex 31a47c5, §RGNL "The step identity and bounds" (l.12637–12693).
* FBM1: QED3.tex 31a47c5 §6, `prop:local-determinant-expansion` (l.8276–8293),
  `prop:determinant-small-field-gain` (l.8444–8502).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell CubicalCochain EuclideanSpace LatticeGauge
open LatticeGauge.Abelian ZMod SimpleGraph AffineSignedPerm
open scoped Kronecker

namespace AbelianGauge

namespace Extraction

variable {C G : Type*}

/-- **A scalar activity is local** for every choice of legs: `algebraMap c` lies in every
subalgebra. -/
theorem isLocal_algebraMap [Finite G] [LinearOrder G] {D : Type*} (legs : Finset C → Set G)
    (f : Finset C → D → ℂ) :
    IsLocal legs fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ)) (f X ζ) :=
  fun _ _ ↦ Subalgebra.algebraMap_mem _ _

/-- **A scalar activity is balanced**: its coefficients vanish off the empty monomial, in
particular at every monomial on which two counts of legs (barred, unbarred) differ. -/
theorem repr_algebraMap_eq_zero_of_card_ne {B : Type*} [Finite B] [LinearOrder B] (c : ℂ)
    (P Q : B → Prop) [DecidablePred P] [DecidablePred Q] {T : Finset B}
    (hT : (T.filter P).card ≠ (T.filter Q).card) :
    (Pi.basisFun ℂ B).ExteriorAlgebra.repr (algebraMap ℂ (ExteriorAlgebra ℂ (B → ℂ)) c) T = 0 := by
  have hT0 : T ≠ ∅ := by
    rintro rfl
    exact hT (by simp)
  rw [Algebra.algebraMap_eq_smul_one, _root_.map_smul, Finsupp.smul_apply,
    ← ExteriorAlgebra.basis_empty (Pi.basisFun ℂ B), Module.Basis.repr_self, Finsupp.single_apply,
    ite_eq_right_iff.2 fun h ↦ absurd h.symm hT0, smul_zero]

/-- **The determinant shift is real** ([RN1, §2.2] for `δE^det` of [NL1, §2]) when the local
determinant family is even and real in the analytic sense, `E^d(X, -a) = E^d(X, a)` and
`conj E^d(X, ā) = E^d(X, a)`: `𝐊` acts on the scalar by conjugation, and
`conj δE^det(X; -ζ̄) = δE^det(X; ζ)`. -/
theorem isRealFamily_determinantShift [LinearOrder G] {A : Type*} [AddCommGroup A]
    [StarAddMonoid A] (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (dom : Set (A × A)) {Ed : Finset C → A → ℂ}
    (hneg : ∀ X a, Ed X (-a) = Ed X a) (hstar : ∀ X a, starRingEnd ℂ (Ed X (star a)) = Ed X a) :
    IsRealFamily kr dom fun X ζ ↦
      algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ)) (determinantShift Ed X ζ) := by
  intro X ζ _
  rw [AlgHom.commutes, ExteriorAlgebra.mapRingHom_algebraMap]
  congr 1
  simp only [determinantShift, Prod.fst_neg, Prod.snd_neg, Prod.fst_star, Prod.snd_star, map_sub]
  rw [← neg_add, ← star_add, ← star_neg, ← star_neg, hstar, hstar, hneg, hneg]

/-- **The restriction of the determinant shift to `𝒞 = 0` is the external determinant**:
`δE^det(X; 𝒜, 0) = E^d(X, 𝒜) - E^d(X, 0) = E^det(X, 𝒜)` ([NL1] l.12691–12692). -/
theorem determinantShift_zero_snd {A : Type*} [AddZeroClass A] (Ed : Finset C → A → ℂ)
    (X : Finset C) (a : A) : determinantShift Ed X (a, 0) = externalDeterminant Ed X a := by
  simp only [determinantShift, externalDeterminant, add_zero]

end Extraction

section Definition

variable (ρ : ℝ) (L M K' : ℕ) [NeZero L] [NeZero M] [NeZero K']

/-- **FBM1's local determinant term `Ẽ_k(X, B)` at the step data** (QED3.tex 31a47c5
eq:local-determinant-definition l.8255–8265; data in the module docstring), on the periodic
level-`k` torus at the total connection `B`. At `k = 0`: `Ẽ₀` of `F₀(B) = D_B + μ + b_L P_L(B)`
(`μ = m + ρ/2 ∑ w`, `b_L = 1/L`, unit sites, `M`-cubes of side `M`) with the level-zero polymer
propagators; at `k = k₀ + 1`: `Ẽ_k` at the coefficients `b_k`, `b_L = 1/L`, cubes of side `L^k M`
sites and the transported coarse mean `P_L(B) = Π_χ`, `χ = e^{i q τ B}` (`coarseTransportMap`).
At a boundary character the source's term is `B ↦ Ẽ_k(X, B + A_χ)` (`chamberDeterminantTerm`). -/
def chamberLocalDeterminant : (k : ℕ) → ℝ → ℝ → Finset (Fin 3 → ZMod (L * K')) →
    (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) → ℂ
  | 0, m, q, X, B =>
    localDeterminantZero
      (chamberDiracC (torusCast (L ^ 0 * (L * (M * K'))))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
        (expLinkC q B) +
        (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) ↦
            torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) v.1))
          (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) B))
      (1 ⊗ₖ fromBlocks 0 1 1 0)
      (levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L
        (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
        (L : ℝ)⁻¹ M (expLinkC q B) (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) B)
        (fun k ↦ cubeNeighbours k) X)
  | k₀ + 1, m, q, X, B =>
    localDeterminantC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
      (torusCast (L ^ (k₀ + 1) * (L * (M * K')))) (torusCoarse (L ^ (k₀ + 1)) (L * (M * K'))) L
      (L ^ (k₀ + 1)) (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
      (L ^ (k₀ + 1) * M) (fromBlocks 0 1 1 0) (blockPenaltyCoeff L (k₀ + 1)) (L : ℝ)⁻¹ q (k₀ + 1)
      torusLift (1 ⊗ₖ fromBlocks 0 1 1 0)
      (blockMeanUnits (torusCoarse L (M * K')) (expPhaseC q
        (coarseTransportMap (torusCast (L ^ (k₀ + 1) * (L * (M * K')))) L (k₀ + 1) (L * (M * K')))
        B))
      (fun k ↦ cubeNeighbours k) X B

/-- **The local determinant term `E^d_k` at the step data** (QED3.tex 31a47c5
eq:local-determinant-definition l.8266–8269 at the boundary character of l.6428–6431, the term
entering `δE_k^det` and `E_k^det` of l.12639–12645):
`E^d_k(X, A) = ¼ (Ẽ_k(X, A) + Ẽ_k(X, -A) + conj Ẽ_k(X, Ā) + conj Ẽ_k(X, -Ā))` for a complex
connection `A` on the lattice links of the level-`k` torus, with `Ẽ_k(X, B)` the term at the
character, `chamberLocalDeterminant` at `B + A_χ`, `A_χ = seam α_χ` (the step uses the
antiperiodic character `e α_χ = π`, l.948–949). -/
def chamberDeterminantTerm (k : ℕ) (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (X : Finset (Fin 3 → ZMod (L * K')))
    (A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) : ℂ :=
  symmetrizedTerm (fun B ↦ chamberLocalDeterminant ρ L M K' k m q X
      (B + fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ b : ℝ) : ℂ)))
    fun b ↦ A (LatticeLink.equivCubicalCell.symm b)

variable {ρ L M K'}

/-- **`E^d_k` is even** at the step data (QED3.tex 31a47c5 l.8292: "even in `A`"), at every
character. -/
theorem chamberDeterminantTerm_neg (k : ℕ) (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (X : Finset (Fin 3 → ZMod (L * K')))
    (A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) :
    chamberDeterminantTerm ρ L M K' k m q αχ X (-A) =
      chamberDeterminantTerm ρ L M K' k m q αχ X A :=
  symmetrizedTerm_neg _ fun b ↦ A (LatticeLink.equivCubicalCell.symm b)

/-- **`E^d_k` is real in the analytic sense** at the step data (QED3.tex 31a47c5 l.8292:
`conj E^d_k(X, Ā) = E^d_k(X, A)`), at every character. -/
theorem conj_chamberDeterminantTerm_star (k : ℕ) (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (X : Finset (Fin 3 → ZMod (L * K')))
    (A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) :
    starRingEnd ℂ (chamberDeterminantTerm ρ L M K' k m q αχ X (star A)) =
      chamberDeterminantTerm ρ L M K' k m q αχ X A :=
  conj_symmetrizedTerm_star _ fun b ↦ A (LatticeLink.equivCubicalCell.symm b)

/-- **At a real character `E^d_k` is the symmetrisation at the total connection** (`χ_ν = ±1`,
`e^{2 i q α_χ {ν}} = 1`; the antiperiodic character is one):
`E^d_k(X, A) = symmetrizedTerm Ẽ_k(X, ·) (A + A_χ)`, the form of FBM1 Propositions 6.1–6.2 at the
character in the carrier (`symmetrizedTerm_localDeterminantZero_add_seam`,
`symmetrizedTerm_localDeterminantC_add_seam`). -/
theorem chamberDeterminantTerm_eq_add_seam {m q : ℝ} {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) (k : ℕ)
    (X : Finset (Fin 3 → ZMod (L * K')))
    (A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) :
    chamberDeterminantTerm ρ L M K' k m q αχ X A =
      symmetrizedTerm (chamberLocalDeterminant ρ L M K' k m q X)
        ((fun b ↦ A (LatticeLink.equivCubicalCell.symm b)) +
          fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ b : ℝ) : ℂ)) := by
  cases k with
  | zero =>
    exact symmetrizedTerm_localDeterminantZero_add_seam
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ρ L (M * K') (fromBlocks 0 1 1 0) m M
      (L * K') q αχ hχ X _
  | succ k₀ =>
    exact symmetrizedTerm_localDeterminantC_add_seam
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ρ L (M * K') (k₀ + 1) (fromBlocks 0 1 1 0) m
      (L ^ (k₀ + 1) * M) (L * K') q αχ hχ X _

/-- **The charge clause of `𝓛δE_k^det ∈ K_{k+1}^x`** at the source (QED3.tex 31a47c5
l.12675–12676, "Evenness of `E_k^d` gives charge conjugation"): the scalar activity
`δE_k^det(X; 𝒜, 𝒞)` at the step data is charge conjugate for every `Cg`, on every domain. -/
theorem isChargeConjugate_determinantShift_chamberDeterminantTerm {G : Type*} [Finite G]
    [LinearOrder G] (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (k : ℕ) (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))) :
    Extraction.IsChargeConjugate cg dom fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
      (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m q αχ) X ζ) :=
  Extraction.isChargeConjugate_determinantShift cg dom fun X a ↦
    chamberDeterminantTerm_neg k m q αχ X a

/-- **The reality clause of `𝓛δE_k^det ∈ K_{k+1}^x`** at the source (QED3.tex 31a47c5 l.12676,
"its conjugation identity gives reality"): the scalar activity `δE_k^det` at the step data
satisfies `𝐊 δE_k^det(X; -ζ̄) = δE_k^det(X; ζ)` for every `𝐊 = conj ∘ map kr`, on every
domain. -/
theorem isRealFamily_determinantShift_chamberDeterminantTerm {G : Type*} [LinearOrder G]
    (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (k : ℕ) (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))) :
    Extraction.IsRealFamily kr dom fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
      (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m q αχ) X ζ) :=
  Extraction.isRealFamily_determinantShift kr dom
    (fun X a ↦ chamberDeterminantTerm_neg k m q αχ X a)
    fun X a ↦ conj_chamberDeterminantTerm_star k m q αχ X a

/-- **The reblocked determinant term at the step data** (QED3.tex 31a47c5 l.12646–12653 with
eq:rg-reblocking-definition): for fine polymers `𝒳`, any generator map `f` (`S_L` fixes scalars)
and the connection scaling `ζ ↦ ζ_L` of the step,
`𝓛δE_k^det(Y; ζ) = ∑_{X ∈ 𝒳, X̄^L = LY} δE_k^det(X; ζ_L)`. -/
theorem reblockFamily_determinantShift_chamberDeterminantTerm {G J : Type*} (k : ℕ) (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (Y : Finset (Fin 3 → ZMod K'))
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)) :
    Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
        (Extraction.connectionScale L (L ^ k) (M * K'))
        (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
          (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m q αχ) X ζ)) Y ζ =
      algebraMap ℂ _ (∑ X ∈ 𝒳 with X.image (torusCoarse L K') = Y,
        Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m q αχ) X
          (Extraction.connectionScale L (L ^ k) (M * K') ζ)) :=
  Extraction.reblockFamily_algebraMap 𝒳 _ f _ _ Y ζ

end Definition

section Gain

/-- The torus side condition of the step data: `3 M + L ≤ L M K'` for `L, M ≥ 1`, `K' ≥ 13`. -/
theorem three_mul_add_le_mul_mul_of_thirteen_le {L M K' : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hK' : 13 ≤ K') : 3 * M + L ≤ L * (M * K') := by
  have h1 : 13 * (L * M) ≤ L * (M * K') :=
    calc 13 * (L * M) = L * M * 13 := by ring
      _ ≤ L * M * K' := Nat.mul_le_mul_left _ hK'
      _ = L * (M * K') := by ring
  have h2 : M ≤ L * M := Nat.le_mul_of_pos_left M hL
  have h3 : L ≤ L * M := Nat.le_mul_of_pos_right L hM
  calc 3 * M + L ≤ 3 * (L * M) + L * M := Nat.add_le_add (Nat.mul_le_mul_left 3 h2) h3
    _ = 4 * (L * M) := by ring
    _ ≤ 13 * (L * M) := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ L * (M * K') := h1

/-- **The pointwise gain eq:determinant-small-field-gain for `δE_k^det` at the step data, at
every level with one tuple of constants** (QED3.tex 31a47c5 `prop:determinant-small-field-gain`
l.8444–8450 under eq:determinant-gain-conditions l.8436–8441, as used in
eq:rgnl-reblocked-determinant l.12678–12686) — a REDUCTION on the carrier's cornered
convention, NOT the source statement (it restates
`exists_chargeCeiling_norm_symmetrizedTerm_add_seam_sub_le_forall_level`; Divergences
DEF-W111-CHAR (a), QED3-CHAR-EVENNESS, DEF-W111-SCALE). At FBM1's data,
`0 < ρ ≤ 1`, odd `L ≥ 5` and every Hölder exponent `0 < α_h < 1`, there are a rate `γd > 0` and a
constant `a' ≥ 0` of FBM1's eq:zero-row-bounds (`IsZeroRowConstant`) such that for every `κ ≥ 0`
one charge ceiling `ē₀` serves every `C^F ≥ 32 a' e^{27(κ+2)}`, `C_P^ph`, `γ_w ≥ 0`, every block
scale `M` (`L ∣ M`, `M / L` odd, `4L < M`, `M ≥ M_F(a', C_V, κ + 2)` of eq:constants-M), every odd
`K' ≥ 13` (the torus `ℓ_k = L M K'`), every level `k`, every mass `0 ≤ m ≤ L^{-k}` and every
charge `e ≤ ē₀` with eq:determinant-gain-conditions (`v = -log e ≥ 9`, `e^ε ≤ 1/4`,
`8 M (v/4 + 4) e^ε ≤ 1`, and `M v² ≤ ℓ_k`): for `(𝒜, 𝒞)` in the level-`k` domain
`R̃_k × 𝔛_k` of `K_k^x`, every real character (`χ_ν = ±1`) and every polymer `X`,
`|δE_k^det(X; 𝒜, 𝒞)| ≤ 8 C_d M³ e^{1/4} e^{-κ d_M(X)}` with the printed
`C_d = determinantCalibConst C^F C_P^ph γ_w M` (l.8271–8274 at `b = 1`, calibrated `C_w`).
The last gain condition `M v_k² ≤ ℓ_k` is printed (l.8441); it is a standing assumption of the
section of `thm:rgnl-current-step` (l.11203–11205: `ℓ ≥ M r_k`, with `r_k ≥ v_k²` of l.8442 and
l.13353, and l.11265–11267), not a charge condition. -/
theorem exists_chargeCeiling_norm_determinantShift_chamberDeterminantTerm_le {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
      ∀ κ : ℝ, 0 ≤ κ → ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ CF CPph γw : ℝ, 0 ≤ γw →
      32 * a' * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κ + 2) ≤ (M : ℝ) →
      Odd K' → 13 ≤ K' →
      ∀ (k : ℕ) (m : ℝ), 0 ≤ m → m ≤ 1 / (L ^ k : ℕ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
      8 * (M : ℝ) * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 →
      (M : ℝ) * (-Real.log e) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) →
      ∀ (θ : ℝ) (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)),
      ζ ∈ Extraction.connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * αχ I) ^ 2 = 1) →
      ∀ X : Finset (Fin 3 → ZMod (L * K')),
      ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected →
      ‖Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m e αχ) X ζ‖ ≤
        8 * determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) *
          Real.exp (-(κ * Polymer.size (L * K') X)) := by
  obtain ⟨γd, hγd, a', ha', hZ, H⟩ :=
    exists_chargeCeiling_norm_symmetrizedTerm_add_seam_sub_le_forall_level ρ hρ hρ1 L hL hL5 hε
      hαh0 hαh1
  refine ⟨γd, hγd, a', ha', hZ, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF M K' _ _ hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he
    he₀ hv heε hgain hℓ θ ζ hζ αχ hχ X hX ↦ ?_⟩
  obtain ⟨H₀, H₁⟩ := H CF CPph γw hγw hCF
  obtain ⟨hζ1, hζ2⟩ := hζ
  rw [connectionThreshold_one, connectionThreshold_two, connectionThreshold_three] at hζ1
  have hL1 : 1 ≤ L := by omega
  have hM1 : 1 ≤ M := by omega
  have h3 := three_mul_add_le_mul_mul_of_thirteen_le hL1 hM1 h13
  have hd : L * M ∣ L * (M * K') := mul_dvd_mul_left L (dvd_mul_right M K')
  have hq : L * (M * K') / (L * M) = K' := by
    rw [← mul_assoc, Nat.mul_div_cancel_left K' (Nat.mul_pos (by omega) (by omega))]
  rw [Extraction.determinantShift, chamberDeterminantTerm_eq_add_seam hχ,
    chamberDeterminantTerm_eq_add_seam hχ, determinantCalibConst_eq]
  cases k with
  | zero =>
    have h := H₀ (M * K') m hm0 (by simpa using hm1) M (L * K') (by ring) hLM hoddM
      (by simpa using h3) h4 hthr hd (by rw [hq]; exact hoddK) (by rw [hq]; exact h13) e he he₀
      hv heε hgain hℓ θ (fun b ↦ ζ.1 (LatticeLink.equivCubicalCell.symm b))
      (fun b ↦ ζ.2 (LatticeLink.equivCubicalCell.symm b))
      (by simpa only [Equiv.symm_apply_apply, Nat.cast_mul] using hζ1)
      (by simpa only [Equiv.symm_apply_apply] using hζ2) αχ X hX
    exact h
  | succ k₀ =>
    have hpos : 0 < L ^ (k₀ + 1) := pow_pos (by omega) _
    have hdiv : L ^ (k₀ + 1) * M / L ^ (k₀ + 1) = M := Nat.mul_div_cancel_left M hpos
    have H := H₁ (M * K') (k₀ + 1) (by omega) m hm0 hm1 (L ^ (k₀ + 1) * M) (L * K') (by ring)
    rw [hdiv] at H
    have h := H (by rw [mul_comm L]; exact mul_dvd_mul_left _ hLM)
      (by rw [mul_comm L, Nat.mul_div_mul_left M L hpos]; exact hoddM)
      (by
        rw [show 3 * (L ^ (k₀ + 1) * M) + L * L ^ (k₀ + 1) = L ^ (k₀ + 1) * (3 * M + L) by ring]
        exact Nat.mul_le_mul_left _ h3)
      (by
        rw [show 4 * (L * L ^ (k₀ + 1)) = L ^ (k₀ + 1) * (4 * L) by ring]
        exact (Nat.mul_lt_mul_left hpos).2 h4)
      hthr hd (by rw [hq]; exact hoddK) (by rw [hq]; exact h13) e he he₀ hv heε hgain hℓ θ
      (fun b ↦ ζ.1 (LatticeLink.equivCubicalCell.symm b))
      (fun b ↦ ζ.2 (LatticeLink.equivCubicalCell.symm b))
      (by simpa only [Equiv.symm_apply_apply, Nat.cast_mul] using hζ1)
      (by simpa only [Equiv.symm_apply_apply] using hζ2) αχ X hX
    exact h

end Gain

section Reblocked

/-- **[NL1] eq:rgnl-reblocked-determinant at the step data** (QED3.tex 31a47c5 l.12678–12690),
at every level `k`, a REDUCTION through
`exists_chargeCeiling_norm_determinantShift_chamberDeterminantTerm_le`, NOT the source statement:
the carrier's cornered convention (Divergences DEF-W111-CHAR (a), QED3-CHAR-EVENNESS,
DEF-W111-SCALE). The gain condition `M v_k² ≤ ℓ_k` (l.8441) is a hypothesis here, as in the
source: a standing assumption of the section of `thm:rgnl-current-step` (l.11203–11205,
`ℓ ≥ M r_k` with `r_k ≥ v_k²`, l.8442 and l.13353; l.11265–11267). With the
constants of that theorem, for every rate `κ ≥ κ₀` with the printed `L(κ - κ₀ - 1) ≥ κ`
(l.12687) and all its data, every Hölder exponent `θ ≥ 0`, every real character, every generator
map `f` (`S_L`; it fixes scalars), every generator weights `w' ≥ 0` (scalars have no legs) and
every family `𝒳` of wall-connected fine polymers (`X̄^L = LY` classes `X ↦ X.image (torusCoarse L
K')`):
* `‖𝓛δE_k^det‖_{k+1}^x ≤ 8 c_rb L³ C_d M³ e_k^{1/4}`, the activity norm at rate `κ` over the
  level-`k+1` domain `R̃_{k+1} × 𝔛_{k+1}` of `K_{k+1}^x` (charge `e_{k+1} = L^{1/2} e_k`, cubes of
  side `L^{k+1} M` sites, `K'` per side), `c_rb = c_X K_pol` (`sizeConst * count₀`),
  `C_d = determinantCalibConst` — from eq:determinant-small-field-gain at the scaled arguments
  (`connectionScale_mem`, l.12667) and eq:polymer-reblock-sum (`sum_le_reblock`, l.21825–21828);
* under the printed charge condition `8 c_rb L³ C_d M³ e_k^{2ε} ≤ 1` (l.12688–12690),
  `8 c_rb L³ C_d M³ e_k^{1/4} ≤ e_k^{1/4-2ε}`;
* `e_k^{1/4-2ε} ≤ e_{k+1}^{1/4-2ε}` (`ε ≤ 1/200`, `L ≥ 1`).
Witnesses of the data: `exists_chamberDeterminantStep_data`, `exists_ne_zero_mem_connectionDomain`,
`exists_seamAngle_exp_eq_neg_one` (`ChamberScaledCorrectionMembership`). -/
theorem exists_chargeCeiling_activityNorm_reblockFamily_determinantShift_le {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
      ∀ κ : ℝ, Polymer.decay₀ ≤ κ → κ ≤ L * (κ - Polymer.decay₀ - 1) →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ CF CPph γw : ℝ, 0 ≤ γw →
      32 * a' * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κ + 2) ≤ (M : ℝ) →
      Odd K' → 13 ≤ K' →
      ∀ (k : ℕ) (m : ℝ), 0 ≤ m → m ≤ 1 / (L ^ k : ℕ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
      8 * (M : ℝ) * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 →
      (M : ℝ) * (-Real.log e) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) →
      ∀ θ : ℝ, 0 ≤ θ → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * αχ I) ^ 2 = 1) →
      ∀ {G J : Type*} [Fintype J] [LinearOrder J] (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (w' : J → ℝ),
      0 ≤ w' → ∀ 𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))),
      (∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      Extraction.activityNorm w' κ (Polymer.size K')
          (Extraction.connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
          (Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
            (Extraction.connectionScale L (L ^ k) (M * K'))
            (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
              (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m e αχ) X ζ))) ≤
        ENNReal.ofReal (8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
          determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (1 / 4 : ℝ)) ∧
      (8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
          determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (2 * ε) ≤ 1 →
        8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
          determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) ≤
            e ^ (1 / 4 - 2 * ε)) ∧
      e ^ (1 / 4 - 2 * ε) ≤ ((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 2 * ε) := by
  obtain ⟨γd, hγd, a', ha', hZ, H⟩ :=
    exists_chargeCeiling_norm_determinantShift_chamberDeterminantTerm_le hρ hρ1 L hL hL5 hε hαh0
      hαh1
  refine ⟨γd, hγd, a', ha', hZ, fun κ hκ0 hκL ↦ ?_⟩
  have hd0 : 0 ≤ Polymer.decay₀ := by
    rw [Polymer.decay₀]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  obtain ⟨ē₀, hē₀, H⟩ := H κ (hd0.trans hκ0)
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF M K' _ _ hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he
    he₀ hv heε hgain hℓ θ hθ αχ hχ G J _ _ f w' hw' 𝒳 h𝒳 ↦ ⟨?_, fun hc ↦ ?_, ?_⟩⟩
  · have hCd : 0 ≤ determinantCalibConst CF CPph γw M := by
      rw [determinantCalibConst_eq]
      positivity
    have hc0 : 0 ≤ Polymer.sizeConst * Polymer.count₀ := by
      rw [Polymer.sizeConst, Polymer.count₀]
      positivity
    have ha0 : 0 ≤ 8 * determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) := by
      have := Real.rpow_nonneg he.le (1 / 4 : ℝ)
      positivity
    have hs := chamberScale_conditions (L := L) (M := M) (K' := K') (by omega) (by omega) h13
    refine Extraction.activityNorm_reblockFamily_le 𝒳 _ f _ _ hw' (by positivity) fun Y ζ hζ ↦ ?_
    rw [connectionThreshold_one, connectionThreshold_two, connectionThreshold_three] at hζ
    have hζL := (Extraction.connectionScale_mem he (by linarith) hθ (by omega)
      (by positivity) hs.1 hs.2 hζ).2
    refine (Extraction.sum_le_reblock (L := L) (N' := K') h𝒳 Y
      (t := fun X ↦ ExteriorAlgebra.weightedCoeffNorm (Pi.basisFun ℂ J) w'
        (ExteriorAlgebra.map f (algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
          (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m e αχ) X
            (Extraction.connectionScale L (L ^ k) (M * K') ζ)))))
      ha0 hκ0 hκL fun X hX _ ↦ ?_).trans_eq (by ring)
    rw [AlgHom.commutes, ExteriorAlgebra.weightedCoeffNorm_algebraMap, neg_mul]
    exact H CF CPph γw hγw hCF M K' hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he he₀ hv heε
      hgain hℓ θ _ (by rwa [connectionThreshold_one, connectionThreshold_two,
        connectionThreshold_three]) αχ hχ X (h𝒳 X hX)
  · have hsplit : e ^ (1 / 4 : ℝ) = e ^ (2 * ε) * e ^ (1 / 4 - 2 * ε) := by
      rw [← Real.rpow_add he]
      congr 1
      ring
    calc 8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
          determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) =
        (8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
          determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (2 * ε)) *
            e ^ (1 / 4 - 2 * ε) := by rw [hsplit]; ring
      _ ≤ 1 * e ^ (1 / 4 - 2 * ε) :=
          mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg he.le _)
      _ = e ^ (1 / 4 - 2 * ε) := one_mul _
  · have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast NeZero.one_le) (by norm_num)
    exact Real.rpow_le_rpow he.le (le_mul_of_one_le_left he.le hL1) (by linarith)

end Reblocked

section Witness

open Filter Topology

/-- **A nonzero connection pair of the domain `R̃_k × 𝔛_k`** (witness of the domain hypotheses of
`exists_chargeCeiling_norm_determinantShift_chamberDeterminantTerm_le`): the domain is open and
contains `0` (`isOpen_connectionDomain`, `zero_mem_connectionDomain`), so it contains `(0, c)`
for a small nonzero constant `c`. -/
theorem exists_ne_zero_mem_connectionDomain (n N M : ℕ) [NeZero n] [NeZero N]
    {R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ} (hθ : 0 ≤ θ) (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) (h₃ : 0 < θ₃)
    (h₄ : 0 < t₁) (h₅ : 0 < t₂) :
    ∃ ζ ∈ Extraction.connectionDomain (ι := Fin 3) n N M R θ θ₁ θ₂ θ₃ t₁ t₂, ζ ≠ 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (Extraction.isOpen_connectionDomain (ι := Fin 3) (n := n) (N := N) (M := M) (R := R)
      (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (t₁ := t₁) (t₂ := t₂) hθ) 0
    (Extraction.zero_mem_connectionDomain (ι := Fin 3) n N (M := M) (R := R) (θ := θ) h₁ h₂ h₃
      h₄ h₅)
  have hc : ‖(fun _ : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) ↦ ((r / 2 : ℝ) : ℂ))‖ ≤ r / 2 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨(0, fun _ ↦ ((r / 2 : ℝ) : ℂ)), hball ?_, fun h ↦ ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt (by simpa using hr) (hc.trans_lt (by linarith))
  · have h2 := congrArg (fun ζ : (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ↦ ζ.2 ⟨0, 0⟩) h
    simp only [Prod.snd_zero, Pi.zero_apply, Complex.ofReal_eq_zero] at h2
    linarith

/-- **The data of the step-data determinant bounds are jointly satisfiable** (witness of the data
hypotheses of `exists_chargeCeiling_norm_determinantShift_chamberDeterminantTerm_le` and
`exists_chargeCeiling_activityNorm_reblockFamily_determinantShift_le`): for odd `L ≥ 5`, `ε > 0`,
every threshold `T` (e.g. FBM1's `M_F`) and every charge ceiling `ē₀ > 0` there are a block scale
`M = L^j` (`L ∣ M`, `M / L` odd, `4L < M`, `M ≥ T`), a charge `0 < e ≤ ē₀` with the first three
eq:determinant-gain-conditions at `M` (`-log e ≥ 9`, `e^ε ≤ 1/4`, `8 M (-log e / 4 + 4) e^ε ≤ 1`)
and an odd `K' ≥ 13` with the fourth, `M (-log e)² ≤ L M K'` (a large enough torus). -/
theorem exists_chamberDeterminantStep_data (L : ℕ) (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (T ē₀ : ℝ) (hē₀ : 0 < ē₀) :
    ∃ M : ℕ, 0 < M ∧ L ∣ M ∧ Odd (M / L) ∧ 4 * L < M ∧ T ≤ (M : ℝ) ∧
      ∃ e : ℝ, 0 < e ∧ e ≤ ē₀ ∧ 9 ≤ -Real.log e ∧ e ^ ε ≤ 1 / 4 ∧
        8 * (M : ℝ) * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 ∧
        ∃ K' : ℕ, Odd K' ∧ 13 ≤ K' ∧
          (M : ℝ) * (-Real.log e) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) := by
  have hL1 : 1 < L := by omega
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt T (by exact_mod_cast hL1 : (1 : ℝ) < L)
  have hM0 : 0 < L ^ (j + 2) := pow_pos (by omega) _
  have hdiv : L ^ (j + 2) / L = L ^ (j + 1) := by
    rw [pow_succ L (j + 1), Nat.mul_div_cancel _ (by omega)]
  have hpj : 1 ≤ L ^ j := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 * L < L ^ (j + 2) := by
    rw [pow_add, pow_two]
    nlinarith
  have hT : T ≤ ((L ^ (j + 2) : ℕ) : ℝ) := by
    refine hj.le.trans ?_
    push_cast
    exact pow_le_pow_right₀ (by exact_mod_cast hL1.le) (by omega)
  refine ⟨L ^ (j + 2), hM0, dvd_pow_self L (by omega), by rw [hdiv]; exact hL.pow, h4, hT, ?_⟩
  set M : ℝ := ((L ^ (j + 2) : ℕ) : ℝ) with hMdef
  have hMpos : 0 < M := by positivity
  -- the charge, as `e → 0⁺`
  have ht : Tendsto (fun e : ℝ ↦ -Real.log e) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hu : Tendsto (fun e : ℝ ↦ e ^ (ε / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (ε / 2) (Or.inr (by positivity))).tendsto
    rw [Real.zero_rpow (by positivity)] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hδ : (0 : ℝ) < min (1 / 2) (1 / (34 * M)) := lt_min (by norm_num) (by positivity)
  have hlogev : ∀ᶠ e in 𝓝[>] (0 : ℝ), -Real.log e ≤ e ^ (-(ε / 2)) := by
    have hb := (isLittleO_rpow_exp_pos_mul_atTop 1 (by positivity : 0 < ε / 2)).bound one_pos
    filter_upwards [ht.eventually hb, ht.eventually (eventually_gt_atTop 0),
      self_mem_nhdsWithin] with e h1 h2 he
    have he0 : (0 : ℝ) < e := he
    rw [Real.rpow_one, Real.norm_of_nonneg h2.le, Real.norm_of_nonneg (Real.exp_pos _).le,
      one_mul] at h1
    rw [Real.rpow_def_of_pos he0]
    convert h1 using 2
    ring
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e ≤ ē₀ ∧ 9 ≤ -Real.log e ∧
      e ^ (ε / 2) < min (1 / 2) (1 / (34 * M)) ∧ -Real.log e ≤ e ^ (-(ε / 2)) := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hē₀,
      ht.eventually (eventually_ge_atTop 9), hu.eventually (gt_mem_nhds hδ), hlogev]
      with e he he₀ hv hu' hlog
    exact ⟨he, he₀.2.le, hv, hu', hlog⟩
  obtain ⟨e, he, he₀, hv, hu', hlog'⟩ := hev.exists
  have hu0 : 0 ≤ e ^ (ε / 2) := Real.rpow_nonneg he.le _
  have hu1 : e ^ (ε / 2) < 1 / 2 := hu'.trans_le (min_le_left _ _)
  have huM : e ^ (ε / 2) < 1 / (34 * M) := hu'.trans_le (min_le_right _ _)
  have hsq : e ^ ε = e ^ (ε / 2) * e ^ (ε / 2) := by
    rw [← Real.rpow_add he]
    congr 1
    ring
  have hmul : e ^ (-(ε / 2)) * e ^ ε = e ^ (ε / 2) := by
    rw [← Real.rpow_add he]
    congr 1
    ring
  have hv0 : 0 ≤ -Real.log e := by linarith
  have heε : e ^ ε ≤ 1 / 4 := by
    rw [hsq]
    nlinarith
  have hgain : 8 * M * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 := by
    have hε0 : 0 ≤ e ^ ε := Real.rpow_nonneg he.le _
    have h1 : (-Real.log e / 4 + 4) * e ^ ε ≤ e ^ (ε / 2) / 4 + 4 * e ^ (ε / 2) := by
      have h2 : -Real.log e * e ^ ε ≤ e ^ (ε / 2) := by
        rw [← hmul]
        exact mul_le_mul_of_nonneg_right hlog' hε0
      have h3 : e ^ ε ≤ e ^ (ε / 2) := by
        rw [hsq]
        nlinarith
      nlinarith
    have h4' : 8 * M * (e ^ (ε / 2) / 4 + 4 * e ^ (ε / 2)) ≤ 1 := by
      have h5 : 34 * M * e ^ (ε / 2) < 1 := by
        rw [lt_div_iff₀ (by positivity)] at huM
        linarith
      nlinarith
    calc 8 * M * (-Real.log e / 4 + 4) * e ^ ε = 8 * M * ((-Real.log e / 4 + 4) * e ^ ε) := by
          ring
      _ ≤ 8 * M * (e ^ (ε / 2) / 4 + 4 * e ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := h4'
  refine ⟨e, he, he₀, hv, heε, hgain, 2 * ⌈(-Real.log e) ^ 2⌉₊ + 13,
    ⟨⌈(-Real.log e) ^ 2⌉₊ + 6, by ring⟩, by omega, ?_⟩
  have hc : (-Real.log e) ^ 2 ≤ ((2 * ⌈(-Real.log e) ^ 2⌉₊ + 13 : ℕ) : ℝ) := by
    have := Nat.le_ceil ((-Real.log e) ^ 2)
    push_cast
    linarith
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  have hK0 : (0 : ℝ) ≤ ((2 * ⌈(-Real.log e) ^ 2⌉₊ + 13 : ℕ) : ℝ) := by positivity
  rw [Nat.cast_mul, Nat.cast_mul, ← hMdef]
  calc M * (-Real.log e) ^ 2 ≤ M * ((2 * ⌈(-Real.log e) ^ 2⌉₊ + 13 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hc hMpos.le
    _ ≤ (L : ℝ) * (M * ((2 * ⌈(-Real.log e) ^ 2⌉₊ + 13 : ℕ) : ℝ)) :=
        le_mul_of_one_le_left (by positivity) hL1'

end Witness

end AbelianGauge
