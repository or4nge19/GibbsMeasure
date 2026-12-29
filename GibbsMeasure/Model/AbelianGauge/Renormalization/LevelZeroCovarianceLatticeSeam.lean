/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationFieldLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationFieldGauge

/-!
# The level-zero covariance under the lattice symmetries at the step data and at the seam

The kernel half of the lattice line of [NL1, prop:rgnl-symmetries] at `k = 0`
(eq:rgnl-lattice-symmetry, QED3.tex 31a47c5 l.12258–12259; proof l.12302–12309: "covariance of the
kernel families gives `Γ_k(g̃ s'', g̃ B) g̃ = g̃ Γ_k(s'', B)`") at the data of the step: FBM1's
level-zero covariance `Γ_0` (eq:local-level-zero-families, l.7764) at the link field `e^{iqA}` and
the phases `e^{iqτ₁A}` of the same connection (`τ₁ = nestedPhaseMap … L 1 torusLift`, the phases of
`P_L`), the `L`-blocks of the level-zero torus `(ℤ/L^0 L N')³` and the cube symmetries
`g = blockSymm s r b` (`L ∣ s`, `s / L` odd, odd `L`), and at the antiperiodic fermion connection
`B + A_χ` (QED3.tex 31a47c5 l.948–949).

* `AffineSignedPerm.expPhaseC_nestedPhaseMap_pullback_blockSymm_of_dvd`: FBM1's phases under the
  block symmetries on every torus whose side is a multiple of `L^k` (the carrier's
  `expPhaseC_nestedPhaseMap_pullback_blockSymm` is the case of the torus `L^k N'`).
* `AffineSignedPerm.blockSymm_eq_of_dvd`: a symmetry of the cubes of side `s` is a symmetry of the
  `L`-blocks (`blockSymm_mul_eq`).
* `expPhaseC_levelZeroPhase_pullback_blockSymm`: the phases `e^{iqτ₁ φ_g* A}` are those of `A` at
  the chamber lift of `g`.
* `submatrix_levelZeroCovariance_step_blockSymm`,
  `submatrix_levelZeroDiagonal_mul_levelZeroCovariance_step_blockSymm`: `Γ_0` and the rows of
  `H_0 Γ_0` at the step data: read at the chamber lifts of `g`, they are those at `φ_g* A` with
  the parameters relabelled, between `1 ⊗ S` and `1 ⊗ S'`.
* `submatrix_levelZeroDiagonal_mul_levelZeroCovariance_connectionAct`: the same at the connection
  `g B` (RN1's `connectionAct`, `pullback_connectionAct`): the moved rows are the rows at `B`.
* `expPhaseC_levelZeroPhase_add_pullback_seam`, `latticeSymmetrySign_blockSymm_eq_of_levelZero`,
  `levelZeroCovariance_add_pullback_seam`: the `±1` twist at the antiperiodic character:
  `Γ_0(A + φ_g* A_χ) = diag(ε_g) Γ_0(A + A_χ) diag(ε_g)` (the link fields differ by the real gauge
  `ε_g`, `expLinkC_add_pullback_seam`; the phases see neither seam; `ε_g` is constant on the
  `L`-blocks; `levelZeroCovariance_mul_gaugeLinkField`).
* `submatrix_levelZeroDiagonal_mul_levelZeroCovariance_connectionAct_add_seam`: the rows of
  `H_0 Γ_0` at the moved seam-shifted connection `g B + A_χ`, read at the chamber lifts of `g`,
  are `diag(ε_g) (1 ⊗ S) (H_0 Γ_0)(t ∘ g_K; B + A_χ) (1 ⊗ S') diag(ε_g)`.
* `exists_levelZeroCovarianceSeamData`: witness of the hypothesis set (`L = 5`, `M = 25`,
  `K' = 13`, the rotation by `π` about the first axis with its spin lift `γ₁`, the antiperiodic
  character `α_χ = π / q`, a nonzero translation).

Homes for a later move: the two `AffineSignedPerm` lemmas of the first section belong in
`ChamberDirac/LatticeCovariance` (after `expPhaseC_nestedPhaseMap_pullback_blockSymm`) and
`LatticeGauge/BlockSymmetry` (after `blockSymm_mul_eq`).

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), prop:rgnl-symmetries.
* [FBM1] *Fermion block analysis*, eq:local-level-zero-families (QED3.tex l.7757–7767).
* [RN1] *Relevant extraction and contraction of local interactions*, §2.1–2.2.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell CubicalCochain
  Parametrix ChamberDirac AffineSignedPerm EuclideanSpace
open scoped Kronecker

namespace AffineSignedPerm

section PhasePullback

variable {n : ℕ}

open ZMod

/-- **FBM1's averaging phases under the block symmetries, on every torus of side a multiple of
`L^k`**: for odd `L`, `L^k ∣ N` and `g = blockSymm (L^k) r a` on `(ℤ/N)^{n+1}`, the phases
`e^{i q τ_k φ_g* A}` are those of `A` at the chamber lift of `g`
(`nestedPhaseMap_pullback_blockSymm`; the carrier's `expPhaseC_nestedPhaseMap_pullback_blockSymm`
is the torus `L^k N'`). -/
theorem expPhaseC_nestedPhaseMap_pullback_blockSymm_of_dvd {L k Nt : ℕ} [NeZero Nt] (hL : Odd L)
    (hdvd : L ^ k ∣ Nt) (q : ℝ) (r : SignedPerm (Fin (n + 1))) (a : Fin (n + 1) → ℤ)
    (A : CubicalCell (Fin (n + 1) → ZMod Nt) (Fin (n + 1)) 1 → ℂ) :
    expPhaseC q (nestedPhaseMap (torusCast Nt) L k torusLift)
        (pullback ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single Nt)).toFun
          ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single Nt)).dirs
          ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single Nt)).sign
          (fun μ ↦ torusCast Nt (Pi.single μ 1)) 1 A) =
      expPhaseC q (nestedPhaseMap (torusCast Nt) L k torusLift) A ∘
        chamberEquiv (MulAction.toPerm (blockSymm (L ^ k) r a)) r := by
  funext v
  ext
  rw [coe_expPhaseC, Function.comp_apply, coe_expPhaseC, nestedPhaseMap_pullback_blockSymm hL hdvd]
  rfl

/-- **A symmetry of the cubes of side `s` is a symmetry of the `L`-blocks** (odd `L`, `L ∣ s`,
`s / L` odd; `blockSymm_mul_eq`): `blockSymm s r a = blockSymm L r ((s / L) a + c - r c)`,
`c = ⌊(s / L) / 2⌋`. -/
theorem blockSymm_eq_of_dvd {ι : Type*} {L sc : ℕ} (hL : Odd L) (hdvd : L ∣ sc)
    (hodd : Odd (sc / L)) (r : SignedPerm ι) (a : ι → ℤ) :
    blockSymm sc r a = blockSymm L r (((sc / L : ℕ) : ℤ) • a +
      (fun _ ↦ ((sc / L / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((sc / L / 2 : ℕ) : ℤ))) := by
  conv_lhs => rw [← Nat.div_mul_cancel hdvd]
  exact blockSymm_mul_eq hL hodd r a

end PhasePullback

end AffineSignedPerm

namespace AbelianGauge

open Extraction OddCover ZMod

section StepData

variable {n : ℕ} {L N' K sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s]

/-- **The phases of `P_L` under a symmetry of the cubes, at the step data** (the level-zero torus
`(ℤ/L^0 L N')^{n+1}`, `τ₁ = nestedPhaseMap … L 1 torusLift`; odd `L`, `L ∣ s`, `s / L` odd):
`e^{i q τ₁ φ_g* A} = e^{i q τ₁ A} ∘ Φ` for `g = blockSymm s r b` and its chamber lift `Φ`
(`blockSymm_eq_of_dvd`, `expPhaseC_nestedPhaseMap_pullback_blockSymm_of_dvd`). -/
theorem expPhaseC_levelZeroPhase_pullback_blockSymm (hL : Odd L) (hdvd : L ∣ sc)
    (hodd : Odd (sc / L)) (q : ℝ) (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
        (pullback ((blockSymm sc r b).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).toFun
          ((blockSymm sc r b).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).dirs
          ((blockSymm sc r b).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).sign
          (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 A) =
      expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) A ∘
        chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r := by
  have hg : blockSymm sc r b = blockSymm (L ^ 1) r (((sc / L : ℕ) : ℤ) • b +
      (fun _ ↦ ((sc / L / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((sc / L / 2 : ℕ) : ℤ))) := by
    rw [pow_one]
    exact blockSymm_eq_of_dvd hL hdvd hodd r b
  rw [hg]
  exact expPhaseC_nestedPhaseMap_pullback_blockSymm_of_dvd hL ⟨N', by ring⟩ q r _ A

/-- **FBM1's level-zero covariance under a symmetry of the cubes, at the step data** (the kernel
half of eq:rgnl-lattice-symmetry at `k = 0`, QED3.tex 31a47c5 l.12302–12309): at the link field
`e^{iqA}` and the phases `e^{iqτ₁A}` of the same connection, the `L`-blocks of the level-zero
torus, odd `L`, cubes of side `s` with `L ∣ s`, `s / L` odd, `s K = L^0 L N'` and FBM1's window
`3 s + L ≤ L^0 L N'`, any spin intertwiner `S S' = 1` of the hopping blocks (no condition on `Γ`)
and any relabelling `σ` of the parameters moving with the cubes: read at the chamber lifts of
`g = blockSymm s r b`, `Γ_0(t; A)` is `(1 ⊗ S) Γ_0(t ∘ σ; φ_g* A) (1 ⊗ S')`
(`submatrix_levelZeroCovariance_blockSymm_smul`, `expPhaseC_levelZeroPhase_pullback_blockSymm`). -/
theorem submatrix_levelZeroCovariance_step_blockSymm (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * N')) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ}
    {ρ : ℝ} (M q : ℝ) (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ}
    (hS : S * S' = 1) (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ) {κ' : Type*}
    [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ : κ' ≃ κ')
    (hX : ∀ c, X' (blockSymm 1 r b • c) = (X' c).image σ) (t : κ' → ℂ) :
    (levelZeroCovariance γ w ρ (torusCast _)
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc (expLinkC q A)
        (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) A) X'
          t).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        levelZeroCovariance γ w ρ (torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc
          (expLinkC q (pullback ((blockSymm sc r b).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).toFun
            ((blockSymm sc r b).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).dirs
            ((blockSymm sc r b).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).sign
            (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 A))
          (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
            (pullback ((blockSymm sc r b).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).toFun
              ((blockSymm sc r b).toLatticeIsometry
                  (torusCast_single (L ^ 0 * (L * N')))).dirs
              ((blockSymm sc r b).toLatticeIsometry
                  (torusCast_single (L ^ 0 * (L * N')))).sign
              (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 A)) X' (t ∘ σ) *
        ((1 : Matrix ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ
          S') := by
  rw [expPhaseC_levelZeroPhase_pullback_blockSymm hL hdvd hodd q r b A]
  exact submatrix_levelZeroCovariance_blockSymm_smul isTorusBlocks_levelZero hNK hL hdvd hodd
    ((chartWidth_three_mul_div_two hdvd hodd).trans_le (le_trans (Nat.le_add_right _ _) hN3)) M q
    r b hS hB Γ bL A _ X' σ hX t

/-- **The rows of `H_0 Γ_0` under a symmetry of the cubes, at the step data** (the unevaluated rows
of `W_0^#`, QED3.tex 31a47c5 l.11370–11393 at `k = 0`; the kernel half of eq:rgnl-lattice-symmetry,
l.12302–12309): in the setting of `submatrix_levelZeroCovariance_step_blockSymm` at FBM1's cube
neighbours, `H_0(t) Γ_0(t; A)` read at the chamber lifts of `g = blockSymm s r b` is
`(1 ⊗ S) H_0(t ∘ g_K) Γ_0(t ∘ g_K; φ_g* A) (1 ⊗ S')`, `g_K = blockSymm 1 r b` on the cubes. -/
theorem submatrix_levelZeroDiagonal_mul_levelZeroCovariance_step_blockSymm (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * N')) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ}
    {ρ : ℝ} (M q : ℝ) (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ}
    (hS : S * S' = 1) (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ)
    (t : (Fin (n + 1) → ZMod K) → ℂ) :
    (levelZeroDiagonal (s := s) sc K L t *
        levelZeroCovariance γ w ρ (torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc (expLinkC q A)
          (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) A)
          cubeNeighbours t).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        (levelZeroDiagonal (s := s) sc K L (t ∘ MulAction.toPerm (blockSymm 1 r b)) *
          levelZeroCovariance γ w ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc
            (expLinkC q (pullback ((blockSymm sc r b).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).toFun
              ((blockSymm sc r b).toLatticeIsometry
                  (torusCast_single (L ^ 0 * (L * N')))).dirs
              ((blockSymm sc r b).toLatticeIsometry
                  (torusCast_single (L ^ 0 * (L * N')))).sign
              (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 A))
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
              (pullback ((blockSymm sc r b).toLatticeIsometry
                  (torusCast_single (L ^ 0 * (L * N')))).toFun
                ((blockSymm sc r b).toLatticeIsometry
                    (torusCast_single (L ^ 0 * (L * N')))).dirs
                ((blockSymm sc r b).toLatticeIsometry
                    (torusCast_single (L ^ 0 * (L * N')))).sign
                (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 A)) cubeNeighbours
            (t ∘ MulAction.toPerm (blockSymm 1 r b))) *
        ((1 : Matrix ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ
          S') := by
  rw [expPhaseC_levelZeroPhase_pullback_blockSymm hL hdvd hodd q r b A]
  exact submatrix_levelZeroDiagonal_mul_levelZeroCovariance_blockSymm_smul isTorusBlocks_levelZero
    hNK hL hdvd hodd
    ((chartWidth_three_mul_div_two hdvd hodd).trans_le (le_trans (Nat.le_add_right _ _) hN3)) M q
    r b hS hB Γ bL L A _ t

/-- **FBM1's phases of `P_L` see neither the seam nor its pullback, at the step data** (odd `L`,
`L ∣ s`, `s / L` odd, `g = blockSymm s r b`): `e^{i q τ₁ (A + φ_g* A_χ)} = e^{i q τ₁ (A + A_χ)}`
(the `L`-blocks do not straddle the seam, `nestedPhaseMap_seam_eq_zero`; `g` permutes them,
`nestedPhaseMap_pullback_blockSymm`). -/
theorem expPhaseC_levelZeroPhase_add_pullback_seam (hL : Odd L) (hdvd : L ∣ sc)
    (hodd : Odd (sc / L)) (q : ℝ) (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ)
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
        (A + pullback ((blockSymm sc r b).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).toFun
          ((blockSymm sc r b).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).dirs
          ((blockSymm sc r b).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).sign
          (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
          (fun c ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) α c : ℝ) : ℂ))) =
      expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
        (A + fun c ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) α c : ℝ) : ℂ)) := by
  have hdvd1 : L ^ 1 ∣ L ^ 0 * (L * N') := ⟨N', by ring⟩
  have h0 : nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift
      (fun c ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) α c : ℝ) : ℂ)) = 0 :=
    nestedPhaseMap_seam_eq_zero hL.pos hdvd1 α
  have hg : blockSymm sc r b = blockSymm (L ^ 1) r (((sc / L : ℕ) : ℤ) • b +
      (fun _ ↦ ((sc / L / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((sc / L / 2 : ℕ) : ℤ))) := by
    rw [pow_one]
    exact blockSymm_eq_of_dvd hL hdvd hodd r b
  have h1 : nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift
      (pullback ((blockSymm sc r b).toLatticeIsometry
          (torusCast_single (L ^ 0 * (L * N')))).toFun
        ((blockSymm sc r b).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).dirs
        ((blockSymm sc r b).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).sign
        (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
        (fun c ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) α c : ℝ) : ℂ))) = 0 := by
    funext v
    rw [hg, nestedPhaseMap_pullback_blockSymm hL hdvd1, h0]
    rfl
  funext v
  refine Units.ext ?_
  simp only [coe_expPhaseC, map_add, Pi.add_apply, h0, h1, Pi.zero_apply, add_zero]

/-- **The antiperiodic signs of an `L`-block symmetry are constant on FBM1's level-zero blocks**
(odd `L`; `latticeFermionSign_mul_eq_latticeCoarse`, `latticeCoarse_blockSymm_smul`,
`blockIndex_torusLift_eq_of_levelZero`): sites in one `L`-block of `(ℤ/L^0 L N')^ι` have the same
sign `ε_g`, `g = blockSymm L r a`. -/
theorem latticeSymmetrySign_blockSymm_eq_of_levelZero {ι : Type*} [Fintype ι] (hL : Odd L)
    (r : SignedPerm ι) (a : ι → ℤ) {x x' : ι → ZMod (L ^ 0 * (L * N'))}
    (h : torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) =
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x')) :
    latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm L r a) x =
      latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm L r a) x' := by
  have hN : L ^ 0 * (L * N') = L * N' := by rw [pow_zero, one_mul]
  have key : ∀ y : ι → ZMod (L ^ 0 * (L * N')),
      latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm L r a) y =
        latticeFermionSign N' (blockSymm 1 r a • blockIndex L (torusLift y)) := fun y ↦ by
    have e1 : latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm L r a) y =
        latticeFermionSign (L * N') (blockSymm L r a • torusLift y) :=
      congrArg (fun m : ℕ ↦ latticeFermionSign m (blockSymm L r a • torusLift y)) hN
    rw [e1, latticeFermionSign_mul_eq_latticeCoarse, latticeCoarse_blockSymm_smul hL]
    rfl
  rw [key, key, blockIndex_torusLift_eq_of_levelZero h]

/-- **FBM1's level-zero covariance at the pulled-back seam, at the step data** (the `±1` twist of
the antiperiodic fermions, `e^{i q α {ν}} = -1`, QED3.tex 31a47c5 l.948–949; the level-zero form of
`weakenedCovariance_chamber_add_pullback_seam`): for odd `L`, `L ∣ s`, `s / L` odd, FBM1's window
`3 s + L ≤ L^0 L N'` and `g = blockSymm s r b`,
`Γ_0(t; A + φ_g* A_χ) = diag(ε_g) Γ_0(t; A + A_χ) diag(ε_g)`, `ε_g` the antiperiodic signs of `g`.
The link fields differ by the real gauge `ε_g` (`expLinkC_add_pullback_seam`), the phases agree
(`expPhaseC_levelZeroPhase_add_pullback_seam`) and differ from the gauged phases by `ε_g`, constant
on the `L`-blocks (`latticeSymmetrySign_blockSymm_eq_of_levelZero`,
`levelZeroCovariance_mul_of_block_eq`); `levelZeroCovariance_mul_gaugeLinkField`. -/
theorem levelZeroCovariance_add_pullback_seam (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) (hL : Odd L) (hdvd : L ∣ sc)
    (hodd : Odd (sc / L)) (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) (q : ℝ)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ)
    {αχ : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ) {κ' : Type*}
    [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (t : κ' → ℂ) :
    levelZeroCovariance γ w ρ (torusCast _)
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc
        (expLinkC q (A + pullback ((blockSymm sc r b).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).toFun
          ((blockSymm sc r b).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).dirs
          ((blockSymm sc r b).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).sign
          (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
          (fun c ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ c : ℝ) : ℂ))))
        (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
          (A + pullback ((blockSymm sc r b).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).toFun
            ((blockSymm sc r b).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).dirs
            ((blockSymm sc r b).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).sign
            (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
            (fun c ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ c : ℝ) : ℂ)))) X' t =
      diagonal (fun a : ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) × s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) *
        levelZeroCovariance γ w ρ (torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc
          (expLinkC q (A + fun c ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ c : ℝ) :
            ℂ)))
          (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
            (A + fun c ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ c : ℝ) :
              ℂ))) X' t *
        diagonal (fun a : ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) × s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) := by
  have hψ : expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
      (A + pullback ((blockSymm sc r b).toLatticeIsometry
          (torusCast_single (L ^ 0 * (L * N')))).toFun
        ((blockSymm sc r b).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).dirs
        ((blockSymm sc r b).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).sign
        (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
        (fun c ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ c : ℝ) : ℂ))) = fun v ↦
      expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
          (A + fun c ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ c : ℝ) : ℂ)) v *
        Circle.toUnits (latticeSymmetryGauge (L ^ 0 * (L * N')) (blockSymm sc r b) v.1) *
        (Circle.toUnits (latticeSymmetryGauge (L ^ 0 * (L * N')) (blockSymm sc r b) v.1))⁻¹ := by
    rw [expPhaseC_levelZeroPhase_add_pullback_seam hL hdvd hodd]
    funext v
    rw [mul_inv_cancel_right]
  have hc : ∀ x x' : Fin (n + 1) → ZMod (L ^ 0 * (L * N')),
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) =
        torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x') →
      (Circle.toUnits (latticeSymmetryGauge (L ^ 0 * (L * N')) (blockSymm sc r b) x))⁻¹ =
        (Circle.toUnits (latticeSymmetryGauge (L ^ 0 * (L * N')) (blockSymm sc r b) x'))⁻¹ :=
    fun x x' hx ↦ by
      have e : latticeSymmetryGauge (L ^ 0 * (L * N')) (blockSymm sc r b) x =
          latticeSymmetryGauge (L ^ 0 * (L * N')) (blockSymm sc r b) x' := Circle.coe_injective (by
        rw [coe_latticeSymmetryGauge, coe_latticeSymmetryGauge,
          blockSymm_eq_of_dvd hL hdvd hodd r b]
        exact latticeSymmetrySign_blockSymm_eq_of_levelZero hL r _ hx)
      rw [e]
  have hD : (gaugeDiag (n := n) (s := s)
      (latticeSymmetryGauge (L ^ 0 * (L * N')) (blockSymm sc r b)))ᴴ =
      diagonal (fun a : ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) × s ↦
        latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) := by
    rw [diagonal_conjTranspose]
    congr 1
    funext a
    rw [Pi.star_apply, RCLike.star_def, ← Circle.coe_inv_eq_conj, inv_latticeSymmetryGauge,
      coe_latticeSymmetryGauge]
  rw [expLinkC_add_pullback_seam _ hχ, hψ, levelZeroCovariance_mul_of_block_eq γ w ρ (torusCast _) _
    L M Γ bL sc _ _ _ isTorusBlocks_levelZero
    ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3) hc X' t,
    levelZeroCovariance_mul_gaugeLinkField, hD]
  rfl

/-- **The rows of `H_0 Γ_0` at the moved connection `g B`, at the step data** (the kernel half of
eq:rgnl-lattice-symmetry at `k = 0`, QED3.tex 31a47c5 l.12302–12309, with RN1's action
`(g B)(l) = ± B(g⁻¹ l)` on the bond fields): in the setting of
`submatrix_levelZeroDiagonal_mul_levelZeroCovariance_step_blockSymm`, `H_0(t) Γ_0(t; g B)` read at
the chamber lifts `g̃` of `g = blockSymm s r b` is `(1 ⊗ S) H_0(t ∘ g_K) Γ_0(t ∘ g_K; B) (1 ⊗ S')`
(the pullback undoes the action, `pullback_connectionAct`). -/
theorem submatrix_levelZeroDiagonal_mul_levelZeroCovariance_connectionAct (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * N')) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (M q : ℝ) (r : SignedPerm (Fin 3)) (b : Fin 3 → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ) (Bl : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
    (t : (Fin 3 → ZMod K) → ℂ) :
    (levelZeroDiagonal (s := s) sc K L t *
        levelZeroCovariance γ w ρ (torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc
          (expLinkC q fun c ↦ connectionAct (blockSymm sc r b) Bl
            (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) fun c ↦
            connectionAct (blockSymm sc r b) Bl (LatticeLink.equivCubicalCell.symm c))
          cubeNeighbours t).submatrix
        ((chamberSiteAct (blockSymm sc r b)).prodCongr (Equiv.refl s))
        ((chamberSiteAct (blockSymm sc r b)).prodCongr (Equiv.refl s)) =
      ((1 : Matrix (ChamberSite (L ^ 0 * (L * N'))) (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ S) *
        (levelZeroDiagonal (s := s) sc K L (t ∘ MulAction.toPerm (blockSymm 1 r b)) *
          levelZeroCovariance γ w ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc
            (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) fun c ↦
              Bl (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours
            (t ∘ MulAction.toPerm (blockSymm 1 r b))) *
        ((1 : Matrix (ChamberSite (L ^ 0 * (L * N'))) (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ
          S') := by
  rw [chamberSiteAct_blockSymm_eq_chamberEquiv,
    submatrix_levelZeroDiagonal_mul_levelZeroCovariance_step_blockSymm hL hNK hdvd hodd hN3 M q r b
      hS hB Γ bL _ t, pullback_connectionAct]

/-- **The rows of `H_0 Γ_0` at the moved seam-shifted connection, at the step data** (the kernel
half of eq:rgnl-lattice-symmetry at `k = 0`, QED3.tex 31a47c5 l.12302–12309, at the antiperiodic
fermion connection `B + A_χ`, `e^{i q α {ν}} = -1`, l.948–949; the level-zero form of
`weakenedCovariance_chamber_pullback_blockSymm_add_seam`): for odd `L`, cubes of side `s` with
`L ∣ s`, `s / L` odd, `s K = L^0 L N'`, FBM1's window `3 s + L ≤ L^0 L N'`, a spin intertwiner
`S S' = 1` of the hopping blocks (no condition on `Γ`), `g = blockSymm s r b`, its chamber lift
`g̃`, `g_K = blockSymm 1 r b` on the cubes and the antiperiodic signs `ε_g`:
`(H_0 Γ_0)(t; g B + A_χ)(g̃ ·, g̃ ·) =
diag(ε_g) (1 ⊗ S) (H_0 Γ_0)(t ∘ g_K; B + A_χ) (1 ⊗ S') diag(ε_g)`
(`submatrix_levelZeroDiagonal_mul_levelZeroCovariance_step_blockSymm` at `A = g B + A_χ`,
`pullback_connectionAct`, `levelZeroCovariance_add_pullback_seam`). -/
theorem submatrix_levelZeroDiagonal_mul_levelZeroCovariance_connectionAct_add_seam (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * N')) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (M q : ℝ) (r : SignedPerm (Fin 3)) (b : Fin 3 → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (Bl : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
    (t : (Fin 3 → ZMod K) → ℂ) :
    (levelZeroDiagonal (s := s) sc K L t *
        levelZeroCovariance γ w ρ (torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc
          (expLinkC q fun c ↦ (connectionAct (blockSymm sc r b) Bl + fun l ↦
            ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) :
              LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
            (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) fun c ↦
            (connectionAct (blockSymm sc r b) Bl + fun l ↦
              ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
                (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) :
                LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
              (LatticeLink.equivCubicalCell.symm c))
          cubeNeighbours t).submatrix
        ((chamberSiteAct (blockSymm sc r b)).prodCongr (Equiv.refl s))
        ((chamberSiteAct (blockSymm sc r b)).prodCongr (Equiv.refl s)) =
      diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) *
        (((1 : Matrix (ChamberSite (L ^ 0 * (L * N'))) (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ S) *
          (levelZeroDiagonal (s := s) sc K L (t ∘ MulAction.toPerm (blockSymm 1 r b)) *
            levelZeroCovariance γ w ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc
              (expLinkC q fun c ↦ (Bl + fun l ↦
                ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
                  (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) :
                  LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
                (LatticeLink.equivCubicalCell.symm c))
              (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) fun c ↦
                (Bl + fun l ↦
                  ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
                    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) :
                    LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
                  (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours
              (t ∘ MulAction.toPerm (blockSymm 1 r b))) *
          ((1 : Matrix (ChamberSite (L ^ 0 * (L * N'))) (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ
            S')) *
        diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) := by
  have hA : ∀ C : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ,
      (fun c ↦ (C + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) :
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
        (LatticeLink.equivCubicalCell.symm c)) =
      (fun c ↦ C (LatticeLink.equivCubicalCell.symm c)) +
        fun c ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ c : ℝ) : ℂ) := fun C ↦ by
    funext c
    simp only [Pi.add_apply, Equiv.apply_symm_apply]
  have hH : ∀ (t' : (Fin 3 → ZMod K) → ℂ)
      (X : Matrix (ChamberSite (L ^ 0 * (L * N')) × s) (ChamberSite (L ^ 0 * (L * N')) × s) ℂ),
      levelZeroDiagonal (s := s) sc K L t' *
        (diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) * X *
          diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
            latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1)) =
      diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) *
        (levelZeroDiagonal (s := s) sc K L t' * X) *
        diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) := fun t' X ↦ by
    have hc : levelZeroDiagonal (s := s) sc K L t' *
        diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) =
        diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) *
          levelZeroDiagonal (s := s) sc K L t' := by
      rw [levelZeroDiagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun a ↦ mul_comm _ _)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc (diagonal _)]
  have hK : ∀ V : Matrix s s ℂ,
      diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) *
        ((1 : Matrix (ChamberSite (L ^ 0 * (L * N'))) (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ V) =
      ((1 : Matrix (ChamberSite (L ^ 0 * (L * N'))) (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ V) *
        diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) := fun V ↦
    diagonal_mul_kronecker_one
      (fun v : ChamberSite (L ^ 0 * (L * N')) ↦
        latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) v.1) V
  rw [hA, hA, chamberSiteAct_blockSymm_eq_chamberEquiv,
    submatrix_levelZeroDiagonal_mul_levelZeroCovariance_step_blockSymm hL hNK hdvd hodd hN3 M q r b
      hS hB Γ bL _ t, map_add, pullback_connectionAct,
    levelZeroCovariance_add_pullback_seam γ w ρ M Γ bL hL hdvd hodd hN3 q r b hχ, hH]
  simp only [Matrix.mul_assoc]
  rw [hK S', ← Matrix.mul_assoc ((1 : Matrix (ChamberSite (L ^ 0 * (L * N')))
    (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ S) (diagonal _), ← hK S]
  simp only [Matrix.mul_assoc]

end StepData

section Witness

/-- **Witness of the hypothesis set of the step-data lattice lemmas** (together, with a nonzero
charge): at the source's level-zero data `L = 5`, `M = 25`, `K' = 13` (cubes of side `s = 25`,
`K = 5 · 13`, the torus `5^0 · 5 · (25 · 13)`): `s K = 5^0 · 5 · 25 · 13`, `5 ∣ 25`, `25 / 5` odd,
FBM1's window `3 · 25 + 5 ≤ 5^0 · 5 · 25 · 13`; the rotation by `π` about the first axis,
`r = (1, -1, -1)`, `r.right = 1`, `r ≠ 1`, with its spin lift `S = S' = γ₁` (`S S' = 1`, the
hopping intertwiner at every weight and `ρ`); the antiperiodic character `α_χ = π / q`
(QED3.tex 31a47c5 l.948–949); and the nonzero translation `b = e₁`, for which `g = blockSymm 25 r b`
is not the identity. -/
theorem exists_levelZeroCovarianceSeamData {q : ℝ} (hq : q ≠ 0) :
    ∃ r : SignedPerm (Fin 3), r.right = 1 ∧ r ≠ 1 ∧ chamberGamma 0 * chamberGamma 0 = 1 ∧
      (∀ (w : Fin 4 → ℝ) (ρ : ℝ) (r' : SignedPerm (Fin 3)) (i : Fin 4),
        bondHopping chamberGamma w ρ (r * r') i =
          chamberGamma 0 * bondHopping chamberGamma w ρ r' i * chamberGamma 0) ∧
      Odd 5 ∧ 25 * (5 * 13) = 5 ^ 0 * (5 * (25 * 13)) ∧ 5 ∣ 25 ∧ Odd (25 / 5) ∧
      3 * 25 + 5 ≤ 5 ^ 0 * (5 * (25 * 13)) ∧
      (∃ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
        ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1) ∧
      ∃ b : Fin 3 → ℤ, b ≠ 0 ∧ blockSymm 25 r b ≠ 1 := by
  obtain ⟨r, hr, hr1, hS, hB, -⟩ := exists_levelZeroCovarianceLatticeData
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  refine ⟨r, hr, hr1, hS, hB, ⟨2, by norm_num⟩, by norm_num, ⟨5, by norm_num⟩, ⟨2, by norm_num⟩,
    by norm_num, ⟨fun _ ↦ Real.pi / q, fun ν ↦ ?_⟩, Pi.single 0 1, fun h ↦ ?_, fun h ↦ hr1 ?_⟩
  · have h : Complex.I * (q : ℂ) * ((Real.pi / q : ℝ) : ℂ) = Real.pi * Complex.I := by
      push_cast
      field_simp
    rw [h, Complex.exp_pi_mul_I]
  · have := congrFun h 0
    simp at this
  · have := congrArg SemidirectProduct.right h
    rwa [blockSymm_right, SemidirectProduct.one_right] at this

end Witness

end AbelianGauge
