/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PieceLift

/-!
# The local multiplier trees of the physical fifth system

`YM3/YM3_main.tex` @5d883a6 (YM3), the proof of prop:local-multiplier-trees (L30975–31277) and the
tree terms of prop:decoupled-local-propagators (L32505–32516), at the YM3 objects: the chain
factors `E_ϖ = pieceChainFactor` of the pieces of `Ω`, the cells `X(κ) = pieceCell`,
`X^{(2)}(κ) = pieceCell₂`, the decorated labels and tree walks of `Parametrix.DecoratedLabel`.

* `IsPieceLabel Ω t Ξ`: every chain entry of `Ξ` is a piece of `Ω` (the sums of the source run over
  chains of pieces); witness `isPieceLabel_singleLabel`;
* `chainMultiplier ϖ`: the multiplier term `𝗃_ϖ` (L30977–30989): with every factor at multiplier
  zero and `H_ϖ = [E_ϖ]_{A,8}`, the unique row field with
  `ξ_c³ ⟨e, 𝗃_ϖ(c)⟩ = ξ³ ∑_b ⟨H_ϖ e_c (b), 𝐉(b)⟩`, the sum over the bonds with base point in
  `κ₀^{[2/3]}` — the weighted bilinear transpose `pairingTranspose` of `H_ϖ` at that part of `𝐉`;
* `zeroLengthMultiplier`: `𝗃⁰ = ∑_{|ϖ| = 0} 𝗃_ϖ` (L30818; locally L31012–31018);
* `decoratedFactor Ξ`: `𝔼_Ξ = E_{ϖ⁰} ι 𝕎[𝗃_{ϖ'₁}] E_{ϖ¹} ⋯ ι 𝕎[𝗃_{ϖ'ₙ}] E_{ϖⁿ}` (L31160–31171),
  the trunk factors at `𝗃⁰`, the vertices of the physical fifth system;
* the tree terms (L32508–32513), the native `tsum` over the labels of pieces with `ω(Ξ) = ω`
  (`DecoratedLabel.treeSum`), as continuous linear maps of the finite-dimensional field spaces:
  `physicalLiftTerm ω` (`H_{pr,ω}`, the `A,8` blocks of the ordinary walks at `𝗃 = 0`),
  `rowInverseTerm ω` (`S_{pr,ω}`, their `ω,8` blocks) and `physicalLiftOneTerm ω`
  (`H_{1,pr,ω}`, the `A,8` blocks of the decorated factors).

Reading (labelled): an ordinary walk `ϖ` (no vertex) is grouped by the tree walk of its label with
no vertices, its `X^{(2)}`-cells in order (L31169–31172 at `n = 0`), so that the ordinary and the
decorated terms share one set of trees (L32603–32606: "On this common set of decorated labels").

Not here (Divergences row YM3-STEP-PROGRAMME [LOCAL-TREES]): absolute convergence of the sums,
eq:local-chain-factor, eq:local-multiplier-term, eq:multiplier-local-vertex, eq:physical-tree-bound,
the identifications `𝗃_* = ∑_ϖ 𝗃_ϖ = 𝖧ᵀ 𝐉`, `𝔼_* = ∑_Ξ 𝔼_Ξ` and the inverse block identities
`∑_ω H_{pr,ω} = H_{pr}` etc. (L32513–32516).
-/

@[expose] public section

open Finset Parametrix

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K 𝔐 : ℕ} [NeZero L] [NeZero N]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **A label of pieces**: every chain entry of the decorated label `Ξ` is a piece of `Ω`
(`κ ∈ 𝒫 = ⋃_{n ≤ t} 𝒫_n`). -/
def IsPieceLabel (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t : ℕ)
    (Ξ : DecoratedLabel (CubeLabel ι L N K 𝔐)) : Prop :=
  (∀ l i, ((Ξ.trunk l).2 i).IsPiece Ω t) ∧ ∀ l i, ((Ξ.branch l).2 i).IsPiece Ω t

/-- The label `(κ)`: one trunk chain of length zero and no vertex. -/
def singleLabel (κ : CubeLabel ι L N K 𝔐) : DecoratedLabel (CubeLabel ι L N K 𝔐) :=
  ⟨0, fun _ ↦ ⟨0, fun _ ↦ κ⟩, fun l ↦ l.elim0⟩

omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **Witness of `IsPieceLabel`**: the label of one piece. -/
theorem isPieceLabel_singleLabel {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {t : ℕ}
    {κ : CubeLabel ι L N K 𝔐} (h : κ.IsPiece Ω t) : IsPieceLabel Ω t (singleLabel κ) :=
  ⟨fun _ _ ↦ h, fun l ↦ l.elim0⟩

variable (χ : ℝ → ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t 𝔐d : ℕ)
  (P : Pair ι n (BareSite ι L N K))

open Classical in
/-- **The multiplier term** `𝗃_ϖ` of a chain `ϖ = (κ₀, …, κ_m)` (YM3 L30977–30989): with every
factor at multiplier zero and `H_ϖ = [E_ϖ]_{A,8}`, `ξ_c³ ⟨e, 𝗃_ϖ(c)⟩ = ξ³ ∑_b ⟨H_ϖ e_c (b), 𝐉(b)⟩`
over the bonds with base point in `κ₀^{[2/3]}`; "The nondegenerate bilinear form determines a
unique element": the weighted transpose of `H_ϖ` (row weight `ξ_c³`, bond weight `ξ³`) at the
current restricted to those bonds. -/
noncomputable def chainMultiplier (ϖ : (m : ℕ) × (Fin (m + 1) → CubeLabel ι L N K 𝔐)) :
    RowIndex (reducedRows L N K Ω) → tracelessSubmodule n :=
  pairingTranspose (backgroundSystem L N K Ω P).rowWeight (backgroundSystem L N K Ω P).bondWeight
    (LinearMap.fst ℂ _ _ ∘ₗ pieceChainFactor χ Ω t 𝔐d P 0 ϖ ∘ₗ
      BackgroundSystem.rowSource n _ _ _ _)
    (weightMul n (fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦
        if (ϖ.2 0).MemFracEnlarge 2 3 (bondBase2 L N K b.1) then 1 else 0)
      (backgroundSystem L N K Ω P).current)

variable (𝔐) in
/-- **The zero-length multiplier** `𝗃⁰ = ∑_{|ϖ| = 0} 𝗃_ϖ` (YM3 L30818): the sum over the pieces
`κ` of `𝗃_{(κ)}` (a `finsum`; the pieces of `Ω` are finitely many). -/
noncomputable def zeroLengthMultiplier : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n :=
  ∑ᶠ κ ∈ {κ : CubeLabel ι L N K 𝔐 | κ.IsPiece Ω t}, chainMultiplier χ Ω t 𝔐d P ⟨0, fun _ ↦ κ⟩

/-- **The decorated factor** `𝔼_Ξ = E_{ϖ⁰} ι 𝕎[𝗃_{ϖ'₁}] E_{ϖ¹} ⋯ ι 𝕎[𝗃_{ϖ'ₙ}] E_{ϖⁿ}` (YM3
L31160–31171): the trunk factors at the zero-length multiplier `𝗃⁰`, the vertices `ι 𝕎[𝗃']` of the
physical fifth system at the branch multipliers `𝗃_{ϖ'_l}`. -/
noncomputable def decoratedFactor (Ξ : DecoratedLabel (CubeLabel ι L N K 𝔐)) :
    Module.End ℂ (RegionFifthSpace n L N K Ω) :=
  Ξ.prod (pieceChainFactor χ Ω t 𝔐d P (zeroLengthMultiplier 𝔐 χ Ω t 𝔐d P)) fun ϖ' ↦
    (backgroundSystem L N K Ω P).forcingInjection ∘ₗ
      (backgroundSystem L N K Ω P).multiplierVertex (chainMultiplier χ Ω t 𝔐d P ϖ')

/-- **A label without vertices** has the factor of its trunk chain at `𝗃⁰`. -/
theorem decoratedFactor_of_vertices_eq_zero (Ξ : DecoratedLabel (CubeLabel ι L N K 𝔐))
    (h : Ξ.vertices = 0) :
    decoratedFactor χ Ω t 𝔐d P Ξ =
      pieceChainFactor χ Ω t 𝔐d P (zeroLengthMultiplier 𝔐 χ Ω t 𝔐d P) (Ξ.trunk 0) :=
  DecoratedLabel.prod_of_vertices_eq_zero _ _ Ξ h

open Classical in
/-- **The tree terms of `H_{pr}`** (YM3 L32508–32510: "The same factors at `𝗃 = 0` give the
ordinary walks. Sum their `A,8` … blocks to define `H_{pr,ω}`"): the `A,8` blocks of the chain
factors at multiplier zero of the labels of pieces without vertices with `ω(Ξ) = ω`. -/
noncomputable def physicalLiftTerm (ω : TreeWalk (Set (LevelBox ι L N K 𝔐))) :
    (RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) →L[ℂ]
      ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n :=
  DecoratedLabel.treeSum (pieceCell Ω t) (pieceCell₂ Ω t) (fun Ξ ↦
    if IsPieceLabel Ω t Ξ ∧ Ξ.vertices = 0 then LinearMap.toContinuousLinearMap
      (LinearMap.fst ℂ _ _ ∘ₗ pieceChainFactor χ Ω t 𝔐d P 0 (Ξ.trunk 0) ∘ₗ
        BackgroundSystem.rowSource n _ _ _ _) else 0) ω

open Classical in
/-- **The tree terms of `S_{pr}`** (YM3 L32508–32510: "Sum their … `ω,8` blocks to define
`S_{pr,ω}`"): the `ω,8` blocks of the chain factors at multiplier zero of the labels of pieces
without vertices with `ω(Ξ) = ω`. -/
noncomputable def rowInverseTerm (ω : TreeWalk (Set (LevelBox ι L N K 𝔐))) :
    (RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) →L[ℂ]
      RowIndex (reducedRows L N K Ω) → tracelessSubmodule n :=
  DecoratedLabel.treeSum (pieceCell Ω t) (pieceCell₂ Ω t) (fun Ξ ↦
    if IsPieceLabel Ω t Ξ ∧ Ξ.vertices = 0 then LinearMap.toContinuousLinearMap
      (BackgroundSystem.rowOutput n _ _ _ _ ∘ₗ pieceChainFactor χ Ω t 𝔐d P 0 (Ξ.trunk 0) ∘ₗ
        BackgroundSystem.rowSource n _ _ _ _) else 0) ω

open Classical in
/-- **The tree terms of `H_{1,pr}`** (YM3 L32510–32511: "sum the `A,8` blocks of the decorated
factors to define `H_{1,pr,ω}`"): the `A,8` blocks of `𝔼_Ξ` over the labels of pieces with
`ω(Ξ) = ω`. -/
noncomputable def physicalLiftOneTerm (ω : TreeWalk (Set (LevelBox ι L N K 𝔐))) :
    (RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) →L[ℂ]
      ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n :=
  DecoratedLabel.treeSum (pieceCell Ω t) (pieceCell₂ Ω t) (fun Ξ ↦
    if IsPieceLabel Ω t Ξ then LinearMap.toContinuousLinearMap
      (LinearMap.fst ℂ _ _ ∘ₗ decoratedFactor χ Ω t 𝔐d P Ξ ∘ₗ
        BackgroundSystem.rowSource n _ _ _ _) else 0) ω

end LatticeGauge.LargeField
