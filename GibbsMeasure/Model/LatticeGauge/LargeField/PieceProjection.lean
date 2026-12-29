/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PieceTrees
public import GibbsMeasure.Model.LatticeGauge.LargeField.SmallerSystems
public import GibbsMeasure.Model.LatticeGauge.LargeField.NonlinearResponse

/-!
# The doubled trees, the scalar walks and the decoupled propagators

`YM3/YM3_main.tex` @5d883a6 (YM3), the proof of prop:decoupled-local-propagators (L32517–32728)
and its statement (L32452–32485), at the YM3 objects. Every local factor is built as the regular
parametrix of `PieceLift` (`localParametrixTerm`, `localRemainder`, `Parametrix.walkProd`) from
the local system of the piece and the compressions of `SmallerSystems`:

* the doubled system (L32517–32605): `doubledChainFactor ϖ` (the chain factors of the local
  doubled systems `𝕂^d_κ`, the cutoffs acting on both copies), `doubledDecoratedFactor Ξ`
  (`𝔼^d_Ξ`, the same `𝗃⁰` and the same branch multipliers `𝗃_{ϖ'}` as for the fifth system, the
  diagonal vertex `𝕎^d[j](Ψ, Ψ') = (𝕎[j]Ψ, 𝕎[j]Ψ')`, L32549–32553) and
  `projectedPropagatorTerm ω = 𝔊_ω = ∑_{ω(Ξ) = ω} ([𝔼^{[5]}_Ξ]_{A,1} - [𝔼^d_Ξ]_{A,1'})`
  (eq:dec-direct-projected-tree);
* the scalar walks (L32621–32700): `scalarPairChainFactor` (`𝔼^{[2]}_ϖ`), `scalarChainFactor`
  (`𝔼^{[1]}_ϖ`), `scalarProjectionFactor ϖ ϖ' = P_{ϖ,ϖ'}` (eq:dec-projection-gluing,
  `F_ϖ = -[𝔼^{[2]}_ϖ]_{w,4}`, `Z_{ϖ'} = 𝔼^{[1]}_{ϖ'} Q'ᵀ`, the sum over the tops in
  `κ_m^{[1/12]}` with the weighted transpose of the physical pairings), `chainPairWalk` (the
  attached walk `(X^{(2)}(κ₀), …, X^{(2)}(κ_m), X^{(2)}(κ'_{m'-1}), …, X^{(2)}(κ'₀))`, L32672–32676)
  and `projectionTerm ω = P_{f,ω}`, the sum of the attached pairs;
* `treeParameterCubes w ω = 𝖯(ω)`: the cubes of `π[𝗐]` meeting the hull of `ω` (L32453–32459);
* `decoupledPropagators`: `(H_s, K_s, S_s, 𝔊_s, P_s) = (H_pr(s) 𝗆⁻¹, H_{1,pr}(s) 𝗆⁻¹,
  𝗆³ S_pr(s) 𝗆⁻¹, 𝔊(s), P_f(s))`, `O(s) = parameterSum 𝖯 O_ω 𝖸 s` (L32459–32485).

Readings (labelled): (a) the doubled system is two copies of the fourth system (prop:
projected-propagator: "use only the system `[4]`", L27207; its unknowns `Ψ' = (A'; v', w', σ';
p', q', r')`, L27338); (b) the smaller local systems are the compressions of the local fifth system
(their cutoffs and transfers the compressions of the diagonal ones); (c) the partition `π[𝗐]` is
at the level-`K` scale (the bare side `𝗐 L^K`, rs113's `ParameterCube`, "the level-`t` scale, so
that `ξ_t = 1`", L32357–32358, with `t = K`); (d) the multiplier of the doubled trunk factors is
the restriction of `𝗃⁰` (L32545–32547).

Not here (Divergences row YM3-STEP-PROGRAMME [LOCAL-TREES]): the convergence and bounds of
prop:decoupled-local-propagators, the elimination identities (`∑ 𝔊_ω = 𝔊`, `∑ P_{f,ω} = P_f`,
L32606–32612, L32720–32728), the wall-component factorisation, `Y^j(𝖸)`.
-/

@[expose] public section

open Finset Parametrix

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K 𝔐 : ℕ} [NeZero L] [NeZero N]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **The walk attached to a pair of chains** `ϖ = (κ₀, …, κ_m)`, `ϖ' = (κ'₀, …, κ'_{m'})` (YM3
L32672–32676): the cells `(X₂(κ₀), …, X₂(κ_m), X₂(κ'_{m'-1}), …, X₂(κ'₀))`, of length `m + m'`,
each cell the parent of the next. -/
def chainPairWalk {κ α : Type*} (X₂ : κ → α) (ϖ ϖ' : (m : ℕ) × (Fin (m + 1) → κ)) :
    TreeWalk α where
  length := ϖ.1 + ϖ'.1
  cell i := if h : (i : ℕ) ≤ ϖ.1 then X₂ (ϖ.2 ⟨i, by omega⟩)
    else X₂ (ϖ'.2 ⟨ϖ.1 + ϖ'.1 - i, by omega⟩)
  parent i := i

/-- **The attached walk is a tree walk** when consecutive cells overlap (each cell's parent is the
preceding one). -/
theorem isTreeWalk_chainPairWalk {κ α : Type*} (R : α → α → Prop) (X₂ : κ → α)
    (ϖ ϖ' : (m : ℕ) × (Fin (m + 1) → κ))
    (h : ∀ i : Fin (ϖ.1 + ϖ'.1), R ((chainPairWalk X₂ ϖ ϖ').cell i.succ)
      ((chainPairWalk X₂ ϖ ϖ').cell i.castSucc)) :
    (chainPairWalk X₂ ϖ ϖ').IsTreeWalk R :=
  fun i ↦ ⟨Nat.lt_succ_self _, h i, Or.inr ⟨0, rfl⟩⟩

/-- The unknowns `𝒳^{[4]}` of the fourth system of a region sequence. -/
abbrev RegionFourthSpace (n : Type*) [Fintype n] [DecidableEq n] (L N K : ℕ) [NeZero L] [NeZero N]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) : Type _ :=
  BackgroundSystem.FourthSpace n ↥(Ω 0) ↥(innerBonds (Pi.single · 1) (Ω 0)) (TopIndex ι L N K Ω)

/-- The unknowns `𝒳^{[2]} = 𝒮 × 𝒮 × 𝒴` of the second system of a region sequence. -/
abbrev RegionSecondSpace (n : Type*) [Fintype n] [DecidableEq n] (L N K : ℕ) [NeZero L] [NeZero N]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) : Type _ :=
  (↥(Ω 0) → tracelessSubmodule n) × (↥(Ω 0) → tracelessSubmodule n) ×
    (TopIndex ι L N K Ω → tracelessSubmodule n)

section Piece

variable (χ : ℝ → ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t 𝔐d : ℕ)
  (P : Pair ι n (BareSite ι L N K))

/-! ### The doubled system -/

/-- The compression to `𝒳^{[4]}` of a map between the unknowns of two region sequences. -/
noncomputable def fourthCompress {Ω' Ω'' : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (T : RegionFifthSpace n L N K Ω' →ₗ[ℂ] RegionFifthSpace n L N K Ω'') :
    RegionFourthSpace n L N K Ω' →ₗ[ℂ] RegionFourthSpace n L N K Ω'' :=
  BackgroundSystem.fourthProj n _ _ _ (RowIndex (reducedRows L N K Ω'')) ∘ₗ T ∘ₗ
    BackgroundSystem.fourthIncl n _ _ _ (RowIndex (reducedRows L N K Ω'))

/-- The compression to `𝒳^{[4]} × 𝒳^{[4]}` acting on both copies. -/
noncomputable def doubledCompress {Ω' Ω'' : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (T : RegionFifthSpace n L N K Ω' →ₗ[ℂ] RegionFifthSpace n L N K Ω'') :
    (RegionFourthSpace n L N K Ω' × RegionFourthSpace n L N K Ω') →ₗ[ℂ]
      RegionFourthSpace n L N K Ω'' × RegionFourthSpace n L N K Ω'' :=
  (fourthCompress T).prodMap (fourthCompress T)

/-- **The doubled parametrix term of a piece** (YM3 L32517–32541): the regular parametrix term
of the local doubled system `𝕂^d_κ` at the local multiplier `𝗃^κ`, the cutoffs and the transfers
acting on both copies. -/
noncomputable def doubledParametrixTerm
    (j : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) (κ : CubeLabel ι L N K 𝔐) :
    Module.End ℂ (RegionFourthSpace n L N K Ω × RegionFourthSpace n L N K Ω) :=
  localParametrixTerm (doubledCompress (pieceRestrict n Ω t 𝔐d κ))
    (doubledCompress (regionBaseMul L N K (localSequence Ω t 𝔐d κ) (piecePartition χ Ω t κ)))
    (doubledCompress (regionBaseMul L N K (localSequence Ω t 𝔐d κ) (pieceCutoff χ κ)))
    ((backgroundSystemIn L N K (localSequence Ω t 𝔐d κ) (Ω 0) P).doubledSystem
      (bondStartOp n (Pi.single · 1) (localSequence Ω t 𝔐d κ 0))
      (bondEndOp (Pi.single · 1) (localSequence Ω t 𝔐d κ 0) P.1) (localMultiplier Ω t 𝔐d κ j))
    (doubledCompress (pieceExtend n Ω t 𝔐d κ))

/-- **The doubled local remainder of a piece**, `-[𝕂^d_κ, h̃_κ] 𝔼^d_κ θ_κ` (YM3 L32532–32535, the
commutator eq:doubled-commutator). -/
noncomputable def doubledRemainder
    (j : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) (κ : CubeLabel ι L N K 𝔐) :
    Module.End ℂ (RegionFourthSpace n L N K Ω × RegionFourthSpace n L N K Ω) :=
  localRemainder (doubledCompress (pieceRestrict n Ω t 𝔐d κ))
    (doubledCompress (regionBaseMul L N K (localSequence Ω t 𝔐d κ) (piecePartition χ Ω t κ)))
    (doubledCompress (regionBaseMul L N K (localSequence Ω t 𝔐d κ) (pieceCutoff χ κ)))
    ((backgroundSystemIn L N K (localSequence Ω t 𝔐d κ) (Ω 0) P).doubledSystem
      (bondStartOp n (Pi.single · 1) (localSequence Ω t 𝔐d κ 0))
      (bondEndOp (Pi.single · 1) (localSequence Ω t 𝔐d κ 0) P.1) (localMultiplier Ω t 𝔐d κ j))
    (doubledCompress (pieceExtend n Ω t 𝔐d κ))

/-- **The doubled chain factor** `E^d_ϖ` (YM3 L32517–32541), the walk product of the doubled
parametrix terms and remainders at the row multiplier `j`. -/
noncomputable def doubledChainFactor (j : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (ϖ : (m : ℕ) × (Fin (m + 1) → CubeLabel ι L N K 𝔐)) :
    Module.End ℂ (RegionFourthSpace n L N K Ω × RegionFourthSpace n L N K Ω) :=
  walkProd (doubledParametrixTerm χ Ω t 𝔐d P j) (doubledRemainder χ Ω t 𝔐d P j) ϖ.2

/-- **The doubled decorated factor** `𝔼^d_Ξ` (YM3 L32543–32553): the doubled chain factors at the
zero-length multiplier `𝗃⁰`, the diagonal vertices `ι^d 𝕎^d[𝗃_{ϖ'}]`,
`𝕎^d[j](Ψ, Ψ') = (𝕎[j]Ψ, 𝕎[j]Ψ')`, at the branch multipliers of the fifth system. -/
noncomputable def doubledDecoratedFactor (Ξ : DecoratedLabel (CubeLabel ι L N K 𝔐)) :
    Module.End ℂ (RegionFourthSpace n L N K Ω × RegionFourthSpace n L N K Ω) :=
  Ξ.prod (doubledChainFactor χ Ω t 𝔐d P (zeroLengthMultiplier 𝔐 χ Ω t 𝔐d P)) fun ϖ' ↦
    ((backgroundSystem L N K Ω P).fourthForcingInjection.prodMap
        (backgroundSystem L N K Ω P).fourthForcingInjection) ∘ₗ
      ((backgroundSystem L N K Ω P).fourthVertex (chainMultiplier χ Ω t 𝔐d P ϖ')).prodMap
        ((backgroundSystem L N K Ω P).fourthVertex (chainMultiplier χ Ω t 𝔐d P ϖ'))

open Classical in
/-- **The tree terms of the projected propagator** (eq:dec-direct-projected-tree, YM3
L32600–32605): `𝔊_ω = ∑_{ω(Ξ) = ω} ([𝔼^{[5]}_Ξ]_{A,1} - [𝔼^d_Ξ]_{A,1'})`, the first slot `1'` in
the second copy and the output `A` in the first. -/
noncomputable def projectedPropagatorTerm (ω : TreeWalk (Set (LevelBox ι L N K 𝔐))) :
    (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) →L[ℂ]
      ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n :=
  DecoratedLabel.treeSum (pieceCell Ω t) (pieceCell₂ Ω t) (fun Ξ ↦
    if IsPieceLabel Ω t Ξ then LinearMap.toContinuousLinearMap
      (LinearMap.fst ℂ _ _ ∘ₗ decoratedFactor χ Ω t 𝔐d P Ξ ∘ₗ LinearMap.inl ℂ _ _ -
        LinearMap.fst ℂ _ _ ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ doubledDecoratedFactor χ Ω t 𝔐d P Ξ ∘ₗ
          LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inl ℂ _ _) else 0) ω

/-! ### The scalar walks -/

/-- The compression to `𝒳^{[2]}` of a map between the unknowns of two region sequences. -/
noncomputable def secondCompress {Ω' Ω'' : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (T : RegionFifthSpace n L N K Ω' →ₗ[ℂ] RegionFifthSpace n L N K Ω'') :
    RegionSecondSpace n L N K Ω' →ₗ[ℂ] RegionSecondSpace n L N K Ω'' :=
  BackgroundSystem.secondProj n _ (↥(innerBonds (Pi.single · 1) (Ω'' 0))) _
      (RowIndex (reducedRows L N K Ω'')) ∘ₗ T ∘ₗ
    BackgroundSystem.secondIncl n _ (↥(innerBonds (Pi.single · 1) (Ω' 0))) _
      (RowIndex (reducedRows L N K Ω'))

/-- The compression to `𝒳^{[1]} = 𝒮` of a map between the unknowns of two region sequences. -/
noncomputable def firstCompress {Ω' Ω'' : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (T : RegionFifthSpace n L N K Ω' →ₗ[ℂ] RegionFifthSpace n L N K Ω'') :
    (↥(Ω' 0) → tracelessSubmodule n) →ₗ[ℂ] ↥(Ω'' 0) → tracelessSubmodule n :=
  BackgroundSystem.firstProj n _ (↥(innerBonds (Pi.single · 1) (Ω'' 0))) (TopIndex ι L N K Ω'')
      (RowIndex (reducedRows L N K Ω'')) ∘ₗ T ∘ₗ
    BackgroundSystem.firstIncl n _ (↥(innerBonds (Pi.single · 1) (Ω' 0))) (TopIndex ι L N K Ω')
      (RowIndex (reducedRows L N K Ω'))

/-- **The second-system chain factor** `𝔼^{[2]}_ϖ` (YM3 L32621–32623): the regular parametrix walk
product of the local second systems `𝕂^{[2]}_κ`. -/
noncomputable def scalarPairChainFactor (ϖ : (m : ℕ) × (Fin (m + 1) → CubeLabel ι L N K 𝔐)) :
    Module.End ℂ (RegionSecondSpace n L N K Ω) :=
  walkProd
    (fun κ ↦ localParametrixTerm (secondCompress (pieceRestrict n Ω t 𝔐d κ))
      (secondCompress (regionBaseMul L N K (localSequence Ω t 𝔐d κ) (piecePartition χ Ω t κ)))
      (secondCompress (regionBaseMul L N K (localSequence Ω t 𝔐d κ) (pieceCutoff χ κ)))
      (backgroundSystemIn L N K (localSequence Ω t 𝔐d κ) (Ω 0) P).secondSystem
      (secondCompress (pieceExtend n Ω t 𝔐d κ)))
    (fun κ ↦ localRemainder (secondCompress (pieceRestrict n Ω t 𝔐d κ))
      (secondCompress (regionBaseMul L N K (localSequence Ω t 𝔐d κ) (piecePartition χ Ω t κ)))
      (secondCompress (regionBaseMul L N K (localSequence Ω t 𝔐d κ) (pieceCutoff χ κ)))
      (backgroundSystemIn L N K (localSequence Ω t 𝔐d κ) (Ω 0) P).secondSystem
      (secondCompress (pieceExtend n Ω t 𝔐d κ))) ϖ.2

/-- **The first-system chain factor** `𝔼^{[1]}_ϖ` (YM3 L32621–32623): the regular parametrix walk
product of the local scalar operators `𝕂^{[1]}_κ = Δ'_a`. -/
noncomputable def scalarChainFactor (ϖ : (m : ℕ) × (Fin (m + 1) → CubeLabel ι L N K 𝔐)) :
    Module.End ℂ (↥(Ω 0) → tracelessSubmodule n) :=
  walkProd
    (fun κ ↦ localParametrixTerm (firstCompress (pieceRestrict n Ω t 𝔐d κ))
      (firstCompress (regionBaseMul L N K (localSequence Ω t 𝔐d κ) (piecePartition χ Ω t κ)))
      (firstCompress (regionBaseMul L N K (localSequence Ω t 𝔐d κ) (pieceCutoff χ κ)))
      (backgroundSystemIn L N K (localSequence Ω t 𝔐d κ) (Ω 0) P).scalarOperator
      (firstCompress (pieceExtend n Ω t 𝔐d κ)))
    (fun κ ↦ localRemainder (firstCompress (pieceRestrict n Ω t 𝔐d κ))
      (firstCompress (regionBaseMul L N K (localSequence Ω t 𝔐d κ) (piecePartition χ Ω t κ)))
      (firstCompress (regionBaseMul L N K (localSequence Ω t 𝔐d κ) (pieceCutoff χ κ)))
      (backgroundSystemIn L N K (localSequence Ω t 𝔐d κ) (Ω 0) P).scalarOperator
      (firstCompress (pieceExtend n Ω t 𝔐d κ))) ϖ.2

open Classical in
/-- **The scalar projection pair** `P_{ϖ,ϖ'}` (eq:dec-projection-gluing, YM3 L32661–32666): with
`F_ϖ = -[𝔼^{[2]}_ϖ]_{w,4}` and `Z_{ϖ'} = 𝔼^{[1]}_{ϖ'} Q'ᵀ`,
`P_{ϖ,ϖ'}(b, b') = ∑_{z ∈ Λ_* ∩ κ_m^{[1/12]}} (ξ/ξ_z)³ (D F_ϖ)(b, z) (D Z_{ϖ'})(b', z)ᵀ`: the
operator `D F_ϖ 1_{κ_m^{[1/12]}} (D Z_{ϖ'})ᵀ`, the transpose for the physical pairings (top weight
`ξ_z³`, bond weight `ξ³`). -/
noncomputable def scalarProjectionFactor (ϖ ϖ' : (m : ℕ) × (Fin (m + 1) → CubeLabel ι L N K 𝔐)) :
    Module.End ℂ (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :=
  (backgroundSystem L N K Ω P).gradient ∘ₗ
    (-(LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ scalarPairChainFactor χ Ω t 𝔐d P ϖ ∘ₗ
      LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _)) ∘ₗ
    weightMul n (fun y : TopIndex ι L N K Ω ↦
      if (ϖ.2 (Fin.last ϖ.1)).MemFracEnlarge 1 12 (topBase2 L N K y.1 y.2.1) then 1 else 0) ∘ₗ
    pairingTranspose (backgroundSystem L N K Ω P).topWeight (backgroundSystem L N K Ω P).bondWeight
      ((backgroundSystem L N K Ω P).gradient ∘ₗ scalarChainFactor χ Ω t 𝔐d P ϖ' ∘ₗ
        (backgroundSystem L N K Ω P).scalarMeanTranspose)

open Classical in
/-- **The tree terms of the scalar projection** `P_{f,ω}` (YM3 L32667–32676, L32720–32728): the sum
of the pairs `P_{ϖ,ϖ'}` of chains of pieces attached to `ω`. -/
noncomputable def projectionTerm (ω : TreeWalk (Set (LevelBox ι L N K 𝔐))) :
    (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) →L[ℂ]
      ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n :=
  ∑' p : {p : ((m : ℕ) × (Fin (m + 1) → CubeLabel ι L N K 𝔐)) ×
      ((m : ℕ) × (Fin (m + 1) → CubeLabel ι L N K 𝔐)) //
        (∀ i, (p.1.2 i).IsPiece Ω t) ∧ (∀ i, (p.2.2 i).IsPiece Ω t) ∧
          chainPairWalk (pieceCell₂ Ω t) p.1 p.2 = ω},
    LinearMap.toContinuousLinearMap (scalarProjectionFactor χ Ω t 𝔐d P p.1.1 p.1.2)

/-! ### The decoupled propagators -/

variable (w : ℕ) [NeZero (cubeCount (towerSize L N K) w L K)]

/-- **The partition cubes of a tree** `𝖯(ω)` (YM3 L32453–32459): the cubes of the standard
partition `π[𝗐]` (bare side `𝗐 L^K`) meeting the hull `⋃_{X ∈ ω} X^⊞` of `ω`. -/
noncomputable def treeParameterCubes (ω : TreeWalk (Set (LevelBox ι L N K 𝔐))) :
    Finset (ι → ZMod (cubeCount (towerSize L N K) w L K)) :=
  partitionCubes L N K w K (ω.carrier cubeCellHull)

variable (𝔐) in
/-- **The decoupled propagators** of prop:decoupled-local-propagators (YM3 L32459–32485): for the
parameters `s` of the cubes of `𝖸 ⊆ π[𝗐]`, `O(s) = ∑_{𝖯(ω) ⊆ 𝖸} (∏_{Δ ∈ 𝖯(ω)} s_Δ) O_ω`
(`parameterSum`) for the tree terms `H_{pr,ω}`, `S_{pr,ω}`, `H_{1,pr,ω}`, `𝔊_ω`, `P_{f,ω}`, and
`(H_s, S_s, K_s, 𝔊_s, P_s) = (H_pr(s) 𝗆⁻¹, 𝗆³ S_pr(s) 𝗆⁻¹, H_{1,pr}(s) 𝗆⁻¹, 𝔊(s), P_f(s))`,
`𝗆(c) = ξ_c` (L32475–32479). -/
noncomputable def decoupledPropagators (Y : Set (ι → ZMod (cubeCount (towerSize L N K) w L K)))
    (s : (ι → ZMod (cubeCount (towerSize L N K) w L K)) → ℂ) :
    PropagatorOperators n ↥(innerBonds (Pi.single · 1) (Ω 0)) (RowIndex (reducedRows L N K Ω))
    where
  lift := (parameterSum (treeParameterCubes (𝔐 := 𝔐) w) (physicalLiftTerm χ Ω t 𝔐d P) Y s :
      _ →L[ℂ] _).toLinearMap ∘ₗ
    weightMul n fun c ↦ (((backgroundSystem L N K Ω P).rowScale c : ℂ))⁻¹
  datumLift := (parameterSum (treeParameterCubes (𝔐 := 𝔐) w) (physicalLiftOneTerm χ Ω t 𝔐d P)
      Y s : _ →L[ℂ] _).toLinearMap ∘ₗ
    weightMul n fun c ↦ (((backgroundSystem L N K Ω P).rowScale c : ℂ))⁻¹
  rowOperator := weightMul n (fun c ↦ ((backgroundSystem L N K Ω P).rowScale c : ℂ) ^ 3) ∘ₗ
    (parameterSum (treeParameterCubes (𝔐 := 𝔐) w) (rowInverseTerm χ Ω t 𝔐d P) Y s :
      _ →L[ℂ] _).toLinearMap ∘ₗ
    weightMul n fun c ↦ (((backgroundSystem L N K Ω P).rowScale c : ℂ))⁻¹
  propagator := (parameterSum (treeParameterCubes (𝔐 := 𝔐) w)
    (projectedPropagatorTerm χ Ω t 𝔐d P) Y s : _ →L[ℂ] _).toLinearMap
  projection := (parameterSum (treeParameterCubes (𝔐 := 𝔐) w) (projectionTerm χ Ω t 𝔐d P) Y s :
    _ →L[ℂ] _).toLinearMap

end Piece

end LatticeGauge.LargeField
