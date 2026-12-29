/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PieceCutoffs

/-!
# The local sequences, local multipliers and local fifth systems of the pieces

`YM3/YM3_main.tex` @5d883a6 (YM3), def:regular-pieces (L20776–20800: eq:piece-local-sequence and
the boundary pieces), eq:piece-row-multiplier (L20802–20811) and lem:regular-local-inverse
(L21268–21283: "the local operator `𝕂_κ^{[i]}`, with ambient region `𝖠 = Ω₀`"):

* `CubeLabel.MemFracEnlarge p q κ x`: the point `x` (doubled coordinates) lies in `κ^{[p/q]}`, the
  concentric cube of side `(1 + 2p/q) s` (closed);
* `localSequence Ω t 𝔐d κ`: `(Ω^κ_m)_m`: for a regular piece of size `n`,
  `Ω^κ_{n+1} = Ω_{n+1} ∩ κ^{[1]}`, `Ω^κ_n = κ^{[1]} + [-e_n, e_n]^3`,
  `Ω^κ_m = Ω^κ_{m+1} + [-e_m, e_m]^3` (`m < n`), `e_m = 2 𝗀_♭ ξ_m`, `𝗀_♭ = L 𝔐_†` (`𝔐d = 𝔐_†`),
  and `∅` above `n + 1`; for a boundary piece `Ω^κ_0 = κ^{[1]} ∩ Ω₀`, `Ω^κ_m = ∅` (`m ≥ 1`). Sums
  with `[-e, e]^3` of closed cube unions are the sup-distance neighbourhoods `cubeNbhd e`;
* `localMultiplier`: `𝗃^κ(c) = 𝗃(c)` when the midpoint of `c` lies in `κ^{[5/6]}` (a row of the
  local sequence that is a row of `Ω`, the common rows of lem:piece-geometry), `0` otherwise;
* `localFifthSystem Ω t 𝔐d κ P j`: `𝕂_κ = 𝕂^{[5]}` of the local sequence at the pair `P`, with the
  local multiplier and the ambient Hessian on `Ω₀` (`backgroundSystemIn … (Ω 0)`), and
  `pieceInverse = 𝔼_κ` (`Ring.inverse`; its existence is lem:regular-local-inverse, owed).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

section Transfer

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

open Classical in
/-- **The transfer of a field along the common points** of two finite sets: on `↥B`, the value of
`f : ↥A → M` at the points of `A` satisfying `p`, and `0` elsewhere (YM3 L21941–21944: "restrict its
entries to the common indices in `κ^{[5/6]}` and extend by zero to the other local indices";
L21953: "Their supported outputs are identified with global fields and extended by zero"). -/
noncomputable def fieldTransfer {γ : Type*} (A B : Finset γ) (p : γ → Prop) :
    (↥A → M) →ₗ[R] ↥B → M :=
  LinearMap.pi fun x ↦ if h : x.1 ∈ A ∧ p x.1 then
    LinearMap.proj (φ := fun _ ↦ M) (⟨x.1, h.1⟩ : ↥A) else 0

open Classical in
theorem fieldTransfer_apply {γ : Type*} (A B : Finset γ) (p : γ → Prop) (f : ↥A → M) (x : ↥B) :
    fieldTransfer (R := R) A B p f x = if h : x.1 ∈ A ∧ p x.1 then f ⟨x.1, h.1⟩ else 0 := by
  simp only [fieldTransfer, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- **Witness**: the transfer of a set to itself along a predicate true on it is the identity. -/
theorem fieldTransfer_self {γ : Type*} (A : Finset γ) {p : γ → Prop} (hp : ∀ x ∈ A, p x) :
    fieldTransfer (R := R) (M := M) A A p = LinearMap.id := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  rw [fieldTransfer_apply]
  split_ifs with h
  · rfl
  · exact absurd ⟨x.2, hp _ x.2⟩ h

open Classical in
/-- **The transfer of a field on a dependent family of finite sets** `Σ i, ↥(A i)` (the tops and the
rows of a region sequence, level by level) along the common points satisfying `p`. -/
noncomputable def sigmaFieldTransfer {κ : Type*} {γ : κ → Type*} (A B : (i : κ) → Finset (γ i))
    (p : (i : κ) → γ i → Prop) : ((Σ i, ↥(A i)) → M) →ₗ[R] (Σ i, ↥(B i)) → M :=
  LinearMap.pi fun c ↦ if h : c.2.1 ∈ A c.1 ∧ p c.1 c.2.1 then
    LinearMap.proj (φ := fun _ ↦ M) (⟨c.1, c.2.1, h.1⟩ : Σ i, ↥(A i)) else 0

open Classical in
theorem sigmaFieldTransfer_apply {κ : Type*} {γ : κ → Type*} (A B : (i : κ) → Finset (γ i))
    (p : (i : κ) → γ i → Prop) (f : (Σ i, ↥(A i)) → M) (c : Σ i, ↥(B i)) :
    sigmaFieldTransfer (R := R) A B p f c =
      if h : c.2.1 ∈ A c.1 ∧ p c.1 c.2.1 then f ⟨c.1, c.2.1, h.1⟩ else 0 := by
  simp only [sigmaFieldTransfer, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- **Witness**: the transfer of a family to itself along a predicate true on it is the identity. -/
theorem sigmaFieldTransfer_self {κ : Type*} {γ : κ → Type*} (A : (i : κ) → Finset (γ i))
    {p : (i : κ) → γ i → Prop} (hp : ∀ i, ∀ x ∈ A i, p i x) :
    sigmaFieldTransfer (R := R) (M := M) A A p = LinearMap.id := by
  refine LinearMap.ext fun f ↦ funext fun c ↦ ?_
  rw [sigmaFieldTransfer_apply]
  split_ifs with h
  · rfl
  · exact absurd ⟨c.2.2, hp _ _ c.2.2⟩ h

end Transfer

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K 𝔐 : ℕ}

/-- **`x ∈ κ^{[p/q]}`** for a point `x` in doubled coordinates (YM3 L20721–20722): the concentric
cube of side `(1 + 2p/q) s`, `|x_μ - z_μ| ≤ (1/2 + p/q) s`, i.e. `q |2x_μ - 2z_μ| ≤ (q + 2p) s`. -/
def CubeLabel.MemFracEnlarge (p q : ℕ) (κ : CubeLabel ι L N K 𝔐)
    (x : ι → ZMod (2 * towerSize L N K)) : Prop :=
  ∀ μ, q * (x μ - κ.center2 μ).valMinAbs.natAbs ≤ (q + 2 * p) * (𝔐 * L ^ κ.level)

section Local

variable [NeZero L] [NeZero N]

/-- The thickenings `Ω^κ_n, Ω^κ_{n-1}, …` of `κ^{[1]}`: `upper 0 = κ^{[1]} + [-e_n, e_n]^3`,
`upper (k + 1) = upper k + [-e_{n-k-1}, e_{n-k-1}]^3`, `e_m = 2 L 𝔐_† L^m` bare units. -/
noncomputable def localThickening (𝔐d : ℕ) (κ : CubeLabel ι L N K 𝔐) :
    ℕ → Finset (ι → ZMod (towerSize L N K))
  | 0 => by
    classical
    exact univ.filter fun x ↦
      x ∈ cubeNbhd (2 * (L * 𝔐d) * L ^ κ.level) (κ.enlarge 1).sites
  | k + 1 => by
    classical
    exact univ.filter fun x ↦
      x ∈ cubeNbhd (2 * (L * 𝔐d) * L ^ (κ.level - (k + 1)))
        (↑(localThickening 𝔐d κ k) : Set (ι → ZMod (towerSize L N K)))

open Classical in
/-- **The local sequence of a piece** `(Ω^κ_m)_m` (eq:piece-local-sequence, L20777–20795), completed
by empty members (L20793–20795). -/
noncomputable def localSequence (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t 𝔐d : ℕ)
    (κ : CubeLabel ι L N K 𝔐) (m : ℕ) : Finset (ι → ZMod (towerSize L N K)) :=
  if κ.IsBoundaryPiece Ω t then
    (if m = 0 then univ.filter (fun x ↦ x ∈ (κ.enlarge 1).sites) ∩ Ω 0 else ∅)
  else if m = κ.level + 1 then Ω (κ.level + 1) ∩ univ.filter (fun x ↦ x ∈ (κ.enlarge 1).sites)
  else if m ≤ κ.level then localThickening 𝔐d κ (κ.level - m) else ∅

/-- **Witness**: the local sequence of a boundary piece is empty above level `0`. -/
theorem localSequence_of_isBoundaryPiece {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {t 𝔐d : ℕ} {κ : CubeLabel ι L N K 𝔐} (h : κ.IsBoundaryPiece Ω t) {m : ℕ} (hm : m ≠ 0) :
    localSequence Ω t 𝔐d κ m = ∅ := by
  classical
  simp [localSequence, h, hm]

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (L N K) in
/-- **The transfer between the unknowns of two region sequences** along the common indices whose
base point satisfies `P` (`fieldTransfer`, `sigmaFieldTransfer` on each index kind: sites at their
points, bonds at their midpoints, tops at their block centres, rows at their midpoints; YM3
L21941–21953). -/
noncomputable def regionTransfer (Ω' Ω'' : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (P : (ι → ZMod (2 * towerSize L N K)) → Prop) :
    RegionFifthSpace n L N K Ω' →ₗ[ℂ] RegionFifthSpace n L N K Ω'' :=
  (fieldTransfer (innerBonds (Pi.single · 1) (Ω' 0)) (innerBonds (Pi.single · 1) (Ω'' 0))
    fun b ↦ P (bondBase2 L N K b)).prodMap
  ((fieldTransfer (Ω' 0) (Ω'' 0) fun x ↦ P (siteBase2 L N K x)).prodMap
  ((fieldTransfer (Ω' 0) (Ω'' 0) fun x ↦ P (siteBase2 L N K x)).prodMap
  ((sigmaFieldTransfer (fun i : Fin (K + 1) ↦ levelSites L N K Ω' i)
    (fun i : Fin (K + 1) ↦ levelSites L N K Ω'' i) fun i z ↦ P (topBase2 L N K i z)).prodMap
  ((fieldTransfer (Ω' 0) (Ω'' 0) fun x ↦ P (siteBase2 L N K x)).prodMap
  ((fieldTransfer (Ω' 0) (Ω'' 0) fun x ↦ P (siteBase2 L N K x)).prodMap
  ((sigmaFieldTransfer (fun i : Fin (K + 1) ↦ levelSites L N K Ω' i)
    (fun i : Fin (K + 1) ↦ levelSites L N K Ω'' i) fun i z ↦ P (topBase2 L N K i z)).prodMap
  (sigmaFieldTransfer (reducedRows L N K Ω') (reducedRows L N K Ω'')
    fun i c ↦ P (rowBase2 L N K i c))))))))

variable (L N K) in
/-- **The transfer of forcings** `𝓕^{[5]} = 𝒳 × 𝒜` between two region sequences. -/
noncomputable def regionForcingTransfer (Ω' Ω'' : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (P : (ι → ZMod (2 * towerSize L N K)) → Prop) :
    (RegionFifthSpace n L N K Ω' × (↥(innerBonds (Pi.single · 1) (Ω' 0)) → tracelessSubmodule n))
      →ₗ[ℂ] RegionFifthSpace n L N K Ω'' ×
        (↥(innerBonds (Pi.single · 1) (Ω'' 0)) → tracelessSubmodule n) :=
  (regionTransfer (n := n) L N K Ω' Ω'' P).prodMap
    (fieldTransfer (innerBonds (Pi.single · 1) (Ω' 0)) (innerBonds (Pi.single · 1) (Ω'' 0))
      fun b ↦ P (bondBase2 L N K b))

variable (n) in
/-- **The restriction `g ↦ g|_κ` to a piece** (YM3 L21941–21944): the entries at the common indices
of `Ω` and the local sequence with base point in `κ^{[5/6]}`, zero at the other local indices. -/
noncomputable def pieceRestrict (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t 𝔐d : ℕ)
    (κ : CubeLabel ι L N K 𝔐) :
    RegionFifthSpace n L N K Ω →ₗ[ℂ] RegionFifthSpace n L N K (localSequence Ω t 𝔐d κ) :=
  regionTransfer (n := n) L N K Ω (localSequence Ω t 𝔐d κ) (κ.MemFracEnlarge 5 6)

variable (n) in
/-- **The zero extension from a piece** (YM3 L21952–21953: "Their supported outputs are identified
with global fields and extended by zero"), along the common indices with base point in
`κ^{[5/6]}`. -/
noncomputable def pieceExtend (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t 𝔐d : ℕ)
    (κ : CubeLabel ι L N K 𝔐) :
    RegionFifthSpace n L N K (localSequence Ω t 𝔐d κ) →ₗ[ℂ] RegionFifthSpace n L N K Ω :=
  regionTransfer (n := n) L N K (localSequence Ω t 𝔐d κ) Ω (κ.MemFracEnlarge 5 6)

/-- **Witness**: transferring a region sequence to itself along a predicate true at every base
point is the identity. -/
theorem regionTransfer_self (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) :
    regionTransfer (n := n) L N K Ω Ω (fun _ ↦ True) = LinearMap.id := by
  simp only [regionTransfer, fieldTransfer_self _ (fun _ _ ↦ trivial),
    sigmaFieldTransfer_self _ (fun _ _ _ ↦ trivial), LinearMap.prodMap_id]

/-- **The local row multiplier** `𝗃^κ` (eq:piece-row-multiplier, L20802–20808): `𝗃(c)` at a row of
the local sequence that is a row of `Ω` with midpoint in `κ^{[5/6]}`, `0` otherwise — the row
component of `pieceRestrict`. -/
noncomputable def localMultiplier (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t 𝔐d : ℕ)
    (κ : CubeLabel ι L N K 𝔐) (j : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) :
    RowIndex (reducedRows L N K (localSequence Ω t 𝔐d κ)) → tracelessSubmodule n :=
  sigmaFieldTransfer (R := ℂ) (reducedRows L N K Ω) (reducedRows L N K (localSequence Ω t 𝔐d κ))
    (fun i c ↦ κ.MemFracEnlarge 5 6 (rowBase2 L N K i c)) j

omit [DecidableEq n] in
/-- **Witness**: the local multiplier of the zero multiplier is zero. -/
theorem localMultiplier_zero (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t 𝔐d : ℕ)
    (κ : CubeLabel ι L N K 𝔐) :
    localMultiplier (n := n) Ω t 𝔐d κ 0 = 0 := by
  simp only [localMultiplier, map_zero]

/-- **The local fifth system** `𝕂_κ` of a piece (L20810–20812, lem:regular-local-inverse): the
fifth system of the local sequence at the pair `P` with the local multiplier `𝗃^κ` and the ambient
Hessian on `Ω₀`. -/
noncomputable def localFifthSystem (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t 𝔐d : ℕ)
    (κ : CubeLabel ι L N K 𝔐) (P : Pair ι n (BareSite ι L N K))
    (j : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) :
    Module.End ℂ (RegionFifthSpace n L N K (localSequence Ω t 𝔐d κ)) :=
  (backgroundSystemIn L N K (localSequence Ω t 𝔐d κ) (Ω 0) P).fifthSystem
    (bondStartOp n (Pi.single · 1) (localSequence Ω t 𝔐d κ 0))
    (bondEndOp (Pi.single · 1) (localSequence Ω t 𝔐d κ 0) P.1) (localMultiplier Ω t 𝔐d κ j)

/-- **The local inverse** `𝔼_κ = 𝕂_κ⁻¹` (L20812; its existence is lem:regular-local-inverse). -/
noncomputable def pieceInverse (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t 𝔐d : ℕ)
    (κ : CubeLabel ι L N K 𝔐) (P : Pair ι n (BareSite ι L N K))
    (j : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) :
    Module.End ℂ (RegionFifthSpace n L N K (localSequence Ω t 𝔐d κ)) :=
  Ring.inverse (localFifthSystem Ω t 𝔐d κ P j)

end Local

end LatticeGauge.LargeField
