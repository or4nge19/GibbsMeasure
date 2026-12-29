/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PieceCells
public import GibbsMeasure.Model.LatticeGauge.LargeField.FifthCutoff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The cutoffs of the pieces and their multiplication on the fifth system

`YM3/YM3_main.tex` @5d883a6 (YM3), def:regular-pieces (L20759–20775, eq:piece-cutoffs) and the
multiplication convention of subsec:regular-cutoff (L21724–21725: "Multiplication by a real
function `h` is always evaluated at index base points, in particular at bond and row midpoints").
Base points lie in `½ ℤ^ι`; they are written in doubled bare coordinates `ι → ZMod (2T)`,
`T = L^K N`, so that the least coordinate distances on the torus are `|·|.valMinAbs / 2`.

* `IsCutoffProfile χ`: `χ` smooth, nonincreasing, `1` on `(-∞, 0]`, `0` on `[1, ∞)` (L20759–20760);
  witness `isCutoffProfile_smoothTransition_one_sub`.
* `CubeLabel.center2 κ`: the doubled centre `2z` of `κ`; `CubeLabel.cutoff χ a b κ`:
  `h_{κ;a,b}(x) = ∏_μ χ((|x_μ - z_μ| - (1/2 + a)s) / ((b - a)s))` (L20763–20768);
  `pieceCutoff χ κ = h̃_κ = h_{κ;1/3,2/3}`, `pieceBump χ κ = φ_κ = h_{κ;0,1/12}`,
  `piecePartition χ Ω t κ = θ_κ = φ_κ / ∑_{κ'} φ_{κ'}` (eq:piece-cutoffs; the sum over the pieces is
  a `finsum`; the source takes it on the open set where the denominator is positive, L20772–20775,
  which contains `Ω₀` by lem:piece-geometry — owed).
* `siteBase2`, `bondBase2`, `topBase2`, `rowBase2`: the doubled base points of the bare sites, the
  inner bonds (midpoints), the tops (block centres, `levelEmbedN`) and the rows (midpoints of the
  coarse bonds); `RegionFifthSpace n L N K Ω`, the unknowns `𝒳` of the fifth system of a region
  sequence; `regionBaseMul L N K Ω h`: multiplication of `𝒳` by `h` at the base points (the region
  instance of `BackgroundSystem.fifthMul`).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] {L N K 𝔐 : ℕ}

namespace CubeLabel

/-- The doubled centre `2z = 2 c s + (s - 1)` of `κ` (bare side `s = 𝔐 L^n`; the cube is the union
of the closed unit cells of the sites `c s, …, c s + s - 1` in each direction). -/
def center2 (κ : CubeLabel ι L N K 𝔐) : ι → ZMod (2 * towerSize L N K) :=
  fun μ ↦ ((2 * (κ.cube μ).val * (𝔐 * L ^ κ.level) + (𝔐 * L ^ κ.level - 1) : ℕ) : ZMod _)

/-- **The cutoff** `h_{κ;a,b}(x) = ∏_μ χ((|x_μ - z_μ| - (1/2 + a)s) / ((b - a)s))` (YM3
L20763–20768) at a point `x` in doubled coordinates, `|x_μ - z_μ|` the least coordinate distance
on the torus. -/
noncomputable def cutoff (χ : ℝ → ℝ) (a b : ℝ) (κ : CubeLabel ι L N K 𝔐)
    (x : ι → ZMod (2 * towerSize L N K)) : ℝ :=
  ∏ μ, χ (((|(x μ - κ.center2 μ).valMinAbs| : ℤ) / 2 - (1 / 2 + a) * (𝔐 * L ^ κ.level : ℕ)) /
    ((b - a) * (𝔐 * L ^ κ.level : ℕ)))

end CubeLabel

/-- **The local output cutoff** `h̃_κ = h_{κ;1/3,2/3}` (eq:piece-cutoffs). -/
noncomputable def pieceCutoff (χ : ℝ → ℝ) (κ : CubeLabel ι L N K 𝔐) :
    (ι → ZMod (2 * towerSize L N K)) → ℝ :=
  κ.cutoff χ (1 / 3) (2 / 3)

/-- **The bump** `φ_κ = h_{κ;0,1/12}` (eq:piece-cutoffs). -/
noncomputable def pieceBump (χ : ℝ → ℝ) (κ : CubeLabel ι L N K 𝔐) :
    (ι → ZMod (2 * towerSize L N K)) → ℝ :=
  κ.cutoff χ 0 (1 / 12)

/-- **The partition of unity** `θ_κ = φ_κ / ∑_{κ'} φ_{κ'}` over the pieces (eq:piece-cutoffs). -/
noncomputable def piecePartition (χ : ℝ → ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (t : ℕ) (κ : CubeLabel ι L N K 𝔐) (x : ι → ZMod (2 * towerSize L N K)) : ℝ :=
  pieceBump χ κ x / ∑ᶠ κ' ∈ {κ' : CubeLabel ι L N K 𝔐 | κ'.IsPiece Ω t}, pieceBump χ κ' x

/-! ### Base points and the multiplication on the fifth system -/

section Base

variable [LinearOrder ι] (L N K)

/-- The doubled base point `2x` of a bare site. -/
def siteBase2 (x : ι → ZMod (towerSize L N K)) : ι → ZMod (2 * towerSize L N K) :=
  fun μ ↦ ((2 * (x μ).val : ℕ) : ZMod _)

/-- The doubled base point (midpoint) `2b₋ + e_μ` of a bare bond `b = ⟨b₋, μ⟩`. -/
def bondBase2 (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ι → ZMod (2 * towerSize L N K) :=
  siteBase2 L N K b.site + Pi.single b.dir 1

/-- The doubled base point of a top of level `i`: twice its block centre (`levelEmbedN`). -/
def topBase2 (i : Fin (K + 1)) (z : ι → ZMod (towerSize L N i)) :
    ι → ZMod (2 * towerSize L N K) :=
  siteBase2 L N K (levelEmbedN L N K i z)

/-- The doubled base point of a row `c` of level `i` (YM3's level `K - i`): the midpoint
`2c₋ + L^{K-i} e_μ` of the coarse bond between the block centres. -/
def rowBase2 (i : Fin (K + 1)) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ι → ZMod (2 * towerSize L N K) :=
  topBase2 L N K i c.site + Pi.single c.dir ((L ^ (K - i) : ℕ) : ZMod _)

/-- **The unknowns of the fifth system of a region sequence** `𝒳 = 𝒜 × 𝒮² × 𝒴 × 𝒮² × 𝒴 × ℛ`: the
fields on the inner bonds and the sites of `Ω₀`, the tops `Λ_*` and the rows of `Ω`. -/
abbrev RegionFifthSpace (n : Type*) [Fintype n] [DecidableEq n] (L N K : ℕ) [NeZero L] [NeZero N]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) : Type _ :=
  BackgroundSystem.FifthSpace n ↥(Ω 0) ↥(innerBonds (Pi.single · 1) (Ω 0)) (TopIndex ι L N K Ω)
    (RowIndex (reducedRows L N K Ω))

variable {n : Type*} [Fintype n] [DecidableEq n] [NeZero L] [NeZero N]

/-- **Multiplication of the fifth system's fields by a real function at their base points**
(YM3 L21724–21725): bond fields at the bond midpoints, site fields at the sites, top fields at
the tops and the row field at the row midpoints. -/
noncomputable def regionBaseMul (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (h : (ι → ZMod (2 * towerSize L N K)) → ℝ) : Module.End ℂ (RegionFifthSpace n L N K Ω) :=
  BackgroundSystem.fifthMul n (fun x : ↥(Ω 0) ↦ (h (siteBase2 L N K x.1) : ℂ))
    (fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ (h (bondBase2 L N K b.1) : ℂ))
    (fun y : TopIndex ι L N K Ω ↦ (h (topBase2 L N K y.1 y.2.1) : ℂ))
    (fun c : RowIndex (reducedRows L N K Ω) ↦ (h (rowBase2 L N K c.1 c.2.1) : ℂ))

end Base

end LatticeGauge.LargeField
