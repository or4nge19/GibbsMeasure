/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalResponse
public import GibbsMeasure.Model.LatticeGauge.LargeField.ActionPotential
public import GibbsMeasure.Model.LatticeGauge.LargeField.GaussianCoefficients
public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRegion

/-!
# The shift of the action potential

`YM3/YM3_main.tex` @5d883a6 (YM3), §"Construction of the shift" (L39355–39433): for `k ≥ 1`,
the geometric hypotheses of prop:decoupled-local-propagators "with partition width `w = M` and
parameter radius `e^{κ̄}`" (L39363–39365) on "the constant frame of height `k`: all its regions
through level `k` are the torus, and its terminal region is empty … Thus all constraint rows have
level `k`, their weights are `1`, and the bare spacing is `η_k`" (L39373–39377), and

  `𝔥_Y(s; P, 𝒜) = (𝐇(s; B′_Y), j(s; B′_Y))|_{Bd(Y)}` (II-51-35, L39425–39433),

the decoupled response and current with the pair `(𝐔, L^{-3} 𝐉)` restricted to the inner bare
bonds of `Y`, at the source `B′_Y(P, 𝒜)` of II-51-33 (YM3-C's `shiftSource`), `s` vanishing off
`Y`.

* `constantFrame L N k`: the regions `Ω_m = 𝕋` (`m ≤ k`), `Ω_{k+1} = ∅`, on the depth-`k` tower
  above a torus `N`.
* `stepCubes D N K k Y`: the level-`k` cubes of `Y` read on the regional tower (`castSite`);
  `stepCubeCount_eq`: for `k ≤ K` the regional tower has the cubes of `Cubes ι D.L N K D.M k`.
* `shiftPair D N K k Y P`: `stepPair D k P = (𝐔, L^{-d} 𝐉)` restricted to the inner bonds of the
  sites of `Y` (`𝐔 = 1`, `𝐉 = 0` elsewhere), read on the regional tower (`castLink`).
* `shiftRowDatum D N K k Y P 𝒜`: `B′_Y(P, 𝒜)` on the rows of the constant frame (`castLink`).
* `shiftResponseMaps`, `shiftPropagators`: `localResponseMaps` and `decoupledPropagators` at the
  constant frame, top level `t = k`, width `𝗐 = M`, `𝖸 = Y`, the construction's `𝔐`.
* `responseShift D N K k χ 𝔐d rX rA Y P 𝒜 s = 𝔥_Y(s; P, 𝒜)`, of the type of YM3-C's
  `ShiftFamily ι n D N K k` (r7, `ActionPotential`).

## The parameter sets (interface with YM3-C's `ShiftFamily`)

The parameters `s(Δ)` of II-41-25 / II-41-39 are indexed by the level-`k` cubes of side `M`
(`Cubes ι D.L N K D.M k`). The shift reads them as the parameters of
prop:decoupled-local-propagators at partition width `𝗐 = M` (L39364–39365) on the frame of
height `k`, whose scale is the level-`k` scale (`ξ_t = 1` at `t = k`, L32357–32358): `π[M]` at
the level-`k` scale is the same set of cubes. The carrier's background system is in the units of
the depth of its tower (`backgroundSystemIn`: `ξ_c = L^{-i}` at carrier level `i`); the frame of
height `k` therefore lives on the depth-`k` tower above the level-`k` torus
`N′ = towerSize L N (K - k)` (as YM3-C's `regionalCorrection`), where `π[M]` is
`partitionCubes … M k` and the parameters are `ι → ZMod (cubeCount (towerSize L N′ k) M L k)`.
The two index sets are the same torus of cubes (`stepCubeCount_eq`, `k ≤ K`); the map between
them is `castSite` (data; `castSite_castSite`).

Readings (labelled): (a) the pair "restricted to the inner bare bonds of `Y`" is `(𝐔, L^{-d} 𝐉)`
on the inner bonds of the sites of `Y` (`regionSites`), extended by `1` and `0`; (b) `Bd(Y)` is
the links meeting the sites of `Y` (as `restrictTriple`, "the restriction includes the incident
crossing bonds", L39433); (c) the rows of the constant frame are the level-`k` bonds (carrier level
`0`); every row reads `B′_Y` through `castLink`; (d) the radii `r_X`, `r_𝐀` of the unique
triple, the cutoff profile `χ` and the floor `𝔐_†` (`𝔐d`) are arguments (the source fixes them
with the constants of Propositions I-88-110 and lem:regular-local-inverse); (e) off the source
domain (no cube of `π[M]`) the shift is `0`.

Not here (lgt Divergences YM3-STEP-PROGRAMME [SHIFT]): Proposition II-51-52 (the shift
hypotheses eq:shift-uniform-bound with the constants II-51-27, support, restriction, gauge,
reality, chart properties, conjugation), II-51-34 (`sup|B′_Y| ≤ 2 C_P sup|𝒜|`), the vanishing at
`s = 0` and the wall-component splitting.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

section Frame

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) (L N : ℕ) [NeZero L] [NeZero N] in
/-- **The constant frame of height `k`** (YM3 L39373–39377): on the depth-`k` tower above the
torus `N`, the regions `Ω_m = 𝕋` for `m ≤ k` and the empty terminal region `Ω_{k+1} = ∅`. -/
noncomputable def constantFrame (k : ℕ) : ℕ → Finset (BareSite ι L N k) :=
  fun m ↦ if m ≤ k then univ else ∅

/-- **Witness**: the bare region of the constant frame is the torus. -/
@[simp]
theorem constantFrame_zero (L N : ℕ) [NeZero L] [NeZero N] (k : ℕ) :
    constantFrame ι L N k 0 = univ := by
  simp [constantFrame]

/-- **The regional tower has the cubes of the step** (`towerSize_add`): for `k ≤ K` the cubes of
side `M L^k` of the depth-`k` tower above `towerSize L N (K - k)` are those of the bare torus. -/
theorem stepCubeCount_eq (L N M : ℕ) {K k : ℕ} (hk : k ≤ K) :
    cubeCount (towerSize L (towerSize L N (K - k)) k) M L k =
      cubeCount (towerSize L N K) M L k := by
  rw [← towerSize_add, Nat.sub_add_cancel hk]

end Frame

section Shift

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]

/-- **The cubes of a region on the regional tower**: the level-`k` cubes of `Y` read through
`castSite` as cubes of `π[M]` of the depth-`k` tower above `towerSize L N (K - k)`
(`stepCubeCount_eq`). -/
def stepCubes (Y : Region ι D.L N K D.M k) :
    Set (ι → ZMod (cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.M D.L k)) :=
  castSite ι _ _ '' (Y : Set (Cubes ι D.L N K D.M k))

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- **Witness**: for `k ≤ K` reading the cubes back recovers the region (`castSite_castSite`). -/
theorem castSite_image_stepCubes (hk : k ≤ K) (Y : Region ι D.L N K D.M k) :
    castSite ι _ (cubeCount (towerSize D.L N K) D.M D.L k) '' stepCubes D N K k Y = ↑Y := by
  rw [stepCubes, Set.image_image]
  simp only [castSite_castSite (stepCubeCount_eq D.L N D.M hk).symm, Set.image_id']

open Classical in
/-- **The pair of the shift** (L39425–39427, reading (a)): `stepPair D k P = (𝐔, L^{-d} 𝐉)` on
the inner bonds of the sites of `Y` (`regionSites`), `𝐔 = 1` and `𝐉 = 0` on the other links, read
on the regional tower (`castLink`). -/
noncomputable def shiftPair (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K)) :
    Pair ι n (BareSite ι D.L (towerSize D.L N (K - k)) k) :=
  (fun l ↦ if castLink _ _ l ∈ innerBonds (Pi.single · 1) (regionSites D.L N K D.M k Y) then
      (stepPair D k P).1 (castLink _ _ l) else 1,
    fun l ↦ if castLink _ _ l ∈ innerBonds (Pi.single · 1) (regionSites D.L N K D.M k Y) then
      (stepPair D k P).2 (castLink _ _ l) else 0)

/-- **The datum of the shift on the rows of the constant frame** (II-51-33, reading (c)):
`B′_Y(P, 𝒜)` (`shiftSource`) read on each row through `castLink`. -/
noncomputable def shiftRowDatum (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1)))) :
    RowIndex (reducedRows D.L (towerSize D.L N (K - k)) k
      (constantFrame ι D.L (towerSize D.L N (K - k)) k)) → tracelessSubmodule n :=
  fun c ↦ shiftSource D N K k Y P 𝒜 (castLink _ _ c.2.1)

variable [NeZero (cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.M D.L k)]

/-- **The localized response maps of the shift** (L39425–39427): `localResponseMaps` on the
constant frame of height `k` (top level `k`, width `M`, `𝖸 = Y`, the construction's `𝔐`) at
`shiftPair`. -/
noncomputable def shiftResponseMaps (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K)) :
    ResponseMaps n ↥(innerBonds (Pi.single · 1) (constantFrame ι D.L (towerSize D.L N (K - k)) k 0))
      (RowIndex (reducedRows D.L (towerSize D.L N (K - k)) k
        (constantFrame ι D.L (towerSize D.L N (K - k)) k)))
      (TopIndex ι D.L (towerSize D.L N (K - k)) k
        (constantFrame ι D.L (towerSize D.L N (K - k)) k)) :=
  localResponseMaps D.𝔐 (constantFrame ι D.L (towerSize D.L N (K - k)) k) k D.M
    (stepCubes D N K k Y) (shiftPair D N K k Y P)

/-- **The decoupled propagators of the shift**: `decoupledPropagators` on the constant frame of
height `k` at `shiftPair`, the parameters `s` read on the cubes of `π[M]` through `castSite`. -/
noncomputable def shiftPropagators (χ : ℝ → ℝ) (𝔐d : ℕ) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K)) (s : Cubes ι D.L N K D.M k → ℂ) :
    PropagatorOperators n
      ↥(innerBonds (Pi.single · 1) (constantFrame ι D.L (towerSize D.L N (K - k)) k 0))
      (RowIndex (reducedRows D.L (towerSize D.L N (K - k)) k
        (constantFrame ι D.L (towerSize D.L N (K - k)) k))) :=
  decoupledPropagators D.𝔐 χ (constantFrame ι D.L (towerSize D.L N (K - k)) k) k 𝔐d
    (shiftPair D N K k Y P) D.M (stepCubes D N K k Y) fun Δ ↦ s (castSite ι _ _ Δ)

end Shift

section Response

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

open Classical in
/-- **The shift** `𝔥_Y(s; P, 𝒜) = (𝐇(s; B′_Y), j(s; B′_Y))|_{Bd(Y)}` (II-51-35, L39425–39433):
the decoupled response `decoupledResponse` and current `decoupledCurrent` of `shiftResponseMaps`
at `shiftPropagators` and the datum `shiftRowDatum` (`B′_Y`, II-51-33), read back on the bare
torus of the step (`innerExtend`, `castLink`) on the links meeting the sites of `Y` (reading (b)),
zero elsewhere; `0` when `π[M]` has no cube (reading (e)). A term of YM3-C's
`ShiftFamily ι n D N K k` (`Region → Triple → NonpivotField → (Cubes → ℂ) → Form × Form`). -/
noncomputable def responseShift (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    (χ : ℝ → ℝ) (𝔐d : ℕ) (rX rA : ℝ) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1))))
    (s : Cubes ι D.L N K D.M k → ℂ) :
    Form ι n (BareSite ι D.L N K) × Form ι n (BareSite ι D.L N K) :=
  if h : cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.M D.L k = 0 then 0 else
    haveI : NeZero (cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.M D.L k) := ⟨h⟩
    (fun l ↦ if l.Meets (Pi.single · 1) ↑(regionSites D.L N K D.M k Y) then
        innerExtend n (Pi.single · 1) (constantFrame ι D.L (towerSize D.L N (K - k)) k 0)
          ((shiftResponseMaps D N K k Y P).decoupledResponse
            (shiftPropagators D N K k χ 𝔐d Y P s) rX rA (shiftRowDatum D N K k Y P 𝒜))
          (castLink _ _ l) else 0,
      fun l ↦ if l.Meets (Pi.single · 1) ↑(regionSites D.L N K D.M k Y) then
        innerExtend n (Pi.single · 1) (constantFrame ι D.L (towerSize D.L N (K - k)) k 0)
          ((shiftResponseMaps D N K k Y P).decoupledCurrent
            (shiftPropagators D N K k χ 𝔐d Y P s) rX rA (shiftRowDatum D N K k Y P 𝒜))
          (castLink _ _ l) else 0)

end Response

end LatticeGauge.LargeField
