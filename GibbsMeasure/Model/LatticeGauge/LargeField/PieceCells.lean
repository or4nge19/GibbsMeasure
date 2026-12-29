/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.InductiveClass
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Tree

/-!
# The natural cubes, pieces, cells and hulls of the local multiplier trees

`YM3/YM3_main.tex` @5d883a6 (YM3): the natural cubes `𝖰_n^♮` of def:natural-regular-pair
(L20629–20680), the pieces of def:regular-pieces (L20714–20800), and the cells, enlargements,
carriers and hulls of prop:local-multiplier-trees (L30659–30724) and of the decoupling parameters
(L32374–32388, L32453–32462), on the bare torus `(ℤ/L^K N)^ι` (`towerSize`) with regions
`Ω : ℕ → Finset` of bare sites, `Ω n` the source's `Ω_n` (as in `retainedBonds`).

* `LevelBox ι L N K 𝔐`: a cube of `side` `𝔐`-cubes of level `n` per direction with corner
  `corner` (bare side `side · 𝔐 L^n`), its labels (`corner + {0, …, side - 1}^ι`, as `FitsIn`) and
  bare sites (`cubeSites`); `LevelBox.widen r` is the concentric cube of side `s(q) + 2 r 𝔐 ξ_n`.
* `LevelBox.IsNatural Ω t`: `q ∈ 𝖰^♮ = ⋃_{n ≤ t} 𝖰_n^♮`; `LevelBox.plus Ω₀ r`: `q^{+r}`.
* `IsCubeCell Ω t r X`: a cell — a nonempty family of at most `r` natural cubes connected by common
  points; `cubeCellCarrier Ω₀ X = X^♮ = ⋃_{q ∈ X} q^{+5}`; `cubeCellHull X = X^⊞`;
  `InteriorsMeet X Y`: `X° ∩ Y° ≠ ∅`, the overlap relation of `Parametrix.TreeWalk.IsTreeWalk`.
* `CubeLabel ι L N K 𝔐`: a cube `κ ∈ 𝒞_n` (an `𝔐`-cube of level `n`), its enlargements `κ^{[r]}`
  (integer `r`); `CubeLabel.IsDeep`, `IsBuffer` (the cubes of `Deep_n`, `Buf_n`), `IsPiece`
  (`κ ∈ 𝒫_n`), `IsBufferPiece`, `IsBoundaryPiece`.
* `pieceCell Ω t κ = X(κ)`, `pieceNeighbours Ω t κ = 𝒩(κ)`, `pieceCell₂ Ω t κ = X^{(2)}(κ)`.
* `partitionCubes L N K w t H`: the cubes of the standard partition `π[𝗐]` (bare side `𝗐 L^t`,
  the level-`t` unit `ξ_t = 1`) meeting a set of sites; `𝖯(ω)` at the hull of `ω`.

## The source reading (bare units)

As in `SeparatedTower`: a bare site stands for its closed unit cell (walls at half-integers,
L13710); regions and cubes are closed cube unions with the carrier's corner partitions (for `L`
odd one translate of the centred family). Hence two closed cube unions meet iff two of their sites
are at torus sup distance `≤ 1`; their interiors meet iff they share a site; "distance from
`Ω_nᶜ` less than `2 s_n`" reads `d ≤ 2 𝔐 L^n` for the torus sup distance `d` of a site of the cube
and a site outside `Ω_n` (cells at distance `d - 1`); `𝓛_n = Ω_n ∖ Ω_{n+1}` as a cube union
(L13719). Intersections of regions are cube-wise (L30722–30724): `𝒩(κ)` asks for a common bare
site of `Ω₀`, `κ^{[1]}` and `κ'^{[1]}`.

Witnesses: `LevelBox.isNatural_of_eq_univ`, `isCubeCell_singleton`, `CubeLabel.isPiece_of_eq_univ`,
`CubeLabel.isBoundaryPiece_of_eq_univ` (the one-layer region `Ω₀ = univ`, `Ω₁ = ∅`). The two
carriers of the source agree: `LevelBox.plus_eq_inter` (`q^{+r} = Ω₀ ∩ (q widened by r)` when `Ω₀`
is a union of bare `𝔐`-cubes, so `X^♮ = Ω₀ ∩ X^⊞`, L30672 vs L32379–32380).

Not proved here (Divergences row YM3-STEP-PROGRAMME [LOCAL-TREES]): lem:piece-geometry
(L21012–21240: `κ^{[2]} ⊂ 𝓛_n ∪ 𝓛_{n+1}`, the overlap bound `N_G`), that `X(κ)`, `X^{(2)}(κ)` are
cells with at most `27`, `27N` cubes (L30703–30716), and the cell-neighbour bound `n_1(L, r_w)`.
The weighted lengths `d^{tr}(ω; y, z)`, `D_ω(y, z)` (L30684–30686, L32381–32383) are not defined
here: they need the continuum weighted length of the source's segment unions.
-/

@[expose] public section

open Finset Parametrix

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Cubes of `𝔐`-cubes -/

/-- **A cube of `𝔐`-cubes of one level** (YM3 L20630–20631, "embedded compact cubes which are
unions of `𝔐`-cubes at level `n`"): `side` cubes of `𝒞_n` per direction from the cube `corner`, on
the bare torus `(ℤ/L^K N)^ι`, of bare side `side · 𝔐 L^n`. -/
structure LevelBox (ι : Type*) (L N K 𝔐 : ℕ) where
  /-- The level `n` of the `𝔐`-cubes. -/
  level : ℕ
  /-- The cube of `𝒞_n` at the corner. -/
  corner : ι → ZMod (cubeCount (towerSize L N K) 𝔐 L level)
  /-- The number of `𝔐`-cubes per direction. -/
  side : ℕ

namespace LevelBox

variable {L N K 𝔐 : ℕ}

/-- The labels `corner + {0, …, side - 1}^ι` of the `𝔐`-cubes of the box (as in `FitsIn`). -/
def labels (q : LevelBox ι L N K 𝔐) :
    Set (ι → ZMod (cubeCount (towerSize L N K) 𝔐 L q.level)) :=
  {c | ∀ μ, (c μ - q.corner μ).val < q.side}

/-- The bare sites of the box: the sites of its `𝔐`-cubes (bare side `𝔐 L^n`). -/
def sites (q : LevelBox ι L N K 𝔐) : Set (ι → ZMod (towerSize L N K)) :=
  cubeSites (𝔐 * L ^ q.level) (cubeCount (towerSize L N K) 𝔐 L q.level) q.labels

/-- **The concentric cube** of side `s(q) + 2 r 𝔐 ξ_n` (YM3 L30665–30666): corner `corner - r`,
side `side + 2 r`. At `side = 1` it is `κ^{[r]}` (side `(1 + 2r) s_n`, L20721–20722). -/
def widen (r : ℕ) (q : LevelBox ι L N K 𝔐) : LevelBox ι L N K 𝔐 :=
  ⟨q.level, fun μ ↦ q.corner μ - r, q.side + 2 * r⟩

variable (L N K 𝔐) in
/-- **The bare `𝔐`-cube** of a site (level `0`, one cube). -/
def bareCube (x : ι → ZMod (towerSize L N K)) : LevelBox ι L N K 𝔐 :=
  ⟨0, cubeIndex (𝔐 * L ^ 0) (cubeCount (towerSize L N K) 𝔐 L 0) x, 1⟩

/-- **The enlargement** `q^{+r}` (YM3 L30663–30666): the union of the bare `𝔐`-cubes contained
both in `Ω₀` and in the concentric cube of side `s(q) + 2 r 𝔐 ξ_n` (a site lies in exactly its own
bare cube, `mem_sites_bareCube`). -/
def plus (Ω₀ : Finset (ι → ZMod (towerSize L N K))) (r : ℕ) (q : LevelBox ι L N K 𝔐) :
    Set (ι → ZMod (towerSize L N K)) :=
  {x | (bareCube L N K 𝔐 x).sites ⊆ ↑Ω₀ ∧ (bareCube L N K 𝔐 x).sites ⊆ (q.widen r).sites}

omit [Fintype ι] [DecidableEq ι] in
theorem mem_sites_bareCube (x : ι → ZMod (towerSize L N K)) :
    x ∈ (bareCube L N K 𝔐 x).sites := by
  intro μ
  change (cubeIndex (𝔐 * L ^ 0) (cubeCount (towerSize L N K) 𝔐 L 0) x μ -
    cubeIndex (𝔐 * L ^ 0) (cubeCount (towerSize L N K) 𝔐 L 0) x μ).val < 1
  rw [sub_self, ZMod.val_zero]
  exact Nat.one_pos

omit [Fintype ι] [DecidableEq ι] in
/-- **The two carriers agree** (YM3 L30663–30672 vs L32376–32381): when `Ω₀` is a union of bare
`𝔐`-cubes and `𝔐` divides the torus side, `q^{+r} = Ω₀ ∩ (q widened by r)`; so the carrier
`X^♮ = ⋃ q^{+5}` of prop:local-multiplier-trees is `Ω₀ ∩ X^⊞`, the carrier of
sec:decoupled-response. -/
theorem plus_eq_inter [NeZero L] [NeZero N] {Ω₀ : Finset (ι → ZMod (towerSize L N K))}
    (h𝔐 : 𝔐 ∣ towerSize L N K) (hΩ : ∀ x ∈ Ω₀, (bareCube L N K 𝔐 x).sites ⊆ ↑Ω₀) (r : ℕ)
    (q : LevelBox ι L N K 𝔐) : q.plus Ω₀ r = ↑Ω₀ ∩ (q.widen r).sites := by
  ext x
  refine ⟨fun h ↦ ⟨h.1 (mem_sites_bareCube x), h.2 (mem_sites_bareCube x)⟩,
    fun h ↦ ⟨hΩ x h.1, fun y hy ↦ ?_⟩⟩
  have hlt : ∀ z : ZMod (towerSize L N K), z.val / 𝔐 < cubeCount (towerSize L N K) 𝔐 L 0 := by
    intro z
    simp only [cubeCount, pow_zero, mul_one]
    exact Nat.div_lt_div_of_lt_of_dvd h𝔐 (ZMod.val_lt z)
  have key : cubeIndex (𝔐 * L ^ q.level) (cubeCount (towerSize L N K) 𝔐 L q.level) y =
      cubeIndex (𝔐 * L ^ q.level) (cubeCount (towerSize L N K) 𝔐 L q.level) x := by
    funext μ
    have h0 : (cubeIndex (𝔐 * L ^ 0) (cubeCount (towerSize L N K) 𝔐 L 0) y μ -
        cubeIndex (𝔐 * L ^ 0) (cubeCount (towerSize L N K) 𝔐 L 0) x μ).val < 1 := hy μ
    have h1 := sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (Nat.lt_one_iff.1 h0))
    simp only [cubeIndex, pow_zero, mul_one] at h1
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _), Nat.mod_eq_of_lt (hlt _)] at h1
    simp only [cubeIndex]
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1]
  change cubeIndex (𝔐 * L ^ q.level) (cubeCount (towerSize L N K) 𝔐 L q.level) y ∈
    (q.widen r).labels
  rw [key]
  exact h.2

/-- **The natural cubes** `𝖰^♮ = ⋃_{n ≤ t} 𝖰_n^♮` (def:natural-regular-pair, L20630–20633): the
embedded compact cubes which are unions of `𝔐`-cubes at level `n ≤ t`, of side at most
`12 𝔐 ξ_n`, lying in `𝓛_n ∪ 𝓛_{n+1}` (`𝓛_n = Ω_n ∖ Ω_{n+1}`, L13719); "there is no requirement
that such a cube meet `𝓛_n`". Embedded: at most `cubeCount` cubes per direction. -/
def IsNatural (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t : ℕ)
    (q : LevelBox ι L N K 𝔐) : Prop :=
  q.level ≤ t ∧ 1 ≤ q.side ∧ q.side ≤ 12 ∧ q.side ≤ cubeCount (towerSize L N K) 𝔐 L q.level ∧
    ∀ x ∈ q.sites, (x ∈ Ω q.level ∧ x ∉ Ω (q.level + 1)) ∨
      (x ∈ Ω (q.level + 1) ∧ x ∉ Ω (q.level + 2))

/-- **Two cubes share a point** (closed cube unions: two sites at torus sup distance `≤ 1`). -/
def Touches (q q' : LevelBox ι L N K 𝔐) : Prop :=
  ∃ x ∈ q.sites, ∃ y ∈ q'.sites, ZMod.torusSupDist x y ≤ 1

/-- **Witness of `IsNatural`**: on the one-layer region `Ω₀ = univ`, `Ω_n = ∅` (`n ≥ 1`), `t = 0`,
every bare `𝔐`-cube is natural. -/
theorem isNatural_of_eq_univ [NeZero L] [NeZero N]
    (h1 : 1 ≤ cubeCount (towerSize L N K) 𝔐 L 0)
    (c : ι → ZMod (cubeCount (towerSize L N K) 𝔐 L 0)) :
    (⟨0, c, 1⟩ : LevelBox ι L N K 𝔐).IsNatural (fun n ↦ if n = 0 then univ else ∅) 0 :=
  ⟨le_rfl, le_rfl, by norm_num, h1, fun _ _ ↦ Or.inl ⟨by simp, by simp⟩⟩

end LevelBox

/-! ### Cells, carriers and hulls -/

section Cells

variable {L N K 𝔐 : ℕ}

/-- The union `X` of the cubes of a family (YM3 L30668: "its union is also denoted by `X`"). -/
def unionSites (X : Set (LevelBox ι L N K 𝔐)) : Set (ι → ZMod (towerSize L N K)) :=
  ⋃ q ∈ X, q.sites

/-- **A cell** (YM3 L30667–30670): a nonempty family of at most `r` cubes of `𝖰^♮`, connected by
common points. The family is part of the cell. -/
def IsCubeCell (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t r : ℕ)
    (X : Set (LevelBox ι L N K 𝔐)) : Prop :=
  X.Nonempty ∧ X.Finite ∧ X.ncard ≤ r ∧ (∀ q ∈ X, q.IsNatural Ω t) ∧
    ∀ q ∈ X, ∀ q' ∈ X, Relation.ReflTransGen (fun a b ↦ a ∈ X ∧ b ∈ X ∧ a.Touches b) q q'

/-- **The overlap relation** `X° ∩ Y° ≠ ∅` of the cells of a tree walk (YM3 L30680): the unions
share a site. -/
def InteriorsMeet (X Y : Set (LevelBox ι L N K 𝔐)) : Prop :=
  (unionSites X ∩ unionSites Y).Nonempty

/-- **The carrier** `X^♮ = ⋃_{q ∈ X} q^{+5}` of a cell (YM3 L30671–30672). -/
def cubeCellCarrier (Ω₀ : Finset (ι → ZMod (towerSize L N K))) (X : Set (LevelBox ι L N K 𝔐)) :
    Set (ι → ZMod (towerSize L N K)) :=
  ⋃ q ∈ X, q.plus Ω₀ 5

/-- **The hull** `X^⊞ = ⋃_{q ∈ X} {x : dist_∞(x, q) ≤ 5 𝔐 ξ_{n(q)}}` of a cell (YM3 L32376–32378):
the concentric cubes of side `s(q) + 10 𝔐 ξ_n`. The hull of a tree walk `ω` is
`ω.carrier cubeCellHull`, its carrier `[ω] = Ω₀ ∩` hull (L32379–32381). -/
def cubeCellHull (X : Set (LevelBox ι L N K 𝔐)) : Set (ι → ZMod (towerSize L N K)) :=
  ⋃ q ∈ X, (q.widen 5).sites

omit [DecidableEq ι] in
/-- **Witness of `IsCubeCell`**: one natural cube is a cell. -/
theorem isCubeCell_singleton {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {t r : ℕ}
    {q : LevelBox ι L N K 𝔐} (hq : q.IsNatural Ω t) (hr : 1 ≤ r) : IsCubeCell Ω t r {q} := by
  refine ⟨Set.singleton_nonempty q, Set.finite_singleton q, by simpa using hr, ?_, ?_⟩
  · rintro q' rfl
    exact hq
  · rintro a rfl b rfl
    exact Relation.ReflTransGen.refl

end Cells

/-! ### Pieces -/

/-- **A cube of `𝒞_n`** (YM3 L20719–20720): an `𝔐`-cube of level `n` (bare side `𝔐 L^n`), the
data of a piece `κ` of size `n` (def:regular-pieces). -/
structure CubeLabel (ι : Type*) (L N K 𝔐 : ℕ) where
  /-- The level `n`; for a piece, its size `n(κ)`. -/
  level : ℕ
  /-- The cube of `𝒞_n`. -/
  cube : ι → ZMod (cubeCount (towerSize L N K) 𝔐 L level)

namespace CubeLabel

variable {L N K 𝔐 : ℕ}

/-- The cube `κ` as a cube of `𝔐`-cubes of its level. -/
def box (κ : CubeLabel ι L N K 𝔐) : LevelBox ι L N K 𝔐 :=
  ⟨κ.level, κ.cube, 1⟩

/-- **The enlargement** `κ^{[r]}` (YM3 L20721–20722), integer `r`: the concentric cube of side
`(1 + 2r) s_n`. -/
def enlarge (r : ℕ) (κ : CubeLabel ι L N K 𝔐) : LevelBox ι L N K 𝔐 :=
  κ.box.widen r

variable (L N K 𝔐) in
/-- The cube of `𝒞_n` containing a bare site. -/
def ofSite (n : ℕ) (x : ι → ZMod (towerSize L N K)) : CubeLabel ι L N K 𝔐 :=
  ⟨n, cubeIndex (𝔐 * L ^ n) (cubeCount (towerSize L N K) 𝔐 L n) x⟩

/-- **A cube of `𝒞_n` contained in the layer** `𝓛_n = Ω_n ∖ Ω_{n+1}` (YM3 L20741–20742). -/
def IsLayer (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (κ : CubeLabel ι L N K 𝔐) : Prop :=
  ∀ x ∈ κ.box.sites, x ∈ Ω κ.level ∧ x ∉ Ω (κ.level + 1)

/-- **A cube of `Buf_n`** (YM3 L20741–20744), `1 ≤ n ≤ t`: a cube of `𝒞_n` in `𝓛_n` at distance
less than `2 s_n` from `Ω_nᶜ` (cells: some site at torus sup distance `≤ 2 𝔐 L^n` from a site
outside `Ω_n`). `Buf_{t+1} = ∅`. -/
def IsBuffer (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t : ℕ) (κ : CubeLabel ι L N K 𝔐) :
    Prop :=
  1 ≤ κ.level ∧ κ.level ≤ t ∧ κ.IsLayer Ω ∧
    ∃ x ∈ κ.box.sites, ∃ z, z ∉ Ω κ.level ∧ ZMod.torusSupDist x z ≤ 2 * (𝔐 * L ^ κ.level)

/-- **A cube of `Deep_n`** (YM3 L20741–20744): `Deep_0 = 𝓛_0`; for `1 ≤ n ≤ t`, a cube of `𝒞_n`
in `𝓛_n` at distance at least `2 s_n` from `Ω_nᶜ` (every site at torus sup distance
`≥ 2 𝔐 L^n + 1` from every site outside `Ω_n`; `dist(·, ∅) = ∞`). -/
def IsDeep (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t : ℕ) (κ : CubeLabel ι L N K 𝔐) :
    Prop :=
  κ.IsLayer Ω ∧ (κ.level = 0 ∨ (κ.level ≤ t ∧ ∀ x ∈ κ.box.sites, ∀ z, z ∉ Ω κ.level →
    2 * (𝔐 * L ^ κ.level) + 1 ≤ ZMod.torusSupDist x z))

/-- **A piece** `κ ∈ 𝒫 = ⋃_{n ≤ t} 𝒫_n` (def:regular-pieces, L20745–20748): a cube of `𝒞_n`,
`n ≤ t`, contained in `Deep_n ∪ Buf_{n+1}` (every site in a cube of `Deep_n` or of `Buf_{n+1}`). -/
def IsPiece (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t : ℕ) (κ : CubeLabel ι L N K 𝔐) :
    Prop :=
  κ.level ≤ t ∧ ∀ x ∈ κ.box.sites, (ofSite L N K 𝔐 κ.level x).IsDeep Ω t ∨
    (ofSite L N K 𝔐 (κ.level + 1) x).IsBuffer Ω t

/-- **A buffer piece** (YM3 L30691–30693): a piece contained in `Buf_{n+1}`. -/
def IsBufferPiece (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t : ℕ)
    (κ : CubeLabel ι L N K 𝔐) : Prop :=
  κ.IsPiece Ω t ∧ ∀ x ∈ κ.box.sites, (ofSite L N K 𝔐 (κ.level + 1) x).IsBuffer Ω t

/-- **A boundary piece** (YM3 L20756–20758): a size-zero piece with `κ^{[2]} ∩ Ω₁ = ∅`. All other
pieces are regular. -/
def IsBoundaryPiece (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t : ℕ)
    (κ : CubeLabel ι L N K 𝔐) : Prop :=
  κ.IsPiece Ω t ∧ κ.level = 0 ∧ ∀ x ∈ (κ.enlarge 2).sites, x ∉ Ω 1

/-- **Witness of `IsPiece`**: on the one-layer region `Ω₀ = univ`, `Ω_n = ∅` (`n ≥ 1`), `t = 0`,
every bare `𝔐`-cube is a piece. -/
theorem isPiece_of_eq_univ [NeZero L] [NeZero N]
    (c : ι → ZMod (cubeCount (towerSize L N K) 𝔐 L 0)) :
    (⟨0, c⟩ : CubeLabel ι L N K 𝔐).IsPiece (fun n ↦ if n = 0 then univ else ∅) 0 :=
  ⟨le_rfl, fun _ _ ↦ Or.inl ⟨fun _ _ ↦ ⟨by simp [ofSite], by simp [ofSite]⟩, Or.inl rfl⟩⟩

/-- **Witness of `IsBoundaryPiece`**: on the one-layer region every bare `𝔐`-cube is a boundary
piece. -/
theorem isBoundaryPiece_of_eq_univ [NeZero L] [NeZero N]
    (c : ι → ZMod (cubeCount (towerSize L N K) 𝔐 L 0)) :
    (⟨0, c⟩ : CubeLabel ι L N K 𝔐).IsBoundaryPiece (fun n ↦ if n = 0 then univ else ∅) 0 :=
  ⟨isPiece_of_eq_univ c, rfl, fun _ _ ↦ by simp⟩

end CubeLabel

section PieceCells

variable {L N K 𝔐 : ℕ}

open Classical in
/-- **The cell** `X(κ)` of a piece of size `n` (YM3 L30690–30696): `{κ^{[1]}}` for a regular deep
piece; `{κ^{[1]}, κ̂}` for a buffer piece, `κ̂` its containing cube at level `n + 1`; the bare
`𝔐`-cubes contained in `κ^{[1]} ∩ Ω₀` for a boundary piece. -/
noncomputable def pieceCell (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t : ℕ)
    (κ : CubeLabel ι L N K 𝔐) : Set (LevelBox ι L N K 𝔐) :=
  if κ.IsBoundaryPiece Ω t then
    {q | q.level = 0 ∧ q.side = 1 ∧ q.sites ⊆ (κ.enlarge 1).sites ∩ ↑(Ω 0)}
  else if κ.IsBufferPiece Ω t then
    insert (κ.enlarge 1) {q | q.level = κ.level + 1 ∧ q.side = 1 ∧ κ.box.sites ⊆ q.sites}
  else {κ.enlarge 1}

/-- **The neighbours** `𝒩(κ)` (YM3 L30697–30699): the pieces `κ'` for which
`κ'^{[1]} ∩ κ^{[1]} ∩ Ω₀` has nonempty interior (cube-wise: a common bare site). -/
def pieceNeighbours (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t : ℕ)
    (κ : CubeLabel ι L N K 𝔐) : Set (CubeLabel ι L N K 𝔐) :=
  {κ' | κ'.IsPiece Ω t ∧ ∃ x ∈ Ω 0, x ∈ (κ'.enlarge 1).sites ∧ x ∈ (κ.enlarge 1).sites}

/-- **The doubled cell** `X^{(2)}(κ) = ⋃_{κ' ∈ 𝒩(κ)} X(κ')` (YM3 L30699–30702), the union of the
families. -/
noncomputable def pieceCell₂ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t : ℕ)
    (κ : CubeLabel ι L N K 𝔐) : Set (LevelBox ι L N K 𝔐) :=
  ⋃ κ' ∈ pieceNeighbours Ω t κ, pieceCell Ω t κ'

omit [DecidableEq ι] in
/-- **The cell of a boundary piece** is its bare `𝔐`-cubes in `κ^{[1]} ∩ Ω₀`. -/
theorem pieceCell_of_isBoundaryPiece {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {t : ℕ}
    {κ : CubeLabel ι L N K 𝔐} (h : κ.IsBoundaryPiece Ω t) :
    pieceCell Ω t κ = {q | q.level = 0 ∧ q.side = 1 ∧ q.sites ⊆ (κ.enlarge 1).sites ∩ ↑(Ω 0)} := by
  classical
  simp only [pieceCell, h, ite_true]

end PieceCells

/-! ### The standard partition -/

/-- **The partition cubes meeting a set of sites** (YM3 L32453–32459: `𝖯(ω)` is the cubes of the
standard partition `𝖯 = π[𝗐]` meeting the hull of `ω`): the cubes `Δ` of bare side `w L^t` (the
physical width `w = 𝗐` in the level-`t` unit `ξ_t = 1`, rs113's `ParameterCube` at `t = K`)
with a site at torus sup distance `≤ 1` from a site of `H` (closed sets meet). -/
noncomputable def partitionCubes (L N K w t : ℕ) [NeZero (cubeCount (towerSize L N K) w L t)]
    (H : Set (ι → ZMod (towerSize L N K))) :
    Finset (ι → ZMod (cubeCount (towerSize L N K) w L t)) := by
  classical
  exact univ.filter fun Δ ↦
    ∃ x, cubeIndex (w * L ^ t) (cubeCount (towerSize L N K) w L t) x = Δ ∧
      ∃ y ∈ H, ZMod.torusSupDist x y ≤ 1

end LatticeGauge.LargeField
