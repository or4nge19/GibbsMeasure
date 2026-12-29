/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepInterface
public import GibbsMeasure.Model.LatticeGauge.CouplingIncrement
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Hodge

/-!
# The localised Hessian of a pointed family of the infinite lattice

YM3_main (ethanwsussman/Yang--Mills-LLM-experiment, `YM3/YM3_main.tex` at `5d883a6`) reads the
quadratic coefficient of a pointed family `Ê` of the infinite lattice `ℤ³` at level `j` from the
second derivative of its trivial-pair reading (L42672–42747, (II-56-15)). In level-`j` units the
coarse lattice has spacing one, the bare (fine) lattice spacing `ξ = L^{-j}`, and a cube of the
localisation partition has side `M`, that is `M L^j` fine units (L34975–34979, L42636–42638).

* `centredCubeSites S q`: the fine sites of the centred cube `q` of side `S` (fine units), the
  cubes of the standard partition being centred at the sites of `S ℤ^ι` (L13710–13711).
* `incidentFineLinks L M j X`: the positive fine links incident to the lifted domain `X` (a finite
  set of cubes of side `M`), the bonds `Bd(X)` on which the pairs of `𝔙(X)` live (L42678–42682).
* `IncidentPairSpace L M j X`: the space `𝔙(X)` of independent pairs `v = (A, 𝐉)` of `𝔤^c`-valued
  forms on those links (L42678–42682), a finite-dimensional complex space.
* `trivialPairChart L M j X v`: the trivial-pair chart `P[v] = (I, A, 𝐉)`, read as the existing pair
  `(exp (i η_j A), 𝐉)`, `η_j = L^{-j}` (L42684, L37150–37160), the forms extended by zero.
* `responsePair L M j X H B`: `𝔥_X B = ((𝖧 B)|_{Bd X}, (Dᵀ D 𝖧 B)|_{Bd X})` (L42724–42728), with the
  fine curl `D = ξ⁻¹ d` and its transpose for the `ξ³`-weighted pairings, `Dᵀ D = ξ⁻² d* d`
  (L42636–42645), `d`, `d*` the cubical coboundary and codifferential.
* `localizedHessianOfPointed L M j E H b`: the localised family of second variations
  `Q(X, z, c, c') = (#κ)⁻¹ ∑_a Re D² ê_{X, z - h_M}(0)[𝔥_X(t_a δ_c), 𝔥_X(t_a δ_{c'})]`
  ((II-56-15) with the colour average `1/3` of the Pauli basis at `#κ = 3`, rs113 (7.1)), zero
  off the domains `X ∋ cubeOf M z` connected through walls. The reindexing `z ↦ z - h_M`,
  `h_M = ⌊M/2⌋`, aligns the centred source owner with the host corner owner `cubeOf M z`
  (rs113 (7.1a)); bonds and fields are not translated.

The derivative is taken on the finite space `𝔙(X)`, never on the infinite product. The free
response `𝖧` (L42646–42672) is an input here: it is the free Landau response of the background
lane, and `localizedHessianOfPointed` is generic in it. The identification of `Q`'s second moment
with `𝖼𝖿(Ê)` (II-129-75, II-56-18) and the reality of `Q` are owed theorems.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-! ### The incident fine links of a lifted domain -/

/-- **The fine sites of a centred cube**: for the cube label `q` of side `S` (fine units), the sites
`u` with `S q_μ - ⌊S/2⌋ ≤ u_μ < S q_μ + S - ⌊S/2⌋` (rs113 §9.1). The standard partition is centred
at the sites of `S ℤ^ι` (YM3_main L13710–13711); for odd `S` these are the sites of the closed cube
of side `S` centred at `S q`. -/
def centredCubeSites (S : ℕ) (q : ι → ℤ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun μ ↦
    Finset.Ico ((S : ℤ) * q μ - (S / 2 : ℕ)) ((S : ℤ) * q μ + S - (S / 2 : ℕ))

/-- **The positive fine links incident to a lifted domain** `Bd(X)` (YM3_main L42678–42682): the
links `(u, μ)` and `(u - e_μ, μ)` at the fine sites `u` of the cubes of `X` (side `M L^j` in fine
units, centred). -/
def incidentFineLinks (L M j : ℕ) (X : Finset (ι → ℤ)) : Finset (LatticeLink (ι → ℤ) ι) :=
  (X.biUnion (centredCubeSites (M * L ^ j))).biUnion fun u ↦
    Finset.univ.biUnion fun μ ↦ {⟨u, μ⟩, ⟨u - Pi.single μ 1, μ⟩}

variable (n) in
/-- **The independent pairs on the incident fine links** `𝔙(X)` (YM3_main L42678–42682): pairs
`v = (A, 𝐉)` of `𝔤^c`-valued forms on `Bd(X)`. -/
abbrev IncidentPairSpace (L M j : ℕ) (X : Finset (ι → ℤ)) : Type _ :=
  (↥(incidentFineLinks (ι := ι) L M j X) → tracelessSubmodule n) ×
    (↥(incidentFineLinks (ι := ι) L M j X) → tracelessSubmodule n)

/-- **The trivial-pair chart** `P[v] = (I, A, 𝐉)` (YM3_main L42684), read as the existing pair
`(exp (i η_j A), 𝐉)` with `η_j = L^{-j}` (L37150–37160, L3103): the existing `pairTwist` of the
forms extended by zero off `Bd(X)`, at the trivial pair `(1, 0)`. -/
def trivialPairChart (L M j : ℕ) (X : Finset (ι → ℤ)) (v : IncidentPairSpace (ι := ι) n L M j X) :
    Pair ι n (ι → ℤ) :=
  pairTwist (tracelessSubmodule n)
    (((L : ℂ) ^ j)⁻¹ • (fun l ↦ if h : l ∈ incidentFineLinks L M j X then v.1 ⟨l, h⟩ else 0),
      fun l ↦ if h : l ∈ incidentFineLinks L M j X then v.2 ⟨l, h⟩ else 0) (1, 0)

/-- The chart at `v = 0` is the trivial pair `(1, 0)` (YM3_main L37307–37309: evaluation at
`𝟏` is evaluation at `(𝟏, 0)`). -/
theorem trivialPairChart_zero (L M j : ℕ) (X : Finset (ι → ℤ)) :
    trivialPairChart (n := n) L M j X 0 = (1, 0) := by
  ext l
  · simp [trivialPairChart, pairTwist, expUnit_zero]
  · simp [trivialPairChart, pairTwist]

/-- **The linear response pair** `𝔥_X B = ((𝖧 B)|_{Bd X}, (Dᵀ D 𝖧 B)|_{Bd X})` (YM3_main
L42724–42728). The fine curl is `D = ξ⁻¹ d` at spacing `ξ = L^{-j}`, and its transpose for the
`ξ³`-weighted pairings of bonds and plaquettes is `ξ⁻¹ d*` (L42636–42645), so
`Dᵀ D = L^{2j} d* d` with the cubical coboundary `d` and codifferential `d*`. -/
def responsePair (L M j : ℕ) (X : Finset (ι → ℤ))
    (H : (LatticeLink (ι → ℤ) ι → tracelessSubmodule n) → Form ι n (ι → ℤ))
    (B : LatticeLink (ι → ℤ) ι → tracelessSubmodule n) : IncidentPairSpace (ι := ι) n L M j X :=
  (fun l ↦ H B l, fun l ↦ ((L : ℂ) ^ (2 * j)) • CubicalCochain.codiff (fun μ ↦ Pi.single μ 1) 1
    (CubicalCochain.coboundary (fun μ ↦ Pi.single μ 1) 1
      (H B ∘ LatticeLink.equivCubicalCell.symm))
        (LatticeLink.equivCubicalCell (l : LatticeLink (ι → ℤ) ι)))

/-- The colour vector `t_a ∈ 𝔤^c` of a real basis vector of `𝔰𝔲(n)`-coordinates. -/
def colourVector (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (a : κ) :
    tracelessSubmodule n :=
  ⟨(b a : Matrix n n ℂ), LinearMap.mem_ker.2 (b a).2.2⟩

open Classical in
/-- **The localised Hessian of a pointed family** (YM3_main (II-56-15), L42730–42747; rs113 (7.1),
(7.1a)): `Q(X, z, c, c') = (#κ)⁻¹ ∑_a Re D² ê_{X, z - h_M}(0)[𝔥_X(t_a δ_c), 𝔥_X(t_a δ_{c'})]`,
`ê_{X, z}(v) = Ê(X, P[v], z)` the trivial-pair reading on `𝔙(X)`, `h_M = ⌊M/2⌋` in every
coordinate; zero unless `X` is a wall-connected domain containing `cubeOf M z`. The source colour
average is `1/3` over the Pauli basis (`#κ = 3`); the complex second derivative is taken before
the real part. -/
def localizedHessianOfPointed [Fintype κ] (L M j : ℕ)
    (E : Finset (ι → ℤ) → (ι → ℤ) → Pair ι n (ι → ℤ) → ℂ)
    (H : (LatticeLink (ι → ℤ) ι → tracelessSubmodule n) → Form ι n (ι → ℤ))
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) : LocalHessian ι :=
  fun X z c c' ↦
    if cubeOf M z ∈ X ∧ ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected then
      (Fintype.card κ : ℝ)⁻¹ * ∑ a, (fderiv ℂ (fderiv ℂ
        fun v : IncidentPairSpace (ι := ι) n L M j X ↦
          E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart L M j X v)) 0
          (responsePair L M j X H (Pi.single c (colourVector b a)))
          (responsePair L M j X H (Pi.single c' (colourVector b a)))).re
    else 0

/-- The localised Hessian vanishes off the wall-connected domains containing `cubeOf M z`. -/
theorem localizedHessianOfPointed_of_not [Fintype κ] {L M j : ℕ}
    {E : Finset (ι → ℤ) → (ι → ℤ) → Pair ι n (ι → ℤ) → ℂ}
    {H : (LatticeLink (ι → ℤ) ι → tracelessSubmodule n) → Form ι n (ι → ℤ)}
    {b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)} {X : Finset (ι → ℤ)} {z : ι → ℤ}
    (h : ¬(cubeOf M z ∈ X ∧
      ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected))
    (c c' : LatticeLink (ι → ℤ) ι) : localizedHessianOfPointed L M j E H b X z c c' = 0 := by
  simp only [localizedHessianOfPointed]
  exact ite_eq_right h

end LatticeGauge.LargeField
