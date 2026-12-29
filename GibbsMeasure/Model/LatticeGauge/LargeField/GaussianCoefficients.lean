/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RegionalForm
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalGaussianStructure
public import GibbsMeasure.Model.LatticeGauge.LargeField.MeshCutoff

/-!
# The connected coefficients, the resolvent strings and the local Gaussian data of a step

YM3_main.tex (upstream `5d883a6`), §"Local Gaussian fluctuation fields" (L37450–38083): at a step
`k → k + 1` (level-`k` units) the fluctuation form `𝖠` is split into connected coefficients `a_S`
over grain regions, its inverse square root into resolvent strings `r_ω` over mesh cubes, and one
parameter per coarse cube decouples both (II-38-15). This file defines them on the construction's
grain `w`, mesh `h` and clearance `r` (`ConstructionData.w`, `.h`, `.gaussianClearance`).

* `regionSites L N K s j Z`: the bare sites of a region of cubes of side `s` at level `j`
  (`domainSites` as a finite set); `coarseHull L N K M k F`: the coarse cubes containing a site of
  `F`, the hull `X(·)` of a figure (L37561–37562).
* `bondCubeNeighbourhood s Q r b`: the cubes of side `s` of the sites within sup distance `r` of an
  end point of `b`; `S_N(b)` is it at the coarse cubes (`normalizerNeighbourhood_eq`), `S₀(b)` at
  the grain cubes (`grainNeighbourhood`, L37670). For `r ≥ 1` these are the source's cubes at sup
  distance less than `r` from the segment of `b` on the continuum torus
  (`mem_bondCubeNeighbourhood_iff_exists_dist_lt`, NormalizerTorus; Divergences R4-1).
* `grainInnerLinks Y`: `Y⁻ = {b ∈ 𝔛 : S₀(b) ⊆ Y}` (L37670–37671); `grainForm β p Y`: `g_Y`, the
  kernel of the form of the maximal tower over the grain region `Y` (`regionalFormMatrix`)
  compressed to `Y⁻` and extended by zero (L37696–37698); `grainForm_empty`: `g_∅ = 0`.
* `connectedForm β p S`: `a_S = ∑_{Y ⊆ S} (-1)^{#S-#Y} g_Y` (II-29-11); `sum_connectedForm`:
  `∑_{S ⊆ Y} a_S = g_Y`; `grainHull S`: `X(S)`, the coarse hull of the figure `S^∼`
  (L38299–38301); `decoupledForm β p s`: `𝖠(s; p) = ∑_S ∏_{Δ ⊆ X(S)} s(Δ) a_S` (L37563–37568);
  `decoupledForm_one`: at `s = 1` it is `g` of the whole torus ("the whole-torus sum is `𝖠`",
  L37705).
* `meshStartLinks W`: `𝔛^▷⟨W⟩`, the nonpivot bonds whose initial point lies in the mesh region `W`
  (L37987–37988); `meshCutoffMatrix q`: the diagonal operator of the cutoff `h_□` (L37964–37970);
  `stringCoefficient β p ω`: `r_ω = π⁻¹ ∫_0^∞ μ^{-1/2} g_ω^μ dμ` (II-37-69) on the whole torus
  (`Y = 𝔛`, the full partial sum, `Y^□ = 𝔛^▷⟨□^∼⟩`, the condition `S^∼ ⊆ □^{∼2}` on sites);
  `stringFigure ω`: `F_ω = ⋃_i □_i^{∼2} ∪ ⋃_i S_i^∼` (L38056–38057), `stringHull ω` its hull;
  `decoupledRoot β p s`: `r(s; p) = ∑_ω ∏_{Δ ⊆ X(ω)} s(Δ) r_ω`.
* `localGaussian D N K k β R Z₀ P s`: the local Gaussian operators `(𝐂, 𝚪)` of II-38-15 at the
  level-`k` reading `p = p_{k}(P)` of a level-`(k + 1)` triple (II-38-12), rs113 §9 Lane C;
  `wholeGaussianCovariance`: `𝐂_* = 𝖠(p)^{-1}` on the nonpivot coordinates of the torus.

The definitions are total. The source's statements about them (Proposition II-30-49: support,
symmetry, decay of `a_S`; the resolvent estimate II-37-38 and the convergence of `∑_ω r_ω`;
Proposition II-38-61) are owed theorems.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-! ### Sites, hulls and bond neighbourhoods -/

section Geometry

variable {L N K : ℕ} [NeZero L] [NeZero N]

variable (L N K) in
/-- **The bare sites of a region of cubes** of side `s` (in level-`j` units) at level `j`: the
finite set of the sites of `domainSites`. -/
noncomputable def regionSites (s j : ℕ) (Z : Region ι L N K s j) : Finset (BareSite ι L N K) := by
  classical
  exact univ.filter (· ∈ domainSites (towerSize L N K) s L j Z)

/-- The empty region has no sites. -/
@[simp]
theorem regionSites_empty (s j : ℕ) :
    regionSites L N K s j (∅ : Region ι L N K s j) = ∅ := by
  simp [regionSites, domainSites, cubeSites]

variable (L N K) in
/-- **The coarse cube hull of a figure** (L37561–37562: "Their domains `X(S)` and `X(ω)` are the
coarse cube hulls of their figures"): the coarse cubes (level `k + 1`, side `L M` in level-`k`
units) containing a site of the figure `F`. -/
noncomputable def coarseHull (M k : ℕ) (F : Finset (BareSite ι L N K)) :
    Region ι L N K M (k + 1) :=
  F.image (cubeIndex (M * L ^ (k + 1)) (cubeCount (towerSize L N K) M L (k + 1)))

/-- **The cubes near a bond** ("the cubes at sup distance less than `r` from the segment of `b`",
Divergences R4-1): the cubes of side `s` (`cubeIndex s Q`) of the sites within lattice sup distance
`r` of an end point of `b`; for `r ≥ 1` and cubes tiling the torus, the source's set on the
continuum torus (`mem_bondCubeNeighbourhood_iff_exists_dist_lt`, NormalizerTorus). -/
noncomputable def bondCubeNeighbourhood {T : ℕ} [NeZero T] (s Q r : ℕ)
    (b : LatticeLink (ι → ZMod T) ι) : Finset (ι → ZMod Q) :=
  (univ.filter fun y ↦ ZMod.torusSupDist y b.site ≤ r ∨
      ZMod.torusSupDist y (b.site + Pi.single b.dir 1) ≤ r).image (cubeIndex s Q)

/-- **`S_N(b)` is the neighbourhood at the coarse cubes** (one object for the two clearance
neighbourhoods of the source, II-44 and L37670). -/
theorem normalizerNeighbourhood_eq {M k : ℕ} (r : ℕ)
    (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) :
    normalizerNeighbourhood L N K M k r b =
      bondCubeNeighbourhood (L * M) (cubeCount (towerSize L N K) M L (k + 1)) r b :=
  rfl

end Geometry

/-! ### The grain forms and the connected coefficients -/

section Grain

variable (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]

/-- **The grain neighbourhood of a bond** `S₀(b) = {σ : dist_∞(b, σ) < r}` (L37670): the grain cubes
(level `k`, side `w` in level-`k` units) near the level-`k` bond `b` at the clearance `r`
(`ConstructionData.gaussianClearance`), `bondCubeNeighbourhood` at the grain cubes; for `r ≥ 1` the
source's set on the continuum torus (`mem_grainNeighbourhood_iff_exists_dist_lt`). -/
noncomputable def grainNeighbourhood (b : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι) :
    Region ι D.L N K D.w k :=
  bondCubeNeighbourhood D.w (cubeCount (towerSize D.L N K) D.w D.L k) D.gaussianClearance b

/-- **The deep bonds of a grain region** `Y⁻ = {b ∈ 𝔛 : S₀(b) ⊆ Y}` (L37670–37671): the nonpivot
level-`k` bonds whose grain neighbourhood lies in `Y`. -/
noncomputable def grainInnerLinks (Y : Region ι D.L N K D.w k) :
    Finset (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι) :=
  univ.filter fun b ↦ grainNeighbourhood D N K k b ⊆ Y ∧ b ∉ levelPivotLinks D.L N K k

/-- **The regional form of a grain region** `g_Y` (L37666–37698): the kernel
`regionalFormMatrix` of the fluctuation form of the maximal separated tower over the bare sites of
`Y` (the construction's `𝔐`, `R₁ = L^{r₁'}`) at the level-`k` pair `p`, compressed to `Y⁻` and
extended by zero. -/
noncomputable def grainForm (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (p : Pair ι n (BareSite ι D.L N K)) (Y : Region ι D.L N K D.w k) :
    Matrix (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ) ℂ := fun i j ↦
  if i.1 ∈ grainInnerLinks D N K k Y ∧ j.1 ∈ grainInnerLinks D N K k Y then
    regionalFormMatrix D.L N K β k D.𝔐 (D.L ^ D.r₁') (regionSites D.L N K D.w k Y) p i j
  else 0

/-- **`g_∅ = 0`** (L37698: "and put `g_∅ = 0`"): the maximal tower over the empty region carries the
zero form (`regionalFormMatrix_empty`). -/
theorem grainForm_empty (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (p : Pair ι n (BareSite ι D.L N K)) : grainForm D N K k β p ∅ = 0 := by
  funext i j
  simp only [grainForm, regionSites_empty, regionalFormMatrix_empty]
  split_ifs <;> rfl

/-- **The connected coefficients of the form** `a_S = ∑_{Y ⊆ S} (-1)^{#S - #Y} g_Y` (II-29-11,
L37699–37702) over the grain regions `S`. -/
noncomputable def connectedForm (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (p : Pair ι n (BareSite ι D.L N K)) (S : Region ι D.L N K D.w k) :
    Matrix (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ) ℂ :=
  connectedCoefficient (grainForm D N K k β p) S

/-- **The inversion** `∑_{S ⊆ Y} a_S = g_Y` (L37702–37705). -/
theorem sum_connectedForm (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (p : Pair ι n (BareSite ι D.L N K)) (Y : Region ι D.L N K D.w k) :
    ∑ S ∈ Y.powerset, connectedForm D N K k β p S = grainForm D N K k β p Y :=
  sum_connectedCoefficient _ _

/-- **The hull of a connected coefficient** `X(S)` (L37561–37562, L38299–38301): the coarse hull of
its figure, the grain enlargement `S^∼` (`touchRegion`, one layer of grain cubes). -/
noncomputable def grainHull (S : Region ι D.L N K D.w k) : Region ι D.L N K D.M (k + 1) :=
  coarseHull D.L N K D.M k (regionSites D.L N K D.w k (touchRegion D.L N K D.w k S))

/-- **The decoupled form** `𝖠(s; p) = ∑_S ∏_{Δ ⊆ X(S)} s(Δ) a_S[p]` (L37563–37568) at the parameters
`s` of the coarse cubes. -/
noncomputable def decoupledForm (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (p : Pair ι n (BareSite ι D.L N K)) (s : Cubes ι D.L N K D.M (k + 1) → ℂ) :
    Matrix (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ) ℂ :=
  decoupledSum (grainHull D N K k) (connectedForm D N K k β p) s

/-- **At `s = 1` the decoupled form is the whole-torus form** (L37705: "In particular the
whole-torus sum is `𝖠`"): `𝖠(1; p) = ∑_S a_S = g` of the whole torus. -/
theorem decoupledForm_one [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (p : Pair ι n (BareSite ι D.L N K)) :
    decoupledForm D N K k β p 1 = grainForm D N K k β p univ := by
  rw [decoupledForm, decoupledSum_one, tsum_fintype, ← sum_connectedForm, powerset_univ]

end Grain

/-! ### The mesh cutoffs and the resolvent strings -/

section Mesh

variable (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N] [Fintype κ]
  [DecidableEq κ]

/-- **The bonds starting in a mesh region** `𝔛^▷⟨W⟩` (L37987–37988: "both orientations of those
positive bonds whose initial point lies in `W`"): the positive nonpivot level-`k` bonds whose
initial point lies in a mesh cube of `W` (level `k`, side `h` in level-`k` units). -/
noncomputable def meshStartLinks (W : Region ι D.L N K D.h k) :
    Finset (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι) :=
  univ.filter fun b ↦ cubeIndex D.h (cubeCount (towerSize D.L N K) D.h D.L k) b.site ∈ W ∧
    b ∉ levelPivotLinks D.L N K k

/-- **The cutoff operator of a mesh cube** (L37964–37970): the diagonal operator of the cutoff
`h_□(b)` (`meshCutoff` of the level-`k` torus, `cubeCount` mesh cubes per direction) on the
level-`k` bonds and colours. -/
noncomputable def meshCutoffMatrix (q : Cubes ι D.L N K D.h k) :
    Matrix (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ) ℂ :=
  Matrix.diagonal fun i ↦ ((meshCutoff (towerSize D.L N (K - k)) D.h
    (cubeCount (towerSize D.L N K) D.h D.L k) q i.1 : ℝ) : ℂ)

omit [Fintype n] [DecidableEq n] in
/-- **The cutoff operators square-sum to one** (L37972–37973, `∑_□ h_□² = 1`; `sum_meshCutoff_sq`)
when the mesh cubes tile the level-`k` torus (`T = h Q`, `Q ≥ 2`). -/
theorem sum_meshCutoffMatrix_mul_self [NeZero (cubeCount (towerSize D.L N K) D.h D.L k)]
    (hh : 0 < D.h) (hT : towerSize D.L N (K - k) = D.h * cubeCount (towerSize D.L N K) D.h D.L k)
    (hQ : 2 ≤ cubeCount (towerSize D.L N K) D.h D.L k) :
    ∑ q, meshCutoffMatrix (κ := κ) D N K k q * meshCutoffMatrix D N K k q = 1 := by
  ext i j
  simp only [meshCutoffMatrix, Matrix.diagonal_mul_diagonal, Matrix.sum_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · have h1 := sum_meshCutoff_sq hh hT hQ i.1
    have h2 : ∑ q, ((meshCutoff (towerSize D.L N (K - k)) D.h
        (cubeCount (towerSize D.L N K) D.h D.L k) q i.1 : ℝ) : ℂ) *
        ((meshCutoff (towerSize D.L N (K - k)) D.h
          (cubeCount (towerSize D.L N K) D.h D.L k) q i.1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [← h1]
      push_cast
      simp only [sq]
    exact h2.trans Complex.ofReal_one
  · exact Finset.sum_const_zero

variable [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]

/-- **The resolvent string coefficient** `r_ω = π⁻¹ ∫_0^∞ μ^{-1/2} g_ω^μ dμ` (II-37-69,
L38034–38060) of the whole torus: `localStringRoot` at the nonpivot coordinates `Y = 𝔛 × κ`, the
full partial sum (all grain regions), `Y^□ = 𝔛^▷⟨□^∼⟩` (`meshStartLinks` of the one-layer mesh
enlargement `touchRegion`), the cutoffs `meshCutoffMatrix`, the connected coefficients
`connectedForm` at the level-`k` pair `p`, and the condition `S^∼ ⊆ □^{∼2}` on bare sites. -/
noncomputable def stringCoefficient (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (p : Pair ι n (BareSite ι D.L N K))
    (ω : ResolventString (Cubes ι D.L N K D.h k) (Cubes ι D.L N K D.w k)) :
    Matrix (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ) ℂ := by
  classical
  exact localStringRoot ((univ.filter (· ∉ levelPivotLinks D.L N K k)) ×ˢ (univ : Finset κ))
    (fun q ↦ meshStartLinks D N K k (touchRegion D.L N K D.h k {q}) ×ˢ (univ : Finset κ))
    (meshCutoffMatrix D N K k) (connectedForm D N K k β p) univ
    (fun S q ↦ regionSites D.L N K D.w k (touchRegion D.L N K D.w k S) ⊆
      regionSites D.L N K D.h k (touchRegion D.L N K D.h k (touchRegion D.L N K D.h k {q}))) ω

/-- **The figure of a string** `F_ω = ⋃_i □_i^{∼2} ∪ ⋃_i S_i^∼` (L38056–38057) as bare sites: the
two-layer mesh enlargements of its cubes and the grain enlargements of its regions. -/
noncomputable def stringFigure
    (ω : ResolventString (Cubes ι D.L N K D.h k) (Cubes ι D.L N K D.w k)) :
    Finset (BareSite ι D.L N K) := by
  classical
  exact regionSites D.L N K D.h k (touchRegion D.L N K D.h k (touchRegion D.L N K D.h k {ω.1})) ∪
    ω.2.toFinset.biUnion fun x ↦
      regionSites D.L N K D.h k (touchRegion D.L N K D.h k (touchRegion D.L N K D.h k {x.2})) ∪
        regionSites D.L N K D.w k (touchRegion D.L N K D.w k x.1)

/-- **The hull of a string** `X(ω)` (L37561–37562): the coarse hull of its figure. -/
noncomputable def stringHull
    (ω : ResolventString (Cubes ι D.L N K D.h k) (Cubes ι D.L N K D.w k)) :
    Region ι D.L N K D.M (k + 1) :=
  coarseHull D.L N K D.M k (stringFigure D N K k ω)

/-- **The decoupled root** `r(s; p) = ∑_ω ∏_{Δ ⊆ X(ω)} s(Δ) r_ω[p]` (L37563–37568). -/
noncomputable def decoupledRoot (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (p : Pair ι n (BareSite ι D.L N K)) (s : Cubes ι D.L N K D.M (k + 1) → ℂ) :
    Matrix (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ) ℂ :=
  decoupledSum (stringHull D N K k) (stringCoefficient D N K k β p) s

end Mesh

/-! ### The local Gaussian data at a triple -/

section Gaussian

variable [Fintype κ] [DecidableEq κ]

/-- **The level-`k` pair of a level-`(k + 1)` triple** `p_k(P) = (e^{i η_{k+1} A′_P} U, L^{-d} J_P)`
(II-38-12, L37526–37531): the reading of the pair of `P` (`triplePair_readAtPreviousLevel`). -/
noncomputable def stepPair (D : ConstructionData ι n) (k : ℕ) {X : Type*} [AddCommGroup X]
    (P : Triple ι n X) : Pair ι n X :=
  pairAtPreviousLevel D.L (triplePair (levelSpacing D.L (k + 1)) P)

/-- **The local Gaussian data of a step** `(𝐂(Z₀, s), 𝚪(Z₀, s))` (II-38-15, L37569–37579; rs113 §9
Lane C export `localGaussian`): `localGaussianOfCoefficients` at the connected coefficients
`connectedForm` with their hulls `grainHull` and the string coefficients `stringCoefficient` with
their hulls `stringHull`, all at the level-`k` pair `p = p_k(P)` of the triple, the completed
parameters `s̄` of `s` on the coarse region `R` and the level-`k` region `Z₀`. -/
noncomputable def localGaussian (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (R : Region ι D.L N K D.M (k + 1))
    (Z₀ : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (s : Cubes ι D.L N K D.M (k + 1) → ℂ) :
    ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀)
      (NonpivotIncidentCoord κ D N K k (refineRegion D.L N K D.M k R)) :=
  localGaussianOfCoefficients D N K k (grainHull D N K k) (connectedForm D N K k β (stepPair D k P))
    (stringHull D N K k) (stringCoefficient D N K k β (stepPair D k P)) Z₀ R s

/-- **The covariance of the local Gaussian data** is the inverse of the compressed decoupled form at
the completed parameters (II-38-15: `𝐂 = (χ₀ 𝖠(s̄; p) χ₀ᵀ)⁻¹`). -/
theorem localGaussian_covariance (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (R : Region ι D.L N K D.M (k + 1))
    (Z₀ : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (s : Cubes ι D.L N K D.M (k + 1) → ℂ) :
    (localGaussian D N K k β R Z₀ P s).covariance =
      ((decoupledForm D N K k β (stepPair D k P)
        (completedParameters D.L N K D.M k Z₀ R s)).submatrix
          (fun i ↦ (i.1.1, i.2)) (fun i ↦ (i.1.1, i.2)))⁻¹ :=
  rfl

/-- **The whole covariance** `𝐂_* = 𝖠(p)^{-1}` (II-38-61 (4), L37627–37628) on the nonpivot
coordinates of the level-`k` torus: the native inverse of the compression of the whole-torus form
`𝖠(1; p)` (`decoupledForm_one`). -/
noncomputable def wholeGaussianCovariance (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    [NeZero N] (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (P : Triple ι n (BareSite ι D.L N K)) :
    Matrix (↥(univ.filter fun b : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι ↦
        b ∉ levelPivotLinks D.L N K k) × κ)
      (↥(univ.filter fun b : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι ↦
        b ∉ levelPivotLinks D.L N K k) × κ) ℂ :=
  ((decoupledForm D N K k β (stepPair D k P) 1).submatrix (fun i ↦ (i.1.1, i.2))
    (fun i ↦ (i.1.1, i.2)))⁻¹

end Gaussian

end LatticeGauge.LargeField
