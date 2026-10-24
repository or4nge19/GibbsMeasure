/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverShell
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerGeometry
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.InfiniteCluster
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.TorusCoarse

/-!
# Common lifts on a comparison neighbourhood

The supported combinatorics of [CV1, Proposition 5.1] and of the proof of [CV1, Theorem B] on the
native objects: the covering lattice `ℤ^ι` reduces onto a torus `(ℤ/ℓ)^ι` by `latticeProj`, the
indices of the covering lattice (links, chamber indices) reduce by `linkLatticeProj`,
`chamberLatticeProj`, and their supports are those of `SiteSupport` (`CoverShell.lean`); the
comparison neighbourhood `N(X) = box(X)^{~6 d_U}` and its admissibility are
`comparisonNeighborhood`, `IsAdmissibleComparisonBox` (`OddCover.lean`).

## Main results

* `mem_of_latticeProj_mem` (**the representative lemma**, [CV1, eq:rgcov-lift-separation]) and
  `abs_sub_add_lt_of_mem_comparisonNeighborhood` (two points of an admissible `N(X)` have
  `|x_μ - y_μ| + 2 d_U M < ℓ`): a lattice point within `2 d_U M` of a subset `U ⊆ N(X)` whose
  reduction lies in the reduction of `U` lies in `U`
  (`mem_of_latticeProj_mem_comparisonNeighborhood`), and reduction is injective on `N(X)`
  (`eq_of_latticeProj_eq_of_mem_comparisonNeighborhood`).
* **Supported indices** ([CV1, Proposition 5.1]): a link or a chamber index of the torus supported
  in the reduction of `U ⊆ N(X)` has exactly one lift supported in `U`
  (`existsUnique_supported_linkLift`, `existsUnique_supported_chamberLift`).
* **Incidences** (`eq_add_iff_latticeProj_eq_add`): for points of `N(X)` and displacements of size
  at most `2 d_U M`, `y = x + v` holds on the covering lattice iff after reduction.
* **Shortest pairs and paths**: `exists_shortest_lift` (a torus point within `2 d_U M` of the
  reduction of `x ∈ N(X)` has a lift in `N(X)` at the torus distance in each coordinate);
  `mem_comparisonNeighborhood_of_between` (`N(X)` is a box, so the covering paths of a pair lie in
  it); `Polymer.exists_supported_shortestPath` (shortest wall paths of a small polymer stay in it,
  with `length + 3 ≤ 3 c_X L`).
* **The common reblocking index set** (the bridge from M20's reblocking image to the covering
  boxes, [CV1, proof of Theorem B]): `latticeCoarse L z = ⌊z / L⌋` commutes with reduction
  (`torusCoarse_latticeProj`), every torus cube in a block of `pr Yc` has a lift in a block of `Yc`
  (`exists_latticeCoarse_eq`, `reblockLift`), and for blocks `Yc` spreading by at most `N' - 2`
  reduction is a bijection `reblockingEquiv` from the wall-connected covering polymers with blocks
  exactly `Yc` (`coverReblockingSet`) onto the wall-connected torus polymers `X` with
  `X̄ᴸ = pr Yc` (`torusReblockingSet`); `torusReblockingEquiv` identifies these index sets on two
  tori.

## References

* [CV1] *Cover agreement and common tuning* (`QED3/Submanuscripts/Cover agreement and common
  tuning (CV1)/CVM1.tex`), Proposition 5.1 (lines 1418–1505) and the proof of Theorem B (lines
  2298–2340).

## Searches

`OddCover.lean` has `comparisonNeighborhood`, `IsAdmissibleComparisonBox`,
`intCast_injOn_comparisonNeighborhood` and `existsUnique_lift_of_injOn`; the carrier has the torus
reblocking `EuclideanSpace.torusCoarse` with `torusCoarse_intCast` and
`connected_induce_image_torusCoarse`, `SimpleGraph.Connected.induce_image_of_forall_adj`
(`InfiniteCluster.lean`) and `Polymer.dist_add_three_le` (`PolymerGeometry.lean`). No reduction of
covering indices, supported lift, reblocking of covering polymers or comparison of reblocking index
sets (searched `latticeProj`, `reblock`, `lift` in `Model/AbelianGauge/Renormalization/` and
`Mathlib/Analysis/InnerProductSpace/TreeLength/`). The codex-cvm1 draft (uncommitted) had
`supportedIndices`, a shortest-path corollary in `PolymerGeometry.lean`, and a tautological
reblocking-image bridge.
-/

@[expose] public section

open Finset

namespace AbelianGauge

namespace OddCover

variable {ι : Type*}

/-- The reduction `ℤ^ι → (ℤ/n)^ι` of the covering lattice onto a torus. -/
def latticeProj (n : ℕ) (x : ι → ℤ) : ι → ZMod n := fun μ ↦ (x μ : ZMod n)

theorem latticeProj_add (n : ℕ) (x y : ι → ℤ) :
    latticeProj n (x + y) = latticeProj n x + latticeProj n y := by
  funext μ
  simp [latticeProj]

/-- Two lattice points with the same reduction and coordinates closer than the side are equal. -/
theorem eq_of_latticeProj_eq {n : ℕ} {x y : ι → ℤ} (h : latticeProj n x = latticeProj n y)
    (hlt : ∀ μ, |x μ - y μ| < n) : x = y := by
  funext μ
  have hcast : (y μ : ZMod n) = x μ := (congrFun h μ).symm
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (y μ) (x μ) n).1 hcast
  have := Int.eq_zero_of_abs_lt_dvd hdvd (hlt μ)
  omega

/-- **The representative lemma** ([CV1, eq:rgcov-lift-separation]): if the coordinate spans of
`S` leave a margin `r` below the side, a lattice point within `r` of a point of `S` whose
reduction lies in the reduction of `S` belongs to `S`. -/
theorem mem_of_latticeProj_mem {n : ℕ} {S : Set (ι → ℤ)} {r : ℤ}
    (hspan : ∀ x ∈ S, ∀ y ∈ S, ∀ μ, |x μ - y μ| + r < n) {x z : ι → ℤ} (hx : x ∈ S)
    (hz : ∀ μ, |z μ - x μ| ≤ r) (hzS : latticeProj n z ∈ latticeProj n '' S) : z ∈ S := by
  obtain ⟨s, hs, hsz⟩ := hzS
  have hzs : z = s := eq_of_latticeProj_eq hsz.symm fun μ ↦ by
    have h1 := hz μ
    have h2 := hspan x hx s hs μ
    calc |z μ - s μ| = |(z μ - x μ) + (x μ - s μ)| := by ring_nf
      _ ≤ |z μ - x μ| + |x μ - s μ| := abs_add_le _ _
      _ < n := by linarith [abs_nonneg (x μ - s μ)]
  rw [hzs]
  exact hs

/-! ### The comparison neighbourhood -/

/-- **The margin of the comparison neighbourhood**: for an admissible box, two points of `N(X)`
have `|x_μ - y_μ| + 2 d_U M < ℓ` ([CV1, Proposition 5.1], `|u - u'|_∞ ≤ ℓ₁ - 2 d_U M - η`). -/
theorem abs_sub_add_lt_of_mem_comparisonNeighborhood {ℓ dU M : ℕ} {a b x y : ι → ℤ}
    (hadm : IsAdmissibleComparisonBox ℓ dU M a b) (hx : x ∈ comparisonNeighborhood a b dU M)
    (hy : y ∈ comparisonNeighborhood a b dU M) (μ : ι) :
    |x μ - y μ| + 2 * dU * M < ℓ := by
  have hspan := Int.abs_sub_lt_width_add_two_mul_of_mem_thickenedCoordinateBox
    (r := (6 * dU * M : ℕ)) hx hy μ
  have hwidth := hadm μ
  push_cast at hspan
  linarith

/-- **Lifts within `2 d_U M`** ([CV1, eq:rgcov-lift-separation]): a lattice point within
`2 d_U M` of `N(X)`-points of a subset `U ⊆ N(X)`, whose reduction lies in the reduction of `U`,
lies in `U`. -/
theorem mem_of_latticeProj_mem_comparisonNeighborhood {ℓ dU M : ℕ} {a b : ι → ℤ}
    (hadm : IsAdmissibleComparisonBox ℓ dU M a b) {U : Set (ι → ℤ)}
    (hU : U ⊆ comparisonNeighborhood a b dU M) {x z : ι → ℤ} (hx : x ∈ U)
    (hz : ∀ μ, |z μ - x μ| ≤ 2 * dU * M) (hzU : latticeProj ℓ z ∈ latticeProj ℓ '' U) :
    z ∈ U :=
  mem_of_latticeProj_mem (fun _ hx' _ hy' μ ↦
    abs_sub_add_lt_of_mem_comparisonNeighborhood hadm (hU hx') (hU hy') μ) hx hz hzU

/-- Reduction is injective on `N(X)`. -/
theorem eq_of_latticeProj_eq_of_mem_comparisonNeighborhood {ℓ dU M : ℕ} {a b x y : ι → ℤ}
    (hadm : IsAdmissibleComparisonBox ℓ dU M a b) (hx : x ∈ comparisonNeighborhood a b dU M)
    (hy : y ∈ comparisonNeighborhood a b dU M) (h : latticeProj ℓ x = latticeProj ℓ y) :
    x = y :=
  eq_of_latticeProj_eq h fun μ ↦ by
    have := abs_sub_add_lt_of_mem_comparisonNeighborhood hadm hx hy μ
    have : (0 : ℤ) ≤ 2 * dU * M := by positivity
    linarith

/-- **Local incidences are preserved in both directions** ([CV1, Proposition 5.1]): for two
points of `N(X)` and a displacement of size at most `2 d_U M`, `y = x + v` on the covering
lattice iff it holds after reduction. Nearest and chamber neighbours, short pairs, block and cube
membership, common faces and linked parameter cubes are relations of this kind. -/
theorem eq_add_iff_latticeProj_eq_add {ℓ dU M : ℕ} {a b x y v : ι → ℤ}
    (hadm : IsAdmissibleComparisonBox ℓ dU M a b) (hx : x ∈ comparisonNeighborhood a b dU M)
    (hy : y ∈ comparisonNeighborhood a b dU M) (hv : ∀ μ, |v μ| ≤ 2 * dU * M) :
    y = x + v ↔ latticeProj ℓ y = latticeProj ℓ x + latticeProj ℓ v := by
  constructor
  · rintro rfl
    exact latticeProj_add ℓ x v
  · intro h
    have hz : x + v ∈ comparisonNeighborhood a b dU M :=
      mem_of_latticeProj_mem_comparisonNeighborhood hadm subset_rfl hx (fun μ ↦ by simpa using hv μ)
        ⟨y, hy, by rw [h, latticeProj_add]⟩
    exact eq_of_latticeProj_eq_of_mem_comparisonNeighborhood hadm hy hz (by rw [h, latticeProj_add])

/-- **Shortest lifts of short pairs** ([CV1, Proposition 5.1]): if `x ∈ N(X)` and a point `y` of
the reduction of `N(X)` is within `2 d_U M` of its reduction, the lift
`x + (y - x).valMinAbs` lies in `N(X)` above `y`, at the torus distance from `x` in every
coordinate. -/
theorem exists_shortest_lift {ℓ : ℕ} [NeZero ℓ] [Fintype ι] {dU M : ℕ} {a b x : ι → ℤ}
    (hadm : IsAdmissibleComparisonBox ℓ dU M a b) (hx : x ∈ comparisonNeighborhood a b dU M)
    {y : ι → ZMod ℓ} (hy : y ∈ latticeProj ℓ '' comparisonNeighborhood a b dU M)
    (hxy : ZMod.torusSupDist (latticeProj ℓ x) y ≤ 2 * dU * M) :
    ∃ z ∈ comparisonNeighborhood a b dU M, latticeProj ℓ z = y ∧
      ∀ μ, |z μ - x μ| = ((y μ - latticeProj ℓ x μ).valMinAbs.natAbs : ℤ) := by
  set z : ι → ℤ := fun μ ↦ x μ + (y μ - latticeProj ℓ x μ).valMinAbs
  have hpz : latticeProj ℓ z = y := by
    funext μ
    simp [z, latticeProj, ZMod.coe_valMinAbs]
  refine ⟨z, mem_of_latticeProj_mem_comparisonNeighborhood hadm subset_rfl hx (fun μ ↦ ?_)
    (by rw [hpz]; exact hy), hpz, fun μ ↦ ?_⟩
  · have h1 := ZMod.natAbs_valMinAbs_le_torusSupDist (latticeProj ℓ x) y μ
    rw [← ZMod.natAbs_valMinAbs_neg, neg_sub] at h1
    simp only [z, add_sub_cancel_left]
    have h2 : ((y μ - latticeProj ℓ x μ).valMinAbs.natAbs : ℤ) ≤ 2 * dU * M := by
      exact_mod_cast h1.trans hxy
    rw [Int.abs_eq_natAbs]
    exact h2
  · simp only [z, add_sub_cancel_left, Int.abs_eq_natAbs]

/-- **The comparison neighbourhood is a box**: a point between two points of `N(X)` in every
coordinate lies in `N(X)`. The covering paths of a short pair, monotone in each coordinate, lie in
the box spanned by its endpoints, hence in `N(X)`. -/
theorem mem_comparisonNeighborhood_of_between {dU M : ℕ} {a b x y z : ι → ℤ}
    (hx : x ∈ comparisonNeighborhood a b dU M) (hy : y ∈ comparisonNeighborhood a b dU M)
    (hz : ∀ μ, min (x μ) (y μ) ≤ z μ ∧ z μ ≤ max (x μ) (y μ)) :
    z ∈ comparisonNeighborhood a b dU M := by
  intro μ
  have hx' := hx μ
  have hy' := hy μ
  have hz' := hz μ
  constructor
  · rcases le_total (x μ) (y μ) with h | h
    · rw [min_eq_left h] at hz'; omega
    · rw [min_eq_right h] at hz'; omega
  · rcases le_total (x μ) (y μ) with h | h
    · rw [max_eq_right h] at hz'; omega
    · rw [max_eq_left h] at hz'; omega

/-! ### Supported indices -/

variable [Fintype ι] [DecidableEq ι]

/-- The reduction of a link of the covering lattice. -/
def linkLatticeProj (n : ℕ) (l : LatticeGauge.LatticeLink (ι → ℤ) ι) :
    LatticeGauge.LatticeLink (ι → ZMod n) ι :=
  ⟨latticeProj n l.site, l.dir⟩

/-- The reduction of a chamber index of the covering lattice. -/
def chamberLatticeProj {s : Type*} (n : ℕ) (a : ((ι → ℤ) × SignedPerm ι) × s) :
    ((ι → ZMod n) × SignedPerm ι) × s :=
  ((latticeProj n a.1.1, a.1.2), a.2)

omit [Fintype ι] in
theorem latticeProj_single (n : ℕ) (μ : ι) :
    latticeProj n (Pi.single μ 1) = Pi.single μ 1 := by
  funext ν
  by_cases h : ν = μ <;> simp [latticeProj, h]

theorem siteSupport_linkLatticeProj (n : ℕ) (l : LatticeGauge.LatticeLink (ι → ℤ) ι) :
    siteSupport (linkLatticeProj n l) = (siteSupport l).image (latticeProj n) := by
  rw [siteSupport_link, siteSupport_link, image_insert, image_singleton, latticeProj_add,
    latticeProj_single]
  rfl

/-- **The unique supported lift of a link** ([CV1, Proposition 5.1]): a link of the torus
`(ℤ/ℓ)^ι` supported in the reduction of a subset `U` of an admissible `N(X)` has exactly one lift
supported in `U`. -/
theorem existsUnique_supported_linkLift {ℓ dU M : ℕ} (hdUM : 1 ≤ dU * M) {a b : ι → ℤ}
    (hadm : IsAdmissibleComparisonBox ℓ dU M a b) {U : Set (ι → ℤ)}
    (hU : U ⊆ comparisonNeighborhood a b dU M) (l : LatticeGauge.LatticeLink (ι → ZMod ℓ) ι)
    (hl : ∀ x ∈ siteSupport l, x ∈ latticeProj ℓ '' U) :
    ∃! l' : LatticeGauge.LatticeLink (ι → ℤ) ι,
      linkLatticeProj ℓ l' = l ∧ ∀ z ∈ siteSupport l', z ∈ U := by
  obtain ⟨x, hx, hpx⟩ := hl l.site (by simp [siteSupport_link])
  have he : x + Pi.single l.dir 1 ∈ U := by
    refine mem_of_latticeProj_mem_comparisonNeighborhood hadm hU hx (fun μ ↦ ?_) ?_
    · have h2 : (1 : ℤ) ≤ 2 * dU * M := by
        have : (1 : ℤ) ≤ dU * M := by exact_mod_cast hdUM
        linarith
      by_cases h : μ = l.dir
      · subst h; simpa using h2
      · rw [Pi.add_apply, add_sub_cancel_left, Pi.single_eq_of_ne h, abs_zero]; positivity
    · rw [latticeProj_add, latticeProj_single, hpx]
      exact hl _ (by simp [siteSupport_link])
  refine ⟨⟨x, l.dir⟩, ⟨by rw [linkLatticeProj, hpx], fun z hz ↦ ?_⟩, fun l' ⟨hl', hU'⟩ ↦ ?_⟩
  · rw [siteSupport_link, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact he
  · have hs : l'.site ∈ U := hU' _ (by simp [siteSupport_link])
    have hsite : l'.site = x := eq_of_latticeProj_eq_of_mem_comparisonNeighborhood hadm (hU hs)
      (hU hx) (by rw [hpx]; exact congrArg LatticeGauge.LatticeLink.site hl')
    have hdir : l'.dir = l.dir := congrArg LatticeGauge.LatticeLink.dir hl'
    cases l'
    simp only at hsite hdir
    rw [hsite, hdir]

omit [Fintype ι] [DecidableEq ι] in
/-- **The unique supported lift of a chamber index** ([CV1, Proposition 5.1]). -/
theorem existsUnique_supported_chamberLift {s : Type*} {ℓ dU M : ℕ} {a b : ι → ℤ}
    (hadm : IsAdmissibleComparisonBox ℓ dU M a b) {U : Set (ι → ℤ)}
    (hU : U ⊆ comparisonNeighborhood a b dU M) (c : ((ι → ZMod ℓ) × SignedPerm ι) × s)
    (hc : ∀ x ∈ siteSupport c, x ∈ latticeProj ℓ '' U) :
    ∃! c' : ((ι → ℤ) × SignedPerm ι) × s,
      chamberLatticeProj ℓ c' = c ∧ ∀ z ∈ siteSupport c', z ∈ U := by
  obtain ⟨x, hx, hpx⟩ := hc c.1.1 (by simp [siteSupport_chamber])
  refine ⟨((x, c.1.2), c.2), ⟨by rw [chamberLatticeProj, hpx], fun z hz ↦ ?_⟩,
    fun c' ⟨hc', hU'⟩ ↦ ?_⟩
  · rw [siteSupport_chamber, mem_singleton] at hz
    rw [hz]
    exact hx
  · have hs : c'.1.1 ∈ U := hU' _ (by simp [siteSupport_chamber])
    have hsite : c'.1.1 = x := eq_of_latticeProj_eq_of_mem_comparisonNeighborhood hadm (hU hs)
      (hU hx) (by rw [hpx]; exact congrArg (fun c ↦ c.1.1) hc')
    have hrest : (c'.1.2, c'.2) = (c.1.2, c.2) := by
      have := congrArg (fun c ↦ (c.1.2, c.2)) hc'
      simpa [chamberLatticeProj] using this
    obtain ⟨⟨y, g⟩, α⟩ := c'
    simp only [Prod.mk.injEq] at hsite hrest
    rw [hsite, hrest.1, hrest.2]

/-! ### The common reblocking index set -/

/-- The block `⌊z / L⌋` of side `L` of a cube `z` of the covering lattice. -/
def latticeCoarse (L : ℕ) (z : ι → ℤ) : ι → ℤ := fun μ ↦ z μ / (L : ℤ)

variable {L N' : ℕ} [NeZero L] [NeZero N']

omit [Fintype ι] [DecidableEq ι] in
/-- Reblocking commutes with the reduction (`EuclideanSpace.torusCoarse_intCast`). -/
theorem torusCoarse_latticeProj (z : ι → ℤ) :
    EuclideanSpace.torusCoarse L N' (latticeProj (L * N') z) =
      latticeProj N' (latticeCoarse L z) :=
  EuclideanSpace.torusCoarse_intCast z

omit [Fintype ι] [DecidableEq ι] in
/-- The cubes of the covering lattice in a block `y` reduce onto the cubes of the torus in the
block `y mod N'`. -/
theorem exists_latticeCoarse_eq {x : ι → ZMod (L * N')} {y : ι → ℤ}
    (hxy : EuclideanSpace.torusCoarse L N' x = latticeProj N' y) :
    ∃ z, latticeCoarse L z = y ∧ latticeProj (L * N') z = x := by
  have hL : (0 : ℤ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  refine ⟨fun μ ↦ L * y μ + ((x μ).val % L : ℕ), funext fun μ ↦ ?_, funext fun μ ↦ ?_⟩
  · have hlt : ((x μ).val % L : ℕ) < L := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne L))
    simp only [latticeCoarse]
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ hL.ne', Int.ediv_eq_zero_of_lt (by positivity)
      (by exact_mod_cast hlt), zero_add]
  · have hμ := congrFun hxy μ
    simp only [EuclideanSpace.torusCoarse, latticeProj] at hμ
    have hμ' : ((((x μ).val / L : ℕ) : ℤ) : ZMod N') = (y μ : ZMod N') := by exact_mod_cast hμ
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hμ'
    simp only [latticeProj]
    conv_rhs => rw [← ZMod.natCast_zmod_val (x μ), ← Int.cast_natCast ((x μ).val)]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨-k, ?_⟩
    have hv : ((x μ).val : ℤ) = L * (((x μ).val / L : ℕ) : ℤ) + (((x μ).val % L : ℕ) : ℤ) := by
      have := Nat.div_add_mod (x μ).val L
      exact_mod_cast this.symm
    push_cast at hk hv ⊢
    linear_combination hv - (L : ℤ) * hk

omit [Fintype ι] [DecidableEq ι] [NeZero N'] in
/-- Cubes in blocks `y, y'` have `|z - z'| + 1 ≤ L |y - y'| + L`. -/
theorem abs_sub_add_one_le_of_latticeCoarse {z z' : ι → ℤ} (μ : ι) :
    |z μ - z' μ| + 1 ≤ L * |latticeCoarse L z μ - latticeCoarse L z' μ| + L := by
  have hL : (0 : ℤ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  simp only [latticeCoarse]
  have h1 := Int.ediv_mul_le (z μ) hL.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (z μ) hL
  have h3 := Int.ediv_mul_le (z' μ) hL.ne'
  have h4 := Int.lt_ediv_add_one_mul_self (z' μ) hL
  have hq1 : (L : ℤ) * (z μ / L - z' μ / L) ≤ L * |z μ / L - z' μ / L| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hL.le
  have hq2 : (L : ℤ) * (-(z μ / L - z' μ / L)) ≤ L * |z μ / L - z' μ / L| :=
    mul_le_mul_of_nonneg_left (neg_le_abs _) hL.le
  have hz : |z μ - z' μ| ≤ L * |z μ / L - z' μ / L| + L - 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  linarith

variable (L N') in
/-- **The covering reblocking index set** of a set `Yc` of blocks: the wall-connected sets of
cubes of `ℤ^ι` whose blocks of side `L` are exactly `Yc`. -/
def coverReblockingSet (Yc : Finset (ι → ℤ)) : Set (Finset (ι → ℤ)) :=
  {X | X.image (latticeCoarse L) = Yc ∧
    ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected}

variable (L N') in
/-- **The torus reblocking index set** `{X : X̄ᴸ = pr Yc}`: the wall-connected polymers of the
torus `(ℤ/LN')^ι` whose blocks are the reduction of `Yc`. -/
def torusReblockingSet (Yc : Finset (ι → ℤ)) : Set (Finset (ι → ZMod (L * N'))) :=
  {X | X.image (EuclideanSpace.torusCoarse L N') = Yc.image (latticeProj N') ∧
    ((SimpleGraph.cubeWallGraph ι (ZMod (L * N'))).induce (X : Set (ι → ZMod (L * N')))).Connected}

variable {Yc : Finset (ι → ℤ)}

omit [Fintype ι] [DecidableEq ι] [NeZero N'] in
theorem abs_sub_add_one_lt_of_latticeCoarse_mem
    (hspan : ∀ y ∈ Yc, ∀ y' ∈ Yc, ∀ μ, |y μ - y' μ| + 2 ≤ N') {z z' : ι → ℤ}
    (hz : latticeCoarse L z ∈ Yc) (hz' : latticeCoarse L z' ∈ Yc) (μ : ι) :
    |z μ - z' μ| + 1 < (L * N' : ℕ) := by
  have h := abs_sub_add_one_le_of_latticeCoarse (L := L) (z := z) (z' := z') μ
  have h2 := hspan _ hz _ hz' μ
  have hL : (1 : ℤ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  push_cast
  nlinarith

variable (L N' Yc) in
open Classical in
/-- The lift of a torus cube to the cube of the covering lattice above it in a block of `Yc`. -/
noncomputable def reblockLift (x : ι → ZMod (L * N')) : ι → ℤ :=
  if h : ∃ z, latticeCoarse L z ∈ Yc ∧ latticeProj (L * N') z = x then h.choose else 0

omit [DecidableEq ι] in
theorem reblockLift_spec {x : ι → ZMod (L * N')}
    (hx : EuclideanSpace.torusCoarse L N' x ∈ Yc.image (latticeProj N')) :
    latticeCoarse L (reblockLift L N' Yc x) ∈ Yc ∧
      latticeProj (L * N') (reblockLift L N' Yc x) = x := by
  obtain ⟨y, hy, hyx⟩ := mem_image.1 hx
  obtain ⟨z, hz, hzx⟩ := exists_latticeCoarse_eq hyx.symm
  have h : ∃ z, latticeCoarse L z ∈ Yc ∧ latticeProj (L * N') z = x := ⟨z, hz ▸ hy, hzx⟩
  rw [reblockLift, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

omit [Fintype ι] [DecidableEq ι] in
theorem reblockLift_latticeProj [Finite ι] (hspan : ∀ y ∈ Yc, ∀ y' ∈ Yc, ∀ μ, |y μ - y' μ| + 2 ≤ N')
    {z : ι → ℤ} (hz : latticeCoarse L z ∈ Yc) :
    reblockLift L N' Yc (latticeProj (L * N') z) = z := by
  classical
  have := Fintype.ofFinite ι
  have hx : EuclideanSpace.torusCoarse L N' (latticeProj (L * N') z) ∈
      Yc.image (latticeProj N') := by
    rw [torusCoarse_latticeProj]
    exact mem_image_of_mem _ hz
  obtain ⟨h1, h2⟩ := reblockLift_spec hx
  exact eq_of_latticeProj_eq h2 fun μ ↦ by
    have := abs_sub_add_one_lt_of_latticeCoarse_mem hspan h1 hz μ
    have h0 := abs_nonneg (reblockLift L N' Yc (latticeProj (L * N') z) μ - z μ)
    omega

omit [Fintype ι] in
/-- Reduction sends adjacent cubes to equal or adjacent cubes. -/
theorem latticeProj_eq_or_adj {n : ℕ} {z z' : ι → ℤ}
    (h : (SimpleGraph.cubeWallGraph ι ℤ).Adj z z') :
    latticeProj n z = latticeProj n z' ∨
      (SimpleGraph.cubeWallGraph ι (ZMod n)).Adj (latticeProj n z) (latticeProj n z') := by
  by_cases he : latticeProj n z = latticeProj n z'
  · exact Or.inl he
  · right
    rw [SimpleGraph.cubeWallGraph_adj_iff] at h ⊢
    obtain ⟨-, μ, hμ | hμ⟩ := h
    · exact ⟨he, μ, Or.inl (by rw [← hμ, latticeProj_add, latticeProj_single])⟩
    · exact ⟨he, μ, Or.inr (by rw [hμ, latticeProj_add, latticeProj_single])⟩

/-- **Adjacency lifts**: lifts of adjacent torus cubes in blocks of `Yc` are adjacent. -/
theorem reblockLift_adj (hspan : ∀ y ∈ Yc, ∀ y' ∈ Yc, ∀ μ, |y μ - y' μ| + 2 ≤ N')
    {x x' : ι → ZMod (L * N')}
    (hx : EuclideanSpace.torusCoarse L N' x ∈ Yc.image (latticeProj N'))
    (hx' : EuclideanSpace.torusCoarse L N' x' ∈ Yc.image (latticeProj N'))
    (h : (SimpleGraph.cubeWallGraph ι (ZMod (L * N'))).Adj x x') :
    (SimpleGraph.cubeWallGraph ι ℤ).Adj (reblockLift L N' Yc x) (reblockLift L N' Yc x') := by
  obtain ⟨hz, hpz⟩ := reblockLift_spec hx
  obtain ⟨hz', hpz'⟩ := reblockLift_spec hx'
  set z := reblockLift L N' Yc x
  set z' := reblockLift L N' Yc x'
  have hne : z ≠ z' := fun hzz ↦ h.ne (by rw [← hpz, ← hpz', hzz])
  rw [SimpleGraph.cubeWallGraph_adj_iff] at h ⊢
  obtain ⟨-, μ, hμ | hμ⟩ := h
  · refine ⟨hne, μ, Or.inl (eq_of_latticeProj_eq (n := L * N') ?_ fun ν ↦ ?_)⟩
    · rw [latticeProj_add, latticeProj_single, hpz, hpz', hμ]
    · have h1 := abs_sub_add_one_lt_of_latticeCoarse_mem hspan hz hz' ν
      by_cases hν : ν = μ
      · subst hν
        simp only [Pi.add_apply, Pi.single_eq_same]
        rw [abs_lt]
        constructor <;> cases abs_cases (z ν - z' ν) <;> omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hν, add_zero]
        omega
  · refine ⟨hne, μ, Or.inr (eq_of_latticeProj_eq (n := L * N') ?_ fun ν ↦ ?_)⟩
    · rw [latticeProj_add, latticeProj_single, hpz, hpz', hμ]
    · have h1 := abs_sub_add_one_lt_of_latticeCoarse_mem hspan hz hz' ν
      by_cases hν : ν = μ
      · subst hν
        simp only [Pi.add_apply, Pi.single_eq_same]
        rw [abs_lt]
        constructor <;> cases abs_cases (z ν - z' ν) <;> omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hν, add_zero]
        omega

/-- **The common reblocking index set** ([CV1, proof of Theorem B]: "the polymers with
`X̄ᴸ = L Y_i` are precisely `pr_i X̃`, `X̃` connected with `L`-closure `Ỹ`"): if the blocks `Yc` of
the covering lattice spread by at most `N' - 2` in every coordinate, reduction is a bijection from
the covering reblocking index set of `Yc` onto the reblocking index set of its reduction on the
torus `(ℤ/LN')^ι`. Composing two of these identifies the reblocking sums on two tori. -/
noncomputable def reblockingEquiv (hspan : ∀ y ∈ Yc, ∀ y' ∈ Yc, ∀ μ, |y μ - y' μ| + 2 ≤ N') :
    coverReblockingSet L Yc ≃ torusReblockingSet L N' Yc where
  toFun X := ⟨X.1.image (latticeProj (L * N')), by
    refine ⟨?_, ?_⟩
    · rw [image_image, show EuclideanSpace.torusCoarse L N' ∘ latticeProj (L * N') =
          latticeProj N' ∘ latticeCoarse L from funext torusCoarse_latticeProj, ← image_image,
        X.2.1]
    · rw [coe_image]
      exact X.2.2.induce_image_of_forall_adj fun _ _ _ _ h ↦ latticeProj_eq_or_adj h⟩
  invFun X := ⟨X.1.image (reblockLift L N' Yc), by
    have hX : ∀ x ∈ X.1, EuclideanSpace.torusCoarse L N' x ∈ Yc.image (latticeProj N') :=
      fun x hx ↦ X.2.1 ▸ mem_image_of_mem _ hx
    refine ⟨?_, ?_⟩
    · ext y
      constructor
      · intro hy
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        exact (reblockLift_spec (hX x hx)).1
      · intro hy
        have hpy : latticeProj N' y ∈ X.1.image (EuclideanSpace.torusCoarse L N') := by
          rw [X.2.1]; exact mem_image_of_mem _ hy
        obtain ⟨x, hx, hxy⟩ := mem_image.1 hpy
        obtain ⟨h1, h2⟩ := reblockLift_spec (hX x hx)
        refine mem_image.2 ⟨reblockLift L N' Yc x, mem_image_of_mem _ hx, ?_⟩
        refine eq_of_latticeProj_eq (n := N') ?_ fun μ ↦ ?_
        · rw [← torusCoarse_latticeProj, h2, hxy]
        · have := hspan _ h1 _ hy μ
          have h0 := abs_nonneg (latticeCoarse L (reblockLift L N' Yc x) μ - y μ)
          omega
    · rw [coe_image]
      exact X.2.2.induce_image_of_forall_adj fun a b ha hb h ↦
        Or.inr (reblockLift_adj hspan (hX a ha) (hX b hb) h)⟩
  left_inv X := by
    refine Subtype.ext ?_
    change (X.1.image (latticeProj (L * N'))).image (reblockLift L N' Yc) = X.1
    rw [image_image]
    conv_rhs => rw [← image_id (s := X.1)]
    refine image_congr fun z hz ↦ ?_
    have hzY : latticeCoarse L z ∈ Yc := X.2.1 ▸ mem_image_of_mem _ hz
    exact reblockLift_latticeProj hspan hzY
  right_inv X := by
    have hX : ∀ x ∈ X.1, EuclideanSpace.torusCoarse L N' x ∈ Yc.image (latticeProj N') :=
      fun x hx ↦ X.2.1 ▸ mem_image_of_mem _ hx
    refine Subtype.ext ?_
    change (X.1.image (reblockLift L N' Yc)).image (latticeProj (L * N')) = X.1
    rw [image_image]
    conv_rhs => rw [← image_id (s := X.1)]
    exact image_congr fun x hx ↦ (reblockLift_spec (hX x hx)).2

theorem reblockingEquiv_apply (hspan : ∀ y ∈ Yc, ∀ y' ∈ Yc, ∀ μ, |y μ - y' μ| + 2 ≤ N')
    (X : coverReblockingSet L Yc) :
    ((reblockingEquiv hspan X : torusReblockingSet L N' Yc) : Finset (ι → ZMod (L * N'))) =
      X.1.image (latticeProj (L * N')) :=
  rfl

variable {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]

/-- **The reblocking index sets of two tori agree** ([CV1, proof of Theorem B]): for blocks `Yc`
spreading by at most `min N₁ N₂ - 2`, `X ↦ pr₂ (lift X)` identifies `{X : X̄ᴸ = pr₁ Yc}` on
`(ℤ/LN₁)^ι` with `{X : X̄ᴸ = pr₂ Yc}` on `(ℤ/LN₂)^ι`, through the common covering polymers. -/
noncomputable def torusReblockingEquiv (h₁ : ∀ y ∈ Yc, ∀ y' ∈ Yc, ∀ μ, |y μ - y' μ| + 2 ≤ N₁)
    (h₂ : ∀ y ∈ Yc, ∀ y' ∈ Yc, ∀ μ, |y μ - y' μ| + 2 ≤ N₂) :
    torusReblockingSet L N₁ Yc ≃ torusReblockingSet L N₂ Yc :=
  (reblockingEquiv h₁).symm.trans (reblockingEquiv h₂)

theorem torusReblockingEquiv_apply (h₁ : ∀ y ∈ Yc, ∀ y' ∈ Yc, ∀ μ, |y μ - y' μ| + 2 ≤ N₁)
    (h₂ : ∀ y ∈ Yc, ∀ y' ∈ Yc, ∀ μ, |y μ - y' μ| + 2 ≤ N₂) (X : coverReblockingSet L Yc) :
    torusReblockingEquiv h₁ h₂ (reblockingEquiv h₁ X) = reblockingEquiv h₂ X := by
  simp [torusReblockingEquiv]

end OddCover

/-- **Supported shortest paths in a small polymer** ([RN1, eq:rg-chain-length], [CV1,
Proposition 5.1]): two cubes of a wall-connected polymer `X` with `d_M(X) ≤ L` are joined by a
shortest path of the induced wall graph, all of whose cubes and walls lie in `X`, with
`length + 3 ≤ 3 c_X L`. -/
theorem Polymer.exists_supported_shortestPath {N : ℕ} {X : Finset (Fin 3 → ZMod N)}
    (hX : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod N)).induce
      (X : Set (Fin 3 → ZMod N))).Connected)
    {L : ℝ} (hL : 1 ≤ L) (hsmall : Polymer.size N X ≤ L) (a b : (X : Set (Fin 3 → ZMod N))) :
    ∃ p : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod N)).induce
        (X : Set (Fin 3 → ZMod N))).Walk a b,
      p.IsPath ∧ p.length = ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod N)).induce
        (X : Set (Fin 3 → ZMod N))).dist a b ∧
        (p.length : ℝ) + 3 ≤ 3 * Polymer.sizeConst * L := by
  obtain ⟨p, hp, hlength⟩ := hX.exists_path_of_dist a b
  refine ⟨p, hp, hlength, ?_⟩
  rw [hlength]
  exact Polymer.dist_add_three_le hX hL hsmall a b

end AbelianGauge
