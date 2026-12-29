/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassTowerMap
public import GibbsMeasure.Model.LatticeGauge.LargeField.OctetLocality
public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentationOfAt

/-!
# Rebasing the tower: a torus of the tower as the finest torus of a tower over a lower level

The torus `(ℤ/L^p N)^ι` of the tower over `(ℤ/N)^ι` is the finest torus of the tower of depth
`k ≤ p` over `(ℤ/L^{p-k} N)^ι` (`towerSize_add`), but not definitionally. The block-spin theorems
are stated on the tori `towerSize L N k` of depth `k` with a large base (`2 M ≤ N`); the leaf's tori
are `towerSize L 2 p`. This file reads fields, domains and tower maps through the identification
of residues `castSite` / `castLink` (`LocalGaussian.lean`, the identity for equal moduli).

* The cast family: `castLink_trans`; `plaquetteHolonomy_castLink` (the holonomy of the field read
  through `castLink` is the holonomy at the cast plaquette); `layerScale_image_castSite` (the cell
  scales of the cast domains); `image_castSite_univ`; `dist_castSite_of_eq` (the lattice distance);
  `IsDomainSequence.image_castSite` (a domain sequence of depth `K` cast to an equal torus is a
  domain sequence of every depth `k ≤ K` there); `norm_plaquetteHolonomy_castLink_sub_one_le` (the
  plaquette class `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²` reads through the cast). A contour choice
  (`IsContourChoice`, on `ι → ℤ`) does not read the torus.
* The level shift: `finestAverageTower_towerSize_castLink` - for a rule `𝓐` and `a + k = K`, the
  field of level `j` of `finestAverageTower L 𝓐` over `(ℤ/L^a N)^ι` at depth `k`, of a finest field
  read through `castLink`, is its field of level `a + j` over `(ℤ/N)^ι` at depth `K`; from the base
  change `levelAverage_towerSize_castLink` of the `k`-fold average (the maps of `𝓐` at the sides
  `towerSize L (towerSize L N a) j = towerSize L N (a + j)`, `rule_apply_castLink`; the maps are
  those of `towerMapsFrom`, FourthPotential.lean), `cast_levelField_apply` and
  `levelAverage_congr_castLink`.
* The guard arithmetic: at a level `k` read by the representation of the leaf
  (`volumeFloor L y + k ≤ p`), the cube side `M = L^{m'}` divides the base `2 L^{p-k}` of the leaf's
  torus `(ℤ/2L^p)^ι` read as the tower of depth `k`, and `2 M ≤ 2 L^{p-k}`
  (`BalabanParameters.pow_m'_dvd_towerSize_sub_of_volumeFloor_add_le`, from
  `pow_dvd_towerSize_sub_and_two_mul_pow_le`); `M` is large along the order of choice
  (`EventuallyChosenAt.le_pow_m'`, at `n = 5` the guard `5 ≤ M`). The torus identity itself is
  `towerSize_towerSize_sub` (OctetLocality.lean).
* Constants before `m'`: `eventuallyChosenAt_rBary_εBary_iff` (a property of `L`, `rBary`, `εBary`
  alone holds along the order iff it holds for `L` large and odd and `rBary`, `εBary` small: its
  constants are chosen before `m'`), `EventuallyChosenAt.of_eventually_le_pow_m'` (a bound `D`
  chosen from `L`, `rBary`, `εBary` is met by `M = L^{m'}` along the order: the guards `2 C ≤ M`,
  `ϱc ≤ M` of the block-spin theorems at the leaf's cube side are discharged).
* Every guard on the constants (BLOCK-SPIN r43): `EventuallyChosenAt.of_eventually_le_pow_m₁'` (a
  bound `D` and a smallness `e > 0` chosen from `L`, `rBary`, `εBary` are met along the order by
  the first exponent letter after them, `D ≤ L^{m'₁}`, by `m'₁ ≤ m'`, and by the class constant,
  `εᵥ ≤ e`); `BalabanParameters.mul_pow_le_towerSize_of_volumeFloor_add_le` (a constant
  `ν ≤ L^{m'₁}` gives `ν L^k ≤ 2 L^p` at the leaf's levels); `le_of_le_natCast_of_thirteen_mul_lt`
  (`c ≤ M` and `13 d M L < ϱ` give `c ≤ ϱ`).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

/-! ### The cast family -/

section Cast

/-- The cast of a link along `a = b`, followed by a cast to `c`, is the cast to `c`. -/
theorem castLink_trans {ι : Type*} {a b c : ℕ} (h : a = b) (l : LatticeLink (ι → ZMod a) ι) :
    castLink b c (castLink a b l) = castLink a c l := by
  subst h
  rw [castLink_self]

/-- **The plaquette holonomy reads through the cast** along `a = b`: the holonomy of the field read
on `(ℤ/b)^ι` around a plaquette is the holonomy of the field around the cast plaquette. -/
theorem plaquetteHolonomy_castLink {ι G : Type*} [LinearOrder ι] [Group G] {a b : ℕ} (h : a = b)
    (U : LatticeLink (ι → ZMod a) ι → G) (q : LatticePlaquette (ι → ZMod b) ι) :
    plaquetteHolonomy (Pi.single · 1) (fun l ↦ U (castLink b a l)) q =
      plaquetteHolonomy (Pi.single · 1) U
        ⟨castSite ι b a q.site, q.dir1, q.dir2, q.dir1_lt_dir2⟩ := by
  subst h
  simp only [castLink_self, castSite_self]

/-- **The scale of a cell reads through the cast** along `a = b`: the layer scale `ℓ` of the cast
site for the cast domains is the layer scale of the site. -/
theorem layerScale_image_castSite {ι : Type*} [Fintype ι] {a b : ℕ} (h : a = b) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod a)) (x : ι → ZMod a) :
    Multiscale.layerScale L k (fun j ↦ (Ω j).image (castSite ι a b)) (castSite ι a b x) =
      Multiscale.layerScale L k Ω x := by
  subst h
  have he : castSite ι a a = id := funext (castSite_self a)
  simp only [he, Finset.image_id, id]

/-- **The cast along `a = b` is onto**: the cast of the whole torus is the whole torus. -/
theorem image_castSite_univ {ι : Type*} [Fintype ι] [LinearOrder ι] {a b : ℕ} [NeZero a]
    [NeZero b] (h : a = b) :
    (Finset.univ : Finset (ι → ZMod a)).image (castSite ι a b) = Finset.univ := by
  subst h
  have he : castSite ι a a = id := funext (castSite_self a)
  rw [he, Finset.image_id]

/-- **The cast along `a = b` is an isometry of the lattice distance** (the distance of the
Cayley graph of the unit steps). -/
theorem dist_castSite_of_eq {ι : Type*} [LinearOrder ι] {a b : ℕ} (h : a = b)
    (x y : ι → ZMod a) :
    (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod b))).dist
        (castSite ι a b x) (castSite ι a b y) =
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod a))).dist x y := by
  subst h
  rw [castSite_self, castSite_self]

/-- **A domain sequence read on an equal torus, at a lower depth**: a domain sequence of depth `K`
on `(ℤ/L^K N₁)^ι`, cast to an equal torus `(ℤ/L^k N₂)^ι` with `k ≤ K`, is a domain sequence of
depth `k` there (the cubes and the separation are read through the residues and the lattice
distance, which the cast keeps). -/
theorem _root_.LatticeGauge.IsDomainSequence.image_castSite {ι : Type*} [Fintype ι]
    [LinearOrder ι] {L N₁ K N₂ k M : ℕ} [NeZero L] [NeZero N₁] [NeZero N₂] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N₁ K))} (hΩ : IsDomainSequence L N₁ K M ϱ Ω)
    (hk : k ≤ K) (h : towerSize L N₁ K = towerSize L N₂ k) :
    IsDomainSequence L N₂ k M ϱ
      (fun j ↦ (Ω j).image (castSite ι (towerSize L N₁ K) (towerSize L N₂ k))) where
  antitone j hj := Finset.image_subset_image (hΩ.antitone j (by omega))
  cubes j hj x y hxy hx := by
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image.2 ⟨castSite ι _ _ y, hΩ.cubes j (by omega) x₀ _ (fun μ ↦ ?_) hx₀,
      castSite_castSite h.symm y⟩
    have h1 := hxy μ
    rw [val_castSite_of_eq h x₀ μ] at h1
    rw [val_castSite_of_eq h.symm y μ]
    exact h1
  separated j hj x hx y hy := by
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.1 hy
    have hx₀ : castSite ι _ _ x ∉ Ω j := fun hx' ↦
      hx (Finset.mem_image.2 ⟨_, hx', castSite_castSite h.symm x⟩)
    have h1 := hΩ.separated j (by omega) _ hx₀ y₀ hy₀
    rw [← castSite_castSite h.symm x, dist_castSite_of_eq h]
    exact h1

/-- **The plaquette class reads through the cast** along `a = b`: if every plaquette of `U` is
within `ε ℓ(p)⁻²` of `1` (read through `φ`) for the domains `Ω`, then every plaquette of the field
read on `(ℤ/b)^ι` is within `ε ℓ(p)⁻²` of `1` for the cast domains. -/
theorem norm_plaquetteHolonomy_castLink_sub_one_le {ι G B : Type*} [Fintype ι] [LinearOrder ι]
    [Group G] [CStarAlgebra B] (φ : G →* unitary B) {a b : ℕ} (h : a = b) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod a)) (U : LatticeLink (ι → ZMod a) ι → G) {ε : ℝ}
    (hU : ∀ q : LatticePlaquette (ι → ZMod a) ι,
      ‖((φ (plaquetteHolonomy (Pi.single · 1) U q) : unitary B) : B) - 1‖ ≤
        ε / Multiscale.layerScale L k Ω q.site ^ 2) (q : LatticePlaquette (ι → ZMod b) ι) :
    ‖((φ (plaquetteHolonomy (Pi.single · 1) (fun l ↦ U (castLink b a l)) q) : unitary B) : B) -
        1‖ ≤ ε / Multiscale.layerScale L k (fun j ↦ (Ω j).image (castSite ι a b)) q.site ^ 2 := by
  subst h
  have he : castSite ι a a = id := funext (castSite_self a)
  simpa only [castLink_self, he, Finset.image_id] using hU q

end Cast

/-! ### The level shift of the tower map of a rule -/

section Shift

/-- **A field cast along an equality of levels is the field read through `castLink`**. -/
theorem cast_levelField_apply {ι n : Type*} [Fintype n] [DecidableEq n] {L N K₁ K₂ : ℕ}
    (e : K₁ = K₂) (U : LevelField ι n L N K₁) (l : LatticeLink (ι → ZMod (towerSize L N K₂)) ι) :
    cast (congrArg (LevelField ι n L N) e) U l =
      U (castLink (towerSize L N K₂) (towerSize L N K₁) l) := by
  subst e
  rw [castLink_self]
  rfl

/-- **A rule commutes with the cast along an equality of sides**: for a rule `𝓐` (one map per
torus side, from the fields of `(ℤ/L s)^ι` to the fields of `(ℤ/s)^ι`) and `s = s'`, the map at
`s` read on `(ℤ/s')^ι` is the map at `s'` of the field read on `(ℤ/L s')^ι`. -/
theorem rule_apply_castLink {ι G : Type*} {L s s' : ℕ} (h : s = s')
    (𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → G) → LatticeLink (ι → ZMod M) ι → G)
    (U : LatticeLink (ι → ZMod (L * s)) ι → G) (l : LatticeLink (ι → ZMod s') ι) :
    𝓐 s U (castLink s' s l) = 𝓐 s' (fun l' ↦ U (castLink (L * s') (L * s) l')) l := by
  subst h
  simp only [castLink_self]

/-- **The average on the tower over a level is the average on the shifted levels** (the tower over
`(ℤ/L^a N)^ι` is the tower over `(ℤ/N)^ι` from the level `a`, `towerSize_add`): for a rule `𝓐`,
the `k`-fold average from the level `m + k` to the level `m` of the tower over `(ℤ/L^a N)^ι`, by
the maps of `𝓐` at its sides, is the `k`-fold average from the level `a + m + k` to the level
`a + m` of the tower over `(ℤ/N)^ι`, by the maps of `𝓐` at its sides, of the field read through
`castLink`, on the cast link. -/
theorem levelAverage_towerSize_castLink {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n]
    [DecidableEq n] {L : ℕ}
    (𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) (N a m : ℕ) :
    ∀ (k : ℕ) (U : LevelField ι n L (towerSize L N a) (m + k))
      (c : LatticeLink (ι → ZMod (towerSize L (towerSize L N a) m)) ι),
      levelAverage L (towerSize L N a) m k U c (fun j ↦ 𝓐 (towerSize L (towerSize L N a) j)) =
        levelAverage L N (a + m) k
          (fun l ↦ U (castLink (towerSize L N (a + m + k)) (towerSize L (towerSize L N a) (m + k))
            l))
          (castLink (towerSize L (towerSize L N a) m) (towerSize L N (a + m)) c)
          (fun j ↦ 𝓐 (towerSize L N j))
  | 0, U, c => by
    change U c = U (castLink (towerSize L N (a + m)) (towerSize L (towerSize L N a) m)
      (castLink (towerSize L (towerSize L N a) m) (towerSize L N (a + m)) c))
    rw [castLink_castLink (towerSize_add L N a m).symm]
  | k + 1, U, c => by
    have hs : towerSize L (towerSize L N a) (m + k) = towerSize L N (a + m + k) := by
      rw [Nat.add_assoc, towerSize_add L N a (m + k)]
    refine (levelAverage_towerSize_castLink 𝓐 N a m k
      (𝓐 (towerSize L (towerSize L N a) (m + k)) U) c).trans ?_
    exact congrArg (fun X ↦ levelAverage L N (a + m) k X
      (castLink (towerSize L (towerSize L N a) m) (towerSize L N (a + m)) c)
      (fun j ↦ 𝓐 (towerSize L N j)))
      (funext fun l ↦ rule_apply_castLink hs 𝓐 U l)

/-- **The average reads its field through `castLink` along an equality of step counts**: for
`d = d'`, two fields of the levels `m + d` and `m + d'` that agree through `castLink` have the same
average on the level `m`, by any one-step maps. -/
theorem levelAverage_congr_castLink {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n]
    [DecidableEq n] {L N m d d' : ℕ} (h : d = d') (U : LevelField ι n L N (m + d))
    (U' : LevelField ι n L N (m + d'))
    (hU : ∀ l, U l = U' (castLink (towerSize L N (m + d)) (towerSize L N (m + d')) l))
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) :
    levelAverage L N m d U c A = levelAverage L N m d' U' c A := by
  subst h
  have hUU : U = U' := funext fun l ↦ (hU l).trans (by rw [castLink_self])
  rw [hUU]

/-- **The level shift of the tower map of a rule** (the tower over `(ℤ/L^a N)^ι` is the tower over
`(ℤ/N)^ι` from the level `a`, `towerSize_add`): for a rule `𝓐` and `a + k = K`, the field of level
`j` of the tower map `finestAverageTower L 𝓐` over `(ℤ/L^a N)^ι` at depth `k`, of the finest field
`U` of `(ℤ/L^K N)^ι` read through `castLink`, is the field of level `a + j` of the tower map over
`(ℤ/N)^ι` at depth `K` of `U`, on the cast link; at every level `j` (both are `1` above the finest
level). The one-step maps read `towerSize L N (a + j) = towerSize L (towerSize L N a) j`. -/
theorem finestAverageTower_towerSize_castLink {ι n : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype n] [DecidableEq n] {L : ℕ}
    (𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) (N a k K : ℕ) (hK : a + k = K)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.specialUnitaryGroup n ℂ) (j : ℕ)
    (l : LatticeLink (ι → ZMod (towerSize L (towerSize L N a) j)) ι) :
    finestAverageTower L 𝓐 (towerSize L N a) k
        (fun l ↦ U (castLink (towerSize L (towerSize L N a) k) (towerSize L N K) l)) j l =
      finestAverageTower L 𝓐 N K U (a + j)
        (castLink (towerSize L (towerSize L N a) j) (towerSize L N (a + j)) l) := by
  subst hK
  by_cases hj : j ≤ k
  · have hj' : a + j ≤ a + k := by omega
    simp only [finestAverageTower_apply, finestAverage, hj, hj', ↓reduceDIte]
    refine (levelAverage_towerSize_castLink 𝓐 N a j (k - j) _ l).trans ?_
    refine levelAverage_congr_castLink (by omega) _ _ (fun l' ↦ ?_) _ _
    have e1 : towerSize L N (a + j + (k - j)) = towerSize L (towerSize L N a) (j + (k - j)) := by
      rw [Nat.add_assoc, towerSize_add L N a (j + (k - j))]
    have e2 : towerSize L (towerSize L N a) (j + (k - j)) = towerSize L (towerSize L N a) k := by
      rw [Nat.add_sub_cancel' hj]
    have e4 : towerSize L N (a + j + (k - j)) = towerSize L N (a + j + (a + k - (a + j))) :=
      congrArg (towerSize L N) (by omega)
    rw [cast_levelField_apply (Nat.add_sub_cancel' hj).symm,
      cast_levelField_apply (Nat.add_sub_cancel' hj').symm]
    rw [castLink_trans e1, castLink_trans (e1.trans e2), castLink_trans e4]
  · have hj' : ¬ a + j ≤ a + k := by omega
    simp only [finestAverageTower_apply, finestAverage, hj, hj', ↓reduceDIte]

end Shift

end LatticeGauge.LargeField

/-! ### The guard arithmetic of the leaf's tori -/

namespace LatticeGauge

open Filter

/-- **The cubes of side `L^m` tile the base of the leaf's torus over a lower level**: for `L ≥ 1`
and `m + k ≤ p`, `L^m ∣ 2 L^{p-k}` and `2 L^m ≤ 2 L^{p-k}`. -/
theorem pow_dvd_towerSize_sub_and_two_mul_pow_le {L m k p : ℕ} (hL : 1 ≤ L) (h : m + k ≤ p) :
    L ^ m ∣ towerSize L 2 (p - k) ∧ 2 * L ^ m ≤ towerSize L 2 (p - k) := by
  rw [towerSize_eq]
  have hm : m ≤ p - k := by omega
  refine ⟨Dvd.dvd.mul_right (pow_dvd_pow L hm) 2, ?_⟩
  rw [mul_comm 2]
  exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right hL hm)

/-- **The guard arithmetic of the leaf's tori** (CMP 109 Theorem 3 at the levels of [CA]): at a
level `k` read by the representation (`volumeFloor L y + k ≤ p`, so `11 + m' + k ≤ p`), the cube
side `M = L^{m'}` divides the base `2 L^{p-k}` of the torus `(ℤ/2L^p)^ι` read as the tower of
depth `k` over `(ℤ/2L^{p-k})^ι`, and `2 M ≤ 2 L^{p-k}`. -/
theorem BalabanParameters.pow_m'_dvd_towerSize_sub_of_volumeFloor_add_le (𝔭 : BalabanParameters)
    {L p k : ℕ} {y : ℝ} (hL : 1 ≤ L) (h : 𝔭.volumeFloor L y + k ≤ p) :
    L ^ 𝔭.m' ∣ towerSize L 2 (p - k) ∧ 2 * L ^ 𝔭.m' ≤ towerSize L 2 (p - k) :=
  pow_dvd_towerSize_sub_and_two_mul_pow_le hL (by
    have := 𝔭.add_le_of_volumeFloor_add_le h
    omega)

/-- **The cube side `M = L^{m'}` is large along the order of choice**: for every `n`, far enough
along the order with the class constant, `n ≤ L^{m'}` (`L ≥ 2` eventually and `m'` is chosen
upward after `L`, [CA] Stage 6). At `n = 5` it is the guard `5 ≤ M` of the block-spin theorems. -/
theorem EventuallyChosenAt.le_pow_m' (n : ℕ) : EventuallyChosenAt fun L 𝔭 _ _ ↦ n ≤ L ^ 𝔭.m' := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  intro _
  iterate 6 refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_ge_atTop n] with m' hm'
  iterate 9 refine Eventually.of_forall fun _ ↦ ?_
  calc n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    _ ≤ L ^ n := Nat.pow_le_pow_left hL n
    _ ≤ L ^ m' := Nat.pow_le_pow_right (by omega) hm'

open scoped Topology in
/-- **A property of `L`, `rBary`, `εBary` alone is chosen far enough along the order with the class
constant iff it holds for `L` large and odd and `rBary`, `εBary` small**: the letters before `L`
and after `εBary` range over filters that are not trivial, and the property does not read them. A
constant of such a property is chosen from `L`, `rBary`, `εBary` only, before `m'`. -/
theorem eventuallyChosenAt_rBary_εBary_iff {P : ℕ → ℝ → ℝ → Prop} :
    (EventuallyChosenAt fun L 𝔭 _ _ ↦ P L 𝔭.rBary 𝔭.εBary) ↔
      ∀ᶠ L in atTop, Odd L → ∀ᶠ rB in 𝓝[>] (0 : ℝ), ∀ᶠ εB in 𝓝[>] (0 : ℝ), P L rB εB := by
  simp only [EventuallyChosenAt, Filter.eventually_const]

open scoped Topology in
/-- **Constants chosen from `L`, `rBary`, `εBary`, before `m'`**: if `P` holds for `L` large and odd
and `rBary`, `εBary` small, and from `P L rB εB` one gets a bound `D` (chosen from `L`, `rB`, `εB`
only) such that `R` holds at every parameter tuple with these `rBary`, `εBary` whose cube side
`M = L^{m'}` is at least `D`, then `R` is chosen far enough along the order with the class
constant: `m'` is chosen upward after `L`, `rBary`, `εBary` ([CA] Stage 6) and `L^{m'} → ∞`. The
guards `2 C ≤ M`, `ϱc ≤ M` of the block-spin theorems at `M = L^{m'}` are discharged this way, at
`D = max (2 C) ϱc` (`EventuallyChosenAt.le_pow_m'` is the case of a constant `D`). -/
theorem EventuallyChosenAt.of_eventually_le_pow_m' {P : ℕ → ℝ → ℝ → Prop}
    {R : ℕ → BalabanParameters → ℝ → ℝ → Prop}
    (hP : ∀ᶠ L in atTop, Odd L → ∀ᶠ rB in 𝓝[>] (0 : ℝ), ∀ᶠ εB in 𝓝[>] (0 : ℝ), P L rB εB)
    (hR : ∀ L rB εB, P L rB εB → ∃ D : ℝ, ∀ (𝔭 : BalabanParameters) (εᵥ γ : ℝ),
      𝔭.rBary = rB → 𝔭.εBary = εB → D ≤ ((L ^ 𝔭.m' : ℕ) : ℝ) → R L 𝔭 εᵥ γ) :
    EventuallyChosenAt R := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [hP, eventually_ge_atTop 2] with L hP hL2 hL
  filter_upwards [hP hL] with rB hP
  filter_upwards [hP] with εB hP
  obtain ⟨D, hD⟩ := hR L rB εB hP
  iterate 4 refine Eventually.of_forall fun _ ↦ ?_
  have hm : ∀ᶠ m' : ℕ in atTop, D ≤ (L : ℝ) ^ m' :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).eventually_ge_atTop D
  filter_upwards [hm] with m' hm'
  iterate 9 refine Eventually.of_forall fun _ ↦ ?_
  exact hD _ _ _ rfl rfl (by rw [Nat.cast_pow]; exact hm')

open scoped Topology in
/-- **Every guard on constants chosen from `L`, `rBary`, `εBary`, at the letters chosen after
them**: if `P` holds for `L` large and odd and `rBary`, `εBary` small, and from `P L rB εB` one gets
a bound `D` and a smallness `e > 0` (chosen from `L`, `rB`, `εB` only) such that `R` holds at every
parameter tuple with these `rBary`, `εBary` with `D ≤ L^{m'₁}`, `m'₁ ≤ m'` and class constant
`εᵥ ≤ e`, then `R` is chosen far enough along the order with the class constant: `m'₁` (the exponent
of the large cubes `M₁`, [CA] Stage 5) is the first exponent chosen upward after `L`, `rBary`,
`εBary`, the class constant `εᵥ` is chosen small after `m'₁`, `r'₁`, and `m'` upward after `εᵥ`
(`EventuallyChosenAt`). A bound `D ≤ L^{m'₁}` is then met by every power `L^m` with `m'₁ ≤ m` (the
large cubes `M₁ = L^{m'₁}` of the tower condition (iv), the cubes `M = L^{m'}` of the domains, the
separation `R₁ = L^{r'₁}` once `m'₁ ≤ r'₁`) and, with `m'₁ ≤ m'`, by the torus `2 L^p` at the leaf's
levels; a smallness `εᵥ ≤ e` by every plaquette constant `ε ≤ εᵥ`. -/
theorem EventuallyChosenAt.of_eventually_le_pow_m₁' {P : ℕ → ℝ → ℝ → Prop}
    {R : ℕ → BalabanParameters → ℝ → ℝ → Prop}
    (hP : ∀ᶠ L in atTop, Odd L → ∀ᶠ rB in 𝓝[>] (0 : ℝ), ∀ᶠ εB in 𝓝[>] (0 : ℝ), P L rB εB)
    (hR : ∀ L rB εB, P L rB εB → ∃ D e : ℝ, 0 < e ∧ ∀ (𝔭 : BalabanParameters) (εᵥ γ : ℝ),
      𝔭.rBary = rB → 𝔭.εBary = εB → D ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) → 𝔭.m₁' ≤ 𝔭.m' → εᵥ ≤ e →
        R L 𝔭 εᵥ γ) :
    EventuallyChosenAt R := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [hP, eventually_ge_atTop 2] with L hP hL2 hL
  filter_upwards [hP hL] with rB hP
  filter_upwards [hP] with εB hP
  obtain ⟨D, e, he, hD⟩ := hR L rB εB hP
  refine Eventually.of_forall fun _ ↦ ?_
  have hm : ∀ᶠ m : ℕ in atTop, D ≤ (L : ℝ) ^ m :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).eventually_ge_atTop D
  filter_upwards [hm] with m₁ hm₁
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [Ioo_mem_nhdsGT he] with εᵥ hεᵥ
  filter_upwards [eventually_ge_atTop m₁] with m' hm'
  iterate 9 refine Eventually.of_forall fun _ ↦ ?_
  exact hD _ _ _ rfl rfl (by rw [Nat.cast_pow]; exact hm₁) hm' hεᵥ.2.le

/-- **A constant below the large cubes fits the leaf's tori**: at a level `k` read by the
representation (`volumeFloor L y + k ≤ p`, so `11 + m' + k ≤ p`), a constant `ν ≤ L^{m'₁}` with
`m'₁ ≤ m'` satisfies `ν L^k ≤ 2 L^p` (the guard `ν L^k ≤ L^k N` of the block-spin theorems on the
leaf's torus). -/
theorem BalabanParameters.mul_pow_le_towerSize_of_volumeFloor_add_le (𝔭 : BalabanParameters)
    {L p k ν : ℕ} {y : ℝ} (hL : 1 ≤ L) (hν : ν ≤ L ^ 𝔭.m₁') (hm : 𝔭.m₁' ≤ 𝔭.m')
    (h : 𝔭.volumeFloor L y + k ≤ p) : ν * L ^ k ≤ towerSize L 2 p := by
  have h' := 𝔭.add_le_of_volumeFloor_add_le h
  rw [towerSize_eq]
  calc ν * L ^ k ≤ L ^ 𝔭.m₁' * L ^ k := Nat.mul_le_mul_right _ hν
    _ = L ^ (𝔭.m₁' + k) := (pow_add L _ _).symm
    _ ≤ L ^ p := Nat.pow_le_pow_right hL (by omega)
    _ ≤ L ^ p * 2 := Nat.le_mul_of_pos_right _ (by norm_num)

/-- **A constant below the cube side is below a separation `ϱ > 13 d M L`**: `c ≤ M`, `d, L ≥ 1`
and `13 d M L < ϱ` give `c ≤ ϱ` (the guard `ϱc ≤ ϱ` of the block-spin theorems from their
hypothesis `13 |ι| M L < ϱ` and the discharged `ϱc ≤ M`). -/
theorem le_of_le_natCast_of_thirteen_mul_lt {c ϱ : ℝ} {d M L : ℕ} (hc : c ≤ M) (hd : 1 ≤ d)
    (hL : 1 ≤ L) (h : 13 * d * M * L < ϱ) : c ≤ ϱ := by
  have h1 : M ≤ 13 * d * M * L :=
    calc M = 1 * 1 * M * 1 := by ring
      _ ≤ 13 * d * M * L := by gcongr; omega
  have h2 : (M : ℝ) ≤ 13 * d * M * L := by exact_mod_cast h1
  linarith

open scoped Topology in
/-- **`EventuallyChosenAt.of_eventually_le_pow_m₁'` with the chosen constants, the bound and the
smallness exported as functions of `L`, `rBary`, `εBary`** (RV342 F1: constants chosen before every
later letter of the order): if from `P L rB εB` one gets constants `c : T`, a bound `D` and a
smallness `e > 0`, all chosen from `L`, `rB`, `εB` only, such that `R c` holds at every parameter
tuple with these `rBary`, `εBary` with `D ≤ L^{m'₁}`, `m'₁ ≤ m'` and class constant `εᵥ ≤ e`, then
there are functions `C`, `D`, `e` of `(L, rBary, εBary)` with, far enough along the order with the
class constant, `0 < e`, `D ≤ L^{m'₁}`, `m'₁ ≤ m'`, `εᵥ ≤ e` and `R (C L rBary εBary)`
(`Classical.choice` on the triple; `EventuallyChosenAt.of_eventually_le_pow_m₁'`). -/
theorem EventuallyChosenAt.exists_fun_of_eventually_le_pow_m₁' {T : Type*} [Nonempty T]
    {P : ℕ → ℝ → ℝ → Prop} {R : T → ℕ → BalabanParameters → ℝ → ℝ → Prop}
    (hP : ∀ᶠ L in atTop, Odd L → ∀ᶠ rB in 𝓝[>] (0 : ℝ), ∀ᶠ εB in 𝓝[>] (0 : ℝ), P L rB εB)
    (hR : ∀ L rB εB, P L rB εB → ∃ (c : T) (D e : ℝ), 0 < e ∧
      ∀ (𝔭 : BalabanParameters) (εᵥ γ : ℝ), 𝔭.rBary = rB → 𝔭.εBary = εB →
        D ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) → 𝔭.m₁' ≤ 𝔭.m' → εᵥ ≤ e → R c L 𝔭 εᵥ γ) :
    ∃ (C : ℕ → ℝ → ℝ → T) (D e : ℕ → ℝ → ℝ → ℝ), EventuallyChosenAt fun L 𝔭 εᵥ γ ↦
      0 < e L 𝔭.rBary 𝔭.εBary ∧ D L 𝔭.rBary 𝔭.εBary ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧
        𝔭.m₁' ≤ 𝔭.m' ∧ εᵥ ≤ e L 𝔭.rBary 𝔭.εBary ∧ R (C L 𝔭.rBary 𝔭.εBary) L 𝔭 εᵥ γ := by
  classical
  have hex : ∀ L rB εB, ∃ x : T × ℝ × ℝ, P L rB εB → 0 < x.2.2 ∧
      ∀ (𝔭 : BalabanParameters) (εᵥ γ : ℝ), 𝔭.rBary = rB → 𝔭.εBary = εB →
        x.2.1 ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) → 𝔭.m₁' ≤ 𝔭.m' → εᵥ ≤ x.2.2 → R x.1 L 𝔭 εᵥ γ :=
    fun L rB εB ↦ by
      by_cases h : P L rB εB
      · obtain ⟨c, D, e, he, H⟩ := hR L rB εB h
        exact ⟨(c, D, e), fun _ ↦ ⟨he, H⟩⟩
      · exact ⟨(Classical.arbitrary T, 0, 0), fun h' ↦ absurd h' h⟩
  choose x hx using hex
  refine ⟨fun L rB εB ↦ (x L rB εB).1, fun L rB εB ↦ (x L rB εB).2.1,
    fun L rB εB ↦ (x L rB εB).2.2, EventuallyChosenAt.of_eventually_le_pow_m₁' hP
      fun L rB εB hp ↦ ⟨(x L rB εB).2.1, (x L rB εB).2.2, (hx L rB εB hp).1,
        fun 𝔭 εᵥ γ hrB hεB hD hm he ↦ ?_⟩⟩
  subst hrB hεB
  exact ⟨(hx L _ _ hp).1, hD, hm, he, (hx L _ _ hp).2 𝔭 εᵥ γ rfl rfl hD hm he⟩

open scoped Topology in
/-- **Seven constants exported as functions of `L`, `rBary`, `εBary`** (the case of seven real
constants of `EventuallyChosenAt.exists_fun_of_eventually_le_pow_m₁'`, curried, the shape of the
leaf forms of the block-spin frame theorems; RV342 F1): if from `P L rB εB` one gets constants
`c₁, …, c₇`, a bound `D` and a smallness `e > 0`, chosen from `L`, `rB`, `εB` only, such that
`R c₁ … c₇` holds at every parameter tuple with these `rBary`, `εBary`, `D ≤ L^{m'₁}`, `m'₁ ≤ m'`
and `εᵥ ≤ e`, then there are functions `C₁, …, C₇` of `(L, rBary, εBary)` with
`R (C₁ L rBary εBary) … (C₇ L rBary εBary)` far enough along the order with the class constant. -/
theorem EventuallyChosenAt.exists_fun_seven_of_eventually_le_pow_m₁' {P : ℕ → ℝ → ℝ → Prop}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → BalabanParameters → ℝ → ℝ → Prop}
    (hP : ∀ᶠ L in atTop, Odd L → ∀ᶠ rB in 𝓝[>] (0 : ℝ), ∀ᶠ εB in 𝓝[>] (0 : ℝ), P L rB εB)
    (hR : ∀ L rB εB, P L rB εB → ∃ c₁ c₂ c₃ c₄ c₅ c₆ c₇ D e : ℝ, 0 < e ∧
      ∀ (𝔭 : BalabanParameters) (εᵥ γ : ℝ), 𝔭.rBary = rB → 𝔭.εBary = εB →
        D ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) → 𝔭.m₁' ≤ 𝔭.m' → εᵥ ≤ e → R c₁ c₂ c₃ c₄ c₅ c₆ c₇ L 𝔭 εᵥ γ) :
    ∃ C₁ C₂ C₃ C₄ C₅ C₆ C₇ : ℕ → ℝ → ℝ → ℝ, EventuallyChosenAt fun L 𝔭 εᵥ γ ↦
      R (C₁ L 𝔭.rBary 𝔭.εBary) (C₂ L 𝔭.rBary 𝔭.εBary) (C₃ L 𝔭.rBary 𝔭.εBary)
        (C₄ L 𝔭.rBary 𝔭.εBary) (C₅ L 𝔭.rBary 𝔭.εBary) (C₆ L 𝔭.rBary 𝔭.εBary)
        (C₇ L 𝔭.rBary 𝔭.εBary) L 𝔭 εᵥ γ := by
  obtain ⟨C, _D, _e, H⟩ := EventuallyChosenAt.exists_fun_of_eventually_le_pow_m₁'
    (T := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
    (R := fun c L 𝔭 εᵥ γ ↦ R c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2
      L 𝔭 εᵥ γ) hP fun L rB εB hp ↦ by
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, D, e, he, H⟩ := hR L rB εB hp
      exact ⟨(c₁, c₂, c₃, c₄, c₅, c₆, c₇), D, e, he, H⟩
  exact ⟨fun L a b ↦ (C L a b).1, fun L a b ↦ (C L a b).2.1, fun L a b ↦ (C L a b).2.2.1,
    fun L a b ↦ (C L a b).2.2.2.1, fun L a b ↦ (C L a b).2.2.2.2.1,
    fun L a b ↦ (C L a b).2.2.2.2.2.1, fun L a b ↦ (C L a b).2.2.2.2.2.2,
    H.mono fun _ _ _ _ h ↦ h.2.2.2.2⟩

open scoped Topology in
/-- **The package read at every `(L, rBary, εBary)`** (RV342 F1): an implication
`P L rB εB → Q L rB εB` at every `(L, rB, εB)`, with `P` the property of the package `hP` (it holds
for `L` large and odd and `rB`, `εB` small). The leaf forms of the block-spin frame theorems apply
`choose!` to it: their constants are then functions of `(L, rBary, εBary)`, chosen before every
later letter of the order, and neither `P` nor `Q` is written out again (`Q` is the conclusion of
the frame theorem, read off its proof). -/
theorem forall_imp_of_eventually_rBary_εBary {P Q : ℕ → ℝ → ℝ → Prop}
    (_hP : ∀ᶠ L in atTop, Odd L → ∀ᶠ rB in 𝓝[>] (0 : ℝ), ∀ᶠ εB in 𝓝[>] (0 : ℝ), P L rB εB)
    (h : ∀ L rB εB, P L rB εB → Q L rB εB) : ∀ L rB εB, P L rB εB → Q L rB εB :=
  h

end LatticeGauge

/-- info: 'LatticeGauge.LargeField.castLink_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.castLink_trans

/-- info:
'LatticeGauge.LargeField.plaquetteHolonomy_castLink'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.plaquetteHolonomy_castLink

/-- info:
'LatticeGauge.LargeField.layerScale_image_castSite'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.layerScale_image_castSite

/-- info:
'LatticeGauge.LargeField.image_castSite_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.image_castSite_univ

/-- info:
'LatticeGauge.LargeField.dist_castSite_of_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.dist_castSite_of_eq

/-- info:
'LatticeGauge.IsDomainSequence.image_castSite'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsDomainSequence.image_castSite

/-- info:
'LatticeGauge.LargeField.norm_plaquetteHolonomy_castLink_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.norm_plaquetteHolonomy_castLink_sub_one_le

/-- info:
'LatticeGauge.LargeField.cast_levelField_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.cast_levelField_apply

/-- info:
'LatticeGauge.LargeField.rule_apply_castLink'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.rule_apply_castLink

/-- info:
'LatticeGauge.LargeField.levelAverage_towerSize_castLink'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.levelAverage_towerSize_castLink

/-- info:
'LatticeGauge.LargeField.levelAverage_congr_castLink'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.levelAverage_congr_castLink

/-- info:
'LatticeGauge.LargeField.finestAverageTower_towerSize_castLink'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.finestAverageTower_towerSize_castLink

/-- info:
'LatticeGauge.pow_dvd_towerSize_sub_and_two_mul_pow_le'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pow_dvd_towerSize_sub_and_two_mul_pow_le

/-- info:
'LatticeGauge.BalabanParameters.pow_m'_dvd_towerSize_sub_of_volumeFloor_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.BalabanParameters.pow_m'_dvd_towerSize_sub_of_volumeFloor_add_le

/-- info:
'LatticeGauge.EventuallyChosenAt.le_pow_m''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.EventuallyChosenAt.le_pow_m'

/-- info:
'LatticeGauge.eventuallyChosenAt_rBary_εBary_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_rBary_εBary_iff

/-- info:
'LatticeGauge.EventuallyChosenAt.of_eventually_le_pow_m''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.EventuallyChosenAt.of_eventually_le_pow_m'

/-- info:
'LatticeGauge.EventuallyChosenAt.of_eventually_le_pow_m₁''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.EventuallyChosenAt.of_eventually_le_pow_m₁'

/-- info:
'LatticeGauge.BalabanParameters.mul_pow_le_towerSize_of_volumeFloor_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.BalabanParameters.mul_pow_le_towerSize_of_volumeFloor_add_le

/-- info:
'LatticeGauge.le_of_le_natCast_of_thirteen_mul_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.le_of_le_natCast_of_thirteen_mul_lt

/-- info:
'LatticeGauge.EventuallyChosenAt.exists_fun_of_eventually_le_pow_m₁''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.EventuallyChosenAt.exists_fun_of_eventually_le_pow_m₁'

/-- info:
'LatticeGauge.EventuallyChosenAt.exists_fun_seven_of_eventually_le_pow_m₁''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.EventuallyChosenAt.exists_fun_seven_of_eventually_le_pow_m₁'

/-- info:
'LatticeGauge.forall_imp_of_eventually_rBary_εBary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.forall_imp_of_eventually_rBary_εBary
