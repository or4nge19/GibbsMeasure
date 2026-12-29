/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalizedHessian
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepCounting

/-!
# The companion of a family of pointed terms on the infinite lattice

YM3_main.tex (upstream `5d883a6`) §"Local charts between lattices" (L38360–38406): a local
construction on a family of tori is compared between torus sizes through charts on the halos of
near domains; "it gives a unique infinite-lattice value on every finite domain that embeds in some
member of the chosen family of tori: choose an embedding, evaluate there" (L38400–38404). rs113
§7.1: the companion is defined by transporting the input on a finite lifted domain to an admitted
torus containing its halo, evaluating the finite constructor, and reading the value; the torus is
the one of least side exponent admitting the halo.

Conventions (as `LocalizedHessian`): on the infinite lattice the output level `j` carries cube
labels `q ∈ ℤ^ι` of the centred cubes of side `S = M L^j` in fine units (`centredCubeSites`), base
points `z ∈ ℤ^ι` in level-`j` units, and pairs on the fine lattice `ℤ^ι`. The torus is the tower of
depth `K = j` over `(ℤ/N)^ι`, `N = 2 L^m` (`towerSize L N j` fine sites, the level-`j` torus `N`,
corner cubes `cubeIndex`).

* `haloSites L M j nₑ X`: the fine sites of the halo `X̂^+` (II-15-10, L38364–38367): the sites of
  the cubes within `nₑ` cube layers of `X` (`cellNbhd`), the source's distance `nₑ L M` in the
  units of the height `j - 1`, i.e. `nₑ` cubes of side `M L^j` in fine units.
* `IsNearHalo L M j nₑ T X`: the halo lies in a cuboid with all sides less than `T / 2` (`T` the
  fine side of the torus; L38359–38363, "near").
* `IsAdmittedSide D j nₑ X m`: the torus `N = 2 L^m` tiles by the cubes (`M ∣ N`), has
  `s ≥ C_L M` with `C_L = 8 nₑ L` (L38349–38350; `s = L N` the level-`(j-1)` side), and carries
  the halo of `X` near.
* `fineChart`, `fineLinkChart`, `cubeChart`, `pointChart`: the zero-translation chart (II-15-12,
  L38379–38384) from the infinite lattice to the torus: fine sites shift by `⌊S/2⌋`, level-`j`
  points by `⌊M/2⌋`, cube labels are unchanged (the centred cube `q` goes to the corner cube `q`).
* `transportPair`: the pair carried to the torus on the links inner to the halo, extended by the
  identity and zero (rs113 §7.1: the constructor reads only the incident fields).
* `pointedCompanion D j nₑ finite X z P`: the value of the slot `j` of `finite N j` at the charted
  data on the admitted torus of least exponent `m`; zero if no exponent is admitted.

The independence of the admitted torus and of the extension (chart consistency, II-15-12 and
L43873–43883), the identity of the cores, and the agreement with the finite terms on non-wrapping
domains are owed theorems on the actual finite constructor; they are not used here.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Halos and admitted tori -/

/-- **The fine sites of the halo** `X̂^+` (YM3_main II-15-10, L38364–38367): the sites of the
centred cubes (side `M L^j`) within `nₑ` cube layers of the lifted domain `X` (`cellNbhd`); the
halo width `nₑ L M` of the source is in the units of the height `j - 1`, where the level-`j` cubes
have side `L M`. -/
def haloSites (L M j nₑ : ℕ) (X : Finset (ι → ℤ)) : Finset (ι → ℤ) :=
  (cellNbhd nₑ X).biUnion (centredCubeSites (M * L ^ j))

/-- **A near halo** (L38359–38363): the halo of `X` lies in a cuboid with all side lengths less
than half the fine side `T` of the torus. The closed halo has extent one more than the spread of
its sites in every direction. -/
def IsNearHalo (L M j nₑ T : ℕ) (X : Finset (ι → ℤ)) : Prop :=
  ∀ ν, ∀ u ∈ haloSites L M j nₑ X, ∀ u' ∈ haloSites L M j nₑ X, 2 * (u ν - u' ν + 1) < T

/-- **An admitted torus side exponent** `m` for the domain `X` at level `j` (L38346–38367): the
torus `N = 2 L^m` is tiled by the cubes (`M ∣ N`), its side at the height `j - 1` (`L N`) is at
least `C_L M` with `C_L = 8 nₑ L`, and the halo of `X` is near for its fine side `L^j N`. -/
def IsAdmittedSide {n : Type*} (D : ConstructionData ι n) (j nₑ : ℕ) (X : Finset (ι → ℤ))
    (m : ℕ) : Prop :=
  D.M ∣ 2 * D.L ^ m ∧ 8 * nₑ * D.M ≤ 2 * D.L ^ m ∧
    IsNearHalo D.L D.M j nₑ (towerSize D.L (2 * D.L ^ m) j) X

/-- **Every finite domain has an admitted torus** (L38403–38404: "this defines values on every
finite domain when the family of sides is unbounded"): for `L ≥ 2` the sides `2 L^m` exceed every
bound, so some exponent `m ≥ m'` admits the halo of `X`. -/
theorem exists_isAdmittedSide {n : Type*} (D : ConstructionData ι n) (hL : 2 ≤ D.L)
    (j nₑ : ℕ) (X : Finset (ι → ℤ)) : ∃ m, IsAdmittedSide D j nₑ X m := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ ν, ∀ u ∈ haloSites D.L D.M j nₑ X,
      ∀ u' ∈ haloSites D.L D.M j nₑ X, u ν - u' ν + 1 ≤ c := by
    obtain ⟨c, hc⟩ := (((univ : Finset ι) ×ˢ (haloSites D.L D.M j nₑ X ×ˢ
      haloSites D.L D.M j nₑ X)).image fun p ↦ p.2.1 p.1 - p.2.2 p.1 + 1).exists_le
    exact ⟨c, fun ν u hu u' hu' ↦ hc _ (mem_image.2 ⟨(ν, u, u'), by simp [hu, hu'], rfl⟩)⟩
  have hL1 : 1 < D.L := hL
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, c.toNat + 4 * nₑ * D.M < D.L ^ m₀ :=
    ⟨_, Nat.lt_pow_self hL1⟩
  have h1 : D.L ^ m₀ ≤ D.L ^ (D.m' + m₀) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
  refine ⟨D.m' + m₀, ?_, by linarith, fun ν u hu u' hu' ↦ ?_⟩
  · rw [ConstructionData.M_eq, pow_add]
    exact Dvd.dvd.mul_left (Dvd.intro _ rfl) 2
  · have h2 : 2 * D.L ^ (D.m' + m₀) ≤ towerSize D.L (2 * D.L ^ (D.m' + m₀)) j := by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    have h3 := hc ν u hu u' hu'
    have h4 : (c : ℤ) ≤ c.toNat := Int.self_le_toNat c
    have h5 : ((c.toNat : ℕ) : ℤ) < D.L ^ m₀ := by
      exact_mod_cast lt_of_le_of_lt (Nat.le_add_right _ _) hm₀
    have h6 : ((D.L ^ m₀ : ℕ) : ℤ) ≤ ((D.L ^ (D.m' + m₀) : ℕ) : ℤ) := by exact_mod_cast h1
    have h7 : ((2 * D.L ^ (D.m' + m₀) : ℕ) : ℤ) ≤
        ((towerSize D.L (2 * D.L ^ (D.m' + m₀)) j : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at h5 h6 h7 ⊢
    linarith

/-! ### The zero-translation chart -/

/-- **The chart of a fine site** (II-15-12 at `v = 0`): the centred cubes of side `S = M L^j` of
the infinite lattice go to the corner cubes of the torus, `u ↦ u + ⌊S/2⌋`. -/
def fineChart (L M N j : ℕ) (u : ι → ℤ) : ι → ZMod (towerSize L N j) :=
  fun ν ↦ ((u ν + ((M * L ^ j / 2 : ℕ) : ℤ) : ℤ) : ZMod _)

/-- **The chart of a link** (II-15-12): the oriented link at the charted site. -/
def fineLinkChart (L M N j : ℕ) (l : LatticeLink (ι → ℤ) ι) :
    LatticeLink (ι → ZMod (towerSize L N j)) ι :=
  ⟨fineChart L M N j l.site, l.dir⟩

/-- **The chart of a cube label** of level `j`: the centred cube `q` goes to the corner cube `q`
(its fine sites `[S q - ⌊S/2⌋, S q + S - ⌊S/2⌋)` go to `[S q, S q + S)`). -/
def cubeChart (L M N j : ℕ) (q : ι → ℤ) : ι → ZMod (cubeCount (towerSize L N j) M L j) :=
  fun ν ↦ ((q ν : ℤ) : ZMod _)

/-- **The chart of a level-`j` point**: `z ↦ z + ⌊M/2⌋`, the point of the level-`j` torus whose
cube (`cubeIndex M`) is the image of the centred cube owning `z`. -/
def pointChart (L M N j : ℕ) (z : ι → ℤ) : ι → ZMod (towerSize L N (j - j)) :=
  fun ν ↦ ((z ν + ((M / 2 : ℕ) : ℤ) : ℤ) : ZMod _)

/-- **The links inner to the halo**: positive links with both endpoints among the halo sites. -/
def haloLinks (L M j nₑ : ℕ) (X : Finset (ι → ℤ)) : Finset (LatticeLink (ι → ℤ) ι) :=
  (((haloSites L M j nₑ X) ×ˢ (univ : Finset ι)).filter
      fun p ↦ p.1 + Pi.single p.2 1 ∈ haloSites L M j nₑ X).image fun p ↦ ⟨p.1, p.2⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The transported pair** (rs113 §7.1): on a torus link that is the chart of a link inner to
the halo, the value of `P` there; the identity and zero elsewhere. On a near halo the chart is
injective, so the lift is unique. -/
noncomputable def transportPair (L M N j nₑ : ℕ) (X : Finset (ι → ℤ)) (P : Pair ι n (ι → ℤ)) :
    Pair ι n (ι → ZMod (towerSize L N j)) := by
  classical
  exact (fun l ↦ if h : ∃ l' ∈ haloLinks L M j nₑ X, fineLinkChart L M N j l' = l then
      P.1 (Classical.choose h) else 1,
    fun l ↦ if h : ∃ l' ∈ haloLinks L M j nₑ X, fineLinkChart L M N j l' = l then
      P.2 (Classical.choose h) else 0)

/-! ### The companion -/

/-- **The companion** of a family `finite N K` of pointed terms on the tori of the towers of depth
`K` over `(ℤ/N)^ι` (YM3_main L38400–38406, rs113 §7.1): at the lifted domain `X` (centred cube
labels of level `j`), the base point `z` (level-`j` units) and a pair `P` on the fine lattice, the
value of the slot `j` of `finite (2 L^m) j` at the charted domain, point and pair, on the torus of
least admitted exponent `m` (`IsAdmittedSide`, halo width `nₑ`); zero if no exponent is admitted.
The legacy coupling slot of `PointedTerms` is `0`. -/
noncomputable def pointedCompanion (D : ConstructionData ι n) (j nₑ : ℕ)
    (finite : (N K : ℕ) → Pointed ι n D.L N K D.M) :
    Finset (ι → ℤ) → (ι → ℤ) → Pair ι n (ι → ℤ) → ℂ := by
  classical
  exact fun X z P ↦ if h : ∃ m, IsAdmittedSide D j nₑ X m then
    finite (2 * D.L ^ Nat.find h) j j (X.image (cubeChart D.L D.M (2 * D.L ^ Nat.find h) j))
      (pointChart D.L D.M (2 * D.L ^ Nat.find h) j z) 0
      (transportPair D.L D.M (2 * D.L ^ Nat.find h) j nₑ X P)
  else 0

end LatticeGauge.LargeField
