/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Connectivity
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.CubeTouchGraph
public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift
public import GibbsMeasure.Model.LatticeGauge.BoxLoop
public import GibbsMeasure.Model.LatticeGauge.LargeField.CellTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.History

/-!
# The islands of a set of cubes

T. Bałaban, CMP 122 (1989) 175, p. 178: the large field region of a term of the expansion "is a
union of connected components", the islands of (1.100). On the torus of cube indices
`ι → ZMod N` a set `F` of cubes (the failed cells of a step) splits into the components of the
cube touch graph induced on it, `((cubeTouchGraph ι (ZMod N)).induce F).ConnectedComponent`
(Mathlib's components; `SimpleGraph.cubeTouchGraph` joins two cubes whose closed unit cubes meet).
An island is `Subtype.val '' C.supp`. This file owns the reading of these components in the
neighbourhoods `cubeNbhd` of the outcome sets:

* `cubeTouchGraph_adj_iff`, `mem_cubeNbhd_one_iff`: two distinct cubes touch iff each lies in the
  one-layer neighbourhood `cubeNbhd 1` of the other;
* the islands cover `F` and are pairwise disjoint (`SimpleGraph.iUnion_image_val_supp_induce`,
  `SimpleGraph.pairwise_disjoint_image_val_supp_induce`), at most `|F|` of them
  (`SimpleGraph.natCard_connectedComponent_induce_le`);
* `disjoint_cubeNbhd_one_island`: **distinct islands are separated**, the one-layer neighbourhood
  of an island misses every other island (sup distance at least `2` between their cubes);
* `cubeNbhd_one_island_inter`: an island is the part of `F` in its one-layer neighbourhood.

**One notion of component.** The components `regionComponent` of the regions of a history
(`ChainIn`, `CellsTouch`; [CA] Def `4.15:def-regions-components`) are these Mathlib components:
`cellsTouch_iff_eq_or_adj`, `chainIn_iff_reachableIn`, `regionComponent_eq_image_supp`.

**The construction rule** (CMP 119 p. 251 after (1.20), p. 269 after (3.20): a component of the
large field region "contained in a cube of the size `100 L M R_{k+1}`" is replaced "by the
smallest rectangular parallelepiped containing it", the boxing `boxing`): a component of a boxed
region fitting in `s` cells per axis is its box `regionBox`, the product of its coordinate ranges
(`regionComponent_boxing_eq_regionBox`). Hence CMP 119 p. 255 after (2.3), "if a component of
`Z_j` is contained in a cube of the size `100 M R_j` … then it is a rectangular parallelepiped",
at the large-field region of a history (`regionComponent_largeFieldRegion_eq_regionBox`), and a
component acted upon (class (i)–(ii)) is a box (`AcceptsAction.eq_regionBox`). The regions of the
last `N` steps inside a component of the class (i)–(ii) of CMP 122 p. 178 fit in `100` cells at
their scales by the tail of (ii), so their components are boxes by the same theorem at their
levels (`AcceptsAction.regionComponent_eq_regionBox_of_subset`): CMP 122 p. 178, "for such a
component all the regions connected with the last `N` steps are rectangular parallelepipeds".

**Corners.** A component fitting in `s < N` cells per axis has offsets moving by at most one along
its chains (`abs_val_sub_val_le_one_of_cellsTouch`), so every intermediate offset is attained
(`exists_val_eq_of_chainIn`) and its box is the image of an integer parallelepiped
`integerBox a b` with fewer than `s` sites per axis (`exists_regionBox_eq_image_integerBox`): the
corners of a box of `islandTree` (CMP 122 pp. 195–196), in cell units.

**Boxes of sites.** The images of integer boxes are closed under the operations that pass between
the scales: the sites of a box of cells of side `ℓ` form the box `∏ [ℓ a_ν, ℓ b_ν + ℓ - 1]`
(`cubeIndex_preimage_image_integerBox`; physical cells, `physicalCell_preimage_image_integerBox`),
the cells of a box of sites form the box `∏ [⌊a_ν/ℓ⌋, ⌊b_ν/ℓ⌋]`
(`cubeIndex_image_image_integerBox`), and the `r`-layer neighbourhood of a box is the box
`∏ [a_ν - r, b_ν + r]` (`cubeNbhd_image_integerBox`); a box of physical cells of one level is
a box at every level (`physicalCell_image_preimage_image_integerBox`). The domains
`Z_j″ = (Ω_j^{-5})ᶜ ∩ Z` of (1.11) and the collar `X = Λ̃^w` are not read here.
-/

@[expose] public section

namespace LatticeGauge

variable {ι : Type*} {N : ℕ}

/-- **Two cubes of the torus touch iff they are distinct and within one layer**:
`(cubeTouchGraph ι (ZMod N)).Adj x y ↔ x ≠ y ∧ x ∈ cubeNbhd 1 {y}`. -/
theorem cubeTouchGraph_adj_iff {x y : ι → ZMod N} :
    (SimpleGraph.cubeTouchGraph ι (ZMod N)).Adj x y ↔ x ≠ y ∧ x ∈ cubeNbhd 1 {y} := by
  rw [SimpleGraph.addCayley_adj']
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨v, rfl⟩, h | h⟩
    · refine ⟨fun i ↦ ((v i : ℕ) : ℤ) - 1, fun i ↦ ?_, ?_⟩
      · have := (v i).isLt
        dsimp only
        rw [abs_le]
        constructor <;> omega
      · rw [Set.mem_singleton_iff, ← h]
        funext i
        simp only [Pi.add_apply]
        push_cast
        ring
    · refine ⟨fun i ↦ 1 - ((v i : ℕ) : ℤ), fun i ↦ ?_, ?_⟩
      · have := (v i).isLt
        dsimp only
        rw [abs_le]
        constructor <;> omega
      · rw [Set.mem_singleton_iff, h]
        funext i
        simp only [Pi.add_apply]
        push_cast
        ring
  · rintro ⟨t, ht, h⟩
    rw [Set.mem_singleton_iff] at h
    refine ⟨_, ⟨fun i ↦ ⟨(t i + 1).toNat, by have := abs_le.1 (ht i); omega⟩, rfl⟩,
      Or.inl ?_⟩
    rw [← h]
    funext i
    have h0 : (((t i + 1).toNat : ℕ) : ℤ) = t i + 1 := Int.toNat_of_nonneg (by
      have := abs_le.1 (ht i)
      omega)
    simp only [Pi.add_apply]
    rw [← Int.cast_natCast, h0]
    push_cast
    ring

/-- **The one-layer neighbourhood is the set together with the cubes touching it.** -/
theorem mem_cubeNbhd_one_iff {x : ι → ZMod N} {Y : Set (ι → ZMod N)} :
    x ∈ cubeNbhd 1 Y ↔ x ∈ Y ∨ ∃ y ∈ Y, (SimpleGraph.cubeTouchGraph ι (ZMod N)).Adj x y := by
  constructor
  · rintro ⟨t, ht, hy⟩
    by_cases hx : x = x + fun i ↦ (t i : ZMod N)
    · exact Or.inl (by rwa [← hx] at hy)
    · exact Or.inr ⟨_, hy, cubeTouchGraph_adj_iff.2 ⟨hx, t, ht, rfl⟩⟩
  · rintro (hx | ⟨y, hy, hxy⟩)
    · exact subset_cubeNbhd 1 Y hx
    · obtain ⟨t, ht, h⟩ := (cubeTouchGraph_adj_iff.1 hxy).2
      exact ⟨t, ht, by rw [Set.mem_singleton_iff.1 h]; exact hy⟩

variable {F : Set (ι → ZMod N)}

/-- **Distinct islands are separated** (CMP 122 p. 178): the one-layer neighbourhood of an island
of `F` misses every other island. -/
theorem disjoint_cubeNbhd_one_island
    {C D : ((SimpleGraph.cubeTouchGraph ι (ZMod N)).induce F).ConnectedComponent} (hCD : C ≠ D) :
    Disjoint (cubeNbhd 1 (Subtype.val '' C.supp)) (Subtype.val '' D.supp) := by
  refine Set.disjoint_left.2 fun x hx hxD ↦ ?_
  rcases mem_cubeNbhd_one_iff.1 hx with hxC | ⟨y, hyC, hxy⟩
  · exact Set.disjoint_left.1
      (SimpleGraph.pairwise_disjoint_image_val_supp_induce _ F hCD) hxC hxD
  · exact SimpleGraph.ConnectedComponent.not_adj_of_ne_induce hCD hyC hxD hxy.symm

/-- **An island is the part of `F` within one layer of it.** -/
theorem cubeNbhd_one_island_inter
    (C : ((SimpleGraph.cubeTouchGraph ι (ZMod N)).induce F).ConnectedComponent) :
    cubeNbhd 1 (Subtype.val '' C.supp) ∩ F = Subtype.val '' C.supp := by
  refine Set.Subset.antisymm (fun x ⟨hx, hxF⟩ ↦ ?_) fun x hx ↦
    ⟨subset_cubeNbhd 1 _ hx, Subtype.coe_image_subset F _ hx⟩
  have hxD : x ∈ Subtype.val ''
      (((SimpleGraph.cubeTouchGraph ι (ZMod N)).induce F).connectedComponentMk ⟨x, hxF⟩).supp :=
    ⟨⟨x, hxF⟩, rfl, rfl⟩
  by_cases hCD : C = ((SimpleGraph.cubeTouchGraph ι (ZMod N)).induce F).connectedComponentMk
      ⟨x, hxF⟩
  · exact hCD ▸ hxD
  · exact (Set.disjoint_left.1 (disjoint_cubeNbhd_one_island hCD) hx hxD).elim

namespace LargeField

/-! ### One notion of component -/

/-- **Two cells touch iff they are equal or adjacent in the cube touch graph.** -/
theorem cellsTouch_iff_eq_or_adj {x y : ι → ZMod N} :
    CellsTouch x y ↔ x = y ∨ (SimpleGraph.cubeTouchGraph ι (ZMod N)).Adj x y := by
  rw [cellsTouch_iff_mem_cubeNbhd_one, mem_cubeNbhd_one_iff]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  rw [eq_comm, SimpleGraph.adj_comm]

/-- **A chain in `F` is a walk of the cube touch graph inside `F`.** -/
theorem chainIn_iff_reachableIn {x y : ι → ZMod N} (hx : x ∈ F) :
    ChainIn F x y ↔ (SimpleGraph.cubeTouchGraph ι (ZMod N)).ReachableIn F x y := by
  constructor
  · intro h
    induction h with
    | refl => exact SimpleGraph.ReachableIn.refl hx
    | tail _ hab ih =>
      rcases cellsTouch_iff_eq_or_adj.1 hab.2.2 with heq | hadj
      · exact heq ▸ ih
      · exact ih.trans (SimpleGraph.ReachableIn.of_adj hab.1 hab.2.1 hadj)
  · intro h
    exact h.induction (P := ChainIn F x) Relation.ReflTransGen.refl
      fun a b ha hb hab hxa ↦ hxa.tail ⟨ha, hb, cellsTouch_iff_eq_or_adj.2 (Or.inr hab)⟩

/-- **The component of a region is the Mathlib component**: `regionComponent F x` is the island
`Subtype.val '' C.supp` of the component `C` of `x` in `(cubeTouchGraph ι (ZMod N)).induce F`. -/
theorem regionComponent_eq_image_supp {x : ι → ZMod N} (hx : x ∈ F) :
    regionComponent F x = Subtype.val ''
      (((SimpleGraph.cubeTouchGraph ι (ZMod N)).induce F).connectedComponentMk ⟨x, hx⟩).supp := by
  rw [SimpleGraph.image_val_supp_connectedComponentMk_eq hx]
  ext y
  exact ⟨fun h ↦ (chainIn_iff_reachableIn hx).1 h.2,
    fun h ↦ ⟨h.mem_right, (chainIn_iff_reachableIn hx).2 h⟩⟩

/-! ### The construction rule: small components are parallelepipeds -/

/-- **A component of a boxed region fitting in `s` cells per axis is a rectangular
parallelepiped** (CMP 119 p. 251 after (1.20), p. 269 after (3.20): such components are replaced
"by the smallest rectangular parallelepiped containing" them): it is its box, the product of its
coordinate ranges. -/
theorem regionComponent_boxing_eq_regionBox [Finite ι] [NeZero N] {s : ℕ}
    {X : Set (ι → ZMod N)} {x : ι → ZMod N} (hx : x ∈ boxing s X)
    (hfit : FitsIn s (regionComponent (boxing s X) x)) :
    regionComponent (boxing s X) x = regionBox (regionComponent (boxing s X) x) :=
  (subset_regionBox _).antisymm fun _ hz ↦
    ⟨regionBox_subset_boxing hx hfit hz,
      (chainIn_regionBox hx hz).mono (regionBox_subset_boxing hx hfit)⟩

/-- **Every stage set of the creation recursion is boxed**: `M Z^{[n]} = Z^{[n]}`. -/
theorem boxing_creationStage [Finite ι] [NeZero N] (s : ℕ) (Ωc R' : Set (ι → ZMod N))
    (A : ℕ → Set (ι → ZMod N)) (n : ℕ) :
    boxing s (creationStage (boxing s) Ωc R' A n) = creationStage (boxing s) Ωc R' A n := by
  cases n <;> exact boxing_boxing s _

/-! ### Small boxes are integer parallelepipeds -/

/-- **Touching cells move their offsets by at most one**: if `c`, `c'` touch and their offsets
from `y` along `ν` are below `s < N`, those offsets differ by at most `1` in `ℤ` (no wrap). -/
theorem abs_val_sub_val_le_one_of_cellsTouch [NeZero N] {s : ℕ} (hsN : s < N)
    {y c c' : ι → ZMod N} (h : CellsTouch c c') (ν : ι) (hc : (c ν - y ν).val < s)
    (hc' : (c' ν - y ν).val < s) :
    |((c' ν - y ν).val : ℤ) - (c ν - y ν).val| ≤ 1 := by
  have key : ∀ e : ℤ, |e| ≤ 1 → c' ν - c ν = (e : ZMod N) →
      ((c' ν - y ν).val : ℤ) - (c ν - y ν).val = e := fun e he hce ↦ by
    have hdvd : (N : ℤ) ∣ ((c' ν - y ν).val : ℤ) - (c ν - y ν).val - e := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← hce]
      ring
    have hb := abs_le.1 he
    have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
    omega
  rcases h ν with h | h | h
  · rw [key (-1) (by norm_num) (by rw [h]; push_cast; ring)]; norm_num
  · rw [key 0 (by norm_num) (by rw [h]; push_cast; ring)]; norm_num
  · rw [key 1 (by norm_num) (by rw [h]; push_cast; ring)]; norm_num

/-- **Intermediate offsets along a chain**: along a chain in a set `C` whose offsets from `y` are
below `s < N`, every offset between those of the ends is attained in `C`. -/
theorem exists_val_eq_of_chainIn [NeZero N] {s : ℕ} (hsN : s < N) {y : ι → ZMod N}
    {C : Set (ι → ZMod N)} (hC : ∀ c ∈ C, ∀ ν, (c ν - y ν).val < s) {a b : ι → ZMod N}
    (hab : ChainIn C a b) (ha : a ∈ C) (ν : ι) :
    ∀ w : ℕ, ((a ν - y ν).val ≤ w ∧ w ≤ (b ν - y ν).val) ∨
      ((b ν - y ν).val ≤ w ∧ w ≤ (a ν - y ν).val) → ∃ c ∈ C, (c ν - y ν).val = w := by
  induction hab with
  | refl =>
    intro w hw
    exact ⟨a, ha, by omega⟩
  | tail _ hpq ih =>
    rename_i p q _
    intro w hw
    have hpq' := abs_le.1 (abs_val_sub_val_le_one_of_cellsTouch hsN hpq.2.2 ν
      (hC p hpq.1 ν) (hC q hpq.2.1 ν))
    by_cases hw' : ((a ν - y ν).val ≤ w ∧ w ≤ (p ν - y ν).val) ∨
        ((p ν - y ν).val ≤ w ∧ w ≤ (a ν - y ν).val)
    · exact ih w hw'
    · exact ⟨q, hpq.2.1, by omega⟩

/-- **A small component's box is an integer parallelepiped**: if the component of `x` in `F` fits
in `s < N` cells per axis, its box `regionBox` is the image in the torus of an integer
parallelepiped `integerBox a b`, `a ≤ b`, with fewer than `s` sites per axis: the corners `lo`,
`hi` of a box of `islandTree` (CMP 122 pp. 195–196). -/
theorem exists_regionBox_eq_image_integerBox [LinearOrder ι] [NeZero N] {s : ℕ} (hsN : s < N)
    {F : Set (ι → ZMod N)} {x : ι → ZMod N} (hx : x ∈ F)
    (hfit : FitsIn s (regionComponent F x)) :
    ∃ a b : ι → ℤ, a ≤ b ∧ (∀ ν, b ν - a ν < s) ∧
      regionBox (regionComponent F x) = ZMod.torusCast N '' integerBox a b := by
  obtain ⟨y, hy⟩ := hfit
  have hxC : x ∈ regionComponent F x := mem_regionComponent_self hx
  have hchain : ∀ c ∈ regionComponent F x, ∀ c' ∈ regionComponent F x,
      ChainIn (regionComponent F x) c c' := fun c hc c' hc' ↦
    Relation.ReflTransGen.trans hc.2.inRegionComponent.symm hc'.2.inRegionComponent
  have hbdd : ∀ ν, BddAbove ((fun c ↦ (c ν - y ν).val) '' regionComponent F x) := fun ν ↦
    ⟨s, by rintro _ ⟨c, hc, rfl⟩; exact (hy c hc ν).le⟩
  have hne : ∀ ν, ((fun c ↦ (c ν - y ν).val) '' regionComponent F x).Nonempty := fun ν ↦
    ⟨_, x, hxC, rfl⟩
  have hmin : ∀ ν, ∃ m : ℕ, (∃ c ∈ regionComponent F x, (c ν - y ν).val = m) ∧
      ∀ c ∈ regionComponent F x, m ≤ (c ν - y ν).val := fun ν ↦ by
    obtain ⟨c, hc, hcv⟩ := Nat.sInf_mem (hne ν)
    exact ⟨_, ⟨c, hc, hcv⟩, fun c' hc' ↦ Nat.sInf_le ⟨c', hc', rfl⟩⟩
  have hmax : ∀ ν, ∃ m : ℕ, (∃ c ∈ regionComponent F x, (c ν - y ν).val = m) ∧
      ∀ c ∈ regionComponent F x, (c ν - y ν).val ≤ m := fun ν ↦ by
    obtain ⟨c, hc, hcv⟩ := Nat.sSup_mem (hne ν) (hbdd ν)
    exact ⟨_, ⟨c, hc, hcv⟩, fun c' hc' ↦ le_csSup (hbdd ν) ⟨c', hc', rfl⟩⟩
  choose lo hlo hlo_le using hmin
  choose hi hhi hle_hi using hmax
  have hlohi : ∀ ν, lo ν ≤ hi ν ∧ hi ν < s := fun ν ↦ by
    obtain ⟨c, hc, hcv⟩ := hhi ν
    exact ⟨hcv ▸ hlo_le ν c hc, hcv ▸ hy c hc ν⟩
  refine ⟨fun ν ↦ (y ν).val + lo ν, fun ν ↦ (y ν).val + hi ν, fun ν ↦ ?_, fun ν ↦ ?_, ?_⟩
  · have := (hlohi ν).1
    dsimp only
    omega
  · have := (hlohi ν).2
    dsimp only
    omega
  ext z
  constructor
  · intro hz
    refine ⟨fun ν ↦ (y ν).val + (z ν - y ν).val, fun ν ↦ ?_, ?_⟩
    · obtain ⟨c, hc, hcz⟩ := hz ν
      have h1 := hlo_le ν c hc
      have h2 := hle_hi ν c hc
      rw [hcz] at h1 h2
      dsimp only
      constructor <;> omega
    · funext ν
      rw [ZMod.torusCast_apply]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
  · rintro ⟨p, hp, rfl⟩ ν
    obtain ⟨cl, hcl, hclv⟩ := hlo ν
    obtain ⟨ch, hch, hchv⟩ := hhi ν
    have hp1 := (hp ν).1
    have hp2 := (hp ν).2
    dsimp only at hp1 hp2
    have hk : (((p ν - (y ν).val).toNat : ℕ) : ℤ) = p ν - (y ν).val :=
      Int.toNat_of_nonneg (by omega)
    obtain ⟨c, hc, hcv⟩ := exists_val_eq_of_chainIn hsN hy (hchain cl hcl ch hch) hcl ν
      (p ν - (y ν).val).toNat (Or.inl ⟨by omega, by omega⟩)
    refine ⟨c, hc, ?_⟩
    have hcast : (((p ν - (y ν).val).toNat : ℕ) : ZMod N) = ((p ν - (y ν).val : ℤ) : ZMod N) := by
      rw [← Int.cast_natCast (R := ZMod N), hk]
    have hcν : c ν = y ν + (((c ν - y ν).val : ℕ) : ZMod N) := by
      rw [ZMod.natCast_zmod_val]
      ring
    rw [ZMod.torusCast_apply, hcν, hcv, hcast]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring

/-! ### Boxes of cells and boxes of sites -/

/-- **The image of an integer box in the torus, coordinatewise**: a cell of `(ℤ/N)^ι` lies in the
image of `integerBox a b` iff each coordinate is the residue of an integer of `[a ν, b ν]`. -/
theorem mem_image_torusCast_integerBox {N : ℕ} {a b : ι → ℤ} {x : ι → ZMod N} :
    x ∈ ZMod.torusCast N '' integerBox a b ↔
      ∀ ν, ∃ p : ℤ, a ν ≤ p ∧ p ≤ b ν ∧ (p : ZMod N) = x ν := by
  constructor
  · rintro ⟨p, hp, rfl⟩ ν
    exact ⟨p ν, (hp ν).1, (hp ν).2, rfl⟩
  · intro h
    choose p hpa hpb hpx using h
    exact ⟨p, fun ν ↦ ⟨hpa ν, hpb ν⟩, funext hpx⟩

/-- **A box of cells is a box of sites** (the passage from cell units to sites): the sites whose
cell of side `ℓ` lies in the image of `integerBox a b` are the image of the box
`∏_ν [ℓ a_ν, ℓ b_ν + ℓ - 1]`, when the cells of side `ℓ` tile the fine torus (`m = ℓ N`). -/
theorem cubeIndex_preimage_image_integerBox {m ℓ N : ℕ} [NeZero m] (hm : m = ℓ * N)
    (a b : ι → ℤ) :
    cubeIndex ℓ N ⁻¹' (ZMod.torusCast N '' integerBox a b) =
      ZMod.torusCast m '' integerBox (fun ν ↦ ℓ * a ν) (fun ν ↦ ℓ * b ν + ℓ - 1) := by
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero fun h ↦ NeZero.ne m (by rw [hm, h, zero_mul])
  have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  ext x
  rw [Set.mem_preimage, mem_image_torusCast_integerBox, mem_image_torusCast_integerBox]
  refine forall_congr' fun ν ↦ ⟨fun ⟨p, hpa, hpb, hp⟩ ↦ ?_, fun ⟨q, hqa, hqb, hq⟩ ↦ ?_⟩
  · have hdm := Nat.div_add_mod (x ν).val ℓ
    have hr := Nat.mod_lt (x ν).val hℓ
    change (p : ZMod N) = (((x ν).val / ℓ : ℕ) : ZMod N) at hp
    generalize (x ν).val / ℓ = d at hp hdm
    generalize (x ν).val % ℓ = r at hdm hr
    have hp' : ((p : ℤ) : ZMod N) = ((d : ℤ) : ZMod N) := by
      rw [hp, Int.cast_natCast]
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hp'.symm
    have h1 := mul_le_mul_of_nonneg_left hpa hℓ'.le
    have h2 := mul_le_mul_of_nonneg_left hpb hℓ'.le
    refine ⟨ℓ * p + r, by omega, by omega, ?_⟩
    have hmz : (m : ℤ) = ℓ * N := by
      rw [hm]
      push_cast
      ring
    have hq : (ℓ * p + r : ℤ) = (x ν).val + m * k := by
      rw [hmz, ← hdm]
      push_cast
      linear_combination (ℓ : ℤ) * hk
    rw [hq, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, add_zero, ZMod.natCast_zmod_val]
  · refine ⟨q / ℓ, (Int.le_ediv_iff_mul_le hℓ').2 ?_, Int.lt_add_one_iff.1
      ((Int.ediv_lt_iff_lt_mul hℓ').2 ?_), (cubeIndex_apply_eq_intCast hm x ν hq).symm⟩
    · linarith
    · linarith

/-- **The `r`-layer neighbourhood of a box is a box**: `cubeNbhd r` of the image of a nonempty
`integerBox a b` is the image of `integerBox (a - r) (b + r)`. -/
theorem cubeNbhd_image_integerBox {N : ℕ} (r : ℕ) {a b : ι → ℤ} (hab : a ≤ b) :
    cubeNbhd r (ZMod.torusCast N '' integerBox a b) =
      ZMod.torusCast N '' integerBox (fun ν ↦ a ν - r) (fun ν ↦ b ν + r) := by
  ext c
  rw [mem_image_torusCast_integerBox]
  constructor
  · rintro ⟨t, ht, hc⟩ ν
    rw [mem_image_torusCast_integerBox] at hc
    obtain ⟨p, hpa, hpb, hp⟩ := hc ν
    have := abs_le.1 (ht ν)
    refine ⟨p - t ν, by omega, by omega, ?_⟩
    rw [Int.cast_sub, hp, Pi.add_apply]
    ring
  · intro h
    choose q hqa hqb hq using h
    refine ⟨fun ν ↦ max (a ν) (min (b ν) (q ν)) - q ν, fun ν ↦ ?_, ?_⟩
    · have := hab ν
      have := hqa ν
      have := hqb ν
      change |max (a ν) (min (b ν) (q ν)) - q ν| ≤ r
      rw [abs_le]
      constructor <;> omega
    · rw [mem_image_torusCast_integerBox]
      intro ν
      refine ⟨max (a ν) (min (b ν) (q ν)), le_max_left _ _, max_le (hab ν) (min_le_left _ _), ?_⟩
      rw [Pi.add_apply, ← hq ν]
      push_cast
      ring

/-- **The floor quotient of a box is a box**: the cells of side `ℓ` of the sites of the image of
a nonempty `integerBox a b` are the image of `integerBox ⌊a/ℓ⌋ ⌊b/ℓ⌋`, when the cells tile the
fine torus (`m = ℓ N`). -/
theorem cubeIndex_image_image_integerBox {m ℓ N : ℕ} [NeZero m] (hm : m = ℓ * N)
    {a b : ι → ℤ} (hab : a ≤ b) :
    cubeIndex ℓ N '' (ZMod.torusCast m '' integerBox a b) =
      ZMod.torusCast N '' integerBox (fun ν ↦ a ν / ℓ) (fun ν ↦ b ν / ℓ) := by
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero fun h ↦ NeZero.ne m (by rw [hm, h, zero_mul])
  have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  ext c
  rw [mem_image_torusCast_integerBox]
  constructor
  · rintro ⟨x, hx, rfl⟩ ν
    rw [mem_image_torusCast_integerBox] at hx
    obtain ⟨q, hqa, hqb, hq⟩ := hx ν
    exact ⟨q / ℓ, Int.ediv_le_ediv hℓ' hqa, Int.ediv_le_ediv hℓ' hqb,
      (cubeIndex_apply_eq_intCast hm x ν hq).symm⟩
  · intro h
    choose p hpa hpb hp using h
    refine ⟨ZMod.torusCast m fun ν ↦ max (a ν) (ℓ * p ν), ⟨_, fun ν ↦ ⟨le_max_left _ _,
      max_le (hab ν) ?_⟩, rfl⟩, funext fun ν ↦ ?_⟩
    · have := (Int.le_ediv_iff_mul_le hℓ').1 (hpb ν)
      linarith
    rw [cubeIndex_apply_eq_intCast hm _ ν rfl, ← hp ν]
    congr 1
    change max (a ν) (ℓ * p ν) / ℓ = p ν
    rcases le_total (a ν) (ℓ * p ν) with h | h
    · rw [max_eq_right h, Int.mul_ediv_cancel_left _ hℓ'.ne']
    · rw [max_eq_left h]
      refine le_antisymm (hpa ν) ?_
      exact (Int.le_ediv_iff_mul_le hℓ').2 (by linarith)

/-- **The sites of a box of physical cells** (`physicalCell`, the cells of side
`a_j = M R_j L^j`): a box `[a, b]` of cells of level `j` is the box of sites
`∏_ν [a_j a_ν, a_j b_ν + a_j - 1]`, when the cells tile the torus. -/
theorem physicalCell_preimage_image_integerBox {n M L j : ℕ} {R : ℕ → ℕ} [NeZero n]
    (hdvd : M * R j * L ^ j ∣ n) (a b : ι → ℤ) :
    physicalCell n M L R j ⁻¹' (ZMod.torusCast _ '' integerBox a b) =
      ZMod.torusCast n '' integerBox (fun ν ↦ (M * R j * L ^ j : ℕ) * a ν)
        (fun ν ↦ (M * R j * L ^ j : ℕ) * b ν + (M * R j * L ^ j : ℕ) - 1) :=
  cubeIndex_preimage_image_integerBox (Nat.mul_div_cancel' hdvd).symm a b

/-- **A box of physical cells read at another level is a box**: the cells of level `i` of the
sites of a nonempty box `[a, b]` of cells of level `j` form the box
`∏_ν [⌊a_j a_ν / a_i⌋, ⌊(a_j b_ν + a_j - 1) / a_i⌋]`, `a_j = M R_j L^j`, when the cells of both
levels tile the torus. -/
theorem physicalCell_image_preimage_image_integerBox {n M L i j : ℕ} {R : ℕ → ℕ} [NeZero n]
    (hi : M * R i * L ^ i ∣ n) (hj : M * R j * L ^ j ∣ n) {a b : ι → ℤ} (hab : a ≤ b) :
    physicalCell n M L R i '' (physicalCell n M L R j ⁻¹' (ZMod.torusCast _ '' integerBox a b)) =
      ZMod.torusCast _ '' integerBox
        (fun ν ↦ (M * R j * L ^ j : ℕ) * a ν / (M * R i * L ^ i : ℕ))
        (fun ν ↦ ((M * R j * L ^ j : ℕ) * b ν + (M * R j * L ^ j : ℕ) - 1) /
          (M * R i * L ^ i : ℕ)) := by
  have hpos : (0 : ℤ) < (M * R j * L ^ j : ℕ) := by
    refine Int.natCast_pos.2 (Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne n ?_)
    obtain ⟨q, hq⟩ := hj
    rw [hq, h0, zero_mul]
  rw [physicalCell_preimage_image_integerBox hj]
  refine cubeIndex_image_image_integerBox (Nat.mul_div_cancel' hi).symm fun ν ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (hab ν) hpos.le
  dsimp only
  generalize ((M * R j * L ^ j : ℕ) : ℤ) = c at hpos h1 ⊢
  linarith

section History

variable {X : Type*} {Nc : ℕ → ℕ} (cell : (j : ℕ) → X → (ι → ZMod (Nc j)))
  (h : (j : ℕ) → HistoryStep (ι → ZMod (Nc j)))

/-- **The small components of the large-field region of a history are rectangular
parallelepipeds** (CMP 119 p. 255 after (2.3): "if a component of `Z_j` is contained in a cube of
the size `100 M R_j` (in the `Z_j`-lattice), then it is a rectangular parallelepiped"): a
component of `Z_j` fitting in `100` cells per axis is its box. -/
theorem regionComponent_largeFieldRegion_eq_regionBox [Finite ι] {j : ℕ} [NeZero (Nc j)]
    {x : ι → ZMod (Nc j)} (hx : x ∈ largeFieldRegion cell h j)
    (hfit : FitsIn 100 (regionComponent (largeFieldRegion cell h j) x)) :
    regionComponent (largeFieldRegion cell h j) x =
      regionBox (regionComponent (largeFieldRegion cell h j) x) := by
  have hZ : boxing 100 (largeFieldRegion cell h j) = largeFieldRegion cell h j :=
    boxing_creationStage 100 _ _ _ _
  rw [← hZ] at hx hfit ⊢
  exact regionComponent_boxing_eq_regionBox hx hfit

variable {cell h} in
/-- **A component acted upon is a rectangular parallelepiped** (CMP 122 p. 178, condition (i),
with CMP 119 p. 255 after (2.3)): a component of `Z_j` accepting the action of `𝐑` is its box. -/
theorem AcceptsAction.eq_regionBox [Finite ι] {Nwait : ℕ → ℕ} {j : ℕ} [NeZero (Nc j)]
    {C : Set (ι → ZMod (Nc j))} (hC : AcceptsAction cell h Nwait j C) : C = regionBox C := by
  obtain ⟨⟨x, hx, rfl⟩, hfit, -⟩ := hC
  exact regionComponent_largeFieldRegion_eq_regionBox cell h hx hfit

variable {cell h} in
/-- **The regions of the last `N` steps inside a component acted upon are rectangular
parallelepipeds** (CMP 122 p. 178: "for such a component all the regions connected with the last
`N` steps are rectangular parallelepipeds"): a component of `Z_t`, `j - 𝖭_j < t < j`, lying in a
component acted upon at level `j` is its box, by the tail of condition (ii) and CMP 119 p. 255
after (2.3) at level `t`. -/
theorem AcceptsAction.regionComponent_eq_regionBox_of_subset [Finite ι] {Nwait : ℕ → ℕ}
    {j t : ℕ} [NeZero (Nc t)] {C : Set (ι → ZMod (Nc j))} (hC : AcceptsAction cell h Nwait j C)
    (ht : j - Nwait j < t) (htj : t < j) {y : ι → ZMod (Nc t)}
    (hy : y ∈ largeFieldRegion cell h t)
    (hyC : cell t ⁻¹' regionComponent (largeFieldRegion cell h t) y ⊆ cell j ⁻¹' C) :
    regionComponent (largeFieldRegion cell h t) y =
      regionBox (regionComponent (largeFieldRegion cell h t) y) :=
  regionComponent_largeFieldRegion_eq_regionBox cell h hy (hC.fitsIn_of_subset ht htj hy hyC)

/-- **A chain inside a part of the region is a chain of the part**: if the component of `x` in
`Z` lies in `Y`, its members are members of the component of `x` in `Y`. -/
theorem mem_regionComponent_of_regionComponent_subset {N : ℕ} {Z Y : Set (ι → ZMod N)}
    {x y : ι → ZMod N} (hZY : regionComponent Z x ⊆ Y) (hy : y ∈ regionComponent Z x) :
    y ∈ regionComponent Y x := by
  refine ⟨hZY hy, ?_⟩
  obtain ⟨-, hc⟩ := hy
  induction hc with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hcd ih => exact ih.tail ⟨hZY ⟨hcd.1, hab⟩, hZY ⟨hcd.2.1, hab.tail hcd⟩, hcd.2.2⟩

variable {cell h} in
/-- **A component carrying a creation of the waiting window never reaches a component acted
upon** (a consequence of condition (ii) of CMP 122 p. 178, constant waiting depth `N`): let `C`
accept the action at level `j` and `j - N < t ≤ j`. The component of `Z_t` of a creation cell
`p ∈ 𝒲^∧_t` is never acted upon at the levels `t, …, j - 1` (its creation lies in their
windows), so it stays in the post-regions and its parents stay in one component at every later
level (a tower of onto, touching-preserving cell maps `q` on the levels `t, …, j`, as the floor
quotients of the physical cells, `image_regionComponent_postRegion_physicalCell_subset`). At
level `j` that component carries the creation at `t`, so it is not `C`: its points miss the
points of `C`. -/
theorem AcceptsAction.disjoint_preimage_regionComponent_creationRegion {N j t : ℕ}
    {C : Set (ι → ZMod (Nc j))} (hh : IsAdmissibleHistory cell h (fun _ ↦ N) j)
    (hC : AcceptsAction cell h (fun _ ↦ N) j C) (ht : j - N < t) (htj : t ≤ j)
    (q : (s : ℕ) → (ι → ZMod (Nc s)) → ι → ZMod (Nc (s + 1)))
    (hq : ∀ s, t ≤ s → s < j → ∀ x, cell (s + 1) x = q s (cell s x))
    (hqt : ∀ s, t ≤ s → s < j → ∀ a b, CellsTouch a b → CellsTouch (q s a) (q s b))
    (hsurj : ∀ s, t ≤ s → s ≤ j → Function.Surjective (cell s)) {p : ι → ZMod (Nc t)}
    (hp : p ∈ creationRegion h t) :
    Disjoint (cell t ⁻¹' regionComponent (largeFieldRegion cell h t) p) (cell j ⁻¹' C) := by
  refine Set.disjoint_left.2 fun x hx hxC ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hsurj t le_rfl htj p
  have key : ∀ s, t ≤ s → s ≤ j →
      cell s x ∈ regionComponent (largeFieldRegion cell h s) (cell s x₀) := by
    refine Nat.le_induction (fun _ ↦ by rw [hx₀]; exact hx) fun s hts ih hsj ↦ ?_
    have hs := ih (by omega)
    have hsj' : s < j := by omega
    have hx₀s : cell s x₀ ∈ largeFieldRegion cell h s := hs.2.symm.mem hs.1
    have hnot : regionComponent (largeFieldRegion cell h s) (cell s x₀) ∉ (h s).acted :=
      fun hA ↦ Set.disjoint_left.1
        (((hh s (by omega) (by omega)).2.2 _ hA).1.2.2.2.1 t (show s - N < t by omega) hts)
        (mem_regionComponent_self hx₀s) (by rw [Set.mem_preimage, hx₀]; exact hp)
    have hsub : regionComponent (largeFieldRegion cell h s) (cell s x₀) ⊆
        postRegion cell h s := fun y hy ↦
      diff_sUnion_acted_subset_postRegion cell h (by omega) ⟨hy.1, fun ⟨A, hA, hyA⟩ ↦ by
        obtain ⟨z, -, rfl⟩ := ((hh s (by omega) (by omega)).2.2 A hA).1.1
        exact hnot (((regionComponent_eq_of_mem hy).symm.trans
          (regionComponent_eq_of_mem hyA)) ▸ hA)⟩
    have himg := image_regionComponent_postRegion_subset cell h (q s) (hq s hts hsj')
      (hqt s hts hsj') (hsurj s hts hsj'.le) (cell s x₀)
      ⟨cell s x, mem_regionComponent_of_regionComponent_subset hsub hs, rfl⟩
    rwa [← hq s hts hsj' x, ← hq s hts hsj' x₀] at himg
  have hj := key j htj le_rfl
  obtain ⟨z, -, hCz⟩ := hC.1
  have hx₀C : cell j x₀ ∈ C := by
    rw [Set.mem_preimage, hCz] at hxC
    rw [hCz, ← regionComponent_eq_of_mem hxC, regionComponent_eq_of_mem hj]
    exact mem_regionComponent_self (hj.2.symm.mem hj.1)
  exact Set.disjoint_left.1 (hC.2.2.2.1 t ht htj) hx₀C (by rw [Set.mem_preimage, hx₀]; exact hp)

variable {cell h} in
/-- **No poke** (a consequence of condition (ii) of CMP 122 p. 178): the enlargements `P′̃⁴_t`,
`Q′̃²_t` of the hulls of the step `t - 1 → t`, `j - N < t ≤ j`, miss the cells of level `t` of a
component `C`
acting at level `j`. They lie in the components of `Z_t` of their creation cells. -/
theorem AcceptsAction.disjoint_cubeNbhd_hullP_union_cubeNbhd_hullQ {N j t : ℕ}
    {C : Set (ι → ZMod (Nc j))} (hh : IsAdmissibleHistory cell h (fun _ ↦ N) j)
    (hC : AcceptsAction cell h (fun _ ↦ N) j C) (ht : j - N < t) (htj : t ≤ j)
    (q : (s : ℕ) → (ι → ZMod (Nc s)) → ι → ZMod (Nc (s + 1)))
    (hq : ∀ s, t ≤ s → s < j → ∀ x, cell (s + 1) x = q s (cell s x))
    (hqt : ∀ s, t ≤ s → s < j → ∀ a b, CellsTouch a b → CellsTouch (q s a) (q s b))
    (hsurj : ∀ s, t ≤ s → s ≤ j → Function.Surjective (cell s)) :
    Disjoint (cubeNbhd 4 (h t).hullP ∪ cubeNbhd 2 (h t).hullQ) (cell t '' (cell j ⁻¹' C)) := by
  have hZ : cubeNbhd 4 (h t).hullP ∪ cubeNbhd 2 (h t).hullQ ⊆ largeFieldRegion cell h t :=
    fun y hy ↦ cubeNbhd_two_subset_largeFieldRegion cell h t (subset_cubeNbhd 2 _ (by
      rcases hy with hy | hy
      · exact Set.mem_union_left _ (Set.mem_union_right _ hy)
      · exact Set.mem_union_left _ (Set.mem_union_left _ hy)))
  refine Set.disjoint_left.2 fun c hc ⟨x, hxC, hxc⟩ ↦ ?_
  obtain ⟨p, hp, hcp⟩ : ∃ p ∈ creationRegion h t,
      c ∈ regionComponent (largeFieldRegion cell h t) p := by
    rw [creationRegion_eq]
    rcases hc with hc' | hc'
    · obtain ⟨p, hp, hcp⟩ := exists_chainIn_cubeNbhd 4 _ c hc'
      exact ⟨p, Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hp)),
        hZ (Set.mem_union_left _ hc'),
        (hcp.mono (Set.subset_union_left.trans hZ)).symm⟩
    · obtain ⟨p, hp, hcp⟩ := exists_chainIn_cubeNbhd 2 _ c hc'
      exact ⟨p, Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ hp)),
        hZ (Set.mem_union_right _ hc'),
        (hcp.mono (Set.subset_union_right.trans hZ)).symm⟩
  exact Set.disjoint_left.1 (hC.disjoint_preimage_regionComponent_creationRegion hh ht htj q hq hqt
    hsurj hp) (show cell t x ∈ _ by rw [hxc]; exact hcp) hxC

variable {cell h} in
/-- **Inside a component acting, the small-field complement is the margin of the incoming hull**
(a consequence of condition (ii) of CMP 122 p. 178): for `j - N < t ≤ j`, `Ω_tᶜ ∩ C = Ŷ̃⁸_t ∩ C`
on the cells of level `t` of `C`, by the no-poke theorem. -/
theorem AcceptsAction.smallFieldComplement_inter_image_preimage {N j t : ℕ}
    {C : Set (ι → ZMod (Nc j))} (hh : IsAdmissibleHistory cell h (fun _ ↦ N) j)
    (hC : AcceptsAction cell h (fun _ ↦ N) j C) (ht : j - N < t) (htj : t ≤ j)
    (q : (s : ℕ) → (ι → ZMod (Nc s)) → ι → ZMod (Nc (s + 1)))
    (hq : ∀ s, t ≤ s → s < j → ∀ x, cell (s + 1) x = q s (cell s x))
    (hqt : ∀ s, t ≤ s → s < j → ∀ a b, CellsTouch a b → CellsTouch (q s a) (q s b))
    (hsurj : ∀ s, t ≤ s → s ≤ j → Function.Surjective (cell s)) :
    smallFieldComplement cell h t ∩ cell t '' (cell j ⁻¹' C) =
      cubeNbhd 8 (incomingHull cell h t) ∩ cell t '' (cell j ⁻¹' C) := by
  have hD := hC.disjoint_cubeNbhd_hullP_union_cubeNbhd_hullQ hh ht htj q hq hqt hsurj
  refine Set.Subset.antisymm (fun c ⟨hc, hcX⟩ ↦ ⟨?_, hcX⟩) fun c ⟨hc, hcX⟩ ↦
    ⟨cubeNbhd_eight_incomingHull_subset_smallFieldComplement cell h t hc, hcX⟩
  rcases hc with (hc | hc) | hc
  · exact (Set.disjoint_left.1 hD (Set.mem_union_right _ hc) hcX).elim
  · exact (Set.disjoint_left.1 hD (Set.mem_union_left _ hc) hcX).elim
  · exact hc

end History

end LargeField

end LatticeGauge
