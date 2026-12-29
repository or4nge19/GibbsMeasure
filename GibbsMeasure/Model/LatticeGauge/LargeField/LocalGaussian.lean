/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChart

/-!
# The coordinate spaces of the local Gaussian fields

A renormalisation step `k → k + 1` (`0 ≤ k < K`) of the tower of depth `K` integrates the
nonpivot fluctuation coordinates of the level-`k` torus `towerSize L N (K - k)` (YM3_main.tex
§"Enlargement and Gaussian data", L35423–35538). This file fixes their finite index sets.

* `levelPivotLink L N K k c`: the pivot (`pivotLink`, L31312–31318) of a level-`(k + 1)` link,
  as a link of the level-`k` torus, transported along
  `towerSize L N (K - k) = L · towerSize L N (K - (k + 1))` (`towerSize_sub_eq_mul`);
  `levelPivotLinks`: all of them.
* `castSite`, `castLink`, `stepField`: the cast of residues between the tori `(ℤ/a)^ι`, `(ℤ/b)^ι`
  (the identity for `a = b`) and a level-`k` field read on the fine torus `L · towerSize L N
  (K - (k + 1))` of the step (`stepField_injective` for `k < K`); `levelPivotLink` is the pivot
  read through `castLink` (`levelPivotLink_eq_castLink`, `stepField_pivotLink`).
* `nonpivotIncidentLinks Z`, `nonpivotInnerLinks Z`: the nonpivot level-`k` bonds with at least one
  endpoint, resp. both endpoints, in the cubes `Z` (`𝔛⟨Z⟩`, `𝔛°⟨Z⟩`, L35513–35518), the sites of
  level `k` in `Z` being the existing `domainPoints`. Positive links are the coordinates.
* `childCubes`, `refineRegion`: the level-`k` cubes of a level-`(k + 1)` cube (`L^ι` of them,
  common corner origin, L35466–35470) and of a region.
* `levelCube`, `linkCubes`, `plaquetteCubes`: the cube of a site, the region `□(b)` of a bond
  (`X(c)` at the coarse level) and the region `X(p)` of a bare plaquette (L35434–35436,
  L39027–39034, L38444–38445; `coe_plaquetteCubes`: `X(p)` from `LatticePlaquette.corners`), on
  the carrier partition with corners on the multiples of the cube side (the source fixes `π_k`
  without its origin, L34977); `mem_domainPoints_iff`: `domainPoints Z` is the preimage of `Z`
  under `levelCube` (`k ≤ K`).
* `NonpivotIncidentCoord κ D N K k Z`, `NonpivotCoord κ D N K k Y`: the scalar coordinates
  `(bond, colour)` of a colour basis indexed by `κ` (rs113 §5.1, §9 Lane C): the Gaussian index
  sets use incident bonds, the potentials inner bonds.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The pivots of a step of the tower -/

/-- The fine torus of a step `k → k + 1` of the tower of depth `K` is `L` times its coarse torus
(`k < K`). -/
theorem towerSize_sub_eq_mul (L N : ℕ) {K k : ℕ} (hk : k < K) :
    towerSize L N (K - k) = L * towerSize L N (K - (k + 1)) := by
  rw [show K - k = K - (k + 1) + 1 by omega, towerSize_succ]

/-- **The pivot of a coarse link of level `k + 1`** as a link of the level-`k` torus
`towerSize L N (K - k)` of the tower of depth `K` (L31312–31318): `pivotLink` transported along
`towerSize L N (K - k) = L · towerSize L N (K - (k + 1))` (`towerSize_sub_eq_mul`, `k < K`) by the
cast of residues. -/
def levelPivotLink (L N K k : ℕ) (c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι) :
    LatticeLink (ι → ZMod (towerSize L N (K - k))) ι :=
  ⟨fun ν ↦ ZMod.cast ((pivotLink L (towerSize L N (K - (k + 1))) c).site ν), c.dir⟩

variable {L N K M k : ℕ}

omit [Fintype ι] in
/-- **Distinct coarse links have distinct level pivots** (odd `L`, `k < K`): for `k < K` the cast
of residues is injective. -/
theorem levelPivotLink_injective [NeZero L] [NeZero N] (hL : Odd L) (hk : k < K) :
    Function.Injective (levelPivotLink (ι := ι) L N K k) := by
  intro c c' h
  have hd : (levelPivotLink L N K k c).dir = (levelPivotLink L N K k c').dir :=
    congrArg LatticeLink.dir h
  refine pivotLink_injective (N := towerSize L N (K - (k + 1))) hL (LatticeLink.ext ?_ hd)
  funext ν
  have hν := congrFun (congrArg LatticeLink.site h) ν
  dsimp only [levelPivotLink] at hν
  rw [ZMod.cast_eq_val, ZMod.cast_eq_val] at hν
  have hlt (x : ZMod (L * towerSize L N (K - (k + 1)))) : x.val < towerSize L N (K - k) := by
    rw [towerSize_sub_eq_mul L N hk]
    exact x.val_lt
  apply ZMod.val_injective
  have h1 := congrArg ZMod.val hν
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt _),
    Nat.mod_eq_of_lt (hlt _)] at h1
  exact h1

variable (L N K k) in
/-- **The pivots of a step** of the tower: the level pivots of all level-`(k + 1)` links (the
coordinates removed from `𝔛₀`, II-44, L38425–38427). -/
noncomputable def levelPivotLinks [NeZero L] [NeZero N] :
    Finset (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) :=
  univ.image (levelPivotLink L N K k)

/-! ### The transport between the tori of a step -/

omit [Fintype ι] [DecidableEq ι] in
variable (ι) in
/-- **The cast of residues** `(ℤ/a)^ι → (ℤ/b)^ι`, `x ↦ (ZMod.cast (x ν))_ν`; for `a = b` the
identification of the two tori (`castSite_castSite`). -/
def castSite (a b : ℕ) (x : ι → ZMod a) : ι → ZMod b :=
  fun ν ↦ ZMod.cast (x ν)

omit [Fintype ι] [DecidableEq ι] in
/-- **The cast of a link**: its start through `castSite`, the same direction. -/
def castLink (a b : ℕ) (l : LatticeLink (ι → ZMod a) ι) : LatticeLink (ι → ZMod b) ι :=
  ⟨castSite ι a b l.site, l.dir⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem castSite_self (a : ℕ) (x : ι → ZMod a) : castSite ι a a x = x :=
  funext fun ν ↦ ZMod.cast_id a (x ν)

omit [Fintype ι] [DecidableEq ι] in
theorem castSite_castSite {a b : ℕ} (h : a = b) (x : ι → ZMod a) :
    castSite ι b a (castSite ι a b x) = x := by
  subst h
  simp

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem castLink_self (a : ℕ) (l : LatticeLink (ι → ZMod a) ι) : castLink a a l = l := by
  simp [castLink]

omit [Fintype ι] [DecidableEq ι] in
theorem castLink_castLink {a b : ℕ} (h : a = b) (l : LatticeLink (ι → ZMod a) ι) :
    castLink b a (castLink a b l) = l := by
  subst h
  simp

omit [Fintype ι] in
/-- The level pivot is the pivot read through `castLink`. -/
theorem levelPivotLink_eq_castLink
    (c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι) :
    levelPivotLink L N K k c = castLink _ _ (pivotLink L (towerSize L N (K - (k + 1))) c) :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
variable (L N K k) in
/-- **A level-`k` field read on the fine torus of the step** `k → k + 1`: `V ∘ castLink`, along
`L · towerSize L N (K - (k + 1)) = towerSize L N (K - k)` (`towerSize_sub_eq_mul`, `k < K`). The
pivot of a coarse link is read at its level pivot (`stepField_pivotLink`). -/
def stepField {α : Type*} (V : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι → α) :
    LatticeLink (ι → ZMod (L * towerSize L N (K - (k + 1)))) ι → α :=
  fun l ↦ V (castLink _ _ l)

omit [Fintype ι] in
theorem stepField_pivotLink {α : Type*}
    (V : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι → α)
    (c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι) :
    stepField L N K k V (pivotLink L _ c) = V (levelPivotLink L N K k c) :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- For `k < K` reading on the step loses nothing: `stepField` is injective. -/
theorem stepField_injective {α : Type*} (hk : k < K) :
    Function.Injective (stepField (ι := ι) (α := α) L N K k) := by
  intro V V' h
  funext l
  have e := castLink_castLink (ι := ι) (towerSize_sub_eq_mul L N hk) l
  have h' := congrFun h (castLink _ _ l)
  simp only [stepField, e] at h'
  exact h'

/-! ### The nonpivot coordinates -/

variable [NeZero L] [NeZero N]

variable (L N K M k) in
/-- **The nonpivot bonds incident to `Z`**, `𝔛⟨Z⟩` (L35513–35516): the positive nonpivot level-`k`
bonds with at least one endpoint in the cubes `Z` of level `k`. -/
noncomputable def nonpivotIncidentLinks (Z : Region ι L N K M k) :
    Finset (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) := by
  classical
  exact univ.filter fun b ↦ (b.site ∈ domainPoints L N K M k Z ∨
    b.site + Pi.single b.dir 1 ∈ domainPoints L N K M k Z) ∧ b ∉ levelPivotLinks L N K k

variable (L N K M k) in
/-- **The nonpivot bonds inside `Y`**, `𝔛°⟨Y⟩` (L35516–35517): the positive nonpivot level-`k`
bonds with both endpoints in the cubes `Y` of level `k`. -/
noncomputable def nonpivotInnerLinks (Y : Region ι L N K M k) :
    Finset (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) := by
  classical
  exact univ.filter fun b ↦ (b.site ∈ domainPoints L N K M k Y ∧
    b.site + Pi.single b.dir 1 ∈ domainPoints L N K M k Y) ∧ b ∉ levelPivotLinks L N K k

/-- An inner bond is incident. -/
theorem nonpivotInnerLinks_subset (Y : Region ι L N K M k) :
    nonpivotInnerLinks L N K M k Y ⊆ nonpivotIncidentLinks L N K M k Y := by
  classical
  intro b hb
  simp only [nonpivotInnerLinks, nonpivotIncidentLinks, mem_filter, mem_univ, true_and] at hb ⊢
  exact ⟨Or.inl hb.1.1, hb.2⟩

/-- No pivot is a nonpivot coordinate. -/
theorem levelPivotLink_notMem_nonpivotIncidentLinks (Z : Region ι L N K M k)
    (c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι) :
    levelPivotLink L N K k c ∉ nonpivotIncidentLinks L N K M k Z := by
  classical
  simp only [nonpivotIncidentLinks, mem_filter, mem_univ, true_and, not_and, not_not]
  exact fun _ ↦ mem_image_of_mem _ (mem_univ c)

/-! ### Refining regions -/

variable (L N K M k) in
/-- **The level-`k` cubes of a level-`(k + 1)` cube** `q`: the `L^ι` cubes `L q + a`,
`a ∈ {0, …, L - 1}^ι`, with the common corner origin of the two partitions (L35466–35470). -/
def childCubes (q : Cubes ι L N K M (k + 1)) : Region ι L N K M k :=
  univ.image fun a : ι → Fin L ↦ fun ν ↦ ((L * (q ν).val + a ν : ℕ) : ZMod _)

variable (L N K M k) in
/-- **The refinement of a region** of level `k + 1` into its cubes of level `k`. -/
def refineRegion (R : Region ι L N K M (k + 1)) : Region ι L N K M k :=
  R.biUnion (childCubes L N K M k)

/-! ### The cube regions of bonds and plaquettes -/

variable (L N K M k) in
/-- **The level-`k` cube of a level-`k` site** (cubes of side `M` in level-`k` units, the
localisation partition `π_k` with corners on the multiples of `M`, as in `domainPoints`). -/
def levelCube (x : ι → ZMod (towerSize L N (K - k))) : Cubes ι L N K M k :=
  cubeIndex M (cubeCount (towerSize L N K) M L k) x

variable (L N K M k) in
/-- **The cubes of a bond** `□(b)`: the union of the level-`k` cubes containing the endpoints of a
level-`k` bond (L35434–35436, L39027–39028). At level `k + 1` it is the region `X(c)` of a coarse
bond, the coarse cubes containing `c₋` and `c₊` (II-44, L38444–38445). -/
def linkCubes (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) : Region ι L N K M k :=
  {levelCube L N K M k b.site, levelCube L N K M k (b.site + Pi.single b.dir 1)}

omit [NeZero L] [NeZero N] in
/-- `□(b)` consists of one cube or two (L39032–39033). -/
theorem card_linkCubes_le (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) :
    #(linkCubes L N K M k b) ≤ 2 :=
  card_le_two

omit [Fintype ι] [DecidableEq ι] in
/-- For `k < K` the cast of a site of the fine torus of the step keeps its residue. -/
theorem val_castSite_step (hk : k < K) (x : ι → ZMod (L * towerSize L N (K - (k + 1)))) (ν : ι) :
    (castSite ι _ (towerSize L N (K - k)) x ν).val = (x ν).val := by
  simp only [castSite]
  rw [ZMod.cast_eq_val, ZMod.val_natCast, towerSize_sub_eq_mul L N hk]
  exact Nat.mod_eq_of_lt (x ν).val_lt

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- For `k < K` the cast of the step commutes with a unit step `e_μ`. -/
theorem castSite_add_single (hk : k < K) (x : ι → ZMod (L * towerSize L N (K - (k + 1))))
    (μ : ι) :
    castSite ι _ (towerSize L N (K - k)) (x + Pi.single μ 1) =
      castSite ι _ (towerSize L N (K - k)) x + Pi.single μ 1 := by
  have hd : towerSize L N (K - k) ∣ L * towerSize L N (K - (k + 1)) :=
    dvd_of_eq (towerSize_sub_eq_mul L N hk)
  funext ν
  simp only [castSite, Pi.add_apply, ZMod.cast_add hd]
  by_cases h : ν = μ
  · subst h
    simp [ZMod.cast_one hd]
  · simp [h]

omit [Fintype ι] [DecidableEq ι] in
/-- **The level-`k` cube of a point of the step depends only on its block** (`L ∣ M`, `k < K`):
the cubes of side `M` are unions of blocks of side `L`. -/
theorem levelCube_castSite_eq_of_torusBlockIndex_eq (hLM : L ∣ M) (hk : k < K)
    {x x' : ι → ZMod (L * towerSize L N (K - (k + 1)))}
    (h : torusBlockIndex L _ x = torusBlockIndex L _ x') :
    levelCube L N K M k (castSite ι _ _ x) = levelCube L N K M k (castSite ι _ _ x') := by
  obtain ⟨M', rfl⟩ := hLM
  funext ν
  have hν := congrArg ZMod.val (congrFun h ν)
  rw [val_torusBlockIndex, val_torusBlockIndex] at hν
  simp only [levelCube, cubeIndex, val_castSite_step hk, ← Nat.div_div_eq_div_mul, hν]

omit [Fintype ι] [DecidableEq ι] in
/-- **The points of a set of cubes are the sites whose cube is in it** (`k ≤ K`): `domainPoints`
(the level-`k` images of the bare sites of the cubes of side `M L^k`) is the preimage of `Z` under
`levelCube` (the cubes of side `M` of the level-`k` torus). -/
theorem mem_domainPoints_iff (hk : k ≤ K) {Z : Region ι L N K M k}
    {z : ι → ZMod (towerSize L N (K - k))} :
    z ∈ domainPoints L N K M k Z ↔ levelCube L N K M k z ∈ Z := by
  have key (x : ι → ZMod (towerSize L N K)) :
      cubeIndex (M * L ^ k) (cubeCount (towerSize L N K) M L k) x =
        levelCube L N K M k (towerIndex L N K (K - k) x) := by
    funext μ
    simp only [cubeIndex, levelCube]
    rw [val_towerIndex (Nat.sub_le K k), Nat.sub_sub_self hk, Nat.div_div_eq_div_mul,
      mul_comm (L ^ k) M]
  simp only [domainPoints, regionPoints, domainSites, cubeSites, Set.mem_image, Set.mem_preimage,
    Finset.mem_coe, key]
  refine ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ⟨fun μ ↦ (((z μ).val * L ^ k : ℕ) : ZMod _), ?_⟩⟩
  have hz' : towerIndex L N K (K - k) (fun μ ↦ (((z μ).val * L ^ k : ℕ) : ZMod _)) = z := by
    funext μ
    refine ZMod.val_injective _ ?_
    have hlt : (z μ).val * L ^ k < towerSize L N K := by
      have h1 : (z μ).val < L ^ (K - k) * N := (z μ).val_lt.trans_eq (towerSize_eq (K - k))
      calc (z μ).val * L ^ k < L ^ (K - k) * N * L ^ k :=
            Nat.mul_lt_mul_of_pos_right h1 (pow_pos (NeZero.pos L) k)
        _ = L ^ K * N := by rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hk]
        _ = towerSize L N K := (towerSize_eq K).symm
    rw [val_towerIndex (Nat.sub_le K k), Nat.sub_sub_self hk, ZMod.val_natCast,
      Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ (pow_pos (NeZero.pos L) k)]
  exact ⟨by rw [hz']; exact hz, hz'⟩

/-- **A nonpivot bond whose cubes are `Y` is inner to `Y`** (`k ≤ K`): `□(b) = Y` puts both end
points of `b` in `Y`, so the potentials' bonds `□(b) = Y` read the coordinates of `𝔛°⟨Y⟩`. -/
theorem mem_nonpivotInnerLinks_of_linkCubes_eq (hk : k ≤ K) {Y : Region ι L N K M k}
    {b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι} (hb : linkCubes L N K M k b = Y)
    (hp : b ∉ levelPivotLinks L N K k) : b ∈ nonpivotInnerLinks L N K M k Y := by
  classical
  simp only [nonpivotInnerLinks, mem_filter, mem_univ, true_and, mem_domainPoints_iff hk, ← hb,
    linkCubes, mem_insert, mem_singleton, true_or, or_true, and_self, true_and]
  exact hp

variable [LinearOrder ι] in
variable (L N K M k) in
/-- **The cubes of a bare plaquette** `X(p)`: the union of the level-`k` cubes (side `M L^k` in
bare units, `cubeIndex` as in `domainSites`) containing the four corners of a plaquette of the
bare torus (L39030–39031). -/
def plaquetteCubes (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) : Region ι L N K M k :=
  {cubeIndex (M * L ^ k) (cubeCount (towerSize L N K) M L k) p.site,
    cubeIndex (M * L ^ k) (cubeCount (towerSize L N K) M L k) (p.site + Pi.single p.dir1 1),
    cubeIndex (M * L ^ k) (cubeCount (towerSize L N K) M L k)
      (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1),
    cubeIndex (M * L ^ k) (cubeCount (towerSize L N K) M L k) (p.site + Pi.single p.dir2 1)}

omit [NeZero L] [NeZero N] in
variable [LinearOrder ι] in
/-- `X(p)` consists of at most four cubes (L39033–39034). -/
theorem card_plaquetteCubes_le (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
    #(plaquetteCubes L N K M k p) ≤ 4 :=
  card_le_four

omit [NeZero L] [NeZero N] in
variable [LinearOrder ι] in
/-- **`X(p)` is the set of cubes of the corners of `p`** (L39030–39031): the four listed points of
`plaquetteCubes` are the end points of the links of `p` (`LatticePlaquette.corners`). -/
theorem coe_plaquetteCubes (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
    (plaquetteCubes L N K M k p : Set (Cubes ι L N K M k)) =
      cubeIndex (M * L ^ k) (cubeCount (towerSize L N K) M L k) ''
        LatticePlaquette.corners (Pi.single · 1) p := by
  have hc : LatticePlaquette.corners (Pi.single · 1) p = {p.site, p.site + Pi.single p.dir1 1,
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1, p.site + Pi.single p.dir2 1} := by
    ext x
    simp only [LatticePlaquette.corners, LatticePlaquette.links, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨l, hl, hx | hx⟩ <;> rcases hl with rfl | rfl | rfl | rfl <;>
        simp only [hx, add_right_comm, true_or, or_true]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨_, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨_, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨⟨p.site + Pi.single p.dir1 1, p.dir2⟩, Or.inr (Or.inl rfl), Or.inr rfl⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), Or.inr rfl⟩
  rw [hc]
  simp [plaquetteCubes, Set.image_insert_eq, Set.image_singleton]

/-! ### The scalar coordinates -/

variable {n : Type*}

variable (κ : Type*) in
/-- **The incident nonpivot scalar coordinates** `(b, a)`, `b ∈ 𝔛⟨Z⟩`, `a ∈ κ` a colour basis
index: the index set of the local Gaussian data (rs113 §5.1, §9 Lane C). -/
abbrev NonpivotIncidentCoord (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    (Z : Region ι D.L N K D.M k) : Type _ :=
  ↥(nonpivotIncidentLinks D.L N K D.M k Z) × κ

variable (κ : Type*) in
/-- **The inner nonpivot scalar coordinates** `(b, a)`, `b ∈ 𝔛°⟨Y⟩`: the arguments of the
interaction potentials (rs113 §9 Lane C). -/
abbrev NonpivotCoord (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    (Y : Region ι D.L N K D.M k) : Type _ :=
  ↥(nonpivotInnerLinks D.L N K D.M k Y) × κ

end LatticeGauge.LargeField
