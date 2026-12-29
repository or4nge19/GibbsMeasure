/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Multiscale
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Tower

/-!
# Domain sequences and the retained bonds of a structure

T. Bałaban, *Spaces of regular gauge field configurations on a lattice and gauge fixing
conditions*, CMP 99 (1985), 75, Sect. A, (1.3)–(1.6) and (1.12)–(1.13), pp. 77–78, on the tower of
tori `(ℤ/N)^ι ← (ℤ/LN)^ι ← ⋯ ← (ℤ/L^k N)^ι` (`towerSize`; the finest torus is Bałaban's `T_η`,
the torus of level `i` is his `T^{(k - i)}`).

**Domain sequences** (`IsDomainSequence`, (1.3)–(1.4)). Domains `Ω 0 ⊇ Ω 1 ⊇ ⋯ ⊇ Ω k` of the fine
torus, each `Ω j` a union of cubes of side `M L^j` (hence of blocks of side `L^j`,
`IsDomainSequence.mem_of_blockCorner_eq`), separated: a site outside `Ω j` is farther than
`ϱ L^j` from every site of `Ω (j + 1)` in the nearest-neighbour distance (`ϱ = R M₁` in (1.4)).
The layers are those of `Multiscale.layer` (the largest `j ≤ k` with `x ∈ Ω j`), constant on the
blocks of their own size (`Multiscale.layer_eq_of_blockCorner_eq`).

**The sets `Λ_j`** ((1.5), `levelSites`). The sites of the torus of level `i` whose block (of side
`L^{k - i}`) lies in `Ω` at layer exactly `k - i`, i.e.
`Λ_{k - i} = Ω_{k-i}^{(k-i)} ∖ Ω_{k-i+1}^{(k-i)}`; `towerIndex` maps a fine site to its site of
level `i`, and the levels nest (`LargeField.towerIndex_towerIndex`). The decomposition (1.6),
`Ω₀ = ⋃_j B^j(Λ_j)`: a fine site is in `Ω 0` iff its site of level `k - j(x)` is in `Λ_{j(x)}`,
and the blocks of the `Λ_j` are disjoint
(`mem_levelSites_towerIndex_iff`, `mem_domain_zero_iff`, `eq_of_towerIndex_mem_levelSites`).

**The retained bonds** ((1.12)–(1.13), `retainedBonds`). Bałaban identifies a domain with its set of
bonds, and `Λ_j = Ω_j ∖ Ω_{j+1}` as a set of bonds is the bonds with an end point in `Ω_j` and none
in `Ω_{j+1}` (CMP 102 (1985), 277–309, (4) and (7)): at level `i`, a bond of the torus of level `i`
is retained iff the largest layer of its end points is exactly `k - i`, i.e. an end point lies in
`Λ_{k - i}` (`levelSites`) and none in `Ω_{k-i+1}` (`levelInnerSites`, the sites of level `i` of
layer `> k - i`). A bond of level `i` crossing from `Λ_{k - i}` into `Ω_{k-i+1}` is not data: its
end point in the domain is a site of a block of `Ω_{k-i+1}` which the gauge fixing of the finer
steps moves (`LargeField.DomainCritical`). These are the retained bonds consumed by the constraint
family of a structure `structureLogC A L N k (retainedBonds L N k Ω)`
(`BackgroundField/Tower.lean`): the configurations of `𝔅_k(𝔅_k, V)` in (1.13) are the fibres of this
map. For the domains equal to the torus the retention is the flat one, all the bonds of level `0`
(`retainedBonds_univ`), whose constraint is `M^k` (`structureLogC_flat`).

**Maximal domain sequences** (`maximalDomains`, CMP 109 (1987), condition (iv), p. 262: "the
sequence `{Ω_n}` of maximal possible domains satisfying (1.3)–(1.6) [14]" with `Ω₀ = X`): `Ω₀ = X`
and `Ω_{n+1}` the union of the cubes of side `M L^{n+1}` all of whose sites are farther than
`ϱ L^n` from the complement of `Ω_n`. It is a domain sequence under the nesting of the cubes
(`isDomainSequence_maximalDomains`) and contains every domain sequence starting inside `X`
(`le_maximalDomains`).
-/

@[expose] public section

open Finset SimpleGraph

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Sites of the levels of the tower -/

section TowerIndex

/-- The site of the torus of level `i` containing the site `x` of the finest torus of the tower:
`⌊x / L^{k - i}⌋`. -/
def towerIndex (L N k i : ℕ) (x : ι → ZMod (towerSize L N k)) : ι → ZMod (towerSize L N i) :=
  fun μ ↦ (((x μ).val / L ^ (k - i) : ℕ) : ZMod (towerSize L N i))

omit [Fintype ι] [LinearOrder ι] in
theorem val_towerIndex {L N k i : ℕ} [NeZero L] [NeZero N] (hik : i ≤ k)
    (x : ι → ZMod (towerSize L N k)) (μ : ι) :
    (towerIndex L N k i x μ).val = (x μ).val / L ^ (k - i) := by
  refine ZMod.val_natCast_of_lt ?_
  have hx : (x μ).val < L ^ k * N := (ZMod.val_lt (x μ)).trans_eq (towerSize_eq (L := L) (N := N) k)
  refine lt_of_lt_of_eq ?_ (towerSize_eq (L := L) (N := N) i).symm
  rw [Nat.div_lt_iff_lt_mul (pow_pos (NeZero.pos L) _)]
  calc (x μ).val < L ^ k * N := hx
    _ = L ^ i * N * L ^ (k - i) := by
        rw [mul_comm (L ^ i) N, mul_assoc, ← pow_add, Nat.add_sub_cancel' hik, mul_comm]

omit [Fintype ι] [LinearOrder ι] in
/-- **Two fine sites have the same site of level `i` iff they lie in the same block** of side
`L^{k - i}`. -/
theorem towerIndex_eq_iff {L N k i : ℕ} [NeZero L] [NeZero N] (hik : i ≤ k)
    {x y : ι → ZMod (towerSize L N k)} :
    towerIndex L N k i x = towerIndex L N k i y ↔
      Multiscale.blockCorner L (k - i) x = Multiscale.blockCorner L (k - i) y := by
  rw [Multiscale.blockCorner_eq_iff (NeZero.pos L), funext_iff]
  refine forall_congr' fun μ ↦ ?_
  rw [← (ZMod.val_injective _).eq_iff, val_towerIndex hik, val_towerIndex hik]

omit [Fintype ι] [LinearOrder ι] in
@[simp]
theorem towerIndex_self {L N k : ℕ} [NeZero L] [NeZero N] (x : ι → ZMod (towerSize L N k)) :
    towerIndex L N k k x = x := by
  funext μ
  simp [towerIndex]

omit [Fintype ι] [LinearOrder ι] in
/-- **The levels of the tower are nested** (RS8 (5.6)): the site of level `i` of a fine site is
the site of level `i` of its site of level `j`, for `i ≤ j ≤ k`. -/
theorem LargeField.towerIndex_towerIndex {L N k i j : ℕ} [NeZero L] [NeZero N] (hij : i ≤ j)
    (hjk : j ≤ k) (x : ι → ZMod (towerSize L N k)) :
    towerIndex L N j i (towerIndex L N k j x) = towerIndex L N k i x := by
  funext μ
  have h := val_towerIndex (L := L) (N := N) hjk x μ
  change (((towerIndex L N k j x μ).val / L ^ (j - i) : ℕ) : ZMod (towerSize L N i)) =
    (((x μ).val / L ^ (k - i) : ℕ) : ZMod (towerSize L N i))
  rw [h, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3
  omega

end TowerIndex

/-! ### Domain sequences -/

section Domains

local notation "𝕋" n => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

variable {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}

variable (L N k M ϱ) in
/-- **A domain sequence** (CMP 99 (1985), 75, (1.3)–(1.4), p. 77) on the finest torus of the tower:
domains `Ω 0 ⊇ Ω 1 ⊇ ⋯ ⊇ Ω k`, each `Ω j` a union of cubes of side `M L^j`, with a site outside
`Ω j` farther than `ϱ L^j` from every site of `Ω (j + 1)` (`ϱ = R M₁`). -/
structure IsDomainSequence (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))) : Prop where
  antitone : ∀ j, j < k → Ω (j + 1) ⊆ Ω j
  cubes : ∀ j, j ≤ k → ∀ x y : ι → ZMod (towerSize L N k),
    (∀ μ, (x μ).val / (M * L ^ j) = (y μ).val / (M * L ^ j)) → x ∈ Ω j → y ∈ Ω j
  separated : ∀ j, j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * L ^ j < (𝕋 (towerSize L N k)).dist x y

variable {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

omit [Fintype ι] in
/-- **The domains are unions of blocks of side `L^j`** (a block lies in one cube). -/
theorem IsDomainSequence.mem_of_blockCorner_eq (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hL : 0 < L) {j : ℕ} (hj : j ≤ k) {x y : ι → ZMod (towerSize L N k)}
    (h : Multiscale.blockCorner L j x = Multiscale.blockCorner L j y) (hx : x ∈ Ω j) :
    y ∈ Ω j := by
  refine hΩ.cubes j hj x y (fun μ ↦ ?_) hx
  have h' := (Multiscale.blockCorner_eq_iff hL).1 h μ
  rw [mul_comm M, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h']

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem IsDomainSequence.antitone_le (hΩ : IsDomainSequence L N k M ϱ Ω) {i j : ℕ} (hij : i ≤ j)
    (hjk : j ≤ k) : Ω j ⊆ Ω i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (hΩ.antitone j (by omega)).trans (ih (by omega))

omit [NeZero L] [NeZero N] in
/-- For a domain sequence, a site of `Ω 0` is in `Ω j` iff its layer is at least `j`. -/
theorem IsDomainSequence.mem_iff_le_layer (hΩ : IsDomainSequence L N k M ϱ Ω) {j : ℕ}
    (hj : j ≤ k) {x : ι → ZMod (towerSize L N k)} (hx : x ∈ Ω 0) :
    x ∈ Ω j ↔ j ≤ Multiscale.layer k Ω x := by
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · exact ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ hx⟩
  · exact Multiscale.mem_iff_le_layer (fun i _ hi ↦ hΩ.antitone i hi) hpos hj

/-- **Layers are constant on blocks of their own size** for a domain sequence. -/
theorem IsDomainSequence.layer_eq_of_blockCorner_eq (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hL : 0 < L) {x y : ι → ZMod (towerSize L N k)}
    (h : Multiscale.blockCorner L (Multiscale.layer k Ω x) x =
      Multiscale.blockCorner L (Multiscale.layer k Ω x) y) :
    Multiscale.layer k Ω y = Multiscale.layer k Ω x :=
  Multiscale.layer_eq_of_blockCorner_eq hL (fun i _ hi ↦ hΩ.antitone i hi)
    (fun _ _ hj _ _ hxy hx ↦ hΩ.mem_of_blockCorner_eq hL hj hxy hx) h

/-- **`Ω 0` is a union of blocks of each site's own layer size**: a site in the block of side
`L^{j(x)}` of a site `x ∈ Ω 0` is in `Ω 0`. -/
theorem IsDomainSequence.mem_zero_of_blockCorner_eq (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hL : 0 < L) {x y : ι → ZMod (towerSize L N k)} (hx : x ∈ Ω 0)
    (h : Multiscale.blockCorner L (Multiscale.layer k Ω x) x =
      Multiscale.blockCorner L (Multiscale.layer k Ω x) y) : y ∈ Ω 0 :=
  hΩ.antitone_le (Nat.zero_le _) (Multiscale.layer_le k Ω x)
    (hΩ.mem_of_blockCorner_eq hL (Multiscale.layer_le k Ω x) h
      ((hΩ.mem_iff_le_layer (Multiscale.layer_le k Ω x) hx).2 le_rfl))

end Domains

/-! ### The sets `Λ_j` and the decomposition (1.6) -/

section Levels

variable {L N k M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

variable (L N k) in
/-- **The set `Λ_{k - i}`** (CMP 99 (1985), 75, (1.5), p. 77) on the torus of level `i`: the sites
of level `i` whose block contains a site of `Ω 0` of layer exactly `k - i`. For a domain sequence
the whole block then lies in `Ω_{k-i} ∖ Ω_{k-i+1}` (`mem_levelSites_towerIndex_iff`). -/
noncomputable def levelSites (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))) (i : ℕ) :
    Finset (ι → ZMod (towerSize L N i)) :=
  ((Ω 0).filter fun x ↦ Multiscale.layer k Ω x = k - i).image (towerIndex L N k i)

/-- **A fine site lies in a block of `Λ_{k - i}` iff it is a site of `Ω 0` of layer `k - i`**. -/
theorem mem_levelSites_towerIndex_iff [NeZero L] [NeZero N]
    (hΩ : IsDomainSequence L N k M ϱ Ω) {i : ℕ} (hik : i ≤ k)
    (x : ι → ZMod (towerSize L N k)) :
    towerIndex L N k i x ∈ levelSites L N k Ω i ↔ x ∈ Ω 0 ∧ Multiscale.layer k Ω x = k - i := by
  have hL := NeZero.pos L
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h
    obtain ⟨hy0, hyl⟩ := Finset.mem_filter.1 hy
    have hc : Multiscale.blockCorner L (Multiscale.layer k Ω y) y =
        Multiscale.blockCorner L (Multiscale.layer k Ω y) x := by
      rw [hyl]
      exact (towerIndex_eq_iff hik).1 hyx
    exact ⟨hΩ.mem_zero_of_blockCorner_eq hL hy0 hc,
      (hΩ.layer_eq_of_blockCorner_eq hL hc).trans hyl⟩
  · rintro ⟨hx0, hxl⟩
    exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx0, hxl⟩, rfl⟩

/-- **The decomposition (1.6)**, `Ω₀ = ⋃_j B^j(Λ_j)`: a fine site is in `Ω 0` iff its site of the
level of its layer lies in the corresponding `Λ`. -/
theorem mem_domain_zero_iff [NeZero L] [NeZero N] (hΩ : IsDomainSequence L N k M ϱ Ω)
    (x : ι → ZMod (towerSize L N k)) :
    x ∈ Ω 0 ↔ ∃ i ≤ k, towerIndex L N k i x ∈ levelSites L N k Ω i := by
  constructor
  · intro hx
    refine ⟨k - Multiscale.layer k Ω x, Nat.sub_le _ _, ?_⟩
    rw [mem_levelSites_towerIndex_iff hΩ (Nat.sub_le _ _)]
    exact ⟨hx, by have := Multiscale.layer_le k Ω x; omega⟩
  · rintro ⟨i, hik, h⟩
    exact ((mem_levelSites_towerIndex_iff hΩ hik x).1 h).1

/-- **The blocks of the `Λ_j` are disjoint**: a fine site lies in the block of at most one level. -/
theorem eq_of_towerIndex_mem_levelSites [NeZero L] [NeZero N]
    (hΩ : IsDomainSequence L N k M ϱ Ω) {i i' : ℕ} (hik : i ≤ k) (hi'k : i' ≤ k)
    {x : ι → ZMod (towerSize L N k)} (h : towerIndex L N k i x ∈ levelSites L N k Ω i)
    (h' : towerIndex L N k i' x ∈ levelSites L N k Ω i') : i = i' := by
  have h₁ := ((mem_levelSites_towerIndex_iff hΩ hik x).1 h).2
  have h₂ := ((mem_levelSites_towerIndex_iff hΩ hi'k x).1 h').2
  omega

variable (L N k) in
/-- **The sites of level `i` inside `Ω_{k-i+1}`**: the sites of level `i` whose block contains a
site of `Ω 0` of layer larger than `k - i` (for a domain sequence the whole block then lies in
`Ω_{k-i+1}`, `mem_levelInnerSites_towerIndex_iff`). -/
noncomputable def levelInnerSites (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))) (i : ℕ) :
    Finset (ι → ZMod (towerSize L N i)) :=
  ((Ω 0).filter fun x ↦ k - i < Multiscale.layer k Ω x).image (towerIndex L N k i)

/-- **A fine site lies in a block of level `i` inside `Ω_{k-i+1}`** iff it is a site of `Ω 0` of
layer larger than `k - i`. -/
theorem mem_levelInnerSites_towerIndex_iff [NeZero L] [NeZero N]
    (hΩ : IsDomainSequence L N k M ϱ Ω) {i : ℕ} (hik : i ≤ k)
    (x : ι → ZMod (towerSize L N k)) :
    towerIndex L N k i x ∈ levelInnerSites L N k Ω i ↔
      x ∈ Ω 0 ∧ k - i < Multiscale.layer k Ω x := by
  have hL := NeZero.pos L
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h
    obtain ⟨hy0, hyl⟩ := Finset.mem_filter.1 hy
    -- the block of side `L^{k-i}` of `y` lies in `Ω_{k-i+1}`, hence in `Ω_{layer y}`
    have hyk : k - i + 1 ≤ k := by have := Multiscale.layer_le k Ω y; omega
    have hyin : y ∈ Ω (k - i + 1) :=
      (hΩ.mem_iff_le_layer hyk hy0).2 (by omega)
    have hblk : Multiscale.blockCorner L (k - i) y = Multiscale.blockCorner L (k - i) x :=
      (towerIndex_eq_iff hik).1 hyx
    have hblk' : Multiscale.blockCorner L (k - i + 1) y =
        Multiscale.blockCorner L (k - i + 1) x := by
      rw [Multiscale.blockCorner_eq_iff hL] at hblk ⊢
      intro μ
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hblk μ]
    have hxin : x ∈ Ω (k - i + 1) := hΩ.mem_of_blockCorner_eq hL hyk hblk' hyin
    have hx0 : x ∈ Ω 0 := hΩ.antitone_le (Nat.zero_le _) hyk hxin
    exact ⟨hx0, by have := (hΩ.mem_iff_le_layer hyk hx0).1 hxin; omega⟩
  · rintro ⟨hx0, hxl⟩
    exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx0, hxl⟩, rfl⟩

omit [LinearOrder ι] in
/-- **No site of the coarsest level is inside a further domain.** -/
@[simp]
theorem levelInnerSites_zero : levelInnerSites L N k Ω 0 = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun y hy ↦ ?_
  obtain ⟨x, hx, -⟩ := Finset.mem_image.1 hy
  have := Multiscale.layer_le k Ω x
  have := (Finset.mem_filter.1 hx).2
  omega

omit [LinearOrder ι] in
theorem levelInnerSites_of_eq_zero {i : ℕ} (hi : i = 0) : levelInnerSites L N k Ω i = ∅ := by
  subst hi
  exact levelInnerSites_zero

/-- **A site of level `i` outside the image of `Ω_{k-i+1}` is not inside `Ω_{k-i+1}`.** -/
theorem notMem_levelInnerSites_of_notMem_image [NeZero L] [NeZero N]
    (hΩ : IsDomainSequence L N k M ϱ Ω) {i : ℕ} {c : ι → ZMod (towerSize L N i)}
    (hc : c ∉ (Ω (k - i + 1)).image (towerIndex L N k i)) : c ∉ levelInnerSites L N k Ω i := by
  intro hin
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hin
  obtain ⟨hy0, hyl⟩ := Finset.mem_filter.1 hy
  have hle : k - i + 1 ≤ k := by have := Multiscale.layer_le k Ω y; omega
  exact hc (Finset.mem_image_of_mem _ ((hΩ.mem_iff_le_layer hle hy0).2 (by omega)))

/-- **A site of `Λ_{k - i}` is not inside `Ω_{k-i+1}`**, for a domain sequence. -/
theorem notMem_levelInnerSites_of_mem_levelSites [NeZero L] [NeZero N]
    (hΩ : IsDomainSequence L N k M ϱ Ω) {i : ℕ} (hik : i ≤ k) {y : ι → ZMod (towerSize L N i)}
    (hy : y ∈ levelSites L N k Ω i) : y ∉ levelInnerSites L N k Ω i := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
  rw [mem_levelSites_towerIndex_iff hΩ hik] at hy
  rw [mem_levelInnerSites_towerIndex_iff hΩ hik]
  omega

end Levels

/-! ### The retained bonds of a structure -/

section Retained

variable {L N k : ℕ} [NeZero L] [NeZero N]

variable (L N k) in
/-- **The retained bonds** (CMP 99 (1985), 75, (1.12)–(1.13), p. 78; CMP 102 (1985), 277–309,
(4), (7)): at level `i`, the bonds of the torus of level `i` the largest layer of whose end
points is exactly `k - i`: an end point in `Λ_{k - i}` (`levelSites`) and none in `Ω_{k-i+1}`
(`levelInnerSites`). The constraint family of the structure is
`structureLogC A L N k (retainedBonds L N k Ω)`. -/
noncomputable def retainedBonds (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))) :
    (i : Fin (k + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N i)) ι) :=
  fun i ↦ univ.filter fun b ↦ (b.site ∈ levelSites L N k Ω i ∨
    b.target (Pi.single · 1) ∈ levelSites L N k Ω i) ∧
    b.site ∉ levelInnerSites L N k Ω i ∧ b.target (Pi.single · 1) ∉ levelInnerSites L N k Ω i

theorem mem_retainedBonds {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))} {i : Fin (k + 1)}
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} :
    b ∈ retainedBonds L N k Ω i ↔ (b.site ∈ levelSites L N k Ω i ∨
      b.target (Pi.single · 1) ∈ levelSites L N k Ω i) ∧
      b.site ∉ levelInnerSites L N k Ω i ∧
      b.target (Pi.single · 1) ∉ levelInnerSites L N k Ω i := by
  simp [retainedBonds]

/-- **A retained bond of level `i` has no end point in a block of `Ω_{k-i+1}`**: for a domain
sequence, a fine site of layer larger than `k - i` is not in the block of an end point. -/
theorem towerIndex_ne_of_mem_retainedBonds {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))} (hΩ : IsDomainSequence L N k M ϱ Ω)
    {i : Fin (k + 1)} {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b ∈ retainedBonds L N k Ω i) {x : ι → ZMod (towerSize L N k)} (hx : x ∈ Ω 0)
    (hxl : k - i < Multiscale.layer k Ω x) :
    towerIndex L N k i x ≠ b.site ∧ towerIndex L N k i x ≠ b.target (Pi.single · 1) := by
  have hin := (mem_levelInnerSites_towerIndex_iff hΩ (Nat.le_of_lt_succ i.2) x).2 ⟨hx, hxl⟩
  obtain ⟨-, h₁, h₂⟩ := (mem_retainedBonds).1 hb
  exact ⟨fun h ↦ h₁ (h ▸ hin), fun h ↦ h₂ (h ▸ hin)⟩

/-- **For the domains equal to the torus the retention is the flat one**: all the bonds of level
`0` and none finer, whose constraint is the `k`-step constraint `M^k` (`structureLogC_flat`). -/
theorem retainedBonds_univ :
    retainedBonds L N k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N k)))) =
      fun j : Fin (k + 1) ↦ (if (j : ℕ) = 0 then univ else ∅ :
        Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι)) := by
  have hlayer (x : ι → ZMod (towerSize L N k)) :
      Multiscale.layer k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N k)))) x = k :=
    Nat.findGreatest_eq (Finset.mem_univ x)
  funext j
  split_ifs with hj
  · refine Finset.eq_univ_of_forall fun b ↦ (mem_retainedBonds).2 ⟨Or.inl ?_, ?_, ?_⟩
    rotate_left
    · rw [levelInnerSites_of_eq_zero hj]
      exact Finset.notMem_empty _
    · rw [levelInnerSites_of_eq_zero hj]
      exact Finset.notMem_empty _
    obtain ⟨j, hjk⟩ := j
    simp only at hj
    subst hj
    -- every site of level `0` is the image of a fine site, of layer `k`
    obtain ⟨x, hx⟩ : ∃ x : ι → ZMod (towerSize L N k), towerIndex L N k 0 x = b.site := by
      refine ⟨fun μ ↦ (((b.site μ).val * L ^ k : ℕ) : ZMod (towerSize L N k)), funext fun μ ↦ ?_⟩
      have hlt : (b.site μ).val * L ^ k < towerSize L N k := by
        have h1 : (b.site μ).val < N := ZMod.val_lt (b.site μ)
        refine lt_of_lt_of_eq ?_ (towerSize_eq (L := L) (N := N) k).symm
        rw [mul_comm (L ^ k) N]
        exact Nat.mul_lt_mul_of_pos_right h1 (pow_pos (NeZero.pos L) k)
      rw [← (ZMod.val_injective _).eq_iff, val_towerIndex (Nat.zero_le k),
        ZMod.val_natCast_of_lt hlt, Nat.sub_zero, Nat.mul_div_cancel _ (pow_pos (NeZero.pos L) k)]
    rw [← hx]
    exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [hlayer]; simp⟩, rfl⟩
  · refine Finset.eq_empty_of_forall_notMem fun b hb ↦ ?_
    have hne : k - (j : ℕ) ≠ k := by have := j.isLt; omega
    rcases ((mem_retainedBonds).1 hb).1 with h | h <;>
    · obtain ⟨x, hx, -⟩ := Finset.mem_image.1 h
      exact hne ((Finset.mem_filter.1 hx).2.symm.trans (hlayer x))

variable {A : Type*} [CStarAlgebra A]

/-- **The structure of the domains equal to the torus is `M^k`**: on its retained bonds (all the
bonds of level `0`) the constraint family is the `k`-step constraint. -/
theorem structureLogC_retainedBonds_univ (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A)
    (b : LatticeLink (ι → ZMod N) ι)
    (hb : b ∈ retainedBonds L N k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N k)))) 0) :
    structureLogC A L N k (retainedBonds L N k fun _ ↦ univ) Z 0 ⟨b, hb⟩ =
      iterCoarseLogC A L N k Z b := by
  change levelLogC A L N k Z 0 b = _
  exact congrFun (levelLogC_zero k Z) b

end Retained

/-! ### Maximal domain sequences -/

section Maximal

local notation "𝕋" n => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

variable {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}

open Classical in
variable (L N M ϱ) in
/-- **The maximal domain sequence** of `X` (CMP 109 (1987), condition (iv), p. 262; CMP 99 (1985),
75, (1.3)–(1.4)): `Ω₀ = X` and `Ω_{n+1}` the union of the cubes of side `M L^{n+1}` all of whose
sites are farther than `ϱ L^n` from every site outside `Ω_n`. The distance is the graph distance
of the nearest-neighbour torus `𝕋` (`cubeWallGraph`), the `ℓ¹` metric of the torus
(`Multiscale.torusDist_eq_dist`); the cube collars `cubeNbhd`, `cubeInterior` use the sup
metric (Divergences METRIC-NAME). -/
noncomputable def maximalDomains (X : Finset (ι → ZMod (towerSize L N k))) :
    ℕ → Finset (ι → ZMod (towerSize L N k))
  | 0 => X
  | n + 1 => univ.filter fun y ↦ ∀ y' : ι → ZMod (towerSize L N k),
      (∀ μ, (y' μ).val / (M * L ^ (n + 1)) = (y μ).val / (M * L ^ (n + 1))) →
        ∀ z ∉ maximalDomains X n, ϱ * L ^ n < (𝕋 (towerSize L N k)).dist z y'

theorem mem_maximalDomains_succ {X : Finset (ι → ZMod (towerSize L N k))} {n : ℕ}
    {y : ι → ZMod (towerSize L N k)} :
    y ∈ maximalDomains L N M ϱ X (n + 1) ↔ ∀ y' : ι → ZMod (towerSize L N k),
      (∀ μ, (y' μ).val / (M * L ^ (n + 1)) = (y μ).val / (M * L ^ (n + 1))) →
        ∀ z ∉ maximalDomains L N M ϱ X n, ϱ * L ^ n < (𝕋 (towerSize L N k)).dist z y' := by
  simp [maximalDomains]

/-- **The maximal domain sequence is a domain sequence**, if `X` is a union of cubes of side `M`,
`ϱ ≥ 0`, and the cubes are nested (`M L^n` divides `M L^{n+1}`, automatic). -/
theorem isDomainSequence_maximalDomains (hϱ : 0 ≤ ϱ) {X : Finset (ι → ZMod (towerSize L N k))}
    (hX : ∀ x y : ι → ZMod (towerSize L N k),
      (∀ μ, (x μ).val / (M * L ^ 0) = (y μ).val / (M * L ^ 0)) → x ∈ X → y ∈ X) :
    IsDomainSequence L N k M ϱ (maximalDomains L N M ϱ X) where
  antitone j _ y hy := by
    by_contra hny
    have := (mem_maximalDomains_succ.1 hy) y (fun _ ↦ rfl) y hny
    rw [SimpleGraph.dist_self] at this
    have : (0 : ℝ) ≤ ϱ * L ^ j := by positivity
    push_cast at *
    linarith
  cubes j _ x y hxy hx := by
    rcases j with _ | j
    · exact hX x y hxy hx
    · rw [mem_maximalDomains_succ] at hx ⊢
      intro y' hy'
      exact hx y' fun μ ↦ (hy' μ).trans (hxy μ).symm
  separated j _ x hx y hy := (mem_maximalDomains_succ.1 hy) y (fun _ ↦ rfl) x hx

/-- **Maximality**: every domain sequence starting inside `X` lies inside the maximal one. -/
theorem le_maximalDomains {X : Finset (ι → ZMod (towerSize L N k))}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))} (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hX : Ω 0 ⊆ X) : ∀ n, n ≤ k → Ω n ⊆ maximalDomains L N M ϱ X n := by
  intro n
  induction n with
  | zero => exact fun _ ↦ hX
  | succ n ih =>
    intro hn y hy
    rw [mem_maximalDomains_succ]
    intro y' hy' z hz
    have hy'Ω : y' ∈ Ω (n + 1) := hΩ.cubes (n + 1) hn y y' (fun μ ↦ (hy' μ).symm) hy
    exact hΩ.separated n (by omega) z (fun hzΩ ↦ hz (ih (by omega) hzΩ)) y' hy'Ω

end Maximal

end LatticeGauge
