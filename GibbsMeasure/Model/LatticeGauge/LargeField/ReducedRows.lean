/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainStep
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepInterface
public import GibbsMeasure.Model.LatticeGauge.TowerAxialSlice
public import GibbsMeasure.Model.LatticeGauge.AxialEstimateTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanDomains

/-!
# Reduced rows, nodes, residual gauges and tested plaquettes of a region sequence

`YM3/YM3_main.tex` @5d883a6 (YM3), L30144–30190 (the canonical holomorphic background) and
L1990–2066 (the determining set, nodes and the residual gauge group), on the existing tower
(`towerSize`; carrier level `i` is YM3's level `K - i`) and the existing retained bonds
(`retainedBonds`, CMP 99 (1.12)–(1.13): an end point in `Ω_j`, none in `Ω_{j+1}`):

* `LatticeGauge.LargeField.reducedRows L N K Ω i`: YM3's `Γ_j^♭` (L30168–30170), `j = K - i`: the
  retained bonds of level `i` both of whose end points lie in `Ω₀` (the level-`i` sites whose
  block meets `Ω₀`, `(Ω 0).image (towerIndex L N K i)`; at the finest level `i = K` this is
  `Ω₀` itself, `towerIndex_self`). This removes the inward bare rows; the reduced determining
  set `𝐁^♭` is the family `reducedRows L N K Ω` (rs113 §9 Lane B export, at the shared header's
  `RowFamily`);
* `LatticeGauge.LargeField.rowNodes L N K R`: the nodes of a row family `R` (YM3 L1999–2000,
  "an endpoint of one of the bonds in `𝐁`"), the end points of its rows as sites of the finest
  torus (the iterated block centres, `levelEmbedN`);
* `LatticeGauge.LargeField.residualGaugeGroup L N K G Ω R`: YM3's `𝒢^res(𝐁)` (L2064–2066,
  L30188–30189): the gauges `u : Ω₀ → G` with `u = 1` at every node, read as the gauges of the
  finest torus equal to `1` off `Ω₀` and at every node (`Subgroup.pi`);
* `LatticeGauge.LargeField.IsTestedPlaquette L N K Ω R i p` (YM3 L30176–30179): the level-`i`
  plaquette `p` has a bond in `R i`, and every bond of `p` outside `R i` has both end points in
  `Ω_{j-1} ∖ Ω_j` (`j = K - i ≥ 1`; none at `j = 0`, `Ω_{-1} = Ω₀`);
* `LatticeGauge.LargeField.testedField L N K R V A i` (YM3 L30179–30180): the level-`i` field of
  a row datum `V` read by the tested holonomies: `V_i` on the rows of level `i`, and elsewhere the
  one-step average `A i` of the level-`i + 1` datum extended by `1` (`Function.extend`); the
  holonomy of a tested plaquette is `plaquetteHolonomy (Pi.single · 1) (testedField …) p`;
* `LatticeGauge.LargeField.IsFreeNodeAxial L N K o Ω R A U₀ U`: YM3's free-node tower axial gauge
  `Ax°(𝐁, U₀)` (Definition I-3-95) on the existing tower: the conditions of the relative tower
  axial gauge `IsTowerRelativeAxial` only in the pillars of the `Λ_j` and only at the non-nodes
  (`IsTowerRelativeAxial.isFreeNodeAxial`, YM3 L2470–2471);
* `LatticeGauge.LargeField.reducedCriticalSet L N K Ω A V` (YM3 L30182–30185, rs113 §3): the
  critical configurations over the reduced datum `V` (`IsCriticalConfiguration`, matrix
  coordinates, the action on `Ω₀`, every curve of the fibre);
* `LatticeGauge.LargeField.freeAxialGaugeLevel L N K o Ω R F₀ F`: the free-node ascent recursion
  (I-3-98) for two families of level fields with values in a group, level by level from the
  coarsest; at `F₀ = 1` it is the ascent product `𝒯_F` of (I-3-99), and
  `freeAxialGaugeLevel_eq_inv_mul` is (I-3-99), `u = 𝒯_{F₀}⁻¹ 𝒯_F`, and
  `norm_freeAxialGaugeLevel_one_le` bounds `𝒯_F^{±1}` by the product of the comb transports of the
  levels (the geometric sum of I-93-66 once those are bounded);
* `LatticeGauge.LargeField.freeAxialGauge L N K o Ω R A U₀ U`: the gauge `u` of (I-3-98), the
  recursion at the averages `M^n U₀`, `M^n U`; trivial at `U = U₀` (`freeAxialGauge_self`).

Witnesses: `reducedRows_subset_retainedBonds`; for the domains equal to the torus the reduced rows
are the retained ones (`reducedRows_univ`) and every plaquette of the coarsest level is tested
(`isTestedPlaquette_univ`); `one_mem_residualGaugeGroup`; `testedField_of_mem` (on a row the
tested field is the datum); `isFreeNodeAxial_self`; the flat field is critical over its own
datum (`one_mem_reducedCriticalSet`).

NOT here (owed): that `U^u ∈ Ax°(𝐁, U₀)` and the uniqueness of the representative in each residual
orbit (Proposition I-3-96, under (I-3-97)); `u ∈ 𝒢^res` for a domain sequence (lgt Divergences
YM3-REDUCED-ROWS).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ}

section Rows

variable [NeZero L] [NeZero N]

variable (L N K) in
/-- **The reduced rows** `Γ_j^♭` of a region sequence (YM3 L30168–30170, `j = K - i`): the
level-`i` bonds with both end points in `Ω₀`, at least one in `Ω_j` and neither in `Ω_{j+1}`,
i.e. the retained bonds (`retainedBonds`) both of whose end points are level-`i` sites whose
block meets `Ω₀`. -/
noncomputable def reducedRows (Ω : ℕ → Finset (BareSite ι L N K)) : RowFamily ι L N K :=
  fun i ↦ (retainedBonds L N K Ω i).filter fun b ↦
    b.site ∈ (Ω 0).image (towerIndex L N K i) ∧
      b.site + Pi.single b.dir 1 ∈ (Ω 0).image (towerIndex L N K i)

theorem mem_reducedRows {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {i : Fin (K + 1)}
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} :
    b ∈ reducedRows L N K Ω i ↔ b ∈ retainedBonds L N K Ω i ∧
      b.site ∈ (Ω 0).image (towerIndex L N K i) ∧
        b.site + Pi.single b.dir 1 ∈ (Ω 0).image (towerIndex L N K i) := by
  simp only [reducedRows, Finset.mem_filter]

/-- The reduced rows are retained bonds. -/
theorem reducedRows_subset_retainedBonds (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (i : Fin (K + 1)) : reducedRows L N K Ω i ⊆ retainedBonds L N K Ω i :=
  Finset.filter_subset _ _

/-- **For the domains equal to the torus the reduced rows are the retained ones** (every site
lies in `Ω₀`; the flat retention, `retainedBonds_univ`). -/
theorem reducedRows_univ :
    reducedRows L N K (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) =
      retainedBonds L N K (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) := by
  funext i
  refine Finset.filter_true_of_mem fun b _ ↦ ⟨?_, ?_⟩
  · exact Finset.mem_image.2 ⟨levelEmbedN L N K i b.site, Finset.mem_univ _,
      towerIndex_levelEmbedN (Nat.le_of_lt_succ i.2) _⟩
  · exact Finset.mem_image.2 ⟨levelEmbedN L N K i (b.site + Pi.single b.dir 1),
      Finset.mem_univ _, towerIndex_levelEmbedN (Nat.le_of_lt_succ i.2) _⟩

end Rows

section Nodes

variable (L N K) in
/-- **The nodes of a row family** (YM3 L1999–2000: "A node is an endpoint of one of the bonds in
`𝐁`"): the end points of the rows of every level, as sites of the finest torus (the iterated
block centres `levelEmbedN`; YM3's levels are nested point sets). -/
def rowNodes (R : (i : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N i)) ι)) :
    Set (ι → ZMod (towerSize L N K)) :=
  {x | ∃ (i : Fin (K + 1)), ∃ b ∈ R i,
    x = levelEmbedN L N K i b.site ∨ x = levelEmbedN L N K i (b.site + Pi.single b.dir 1)}

variable (L N K) in
/-- **The residual gauge group** `𝒢^res(𝐁)` of a row family `R` on the region `Ω₀` (YM3
L2064–2066, L30188–30189): the gauge transformations `u : Ω₀ → G` with `u = 1` at every node,
read as the gauge transformations of the finest torus equal to `1` off `Ω₀` and at every node of
`R` (`rowNodes`). -/
def residualGaugeGroup (G : Type*) [Group G] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (R : (i : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N i)) ι)) :
    Subgroup ((ι → ZMod (towerSize L N K)) → G) :=
  Subgroup.pi ((↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))ᶜ ∪ rowNodes L N K R) fun _ ↦ ⊥

omit [Fintype ι] in
theorem mem_residualGaugeGroup {G : Type*} [Group G] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {R : (i : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N i)) ι)}
    {u : (ι → ZMod (towerSize L N K)) → G} :
    u ∈ residualGaugeGroup L N K G Ω R ↔
      (∀ x, x ∉ Ω 0 → u x = 1) ∧ ∀ x ∈ rowNodes L N K R, u x = 1 := by
  simp only [residualGaugeGroup, Subgroup.mem_pi, Set.mem_union, Set.mem_compl_iff,
    Finset.mem_coe, Subgroup.mem_bot]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun h x hx ↦ hx.elim (h.1 x) (h.2 x)⟩

omit [Fintype ι] in
/-- Witness: the trivial gauge is residual. -/
theorem one_mem_residualGaugeGroup (G : Type*) [Group G]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (R : (i : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N i)) ι)) :
    (1 : (ι → ZMod (towerSize L N K)) → G) ∈ residualGaugeGroup L N K G Ω R :=
  Subgroup.one_mem _

end Nodes

section Tested

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (L N K) in
/-- **The tested plaquettes** of a row family `R` of a region sequence `Ω` (YM3 L30176–30179) at
level `i` (YM3's level `j = K - i`): `p` has a bond in `R i`, and every bond of `p` outside `R i`
has both end points in `Ω_{j-1} ∖ Ω_j` (level-`i` sites whose block meets `Ω_{j-1}` and not
`Ω_j`; `j ≥ 1`, i.e. `i < K`: at `j = 0`, `Ω_{-1} = Ω₀` and no such bond is allowed). -/
def IsTestedPlaquette (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (R : (i : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N i)) ι))
    (i : Fin (K + 1)) (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι) : Prop :=
  (∃ b ∈ p.links (Pi.single · 1), b ∈ R i) ∧
    ∀ b ∈ p.links (Pi.single · 1), b ∉ R i →
      (i : ℕ) < K ∧
      (b.site ∈ (Ω (K - i - 1)).image (towerIndex L N K i) ∧
        b.site ∉ (Ω (K - i)).image (towerIndex L N K i)) ∧
      (b.site + Pi.single b.dir 1 ∈ (Ω (K - i - 1)).image (towerIndex L N K i) ∧
        b.site + Pi.single b.dir 1 ∉ (Ω (K - i)).image (towerIndex L N K i))

/-- **Witness of the tested plaquettes**: for the domains equal to the torus every plaquette of
the coarsest level `0` (YM3's level `K`, whose rows are all its bonds) is tested. -/
theorem isTestedPlaquette_univ [NeZero L] [NeZero N]
    (p : LatticePlaquette (ι → ZMod (towerSize L N ((0 : Fin (K + 1)) : ℕ))) ι) :
    IsTestedPlaquette L N K (fun _ ↦ univ) (reducedRows L N K fun _ ↦ univ) 0 p := by
  have hR : ∀ b, b ∈ reducedRows L N K (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))
      (0 : Fin (K + 1)) := by
    intro b
    rw [reducedRows_univ, retainedBonds_univ]
    simp only [Fin.val_zero, ↓reduceIte]
    exact Finset.mem_univ b
  exact ⟨⟨_, LatticePlaquette.mem_links.2 (Or.inl rfl), hR _⟩, fun b _ hb ↦ absurd (hR b) hb⟩

variable (L N K) in
/-- **The field of the tested holonomies** at level `i` (YM3 L30179–30180: "Its holonomy uses
`V_j` on retained bonds and `𝓜(V_{j-1})` elsewhere"): the datum `V i` on the rows `R i`, and off
them the one-step average `A i` (YM3's `𝓜`, by default the double-contour average) of the
level-`i + 1` datum extended by `1` (`Function.extend`); `1` at the finest level `i = K` off the
rows (never read by a tested plaquette). -/
noncomputable def testedField
    (R : (i : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N i)) ι))
    (V : (i : Fin (K + 1)) → ↥(R i) → Matrix.specialUnitaryGroup n ℂ)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (i : Fin (K + 1)) : LevelField ι n L N i :=
  fun b ↦ if h : b ∈ R i then V i ⟨b, h⟩ else
    if hi : (i : ℕ) + 1 < K + 1 then
      A i (Function.extend (Subtype.val : ↥(R ⟨i + 1, hi⟩) → _) (V ⟨i + 1, hi⟩) 1) b
    else 1

/-- **On a row the tested field is the datum.** -/
theorem testedField_of_mem
    {R : (i : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N i)) ι)}
    (V : (i : Fin (K + 1)) → ↥(R i) → Matrix.specialUnitaryGroup n ℂ)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) {i : Fin (K + 1)}
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} (h : b ∈ R i) :
    testedField L N K R V A i b = V i ⟨b, h⟩ := by
  simp only [testedField, h, ↓reduceDIte]

end Tested

section Axial

variable {n : Type*} [Fintype n] [DecidableEq n] [NeZero L] [NeZero N]

variable (L N K) in
/-- **The free-node tower axial gauge** `Ax°(𝐁, U₀)` (YM3 (I-3-93), Definition I-3-95,
L2405–2419 and L2459–2472) of a row family `R` of a region sequence `Ω`, for the comb order `o`
and the one-step averaging maps `A`: at every level `i + 1 ≤ K` (YM3's level `n = K - i - 1`),
for every site `x` of level `i + 1` whose block centre `z` (level `i`, YM3's `T^{(n+1)}`) lies in
the pillar `B^{j-n-1}(x_j)` of a site `x_j ∈ Λ_j` (`levelSites`), `n < j ≤ K`, and which is not
a node of `R` (`rowNodes`), the averages of `U` and of `U₀` have the same transport along the comb
`Γ_{z,x}` (the axial word of `o` of the offset of `x` in its block). The full gauge
`IsTowerRelativeAxial` imposes these conditions at every site and every node
(`IsTowerRelativeAxial.isFreeNodeAxial`). -/
def IsFreeNodeAxial (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K)) (R : RowFamily ι L N K)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (U₀ U : LevelField ι n L N K) : Prop :=
  ∀ i, i < K → ∀ x : ι → ZMod (L * towerSize L N i),
    (∃ j, K - i ≤ j ∧ j ≤ K ∧ towerIndex L N K (K - j)
      (levelEmbedN L N K i (torusBlockIndex L (towerSize L N i) x)) ∈ levelSites L N K Ω (K - j)) →
    levelEmbedN L N K (i + 1) x ∉ rowNodes L N K R →
    pathHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N (i + 1) U b A)
        (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
        (axialWord o (torusBlockOffset L (towerSize L N i) x)) =
      pathHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N (i + 1) U₀ b A)
        (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
        (axialWord o (torusBlockOffset L (towerSize L N i) x))

omit [NeZero L] [NeZero N] in
/-- Witness: every field is in the free-node axial gauge relative to itself. -/
theorem isFreeNodeAxial_self (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (R : RowFamily ι L N K) (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (U : LevelField ι n L N K) : IsFreeNodeAxial L N K o Ω R A U U :=
  fun _ _ _ _ _ ↦ rfl

omit [NeZero L] [NeZero N] in
/-- **The full tower axial gauge is a free-node gauge** (YM3 L2470–2471:
`Ax(𝐁, U₀) ⊂ Ax°(𝐁, U₀)`), at the default double-contour average of `IsTowerRelativeAxial`. -/
theorem _root_.LatticeGauge.IsTowerRelativeAxial.isFreeNodeAxial {o : List ι}
    {U₀ U : LevelField ι n L N K} (h : IsTowerRelativeAxial L N o U₀ U)
    (Ω : ℕ → Finset (BareSite ι L N K)) (R : RowFamily ι L N K) :
    IsFreeNodeAxial L N K o Ω R (fun j (U : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) U₀ U :=
  fun i hi x _ _ ↦ h i hi x

variable (L N K) in
open Classical in
/-- **The free-node ascent recursion on the levels** (YM3 (I-3-98) and (I-3-99), Proposition
I-3-96, L2497–2507, L2580–2592), for two families `F₀, F` of fields of the levels, values in a
group `G`, level by level from the coarsest: `1` on level `0`; on level `i + 1`, a block centre
keeps the value of its site of level `i` (YM3's levels are nested point sets); any other site `w`
(YM3's level `n = K - i - 1`) in the pillar of a site of `Λ_j`, `n < j ≤ K`, which is not a node
of `R`, gets `F₀(Γ_{z,w})⁻¹ u(z) F(Γ_{z,w})` with `z` the centre of its block and `Γ_{z,w}` the comb
(`axialWord o` of the offset), the transports of the level-`i + 1` fields `F₀ (i + 1)`,
`F (i + 1)`; every other site gets `1`. At the averages `M^n U₀`, `M^n U` this is the gauge `u` of
(I-3-98) (`freeAxialGauge`); at `F₀ = 1` it is the ascent product `𝒯_F` of (I-3-99), the product
of the contour variables `τ_s = F(Γ_{y_{s+1}, y_s})` along the free ascent from the endpoint down
(`freeAxialGaugeLevel_eq_inv_mul`: `u = 𝒯_{F₀}⁻¹ 𝒯_F`). -/
noncomputable def freeAxialGaugeLevel {G : Type*} [Group G] (o : List ι)
    (Ω : ℕ → Finset (BareSite ι L N K)) (R : RowFamily ι L N K)
    (F₀ F : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G) :
    (i : ℕ) → (ι → ZMod (towerSize L N i)) → G
  | 0 => fun _ ↦ 1
  | i + 1 => fun w ↦
    if w = torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) w) then
      freeAxialGaugeLevel o Ω R F₀ F i (torusBlockIndex L (towerSize L N i) w)
    else if (∃ j, K - i ≤ j ∧ j ≤ K ∧ towerIndex L N K (K - j)
        (levelEmbedN L N K i (torusBlockIndex L (towerSize L N i) w)) ∈
          levelSites L N K Ω (K - j)) ∧ levelEmbedN L N K (i + 1) w ∉ rowNodes L N K R then
      (pathHolonomy (Pi.single · 1) (F₀ (i + 1))
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) w))
          (axialWord o (torusBlockOffset L (towerSize L N i) w)))⁻¹ *
        freeAxialGaugeLevel o Ω R F₀ F i (torusBlockIndex L (towerSize L N i) w) *
        pathHolonomy (Pi.single · 1) (F (i + 1))
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) w))
          (axialWord o (torusBlockOffset L (towerSize L N i) w))
    else 1

variable (L N K) in
/-- **The free-node axial gauge** `u` of a configuration `U` relative to `U₀` (YM3 (I-3-98)): the
ascent recursion `freeAxialGaugeLevel` at the averages `M^n U₀`, `M^n U` (`finestAverage` by the
one-step maps `A`), on the finest level. Its representative property `U^u ∈ Ax°(𝐁, U₀)` and its
uniqueness in the residual orbit (Proposition I-3-96, under (I-3-97)) are owed (Divergences
YM3-REDUCED-ROWS). -/
noncomputable def freeAxialGauge (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (R : RowFamily ι L N K) (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (U₀ U : LevelField ι n L N K) : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ :=
  freeAxialGaugeLevel L N K o Ω R (fun i b ↦ finestAverage L N i U₀ b A)
    (fun i b ↦ finestAverage L N i U b A) K

omit [NeZero L] [NeZero N] in
/-- **Witness: the ascent recursion of a family relative to itself is trivial** on every level. -/
theorem freeAxialGaugeLevel_self {G : Type*} [Group G] (o : List ι)
    (Ω : ℕ → Finset (BareSite ι L N K)) (R : RowFamily ι L N K)
    (F : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G) (i : ℕ) :
    freeAxialGaugeLevel L N K o Ω R F F i = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext w
    simp only [freeAxialGaugeLevel, ih, Pi.one_apply, mul_one, inv_mul_cancel, ite_self]

omit [NeZero L] [NeZero N] in
theorem freeAxialGauge_self (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (R : RowFamily ι L N K) (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (U : LevelField ι n L N K) : freeAxialGauge L N K o Ω R A U U = 1 :=
  freeAxialGaugeLevel_self o Ω R _ K

omit [NeZero L] [NeZero N] in
/-- **(I-3-99): the gauge is the quotient of the ascent products** (YM3 L2580–2592: "successive
substitution gives `v(x) = 𝒯_{U₀}(x)⁻¹ v(y_f) 𝒯_U(x)` […] For the normalized gauge of I-3-96,
`u(y_f) = 1`, and hence `u(x) = 𝒯_{U₀}(x)⁻¹ 𝒯_U(x)`"): the ascent recursion of `(F₀, F)` is
`𝒯_{F₀}⁻¹ 𝒯_F`, `𝒯_F = freeAxialGaugeLevel 1 F` the ascent product of (I-3-99). -/
theorem freeAxialGaugeLevel_eq_inv_mul {G : Type*} [Group G] (o : List ι)
    (Ω : ℕ → Finset (BareSite ι L N K)) (R : RowFamily ι L N K)
    (F₀ F : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G) (i : ℕ)
    (w : ι → ZMod (towerSize L N i)) :
    freeAxialGaugeLevel L N K o Ω R F₀ F i w =
      (freeAxialGaugeLevel L N K o Ω R 1 F₀ i w)⁻¹ * freeAxialGaugeLevel L N K o Ω R 1 F i w := by
  induction i with
  | zero => simp [freeAxialGaugeLevel]
  | succ i ih =>
    simp only [freeAxialGaugeLevel, ih, Pi.one_apply]
    split_ifs <;> group

omit [NeZero L] [NeZero N] in
/-- **The ascent product is bounded by its contour factors** (YM3 L39787–39792: "At level `i < q`
the logarithm of its contour factor is bounded by `C(L) L^{i+1-q} h_y` […] Summing"; the product
`𝒯_F(x) = τ_{f-1} ⋯ τ_0` of (I-3-99)): if on every level `j + 1` the transport of `F (j + 1)` along
the comb from the block centre of every site, and its inverse, have norm at most `e^{c_j}`
(`c_j ≥ 0`), then `𝒯_F = freeAxialGaugeLevel 1 F` and its inverse have norm at most
`e^{∑_{j<i} c_j}` on level `i`. -/
theorem norm_freeAxialGaugeLevel_one_le {A : Type*} [NormedRing A] [NormOneClass A]
    (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K)) (R : RowFamily ι L N K)
    (F : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → Aˣ) (c : ℕ → ℝ)
    (hc : ∀ j, 0 ≤ c j)
    (hF : ∀ j (w : ι → ZMod (towerSize L N (j + 1))),
      ‖((pathHolonomy (Pi.single · 1) (F (j + 1))
          (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w))
          (axialWord o (torusBlockOffset L (towerSize L N j) w)) : Aˣ) : A)‖ ≤ Real.exp (c j) ∧
        ‖(((pathHolonomy (Pi.single · 1) (F (j + 1))
          (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w))
          (axialWord o (torusBlockOffset L (towerSize L N j) w)))⁻¹ : Aˣ) : A)‖ ≤
          Real.exp (c j)) :
    ∀ (i : ℕ) (w : ι → ZMod (towerSize L N i)),
      ‖((freeAxialGaugeLevel L N K o Ω R 1 F i w : Aˣ) : A)‖ ≤
          Real.exp (∑ j ∈ range i, c j) ∧
        ‖(((freeAxialGaugeLevel L N K o Ω R 1 F i w)⁻¹ : Aˣ) : A)‖ ≤
          Real.exp (∑ j ∈ range i, c j)
  | 0, w => by simp [freeAxialGaugeLevel]
  | i + 1, w => by
    have hmono : Real.exp (∑ j ∈ range i, c j) ≤ Real.exp (∑ j ∈ range (i + 1), c j) :=
      Real.exp_le_exp.2 (by rw [sum_range_succ]; linarith [hc i])
    have hsplit : Real.exp (∑ j ∈ range (i + 1), c j) =
        Real.exp (∑ j ∈ range i, c j) * Real.exp (c i) := by
      rw [sum_range_succ, Real.exp_add]
    obtain ⟨h1, h2⟩ := norm_freeAxialGaugeLevel_one_le o Ω R F c hc hF i
      (torusBlockIndex L (towerSize L N i) w)
    obtain ⟨h3, h4⟩ := hF i w
    have h1Γ : pathHolonomy (Pi.single · 1)
        ((1 : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → Aˣ) (i + 1))
        (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) w))
        (axialWord o (torusBlockOffset L (towerSize L N i) w)) = 1 :=
      pathHolonomy_one _ _ _
    simp only [freeAxialGaugeLevel, h1Γ, inv_one, one_mul]
    split_ifs
    · exact ⟨h1.trans hmono, h2.trans hmono⟩
    · rw [hsplit, mul_inv_rev, Units.val_mul, Units.val_mul]
      exact ⟨(norm_mul_le _ _).trans (mul_le_mul h1 h3 (norm_nonneg _) (Real.exp_pos _).le),
        (norm_mul_le _ _).trans ((mul_le_mul h4 h2 (norm_nonneg _) (Real.exp_pos _).le).trans
          (le_of_eq (mul_comm _ _)))⟩
    · simp only [inv_one, Units.val_one, norm_one]
      exact ⟨Real.one_le_exp (sum_nonneg fun j _ ↦ hc j),
        Real.one_le_exp (sum_nonneg fun j _ ↦ hc j)⟩

end Axial

section Critical

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] [NeZero L] [NeZero N]

variable (L N K) in
/-- **The critical configurations over a reduced datum** (YM3 L30182–30185: `U ∈ M_{𝐁^♭}⁻¹(V)`
and `d/dt|₀ A_{Ω₀}(U_t) = 0` for every differentiable curve `U_t` in the fibre through `U`):
`IsCriticalConfiguration` in the matrix coordinates of the links, for the action on `Ω₀`
(`domainWilsonAction`), the reduced datum map `U ↦ (M^{K-i} U)|_{Γ^♭}` (the averages
`finestAverage` by the one-step maps `A` on the reduced rows) and the class `Set.univ` (every
curve of the fibre; YM3 intersects with `𝔘'_k(r)` separately, rs113 §3). -/
def reducedCriticalSet (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ) :
    Set (LevelField ι n L N K) :=
  {U | IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
    (domainWilsonAction (↑(Ω 0) : Set (BareSite ι L N K)))
    (fun (W : LevelField ι n L N K) (i : Fin (K + 1)) (b : ↥(reducedRows L N K Ω i)) ↦
      finestAverage L N i W b.1 A) Set.univ V U}

/-- **Witness of the reduced critical set**: the flat field is critical over its own reduced
datum (it minimises the nonnegative action, which vanishes there, and the action is a
differentiable function of the link matrices, `exists_differentiable_domainWilsonAction`). -/
theorem one_mem_reducedCriticalSet [Nonempty n] (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) :
    (1 : LevelField ι n L N K) ∈ reducedCriticalSet L N K Ω A
      (fun i b ↦ finestAverage L N i (1 : LevelField ι n L N K) b.1 A) := by
  obtain ⟨S, hS, hSU⟩ := exists_differentiable_domainWilsonAction (L := L) (N := N) (n := n)
    (m := K) (↑(Ω 0) : Set (BareSite ι L N K))
  simp only [reducedCriticalSet, Set.mem_ofPred_eq]
  refine IsMinimalConfiguration.isCriticalConfiguration (S' := S) (fun U ↦ hSU U) (hS _)
    ⟨Set.mem_univ _, rfl, fun U' _ _ ↦ ?_⟩
  rw [domainWilsonAction_one]
  exact domainWilsonAction_nonneg _ _

end Critical

end LatticeGauge.LargeField
