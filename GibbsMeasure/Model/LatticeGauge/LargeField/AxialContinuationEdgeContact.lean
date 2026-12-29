/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialContinuationOfEdge
public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanDomains
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCutoff

/-!
# An edge contact empties the class at every depth: the tower condition by vacuity

Review RV114 finding F3 (coordinator ruling 34 item 3; INFERRED there, not compiled): the pinned
regular class `IsRegularDecomposition` reads CMP 109 (1.11), (1.14) on the plaquettes LYING ON the
domain (`PlaquettesNearOne`), while CMP 109 p. 250 reads "on X" as the plaquettes INTERSECTING it;
with the universal tower condition (iv) (`TowerCondition`), a pair with no axial continuation and
no real axial minimiser is in Bałaban's spaces by VACUITY. This file compiles the part of the
witness that does not depend on the family of cubes, at EVERY depth.

The local configuration (Example X of review RV111, at every depth): sites `z`,
`A = z + e_ν`, `B = z + e_μ`, `y = z + e_μ + e_ν` and a third direction `κ`; `A`, `B`, `A + e_κ`,
`B + e_κ` in `Ω₀` and in no `Ω_j`, `j ≥ 1`; `y`, `y + e_κ` in no `Ω_j`. A field with the value `w`
on the link `A → y` and `1` on the five links `A + e_κ → y + e_κ`, `A → A + e_κ`, `B → y`,
`B + e_κ → y + e_κ`, `B → B + e_κ` fixes those six links through its data (they are bonds of
`Λ_0`), and the free link `y → y + e_κ` closes the two plaquettes at `A` (directions `μ, κ`) and at
`B` (directions `ν, κ`), both meeting `Ω₀`, with holonomies `w g` and `g`.

* `toUnitaryLevelField_notMem_domainRegularSet_of_edge`: no field with these six values lies in
  `domainRegularSet … Ω K Ω₀` once `2 ε(0) ≤ ‖w - 1‖`, for every link observable;
* `not_isDomainAxialMinimiser_of_edge`, `not_isAxialContinuation_of_edge`: no axial minimiser for
  the data of such a field and no axial continuation through it (tube containing `0`), at every
  depth `K`, every sequence `Ω` and every class constant `ε₀` with `2 ε₀ ≤ ‖w - 1‖`;
* `notMem_maximalDomainsUpTo_of_add_single_notMem`: on the maximal subsequences of CMP 109 (iv)
  with separation `ϱ ≥ 1`, a site of `Ξ` next to a site outside `Ξ` is in no `Ω_j`, `j ≥ 1`;
* `towerCondition_of_edge`: for every set of sites `Ξ` containing `A`, `B`, `A + e_κ`, `B + e_κ`
  and not `y`, `y + e_κ`, at every level `j`, the tower condition (iv) holds BY VACUITY at
  `U = V` (both of its clauses: no continuation along the twist tube, no real axial minimiser of
  a field equal to `V` on the links meeting `Ξ`) at the class constant `εᵥ`, `2 εᵥ ≤ ‖w - 1‖`.

Not compiled here (owed for the full witness of F3): the pair at a wall-connected family of cubes
of `π_j` (RV114's five cubes) in `IsRegularDecomposition` (the plaquettes lying on the family
and the cube gauge per box), hence in `balabanSet`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **A site in no `Ω_j`, `1 ≤ j ≤ K`, has layer `0`.** -/
theorem layer_eq_zero_of_forall_notMem {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {x : ι → ZMod (towerSize L N K)} (hx : ∀ j, 1 ≤ j → j ≤ K → x ∉ Ω j) :
    Multiscale.layer K Ω x = 0 := by
  unfold Multiscale.layer
  exact Nat.findGreatest_eq_zero_iff.2 fun j hj hjK ↦ hx j hj hjK

/-- **A bond with an end point in `Ω₀` and both end points of layer `0` is a bond of `Λ_0`**
(a retained bond of the finest level). -/
theorem mem_retainedBonds_last_of_forall_notMem {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (h0 : l.site ∈ Ω 0 ∨ l.target (Pi.single · 1) ∈ Ω 0)
    (hs : ∀ j, 1 ≤ j → j ≤ K → l.site ∉ Ω j)
    (ht : ∀ j, 1 ≤ j → j ≤ K → l.target (Pi.single · 1) ∉ Ω j) :
    l ∈ retainedBonds L N K Ω (Fin.last K) := by
  have hsite : ∀ x : ι → ZMod (towerSize L N K), x ∈ Ω 0 →
      (∀ j, 1 ≤ j → j ≤ K → x ∉ Ω j) → x ∈ levelSites L N K Ω (Fin.last K) := fun x hx hxj ↦ by
    refine Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, ?_⟩, towerIndex_self x⟩
    rw [layer_eq_zero_of_forall_notMem hxj, Fin.val_last, Nat.sub_self]
  have hinner : ∀ x : ι → ZMod (towerSize L N K), (∀ j, 1 ≤ j → j ≤ K → x ∉ Ω j) →
      x ∉ levelInnerSites L N K Ω (Fin.last K) := fun x hxj hx ↦ by
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx
    have hyx' : y = x := (towerIndex_self y).symm.trans hyx
    subst hyx'
    have h := (Finset.mem_filter.1 hy).2
    rw [layer_eq_zero_of_forall_notMem hxj] at h
    omega
  refine mem_retainedBonds.2 ⟨?_, hinner _ hs, hinner _ ht⟩
  rcases h0 with h | h
  · exact Or.inl (hsite _ h hs)
  · exact Or.inr (hsite _ h ht)

/-- **Two fields with the same data agree on the bonds of `Λ_0`**, for any one-step maps `A`. -/
theorem apply_eq_of_mixedData_eq_of_mem_retainedBonds_last
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    {U V : LevelField ι n L N K}
    (h : (fun i b ↦ mixedData Ω U i b A) = fun i b ↦ mixedData Ω V i b A)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : l ∈ retainedBonds L N K Ω (Fin.last K)) : U l = V l := by
  have h1 := congrFun (congrFun h (Fin.last K)) ⟨l, hl⟩
  exact (finestAverage_self_apply_of_map U l A).symm.trans
    (h1.trans (finestAverage_self_apply_of_map V l A))

omit [NeZero L] [NeZero N] in
/-- **An edge contact empties the class** (Example X of review RV111 at every depth; the mechanism
of RV114 F3). At every depth `K`, for every sequence `Ω`, directions `μ ≠ ν` below `κ` and a site
`z`: if `A = z + e_ν`, `B = z + e_μ` are in `Ω₀`, the six sites `A`, `B`, `A + e_κ`, `B + e_κ`,
`y = z + e_μ + e_ν`, `y + e_κ` are in no `Ω_j`, `1 ≤ j ≤ K`, and the field `U` is `w` on the link
`A → y` and `1` on `A + e_κ → y + e_κ`, `A → A + e_κ`, `B → y`, `B + e_κ → y + e_κ`,
`B → B + e_κ`, then `U` is not in the class `domainRegularSet … Ω K Ω₀` for any link observable
`S` and thresholds with `2 ε(0) ≤ ‖w - 1‖`: the plaquettes at `A` (directions `μ, κ`) and at `B`
(directions `ν, κ`) meet `Ω₀`, have layer `0`, and holonomies `w g` and `g`,
`g = U(y → y + e_κ)`. -/
theorem toUnitaryLevelField_notMem_domainRegularSet_of_edge
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {μ ν κ : ι} (hμκ : μ < κ) (hνκ : ν < κ)
    {z : ι → ZMod (towerSize L N K)}
    (hA : z + Pi.single ν 1 ∈ Ω 0) (hB : z + Pi.single μ 1 ∈ Ω 0)
    (hlA : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single ν 1 ∉ Ω j)
    (hlB : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 ∉ Ω j)
    (hlAκ : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single ν 1 + Pi.single κ 1 ∉ Ω j)
    (hlBκ : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 + Pi.single κ 1 ∉ Ω j)
    (hly : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 + Pi.single ν 1 ∉ Ω j)
    (hlyκ : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 + Pi.single ν 1 + Pi.single κ 1 ∉ Ω j)
    {w : Matrix.specialUnitaryGroup n ℂ} {U : LevelField ι n L N K}
    (h1 : U ⟨z + Pi.single ν 1, μ⟩ = w) (h2 : U ⟨z + Pi.single ν 1 + Pi.single κ 1, μ⟩ = 1)
    (h3 : U ⟨z + Pi.single ν 1, κ⟩ = 1) (h4 : U ⟨z + Pi.single μ 1, ν⟩ = 1)
    (h5 : U ⟨z + Pi.single μ 1 + Pi.single κ 1, ν⟩ = 1) (h6 : U ⟨z + Pi.single μ 1, κ⟩ = 1)
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ} {ε εl : ℕ → ℝ}
    (hε : 2 * ε 0 ≤ ‖(w : Matrix n n ℂ) - 1‖) :
    toUnitaryLevelField U ∉ domainRegularSet (Pi.single · 1) S L ε εl Ω K
      (Ω 0 : Set (ι → ZMod (towerSize L N K))) := by
  intro hUm
  have hg : z + Pi.single ν 1 + Pi.single μ 1 = z + Pi.single μ 1 + Pi.single ν 1 :=
    add_right_comm _ _ _
  have hp1L : plaquetteLayer (Pi.single · 1) K Ω ⟨z + Pi.single ν 1, μ, κ, hμκ⟩ = 0 := by
    simp only [plaquetteLayer, hg, layer_eq_zero_of_forall_notMem hlA,
      layer_eq_zero_of_forall_notMem hly, layer_eq_zero_of_forall_notMem hlAκ,
      layer_eq_zero_of_forall_notMem hlyκ, max_self]
  have hp2L : plaquetteLayer (Pi.single · 1) K Ω ⟨z + Pi.single μ 1, ν, κ, hνκ⟩ = 0 := by
    simp only [plaquetteLayer, layer_eq_zero_of_forall_notMem hlB,
      layer_eq_zero_of_forall_notMem hly, layer_eq_zero_of_forall_notMem hlBκ,
      layer_eq_zero_of_forall_notMem hlyκ, max_self]
  have hsp : levelSpacing L 0 = 1 := by simp [levelSpacing]
  have hmap : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) q =
        Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U q) :=
    fun q ↦ by
      simp only [toUnitaryLevelField, plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
  have e1 := hUm.1 ⟨z + Pi.single ν 1, μ, κ, hμκ⟩ (Or.inl hA)
  have e2 := hUm.1 ⟨z + Pi.single μ 1, ν, κ, hνκ⟩ (Or.inl hB)
  rw [hp1L, hsp, one_pow, mul_one, hmap, Matrix.specialUnitaryGroup.coe_toUnitary] at e1
  rw [hp2L, hsp, one_pow, mul_one, hmap, Matrix.specialUnitaryGroup.coe_toUnitary] at e2
  simp only [plaquetteHolonomy, squareHolonomy] at e1 e2
  rw [h1, h2, h3, hg] at e1
  rw [h4, h5, h6] at e2
  simp only [inv_one, mul_one, one_mul] at e1 e2
  obtain ⟨g, hgd⟩ : ∃ g, U ⟨z + Pi.single μ 1 + Pi.single ν 1, κ⟩ = g := ⟨_, rfl⟩
  rw [hgd] at e1 e2
  have hn : ‖(w : Matrix n n ℂ) * ((g : Matrix n n ℂ) - 1)‖ = ‖(g : Matrix n n ℂ) - 1‖ := by
    have h := CStarRing.norm_coe_unitary_mul (Matrix.specialUnitaryGroup.toUnitary w)
      ((g : Matrix n n ℂ) - 1)
    rwa [Matrix.specialUnitaryGroup.coe_toUnitary] at h
  have key : (w : Matrix n n ℂ) - 1 =
      ((w * g : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1 -
        (w : Matrix n n ℂ) * ((g : Matrix n n ℂ) - 1) := by
    rw [Submonoid.coe_mul]
    noncomm_ring
  have htri := norm_sub_le (((w * g : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1)
    ((w : Matrix n n ℂ) * ((g : Matrix n n ℂ) - 1))
  rw [← key, hn] at htri
  linarith

/-- **The data of an edge-contact field empty the class**
(`toUnitaryLevelField_notMem_domainRegularSet_of_edge` read through the data): under the same
hypotheses on the sites, if `V` has the six values and `U` has the data of `V` (one-step maps
`A`), then `U` is not in the class: the six links are bonds of `Λ_0`, where the data are the
field. -/
theorem notMem_domainRegularSet_of_mixedData_eq_of_edge
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {μ ν κ : ι} (hμκ : μ < κ) (hνκ : ν < κ)
    {z : ι → ZMod (towerSize L N K)}
    (hA : z + Pi.single ν 1 ∈ Ω 0) (hB : z + Pi.single μ 1 ∈ Ω 0)
    (hAκ : z + Pi.single ν 1 + Pi.single κ 1 ∈ Ω 0)
    (hBκ : z + Pi.single μ 1 + Pi.single κ 1 ∈ Ω 0)
    (hlA : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single ν 1 ∉ Ω j)
    (hlB : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 ∉ Ω j)
    (hlAκ : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single ν 1 + Pi.single κ 1 ∉ Ω j)
    (hlBκ : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 + Pi.single κ 1 ∉ Ω j)
    (hly : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 + Pi.single ν 1 ∉ Ω j)
    (hlyκ : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 + Pi.single ν 1 + Pi.single κ 1 ∉ Ω j)
    {w : Matrix.specialUnitaryGroup n ℂ} {V : LevelField ι n L N K}
    (h1 : V ⟨z + Pi.single ν 1, μ⟩ = w) (h2 : V ⟨z + Pi.single ν 1 + Pi.single κ 1, μ⟩ = 1)
    (h3 : V ⟨z + Pi.single ν 1, κ⟩ = 1) (h4 : V ⟨z + Pi.single μ 1, ν⟩ = 1)
    (h5 : V ⟨z + Pi.single μ 1 + Pi.single κ 1, ν⟩ = 1) (h6 : V ⟨z + Pi.single μ 1, κ⟩ = 1)
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    {U : LevelField ι n L N K}
    (hU : (fun i b ↦ mixedData Ω U i b A) = fun i b ↦ mixedData Ω V i b A)
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ} {ε εl : ℕ → ℝ}
    (hε : 2 * ε 0 ≤ ‖(w : Matrix n n ℂ) - 1‖) :
    toUnitaryLevelField U ∉ domainRegularSet (Pi.single · 1) S L ε εl Ω K
      (Ω 0 : Set (ι → ZMod (towerSize L N K))) := by
  have hy1 : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single ν 1 + Pi.single μ 1 ∉ Ω j := by
    rw [add_right_comm]
    exact hly
  have hy2 : ∀ j, 1 ≤ j → j ≤ K →
      z + Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1 ∉ Ω j := by
    rw [show z + Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1 =
      z + Pi.single μ 1 + Pi.single ν 1 + Pi.single κ 1 by abel]
    exact hlyκ
  have hy3 : ∀ j, 1 ≤ j → j ≤ K →
      z + Pi.single μ 1 + Pi.single κ 1 + Pi.single ν 1 ∉ Ω j := by
    rw [add_right_comm]
    exact hlyκ
  have hUV := fun (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
    (hl : l ∈ retainedBonds L N K Ω (Fin.last K)) ↦
      apply_eq_of_mixedData_eq_of_mem_retainedBonds_last hU hl
  refine toUnitaryLevelField_notMem_domainRegularSet_of_edge hμκ hνκ hA hB hlA hlB hlAκ hlBκ
    hly hlyκ ((hUV _ ?_).trans h1) ((hUV _ ?_).trans h2) ((hUV _ ?_).trans h3)
    ((hUV _ ?_).trans h4) ((hUV _ ?_).trans h5) ((hUV _ ?_).trans h6) hε
  · exact mem_retainedBonds_last_of_forall_notMem (Or.inl hA) hlA hy1
  · exact mem_retainedBonds_last_of_forall_notMem (Or.inl hAκ) hlAκ hy2
  · exact mem_retainedBonds_last_of_forall_notMem (Or.inl hA) hlA hlAκ
  · exact mem_retainedBonds_last_of_forall_notMem (Or.inl hB) hlB hly
  · exact mem_retainedBonds_last_of_forall_notMem (Or.inl hBκ) hlBκ hy3
  · exact mem_retainedBonds_last_of_forall_notMem (Or.inl hB) hlB hlBκ

/-- **No axial minimiser for the data of an edge-contact field** (CMP 102b Theorem 1 in the axial
gauge, `IsDomainAxialMinimiser`, at the class constant `ε₀`): under the hypotheses of
`notMem_domainRegularSet_of_mixedData_eq_of_edge`, for every `ε₀` with `2 ε₀ ≤ ‖w - 1‖`, no field
is an axial minimiser on `Ω` for the data of `V`. -/
theorem not_isDomainAxialMinimiser_of_edge
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {μ ν κ : ι} (hμκ : μ < κ) (hνκ : ν < κ)
    {z : ι → ZMod (towerSize L N K)}
    (hA : z + Pi.single ν 1 ∈ Ω 0) (hB : z + Pi.single μ 1 ∈ Ω 0)
    (hAκ : z + Pi.single ν 1 + Pi.single κ 1 ∈ Ω 0)
    (hBκ : z + Pi.single μ 1 + Pi.single κ 1 ∈ Ω 0)
    (hlA : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single ν 1 ∉ Ω j)
    (hlB : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 ∉ Ω j)
    (hlAκ : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single ν 1 + Pi.single κ 1 ∉ Ω j)
    (hlBκ : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 + Pi.single κ 1 ∉ Ω j)
    (hly : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 + Pi.single ν 1 ∉ Ω j)
    (hlyκ : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 + Pi.single ν 1 + Pi.single κ 1 ∉ Ω j)
    {w : Matrix.specialUnitaryGroup n ℂ} {V : LevelField ι n L N K}
    (h1 : V ⟨z + Pi.single ν 1, μ⟩ = w) (h2 : V ⟨z + Pi.single ν 1 + Pi.single κ 1, μ⟩ = 1)
    (h3 : V ⟨z + Pi.single ν 1, κ⟩ = 1) (h4 : V ⟨z + Pi.single μ 1, ν⟩ = 1)
    (h5 : V ⟨z + Pi.single μ 1 + Pi.single κ 1, ν⟩ = 1) (h6 : V ⟨z + Pi.single μ 1, κ⟩ = 1)
    {ε₀ : ℝ} (hε : 2 * ε₀ ≤ ‖(w : Matrix n n ℂ) - 1‖) (W : LevelField ι n L N K) :
    ¬ IsDomainAxialMinimiser ε₀ Ω (mixedData Ω V) W := fun h ↦
  notMem_domainRegularSet_of_mixedData_eq_of_edge hμκ hνκ hA hB hAκ hBκ hlA hlB hlAκ hlBκ hly
    hlyκ h1 h2 h3 h4 h5 h6 h.1.2.1
    (S := plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) (ε := fun _ ↦ ε₀)
    (εl := fun _ ↦ ε₀) hε h.1.1

/-- **No axial continuation through an edge-contact field** (CMP 109 (iv); CMP 102b Theorem 1):
under the same hypotheses, for every class constant `ε₀` with `2 ε₀ ≤ ‖w - 1‖`, every spacing `ξ`,
every tube `T ∋ 0` and every `F`, `F` is not an axial continuation of `V` along `T` on `Ω` (at
`B = 0` it would give an axial minimiser for the data of `V`). -/
theorem not_isAxialContinuation_of_edge
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {μ ν κ : ι} (hμκ : μ < κ) (hνκ : ν < κ)
    {z : ι → ZMod (towerSize L N K)}
    (hA : z + Pi.single ν 1 ∈ Ω 0) (hB : z + Pi.single μ 1 ∈ Ω 0)
    (hAκ : z + Pi.single ν 1 + Pi.single κ 1 ∈ Ω 0)
    (hBκ : z + Pi.single μ 1 + Pi.single κ 1 ∈ Ω 0)
    (hlA : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single ν 1 ∉ Ω j)
    (hlB : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 ∉ Ω j)
    (hlAκ : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single ν 1 + Pi.single κ 1 ∉ Ω j)
    (hlBκ : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 + Pi.single κ 1 ∉ Ω j)
    (hly : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 + Pi.single ν 1 ∉ Ω j)
    (hlyκ : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 + Pi.single ν 1 + Pi.single κ 1 ∉ Ω j)
    {w : Matrix.specialUnitaryGroup n ℂ} {V : LevelField ι n L N K}
    (h1 : V ⟨z + Pi.single ν 1, μ⟩ = w) (h2 : V ⟨z + Pi.single ν 1 + Pi.single κ 1, μ⟩ = 1)
    (h3 : V ⟨z + Pi.single ν 1, κ⟩ = 1) (h4 : V ⟨z + Pi.single μ 1, ν⟩ = 1)
    (h5 : V ⟨z + Pi.single μ 1 + Pi.single κ 1, ν⟩ = 1) (h6 : V ⟨z + Pi.single μ 1, κ⟩ = 1)
    {ε₀ ξ : ℝ} (hε : 2 * ε₀ ≤ ‖(w : Matrix n n ℂ) - 1‖)
    {T : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n)} (h0 : 0 ∈ T)
    (F : (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) :
    ¬ IsAxialContinuation ε₀ ξ Ω (toUnitaryLevelField V) T F := fun h ↦ by
  obtain ⟨W, hW, -⟩ := h.2 0 h0 (fun _ ↦ zero_mem _) V fun l _ ↦ by
    simp [twistedField, toUnitaryLevelField]
  exact not_isDomainAxialMinimiser_of_edge hμκ hνκ hA hB hAκ hBκ hlA hlB hlAκ hlBκ hly hlyκ h1
    h2 h3 h4 h5 h6 hε W hW

section Maximal

variable {M₁ : ℕ} {ϱ : ℝ}

/-- **The maximal domains decrease** (for `ϱ ≥ 0`; the argument of
`isDomainSequence_maximalDomains`, without its cube hypothesis on `X`). -/
theorem maximalDomains_succ_subset (hϱ : 0 ≤ ϱ) (X : Finset (ι → ZMod (towerSize L N K)))
    (j : ℕ) : maximalDomains L N M₁ ϱ X (j + 1) ⊆ maximalDomains L N M₁ ϱ X j := by
  intro y hy
  by_contra hny
  have h := (mem_maximalDomains_succ.1 hy) y (fun _ ↦ rfl) y hny
  rw [SimpleGraph.dist_self] at h
  have : (0 : ℝ) ≤ ϱ * L ^ j := by positivity
  push_cast at h
  linarith

/-- **The maximal domains lie in the first one** (for `ϱ ≥ 0`). -/
theorem maximalDomains_subset_zero (hϱ : 0 ≤ ϱ) (X : Finset (ι → ZMod (towerSize L N K))) :
    ∀ j, maximalDomains L N M₁ ϱ X j ⊆ X
  | 0 => fun _ h ↦ h
  | j + 1 => (maximalDomains_succ_subset hϱ X j).trans (maximalDomains_subset_zero hϱ X j)

/-- **A site of `X` next to a site outside `X` is in no later maximal domain** (separation
`ϱ ≥ 1`: CMP 109 (iv) with CMP 99 (1.4); the neighbour is at graph distance `1`). -/
theorem notMem_maximalDomains_succ_of_add_single_notMem (hϱ : 1 ≤ ϱ)
    {X : Finset (ι → ZMod (towerSize L N K))} {x : ι → ZMod (towerSize L N K)} {d : ι}
    (hx : x + Pi.single d 1 ∉ X) (j : ℕ) : x ∉ maximalDomains L N M₁ ϱ X (j + 1) := by
  intro hm
  have h := (mem_maximalDomains_succ.1 hm) x (fun _ ↦ rfl) (x + Pi.single d 1)
    (fun h' ↦ hx (maximalDomains_subset_zero (by linarith) X j h'))
  refine absurd h (not_lt.2 (le_trans (Nat.cast_le_one.2 ?_) ?_))
  · rw [SimpleGraph.dist_comm]
    exact Multiscale.dist_add_single_le_one x d
  · exact one_le_mul_of_one_le_of_one_le hϱ (one_le_pow₀ (by exact_mod_cast NeZero.one_le))

/-- **On the maximal subsequences a site of `Ξ` next to a site outside `Ξ` is in no `Ω_j`,
`j ≥ 1`** (CMP 109 (iv), `maximalDomainsUpTo`, separation `ϱ ≥ 1`). -/
theorem notMem_maximalDomainsUpTo_of_add_single_notMem (hϱ : 1 ≤ ϱ)
    {Ξ : Set (ι → ZMod (towerSize L N K))} {x : ι → ZMod (towerSize L N K)} {d : ι}
    (hx : x + Pi.single d 1 ∉ Ξ) (m : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    x ∉ maximalDomainsUpTo L N K M₁ ϱ Ξ m j := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp only [maximalDomainsUpTo, truncatedDomains]
  split_ifs
  · exact notMem_maximalDomains_succ_of_add_single_notMem hϱ (by simpa using hx) j
  · exact Finset.notMem_empty x

/-- **A site outside `Ξ` is in no maximal domain of `Ξ`** (for `ϱ ≥ 0`). -/
theorem notMem_maximalDomainsUpTo_of_notMem (hϱ : 0 ≤ ϱ) {Ξ : Set (ι → ZMod (towerSize L N K))}
    {x : ι → ZMod (towerSize L N K)} (hx : x ∉ Ξ) (m j : ℕ) :
    x ∉ maximalDomainsUpTo L N K M₁ ϱ Ξ m j := by
  simp only [maximalDomainsUpTo, truncatedDomains]
  split_ifs
  · exact fun h ↦ hx (by simpa using maximalDomains_subset_zero hϱ _ j h)
  · exact Finset.notMem_empty x

/-- **A site of `Ξ` is in the first maximal domain of `Ξ`.** -/
theorem mem_maximalDomainsUpTo_zero {Ξ : Set (ι → ZMod (towerSize L N K))}
    {x : ι → ZMod (towerSize L N K)} (hx : x ∈ Ξ) (m : ℕ) :
    x ∈ maximalDomainsUpTo L N K M₁ ϱ Ξ m 0 := by
  rw [← Finset.mem_coe, coe_maximalDomainsUpTo_zero]
  exact hx

/-- **The tower condition (iv) holds BY VACUITY at an edge-contact field** (review RV114 F3, at
the carrier's objects, every depth; coordinator ruling 34 item 3). For every set of sites `Ξ`
containing `A = z + e_ν`, `B = z + e_μ`, `A + e_κ`, `B + e_κ` and not `y = z + e_μ + e_ν`,
`y + e_κ`, every separation `ϱ ≥ 1`, every field `V` with the value `w` on `A → y` and `1` on the
five links `A + e_κ → y + e_κ`, `A → A + e_κ`, `B → y`, `B + e_κ → y + e_κ`, `B → B + e_κ`, every
`α₁ > 0`, every class constant `εᵥ` with `2 εᵥ ≤ ‖w - 1‖`, every level `j`, interior `Y` and twist
`A′`: `TowerCondition` holds at `U = V`, because at every `1 ≤ m ≤ j`, on the maximal subsequence
`{Ω₀, …, Ω_m}` of `Ξ`, no `F` is an axial continuation through `V` along the twist tube
(`not_isAxialContinuation_of_edge`, `0` in the tube) and no field equal to `V` on the links meeting
`Ξ` has an axial minimiser (`not_isDomainAxialMinimiser_of_edge`). -/
theorem towerCondition_of_edge (hϱ : 1 ≤ ϱ) {Ξ : Set (ι → ZMod (towerSize L N K))}
    {μ ν κ : ι} (hμκ : μ < κ) (hνκ : ν < κ) {z : ι → ZMod (towerSize L N K)}
    (hA : z + Pi.single ν 1 ∈ Ξ) (hB : z + Pi.single μ 1 ∈ Ξ)
    (hAκ : z + Pi.single ν 1 + Pi.single κ 1 ∈ Ξ) (hBκ : z + Pi.single μ 1 + Pi.single κ 1 ∈ Ξ)
    (hy : z + Pi.single μ 1 + Pi.single ν 1 ∉ Ξ)
    (hyκ : z + Pi.single μ 1 + Pi.single ν 1 + Pi.single κ 1 ∉ Ξ)
    {w : Matrix.specialUnitaryGroup n ℂ} {V : LevelField ι n L N K}
    (h1 : V ⟨z + Pi.single ν 1, μ⟩ = w) (h2 : V ⟨z + Pi.single ν 1 + Pi.single κ 1, μ⟩ = 1)
    (h3 : V ⟨z + Pi.single ν 1, κ⟩ = 1) (h4 : V ⟨z + Pi.single μ 1, ν⟩ = 1)
    (h5 : V ⟨z + Pi.single μ 1 + Pi.single κ 1, ν⟩ = 1) (h6 : V ⟨z + Pi.single μ 1, κ⟩ = 1)
    {εᵥ α₀ α₁ ξ : ℝ} (hα₁ : 0 < α₁) (hε : 2 * εᵥ ≤ ‖(w : Matrix n n ℂ) - 1‖) (j : ℕ)
    (Y : Set (ι → ZMod (towerSize L N K)))
    (A' : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ) :
    TowerCondition εᵥ α₀ α₁ ϱ ξ M₁ j Ξ Y (toUnitaryLevelField V) A' := by
  have hy' : z + Pi.single ν 1 + Pi.single μ 1 ∉ Ξ := by
    rwa [add_right_comm]
  have hyκA : z + Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1 ∉ Ξ := by
    rwa [show z + Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1 =
      z + Pi.single μ 1 + Pi.single ν 1 + Pi.single κ 1 by abel]
  have hyκB : z + Pi.single μ 1 + Pi.single κ 1 + Pi.single ν 1 ∉ Ξ := by
    rwa [add_right_comm]
  have hV' : ∀ V' : LevelField ι n L N K, (∀ l, l.Meets (Pi.single · 1) Ξ →
      toUnitaryLevelField V' l = toUnitaryLevelField V l) →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, l.site ∈ Ξ → V' l = V l :=
    fun V' hV' l hl ↦ by
      have h := congrArg (fun u : unitary (Matrix n n ℂ) ↦ (u : Matrix n n ℂ)) (hV' l (Or.inl hl))
      simp only [toUnitaryLevelField, Matrix.specialUnitaryGroup.coe_toUnitary] at h
      exact Subtype.ext h
  intro m _ _
  have hlA : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single ν 1 ∉ maximalDomainsUpTo L N K M₁ ϱ Ξ m j :=
    fun _ hj _ ↦ notMem_maximalDomainsUpTo_of_add_single_notMem hϱ hy' m hj
  have hlB : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 ∉ maximalDomainsUpTo L N K M₁ ϱ Ξ m j :=
    fun _ hj _ ↦ notMem_maximalDomainsUpTo_of_add_single_notMem hϱ hy m hj
  have hlAκ : ∀ j, 1 ≤ j → j ≤ K →
      z + Pi.single ν 1 + Pi.single κ 1 ∉ maximalDomainsUpTo L N K M₁ ϱ Ξ m j :=
    fun _ hj _ ↦ notMem_maximalDomainsUpTo_of_add_single_notMem hϱ hyκA m hj
  have hlBκ : ∀ j, 1 ≤ j → j ≤ K →
      z + Pi.single μ 1 + Pi.single κ 1 ∉ maximalDomainsUpTo L N K M₁ ϱ Ξ m j :=
    fun _ hj _ ↦ notMem_maximalDomainsUpTo_of_add_single_notMem hϱ hyκB m hj
  have hly : ∀ j, 1 ≤ j → j ≤ K →
      z + Pi.single μ 1 + Pi.single ν 1 ∉ maximalDomainsUpTo L N K M₁ ϱ Ξ m j :=
    fun j _ _ ↦ notMem_maximalDomainsUpTo_of_notMem (by linarith) hy m j
  have hlyκ : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 + Pi.single ν 1 + Pi.single κ 1 ∉
      maximalDomainsUpTo L N K M₁ ϱ Ξ m j :=
    fun j _ _ ↦ notMem_maximalDomainsUpTo_of_notMem (by linarith) hyκ m j
  refine ⟨fun F hF ↦ absurd hF (not_isAxialContinuation_of_edge hμκ hνκ
    (mem_maximalDomainsUpTo_zero hA m) (mem_maximalDomainsUpTo_zero hB m)
    (mem_maximalDomainsUpTo_zero hAκ m) (mem_maximalDomainsUpTo_zero hBκ m) hlA hlB hlAκ hlBκ
    hly hlyκ h1 h2 h3 h4 h5 h6 hε (zero_mem_twistTube _ _ hα₁ Ξ) F),
    fun V' hV'U W hW ↦ absurd hW (not_isDomainAxialMinimiser_of_edge hμκ hνκ
    (mem_maximalDomainsUpTo_zero hA m) (mem_maximalDomainsUpTo_zero hB m)
    (mem_maximalDomainsUpTo_zero hAκ m) (mem_maximalDomainsUpTo_zero hBκ m) hlA hlB hlAκ hlBκ
    hly hlyκ ((hV' V' hV'U _ hA).trans h1) ((hV' V' hV'U _ hAκ).trans h2)
    ((hV' V' hV'U _ hA).trans h3) ((hV' V' hV'U _ hB).trans h4) ((hV' V' hV'U _ hBκ).trans h5)
    ((hV' V' hV'U _ hB).trans h6) hε W)⟩

/-- **Witness: the hypotheses of `towerCondition_of_edge` hold at every depth** (on every torus of
side at least `2`, for three directions `μ < ν < κ`, every `z` and every `w ∈ SU(n)`): the set `Ξ`
of the four sites `A = z + e_ν`, `B = z + e_μ`, `A + e_κ`, `B + e_κ` (nonempty, not the torus)
and the field `V` equal to `w` on the link `A → y` and `1` elsewhere satisfy them, so the tower
condition (iv) holds by vacuity at `V` at every level, every separation `ϱ ≥ 1`, every `α₁ > 0` and
every `εᵥ` with `2 εᵥ ≤ ‖w - 1‖`. This `Ξ` is not a union of cubes: the witness at a
wall-connected family of cubes of `π_j` with the pair in `IsRegularDecomposition` is owed. -/
theorem exists_towerCondition_of_edge {μ ν κ : ι} (hμν : μ < ν) (hνκ : ν < κ)
    (hT : 1 < towerSize L N K) (z : ι → ZMod (towerSize L N K))
    (w : Matrix.specialUnitaryGroup n ℂ) :
    ∃ (Ξ : Set (ι → ZMod (towerSize L N K))) (V : LevelField ι n L N K),
      Ξ.Nonempty ∧ (∃ x, x ∉ Ξ) ∧
      ∀ (M₁ : ℕ) (ϱ : ℝ), 1 ≤ ϱ → ∀ εᵥ α₀ α₁ ξ : ℝ, 0 < α₁ →
        2 * εᵥ ≤ ‖(w : Matrix n n ℂ) - 1‖ →
        ∀ (j : ℕ) (Y : Set (ι → ZMod (towerSize L N K)))
          (A' : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ),
          TowerCondition εᵥ α₀ α₁ ϱ ξ M₁ j Ξ Y (toUnitaryLevelField V) A' := by
  have : Fact (1 < towerSize L N K) := ⟨hT⟩
  have hμκ : μ < κ := hμν.trans hνκ
  have hne : ∀ (a b : ι → ZMod (towerSize L N K)) (c : ι), a c = b c + 1 → a ≠ b :=
    fun a b c h hab ↦ by
      rw [hab] at h
      exact one_ne_zero (add_left_cancel (h.symm.trans (add_zero (b c)).symm))
  obtain ⟨V, hV⟩ : ∃ V : LevelField ι n L N K, V = fun l ↦
      if l = (⟨z + Pi.single ν 1, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) then w
      else 1 := ⟨_, rfl⟩
  have hV1 : ∀ l, l ≠ (⟨z + Pi.single ν 1, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) →
      V l = 1 := fun l hl ↦ by
    rw [hV]
    exact ite_eq_right hl
  have h1 : V ⟨z + Pi.single ν 1, μ⟩ = w := by
    rw [hV]
    exact ite_eq_left rfl
  have h2 : V ⟨z + Pi.single ν 1 + Pi.single κ 1, μ⟩ = 1 := hV1 _ fun h ↦
    hne _ _ κ (by simp [hνκ.ne']) (congrArg LatticeLink.site h)
  have h3 : V ⟨z + Pi.single ν 1, κ⟩ = 1 := hV1 _ fun h ↦ hμκ.ne' (congrArg LatticeLink.dir h)
  have h4 : V ⟨z + Pi.single μ 1, ν⟩ = 1 := hV1 _ fun h ↦ hμν.ne' (congrArg LatticeLink.dir h)
  have h5 : V ⟨z + Pi.single μ 1 + Pi.single κ 1, ν⟩ = 1 :=
    hV1 _ fun h ↦ hμν.ne' (congrArg LatticeLink.dir h)
  have h6 : V ⟨z + Pi.single μ 1, κ⟩ = 1 := hV1 _ fun h ↦ hμκ.ne' (congrArg LatticeLink.dir h)
  have hy : z + Pi.single μ 1 + Pi.single ν 1 ∉ ({z + Pi.single ν 1, z + Pi.single μ 1,
      z + Pi.single ν 1 + Pi.single κ 1, z + Pi.single μ 1 + Pi.single κ 1} :
        Set (ι → ZMod (towerSize L N K))) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨hne _ _ μ ?_, hne _ _ ν ?_, hne _ _ μ ?_, hne _ _ ν ?_⟩ <;>
      simp [hμν.ne, hμν.ne', hμκ.ne, hνκ.ne]
  have hyκ : z + Pi.single μ 1 + Pi.single ν 1 + Pi.single κ 1 ∉
      ({z + Pi.single ν 1, z + Pi.single μ 1, z + Pi.single ν 1 + Pi.single κ 1,
        z + Pi.single μ 1 + Pi.single κ 1} : Set (ι → ZMod (towerSize L N K))) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨hne _ _ μ ?_, hne _ _ ν ?_, hne _ _ μ ?_, hne _ _ ν ?_⟩ <;>
      simp [hμν.ne, hμν.ne', hμκ.ne, hνκ.ne]
  refine ⟨_, V, ⟨_, Set.mem_insert _ _⟩, ⟨_, hy⟩,
    fun M₁ ϱ hϱ εᵥ α₀ α₁ ξ hα₁ hε j Y A' ↦ towerCondition_of_edge hϱ hμκ hνκ
      (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_singleton _)))) hy hyκ h1 h2 h3 h4 h5 h6 hα₁ hε j Y A'⟩

end Maximal

end LatticeGauge.LargeField
