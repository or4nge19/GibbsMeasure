/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCover
public import GibbsMeasure.Model.LatticeGauge.NewAverage
public import GibbsMeasure.Model.LatticeGauge.DomainSequence
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainAction
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCover
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineAverage
public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion
public import GibbsMeasure.Model.LatticeGauge.TowerLevelField
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassCover
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparationTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassTranslate
public import GibbsMeasure.Model.LatticeGauge.CorrectedDatumIdentification

/-!
# Domain sequences and the new averages under finite covers of the tower

For `N ∣ P` the reduction `π = Abelian.torusReduce` of the tori of the tower over `(ℤ/P)^ι` onto
those over `(ℤ/N)^ι` is a covering compatible with the levels (`torusReduce_towerIndex`). Pulling
back the domains (`Ω̃ j = π⁻¹ Ω j`) and the fields (`Ũ = U ∘ π`):

* `IsDomainSequence.filter_torusReduce`: the preimages of a domain sequence (CMP 99 (1985), 75,
  (1.3)–(1.4)) are a domain sequence on the cover, with blocks of side `L^j` (big-block parameter
  `1`) and the same separation: the reduction commutes with the block corners of side dividing the
  side of the base, and the graph distance does not increase under it
  (`Multiscale.dist_torusReduce_le`). No divisibility of `N` by the big-block side is used;
* `relativeLogAverage_comp_map`: the logarithmic average of the relative contour variables
  (CMP 98 (1985), 17, (105)) along a morphism of lattices;
* `stepNewGauge_comp_torusReduce`, `stepNewAverage_comp_torusReduce`: the correction and the new
  average of one step (CMP 98 (63), (89)) commute with the reduction;
* `towerNewAverage_comp_torusReduce`, `towerNewCoord_comp_torusReduce`: the new averages of every
  level (CMP 98 (90)–(91)) and Bałaban's `Q_j(U, ·)` (CMP 99 (1985), 389, (3.13)) commute with the
  reduction, by downward induction on the level from `levelFieldN_comp_torusReduce`;
* `LatticePlaquette.corners_subset_preimage_iff`: the corners of a plaquette along a morphism of
  lattices; `LargeField.domainWilsonAction_comp_torusReduce`: the action on a domain (CMP 102b (5))
  of the pulled-back field on the preimage of the domain is `#ker π` times the action (each
  plaquette of the base has `#ker π` lifts, also where its corners coincide);
* `plaquetteDivergence_comp_torusReduce`: Bałaban's `D⋆ ∂U` (CMP 99 (1985), 75, (1.1)–(1.2)) of
  the pulled-back field at a link is `D⋆ ∂U` at the reduced link;
  `mem_domainRegularSet_comp_torusReduce_iff`: the pull-back lies in the regularity class of the
  pulled-back domains on the preimage of `Y` iff the field lies in the class on `Y`, for a link
  observable natural under the reduction;
  `mem_domainRegularSet_plaquetteDivergence_comp_torusReduce_iff`: its instance at `D⋆ ∂U`.

* `mem_levelSites_filter_torusReduce_iff`, `mem_levelInnerSites_filter_torusReduce_iff`,
  `mem_retainedBonds_filter_torusReduce_iff`: for a domain sequence, the sets `Λ_{K-i}`, the sites
  inside `Ω_{K-i+1}` and the retained bonds (CMP 99 (1985), 75, (1.5), (1.12)–(1.13)) of the
  pulled-back domains are the preimages of those of the domains;
  `LargeField.mixedData_comp_torusReduce`: the mixed data of the pulled-back field are the
  pull-backs of the mixed data (the averages of the double-contour average (0.4) of CMP 109,
  `IsBlockAverage.finestAverage_comp_torusReduce`);
* `exists_comp_torusReduce_eq_of_add`: a function of the links of the cover invariant under the
  kernel of the reduction is a pull-back.

* `mem_image_towerIndex_filter_torusReduce_iff`: the sites of a level in the image of a
  pulled-back domain; `LargeField.pullbackMixedField`: the pull-back of mixed data (the datum on a
  lifted retained bond is the datum on the reduced bond);
  `LargeField.mixedData_comp_torusReduce_eq_pullbackMixedField`: the mixed data of the pulled-back
  field are the pulled-back mixed data;
  `LargeField.extendRetained_pullbackMixedField`, `LargeField.mixedLink_pullbackMixedField`,
  `LargeField.isMixedPlaquette_filter_torusReduce_iff`: the extended data, the mixed links and the
  mixed plaquettes of CMP 102b (1985), (7) pull back;
  `LargeField.mixedCurvatureSmall_pullbackMixedField_iff`: the curvature condition (7) holds for
  the pulled-back mixed data iff it holds for the mixed data, at the same `ε₁`.

* `mem_retainedBonds_filter_torusReduce_add_iff`: the retained bonds of the pulled-back domains are
  invariant under the deck translations (by the image of `L^i N Y` on the level `i`);
  `LargeField.mixedData_comp_add_eq_pullbackMixedField`: the deck translate (by the image of
  `L^K N Y`) of a field whose mixed data are pulled back has the same mixed data
  (`LargeField.finestAverage_comp_add_intCast`).

* `LargeField.torusReduce_levelCenter`, `LargeField.torusReduce_towerLift`: the iterated block
  centres and the finest lifts (the points of `𝔅_k` of CMP 102b (4)) commute with the reduction;
  `LargeField.truncatedDomains_filter_torusReduce`: truncation commutes with the pull-back of the
  domains; `exists_mem_levelSites_towerLift_eq_add`: the deck translations (the kernel of the
  reduction) permute the finest lifts of the sites `Λ_{K-i}` of pulled-back domains;
  `exists_towerIndex_mem_levelSites`: a domain sequence with a nonempty first domain has a site in
  some `Λ_{K-i}`.

* `plaquetteDivergence_comp_add`, `mem_domainRegularSet_comp_add_iff`: `D⋆ ∂U` and the regularity
  class under the translations that keep the layers and the region;
  `LargeField.domainWilsonAction_univ_comp_add`: the action on the torus is translation invariant;
  `LargeField.pullbackMixedField_injective`: the pull-back of mixed data is injective;
  `mixedData_gaugeTransform_eq_of_towerLift_eq_one`: on a domain sequence whose first domain is the
  torus, a gauge transformation equal to `1` at the finest lifts of the sites `Λ_{K-i}` keeps the
  mixed data (the subgroup (4) of CMP 102b).

The identities are exact, on every torus of the cover, before any differentiation.
-/

@[expose] public section

open Finset

namespace LatticeGauge

open Abelian

section Domains

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- **A domain sequence pulls back along a cover of the tower**: for `N ∣ P`, the preimages of the
domains under the reduction of the finest tori are a domain sequence on the tower over `(ℤ/P)^ι`
with blocks of side `L^j` (big-block parameter `1`) and the same separation `ϱ`. No divisibility of
`N` by `M` is used. -/
theorem IsDomainSequence.filter_torusReduce {P : ℕ} [NeZero P] (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N k M ϱ Ω) :
    IsDomainSequence L P k 1 ϱ
      (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP k) · ∈ Ω j)) where
  antitone j hj x hx := by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hΩ.antitone j hj hx
  cubes j hj x y hxy hx := by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    have hd : L ^ j ∣ towerSize L N k := by
      rw [towerSize_eq]
      exact Dvd.dvd.mul_right (pow_dvd_pow L hj) N
    refine hΩ.mem_of_blockCorner_eq (NeZero.pos L) hj ?_ hx
    rw [← Multiscale.torusReduce_blockCorner (towerSize_dvd_towerSize hNP k) hd,
      ← Multiscale.torusReduce_blockCorner (towerSize_dvd_towerSize hNP k) hd,
      (Multiscale.blockCorner_eq_iff (NeZero.pos L)).2 fun μ ↦ by simpa using hxy μ]
  separated j hj x hx y hy := by
    simp only [mem_filter, mem_univ, true_and] at hx hy
    exact (hΩ.separated j hj _ hx _ hy).trans_le
      (by exact_mod_cast Multiscale.dist_torusReduce_le (towerSize_dvd_towerSize hNP k) x y)

end Domains

section NewAverages

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The logarithmic average of the relative contour variables along a morphism of lattices**
(CMP 98 (1985), 17, (105)): for an additive map `φ` sending the steps to the steps, the average of
the pulled-back fields at `y` is the average of the fields at `φ y`. -/
theorem relativeLogAverage_comp_map {X X' : Type*} [AddCommGroup X] [AddCommGroup X']
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (L : ℕ) {e : ι → X} {e' : ι → X'} (φ : X →+ X')
    (hφ : ∀ μ, φ (e μ) = e' μ) (W₀ W : LatticeLink X' ι → unitary A) (y : X) :
    relativeLogAverage F L e (fun l ↦ W₀ ⟨φ l.site, l.dir⟩) (fun l ↦ W ⟨φ l.site, l.dir⟩) y =
      relativeLogAverage F L e' W₀ W (φ y) := by
  simp only [relativeLogAverage, pathHolonomy_comp_map φ hφ]

section Cover

variable {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]

omit [NeZero L] [NeZero N] in
/-- **The correction of the new average of one step commutes with the reduction** of a cover
`(ℤ/LP)^ι → (ℤ/LN)^ι`, `N ∣ P` (CMP 98 (1985), 17, (63), (105)). -/
theorem stepNewGauge_comp_torusReduce (h : N ∣ P) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (V₀ V : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (z : ι → ZMod P) :
    stepNewGauge F L P (fun l ↦ V₀ ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩)
        (fun l ↦ V ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) z =
      stepNewGauge F L N V₀ V (torusReduce ι h z) := by
  simp only [stepNewGauge]
  rw [relativeLogAverage_comp_map F L (torusReduce ι (mul_dvd_mul_left L h))
    (torusReduce_single _), torusReduce_torusBlockCenter]

omit [NeZero L] [NeZero N] in
/-- **The new average of one step commutes with the reduction** of a cover `N ∣ P`
(CMP 98 (1985), 17, (63), (89)): the new average of the pulled-back fields is the pull-back of the
new average. -/
theorem stepNewAverage_comp_torusReduce (h : N ∣ P) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (V₀ V : LatticeLink (ι → ZMod (L * N)) ι → unitary A) :
    stepNewAverage F L P (fun l ↦ V₀ ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩)
        (fun l ↦ V ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) =
      fun c ↦ stepNewAverage F L N V₀ V ⟨torusReduce ι h c.site, c.dir⟩ := by
  funext c
  simp only [stepNewAverage, gaugeTransform, LatticeLink.target, stepNewGauge_comp_torusReduce h,
    torusBlockAverageMap_comp_torusReduce h, map_add, torusReduce_single]

omit [NeZero N] in
/-- **The new averages of every level commute with the reduction** of a cover of the tower,
`N ∣ P` (CMP 98 (1985), 17, (90)–(91)): for a background `U` and a field `W` of the finest torus
over `(ℤ/N)^ι`, the new average of level `i` of the pulled-back fields on the tower over
`(ℤ/P)^ι` is the pull-back of the new average of level `i`. -/
theorem towerNewAverage_comp_torusReduce (h : N ∣ P) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {K : ℕ} (U W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ) :
    towerNewAverage F (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩)
        (fun l ↦ W ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) i =
      fun l ↦ towerNewAverage F U W i
        ⟨torusReduce ι (towerSize_dvd_towerSize h i) l.site, l.dir⟩ := by
  by_cases hiK : i ≤ K
  · induction hiK using Nat.decreasingInduction with
    | self =>
      rw [towerNewAverage_of_le F _ _ le_rfl, towerNewAverage_of_le F U W le_rfl]
      exact levelFieldN_comp_torusReduce h W K
    | of_succ i hi ih =>
      rw [towerNewAverage_of_lt F _ _ hi, towerNewAverage_of_lt F U W hi, ih,
        levelFieldN_comp_torusReduce h U (i + 1)]
      exact stepNewAverage_comp_torusReduce (towerSize_dvd_towerSize h i) F _ _
  · rw [towerNewAverage_of_le F _ _ (by omega), towerNewAverage_of_le F U W (by omega)]
    exact levelFieldN_comp_torusReduce h W i

omit [NeZero N] in
/-- **Bałaban's `Q_j(U, ·)` (`towerNewCoord`) commutes with the reduction** of a cover of the
tower, `N ∣ P` (CMP 99 (1985), 389, (3.13)): the coordinate of level `i` of the pulled-back
background at the pulled-back field is the pull-back of the coordinate of level `i`. -/
theorem towerNewCoord_comp_torusReduce (h : N ∣ P) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {K : ℕ} (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) (i : ℕ) :
    towerNewCoord F (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) i
        (fun l ↦ Y ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) =
      fun l ↦ towerNewCoord F U i Y
        ⟨torusReduce ι (towerSize_dvd_towerSize h i) l.site, l.dir⟩ := by
  funext l
  have e : twistField (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩)
      (fun l ↦ Y ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) =
      fun l ↦ twistField U Y ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩ := rfl
  simp only [towerNewCoord]
  rw [e, towerNewAverage_comp_torusReduce h F U (twistField U Y) i,
    levelFieldN_comp_torusReduce h U i]

end Cover

end NewAverages

section CornersMap

variable {ι : Type*} [LinearOrder ι]

/-- **The corners of a plaquette along a morphism of lattices**: for an additive map `φ` sending the
steps to the steps, the corners of `p` lie in `φ⁻¹ S` iff the corners of the plaquette at `φ p.site`
with the same directions lie in `S`. -/
theorem LatticePlaquette.corners_subset_preimage_iff {X X' : Type*} [AddCommGroup X]
    [AddCommGroup X'] [DecidableEq X] [DecidableEq X'] {e : ι → X} {e' : ι → X'} (φ : X →+ X')
    (hφ : ∀ μ, φ (e μ) = e' μ) (p : LatticePlaquette X ι) (S : Set X') :
    p.corners e ⊆ φ ⁻¹' S ↔
      (⟨φ p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : LatticePlaquette X' ι).corners e' ⊆ S := by
  have key : ∀ l' : LatticeLink X' ι,
      l' ∈ (⟨φ p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : LatticePlaquette X' ι).links e' ↔
        ∃ l ∈ p.links e, l' = ⟨φ l.site, l.dir⟩ := by
    intro l'
    simp only [LatticePlaquette.mem_links, or_and_right, exists_or, exists_eq_left, map_add, hφ]
  constructor
  · rintro h y ⟨l', hl', hy⟩
    obtain ⟨l, hl, rfl⟩ := (key l').1 hl'
    rcases hy with rfl | rfl
    · exact h (show l.site ∈ p.corners e from ⟨l, hl, Or.inl rfl⟩)
    · have h1 := h (show l.site + e l.dir ∈ p.corners e from ⟨l, hl, Or.inr rfl⟩)
      rw [Set.mem_preimage, map_add, hφ] at h1
      exact h1
  · rintro h x ⟨l, hl, hx⟩
    have hl' := (key ⟨φ l.site, l.dir⟩).2 ⟨l, hl, rfl⟩
    rcases hx with rfl | rfl
    · change φ l.site ∈ S
      exact h ⟨_, hl', Or.inl rfl⟩
    · rw [Set.mem_preimage, map_add, hφ]
      exact h ⟨_, hl', Or.inr rfl⟩

end CornersMap

namespace LargeField

section ActionCover

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The action on a domain under a cover of the tower** (the count of labelled plaquettes): for
`N ∣ P`, the action of the pulled-back field on the preimage of `Ω₀` is `#ker π` times the action
of the field on `Ω₀`. Every plaquette of the base has exactly `#ker π` lifts (one at each site over
its lowest site), also where its corners or links coincide. The form on a domain of
`plaquetteAction_comp_torusReduce` (all plaquettes, a functional `τ`). -/
theorem domainWilsonAction_comp_torusReduce {P : ℕ} [NeZero P] (h : N ∣ P) {m : ℕ}
    (Ω₀ : Set (ι → ZMod (towerSize L N m))) (U : LevelField ι n L N m) :
    domainWilsonAction (L := L) (N := P)
        (Abelian.torusReduce ι (towerSize_dvd_towerSize (L := L) h m) ⁻¹' Ω₀)
        (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize (L := L) h m) l.site, l.dir⟩) =
      #(univ.filter (Abelian.torusReduce ι (towerSize_dvd_towerSize (L := L) h m) · = 0)) •
        domainWilsonAction Ω₀ U := by
  simp only [domainWilsonAction]
  rw [Abelian.sum_latticePlaquette_eq, Abelian.sum_latticePlaquette_eq, smul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  refine Eq.trans ?_ (Multiscale.sum_comp_torusReduce (towerSize_dvd_towerSize h m) _)
  refine sum_congr rfl fun x _ ↦ ?_
  have hhol := plaquetteHolonomy_comp_map (Abelian.torusReduce ι (towerSize_dvd_towerSize h m))
    (Abelian.torusReduce_single _) (toUnitaryLevelField U) ⟨x, q.1.1, q.1.2, q.2⟩
  have hc := LatticePlaquette.corners_subset_preimage_iff
    (Abelian.torusReduce ι (towerSize_dvd_towerSize h m)) (Abelian.torusReduce_single _)
    (⟨x, q.1.1, q.1.2, q.2⟩ : LatticePlaquette _ ι) Ω₀
  by_cases hd : (⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h m) x, q.1.1, q.1.2, q.2⟩ :
      LatticePlaquette (ι → ZMod (towerSize L N m)) ι).corners (Pi.single · 1) ⊆ Ω₀
  · rw [ite_eq_left (hc.2 hd), ite_eq_left hd]
    exact congrArg (normalizedWilsonEnergy n) hhol
  · rw [ite_eq_right (fun h' ↦ hd (hc.1 h')), ite_eq_right hd]

end ActionCover

end LargeField

section ClassCover

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {m n' : ℕ} [NeZero m]
  [NeZero n']

omit [NeZero m] [NeZero n'] in
/-- **`D⋆ ∂U` of a pulled-back field** (CMP 99 (1985), 75, (1.1)–(1.2)): for `m ∣ n'`, Bałaban's
`D⋆ ∂U` of the pull-back of `U` along the reduction `(ℤ/n')^ι → (ℤ/m)^ι` at a link is `D⋆ ∂U` at
the reduced link. -/
theorem plaquetteDivergence_comp_torusReduce (h : m ∣ n') (η : ℝ)
    (U : LatticeLink (ι → ZMod m) ι → unitary A) (l : LatticeLink (ι → ZMod n') ι) :
    plaquetteDivergence (Pi.single · 1) η (fun l' ↦ U ⟨torusReduce ι h l'.site, l'.dir⟩) l =
      plaquetteDivergence (Pi.single · 1) η U ⟨torusReduce ι h l.site, l.dir⟩ := by
  simp only [plaquetteDivergence_apply, squareHolonomy, map_add, map_sub, torusReduce_single]

/-- **The regularity class on a domain under a cover** (CMP 99 (1985), 75, p. 77; CMP 102b (2)):
for `m ∣ n'` and a link observable natural under the reduction (`hS`), the pull-back of `U` lies in
the class of the pulled-back domains on the preimage of `Y` iff `U` lies in the class of the
domains on `Y`. Layers, holonomies and the observable are read at the reduced plaquettes and links,
and every plaquette and link of `(ℤ/m)^ι` has a lift. -/
theorem mem_domainRegularSet_comp_torusReduce_iff (h : m ∣ n')
    {S : (LatticeLink (ι → ZMod m) ι → unitary A) → LatticeLink (ι → ZMod m) ι → A}
    {S' : (LatticeLink (ι → ZMod n') ι → unitary A) → LatticeLink (ι → ZMod n') ι → A}
    (hS : ∀ (U : LatticeLink (ι → ZMod m) ι → unitary A) (l : LatticeLink (ι → ZMod n') ι),
      S' (fun l' ↦ U ⟨torusReduce ι h l'.site, l'.dir⟩) l = S U ⟨torusReduce ι h l.site, l.dir⟩)
    {L : ℕ} {ε εl : ℕ → ℝ} {Ω : ℕ → Finset (ι → ZMod m)} {k : ℕ} {Y : Set (ι → ZMod m)}
    (U : LatticeLink (ι → ZMod m) ι → unitary A) :
    (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩) ∈
        domainRegularSet (Pi.single · 1) S' L ε εl
          (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) k (torusReduce ι h ⁻¹' Y) ↔
      U ∈ domainRegularSet (Pi.single · 1) S L ε εl Ω k Y := by
  have hlay (x : ι → ZMod n') : Multiscale.layer k
      (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) x =
        Multiscale.layer k Ω (torusReduce ι h x) := Multiscale.layer_filter_torusReduce h k Ω x
  have hpl (p : LatticePlaquette (ι → ZMod n') ι) :
      plaquetteLayer (Pi.single · 1) k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) p =
        plaquetteLayer (Pi.single · 1) k Ω
          ⟨torusReduce ι h p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
    simp only [plaquetteLayer, hlay, map_add, torusReduce_single]
  have hll (l : LatticeLink (ι → ZMod n') ι) :
      linkLayer (Pi.single · 1) k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) l =
        linkLayer (Pi.single · 1) k Ω ⟨torusReduce ι h l.site, l.dir⟩ := by
    simp only [linkLayer, hlay, map_add, torusReduce_single]
  have hpm (p : LatticePlaquette (ι → ZMod n') ι) :
      p.Meets (Pi.single · 1) (torusReduce ι h ⁻¹' Y) ↔
        (⟨torusReduce ι h p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
          LatticePlaquette (ι → ZMod m) ι).Meets (Pi.single · 1) Y := by
    simp only [LatticePlaquette.Meets, Set.mem_preimage, map_add, torusReduce_single]
  have hlm (l : LatticeLink (ι → ZMod n') ι) :
      l.Meets (Pi.single · 1) (torusReduce ι h ⁻¹' Y) ↔
        (⟨torusReduce ι h l.site, l.dir⟩ : LatticeLink (ι → ZMod m) ι).Meets (Pi.single · 1) Y := by
    simp only [LatticeLink.Meets, Set.mem_preimage, map_add, torusReduce_single]
  have hhol (p : LatticePlaquette (ι → ZMod n') ι) :
      plaquetteHolonomy (Pi.single · 1) (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩) p =
        plaquetteHolonomy (Pi.single · 1) U
          ⟨torusReduce ι h p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :=
    plaquetteHolonomy_comp_map (torusReduce ι h) (torusReduce_single h) U p
  constructor
  · rintro ⟨hP, hL⟩
    refine ⟨fun p hp ↦ ?_, fun l hl ↦ ?_⟩
    · rcases p with ⟨s, d₁, d₂, hd⟩
      obtain ⟨x, rfl⟩ := Multiscale.exists_torusReduce_eq h s
      have hb := hP ⟨x, d₁, d₂, hd⟩ ((hpm _).2 hp)
      rw [hhol, hpl] at hb
      exact hb
    · rcases l with ⟨s, μ⟩
      obtain ⟨x, rfl⟩ := Multiscale.exists_torusReduce_eq h s
      have hb := hL ⟨x, μ⟩ ((hlm _).2 hl)
      rw [hS, hll] at hb
      exact hb
  · rintro ⟨hP, hL⟩
    refine ⟨fun p hp ↦ ?_, fun l hl ↦ ?_⟩
    · rw [hhol, hpl]
      exact hP _ ((hpm p).1 hp)
    · rw [hS, hll]
      exact hL _ ((hlm l).1 hl)

/-- **Bałaban's class (`D⋆ ∂U` on the links) under a cover**: the instance of
`mem_domainRegularSet_comp_torusReduce_iff` at `S = plaquetteDivergence (Pi.single · 1) η`
(`plaquetteDivergence_comp_torusReduce`). -/
theorem mem_domainRegularSet_plaquetteDivergence_comp_torusReduce_iff (h : m ∣ n') (η : ℝ)
    {L : ℕ} {ε εl : ℕ → ℝ} {Ω : ℕ → Finset (ι → ZMod m)} {k : ℕ} {Y : Set (ι → ZMod m)}
    (U : LatticeLink (ι → ZMod m) ι → unitary A) :
    (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩) ∈
        domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) η) L ε εl
          (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) k (torusReduce ι h ⁻¹' Y) ↔
      U ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) η) L ε εl Ω k Y :=
  mem_domainRegularSet_comp_torusReduce_iff h
    (fun U l ↦ plaquetteDivergence_comp_torusReduce h η U l) U

end ClassCover

section RetainedCover

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {P : ℕ} [NeZero P]

/-- **The sets `Λ_{K-i}` of the pulled-back domains are preimages**: for a domain sequence and
`N ∣ P`, a site of level `i` of the tower over `(ℤ/P)^ι` lies in `Λ_{K-i}` of the pulled-back
domains iff its reduction lies in `Λ_{K-i}` of the domains (CMP 99 (1985), 75, (1.5)): the
membership of `towerIndex x` is that of `x ∈ Ω₀` with layer `K - i`
(`mem_levelSites_towerIndex_iff`), and both are read at the reduction of `x`. -/
theorem mem_levelSites_filter_torusReduce_iff (hNP : N ∣ P) (hΩ : IsDomainSequence L N K M ϱ Ω)
    {i : ℕ} (hiK : i ≤ K) (c : ι → ZMod (towerSize L P i)) :
    c ∈ levelSites L P K
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) i ↔
      torusReduce ι (towerSize_dvd_towerSize hNP i) c ∈ levelSites L N K Ω i := by
  obtain ⟨x, rfl⟩ := exists_towerIndex_eq (L := L) (N := P) hiK c
  rw [mem_levelSites_towerIndex_iff (hΩ.filter_torusReduce hNP) hiK, torusReduce_towerIndex hNP hiK,
    mem_levelSites_towerIndex_iff hΩ hiK, Multiscale.layer_filter_torusReduce]
  simp only [mem_filter, mem_univ, true_and]

/-- **The sites of level `i` inside `Ω_{K-i+1}` of the pulled-back domains are preimages**: as
`mem_levelSites_filter_torusReduce_iff`, with `mem_levelInnerSites_towerIndex_iff`. -/
theorem mem_levelInnerSites_filter_torusReduce_iff (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) {i : ℕ} (hiK : i ≤ K) (c : ι → ZMod (towerSize L P i)) :
    c ∈ levelInnerSites L P K
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) i ↔
      torusReduce ι (towerSize_dvd_towerSize hNP i) c ∈ levelInnerSites L N K Ω i := by
  obtain ⟨x, rfl⟩ := exists_towerIndex_eq (L := L) (N := P) hiK c
  rw [mem_levelInnerSites_towerIndex_iff (hΩ.filter_torusReduce hNP) hiK,
    torusReduce_towerIndex hNP hiK, mem_levelInnerSites_towerIndex_iff hΩ hiK,
    Multiscale.layer_filter_torusReduce]
  simp only [mem_filter, mem_univ, true_and]

/-- **The retained bonds of the pulled-back domains are the preimages of the retained bonds**
(CMP 99 (1985), 75, (1.12)–(1.13)): for a domain sequence and `N ∣ P`, a bond of level `i` of the
tower over `(ℤ/P)^ι` is retained for the pulled-back domains iff its reduction is retained. -/
theorem mem_retainedBonds_filter_torusReduce_iff (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) {i : Fin (K + 1)}
    (b : LatticeLink (ι → ZMod (towerSize L P i)) ι) :
    b ∈ retainedBonds L P K
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) i ↔
      (⟨torusReduce ι (towerSize_dvd_towerSize hNP i) b.site, b.dir⟩ :
        LatticeLink (ι → ZMod (towerSize L N i)) ι) ∈ retainedBonds L N K Ω i := by
  have hiK : (i : ℕ) ≤ K := i.is_le
  have ht : torusReduce ι (towerSize_dvd_towerSize hNP i) (b.target (Pi.single · 1)) =
      torusReduce ι (towerSize_dvd_towerSize hNP i) b.site + Pi.single b.dir 1 := by
    simp only [LatticeLink.target, map_add, torusReduce_single]
  rw [mem_retainedBonds, mem_retainedBonds, mem_levelSites_filter_torusReduce_iff hNP hΩ hiK,
    mem_levelSites_filter_torusReduce_iff hNP hΩ hiK,
    mem_levelInnerSites_filter_torusReduce_iff hNP hΩ hiK,
    mem_levelInnerSites_filter_torusReduce_iff hNP hΩ hiK, ht]
  rfl

end RetainedCover

namespace LargeField

section MixedCover

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K M : ℕ}
  [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {P : ℕ} [NeZero P]

/-- **The mixed data of a pulled-back field are the pull-backs of the mixed data**: for a domain
sequence and `N ∣ P`, the datum of the pulled-back finest field on a retained bond of the
pulled-back domains is the datum of the field on the reduced bond
(`IsBlockAverage.finestAverage_comp_torusReduce` at the double-contour average (0.4) of CMP 109,
`M₀ = 1`; `mem_retainedBonds_filter_torusReduce_iff`). -/
theorem mixedData_comp_torusReduce (hNP : N ∣ P) (hΩ : IsDomainSequence L N K M ϱ Ω)
    (U : LevelField ι n L N K) (i : Fin (K + 1))
    (b : ↥(retainedBonds L P K
      (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) i)) :
    mixedData (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j))
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize hNP K) l.site, l.dir⟩) i b =
      mixedData Ω U i ⟨⟨torusReduce ι (towerSize_dvd_towerSize hNP i) b.1.site, b.1.dir⟩,
        (mem_retainedBonds_filter_torusReduce_iff hNP hΩ b.1).1 b.2⟩ :=
  congrFun (isBlockAverage_torusSpecialUnitaryBlockAverageMap.finestAverage_comp_torusReduce hNP
    (i₀ := 0) (NeZero.pos (towerSize L N 0)) U (Nat.zero_le _) i.is_le) b.1

end MixedCover

end LargeField

section Descent

variable {ι : Type*}

/-- **A field invariant under the kernel of the reduction is a pull-back**: for `m ∣ n`, a function
`V` of the links of `(ℤ/n)^ι` with `V (l + d) = V l` for every `d` in the kernel of the reduction
`(ℤ/n)^ι → (ℤ/m)^ι` is the pull-back of a function of the links of `(ℤ/m)^ι` (its values at one
lift of every site). -/
theorem exists_comp_torusReduce_eq_of_add {X : Type*} {m n : ℕ} [NeZero m] (h : m ∣ n)
    (V : LatticeLink (ι → ZMod n) ι → X)
    (hV : ∀ d, torusReduce ι h d = 0 → ∀ l : LatticeLink (ι → ZMod n) ι,
      V ⟨l.site + d, l.dir⟩ = V l) :
    ∃ U : LatticeLink (ι → ZMod m) ι → X, V = fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩ := by
  choose lift hlift using fun y ↦ Multiscale.exists_torusReduce_eq (ι := ι) h y
  refine ⟨fun l ↦ V ⟨lift l.site, l.dir⟩, funext fun l ↦ ?_⟩
  have hd : torusReduce ι h (lift (torusReduce ι h l.site) - l.site) = 0 := by
    rw [map_sub, hlift, sub_self]
  have e := hV _ hd l
  rw [show l.site + (lift (torusReduce ι h l.site) - l.site) = lift (torusReduce ι h l.site) by
    abel] at e
  exact e.symm

end Descent

section MixedCurvatureCover

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K M : ℕ}
  [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {P : ℕ} [NeZero P]

/-- **The sites of a level in a pulled-back domain whose cubes are no finer than its blocks**:
for a domain sequence and `N ∣ P`, a site of level `i` of the tower over `(ℤ/P)^ι` lies in the
image of the pulled-back domain `Ω̃_j`, `K - i ≤ j ≤ K`, iff its reduction lies in the image of
`Ω_j` (`IsDomainSequence.towerIndex_mem_image_iff` on both towers). -/
theorem mem_image_towerIndex_filter_torusReduce_iff (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) {i j : ℕ} (hi : i ≤ K) (hj : K - i ≤ j) (hjK : j ≤ K)
    (c : ι → ZMod (towerSize L P i)) :
    c ∈ (univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)).image
        (towerIndex L P K i) ↔
      torusReduce ι (towerSize_dvd_towerSize hNP i) c ∈ (Ω j).image (towerIndex L N K i) := by
  obtain ⟨x, rfl⟩ := exists_towerIndex_eq (L := L) (N := P) hi c
  rw [(hΩ.filter_torusReduce hNP).towerIndex_mem_image_iff hi hj hjK,
    torusReduce_towerIndex hNP hi, hΩ.towerIndex_mem_image_iff hi hj hjK]
  simp only [mem_filter, mem_univ, true_and]

/-- **The pull-back of mixed data along a cover of the tower**: for a domain sequence and
`N ∣ P`, the datum on a retained bond of the pulled-back domains is the datum on the reduced bond
(`mem_retainedBonds_filter_torusReduce_iff`). -/
noncomputable def LargeField.pullbackMixedField (hNP : N ∣ P) (hΩ : IsDomainSequence L N K M ϱ Ω)
    (Φ : LargeField.MixedField ι n L N K Ω) :
    LargeField.MixedField ι n L P K
      (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) :=
  fun i b ↦ Φ i ⟨⟨torusReduce ι (towerSize_dvd_towerSize hNP i) b.1.site, b.1.dir⟩,
    (mem_retainedBonds_filter_torusReduce_iff hNP hΩ b.1).1 b.2⟩

/-- **The data of a level of pulled-back mixed data, extended by `1`, are the pull-back of the
extended data** (`LargeField.extendRetained`; `mem_retainedBonds_filter_torusReduce_iff`). -/
theorem LargeField.extendRetained_pullbackMixedField (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (Φ : LargeField.MixedField ι n L N K Ω)
    (i : Fin (K + 1)) :
    LargeField.extendRetained
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j))
        (LargeField.pullbackMixedField hNP hΩ Φ) i =
      fun b ↦ LargeField.extendRetained Ω Φ i
        ⟨torusReduce ι (towerSize_dvd_towerSize hNP i) b.site, b.dir⟩ := by
  funext b
  have hiff := mem_retainedBonds_filter_torusReduce_iff hNP hΩ b
  unfold LargeField.extendRetained
  by_cases h : b ∈ retainedBonds L P K
      (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) i
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true (hiff.1 h))]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false h),
      dite_eq_right_of_eq_false (eq_false fun h' ↦ h (hiff.2 h'))]

/-- **The mixed links of pulled-back mixed data are the pull-backs of the mixed links** (CMP 102b
(1985), (7)): on a retained bond the datum, on another bond below the finest level the block
average of the extended data of the next level, which commutes with the reduction
(`IsBlockAverage.apply_comp_torusReduce` at the double-contour average (0.4), `M₀ = 1`). -/
theorem LargeField.mixedLink_pullbackMixedField (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (Φ : LargeField.MixedField ι n L N K Ω)
    (i : Fin (K + 1)) (b : LatticeLink (ι → ZMod (towerSize L P i)) ι) :
    LargeField.mixedLink
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j))
        (LargeField.pullbackMixedField hNP hΩ Φ) i b =
      LargeField.mixedLink Ω Φ i ⟨torusReduce ι (towerSize_dvd_towerSize hNP i) b.site, b.dir⟩ := by
  have hiff := mem_retainedBonds_filter_torusReduce_iff hNP hΩ b
  unfold LargeField.mixedLink
  by_cases h : b ∈ retainedBonds L P K
      (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) i
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true (hiff.1 h))]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false h),
      dite_eq_right_of_eq_false (eq_false fun h' ↦ h (hiff.2 h'))]
    by_cases hi : (i : ℕ) + 1 ≤ K
    · rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hi),
        LargeField.extendRetained_pullbackMixedField hNP hΩ Φ]
      exact isBlockAverage_torusSpecialUnitaryBlockAverageMap.apply_comp_torusReduce
        (NeZero.pos (towerSize L N i)) (towerSize_dvd_towerSize hNP i) _ b
    · rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hi)]

/-- **The plaquettes of `Λ_{K-i}` of the pulled-back domains are the preimages** (CMP 102b (1985),
(7)): for a domain sequence and `N ∣ P`, a plaquette of level `i` of the tower over `(ℤ/P)^ι` is a
mixed plaquette of the pulled-back domains iff its reduction is a mixed plaquette of the domains
(`mem_image_towerIndex_filter_torusReduce_iff` at `j = K - i` and, below the coarsest level,
`j = K - i + 1`). -/
theorem LargeField.isMixedPlaquette_filter_torusReduce_iff (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (i : Fin (K + 1))
    (p : LatticePlaquette (ι → ZMod (towerSize L P i)) ι) :
    LargeField.IsMixedPlaquette
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) i p ↔
      LargeField.IsMixedPlaquette Ω i
        ⟨torusReduce ι (towerSize_dvd_towerSize hNP i) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
  have hiK : (i : ℕ) ≤ K := i.is_le
  have h1 := fun c ↦ mem_image_towerIndex_filter_torusReduce_iff hNP hΩ hiK le_rfl
    (Nat.sub_le K i) c
  unfold LargeField.IsMixedPlaquette
  refine and_congr ?_ ?_
  · simp only [h1, map_add, torusReduce_single]
  · by_cases hi0 : (i : ℕ) = 0
    · exact iff_of_true (Or.inl hi0) (Or.inl hi0)
    · have h2 := fun c ↦ mem_image_towerIndex_filter_torusReduce_iff hNP hΩ hiK
        (j := K - i + 1) (by omega) (by omega) c
      refine or_congr Iff.rfl ?_
      simp only [h2, map_add, torusReduce_single]

/-- **The curvature condition (7) of CMP 102b (1985) for pulled-back mixed data**: for a domain
sequence and `N ∣ P`, the pulled-back mixed data have small curvature on the pulled-back domains
iff the mixed data have small curvature, at the same `ε₁`: the mixed holonomy of a plaquette of the
cover is the mixed holonomy of its reduction (`LargeField.mixedLink_pullbackMixedField`,
`plaquetteHolonomy_comp_map`), the mixed plaquettes correspond
(`LargeField.isMixedPlaquette_filter_torusReduce_iff`) and every plaquette of the base has a
lift. -/
theorem LargeField.mixedCurvatureSmall_pullbackMixedField_iff (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (ε₁ : ℝ) (Φ : LargeField.MixedField ι n L N K Ω) :
    LargeField.MixedCurvatureSmall
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) ε₁
        (LargeField.pullbackMixedField hNP hΩ Φ) ↔ LargeField.MixedCurvatureSmall Ω ε₁ Φ := by
  have hhol : ∀ (i : Fin (K + 1)) (p : LatticePlaquette (ι → ZMod (towerSize L P i)) ι),
      LargeField.mixedHolonomy
          (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j))
          (LargeField.pullbackMixedField hNP hΩ Φ) i p =
        LargeField.mixedHolonomy Ω Φ i
          ⟨torusReduce ι (towerSize_dvd_towerSize hNP i) p.site, p.dir1, p.dir2,
            p.dir1_lt_dir2⟩ := by
    intro i p
    unfold LargeField.mixedHolonomy
    have e : LargeField.mixedLink
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j))
        (LargeField.pullbackMixedField hNP hΩ Φ) i = fun b ↦ LargeField.mixedLink Ω Φ i
          ⟨torusReduce ι (towerSize_dvd_towerSize hNP i) b.site, b.dir⟩ :=
      funext (LargeField.mixedLink_pullbackMixedField hNP hΩ Φ i)
    rw [e]
    exact plaquetteHolonomy_comp_map (torusReduce ι (towerSize_dvd_towerSize hNP i))
      (torusReduce_single _) _ p
  constructor
  · intro h i q hq
    rcases q with ⟨s, d₁, d₂, hd⟩
    obtain ⟨x, rfl⟩ := Multiscale.exists_torusReduce_eq (towerSize_dvd_towerSize hNP i) s
    have hb := h i ⟨x, d₁, d₂, hd⟩
      ((LargeField.isMixedPlaquette_filter_torusReduce_iff hNP hΩ i _).2 hq)
    rwa [hhol] at hb
  · intro h i p hp
    rw [hhol]
    exact h i _ ((LargeField.isMixedPlaquette_filter_torusReduce_iff hNP hΩ i p).1 hp)

/-- **The mixed data of a pulled-back field are the pulled-back mixed data**, as mixed fields of
the pulled-back domains (`LargeField.mixedData_comp_torusReduce`). -/
theorem LargeField.mixedData_comp_torusReduce_eq_pullbackMixedField (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (U : LevelField ι n L N K) :
    (fun i b ↦ LargeField.mixedData
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j))
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize hNP K) l.site, l.dir⟩) i b) =
      LargeField.pullbackMixedField hNP hΩ (fun i b ↦ LargeField.mixedData Ω U i b) :=
  funext fun i ↦ funext fun b ↦ LargeField.mixedData_comp_torusReduce hNP hΩ U i b

end MixedCurvatureCover

section DeckCover

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K M : ℕ}
  [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {P : ℕ} [NeZero P]

/-- **The retained bonds of the pulled-back domains are invariant under the deck translations**:
translating a bond of level `i` of the cover by the image of `L^i N Y`, `Y ∈ ℤ^ι`, keeps it
retained or not (`mem_retainedBonds_filter_torusReduce_iff`, `torusReduce_intCast_pow_mul_mul`). -/
theorem mem_retainedBonds_filter_torusReduce_add_iff (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) {i : Fin (K + 1)} (Y : ι → ℤ)
    (b : LatticeLink (ι → ZMod (towerSize L P i)) ι) :
    (⟨b.site + fun σ ↦ (((L : ℤ) ^ (i : ℕ) * (N * Y σ) : ℤ) : ZMod (towerSize L P i)), b.dir⟩ :
        LatticeLink (ι → ZMod (towerSize L P i)) ι) ∈ retainedBonds L P K
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) i ↔
      b ∈ retainedBonds L P K
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) i := by
  have hz : torusReduce ι (towerSize_dvd_towerSize hNP i)
      (fun σ ↦ (((L : ℤ) ^ (i : ℕ) * (N * Y σ) : ℤ) : ZMod (towerSize L P i))) = 0 :=
    torusReduce_intCast_pow_mul_mul hNP i Y
  rw [mem_retainedBonds_filter_torusReduce_iff hNP hΩ,
    mem_retainedBonds_filter_torusReduce_iff hNP hΩ]
  simp only [map_add, hz, add_zero]

/-- **The deck translates of a field with pulled-back mixed data have the same mixed data** (the
deck half of the naturality of the mixed data on a cover): for a domain sequence, `N ∣ P` and
`Y ∈ ℤ^ι`, if the mixed data of `W` on the pulled-back domains are the pull-back of `Φ`, so are
those of the translate of `W` by the image of `L^K N Y`
(`LargeField.finestAverage_comp_add_intCast`, `mem_retainedBonds_filter_torusReduce_add_iff`,
`torusReduce_intCast_pow_mul_mul`). -/
theorem LargeField.mixedData_comp_add_eq_pullbackMixedField (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (Φ : LargeField.MixedField ι n L N K Ω) (Y : ι → ℤ)
    {W : LevelField ι n L P K}
    (hW : (fun i b ↦ LargeField.mixedData
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) W i b) =
      LargeField.pullbackMixedField hNP hΩ Φ) :
    (fun i b ↦ LargeField.mixedData
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j))
        (fun l ↦ W ⟨l.site + fun σ ↦ (((L : ℤ) ^ K * (N * Y σ) : ℤ) : ZMod (towerSize L P K)),
          l.dir⟩) i b) =
      LargeField.pullbackMixedField hNP hΩ Φ := by
  funext i b
  have hb := (mem_retainedBonds_filter_torusReduce_add_iff hNP hΩ Y b.1).2 b.2
  have h1 := congrFun (LargeField.finestAverage_comp_add_intCast (fun σ ↦ (N : ℤ) * Y σ) W
    i.is_le) b.1
  have h2 := congrFun (congrFun hW i) ⟨_, hb⟩
  have hz : torusReduce ι (towerSize_dvd_towerSize hNP i)
      (fun σ ↦ (((L : ℤ) ^ (i : ℕ) * (N * Y σ) : ℤ) : ZMod (towerSize L P i))) = 0 :=
    torusReduce_intCast_pow_mul_mul hNP i Y
  refine h1.trans (h2.trans ?_)
  simp only [LargeField.pullbackMixedField, map_add, hz, add_zero]

end DeckCover

namespace LargeField

section RetainedLiftCover

variable {ι : Type*} {L N : ℕ} [NeZero L] [NeZero N]

omit [NeZero N] in
/-- **The iterated block centres commute with the reduction of the tori**: for `N ∣ P`, the
reduction of the iterated block centre of a site of level `m` of the tower over `(ℤ/P)^ι` is the
iterated block centre of its reduction (`Abelian.torusReduce_torusBlockCenter` at every step; the
same identity for `levelEmbedN` is `torusReduce_levelEmbedN`). -/
theorem torusReduce_levelCenter {P : ℕ} [NeZero P] (h : N ∣ P) (m k : ℕ)
    (z : ι → ZMod (towerSize L P m)) :
    Abelian.torusReduce ι (towerSize_dvd_towerSize h (m + k)) (levelCenter L P m k z) =
      levelCenter L N m k (Abelian.torusReduce ι (towerSize_dvd_towerSize h m) z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (Abelian.torusReduce_torusBlockCenter (towerSize_dvd_towerSize h (m + k)) _).trans
      (congrArg (torusBlockCenter L (towerSize L N (m + k))) ih)

omit [NeZero N] in
/-- **The finest lift commutes with the reduction of the tori**: for `N ∣ P` and `i ≤ K`, the
reduction of the finest lift of a site of level `i` of the tower over `(ℤ/P)^ι` is the finest lift
of its reduction (`torusReduce_levelCenter` through the cast of `towerLift`). -/
theorem torusReduce_towerLift {P : ℕ} [NeZero P] (h : N ∣ P) {K i : ℕ} (hi : i ≤ K)
    (z : ι → ZMod (towerSize L P i)) :
    Abelian.torusReduce ι (towerSize_dvd_towerSize h K) (towerLift L P K i z) =
      towerLift L N K i (Abelian.torusReduce ι (towerSize_dvd_towerSize h i) z) := by
  have key : ∀ (k : ℕ) (hk : i + k = K),
      Abelian.torusReduce ι (towerSize_dvd_towerSize h K)
          (cast (congrArg (fun a ↦ ι → ZMod (towerSize L P a)) hk) (levelCenter L P i k z)) =
        cast (congrArg (fun a ↦ ι → ZMod (towerSize L N a)) hk)
          (levelCenter L N i k (Abelian.torusReduce ι (towerSize_dvd_towerSize h i) z)) := by
    intro k hk
    subst hk
    simp only [cast_eq]
    exact torusReduce_levelCenter h i k z
  unfold towerLift
  simp only [hi, ↓reduceDIte]
  exact key _ (Nat.add_sub_cancel' hi)

end RetainedLiftCover

section TruncationCover

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L]

/-- **Truncation commutes with pulling the domains back along a cover of the tower**: for
`N ∣ P`, the truncation after `k` steps of the preimages of the domains is the preimage of the
truncation (`truncatedDomains`: the domains after the step `k` are empty). -/
theorem truncatedDomains_filter_torusReduce {P : ℕ} [NeZero P] (h : N ∣ P)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ) :
    truncatedDomains (fun j ↦ Finset.univ.filter
        (Abelian.torusReduce ι (towerSize_dvd_towerSize h K) · ∈ Ω j)) k =
      fun j ↦ Finset.univ.filter
        (Abelian.torusReduce ι (towerSize_dvd_towerSize h K) · ∈ truncatedDomains Ω k j) := by
  funext j
  unfold truncatedDomains
  split_ifs
  · rfl
  · simp

end TruncationCover

end LargeField

section DeckLiftCover

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {P : ℕ} [NeZero P]

/-- **The deck translations permute the finest lifts of the sites `Λ_{K-i}` of pulled-back
domains** (the set `𝔅_k` of CMP 102b (4) on the cover is invariant under the deck group): for a
domain sequence and `N ∣ P`, the translate of the finest lift of a site of `Λ_{K-i}` of the
pulled-back domains by an element `d` of the kernel of the reduction is the finest lift of the
site translated by the image of `L^i N Y`, with `d` the image of `L^K N Y`, again a site of
`Λ_{K-i}` (`exists_eq_intCast_pow_mul_mul_of_torusReduce_eq_zero`,
`LargeField.towerLift_add_intCast`, `mem_levelSites_filter_torusReduce_iff`). -/
theorem exists_mem_levelSites_towerLift_eq_add (hNP : N ∣ P) (hΩ : IsDomainSequence L N K M ϱ Ω)
    {i : ℕ} (hiK : i ≤ K) {z : ι → ZMod (towerSize L P i)}
    (hz : z ∈ levelSites L P K
      (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) i)
    {d : ι → ZMod (towerSize L P K)} (hd : torusReduce ι (towerSize_dvd_towerSize hNP K) d = 0) :
    ∃ z' ∈ levelSites L P K
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) i,
      LargeField.towerLift L P K i z' = LargeField.towerLift L P K i z + d := by
  obtain ⟨Y, rfl⟩ := exists_eq_intCast_pow_mul_mul_of_torusReduce_eq_zero hNP K hd
  refine ⟨z + fun σ ↦ (((L : ℤ) ^ i * (N * Y σ) : ℤ) : ZMod (towerSize L P i)), ?_, ?_⟩
  · have hz0 : torusReduce ι (towerSize_dvd_towerSize hNP i)
        (fun σ ↦ (((L : ℤ) ^ i * (N * Y σ) : ℤ) : ZMod (towerSize L P i))) = 0 :=
      torusReduce_intCast_pow_mul_mul hNP i Y
    rw [mem_levelSites_filter_torusReduce_iff hNP hΩ hiK]
    simp only [map_add, hz0, add_zero]
    exact (mem_levelSites_filter_torusReduce_iff hNP hΩ hiK z).1 hz
  · refine (LargeField.towerLift_add_intCast hiK z fun σ ↦ (L : ℤ) ^ i * (N * Y σ)).trans ?_
    refine congrArg (LargeField.towerLift L P K i z + ·) (funext fun σ ↦ ?_)
    exact congrArg (fun a : ℤ ↦ (a : ZMod (towerSize L P K)))
      (by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hiK])

end DeckLiftCover

section RetainedLift

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **A domain sequence with a nonempty first domain has a site in some `Λ_{K-i}`**: a site `x`
of `Ω₀` lies, at the level `i = K - layer x`, in the block of a site of `Λ_{K-i}`
(`mem_levelSites_towerIndex_iff`), so `𝔅_k` of CMP 102b (4) is not empty. -/
theorem exists_towerIndex_mem_levelSites (hΩ : IsDomainSequence L N K M ϱ Ω)
    {x : ι → ZMod (towerSize L N K)} (hx : x ∈ Ω 0) :
    ∃ i ≤ K, towerIndex L N K i x ∈ levelSites L N K Ω i :=
  ⟨K - Multiscale.layer K Ω x, Nat.sub_le _ _,
    (mem_levelSites_towerIndex_iff hΩ (Nat.sub_le _ _) x).2
      ⟨hx, by have := Multiscale.layer_le K Ω x; omega⟩⟩

end RetainedLift

section ClassTranslate

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- **`D⋆ ∂U` of a translated field** (CMP 99 (1985), 75, (1.1)–(1.2)): Bałaban's `D⋆ ∂U` of the
translate of `U` by `d` at a link is `D⋆ ∂U` at the translated link. -/
theorem plaquetteDivergence_comp_add {n' : ℕ} (η : ℝ) (d : ι → ZMod n')
    (U : LatticeLink (ι → ZMod n') ι → unitary A) (l : LatticeLink (ι → ZMod n') ι) :
    plaquetteDivergence (Pi.single · 1) η (fun l' ↦ U ⟨l'.site + d, l'.dir⟩) l =
      plaquetteDivergence (Pi.single · 1) η U ⟨l.site + d, l.dir⟩ := by
  simp only [plaquetteDivergence_apply, squareHolonomy, add_right_comm _ d, sub_add_eq_add_sub]

/-- **The regularity class is invariant under the translations that keep the layers and the
region** (CMP 99 (1985), 75, p. 77; CMP 102b (2)): for a translation by `d` of `(ℤ/n')^ι` keeping
the layer function of the domains and the region `Y`, and a link observable commuting with it, the
translate of `U` lies in the class iff `U` does (layers, holonomies and the observable are read at
the translated plaquettes and links). -/
theorem mem_domainRegularSet_comp_add_iff {n' : ℕ} (d : ι → ZMod n')
    {S : (LatticeLink (ι → ZMod n') ι → unitary A) → LatticeLink (ι → ZMod n') ι → A}
    (hS : ∀ (U : LatticeLink (ι → ZMod n') ι → unitary A) (l : LatticeLink (ι → ZMod n') ι),
      S (fun l' ↦ U ⟨l'.site + d, l'.dir⟩) l = S U ⟨l.site + d, l.dir⟩)
    {L : ℕ} {ε εl : ℕ → ℝ} {Ω : ℕ → Finset (ι → ZMod n')} {k : ℕ} {Y : Set (ι → ZMod n')}
    (hlay : ∀ x, Multiscale.layer k Ω (x + d) = Multiscale.layer k Ω x)
    (hY : ∀ x, x + d ∈ Y ↔ x ∈ Y) (U : LatticeLink (ι → ZMod n') ι → unitary A) :
    (fun l ↦ U ⟨l.site + d, l.dir⟩) ∈ domainRegularSet (Pi.single · 1) S L ε εl Ω k Y ↔
      U ∈ domainRegularSet (Pi.single · 1) S L ε εl Ω k Y := by
  have hc : ∀ x y : ι → ZMod n', x + d + y = x + y + d := fun x y ↦ add_right_comm x d y
  have hpl (p : LatticePlaquette (ι → ZMod n') ι) :
      plaquetteLayer (Pi.single · 1) k Ω ⟨p.site + d, p.dir1, p.dir2, p.dir1_lt_dir2⟩ =
        plaquetteLayer (Pi.single · 1) k Ω p := by
    simp only [plaquetteLayer, hc, hlay]
  have hll (l : LatticeLink (ι → ZMod n') ι) :
      linkLayer (Pi.single · 1) k Ω ⟨l.site + d, l.dir⟩ = linkLayer (Pi.single · 1) k Ω l := by
    simp only [linkLayer, hc, hlay]
  have hpm (p : LatticePlaquette (ι → ZMod n') ι) :
      (⟨p.site + d, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : LatticePlaquette (ι → ZMod n') ι).Meets
        (Pi.single · 1) Y ↔ p.Meets (Pi.single · 1) Y := by
    simp only [LatticePlaquette.Meets, hc, hY]
  have hlm (l : LatticeLink (ι → ZMod n') ι) :
      (⟨l.site + d, l.dir⟩ : LatticeLink (ι → ZMod n') ι).Meets (Pi.single · 1) Y ↔
        l.Meets (Pi.single · 1) Y := by
    simp only [LatticeLink.Meets, hc, hY]
  have hhol (p : LatticePlaquette (ι → ZMod n') ι) :
      plaquetteHolonomy (Pi.single · 1) (fun l ↦ U ⟨l.site + d, l.dir⟩) p =
        plaquetteHolonomy (Pi.single · 1) U ⟨p.site + d, p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
    simp only [plaquetteHolonomy, squareHolonomy, hc]
  constructor
  · rintro ⟨hP, hL⟩
    refine ⟨fun p hp ↦ ?_, fun l hl ↦ ?_⟩
    · rcases p with ⟨s, d₁, d₂, hd⟩
      obtain ⟨x, rfl⟩ : ∃ x, s = x + d := ⟨s - d, (sub_add_cancel s d).symm⟩
      have hb := hP ⟨x, d₁, d₂, hd⟩ ((hpm ⟨x, d₁, d₂, hd⟩).1 hp)
      rw [hhol, ← hpl ⟨x, d₁, d₂, hd⟩] at hb
      exact hb
    · rcases l with ⟨s, μ⟩
      obtain ⟨x, rfl⟩ : ∃ x, s = x + d := ⟨s - d, (sub_add_cancel s d).symm⟩
      have hb := hL ⟨x, μ⟩ ((hlm ⟨x, μ⟩).1 hl)
      rw [hS, ← hll ⟨x, μ⟩] at hb
      exact hb
  · rintro ⟨hP, hL⟩
    refine ⟨fun p hp ↦ ?_, fun l hl ↦ ?_⟩
    · rw [hhol, ← hpl p]
      exact hP _ ((hpm p).2 hp)
    · rw [hS, ← hll l]
      exact hL _ ((hlm l).2 hl)

end ClassTranslate

namespace LargeField

section ActionTranslate

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The Wilson action on the whole torus is invariant under the translations** (CMP 102b (5) at
`Ω₀` the torus): the translation by `d` permutes the plaquettes, and the holonomy of the
translated field at a plaquette is the holonomy at the translated plaquette. -/
theorem domainWilsonAction_univ_comp_add {m : ℕ} (U : LevelField ι n L N m)
    (d : ι → ZMod (towerSize L N m)) :
    domainWilsonAction Set.univ (fun l ↦ U ⟨l.site + d, l.dir⟩) =
      domainWilsonAction Set.univ U := by
  simp only [domainWilsonAction, Set.subset_univ, ↓reduceIte]
  let e : LatticePlaquette (ι → ZMod (towerSize L N m)) ι ≃
      LatticePlaquette (ι → ZMod (towerSize L N m)) ι :=
    { toFun := fun p ↦ ⟨p.site + d, p.dir1, p.dir2, p.dir1_lt_dir2⟩
      invFun := fun p ↦ ⟨p.site - d, p.dir1, p.dir2, p.dir1_lt_dir2⟩
      left_inv := fun p ↦ by
        cases p
        simp
      right_inv := fun p ↦ by
        cases p
        simp }
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  refine congrArg (normalizedWilsonEnergy n) ?_
  simp only [e, Equiv.coe_fn_mk, plaquetteHolonomy, squareHolonomy, toUnitaryLevelField,
    add_right_comm _ d]

end ActionTranslate

end LargeField

section PullbackInjective

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K M : ℕ}
  [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {P : ℕ} [NeZero P]

/-- **Pulling mixed data back along a cover is injective**: every retained bond of the domains
has a lift, retained for the pulled-back domains (`mem_retainedBonds_filter_torusReduce_iff`). -/
theorem LargeField.pullbackMixedField_injective (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) :
    Function.Injective (LargeField.pullbackMixedField (n := n) hNP hΩ) := by
  intro Φ₁ Φ₂ h
  funext i b
  rcases b with ⟨⟨s, μ⟩, hb⟩
  obtain ⟨x, rfl⟩ := Multiscale.exists_torusReduce_eq (ι := ι) (towerSize_dvd_towerSize hNP i) s
  exact congrFun (congrFun h i)
    ⟨⟨x, μ⟩, (mem_retainedBonds_filter_torusReduce_iff hNP hΩ ⟨x, μ⟩).2 hb⟩

end PullbackInjective

section RetainedGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K M : ℕ}
  [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **A gauge transformation equal to `1` at the finest lifts of the sites `Λ_{K-i}` keeps the
mixed data** (the subgroup (4) of CMP 102b (1985) preserves the data), on a domain sequence whose
first domain is the torus, separated by `ϱ ≥ 2 d L`: an end point of a retained bond of a level
`i < K` is a site of `Λ_{K-i}`, or its block centre is a site of `Λ_{K-i-1}` with the same finest
lift (`mem_levelSites_or_forall_of_mem_retainedBonds`, `towerLift_succ_torusBlockCenter`); at the
finest level an end point outside `Ω₁` is a site of `Λ₀` (`LargeField.mixedData_gaugeTransform_eq`).
-/
theorem mixedData_gaugeTransform_eq_of_towerLift_eq_one (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hroot : Ω 0 = univ) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N K)
    (hu : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (LargeField.towerLift L N K i z) = 1) :
    LargeField.mixedData Ω
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      LargeField.mixedData Ω U := by
  refine LargeField.mixedData_gaugeTransform_eq u U fun i b hb ↦ ?_
  have hi : (i : ℕ) ≤ K := i.is_le
  have key : ∀ z, z = b.site ∨ z = b.target (Pi.single · 1) →
      u (LargeField.towerLift L N K i z) = 1 := by
    intro z hz
    by_cases hiK : (i : ℕ) < K
    · rcases mem_levelSites_or_forall_of_mem_retainedBonds hΩ hϱ hiK hb z hz with h | h
      · exact hu i hi z h
      · have hc := h (torusBlockCenter L (towerSize L N i) z)
          ((towerIndex_succ_self_eq_torusBlockIndex (i : ℕ) _).trans
            (torusBlockIndex_torusBlockCenter _))
        rw [← LargeField.towerLift_succ_torusBlockCenter hiK z]
        exact hu ((i : ℕ) + 1) hiK _ hc
    · obtain ⟨x, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) hi z
      have hnot : towerIndex L N K i x ∉ levelInnerSites L N K Ω i := by
        obtain ⟨-, hin₁, hin₂⟩ := mem_retainedBonds.1 hb
        rcases hz with h | h
        · rw [h]
          exact hin₁
        · rw [h]
          exact hin₂
      have hx0 : x ∈ Ω 0 := by
        rw [hroot]
        exact Finset.mem_univ x
      have hl : Multiscale.layer K Ω x = K - i := by
        have h1 : ¬ (K - (i : ℕ) < Multiscale.layer K Ω x) := fun h ↦
          hnot ((mem_levelInnerSites_towerIndex_iff hΩ hi x).2 ⟨hx0, h⟩)
        omega
      exact hu i hi _ ((mem_levelSites_towerIndex_iff hΩ hi x).2 ⟨hx0, hl⟩)
  exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩

end RetainedGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.IsDomainSequence.filter_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsDomainSequence.filter_torusReduce

/-- info:
'LatticeGauge.relativeLogAverage_comp_map' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.relativeLogAverage_comp_map

/-- info:
'LatticeGauge.stepNewGauge_comp_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepNewGauge_comp_torusReduce

/-- info:
'LatticeGauge.stepNewAverage_comp_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepNewAverage_comp_torusReduce

/-- info:
'LatticeGauge.towerNewAverage_comp_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewAverage_comp_torusReduce

/-- info:
'LatticeGauge.towerNewCoord_comp_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewCoord_comp_torusReduce

/-- info:
'LatticeGauge.LatticePlaquette.corners_subset_preimage_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LatticePlaquette.corners_subset_preimage_iff

/-- info:
'LatticeGauge.LargeField.domainWilsonAction_comp_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.domainWilsonAction_comp_torusReduce

/-- info:
'LatticeGauge.plaquetteDivergence_comp_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.plaquetteDivergence_comp_torusReduce

/-- info:
'LatticeGauge.mem_domainRegularSet_comp_torusReduce_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mem_domainRegularSet_comp_torusReduce_iff

/-- info:
'LatticeGauge.mem_domainRegularSet_plaquetteDivergence_comp_torusReduce_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mem_domainRegularSet_plaquetteDivergence_comp_torusReduce_iff

/-- info:
'LatticeGauge.mem_levelSites_filter_torusReduce_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mem_levelSites_filter_torusReduce_iff

/-- info:
'LatticeGauge.mem_levelInnerSites_filter_torusReduce_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mem_levelInnerSites_filter_torusReduce_iff

/-- info:
'LatticeGauge.mem_retainedBonds_filter_torusReduce_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mem_retainedBonds_filter_torusReduce_iff

/-- info:
'LatticeGauge.LargeField.mixedData_comp_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mixedData_comp_torusReduce

/-- info:
'LatticeGauge.exists_comp_torusReduce_eq_of_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_comp_torusReduce_eq_of_add

/-- info:
'LatticeGauge.mem_image_towerIndex_filter_torusReduce_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mem_image_towerIndex_filter_torusReduce_iff

/-- info:
'LatticeGauge.LargeField.pullbackMixedField' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.pullbackMixedField

/-- info:
'LatticeGauge.LargeField.extendRetained_pullbackMixedField' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.extendRetained_pullbackMixedField

/-- info:
'LatticeGauge.LargeField.mixedLink_pullbackMixedField' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mixedLink_pullbackMixedField

/-- info:
'LatticeGauge.LargeField.isMixedPlaquette_filter_torusReduce_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.isMixedPlaquette_filter_torusReduce_iff

/-- info:
'LatticeGauge.LargeField.mixedCurvatureSmall_pullbackMixedField_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mixedCurvatureSmall_pullbackMixedField_iff

/-- info:
'LatticeGauge.LargeField.mixedData_comp_torusReduce_eq_pullbackMixedField' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mixedData_comp_torusReduce_eq_pullbackMixedField

/-- info:
'LatticeGauge.mem_retainedBonds_filter_torusReduce_add_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mem_retainedBonds_filter_torusReduce_add_iff

/-- info:
'LatticeGauge.LargeField.mixedData_comp_add_eq_pullbackMixedField' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mixedData_comp_add_eq_pullbackMixedField

/-- info:
'LatticeGauge.LargeField.torusReduce_levelCenter' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.torusReduce_levelCenter

/-- info:
'LatticeGauge.LargeField.torusReduce_towerLift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.torusReduce_towerLift

/-- info:
'LatticeGauge.LargeField.truncatedDomains_filter_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.truncatedDomains_filter_torusReduce

/-- info:
'LatticeGauge.exists_mem_levelSites_towerLift_eq_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_mem_levelSites_towerLift_eq_add

/-- info:
'LatticeGauge.exists_towerIndex_mem_levelSites' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerIndex_mem_levelSites

/-- info:
'LatticeGauge.plaquetteDivergence_comp_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.plaquetteDivergence_comp_add

/-- info:
'LatticeGauge.mem_domainRegularSet_comp_add_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mem_domainRegularSet_comp_add_iff

/-- info:
'LatticeGauge.LargeField.domainWilsonAction_univ_comp_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.domainWilsonAction_univ_comp_add

/-- info:
'LatticeGauge.LargeField.pullbackMixedField_injective' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.pullbackMixedField_injective

/-- info:
'LatticeGauge.mixedData_gaugeTransform_eq_of_towerLift_eq_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mixedData_gaugeTransform_eq_of_towerLift_eq_one

end LatticeGauge
