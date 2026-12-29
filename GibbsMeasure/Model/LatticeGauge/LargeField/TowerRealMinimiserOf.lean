/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerRealMinimiser
public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentationOf
public import GibbsMeasure.Model.LatticeGauge.LargeField.LieMeanLocality
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataContinuity
public import GibbsMeasure.Model.LatticeGauge.LargeField.NestedMinimumExtended

/-!
# The real half of the tower condition (iv) for two-block-local one-step maps

T. Bałaban, CMP 109 (1987) 249, (1.16) and the first remark after (1.16), p. 262, with the
averaging operation a variable (`TowerRealMinimiser` is the case of the double-contour average
(0.4); coordinator ruling of 2026-11-15 on BAL-AVG, item 3: the carrier half of the faithful twin).
The proofs of `TowerRealMinimiser` read the one-step maps `A` at two places only: DATA-X (the mixed
data read the finest field only on the links meeting `Ω₀`), which holds for every two-block-local
family (`mixedData_congr_of_meets_of_twoBlock`), and the freezing of the links of layer `0` by the
data, which holds for every family (the average of the finest level is the field,
`finestAverage_self_apply_of_map`). No other property of the averages is used: no covariance, no
formula of the loops of (0.4).

* `torusSpecialUnitaryBlockAverageMap_apply_congr_of_twoBlock`,
  `torusSpecialUnitaryExtendedBlockAverageMap_apply_congr`: **the double-contour average (0.4) and
  the extended block average of [CA] (I:L828–842, the symmetrised average (0.12) on `S_c(ω)`) are
  two-block local**, at every tolerance and threshold (the Lie mean:
  `lieMeanExtendedBlockAverageMap_apply_congr`).
* `apply_eq_of_mixedData_eq_of_meets_of_layer_eq_zero_of_map`,
  `norm_plaquetteHolonomy_sub_one_le_of_isDomainMinimiser_of_map`,
  `towerBounds_of_isDomainMinimiser_of_map`: the minimiser lemmas of `TowerRealMinimiser` for the
  data by any one-step maps `A` (DATA-X for `A` a hypothesis).
* `towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiserOf`: **the real half of (iv) for
  two-block-local one-step maps**; at (0.4) it gives
  `towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiser` (the first `example`).
* `BalabanParameters.regularPairsInDomainsOf_of_forall_isAxialContinuationOf`: **reduction of CMP
  109 p. 262 for Bałaban's domains of two-block-local maps `T`** (`RegularPairsInDomainsOf`) to the
  continuation half of (iv) for `T`, the owed input (CMP 102b Proposition 9 with CMP 109 (1.17));
  at (0.4) it gives `regularPairsInDomains_of_forall_isAxialContinuation`, and it applies at the
  extended block average and at the Lie mean (the `example`s); witness
  `BalabanParameters.regularPairsInDomainsOf_zero` (depth `0`, every `T`).
-/

@[expose] public section

open Finset Filter Topology SimpleGraph
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### Two-block locality of the carrier's averages -/

section OneStep

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M : ℕ}
  [NeZero L] [NeZero M]

/-- **The extended block average of [CA] on a coarse link reads only the links with both end points
in the two blocks of the link** (I:L828–842), at every tolerance `r`, `ε` and threshold `ω`:
`S_c(ω)` reads the plaquettes with corners there (`mem_doubleBlockSmallSet_congr`); the symmetrised
average (0.12), the double-contour average (0.4), the domain of (0.4) and the straight transport
read only the links of (0.4) (`torusSpecialUnitaryBarycentricBlockAverageMap_apply_congr`,
`torusSpecialUnitaryBlockAverageMap_apply_congr`, `mem_blockAverageDomain_of_eqOn_readLinks`),
whose end points lie in the two blocks (`torusBlockIndex_mem_of_mem_blockAverageReadLinks`). -/
theorem torusSpecialUnitaryExtendedBlockAverageMap_apply_congr {r ε ω : ℝ}
    {c : LatticeLink (ι → ZMod M) ι}
    {U U' : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    (h : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      (torusBlockIndex L M l.site = c.site ∨
        torusBlockIndex L M l.site = c.site + Pi.single c.dir 1) →
      (torusBlockIndex L M (l.site + Pi.single l.dir 1) = c.site ∨
        torusBlockIndex L M (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      U l = U' l) :
    torusSpecialUnitaryExtendedBlockAverageMap r ε ω L M U c =
      torusSpecialUnitaryExtendedBlockAverageMap r ε ω L M U' c := by
  have hr : ∀ l ∈ blockAverageReadLinks L M c, U l = U' l := fun l hl ↦
    h l (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl).1
      (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl).2
  have hu : ∀ l ∈ blockAverageReadLinks L M c, toUnitaryField U l = toUnitaryField U' l :=
    fun l hl ↦ by simp only [toUnitaryField, hr l hl]
  have hS := mem_doubleBlockSmallSet_congr (ω := ω) h
  have hD : toUnitaryField U ∈ blockAverageDomain (A := Matrix n n ℂ) (Pi.single · 1) L
        (torusBlockCenter L M c.site) c.dir ↔
      toUnitaryField U' ∈ blockAverageDomain (A := Matrix n n ℂ) (Pi.single · 1) L
        (torusBlockCenter L M c.site) c.dir :=
    ⟨mem_blockAverageDomain_of_eqOn_readLinks hu,
      mem_blockAverageDomain_of_eqOn_readLinks fun l hl ↦ (hu l hl).symm⟩
  have hstr : pathHolonomy (Pi.single · 1) U (torusBlockCenter L M c.site)
      (List.replicate L (c.dir, true)) = pathHolonomy (Pi.single · 1) U'
        (torusBlockCenter L M c.site) (List.replicate L (c.dir, true)) :=
    pathHolonomy_congr fun l hl ↦ hr l (Or.inl hl)
  simp only [torusSpecialUnitaryExtendedBlockAverageMap]
  by_cases h₁ : U ∈ doubleBlockSmallSet n L M ω c
  · rw [ite_eq_left h₁, ite_eq_left (hS.1 h₁)]
    exact torusSpecialUnitaryBarycentricBlockAverageMap_apply_congr hr
  · rw [ite_eq_right h₁, ite_eq_right (mt hS.2 h₁)]
    by_cases h₂ : toUnitaryField U ∈ blockAverageDomain (A := Matrix n n ℂ) (Pi.single · 1) L
        (torusBlockCenter L M c.site) c.dir
    · rw [ite_eq_left h₂, ite_eq_left (hD.1 h₂)]
      exact torusSpecialUnitaryBlockAverageMap_apply_congr hr
    · rw [ite_eq_right h₂, ite_eq_right (mt hD.2 h₂)]
      exact hstr

end OneStep

namespace LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The double-contour average (0.4) is two-block local along the tower**, in the form of the
hypothesis of `mixedData_congr_of_meets_of_twoBlock`: on a coarse link `c` of level `j` it reads
only the links of level `j + 1` with both end points in the blocks of `c₋` and `c₊`
(`torusSpecialUnitaryBlockAverageMap_apply_congr`,
`torusBlockIndex_mem_of_mem_blockAverageReadLinks`). -/
theorem torusSpecialUnitaryBlockAverageMap_apply_congr_of_twoBlock (j : ℕ)
    (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1))
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
      (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
        torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
      (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
        torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
          c.site + Pi.single c.dir 1) → V l = V' l) :
    torusSpecialUnitaryBlockAverageMap L (towerSize L N j) V c =
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) V' c :=
  torusSpecialUnitaryBlockAverageMap_apply_congr fun l hl ↦
    h l (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl).1
      (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl).2

/-! ### The minimisers for the data by one-step maps of a field flat on `X` -/

section Minimiser

/-- **The data by any one-step maps freeze the links of layer `0` meeting `Ω 0`** (CMP 102b (3)
at `j = 0`): a link meeting `Ω 0` with both end points of layer `0` is a retained bond of the
finest level, on which the average by every family `A` is the field
(`finestAverage_self_apply_of_map`). At (0.4) it is
`apply_eq_of_mixedData_eq_of_meets_of_layer_eq_zero`. -/
theorem apply_eq_of_mixedData_eq_of_meets_of_layer_eq_zero_of_map
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    {U U' : LevelField ι n L N K}
    (h : (fun i b ↦ mixedData Ω U i b A) = fun i b ↦ mixedData Ω U' i b A)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))))
    (h0 : Multiscale.layer K Ω l.site = 0)
    (h0' : Multiscale.layer K Ω (l.target (Pi.single · 1)) = 0) : U l = U' l := by
  have hnin {x : ι → ZMod (towerSize L N K)} (hx : Multiscale.layer K Ω x = 0) :
      x ∉ levelInnerSites L N K Ω (Fin.last K) := by
    intro hin
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hin
    change Multiscale.layer K Ω (towerIndex L N K K y) = 0 at hx
    rw [towerIndex_self] at hx
    have := (Finset.mem_filter.1 hy).2
    simp only [Fin.val_last, Nat.sub_self, hx] at this
    omega
  have hmem : l ∈ retainedBonds L N K Ω (Fin.last K) := by
    rw [mem_retainedBonds]
    rcases hl with hl | hl
    · exact ⟨Or.inl (Finset.mem_image.2 ⟨l.site, Finset.mem_filter.2
        ⟨hl, by simp [h0]⟩, towerIndex_self _⟩), hnin h0, hnin h0'⟩
    · exact ⟨Or.inr (Finset.mem_image.2 ⟨l.target (Pi.single · 1), Finset.mem_filter.2
        ⟨hl, by simp [h0']⟩, towerIndex_self _⟩), hnin h0, hnin h0'⟩
  have h' := congrFun (congrFun h (Fin.last K)) ⟨l, hmem⟩
  change finestAverage L N K U l A = finestAverage L N K U' l A at h'
  rwa [finestAverage_self_apply_of_map, finestAverage_self_apply_of_map] at h'

/-- **A minimiser for the data by the one-step maps `A` of a field `δ`-flat on `X` is `C δ`-flat
on `X`**, `C = n |plaquettes| + 1`: `norm_plaquetteHolonomy_sub_one_le_of_isDomainMinimiser` with
the data and the minimiser of the maps `A`, under DATA-X for `A` (`hdata`). The competitor is `U`
on the links meeting `X` and the minimiser elsewhere; the data by `A` freeze the minimiser on the
links of layer `0` (`apply_eq_of_mixedData_eq_of_meets_of_layer_eq_zero_of_map`). -/
theorem norm_plaquetteHolonomy_sub_one_le_of_isDomainMinimiser_of_map [Nonempty n] {M : ℕ}
    {ε₀ ϱ δ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 4 ≤ ϱ) {Ξ : Set (ι → ZMod (towerSize L N K))}
    (hΩ0 : (Ω 0 : Set (ι → ZMod (towerSize L N K))) = Ξ)
    (hdata : ∀ V V' : LevelField ι n L N K, (∀ l, l.Meets (Pi.single · 1) Ξ → V l = V' l) →
      (fun i b ↦ mixedData Ω V i b A) = fun i b ↦ mixedData Ω V' i b A)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    (hU : ∀ l, U l ∈ specialUnitarySubgroup n) (hε₀ : 0 < ε₀) (hδ : 0 ≤ δ)
    (hUδ : PlaquettesNearOne (Pi.single · 1) Ξ δ (Unitary.toUnits ∘ U))
    (hδp : δ ≤ ε₀ * levelSpacing L K ^ 2)
    (hδl : Fintype.card ι * (2 * δ) < ε₀ * levelSpacing L K ^ 3)
    {V W : LevelField ι n L N K}
    (hV : ∀ l, l.Meets (Pi.single · 1) Ξ → toUnitaryLevelField V l = U l)
    (hW : IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
      (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω K (Ω 0 : Set (ι → ZMod (towerSize L N K)))
      (fun i b ↦ mixedData Ω V i b A) W A)
    {p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι}
    (hp : p.corners (Pi.single · 1) ⊆ Ξ) :
    ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
      (Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
        δ := by
  classical
  have hL : 1 ≤ L := NeZero.one_le
  -- the plaquettes of `U` contained in `Ξ`
  have hUp : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      q.corners (Pi.single · 1) ⊆ Ξ →
        ‖((plaquetteHolonomy (Pi.single · 1) U q : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖
          < δ := by
    intro q hq
    have h := hUδ q (LatticePlaquette.isOn_of_corners_subset hq)
    have e : plaquetteHolonomy (Pi.single · 1) (Unitary.toUnits ∘ U) q =
        Unitary.toUnits (plaquetteHolonomy (Pi.single · 1) U q) :=
      plaquetteHolonomy_toUnits (Pi.single · 1) U q
    rwa [e, Unitary.val_toUnits_apply] at h
  -- the competitor: `U` on the links meeting `Ξ`, `W` elsewhere
  let V' : LevelField ι n L N K := fun l ↦
    if l.Meets (Pi.single · 1) Ξ then (MonoidHom.mem_range.1 (hU l)).choose else W l
  have hV'U : ∀ l, l.Meets (Pi.single · 1) Ξ → toUnitaryLevelField V' l = U l := by
    intro l hl
    change Matrix.specialUnitaryGroup.toUnitary (V' l) = U l
    simp only [V', ite_eq_left hl]
    exact (MonoidHom.mem_range.1 (hU l)).choose_spec
  have hV'V : ∀ l, l.Meets (Pi.single · 1) Ξ → V' l = V l := fun l hl ↦
    Subtype.ext ((toUnitaryLevelField_eq_iff.1 (hV'U l hl)).trans
      (toUnitaryLevelField_eq_iff.1 (hV l hl)).symm)
  have hdW : (fun i b ↦ mixedData Ω W i b A) = fun i b ↦ mixedData Ω V i b A := hW.2.1
  have hdV' : (fun i b ↦ mixedData Ω V' i b A) = fun i b ↦ mixedData Ω V i b A :=
    hdata V' V hV'V
  have hfrozen : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      Multiscale.layer K Ω l.site = 0 → Multiscale.layer K Ω (l.target (Pi.single · 1)) = 0 →
        V' l = W l := by
    intro l h0 h0'
    by_cases hl : l.Meets (Pi.single · 1) Ξ
    · refine (hV'V l hl).trans ?_
      exact apply_eq_of_mixedData_eq_of_meets_of_layer_eq_zero_of_map hdW.symm
        (by rw [hΩ0]; exact hl) h0 h0'
    · simp only [V', ite_eq_right hl]
  have hlay : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∀ x ∈ q.corners (Pi.single · 1), Multiscale.layer K Ω x = 0) →
        ∀ l ∈ q.links (Pi.single · 1), toUnitaryLevelField V' l = toUnitaryLevelField W l :=
    fun q hq l hl ↦ congrArg Matrix.specialUnitaryGroup.toUnitary
      (hfrozen l (hq _ ⟨l, hl, Or.inl rfl⟩) (hq _ ⟨l, hl, Or.inr rfl⟩))
  -- a plaquette with a corner of positive layer lies in `Ξ`
  have hdeep : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ∀ y ∈ q.corners (Pi.single · 1), Multiscale.layer K Ω y ≠ 0 →
        q.corners (Pi.single · 1) ⊆ Ξ := by
    intro q y hy hy0 x hx
    rw [← hΩ0]
    refine mem_of_dist_le_of_layer_ne_zero hΩ hy0
      ((Nat.cast_le (α := ℝ).2 (dist_le_two_of_mem_corners hx hy)).trans ?_)
    norm_num
    linarith
  have hVU : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      q.corners (Pi.single · 1) ⊆ Ξ →
        plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField V') q =
          plaquetteHolonomy (Pi.single · 1) U q :=
    fun q hq ↦ plaquetteHolonomy_congr_of_isOn hV'U (LatticePlaquette.isOn_of_corners_subset hq)
  -- the competitor lies in the class (6)
  have hW1 := hW.1
  have hmem : V' ∈ (domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω
      K (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField := by
    refine Set.mem_preimage.2 ⟨fun q hq ↦ ?_, fun l hl ↦ ?_⟩
    · by_cases h : ∀ x ∈ q.corners (Pi.single · 1), Multiscale.layer K Ω x = 0
      · rw [plaquetteHolonomy_congr_of_links (hlay q h)]
        exact hW1.1 q hq
      · obtain ⟨y, hy, hy0⟩ : ∃ y ∈ q.corners (Pi.single · 1), Multiscale.layer K Ω y ≠ 0 := by
          by_contra hc
          exact h fun x hx ↦ by_contra fun hx0 ↦ hc ⟨x, hx, hx0⟩
        have hq' := hdeep q y hy hy0
        rw [hVU q hq']
        refine (hUp q hq').trans_le (hδp.trans ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (levelSpacing_nonneg L K)
          (levelSpacing_anti hL (plaquetteLayer_le _ K Ω q)) 2) hε₀.le
    · by_cases h : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          l ∈ q.links (Pi.single · 1) →
            ∀ x ∈ q.corners (Pi.single · 1), Multiscale.layer K Ω x = 0
      · rw [plaquetteDivergence_congr_of_links (Pi.single · 1) 1 fun q hq ↦ hlay q (h q hq)]
        exact hW1.2 l hl
      · obtain ⟨q, hlq, y, hy, hy0⟩ : ∃ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            l ∈ q.links (Pi.single · 1) ∧
              ∃ y ∈ q.corners (Pi.single · 1), Multiscale.layer K Ω y ≠ 0 := by
          by_contra hc
          exact h fun q hq x hx ↦ by_contra fun hx0 ↦ hc ⟨q, hq, x, hx, hx0⟩
        have hly := dist_le_two_of_mem_corners (⟨l, hlq, Or.inl rfl⟩ :
          l.site ∈ q.corners (Pi.single · 1)) hy
        have hin : ∀ r : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            r.Meets (Pi.single · 1) {l.site} → r.corners (Pi.single · 1) ⊆ Ξ := by
          intro r hr x hx
          obtain ⟨z, hz, hzl⟩ := LatticePlaquette.meets_iff_exists_mem_corners.1 hr
          rw [Set.mem_singleton_iff] at hzl
          subst hzl
          rw [← hΩ0]
          refine mem_of_dist_le_of_layer_ne_zero hΩ hy0 ?_
          have h1 := dist_le_two_of_mem_corners hx hz
          have h4 := (Multiscale.torus_connected (ι := ι) (n := towerSize L N K)).dist_triangle
            (u := x) (v := l.site) (w := y)
          have h5 : (addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y ≤ 4 := by omega
          refine (Nat.cast_le (α := ℝ).2 h5).trans ?_
          norm_num
          linarith
        have hb := norm_plaquetteDivergence_le_of_meets (Pi.single · 1) hδ
          (toUnitaryLevelField V') l fun r hr _ ↦ by
            rw [hVU r (hin r hr)]
            exact (hUp r (hin r hr)).le
        refine hb.trans_lt (hδl.trans_le ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (levelSpacing_nonneg L K)
          (levelSpacing_anti hL (linkLayer_le _ K Ω l)) 3) hε₀.le
  -- the action of the competitor on `Ω₀`
  have hact : domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))) V' ≤
      Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) * (δ ^ 2 / 2) := by
    unfold domainWilsonAction
    calc _ ≤ ∑ _q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, δ ^ 2 / 2 :=
          Finset.sum_le_sum fun q _ ↦ ?_
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    split_ifs with hq
    · rw [hΩ0] at hq
      rw [hVU q hq]
      refine (normalizedWilsonEnergy_le_norm_sub_one_sq _).trans ?_
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hUp q hq).le 2
      linarith
    · positivity
  have hmin : domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))) W ≤
      domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))) V' :=
    hW.2.2 V' hmem hdV'
  -- one plaquette of `W`
  have hp0 : p.corners (Pi.single · 1) ⊆ (Ω 0 : Set (ι → ZMod (towerSize L N K))) := by
    rw [hΩ0]
    exact hp
  have hle : normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p)
      ≤ domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))) W := by
    unfold domainWilsonAction
    refine le_trans ?_ (Finset.single_le_sum (fun q _ ↦ ?_) (Finset.mem_univ p))
    · rw [ite_eq_left hp0]
    · split_ifs
      exacts [normalizedWilsonEnergy_nonneg _, le_rfl]
  set E := normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p)
  set cP : ℝ := (Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) : ℝ)
  have hn : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hcP : (0 : ℝ) ≤ cP := Nat.cast_nonneg _
  have h1 := norm_sub_one_sq_le_normalizedWilsonEnergy
    (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p)
  have hE : E ≤ cP * (δ ^ 2 / 2) := (hle.trans hmin).trans hact
  have hx : Fintype.card n * cP ≤ (Fintype.card n * cP + 1) ^ 2 := by
    have := mul_nonneg hn hcP
    nlinarith
  have hsq : ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ^ 2 ≤ ((Fintype.card n * cP + 1) * δ) ^ 2 :=
    calc _ ≤ 2 * Fintype.card n * E := h1
      _ ≤ 2 * Fintype.card n * (cP * (δ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = (Fintype.card n * cP) * δ ^ 2 := by ring
      _ ≤ (Fintype.card n * cP + 1) ^ 2 * δ ^ 2 :=
          mul_le_mul_of_nonneg_right hx (sq_nonneg δ)
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by positivity) hδ) two_ne_zero).1 hsq

/-- **The bounds (1.16) on `Y` for the minimisers for the data by the one-step maps `A` of a field
flat on `X`**, for `Y` whose plaquettes lie in `X`, under DATA-X for `A`:
`towerBounds_of_isDomainMinimiser` with the data and the minimiser of the maps `A`
(`norm_plaquetteHolonomy_sub_one_le_of_isDomainMinimiser_of_map`, `norm_current_le_of_meets`). -/
theorem towerBounds_of_isDomainMinimiser_of_map [Nonempty n] {M : ℕ} {ε₀ ϱ δ ζ c₁ c₂ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 4 ≤ ϱ) {Ξ Y : Set (ι → ZMod (towerSize L N K))}
    (hΩ0 : (Ω 0 : Set (ι → ZMod (towerSize L N K))) = Ξ)
    (hdata : ∀ V V' : LevelField ι n L N K, (∀ l, l.Meets (Pi.single · 1) Ξ → V l = V' l) →
      (fun i b ↦ mixedData Ω V i b A) = fun i b ↦ mixedData Ω V' i b A)
    (hY : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, p.Meets (Pi.single · 1) Y →
      p.corners (Pi.single · 1) ⊆ Ξ)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    (hU : ∀ l, U l ∈ specialUnitarySubgroup n) (hε₀ : 0 < ε₀) (hδ : 0 ≤ δ)
    (hUδ : PlaquettesNearOne (Pi.single · 1) Ξ δ (Unitary.toUnits ∘ U))
    (hδp : δ ≤ ε₀ * levelSpacing L K ^ 2)
    (hδl : Fintype.card ι * (2 * δ) < ε₀ * levelSpacing L K ^ 3)
    {V W : LevelField ι n L N K}
    (hV : ∀ l, l.Meets (Pi.single · 1) Ξ → toUnitaryLevelField V l = U l)
    (hW : IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
      (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω K (Ω 0 : Set (ι → ZMod (towerSize L N K)))
      (fun i b ↦ mixedData Ω V i b A) W A)
    (hζ : 0 < ζ)
    (hc₁ : (Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
      δ < c₁)
    (hc₂ : (ζ ^ 3)⁻¹ * (Fintype.card ι * (2 * (‖Matrix.tracelessPartCLM n‖ *
      ((Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
        δ)))) < c₂) :
    TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM n) ζ c₁ c₂ Y
      (fun l ↦ Unitary.toUnits (toUnitaryLevelField W l)) := by
  have key : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, p.Meets (Pi.single · 1) Y →
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
        (Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
          δ :=
    fun p hp ↦ norm_plaquetteHolonomy_sub_one_le_of_isDomainMinimiser_of_map hΩ hϱ hΩ0 hdata hU
      hε₀ hδ hUδ hδp hδl hV hW (hY p hp)
  refine ⟨fun p hp ↦ ?_, fun l hl ↦ ?_⟩
  · rw [plaquetteHolonomy_toUnits, Unitary.val_toUnits_apply]
    exact (key p hp).trans_lt hc₁
  · have e : (fun l ↦ Unitary.toUnits (toUnitaryLevelField W l)) =
        Unitary.toUnits ∘ toUnitaryLevelField W := rfl
    rw [e, current_toUnits]
    refine (norm_current_le_of_meets (Pi.single · 1) (Matrix.tracelessPartCLM n) hζ
      (mul_nonneg (by positivity) hδ) (toUnitaryLevelField W) l fun p h1 h2 ↦ key p ?_).trans_lt
      hc₂
    rcases hl with hl | hl
    · exact h1.mono (Set.singleton_subset_iff.2 hl)
    · exact h2.mono (Set.singleton_subset_iff.2 hl)

end Minimiser

/-! ### The real half of the tower condition (iv) for two-block-local maps -/

section Real

/-- **The real half of the tower condition (iv) for two-block-local one-step maps** (CMP 109
(1.16), "the same bounds hold for `U`", with the averaging operation `A`; on a fixed torus): at a
decomposition `𝐔 = exp (i ξ A′) U` satisfying (i)–(iii) on `X` with a radius `α₀′` small enough for
the torus (the smallness conditions of
`towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiser`), for separation `ϱ ≥ max(L, 4)`
and big blocks `M₁` dividing the cubes `M L^j`, on every level `m ≤ K` every real axial minimiser
of the maps `A` (`IsDomainAxialMinimiserOf`) on the maximal subsequence `{Ω₀, …, Ω_m}` of `X` with
the data by `A` of a field equal to `U` on the links meeting `X` satisfies the bounds (1.16) on
`X̃^{-2}`, whenever each `A j` on a coarse link reads only the links with both end points in the
two blocks of the link (`hA`, DATA-X through `mixedData_congr_of_meets_of_twoBlock`). -/
theorem towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiserOf [Nonempty n]
    {ε₀ ϱ α₀ α₀' α₁' γ₀ b : ℝ} {M₁ M j m s : ℕ}
    {Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    (hε₀ : 0 < ε₀) (hϱL : (L : ℝ) ≤ ϱ) (hϱ : 4 ≤ ϱ) (hM : M₁ ∣ M * L ^ j) (hmK : m ≤ K)
    (hα₀' : 0 ≤ α₀') (h1 : α₀' ≤ ε₀ * levelSpacing L K ^ 2)
    (h2 : Fintype.card ι * (2 * α₀') < ε₀ * levelSpacing L K ^ 3)
    (h3 : (Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
      α₀' < α₀)
    (h4 : (L : ℝ) ^ K * (Fintype.card ι * (2 * (‖Matrix.tracelessPartCLM n‖ *
      ((Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
        α₀')))) < α₀)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    {A' : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ}
    {P : ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ)}
    (hd : IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup n)
      (isClosed_specialUnitarySubgroup n) (domainSites (towerSize L N K) M L j Xc)
      (levelSpacing L j) α₀' α₁' γ₀ s b U A' P)
    {V W : LevelField ι n L N K}
    (hV : ∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) →
      toUnitaryLevelField V l = U l)
    (hW : IsDomainAxialMinimiserOf ε₀
      (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m)
      (fun i b ↦ mixedData
        (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m) V i b A)
      W A) :
    TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM n) (levelSpacing L m)
      (α₀ * levelSpacing L j ^ 2) (α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
      (cubeSites (M * L ^ j) (cubeCount (towerSize L N K) M L j)
        (cubeInterior 2 (Xc : Set (ι → ZMod (cubeCount (towerSize L N K) M L j)))))
      (fun l ↦ Unitary.toUnits (toUnitaryLevelField W l)) := by
  set Ξ := domainSites (towerSize L N K) M L j Xc with hΞdef
  have hΞ : ∀ x y : ι → ZMod (towerSize L N K), (∀ μ, (x μ).val / M₁ = (y μ).val / M₁) →
      x ∈ Ξ → y ∈ Ξ := by
    obtain ⟨c, hc⟩ := hM
    intro x y hxy hx
    have hidx : cubeIndex (M * L ^ j) (cubeCount (towerSize L N K) M L j) y =
        cubeIndex (M * L ^ j) (cubeCount (towerSize L N K) M L j) x := by
      funext μ
      simp only [cubeIndex, hc, ← Nat.div_div_eq_div_mul, hxy μ]
    change cubeIndex (M * L ^ j) (cubeCount (towerSize L N K) M L j) y ∈
      (Xc : Set (ι → ZMod (cubeCount (towerSize L N K) M L j)))
    rw [hidx]
    exact hx
  have hϱ0 : 0 ≤ ϱ := by linarith
  have hΩ : IsDomainSequence L N K M₁ ϱ (maximalDomainsUpTo L N K M₁ ϱ Ξ m) :=
    isDomainSequence_maximalDomainsUpTo hϱ0 hΞ
  have hL1 : 1 ≤ L := NeZero.one_le
  have hξ : 0 < levelSpacing L j := levelSpacing_pos (NeZero.pos L) j
  have hξ1 : levelSpacing L j ≤ 1 := by
    have h := levelSpacing_anti hL1 (Nat.zero_le j)
    simpa [levelSpacing] using h
  have hξ2 : levelSpacing L j ^ 2 ≤ 1 := pow_le_one₀ hξ.le hξ1
  have hδ : 0 ≤ α₀' * levelSpacing L j ^ 2 := mul_nonneg hα₀' (sq_nonneg _)
  have hδ1 : α₀' * levelSpacing L j ^ 2 ≤ α₀' := mul_le_of_le_one_right hα₀' hξ2
  refine towerBounds_of_isDomainMinimiser_of_map hΩ hϱ (coe_maximalDomainsUpTo_zero M₁ ϱ Ξ m)
    (fun V V' h ↦ mixedData_congr_of_meets_of_twoBlock hΩ hϱL hA fun l hl ↦
      h l (by rwa [coe_maximalDomainsUpTo_zero] at hl))
    (fun p hp ↦ LatticePlaquette.corners_subset_cubeSites_of_meets
      (hp.mono (cubeSites_mono _ _ (cubeInterior_anti (by norm_num) _))))
    hd.1 hε₀ hδ hd.2.2.1.1 (hδ1.trans h1) ?_ hV hW.1 (levelSpacing_pos (NeZero.pos L) m) ?_ ?_
  · refine lt_of_le_of_lt ?_ h2
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ1 zero_le_two)
      (Nat.cast_nonneg _)
  · have := mul_lt_mul_of_pos_right h3 (pow_pos hξ 2)
    linarith
  · convert current_lt_of_pow_mul_lt hL1 hmK (by positivity) hξ h4 using 2
    ring

/-- At the double-contour average (0.4) (two-block local,
`torusSpecialUnitaryBlockAverageMap_apply_congr_of_twoBlock`; `rfl` bridge
`isDomainAxialMinimiserOf_torusSpecialUnitaryBlockAverageMap`),
`towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiserOf` is
`towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiser`, statement for statement. -/
example [Nonempty n]
    {ε₀ ϱ α₀ α₀' α₁' γ₀ b : ℝ} {M₁ M j m s : ℕ}
    {Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))}
    (hε₀ : 0 < ε₀) (hϱL : (L : ℝ) ≤ ϱ) (hϱ : 4 ≤ ϱ) (hM : M₁ ∣ M * L ^ j) (hmK : m ≤ K)
    (hα₀' : 0 ≤ α₀') (h1 : α₀' ≤ ε₀ * levelSpacing L K ^ 2)
    (h2 : Fintype.card ι * (2 * α₀') < ε₀ * levelSpacing L K ^ 3)
    (h3 : (Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
      α₀' < α₀)
    (h4 : (L : ℝ) ^ K * (Fintype.card ι * (2 * (‖Matrix.tracelessPartCLM n‖ *
      ((Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
        α₀')))) < α₀)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    {A' : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ}
    {P : ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ)}
    (hd : IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup n)
      (isClosed_specialUnitarySubgroup n) (domainSites (towerSize L N K) M L j Xc)
      (levelSpacing L j) α₀' α₁' γ₀ s b U A' P)
    {V W : LevelField ι n L N K}
    (hV : ∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) →
      toUnitaryLevelField V l = U l)
    (hW : IsDomainAxialMinimiser ε₀
      (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m)
      (mixedData (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m) V)
      W) :
    TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM n) (levelSpacing L m)
      (α₀ * levelSpacing L j ^ 2) (α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
      (cubeSites (M * L ^ j) (cubeCount (towerSize L N K) M L j)
        (cubeInterior 2 (Xc : Set (ι → ZMod (cubeCount (towerSize L N K) M L j)))))
      (fun l ↦ Unitary.toUnits (toUnitaryLevelField W l)) :=
  towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiserOf
    (A := fun j (U : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U)
    torusSpecialUnitaryBlockAverageMap_apply_congr_of_twoBlock hε₀ hϱL hϱ hM hmK hα₀' h1 h2 h3 h4
    hd hV hW

end Real

end LargeField

/-! ### Reduction of CMP 109 p. 262 for the domains of two-block-local maps -/

namespace BalabanParameters

/-- **Reduction of CMP 109 p. 262 for Bałaban's domains of the one-step maps `T`**
(`RegularPairsInDomainsOf`: the regular pairs at smaller radii lie in the spaces whose tower
condition (iv) is read through `T`, on the levels `j ≤ p` of the torus `(ℤ/2L^p)⁴`) **to the
continuation half of (iv) for `T`** (`hb`, the owed input: for all small `α₀′`, at every
decomposition satisfying (i)–(iii) at `α₀′, α₁′` on a level `j ≤ p`, every analytic continuation
`U_m(V)` of the maps `T` along the twist tube, `IsAxialContinuationOf … T`, satisfies the bounds
(1.16) at the twist `A′`; CMP 102b Proposition 9 with CMP 109 (1.17)), whenever each `T j` on a
coarse link reads only the links with both end points in the two blocks of the link (`hT`). The
real half is proved (`towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiserOf`). The
hypotheses on the constants are those of `regularPairsInDomains_of_forall_isAxialContinuation`. -/
theorem regularPairsInDomainsOf_of_forall_isAxialContinuationOf (𝔭 : BalabanParameters)
    {N L p : ℕ} [NeZero L] [NeZero N]
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    (hT : ∀ j (c : LatticeLink (Fin 4 → ZMod (towerSize L 2 j)) (Fin 4))
      (V V' : LevelField (Fin 4) (Fin N) L 2 (j + 1)),
      (∀ l : LatticeLink (Fin 4 → ZMod (towerSize L 2 (j + 1))) (Fin 4),
        (torusBlockIndex L (towerSize L 2 j) l.site = c.site ∨
          torusBlockIndex L (towerSize L 2 j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L 2 j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L 2 j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → T j V c = T j V' c)
    (hε₀ : 0 < 𝔭.ε₀) (hα₀ : 0 < 𝔭.α₀)
    (hcG : 0 ≤ 𝔭.cubeGauge) (hϱL : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁') (hϱ : 4 ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') {α₁' : ℝ} (hα₁' : 0 < α₁') (hα₁ : α₁' ≤ 𝔭.α₁)
    (hb : ∀ᶠ α₀' in 𝓝[>] (0 : ℝ), ∀ j ≤ p,
      ∀ (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
          unitary (Matrix (Fin N) (Fin N) ℂ))
        (A' : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
        (P : ConfigPair (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ)),
        IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup (Fin N))
          (isClosed_specialUnitarySubgroup (Fin N))
          (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) (levelSpacing L j) α₀' α₁' α₀'
          (𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀') U A' P →
        ∀ m, 1 ≤ m → m ≤ j → ∀ F, LargeField.IsAxialContinuationOf 𝔭.ε₀ (levelSpacing L j)
          (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m) U
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc)) F T →
        TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) (levelSpacing L m)
          (𝔭.α₀ * levelSpacing L j ^ 2) (𝔭.α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
          (cubeSites (L ^ 𝔭.m' * L ^ j) (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)
            (cubeInterior 2
              (Xc : Set (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))))
          (F (twistParam (Pi.single · 1) (tracelessSubmodule (Fin N))
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) A'))) :
    𝔭.RegularPairsInDomainsOf N L p T := by
  have hC1 : 1 ≤ (Fintype.card (Fin N) *
      Fintype.card (LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4)) + 1 : ℝ) := by
    have : (0 : ℝ) ≤ Fintype.card (Fin N) *
        Fintype.card (LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4)) := by positivity
    linarith
  have hs : 0 < levelSpacing L p := levelSpacing_pos (NeZero.pos L) p
  obtain ⟨α₀', hb', hpos, h1, h2, h3, h4⟩ := (hb.and (eventually_mem_nhdsWithin.and
    ((LargeField.eventually_mul_lt_of_pos (A := 1) (by positivity :
      0 < 𝔭.ε₀ * levelSpacing L p ^ 2)).and
    ((LargeField.eventually_mul_lt_of_pos (A := Fintype.card (Fin 4) * 2) (by positivity :
      0 < 𝔭.ε₀ * levelSpacing L p ^ 3)).and
    ((LargeField.eventually_mul_lt_of_pos (A := (Fintype.card (Fin N) *
      Fintype.card (LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4)) + 1 : ℝ)) hα₀).and
    (LargeField.eventually_mul_lt_of_pos (A := (L : ℝ) ^ p * (Fintype.card (Fin 4) *
      (2 * (‖Matrix.tracelessPartCLM (Fin N)‖ * (Fintype.card (Fin N) *
        Fintype.card (LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4)) + 1 : ℝ)))))
      hα₀)))))).exists
  have hpos' : 0 < α₀' := hpos
  have hle : α₀' ≤ 𝔭.α₀ := by
    have := le_mul_of_one_le_left hpos'.le hC1
    linarith
  refine ⟨α₀', α₁', hpos', hα₁', fun j hj Xc P hP ↦ ?_⟩
  obtain ⟨u, hu, U, A', hd⟩ := hP
  unfold analyticityDomainsOf
  rw [Nat.cast_pow]
  have hbb : 𝔭.cubeGauge * L * (L : ℝ) ^ 𝔭.m' * α₀' ≤ 𝔭.cubeGauge * L * (L : ℝ) ^ 𝔭.m' * 𝔭.α₀ :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  refine ⟨u, hu, U, A', hd.mono subset_rfl hle hα₁ hle le_rfl hbb, fun m hm1 hmj ↦
    ⟨fun F hF ↦ hb' j hj Xc U A' _ hd m hm1 hmj F hF, fun V hV W hW ↦ ?_⟩⟩
  have hM : L ^ 𝔭.m₁' ∣ L ^ 𝔭.m' * L ^ j := (pow_dvd_pow L hm₁).trans (dvd_mul_right _ _)
  refine LargeField.towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiserOf hT hε₀ hϱL
    hϱ hM (hmj.trans hj) hpos'.le (by linarith) (by linarith) (by linarith) ?_ hd hV hW
  linarith

/-- **Witness of `RegularPairsInDomainsOf`** for every family `T` (the owed input `hb` of
`regularPairsInDomainsOf_of_forall_isAxialContinuationOf` is vacuous at `p = 0`): on the torus of
depth `0` the tower condition (iv) has no level `1 ≤ m ≤ j`. -/
theorem regularPairsInDomainsOf_zero (𝔭 : BalabanParameters) {N L : ℕ} [NeZero L]
    (hα₀ : 0 < 𝔭.α₀) (hα₁ : 0 < 𝔭.α₁)
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    𝔭.RegularPairsInDomainsOf N L 0 T := by
  refine ⟨𝔭.α₀, 𝔭.α₁, hα₀, hα₁, fun j hj Xc P hP ↦ ?_⟩
  obtain rfl : j = 0 := Nat.le_zero.1 hj
  obtain ⟨u, hu, U, A', hd⟩ := hP
  unfold analyticityDomainsOf
  rw [Nat.cast_pow]
  exact ⟨u, hu, U, A', hd, fun m hm1 hmj ↦ absurd (hm1.trans hmj) (by omega)⟩

/-- At the double-contour average (0.4), `regularPairsInDomainsOf_of_forall_isAxialContinuationOf`
is `regularPairsInDomains_of_forall_isAxialContinuation`, statement for statement (the `rfl`
bridges `regularPairsInDomainsOf_torusSpecialUnitaryBlockAverageMap`,
`LargeField.isAxialContinuationOf_torusSpecialUnitaryBlockAverageMap`). -/
example (𝔭 : BalabanParameters)
    {N L p : ℕ} [NeZero L] [NeZero N] (hε₀ : 0 < 𝔭.ε₀) (hα₀ : 0 < 𝔭.α₀)
    (hcG : 0 ≤ 𝔭.cubeGauge) (hϱL : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁') (hϱ : 4 ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') {α₁' : ℝ} (hα₁' : 0 < α₁') (hα₁ : α₁' ≤ 𝔭.α₁)
    (hb : ∀ᶠ α₀' in 𝓝[>] (0 : ℝ), ∀ j ≤ p,
      ∀ (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
          unitary (Matrix (Fin N) (Fin N) ℂ))
        (A' : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
        (P : ConfigPair (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ)),
        IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup (Fin N))
          (isClosed_specialUnitarySubgroup (Fin N))
          (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) (levelSpacing L j) α₀' α₁' α₀'
          (𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀') U A' P →
        ∀ m, 1 ≤ m → m ≤ j → ∀ F, LargeField.IsAxialContinuation 𝔭.ε₀ (levelSpacing L j)
          (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m) U
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc)) F →
        TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) (levelSpacing L m)
          (𝔭.α₀ * levelSpacing L j ^ 2) (𝔭.α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
          (cubeSites (L ^ 𝔭.m' * L ^ j) (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)
            (cubeInterior 2
              (Xc : Set (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))))
          (F (twistParam (Pi.single · 1) (tracelessSubmodule (Fin N))
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) A'))) :
    𝔭.RegularPairsInDomains N L p :=
  𝔭.regularPairsInDomainsOf_of_forall_isAxialContinuationOf
    (T := fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U)
    LargeField.torusSpecialUnitaryBlockAverageMap_apply_congr_of_twoBlock hε₀ hα₀ hcG hϱL hϱ hm₁
    hα₁' hα₁ hb

/-- The two-block locality of the one-step maps at [CA]'s extended block average at every
tolerance and threshold (the maps of the steps of lgt's leaf) and at the Lie mean, in the form of
the hypothesis `hT` of `regularPairsInDomainsOf_of_forall_isAxialContinuationOf`. -/
example {N L : ℕ} [NeZero L] (r ε ω ω' : ℝ) :
    (∀ j (c : LatticeLink (Fin 4 → ZMod (towerSize L 2 j)) (Fin 4))
      (V V' : LevelField (Fin 4) (Fin N) L 2 (j + 1)),
      (∀ l : LatticeLink (Fin 4 → ZMod (towerSize L 2 (j + 1))) (Fin 4),
        (torusBlockIndex L (towerSize L 2 j) l.site = c.site ∨
          torusBlockIndex L (towerSize L 2 j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L 2 j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L 2 j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) →
      torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L 2 j) V c =
        torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L 2 j) V' c) ∧
    (∀ j (c : LatticeLink (Fin 4 → ZMod (towerSize L 2 j)) (Fin 4))
      (V V' : LevelField (Fin 4) (Fin N) L 2 (j + 1)),
      (∀ l : LatticeLink (Fin 4 → ZMod (towerSize L 2 (j + 1))) (Fin 4),
        (torusBlockIndex L (towerSize L 2 j) l.site = c.site ∨
          torusBlockIndex L (towerSize L 2 j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L 2 j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L 2 j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) →
      lieMeanExtendedBlockAverageMap ω' L (towerSize L 2 j) V c =
        lieMeanExtendedBlockAverageMap ω' L (towerSize L 2 j) V' c) :=
  ⟨fun j _ _ _ h ↦ torusSpecialUnitaryExtendedBlockAverageMap_apply_congr (M := towerSize L 2 j) h,
    fun j _ _ _ h ↦ lieMeanExtendedBlockAverageMap_apply_congr (N := towerSize L 2 j) h⟩

end BalabanParameters

end LatticeGauge
