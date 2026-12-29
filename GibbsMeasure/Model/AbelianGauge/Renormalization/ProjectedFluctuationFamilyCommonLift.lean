/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FirstLocalizationPhoton

/-!
# The projected photon family at an admissible common lift, at the levels `k ≥ 1`

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13254: "Give its common photon
coordinates values in the prescribed box, its contained parameter cubes common values in their
polydiscs, and all others zero. For the photon composition `H_k^ph(s') C C_k^{1/2}(s') ζ` …
All lie in `N(Ũ)`, so the entire composition agrees there." The reference torus carries the
projection `projectedFluctuationFamily` of the top torus's own weakened photon family
(l.12953–12967), so the composition of the smaller torus at a link is the top field at the
periodic coordinates and parameters (`weakenedBasisFluctuation_comp_eq_projectedFluctuationFamily`),
and the comparison with the top field at the single-copy coordinates and parameters is the
component restriction of the top torus (`weakenedBasisFluctuation_apply_congr_of_weakeningCells`,
eq:rgnl-restricted-photon l.11620–11633) with the separation of the period copies
(`Polymer.weakeningCells_subset_image_latticeProj_of_adj`, l.13150–13153). These are the level
`k ≥ 1` forms of `projectedFluctuationFamily_levelZero_apply_eq_of_component`,
`projectedFluctuationFamily_levelZero_apply_eq_of_admissible`
(`Renormalization/LevelZeroProjectedFirstFamily`, `…Admissible`); the links are read at the cubes
of side `L^k M` of the level-`k` torus.

* `projectedFluctuationFamily_apply_eq_of_component`: the projection, read at the reduction of a
  top link, is the top family at single-copy parameters and at coordinates agreeing over the
  active root cubes, under the component premises.
* `projectedFluctuationFamily_apply_eq_of_admissible`: the same at parameters vanishing off an
  admissible `Ỹ` on each torus with common values on the copy; the component premises are
  derived.
* `projectedFluctuationFamily_apply_eq_vertex`: the same at a localization vertex
  `vertex P₀ + ∑_{j ∈ Q} e_j` of the smaller torus and the vertex of the lifted parameters
  (`Polymer.paramCopyLift`) of the top torus.

NARROWER THAN THE PRINT, said first: the photon family only, and the projection of the top
torus's own family `weakenedBasisFluctuation` only. The three proofs read that family through
`weakenedBasisFluctuation_comp_eq_projectedFluctuationFamily`,
`weakenedBasisFluctuation_apply_congr_of_weakeningCells` and
`dependsOn_weakenedBasisFluctuation`; no statement is made or proved here for the projection of
another family of `IsWeakenedFluctuationFamily`. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra Localization LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction OddCover Polymer

variable {L M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K'']

/-- **The projection of the top's own photon family at the reduction of a top link, at the levels
`k ≥ 1`** (QED3.tex 31a47c5 l.12953–12967 and l.13150–13158): for odd `L > 1`, odd `M`, `K''`,
`K' ∣ K''`, `L ∣ M` and `k ≥ 1`, let the photon parameters of the top parameters `t` be those of
`t₁` pulled back to every period copy, and let the top parameters `t₂` satisfy the component
premises of the restriction against `t`: a parameter set `Y` closed under the parameters active
at `t` or `t₂` with a cell equal or wall-adjacent to a cell of `Y`, `t = t₂` on `Y`, every active
parameter with a cell at or next to a cube of `Xc` in `Y`, and the cubes of `D` in `Xc` or in a
cell of `Y`. If the pulled-back coordinates `z₁ ∘ ρ` agree with `z₂` at every coordinate whose
sites lie over the cubes `R` of the active root parameters of `t₂`, then the projection at
`(z₁, t₁)` read at the reduction of a top link with an end in a cube (of side `L^k M`) of `D` is
the top family at `(z₂, t₂)` at that link. The level `k ≥ 1` form of
`projectedFluctuationFamily_levelZero_apply_eq_of_component`. -/
theorem projectedFluctuationFamily_apply_eq_of_component (hL : Odd L) (hL1 : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (hM : Odd M) (hK'' : Odd K'') (h : K' ∣ K'') (hLM : L ∣ M) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (z₂ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ)
    (t₁ : (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))) → ℂ)
    {t t₂ : (((Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'')) ⊕ (Fin 3 → ZMod (L * K''))) → ℂ}
    (ht : ∀ i, t (.inl i) = t₁ (.inl (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h) i)))
    {Xc : Finset (Fin 3 → ZMod (L * K''))}
    {Y : Finset (((Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'')) ⊕ (Fin 3 → ZMod (L * K'')))}
    (hc : ∀ q ∈ Y, ∀ q', (∃ u ∈ weakeningCells L q, ∃ v ∈ weakeningCells L q',
      u = v ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K''))).Adj u v) →
        t q' ≠ 0 ∨ t₂ q' ≠ 0 → q' ∈ Y)
    (ha : ∀ q ∈ Y, t q = t₂ q)
    (hat : ∀ q, t q ≠ 0 ∨ t₂ q ≠ 0 → (∃ u ∈ weakeningCells L q, ∃ x ∈ Xc,
      u = x ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K''))).Adj u x) → q ∈ Y)
    {D : Finset (Fin 3 → ZMod (L * K''))}
    (hD : ∀ d ∈ D, d ∈ Xc ∨ ∃ q ∈ Y, d ∈ weakeningCells L q)
    {R : Finset (Fin 3 → ZMod (L * K''))}
    (hR : ∀ c, t₂ (.inl (.inr c)) ≠ 0 → ∀ y, InParamCube L c y → y ∈ R)
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ, cubeIndex M (L * K'') x ∈ R) →
      z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ)
    (l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3))
    (hl : cubeIndex (L ^ k * M) (L * K'') l.site ∈ D ∨
      cubeIndex (L ^ k * M) (L * K'') (l.site + Pi.single l.dir 1) ∈ D) :
    projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE)
        z₁ (fun i ↦ t₁ (.inl i))
        ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L
          (mul_dvd_mul_left M h))) l.site, l.dir⟩ =
      weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE z₂ (fun i ↦ t₂ (.inl i)) l := by
  have e₁ := congrFun (weakenedBasisFluctuation_comp_eq_projectedFluctuationFamily (k := k) hL hM
    hK'' h bE z₁ fun i ↦ t₁ (.inl i)) l
  have e₂ := weakenedBasisFluctuation_apply_congr_of_weakeningCells (M := M) (K' := K'') hL hL1
    hk hLM bE (fun Υ ↦ z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ)) hc ha hat hD l hl
  have e₃ := dependsOn_weakenedBasisFluctuation (ι := Fin 3) (n := L ^ k) (N := M * K'')
    (M := M) (K := L * K'') (M' := M) (K' := K'') (n' := L * K'') hL rfl (by ring)
    (NeZero.pos M) k bE (σ' := fun i ↦ t₂ (.inl i)) hR
  calc _ = weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE
        (fun Υ ↦ z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
        (fun i ↦ t₁ (.inl (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
          (torusReduce (Fin 3) h) i))) l := e₁.symm
    _ = weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE
        (fun Υ ↦ z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
        (fun i ↦ t (.inl i)) l :=
      congrArg (fun σ ↦ weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE
        (fun Υ ↦ z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ)) σ l) (funext ht).symm
    _ = weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE
        (fun Υ ↦ z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
        (fun i ↦ t₂ (.inl i)) l := e₂
    _ = _ := congrFun (@e₃ (fun Υ ↦ z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ)) z₂
        fun Υ hΥ ↦ hz Υ hΥ) l

/-- **The projection of the top's own photon family at an admissible common lift, at the levels
`k ≥ 1`** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13254;
prop:rgcov-supported-rows l.13115–13116, proof l.13146–13158): let the cubes `Ỹ ⊆ ℤ³` span with
margin `2L + 1` below the side `L K'` of the smaller torus of cubes, let the parameters `t₁` of
the smaller torus vanish except on parameters with their cells in the reduction of `Ỹ`, the
parameters `t₂` of the top torus except on parameters with their cells in the copy of `Ỹ`, with
common values on the copy, and let the pulled-back coordinates `z₁ ∘ ρ` agree with `z₂` over the
copy. Then for odd `L > 1`, odd `M`, `K''`, `L ∣ M` and `k ≥ 1`, the projection at `(z₁, t₁)`
read at the reduction of a top link with an end in a cube (of side `L^k M`) of the copy is the
top family at `(z₂, t₂)` at that link. The component premises of
`projectedFluctuationFamily_apply_eq_of_component` hold at the parameters with cells in the copy,
by `weakeningCells_subset_image_latticeProj_of_adj`. The level `k ≥ 1` form of
`projectedFluctuationFamily_levelZero_apply_eq_of_admissible`. -/
theorem projectedFluctuationFamily_apply_eq_of_admissible (hL : Odd L) (hL1 : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (hM : Odd M) (hK'' : Odd K'') (h : K' ∣ K'') (hLM : L ∣ M) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (z₂ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ)
    {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {t₁ : (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))) → ℂ}
    {t₂ : (((Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'')) ⊕ (Fin 3 → ZMod (L * K''))) → ℂ}
    (hzero₁ : ∀ q, t₁ q ≠ 0 → weakeningCells L q ⊆ Yt.image (latticeProj (L * K')))
    (hzero₂ : ∀ q, t₂ q ≠ 0 → weakeningCells L q ⊆ Yt.image (latticeProj (L * K'')))
    (hcom : ∀ q, weakeningCells L q ⊆ Yt.image (latticeProj (L * K'')) →
      t₁ (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
        (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) q) = t₂ q)
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ,
        cubeIndex M (L * K'') x ∈ Yt.image (latticeProj (L * K''))) →
      z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ)
    (l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3))
    (hl : cubeIndex (L ^ k * M) (L * K'') l.site ∈ Yt.image (latticeProj (L * K'')) ∨
      cubeIndex (L ^ k * M) (L * K'') (l.site + Pi.single l.dir 1) ∈
        Yt.image (latticeProj (L * K''))) :
    projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE)
        z₁ (fun i ↦ t₁ (.inl i))
        ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L
          (mul_dvd_mul_left M h))) l.site, l.dir⟩ =
      weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE z₂ (fun i ↦ t₂ (.inl i)) l := by
  have hsep : ∀ q, (∃ u ∈ weakeningCells L q, ∃ c ∈ Yt.image (latticeProj (L * K'')),
      u = c ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K''))).Adj u c) →
      t₁ (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
        (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) q) ≠ 0 ∨
        t₂ q ≠ 0 → weakeningCells L q ⊆ Yt.image (latticeProj (L * K'')) := by
    rintro q ⟨u, hu, c, hc, huc⟩ (hne | hne)
    · exact weakeningCells_subset_image_latticeProj_of_adj h hadm (hzero₁ _ hne) hu hc huc
    · exact hzero₂ q hne
  refine projectedFluctuationFamily_apply_eq_of_component hL hL1 hk hM hK'' h hLM bE z₁ z₂ t₁
    (t := fun q ↦ t₁ (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) q)) (t₂ := t₂)
    (fun i ↦ rfl) (Xc := Yt.image (latticeProj (L * K'')))
    (Y := univ.filter fun q ↦ weakeningCells L q ⊆ Yt.image (latticeProj (L * K'')))
    (fun q hq q' ⟨u, hu, v, hv, huv⟩ hne ↦ mem_filter.2 ⟨mem_univ _,
      hsep q' ⟨v, hv, u, (mem_filter.1 hq).2 hu, huv.imp Eq.symm fun ha ↦ ha.symm⟩ hne⟩)
    (fun q hq ↦ hcom q (mem_filter.1 hq).2)
    (fun q hne hux ↦ mem_filter.2 ⟨mem_univ _, hsep q hux hne⟩)
    (D := Yt.image (latticeProj (L * K''))) (fun d hd ↦ .inl hd)
    (R := Yt.image (latticeProj (L * K''))) (fun c hc y hy ↦ hzero₂ _ hc ?_) hz l hl
  simp only [weakeningCells, mem_filter, mem_univ, true_and]
  exact hy

/-- **The projection of the top's own photon family at a localization vertex and at its lift, at
the levels `k ≥ 1`** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13254, at the
indicator vertices of eq:rgnl-finite-difference l.11435–11441 and the common parameter values of
prop:rgcov-supported-rows l.13115–13116): let `Ỹ ⊆ ℤ³` span with margin `2L + 1` below the side
`L K'` of the smaller torus of cubes and let the parameters of `P₀ ∪ Q` have their cells in the
reduction of `Ỹ`. Under the coordinate hypothesis of
`projectedFluctuationFamily_apply_eq_of_admissible`, the projection at
`vertex P₀ + ∑_{j ∈ Q} e_j`, read at the reduction of a top link with an end in a cube of the
copy, is the top family at the vertex of the lifted parameters
`vertex (g P₀) + ∑_{j ∈ g Q} e_j`, `g = paramCopyLift`, at that link. The lift `g` is injective,
a section of the reduction, sends the parameters with cells in the reduction of `Ỹ` to
parameters with cells in the copy (`paramCopyLift_spec`), and every parameter with cells in the
copy is the lift of its reduction (`eq_of_weakeningCells_subset_image`). -/
theorem projectedFluctuationFamily_apply_eq_vertex (hL : Odd L) (hL1 : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (hM : Odd M) (hK'' : Odd K'') (h : K' ∣ K'') (hLM : L ∣ M) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (z₂ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ)
    {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    (P₀ Q : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))))
    (hP : ∀ c ∈ P₀ ∪ Q, weakeningCells L c ⊆ Yt.image (latticeProj (L * K')))
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ,
        cubeIndex M (L * K'') x ∈ Yt.image (latticeProj (L * K''))) →
      z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ)
    (l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3))
    (hl : cubeIndex (L ^ k * M) (L * K'') l.site ∈ Yt.image (latticeProj (L * K'')) ∨
      cubeIndex (L ^ k * M) (L * K'') (l.site + Pi.single l.dir 1) ∈
        Yt.image (latticeProj (L * K''))) :
    projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE)
        z₁ (fun i ↦ (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) (.inl i))
        ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L
          (mul_dvd_mul_left M h))) l.site, l.dir⟩ =
      weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE z₂
        (fun i ↦ (vertex (P₀.image (paramCopyLift L h Yt)) +
          ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ)) (.inl i)) l := by
  have hg := paramCopyLift_injective h hadm
  have hinj := injOn_latticeProj_of_admissible hadm
  have hg₂ : ∀ c ∈ P₀ ∪ Q, weakeningCells L (paramCopyLift L h Yt c) ⊆
      Yt.image (latticeProj (L * K'')) := fun c hc ↦ (paramCopyLift_spec h hadm c).2 (hP c hc)
  have hz₁ : ∀ c, (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) c ≠ 0 →
      weakeningCells L c ⊆ Yt.image (latticeProj (L * K')) :=
    fun c hc ↦ hP c (mem_union_of_vertex_add_sum_single_apply_ne_zero hc)
  have himg : ∀ c, (vertex (P₀.image (paramCopyLift L h Yt)) +
      ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ)) c ≠ 0 →
      ∃ a ∈ P₀ ∪ Q, paramCopyLift L h Yt a = c := by
    intro c hc
    have hm := mem_union_of_vertex_add_sum_single_apply_ne_zero hc
    rw [← Finset.image_union] at hm
    exact Finset.mem_image.1 hm
  have hz₂ : ∀ c, (vertex (P₀.image (paramCopyLift L h Yt)) +
      ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ)) c ≠ 0 →
      weakeningCells L c ⊆ Yt.image (latticeProj (L * K'')) := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := himg c hc
    exact hg₂ a ha
  have hcm : ∀ c, weakeningCells L c ⊆ Yt.image (latticeProj (L * K'')) →
      (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ))
          (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
            (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) c) =
        (vertex (P₀.image (paramCopyLift L h Yt)) +
          ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ)) c := by
    intro c hc
    by_cases hm : Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
        (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) c ∈ P₀ ∪ Q
    · have hgc := eq_of_weakeningCells_subset_image h hinj hc (hg₂ _ hm)
        (paramCopyLift_spec h hadm _).1.symm
      exact (vertex_add_sum_single_image_apply hg P₀ Q _).symm.trans
        (congrArg (vertex (P₀.image (paramCopyLift L h Yt)) +
          ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ)) hgc.symm)
    · have h1 : (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ))
          (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
            (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) c) = 0 := by
        by_contra hne
        exact hm (mem_union_of_vertex_add_sum_single_apply_ne_zero hne)
      have h2 : (vertex (P₀.image (paramCopyLift L h Yt)) +
          ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ)) c = 0 := by
        by_contra hne
        obtain ⟨a, ha, rfl⟩ := himg c hne
        exact hm (by rw [(paramCopyLift_spec h hadm a).1]; exact ha)
      rw [h1, h2]
  exact projectedFluctuationFamily_apply_eq_of_admissible hL hL1 hk hM hK'' h hLM bE z₁ z₂ hadm
    hz₁ hz₂ hcm hz l hl

end AbelianGauge
