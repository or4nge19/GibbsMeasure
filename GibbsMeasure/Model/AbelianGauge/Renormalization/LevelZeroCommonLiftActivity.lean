/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLift
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.InfiniteCluster

/-!
# The level-zero finite activity along the constructed common lift

The geometry of the first localization of QED3.tex 31a47c5 (prop:rgcov-common-lifts and the
paragraph after it, l.13070–13112: "subpolymers, `P_0, Y'`, incompatibility and reblocking
membership also correspond: these are defined by the common cube and meeting relations") at the
cube and parameter lifts `copyLift`, `paramCopyLift`, and the transport of the level-zero finite
activity between the smaller torus with the projected photon family and the top torus with its
own family.

* `Extraction.adj_copyLift`, `Extraction.connected_induce_image_copyLift_iff`: the cube lift is a
  graph isomorphism of the wall graphs on the reduction of `Ỹ` onto its copy.
* `Extraction.filter_connectedPolymers_image_copyLift` (`h𝒳`),
  `Extraction.filter_weakeningCells_subset_image_copyLift` (`hP₀`),
  `Extraction.filter_powerset_image_paramCopyLift` (`hP`): the three geometric hypotheses of
  `map_levelZeroFiniteActivity_image` at the connected polymers.
* `map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift`: a REDUCTION of the
  level-zero finite activity at the chamber (proof of thm:rgcov-step-comparison l.13245–13288 at
  `k = 0`) to the shift input `hW` alone: for a polymer `Y` in the reduction of an admissible `Ỹ`,
  `copyAlgMap` carries the finite activity of the smaller torus at the projected photon family to
  the finite activity of the top torus at its own family at the cube lift of `Y`, once the shifts
  `W_0^#` of the two tori correspond on the first activity and the local term of every polymer of
  `Y` (`hW`, the rows of `W_0^#` at the two seams). Every lift and geometric premise is proved.

NOT HERE: the shift input `hW` is not proved in this file. It is proved at the chamber data
through its column form (`levelZeroShift_copyLift_of_columns`, `LevelZeroCommonLiftShift`, with
`copySpinorMap_pairMap_levelZeroFluctuationField_chamber`, `LevelZeroCommonLiftColumns`), and the
reduction of this file then holds without the premise `hW`, at the chamber data and under the
level-zero window conditions stated there:
`map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_chamber`
(`LevelZeroCommonLiftColumns`). The agreement on flat polymers of the incoming logarithms is not
proved. NARROWER THAN THE PRINT: the photon family only.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

namespace Extraction

open OddCover Polymer

variable {L K' K'' : ℕ} [NeZero L] [NeZero K']

/-! ### The cube lift on the wall graphs -/

/-- **The cube lift preserves the walls on the reduction of `Ỹ`** (QED3.tex 31a47c5 l.13077–13080,
"neighbors ... agree"): two wall-adjacent cubes of the reduction of an admissible `Ỹ` lift to
wall-adjacent cubes of the copy (the adjacent lift lies in the copy by the separation of the period
copies, `OddCover.latticeProj_mem_image_of_torusReduce_mem`). -/
theorem adj_copyLift (h : K' ∣ K'') {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {a b : Fin 3 → ZMod (L * K')} (ha : a ∈ Yt.image (latticeProj (L * K')))
    (hb : b ∈ Yt.image (latticeProj (L * K')))
    (hab : (SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).Adj a b) :
    (SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K''))).Adj (copyLift (mul_dvd_mul_left L h) Yt a)
      (copyLift (mul_dvd_mul_left L h) Yt b) := by
  have hinj := injOn_latticeProj_of_admissible hadm
  obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
  obtain ⟨hne, i, hi⟩ := SimpleGraph.cubeWallGraph_adj_iff.1 hab
  obtain ⟨v, hv, hvb, hadj⟩ : ∃ v : Fin 3 → ℤ, (∀ μ, |v μ - y μ| ≤ 1) ∧
      latticeProj (L * K') v = b ∧
      (latticeProj (L * K'') y + Pi.single i 1 = latticeProj (L * K'') v ∨
        latticeProj (L * K'') y = latticeProj (L * K'') v + Pi.single i 1) := by
    rcases hi with hi | hi
    · refine ⟨y + Pi.single i 1, fun μ ↦ ?_, ?_, Or.inl ?_⟩
      · rcases eq_or_ne μ i with rfl | hμ
        · simp
        · simp [hμ]
      · rw [latticeProj_add, latticeProj_single, hi]
      · rw [latticeProj_add, latticeProj_single]
    · refine ⟨y - Pi.single i 1, fun μ ↦ ?_, ?_, Or.inr ?_⟩
      · rcases eq_or_ne μ i with rfl | hμ
        · simp
        · simp [hμ]
      · refine add_right_cancel (b := Pi.single i 1) ?_
        rw [← hi, ← latticeProj_single (L * K') i, ← latticeProj_add, sub_add_cancel]
      · rw [← latticeProj_single (L * K'') i, ← latticeProj_add, sub_add_cancel]
  have hr : (1 : ℤ) ≤ ((2 * L + 1 : ℕ) : ℤ) := by push_cast; omega
  have hvC : latticeProj (L * K'') v ∈ Yt.image (latticeProj (L * K'')) := by
    refine latticeProj_mem_image_of_torusReduce_mem (mul_dvd_mul_left L h) hadm hy
      (fun μ ↦ (hv μ).trans hr) ?_
    rw [torusReduce_latticeProj, hvb]
    exact hb
  rw [copyLift_latticeProj (mul_dvd_mul_left L h) hinj hy, ← hvb,
    ← torusReduce_latticeProj (mul_dvd_mul_left L h) v,
    ← eq_copyLift_of_mem (mul_dvd_mul_left L h) hinj hvC]
  refine SimpleGraph.cubeWallGraph_adj_iff.2 ⟨fun he ↦ hne ?_, i, hadj⟩
  have h1 := congrArg (torusReduce (Fin 3) (mul_dvd_mul_left L h)) he
  rwa [torusReduce_latticeProj, torusReduce_latticeProj, hvb] at h1

/-- **A polymer of the reduction of `Ỹ` is connected exactly when its cube lift is**: the lift and
the reduction send walls to walls on the copy (`adj_copyLift`, `Polymer.torusReduce_eq_or_adj`). -/
theorem connected_induce_image_copyLift_iff (h : K' ∣ K'') {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {X : Finset (Fin 3 → ZMod (L * K'))} (hX : X ⊆ Yt.image (latticeProj (L * K'))) :
    ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K''))).induce
        ((X.image (copyLift (mul_dvd_mul_left L h) Yt) : Finset (Fin 3 → ZMod (L * K''))) :
          Set (Fin 3 → ZMod (L * K'')))).Connected ↔
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected := by
  constructor
  · intro hc
    have h1 := hc.induce_image_of_forall_adj (f := torusReduce (Fin 3) (mul_dvd_mul_left L h))
      fun _ _ _ _ hab ↦ torusReduce_eq_or_adj (mul_dvd_mul_left L h) (Or.inr hab)
    have hs : (torusReduce (Fin 3) (mul_dvd_mul_left L h)) ''
        ((X.image (copyLift (mul_dvd_mul_left L h) Yt) : Finset (Fin 3 → ZMod (L * K''))) :
          Set (Fin 3 → ZMod (L * K''))) = (X : Set (Fin 3 → ZMod (L * K'))) := by
      rw [coe_image, ← Set.image_comp]
      simp [torusReduce_copyLift]
    rw [hs] at h1
    exact h1
  · intro hc
    rw [coe_image]
    exact hc.induce_image_of_forall_adj fun _ _ ha hb hab ↦
      Or.inr (adj_copyLift h hadm (hX ha) (hX hb) hab)

/-! ### The three geometric hypotheses of the first localization -/

/-- **The connected polymers inside the lift of `U` are the lifts of the connected polymers inside
`U`** (`h𝒳` of `map_levelZeroFiniteActivity_image`), for `U` in the reduction of `Ỹ`. -/
theorem filter_connectedPolymers_image_copyLift [NeZero K''] (h : K' ∣ K'')
    {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {U : Finset (Fin 3 → ZMod (L * K'))} (hU : U ⊆ Yt.image (latticeProj (L * K'))) :
    (connectedPolymers (L * K'')).filter (· ⊆ U.image (copyLift (mul_dvd_mul_left L h) Yt)) =
      ((connectedPolymers (L * K')).filter (· ⊆ U)).image
        (fun X ↦ X.image (copyLift (mul_dvd_mul_left L h) Yt)) := by
  ext X'
  simp only [mem_filter, mem_image, mem_connectedPolymers]
  constructor
  · rintro ⟨hc, hsub⟩
    have hX' : (X'.image (torusReduce (Fin 3) (mul_dvd_mul_left L h))).image
        (copyLift (mul_dvd_mul_left L h) Yt) = X' := by
      ext v
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        obtain ⟨w, -, rfl⟩ := mem_image.1 (hsub hu)
        rw [torusReduce_copyLift]
        exact hu
      · intro hv
        obtain ⟨w, -, rfl⟩ := mem_image.1 (hsub hv)
        exact ⟨w, ⟨_, hv, torusReduce_copyLift _ _ w⟩, rfl⟩
    have hXU : X'.image (torusReduce (Fin 3) (mul_dvd_mul_left L h)) ⊆ U := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
      obtain ⟨w, hw, rfl⟩ := mem_image.1 (hsub hv)
      rw [torusReduce_copyLift]
      exact hw
    refine ⟨X'.image (torusReduce (Fin 3) (mul_dvd_mul_left L h)),
      ⟨(connected_induce_image_copyLift_iff h hadm (hXU.trans hU)).1 ?_, hXU⟩, hX'⟩
    rw [hX']
    exact hc
  · rintro ⟨X, ⟨hc, hXU⟩, rfl⟩
    exact ⟨(connected_induce_image_copyLift_iff h hadm (hXU.trans hU)).2 hc,
      image_subset_image hXU⟩

/-- **The parameters inside the lift of `X` are the lifts of the parameters inside `X`** (`hP₀` of
`map_levelZeroFiniteActivity_image`, the parameter sets `P₀`), for `X` in the reduction of `Ỹ`. -/
theorem filter_weakeningCells_subset_image_copyLift [NeZero K''] (h : K' ∣ K'')
    {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {X : Finset (Fin 3 → ZMod (L * K'))} (hX : X ⊆ Yt.image (latticeProj (L * K'))) :
    ({c | weakeningCells L c ⊆ X.image (copyLift (mul_dvd_mul_left L h) Yt)} :
        Finset (((Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'')) ⊕ (Fin 3 → ZMod (L * K'')))) =
      ({c | weakeningCells L c ⊆ X} :
        Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))).image
          (paramCopyLift L h Yt) := by
  have hinj := injOn_latticeProj_of_admissible hadm
  have hXC : X.image (copyLift (mul_dvd_mul_left L h) Yt) ⊆ Yt.image (latticeProj (L * K'')) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    exact (copyLift_spec _ Yt x).2 (hX hx)
  ext c'
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro hc'
    have hcells : weakeningCells L (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
        (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) c') ⊆ X := by
      intro d hd
      obtain ⟨u, hu, rfl⟩ :=
        exists_mem_weakeningCells_torusReduce_eq (mul_dvd_mul_left L h) h rfl hd
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (hc' hu)
      rw [torusReduce_copyLift]
      exact hx
    refine ⟨_, hcells, ?_⟩
    exact (eq_of_weakeningCells_subset_image h hinj (hc'.trans hXC)
      ((paramCopyLift_spec h hadm _).2 (hcells.trans hX))
      (paramCopyLift_spec h hadm _).1.symm).symm
  · rintro ⟨c, hc, rfl⟩
    rw [weakeningCells_paramCopyLift h hadm (hc.trans hX)]
    exact image_subset_image hc

/-- **The parameter sets of the gas correspond** (`hP` of `map_levelZeroFiniteActivity_image`, the
sets `P` with `X ∪ ⋃ P = U` and no parameter inside `X`), for `U` in the reduction of `Ỹ`:
the parameters of such a set on the top torus have their cells in the copy and are the lifts of
their reductions, and the cells of a lift are the cube lifts of the cells
(`weakeningCells_paramCopyLift`). -/
theorem filter_powerset_image_paramCopyLift [NeZero K''] (h : K' ∣ K'')
    {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {U X : Finset (Fin 3 → ZMod (L * K'))} (hU : U ⊆ Yt.image (latticeProj (L * K'))) :
    ((univ \ ({c | weakeningCells L c ⊆ X.image (copyLift (mul_dvd_mul_left L h) Yt)} :
        Finset (((Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'')) ⊕
          (Fin 3 → ZMod (L * K''))))).powerset.filter
        (fun P ↦ X.image (copyLift (mul_dvd_mul_left L h) Yt) ∪ P.biUnion (weakeningCells L) =
          U.image (copyLift (mul_dvd_mul_left L h) Yt))) =
      ((univ \ ({c | weakeningCells L c ⊆ X} :
        Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕
          (Fin 3 → ZMod (L * K'))))).powerset.filter
        (fun P ↦ X ∪ P.biUnion (weakeningCells L) = U)).image
          (fun P ↦ P.image (paramCopyLift L h Yt)) := by
  have hinj := injOn_latticeProj_of_admissible hadm
  have hf := copyLift_injective (mul_dvd_mul_left L h) Yt
  have hUC : U.image (copyLift (mul_dvd_mul_left L h) Yt) ⊆ Yt.image (latticeProj (L * K'')) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    exact (copyLift_spec _ Yt x).2 (hU hx)
  have hbU : ∀ P₀ : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕
      (Fin 3 → ZMod (L * K'))), (∀ c ∈ P₀, weakeningCells L c ⊆ Yt.image (latticeProj (L * K'))) →
      (P₀.image (paramCopyLift L h Yt)).biUnion (weakeningCells L) =
        (P₀.biUnion (weakeningCells L)).image (copyLift (mul_dvd_mul_left L h) Yt) := by
    intro P₀ hP₀
    rw [biUnion_image, image_biUnion]
    exact biUnion_congr rfl fun c hc ↦ weakeningCells_paramCopyLift h hadm (hP₀ c hc)
  ext P
  simp only [mem_filter, mem_powerset, mem_image]
  constructor
  · rintro ⟨hPsub, hPeq⟩
    have hcell : ∀ c' ∈ P, weakeningCells L c' ⊆ Yt.image (latticeProj (L * K'')) :=
      fun c' hc' ↦ ((subset_biUnion_of_mem _ hc').trans
        (subset_union_right.trans hPeq.subset)).trans hUC
    have hcell₀ : ∀ c' ∈ P, weakeningCells L (Sum.map (Sum.map (torusReduce (Fin 3)
        (mul_dvd_mul_left L h)) (torusReduce (Fin 3) h)) (torusReduce (Fin 3)
          (mul_dvd_mul_left L h)) c') ⊆ U := by
      intro c' hc' d hd
      obtain ⟨u, hu, rfl⟩ :=
        exists_mem_weakeningCells_torusReduce_eq (mul_dvd_mul_left L h) h rfl hd
      obtain ⟨w, hw, rfl⟩ := mem_image.1
        ((subset_biUnion_of_mem _ hc' |>.trans (subset_union_right.trans hPeq.subset)) hu)
      rw [torusReduce_copyLift]
      exact hw
    have hgr : ∀ c' ∈ P, paramCopyLift L h Yt (Sum.map (Sum.map (torusReduce (Fin 3)
        (mul_dvd_mul_left L h)) (torusReduce (Fin 3) h)) (torusReduce (Fin 3)
          (mul_dvd_mul_left L h)) c') = c' := fun c' hc' ↦
      (eq_of_weakeningCells_subset_image h hinj (hcell c' hc')
        ((paramCopyLift_spec h hadm _).2 ((hcell₀ c' hc').trans hU))
        (paramCopyLift_spec h hadm _).1.symm).symm
    have hPg : (P.image (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
        (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)))).image
          (paramCopyLift L h Yt) = P := by
      ext c'
      constructor
      · intro hc
        obtain ⟨c, hc1, rfl⟩ := mem_image.1 hc
        obtain ⟨c'', hc'', rfl⟩ := mem_image.1 hc1
        rw [hgr c'' hc'']
        exact hc''
      · intro hc'
        exact mem_image.2 ⟨_, mem_image_of_mem _ hc', hgr c' hc'⟩
    have hP₀C : ∀ c ∈ P.image (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
        (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h))),
        weakeningCells L c ⊆ Yt.image (latticeProj (L * K')) := by
      intro c hc
      obtain ⟨c', hc', rfl⟩ := mem_image.1 hc
      exact (hcell₀ c' hc').trans hU
    refine ⟨P.image (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h))), ⟨?_, ?_⟩, hPg⟩
    · intro c hc
      obtain ⟨c', hc', rfl⟩ := mem_image.1 hc
      refine mem_sdiff.2 ⟨mem_univ _, fun hm ↦ ?_⟩
      have hm' := (mem_filter.1 hm).2
      have hc'' := (mem_sdiff.1 (hPsub hc')).2
      refine hc'' (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [← hgr c' hc', weakeningCells_paramCopyLift h hadm ((hcell₀ c' hc').trans hU)]
      exact image_subset_image hm'
    · refine image_injective hf ?_
      rw [image_union, ← hbU _ hP₀C, hPg]
      exact hPeq
  · rintro ⟨P₀, ⟨hP₀sub, hP₀eq⟩, rfl⟩
    have hP₀U : ∀ c ∈ P₀, weakeningCells L c ⊆ Yt.image (latticeProj (L * K')) :=
      fun c hc ↦ ((subset_biUnion_of_mem _ hc).trans
        (subset_union_right.trans hP₀eq.subset)).trans hU
    refine ⟨?_, ?_⟩
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hc'
      refine mem_sdiff.2 ⟨mem_univ _, fun hm ↦ ?_⟩
      have hm' := (mem_filter.1 hm).2
      rw [weakeningCells_paramCopyLift h hadm (hP₀U c hc)] at hm'
      exact (mem_sdiff.1 (hP₀sub hc)).2
        (mem_filter.2 ⟨mem_univ _, (image_subset_image_iff hf).1 hm'⟩)
    · rw [hbU P₀ hP₀U, ← image_union, hP₀eq]

end Extraction

open Extraction OddCover Polymer Localization

/-! ### The finite activity at the chamber, reduced to the shift input -/

/-- **The first-family input of the finite activity at the chamber along the common lift** (the
input `hV` of `map_levelZeroFiniteActivity_image`, QED3.tex 31a47c5 l.13271–13274 at `k = 0`): for
a cube set `X` and parameters `Q` with their cells in the reduction of an admissible `Ỹ`,
`copyAlgMap` carries the first family of the projection carried to the fluctuation and old
generators by `map inr`, at the vertex of the parameters inside `X` and `Q`, to that of the top
family at the cube lift of `X` and the vertex of the parameter lifts. -/
theorem copyAlgMap_map_inr_levelZeroFirstFamily_copyLift {L M K' K'' : ℕ} [NeZero L] [NeZero M]
    [NeZero K'] [NeZero K''] (hL : Odd L) (hM : Odd M) (hK'' : Odd K'') (h : K' ∣ K'')
    (hLM : L ∣ M) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {s : Type*} [DecidableEq s]
    [Fintype s] [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) M s)]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K''))) M s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ q : ℝ)
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (z₂ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ)
    {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ,
        cubeIndex M (L * K'') x ∈ Yt.image (latticeProj (L * K''))) →
      z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ)
    {X : Finset (Fin 3 → ZMod (L * K'))} (hX : X ⊆ Yt.image (latticeProj (L * K')))
    {Q : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))}
    (hQ : ∀ c ∈ Q, weakeningCells L c ⊆ Yt.image (latticeProj (L * K'))) (i : Fin 3) :
    copyAlgMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) B M s
        (map (LinearMap.inr ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) _)
          (levelZeroFirstFamily (sc := M) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K')))) q
            (projectedFluctuationFamily hL h
              (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) z₁) i X
            (vertex ({c | weakeningCells L c ⊆ X} : Finset
              (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))) +
              ∑ j ∈ Q, Pi.single j 1))) =
      map (LinearMap.inr ℂ ((ChamberSite (L ^ 0 * (L * (M * K''))) × s) ×ₗ Fin 2 → ℂ) _)
        (levelZeroFirstFamily (sc := M) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) q
          (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE z₂) i
          (X.image (copyLift (mul_dvd_mul_left L h) Yt))
          (vertex (({c | weakeningCells L c ⊆ X} : Finset
              (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕
                (Fin 3 → ZMod (L * K')))).image (paramCopyLift L h Yt)) +
            ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j 1)) := by
  have hP : ∀ c ∈ ({c | weakeningCells L c ⊆ X} : Finset
      (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))) ∪ Q,
      weakeningCells L c ⊆ Yt.image (latticeProj (L * K')) := by
    intro c hc
    rcases mem_union.1 hc with hc | hc
    · exact (mem_filter.1 hc).2.trans hX
    · exact hQ c hc
  rw [copyAlgMap_map_inr, map_levelZeroFirstFamily_projectedFluctuationFamily_image_copyLift hL hM
    hK'' h hLM bE rfl γ w ρ q z₁ z₂ hadm hB hBY hz _ Q hP hX i]

/-- **The level-zero finite activity of the smaller torus at the projected photon family and of
the top torus at its own family along the constructed common lift, REDUCED to the shift input**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13288 at `k = 0`, with the common
lift of prop:rgcov-common-lifts l.13070–13112): `map_levelZeroFiniteActivity_image` at the
connected polymers, the cube lift `copyLift`, the parameter lift `paramCopyLift` and the signed
generator map `copyAlgMap`, with its first-family input
(`map_levelZeroFirstFamily_projectedFluctuationFamily_image_copyLift`), its mass input
(`map_levelZeroLocalInteraction_copyLift`) and its three geometric inputs proved. The hypotheses
are those of the lift (an admissible `Ỹ`, a set `B` of covering sites injective under the
reduction with the sites over the cubes within one of `Ỹ`, a polymer `Y` in the reduction of
`Ỹ`), the agreement of the photon coordinates over the copy, and the shift input `hW`: the shifts
`W_0^#` of the two tori at the connection pairs `ζ₁`, `ζ₂` correspond under `copyAlgMap` on the
first activity and the local term of every connected `X ⊆ Y` at the indicator parameters
`vertex X + ∑_{j ∈ Q} e_j`. `hW` is not proved in this file: at the chamber data it follows from
the column identity `copySpinorMap_pairMap_levelZeroFluctuationField_chamber` through
`levelZeroShift_copyLift_of_columns`, and the statement without the premise `hW`, at the chamber
data and under the level-zero window conditions stated there, is
`map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_chamber`
(`LevelZeroCommonLiftColumns`). -/
theorem map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift {L M K' K'' ℓ : ℕ}
    [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] [NeZero ℓ] (hL : Odd L) (hM : Odd M)
    (hK'' : Odd K'') (h : K' ∣ K'') (hLM : L ∣ M) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {sc : ℕ} (hsc : sc = M)
    {s B₁ B₂ : Type*} [DecidableEq s] [Fintype s] [DecidableEq B₁] [DecidableEq B₂]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K''))) sc s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (β₁ : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B₁)
    (β₂ : (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) → B₂) (m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ₁ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τ₂ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (m' : ℂ)
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (z₂ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ)
    {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ,
        cubeIndex M (L * K'') x ∈ Yt.image (latticeProj (L * K''))) →
      z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ)
    (ζ₁ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (ζ₂ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ))
    {Y : Finset (Fin 3 → ZMod (L * K'))} (hY : Y ⊆ Yt.image (latticeProj (L * K')))
    (hW :
      let V₁ := fun i X t ↦ map (LinearMap.inr ℂ
          ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) _)
        (levelZeroFirstFamily (sc := sc) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K')))) q
          (projectedFluctuationFamily hL h
            (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) z₁) i X t)
      let I₁ := fun X ↦ map (LinearMap.inr ℂ
          ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) _)
        (localInteraction (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
            cubeIndex sc (L * K') x.1)
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)
      let W₁ := fun t ↦ (fluctuationShift (pairMap
        (levelZeroFluctuationField (sc := sc) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
          β₁ ℓ m Γ bL τ₁ q α L (ζ₁.1 + ζ₁.2) t)
        (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ₁.1 + ζ₁.2) t))).toLinearMap
      let W₂ := fun t ↦ (fluctuationShift (pairMap
        (levelZeroFluctuationField (sc := sc) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K''))))
          β₂ ℓ m Γ bL τ₂ q α L (ζ₂.1 + ζ₂.2) t)
        (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ₂.1 + ζ₂.2) t))).toLinearMap
      ∀ X ∈ connectedPolymers (L * K'), X ⊆ Y → ∀ Q ⊆ Y \ X,
        ∀ x ∈ ({firstActivity (connectedPolymers (L * K'))
                  (fun X ↦ ({c | weakeningCells L c ⊆ X} : Finset
                    (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))))
                  (fun X P ↦ X ∪ P.biUnion (weakeningCells L)) (fun _ ↦ LinearMap.id) V₁ X, I₁ X} :
              Set _),
          copyAlgMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) B
              sc s (W₁ (vertex X + ∑ j ∈ Q, Pi.single j 1) x) =
            W₂ (vertex (X.image (copyLift (mul_dvd_mul_left L h) Yt)) +
                ∑ j ∈ Q.image (copyLift (mul_dvd_mul_left L h) Yt), Pi.single j 1)
              (copyAlgMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L
                (mul_dvd_mul_left M h))) B sc s x)) :
    copyAlgMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) B sc s
        (levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β₁ ℓ m Γ bL τ₁
          q α L m' (projectedFluctuationFamily hL h
            (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) z₁)
          (connectedPolymers (L * K')) ζ₁ Y) =
      levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) β₂ ℓ m Γ bL τ₂
        q α L m' (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE z₂)
        (connectedPolymers (L * K'')) ζ₂ (Y.image (copyLift (mul_dvd_mul_left L h) Yt)) := by
  subst sc
  have hinj := injOn_latticeProj_of_admissible hadm
  have hN : L ^ 0 * (L * (M * K')) ∣ L ^ 0 * (L * (M * K'')) :=
    mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))
  have hN₁ : M * (L * K') = L ^ 0 * (L * (M * K')) := by ring
  have hN₂ : M * (L * K'') = L ^ 0 * (L * (M * K'')) := by ring
  exact map_levelZeroFiniteActivity_image γ w ρ (ZMod.torusCast _) β₁ (ZMod.torusCast _) β₂ m Γ
    bL τ₁ τ₂ q α L m' (projectedFluctuationFamily hL h
      (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) z₁)
    (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE z₂) (connectedPolymers (L * K'))
    (connectedPolymers (L * K'')) ζ₁ ζ₂ (copyAlgMap hN B M s)
    (copyLift_injective (mul_dvd_mul_left L h) Yt) (paramCopyLift_injective h hadm) Y
    (fun U hU ↦ filter_connectedPolymers_image_copyLift h hadm (hU.trans hY))
    (fun X _ hX ↦ filter_weakeningCells_subset_image_copyLift h hadm (hX.trans hY))
    (fun U hU X _ _ ↦ filter_powerset_image_paramCopyLift h hadm (hU.trans hY))
    (fun U hU i X _ hXU P _ hPU Q hQ ↦
      copyAlgMap_map_inr_levelZeroFirstFamily_copyLift hL hM hK'' h hLM bE γ w ρ q z₁ z₂ hadm
        hB hBY hz ((hXU.trans hU).trans hY)
        (fun c hc ↦ (show weakeningCells L c ⊆ U from hPU ▸
          (subset_biUnion_of_mem (weakeningCells L) (hQ hc)).trans subset_union_right).trans
          (hU.trans hY)) i)
    (fun X _ hX ↦ map_levelZeroLocalInteraction_copyLift rfl hN₁ hN₂ hN (mul_dvd_mul_left L h)
      hinj hB hBY m' (hX.trans hY)) hW

end AbelianGauge
