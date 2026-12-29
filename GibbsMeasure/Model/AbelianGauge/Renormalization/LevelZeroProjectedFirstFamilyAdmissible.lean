/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroProjectedFirstFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FermionCoverRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverSeparation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakeningCellsCover

/-!
# The level-zero first family of the projected photon family at an admissible common lift

The component premises of `LevelZeroProjectedFirstFamily` derived from the print's hypotheses of
prop:rgcov-supported-rows (QED3.tex 31a47c5 l.13114–13116: "Give parameter cubes in an admissible
`Ỹ` common values and set the other parameters to zero on each torus") by the separation of the
period copies (l.13150–13158 with eq:rgcov-lift-separation l.13081–13084).

* `Polymer.weakeningCells_subset_image_latticeProj_of_adj`: a parameter of the top torus whose
  reduction has its cells in the reduction of `Ỹ`, with a cell equal or wall-adjacent to a cube of
  the copy of `Ỹ`, has all its cells in the copy (the cells of one parameter are within `2L`).
* `projectedFluctuationFamily_levelZero_apply_eq_of_admissible`: the projection of the top's own
  level-zero photon family at `(z₁, t₁)`, read at the reduction of a top link with an end in a cube
  of the copy, is the top family at `(z₂, t₂)` there, for parameters vanishing off `Ỹ` on each
  torus with common values on the copy and coordinates agreeing over the copy.
* `map_levelZeroFirstFamily_projectedFluctuationFamily_image_of_admissible`: the three level-zero
  first families of the two tori correspond under a signed lift of the chamber sites into the
  copy, at such parameters.

The common photon field identifies the vertex factors (l.13271–13274). NOT HERE: the vertex
parameters of the first localization written as such parameters (the lift of the parameter
cubes), the mass and shift inputs, the finite activity at the chamber. NARROWER THAN THE PRINT:
the photon family only.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction OddCover

namespace Polymer

/-- **A parameter active at the pullback and next to the copy has its cells in the copy**
(QED3.tex 31a47c5 l.13150–13153, "an extra adjacent cube would have a lift in this enlargement
and hence could not belong to another period copy", with eq:rgcov-lift-separation
l.13081–13084): let the cubes `Ỹ ⊆ ℤ³` span less than the side `L K'` of the smaller torus of
cubes with margin `2L + 1`, `K' ∣ K''`. If the reduction of a parameter `q` of the top torus has
its cells in the reduction of `Ỹ`, and a cell of `q` is equal or wall-adjacent to a cube of the
copy of `Ỹ`, then every cell of `q` lies in the copy: the cells of one parameter are within `2L`
of each other (`circleDist_sub_le_two_mul_of_inParamCube`), so they lift within `2L + 1` of `Ỹ`
(`latticeProj_mem_image_of_torusReduce_mem`). -/
theorem weakeningCells_subset_image_latticeProj_of_adj {L K' K'' : ℕ} [NeZero L] [NeZero K']
    [NeZero K''] (h : K' ∣ K'') {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {q : ((Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'')) ⊕ (Fin 3 → ZMod (L * K''))}
    (hq : weakeningCells L (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) q) ⊆
        Yt.image (latticeProj (L * K')))
    {u c : Fin 3 → ZMod (L * K'')} (hu : u ∈ weakeningCells L q)
    (hc : c ∈ Yt.image (latticeProj (L * K'')))
    (huc : u = c ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K''))).Adj u c) :
    weakeningCells L q ⊆ Yt.image (latticeProj (L * K'')) := by
  intro w hw
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hc
  obtain ⟨ũ, hũ, rfl⟩ : ∃ ũ : Fin 3 → ℤ, (∀ μ, |ũ μ - y μ| ≤ 1) ∧
      latticeProj (L * K'') ũ = u := by
    rcases huc with rfl | hadj
    · exact ⟨y, fun μ ↦ by simp, rfl⟩
    · obtain ⟨i, hi | hi⟩ := (SimpleGraph.cubeWallGraph_adj_iff.1 hadj.symm).2
      · refine ⟨y + Pi.single i 1, fun μ ↦ ?_, ?_⟩
        · rcases eq_or_ne μ i with rfl | hμ
          · simp
          · simp [hμ]
        · rw [latticeProj_add, latticeProj_single, hi]
      · refine ⟨y - Pi.single i 1, fun μ ↦ ?_, ?_⟩
        · rcases eq_or_ne μ i with rfl | hμ
          · simp
          · simp [hμ]
        · refine add_right_cancel (b := Pi.single i 1) ?_
          rw [← hi, ← latticeProj_single (L * K'') i, ← latticeProj_add, sub_add_cancel]
  have hd : ∀ μ, circleDist (w μ - latticeProj (L * K'') ũ μ) ≤ 2 * L := by
    intro μ
    rcases q with (c' | c') | c'
    · simp only [weakeningCells, mem_filter, mem_univ, true_and] at hu hw
      have h2 := circleDist_sub_le_two_mul_of_inParamCube hu hw μ
      have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
      omega
    · simp only [weakeningCells, mem_filter, mem_univ, true_and] at hu hw
      exact circleDist_sub_le_two_mul_of_inParamCube hu hw μ
    · simp only [weakeningCells, mem_singleton] at hu hw
      rw [hu, hw, sub_self]
      simp [circleDist]
  obtain ⟨w', hww, hcl⟩ : ∃ w' : Fin 3 → ℤ, latticeProj (L * K'') w' = w ∧
      ∀ μ, |w' μ - ũ μ| ≤ 2 * L := by
    refine ⟨fun μ ↦ ũ μ + (w μ - latticeProj (L * K'') ũ μ).valMinAbs, funext fun μ ↦ ?_,
      fun μ ↦ ?_⟩
    · simp only [latticeProj, Int.cast_add, ZMod.coe_valMinAbs]
      abel
    · have h1 : (w μ - latticeProj (L * K'') ũ μ).valMinAbs.natAbs ≤ 2 * L := hd μ
      have he : ũ μ + (w μ - latticeProj (L * K'') ũ μ).valMinAbs - ũ μ =
          (w μ - latticeProj (L * K'') ũ μ).valMinAbs := by ring
      rw [he, Int.abs_eq_natAbs]
      exact_mod_cast h1
  have hclose : ∀ μ, |w' μ - y μ| ≤ ((2 * L + 1 : ℕ) : ℤ) := by
    intro μ
    have h1 := hcl μ
    have h2 := hũ μ
    have h3 := abs_sub_le (w' μ) (ũ μ) (y μ)
    push_cast
    linarith
  rw [← hww]
  refine latticeProj_mem_image_of_torusReduce_mem (mul_dvd_mul_left L h) hadm hy hclose ?_
  rw [hww]
  exact hq (torusReduce_mem_weakeningCells (mul_dvd_mul_left L h) h rfl hw)

end Polymer

open Polymer

variable {L M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K'']

/-- **The projection of the top's own level-zero photon family at an admissible common lift**
(QED3.tex 31a47c5 prop:rgcov-supported-rows l.13114–13121, proof l.13146–13158, at `k = 0` and
for the composite photon field): let the cubes `Ỹ ⊆ ℤ³` span with margin `2L + 1` below the side
`L K'` of the smaller torus of cubes, let the parameters `t₁` of the smaller torus vanish except
on parameters with their cells in the reduction of `Ỹ`, the parameters `t₂` of the top torus except
on parameters with their cells in the copy of `Ỹ`, with common values on the copy (l.13114–13116),
and let the pulled-back coordinates `z₁ ∘ ρ` agree with `z₂` over the copy. Then for odd `L`, `M`,
`K''` and `L ∣ M`, the projection at `(z₁, t₁)` read at the reduction of a top link with an end in a
cube of the copy is the top family at `(z₂, t₂)` at that link. The component premises of
`projectedFluctuationFamily_levelZero_apply_eq_of_component` hold at the parameters with cells in
the copy, by `weakeningCells_subset_image_latticeProj_of_adj`. -/
theorem projectedFluctuationFamily_levelZero_apply_eq_of_admissible (hL : Odd L) (hM : Odd M)
    (hK'' : Odd K'') (h : K' ∣ K'') (hLM : L ∣ M) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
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
    (l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3))
    (hl : cubeIndex M (L * K'') l.site ∈ Yt.image (latticeProj (L * K'')) ∨
      cubeIndex M (L * K'') (l.site + Pi.single l.dir 1) ∈ Yt.image (latticeProj (L * K''))) :
    projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE)
        z₁ (fun i ↦ t₁ (.inl i))
        ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L
          (mul_dvd_mul_left M h))) l.site, l.dir⟩ =
      weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE z₂ (fun i ↦ t₂ (.inl i)) l := by
  have hsep : ∀ q, (∃ u ∈ weakeningCells L q, ∃ c ∈ Yt.image (latticeProj (L * K'')),
      u = c ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K''))).Adj u c) →
      t₁ (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
        (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) q) ≠ 0 ∨
        t₂ q ≠ 0 → weakeningCells L q ⊆ Yt.image (latticeProj (L * K'')) := by
    rintro q ⟨u, hu, c, hc, huc⟩ (hne | hne)
    · exact weakeningCells_subset_image_latticeProj_of_adj h hadm (hzero₁ _ hne) hu hc huc
    · exact hzero₂ q hne
  refine projectedFluctuationFamily_levelZero_apply_eq_of_component hL hM hK'' h hLM bE z₁ z₂ t₁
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

/-- **The level-zero first families of the projected family and of the top family at an
admissible common lift** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13271–13274 at
`k = 0`, with prop:rgcov-supported-rows l.13114–13116 at the parameters of the first vertex):
under the hypotheses of `projectedFluctuationFamily_levelZero_apply_eq_of_admissible` on `Ỹ`,
`t₁`, `t₂`, `z₁`, `z₂`, let `e` map the chamber sites over the cube set `X` of the smaller torus
injectively onto the sites over `f(X)` (`f` injective) by lifts keeping the chamber label, with the
site of every `e x` in a cube of the copy of `Ỹ`, and let the four generator families transport
with reciprocal factors `ε`, `εb` as in `map_levelZeroFirstFamily_image`. Then all three
level-zero first families correspond under `φ`. -/
theorem map_levelZeroFirstFamily_projectedFluctuationFamily_image_of_admissible (hL : Odd L)
    (hM : Odd M) (hK'' : Odd K'') (h : K' ∣ K'') (hLM : L ∣ M) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {sc : ℕ} {s : Type*}
    [DecidableEq s] [Fintype s] [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K''))) sc s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ q : ℝ)
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (z₂ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ)
    {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    (t₁ : (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))) → ℂ)
    (t₂ : (((Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'')) ⊕ (Fin 3 → ZMod (L * K''))) → ℂ)
    (hzero₁ : ∀ q, t₁ q ≠ 0 → weakeningCells L q ⊆ Yt.image (latticeProj (L * K')))
    (hzero₂ : ∀ q, t₂ q ≠ 0 → weakeningCells L q ⊆ Yt.image (latticeProj (L * K'')))
    (hcom : ∀ q, weakeningCells L q ⊆ Yt.image (latticeProj (L * K'')) →
      t₁ (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
        (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) q) = t₂ q)
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ,
        cubeIndex M (L * K'') x ∈ Yt.image (latticeProj (L * K''))) →
      z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ)
    (φ : ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℂ) →ₐ[ℂ]
      ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (M * K''))) sc s ×ₗ Fin 2 → ℂ))
    {f : (Fin 3 → ZMod (L * K')) → (Fin 3 → ZMod (L * K''))} (hf : Function.Injective f)
    (e : ChamberSite (L ^ 0 * (L * (M * K'))) → ChamberSite (L ^ 0 * (L * (M * K''))))
    (ε εb : ChamberSite (L ^ 0 * (L * (M * K'))) → ℂ) (X : Finset (Fin 3 → ZMod (L * K')))
    (i : Fin 3) :
    let S₁ := ({x | cubeIndex sc (L * K') x.1 ∈ X} :
      Finset (ChamberSite (L ^ 0 * (L * (M * K')))))
    let S₂ := ({x | cubeIndex sc (L * K'') x.1 ∈ X.image f} :
      Finset (ChamberSite (L ^ 0 * (L * (M * K'')))))
    Set.InjOn e ↑S₁ → S₂ = S₁.image e → (∀ x ∈ S₁, εb x * ε x = 1) →
    (∀ x ∈ S₁, ∀ β,
      φ (gen (toLex (Sum.inl (x, β), 0) : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2)) =
        ε x • gen (toLex (Sum.inl (e x, β), 0) :
          ActivityLeg (L ^ 0 * (L * (M * K''))) sc s ×ₗ Fin 2)) →
    (∀ x ∈ S₁, ∀ β,
      φ (gen (toLex (Sum.inl (x, β), 1) : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2)) =
        εb x • gen (toLex (Sum.inl (e x, β), 1) :
          ActivityLeg (L ^ 0 * (L * (M * K''))) sc s ×ₗ Fin 2)) →
    (∀ x ∈ S₁, ∀ β,
      φ (gen (pairGen (sc := sc) 0
          (x, chamberNeighbor (ZMod.torusCast (L ^ 0 * (L * (M * K')))) x (Fin.last 3), β))) =
        ε x • gen (pairGen (sc := sc) 0
          (e x, chamberNeighbor (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) (e x) (Fin.last 3),
            β))) →
    (∀ x ∈ S₁, ∀ β,
      φ (gen (pairGen (sc := sc) 1
          (x, chamberNeighbor (ZMod.torusCast (L ^ 0 * (L * (M * K')))) x (Fin.last 3), β))) =
        εb x • gen (pairGen (sc := sc) 1
          (e x, chamberNeighbor (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) (e x) (Fin.last 3),
            β))) →
    (∀ x ∈ S₁, torusReduce (Fin 3) (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L
      (mul_dvd_mul_left M h))) (e x).1 = x.1 ∧ (e x).2 = x.2) →
    (∀ x ∈ S₁, cubeIndex M (L * K'') (e x).1 ∈ Yt.image (latticeProj (L * K''))) →
    φ (levelZeroFirstFamily (sc := sc) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K')))) q
        (projectedFluctuationFamily hL h
          (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) z₁) i X t₁) =
      levelZeroFirstFamily (sc := sc) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) q
        (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE z₂) i (X.image f) t₂ := by
  intro S₁ S₂ he hsite hε hψ hψb hχ hχb hlift hDe
  have hsep : ∀ q, (∃ u ∈ weakeningCells L q, ∃ c ∈ Yt.image (latticeProj (L * K'')),
      u = c ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K''))).Adj u c) →
      t₁ (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
        (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) q) ≠ 0 ∨
        t₂ q ≠ 0 → weakeningCells L q ⊆ Yt.image (latticeProj (L * K'')) := by
    rintro q ⟨u, hu, c, hc, huc⟩ (hne | hne)
    · exact weakeningCells_subset_image_latticeProj_of_adj h hadm (hzero₁ _ hne) hu hc huc
    · exact hzero₂ q hne
  have hR : ∀ c, t₂ (.inl (.inr c)) ≠ 0 → ∀ y, InParamCube L c y →
      y ∈ Yt.image (latticeProj (L * K'')) := by
    intro c hc y hy
    refine hzero₂ _ hc ?_
    simp only [weakeningCells, mem_filter, mem_univ, true_and]
    exact hy
  exact map_levelZeroFirstFamily_projectedFluctuationFamily_image hL hM hK'' h hLM bE γ w ρ q z₁
    z₂ t₁ (t := fun q ↦ t₁ (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) q))
    (fun i ↦ rfl) (Xc := Yt.image (latticeProj (L * K'')))
    (Y := univ.filter fun q ↦ weakeningCells L q ⊆ Yt.image (latticeProj (L * K'')))
    (fun q hq q' ⟨u, hu, v, hv, huv⟩ hne ↦ mem_filter.2 ⟨mem_univ _,
      hsep q' ⟨v, hv, u, (mem_filter.1 hq).2 hu, huv.imp Eq.symm fun ha ↦ ha.symm⟩ hne⟩)
    (fun q hq ↦ hcom q (mem_filter.1 hq).2)
    (fun q hne hux ↦ mem_filter.2 ⟨mem_univ _, hsep q hux hne⟩)
    (D := Yt.image (latticeProj (L * K''))) (fun d hd ↦ .inl hd) hR hz φ hf e ε εb X i he hsite
    hε hψ hψb hχ hχb hlift hDe

end AbelianGauge
