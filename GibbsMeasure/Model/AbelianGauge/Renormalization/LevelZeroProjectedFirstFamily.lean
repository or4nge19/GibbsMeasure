/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivityImage
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProjectedFluctuationFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroFirstPhoton

/-!
# The level-zero first family of the projected photon family along a lift

The photon half of the first-family input of the step comparison at `k = 0` (QED3.tex 31a47c5,
proof of thm:rgcov-step-comparison, l.13271–13274: "the common photon field identifies the vertex
factors `exp(± i q Z(c, c₃)) - 1`"). The smaller torus carries the projection of the top's own
level-zero photon family (l.12953–12967), the top torus its own family; the first vertex reads the
photon field only, not the seam of the fermion connection.

* `projectedFluctuationFamily_levelZero_apply_eq_of_component`: the projection, read at the
  reduction of a top link, is the top family at single-copy parameters and at coordinates that
  agree over the active root cubes, under the component premises for the periodic and the
  single-copy parameters (the step "the global pullback parameters and the single-copy
  parameters agree in this component", l.13156–13158).
* `bondPhaseC_projectedFluctuationFamily_levelZero_eq_of_lift`: the bond phase of type `3` of the
  link field `e^{iqZ}` at a chamber site of the smaller torus is that of the top family at a lift
  of the site with the same chamber label.
* `map_levelZeroFirstFamily_projectedFluctuationFamily_image`: the three level-zero first families
  of the two tori correspond under a signed lift of the chamber sites (both bond identities of
  `map_levelZeroFirstFamily_image` discharged).

NOT HERE, said first: the component premises at the first-localization vertices from the
separation of the period copies (l.13150–13158) are hypotheses; the mass and shift inputs and the
finite activity at the chamber are not treated. NARROWER THAN THE PRINT: the photon family only.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer

variable {L M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K'']

/-- **The projection of the top's own level-zero photon family at the reduction of a top link**
(QED3.tex 31a47c5 l.12953–12967 and l.13150–13158 at `k = 0`): for odd `L`, `M`, `K''`,
`K' ∣ K''` and `L ∣ M`, let the photon parameters of the top parameters `t` be those of `t₁`
pulled back to every period copy, and let the top parameters `t₂` satisfy the component premises
of the level-zero restriction against `t`: a parameter set `Y` closed under the parameters active
at `t` or `t₂` with a cell equal or wall-adjacent to a cell of `Y`, `t = t₂` on `Y`, every active
parameter with a cell at or next to a cube of `Xc` in `Y`, and the cubes of `D` in `Xc` or in a
cell of `Y`. If the pulled-back coordinates `z₁ ∘ ρ` agree with `z₂` at every coordinate whose
sites lie over the cubes `R` of the active root parameters of `t₂`, then the projection at
`(z₁, t₁)` read at the reduction of a top link with an end in a cube of `D` is the top family at
`(z₂, t₂)` at that link. -/
theorem projectedFluctuationFamily_levelZero_apply_eq_of_component (hL : Odd L) (hM : Odd M)
    (hK'' : Odd K'') (h : K' ∣ K'') (hLM : L ∣ M) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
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
    (l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3))
    (hl : cubeIndex M (L * K'') l.site ∈ D ∨
      cubeIndex M (L * K'') (l.site + Pi.single l.dir 1) ∈ D) :
    projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE)
        z₁ (fun i ↦ t₁ (.inl i))
        ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L
          (mul_dvd_mul_left M h))) l.site, l.dir⟩ =
      weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE z₂ (fun i ↦ t₂ (.inl i)) l := by
  have e₁ := congrFun (weakenedBasisFluctuation_comp_eq_projectedFluctuationFamily (k := 0) hL hM
    hK'' h bE z₁ fun i ↦ t₁ (.inl i)) l
  have e₂ := weakenedBasisFluctuation_levelZero_apply_congr_of_weakeningCells (M := M)
    (K' := K'') hL hLM bE (fun Υ ↦ z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ)) hc ha
    hat hD l hl
  have e₃ := dependsOn_weakenedBasisFluctuation (ι := Fin 3) (n := L ^ 0) (N := M * K'')
    (M := M) (K := L * K'') (M' := M) (K' := K'') (n' := L * K'') hL rfl (by ring)
    (NeZero.pos M) 0 bE (σ' := fun i ↦ t₂ (.inl i)) hR
  calc _ = weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE
        (fun Υ ↦ z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
        (fun i ↦ t₁ (.inl (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
          (torusReduce (Fin 3) h) i))) l := e₁.symm
    _ = weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE
        (fun Υ ↦ z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
        (fun i ↦ t (.inl i)) l :=
      congrArg (fun σ ↦ weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE
        (fun Υ ↦ z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ)) σ l) (funext ht).symm
    _ = weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE
        (fun Υ ↦ z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
        (fun i ↦ t₂ (.inl i)) l := e₂
    _ = _ := congrFun (@e₃ (fun Υ ↦ z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ)) z₂
        fun Υ hΥ ↦ hz Υ hΥ) l

/-- **The bond phase of type `3` of the projected level-zero photon field at a lifted site**
(QED3.tex 31a47c5 l.13271–13274 at `k = 0`, the factors `exp(± i q Z(c, c₃))` of the first
vertex): under the premises of `projectedFluctuationFamily_levelZero_apply_eq_of_component`, if the
site of the chamber site `y` of the top torus reduces to the site of `x`, the two have the same
chamber label, and the cube of the site of `y` lies in `D`, then the bond phases of type `3` of
`e^{iqZ}` at `x` (the projection at `(z₁, t₁)`) and at `y` (the top family at `(z₂, t₂)`)
agree. -/
theorem bondPhaseC_projectedFluctuationFamily_levelZero_eq_of_lift (hL : Odd L) (hM : Odd M)
    (hK'' : Odd K'') (h : K' ∣ K'') (hLM : L ∣ M) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (q : ℝ)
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
    {x : ChamberSite (L ^ 0 * (L * (M * K')))} {y : ChamberSite (L ^ 0 * (L * (M * K'')))}
    (hxy : torusReduce (Fin 3) (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L
      (mul_dvd_mul_left M h))) y.1 = x.1) (hy : y.2 = x.2)
    (hyD : cubeIndex M (L * K'') y.1 ∈ D) :
    bondPhaseC (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
        (expLinkC q fun c ↦ projectedFluctuationFamily hL h
          (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) z₁ (fun j ↦ t₁ (.inl j))
          (LatticeLink.equivCubicalCell.symm c)) x (Fin.last 3) =
      bondPhaseC (ZMod.torusCast (L ^ 0 * (L * (M * K''))))
        (expLinkC q fun c ↦ weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE z₂
          (fun j ↦ t₂ (.inl j)) (LatticeLink.equivCubicalCell.symm c)) y (Fin.last 3) := by
  have hZ : ∀ (a : Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (μ : Fin 3),
      cubeIndex M (L * K'') a ∈ D ∨ cubeIndex M (L * K'') (a + Pi.single μ 1) ∈ D →
      projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE)
          z₁ (fun j ↦ t₁ (.inl j)) ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ 0)
            (mul_dvd_mul_left L (mul_dvd_mul_left M h))) a, μ⟩ =
        weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE z₂ (fun j ↦ t₂ (.inl j))
          ⟨a, μ⟩ :=
    fun a μ hl ↦ projectedFluctuationFamily_levelZero_apply_eq_of_component hL hM hK'' h hLM bE
      z₁ z₂ t₁ ht hc ha hat hD hR hz ⟨a, μ⟩ hl
  have hb : projectedFluctuationFamily hL h
        (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) z₁ (fun j ↦ t₁ (.inl j))
        (LatticeLink.equivCubicalCell.symm (bondLink (ZMod.torusCast (L ^ 0 * (L * (M * K')))) x)) =
      weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE z₂ (fun j ↦ t₂ (.inl j))
        (LatticeLink.equivCubicalCell.symm
          (bondLink (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) y)) := by
    simp only [bondLink, hy]
    split_ifs
    · simp only [LatticeLink.equivCubicalCell_symm_linkEquiv]
      rw [← hZ y.1 _ (.inl hyD), hxy]
    · have hm : cubeIndex M (L * K'') (y.1 - ZMod.torusCast (L ^ 0 * (L * (M * K'')))
          (Pi.single (x.2.right 0) 1) + Pi.single (x.2.right 0) 1) ∈ D := by
        rw [ZMod.torusCast_single, sub_add_cancel]
        exact hyD
      have hcast : torusReduce (Fin 3) (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L
          (mul_dvd_mul_left M h))) (ZMod.torusCast (L ^ 0 * (L * (M * K'')))
            (Pi.single (x.2.right 0) 1)) =
          ZMod.torusCast (L ^ 0 * (L * (M * K'))) (Pi.single (x.2.right 0) 1) := by
        funext ν
        rw [torusReduce_apply, ZMod.torusCast_apply, ZMod.torusCast_apply, map_intCast]
      simp only [LatticeLink.equivCubicalCell_symm_linkEquiv]
      rw [← hZ _ _ (.inr hm), map_sub, hcast, hxy]
  rw [bondPhaseC_last, bondPhaseC_last, hy]
  simp only [expLinkC, hb]

/-- **The level-zero first families of the projected family and of the top family along a signed
lift** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13271–13274 at `k = 0`; the first
vertex eq:rg-step-first-vertex at the site measure `1/48`, l.13212–13215): on the smaller torus
the projection of the top's own level-zero photon family at the coordinates `z₁` and the
parameters `t₁`, on the top torus the top family at `z₂` and `t₂`. Let `e` map the chamber sites
over the cube set `X` injectively onto the sites over `f(X)` (`f` injective) by lifts: the site of
`e x` reduces to the site of `x` and the chamber label is kept; let the four generator families
transport with reciprocal factors `ε`, `εb` as in `map_levelZeroFirstFamily_image`. Under the
premises of `projectedFluctuationFamily_levelZero_apply_eq_of_component` for `t₁`, `t₂` and with
the cube of the site of every `e x` in `D`, all three first families correspond under `φ`. -/
theorem map_levelZeroFirstFamily_projectedFluctuationFamily_image (hL : Odd L) (hM : Odd M)
    (hK'' : Odd K'') (h : K' ∣ K'') (hLM : L ∣ M) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {sc : ℕ} {s : Type*}
    [DecidableEq s] [Fintype s] [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K''))) sc s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ q : ℝ)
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
    (∀ x ∈ S₁, cubeIndex M (L * K'') (e x).1 ∈ D) →
    φ (levelZeroFirstFamily (sc := sc) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K')))) q
        (projectedFluctuationFamily hL h
          (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) z₁) i X t₁) =
      levelZeroFirstFamily (sc := sc) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) q
        (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE z₂) i (X.image f) t₂ := by
  intro S₁ S₂ he hsite hε hψ hψb hχ hχb hlift hDe
  have hb : ∀ x ∈ S₁, bondPhaseC (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
        (expLinkC q fun c ↦ projectedFluctuationFamily hL h
          (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) z₁ (fun j ↦ t₁ (.inl j))
          (LatticeLink.equivCubicalCell.symm c)) x (Fin.last 3) =
      bondPhaseC (ZMod.torusCast (L ^ 0 * (L * (M * K''))))
        (expLinkC q fun c ↦ weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE z₂
          (fun j ↦ t₂ (.inl j)) (LatticeLink.equivCubicalCell.symm c)) (e x) (Fin.last 3) :=
    fun x hx ↦ bondPhaseC_projectedFluctuationFamily_levelZero_eq_of_lift hL hM hK'' h hLM bE q
      z₁ z₂ t₁ ht hc ha hat hD hR hz (hlift x hx).1 (hlift x hx).2 (hDe x hx)
  refine map_levelZeroFirstFamily_image γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
    (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) q
    (projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE)
      z₁) (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE z₂) t₁ t₂ φ hf e ε εb X i
    he hsite hε hψ hψb hχ hχb (fun x hx α β ↦ ?_) (fun x hx α β ↦ ?_)
  · rw [hb x hx, (hlift x hx).2]
  · rw [bondPhaseC_chamberNeighbor, bondPhaseC_chamberNeighbor, hb x hx, chamberNeighbor_snd,
      chamberNeighbor_snd, (hlift x hx).2]

end AbelianGauge
