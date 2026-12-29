/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverLegs

/-!
# The covering generators over a subset of the covering sites

For finite sets `B₀ ⊆ B` of covering sites, the covering legs over `B₀` are covering legs over
`B` (`Extraction.coverLegIncl`), and the identification `coverGenMap` of the covering generators
over `B` with the torus generators, after the extension by zero along that inclusion, is the
identification over `B₀`. So an element of a torus algebra that is the image of a covering
element over `B₀` is the image of a covering element over every larger set `B` on which the
reduction is injective, and the SAME element over `B` serves every torus.

QED3.tex 31a47c5 l.13095–13097 with prop:rgcov-common-lifts l.13070–13076: agreement on flat
polymers (`Extraction.AgreeOnFlat`) is asked at every set `B` that contains the sites over the
cubes within one of the covering polymer, while the comparison of the local calculus produces its
covering element over the sites of one admissible set.

* `Extraction.coverSiteIncl`, `Extraction.coverPairIncl`, `Extraction.coverLegIncl`: the
  inclusions of the covering sites, Hölder pairs and legs; they are injective and commute with
  the reductions.
* `Extraction.coverGenMap_comp_extendByZero_lexMap_coverLegIncl`: `coverGenMap` over `B` after
  the extension by zero along the inclusion is `coverGenMap` over `B₀`.
* `Extraction.map_coverGenMap_map_extendByZero_lexMap_coverLegIncl`: the same for the algebra
  maps.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge

namespace AbelianGauge

namespace Extraction

open OddCover

variable {B₀ B : Finset (Fin 3 → ℤ)} {sc N : ℕ} {s : Type*}

/-- **The covering chamber sites over `B₀` are covering chamber sites over a larger set `B`.** -/
def coverSiteIncl (h : B₀ ⊆ B) (v : CoverSite B₀) : CoverSite B :=
  (⟨(v.1 : Fin 3 → ℤ), h v.1.2⟩, v.2)

theorem coverSiteIncl_injective (h : B₀ ⊆ B) : Function.Injective (coverSiteIncl h) := by
  rintro ⟨⟨x, hx⟩, g⟩ ⟨⟨y, hy⟩, g'⟩ e
  simp only [coverSiteIncl, Prod.mk.injEq, Subtype.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rfl

/-- The inclusion of the covering sites keeps the reduction onto every torus. -/
theorem coverSiteProj_coverSiteIncl (h : B₀ ⊆ B) (N : ℕ) (v : CoverSite B₀) :
    coverSiteProj N (coverSiteIncl h v) = coverSiteProj N v :=
  rfl

/-- **The covering Hölder pairs over `B₀` are covering Hölder pairs over a larger set `B`.** -/
def coverPairIncl (h : B₀ ⊆ B) (q : CoverPair B₀ sc) : CoverPair B sc :=
  (⟨(coverSiteIncl h q.1.1, coverSiteIncl h q.1.2),
    fun e ↦ q.2.1 (coverSiteIncl_injective h e), q.2.2⟩ :
      {q : CoverSite B × CoverSite B //
        q.1 ≠ q.2 ∧ ∀ μ, |(q.1.1 : Fin 3 → ℤ) μ - (q.2.1 : Fin 3 → ℤ) μ| ≤ sc})

theorem coverPairIncl_injective (h : B₀ ⊆ B) :
    Function.Injective (coverPairIncl (sc := sc) h) := by
  rintro ⟨⟨a, b⟩, ha⟩ ⟨⟨a', b'⟩, hb⟩ e
  have e' := congrArg Subtype.val e
  simp only [coverPairIncl, Prod.mk.injEq] at e'
  obtain rfl := coverSiteIncl_injective h e'.1
  obtain rfl := coverSiteIncl_injective h e'.2
  rfl

/-- The inclusion of the covering Hölder pairs keeps the reduction onto every torus on which the
reduction of `B` is injective. -/
theorem coverPairProj_coverPairIncl [NeZero N] (h : B₀ ⊆ B)
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) (q : CoverPair B₀ sc) :
    coverPairProj hB (coverPairIncl h q) = coverPairProj (hB.mono (Finset.coe_subset.2 h)) q :=
  rfl

/-- **The covering legs over `B₀` are covering legs over a larger set `B`**: the ordinary legs
`(x, β)` and the Hölder legs `(x, x', β)` with the same sites and labels. -/
def coverLegIncl (h : B₀ ⊆ B) : CoverLeg B₀ sc s → CoverLeg B sc s :=
  Sum.map (Prod.map (coverSiteIncl h) id) (Prod.map (coverPairIncl h) id)

theorem coverLegIncl_injective (h : B₀ ⊆ B) :
    Function.Injective (coverLegIncl (sc := sc) (s := s) h) :=
  ((coverSiteIncl_injective h).prodMap Function.injective_id).sumMap
    ((coverPairIncl_injective h).prodMap Function.injective_id)

/-- The inclusion of the covering legs keeps the reduction of the legs. -/
theorem coverLegProj_coverLegIncl [NeZero N] (h : B₀ ⊆ B)
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) (ξ : CoverLeg B₀ sc s) :
    coverLegProj hB (coverLegIncl h ξ) = coverLegProj (hB.mono (Finset.coe_subset.2 h)) ξ := by
  rcases ξ with ⟨a, β⟩ | ⟨q, β⟩ <;> rfl

/-- The inclusion of the covering generators keeps the reduction of the generators. -/
theorem coverGenProj_lexMap_coverLegIncl [NeZero N] (h : B₀ ⊆ B)
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) (g : CoverLeg B₀ sc s ×ₗ Fin 2) :
    coverGenProj hB (lexMap (coverLegIncl h) g) =
      coverGenProj (hB.mono (Finset.coe_subset.2 h)) g := by
  obtain ⟨x, b, rfl⟩ : ∃ x b, g = toLex (x, b) := ⟨(ofLex g).1, (ofLex g).2, rfl⟩
  rcases x with ⟨a, β⟩ | ⟨q, β⟩ <;> rfl

/-- The inclusion of the covering generators keeps the antiperiodic sign. -/
theorem coverGenSign_lexMap_coverLegIncl (h : B₀ ⊆ B) (N : ℕ) (g : CoverLeg B₀ sc s ×ₗ Fin 2) :
    coverGenSign N (lexMap (coverLegIncl h) g) = coverGenSign N g := by
  obtain ⟨x, b, rfl⟩ : ∃ x b, g = toLex (x, b) := ⟨(ofLex g).1, (ofLex g).2, rfl⟩
  rcases x with ⟨a, β⟩ | ⟨q, β⟩ <;> rfl

/-- **The identification of the covering generators over `B`, after the extension by zero along
the inclusion of the legs over `B₀ ⊆ B`, is the identification over `B₀`** (QED3.tex 31a47c5
prop:rgcov-common-lifts l.13070–13076: "The covering generators identify the local Grassmann
algebras"; the set of covering sites enters only through the generators it carries): on a set
`B` on which the reduction onto `(ℤ/N)³` is injective,
`coverGenMap hB ∘ extendByZero (lexMap (coverLegIncl h)) = coverGenMap (hB.mono h)`. At a torus
generator that is the reduction of a generator over `B₀` both sides read the signed coefficient
there (`Function.Injective.extend_apply`, the inclusion keeps reductions and signs); at every
other torus generator both sides vanish (`Function.extend_apply'`). -/
theorem coverGenMap_comp_extendByZero_lexMap_coverLegIncl [NeZero N] (h : B₀ ⊆ B)
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) :
    coverGenMap (sc := sc) (s := s) hB ∘ₗ
        Function.ExtendByZero.linearMap ℂ ℂ (lexMap (coverLegIncl h)) =
      coverGenMap (hB.mono (Finset.coe_subset.2 h)) := by
  have hι := lexMap_injective (coverLegIncl_injective (sc := sc) (s := s) h)
  have hp := coverGenProj_injective (sc := sc) (s := s) hB
  have hp₀ := coverGenProj_injective (sc := sc) (s := s) (hB.mono (Finset.coe_subset.2 h))
  refine LinearMap.ext fun v ↦ funext fun t ↦ ?_
  change Function.extend (coverGenProj hB)
      ((coverGenSign N : CoverLeg B sc s ×ₗ Fin 2 → ℂ) *
        Function.extend (lexMap (coverLegIncl h)) v 0) 0 t =
    Function.extend (coverGenProj (hB.mono (Finset.coe_subset.2 h)))
      ((coverGenSign N : CoverLeg B₀ sc s ×ₗ Fin 2 → ℂ) * v) 0 t
  by_cases ht : ∃ g₀, coverGenProj (hB.mono (Finset.coe_subset.2 h)) g₀ = t
  · obtain ⟨g₀, rfl⟩ := ht
    rw [hp₀.extend_apply, ← coverGenProj_lexMap_coverLegIncl h hB g₀, hp.extend_apply,
      Pi.mul_apply, Pi.mul_apply, hι.extend_apply, coverGenSign_lexMap_coverLegIncl]
  · rw [Function.extend_apply' _ _ _ ht]
    by_cases ht' : ∃ g, coverGenProj hB g = t
    · obtain ⟨g, rfl⟩ := ht'
      have hg : ¬∃ g₀, lexMap (coverLegIncl h) g₀ = g := fun ⟨g₀, hg₀⟩ ↦
        ht ⟨g₀, by rw [← coverGenProj_lexMap_coverLegIncl h hB g₀, hg₀]⟩
      rw [hp.extend_apply, Pi.mul_apply, Function.extend_apply' _ _ _ hg]
      simp only [Pi.zero_apply, mul_zero]
    · rw [Function.extend_apply' _ _ _ ht']

/-- **A covering element over `B₀` and its extension by zero to a larger set `B` have the same
image in every torus algebra** (the algebra maps of
`coverGenMap_comp_extendByZero_lexMap_coverLegIncl`): the form in which the covering element of
the comparison of the local calculus, found over the sites of an admissible set, is moved to an
arbitrary set `B` of `Extraction.AgreeOnFlat`. -/
theorem map_coverGenMap_map_extendByZero_lexMap_coverLegIncl [NeZero N] (h : B₀ ⊆ B)
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ)))
    (x : ExteriorAlgebra ℂ (CoverLeg B₀ sc s ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra.map (coverGenMap hB)
        (ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (coverLegIncl h))) x) =
      ExteriorAlgebra.map (coverGenMap (hB.mono (Finset.coe_subset.2 h))) x := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    coverGenMap_comp_extendByZero_lexMap_coverLegIncl h hB]

end Extraction

end AbelianGauge
