/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLiftWitness
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianSignedInjection

/-!
# The signed cover map on the fluctuation modes

QED3.tex 31a47c5, prop:rgcov-common-lifts (l.13070–13093: "the covering generators identify the
local Grassmann algebras, preserving degrees, bars and coefficient norms"; "independent covering
generators, their ordering signs and their measures are the same"; l.13075–13076, "at `k = 0`
use chamber `W`"), for the fluctuation generators of level zero. Over a finite set `B` of
covering sites the fluctuation modes are `CoverSite B × s` (a covering chamber site and a spin:
the index set of the ordinary covering legs of `CoverLeg`), and their generators go to the torus
`(ℤ/N)³` by the reduction of the site with the antiperiodic sign of the site, as the legs do under
`coverGenMap` (`Extraction.coverGenMap_comp_extendByZero_lexMap_inl`).

* `Extraction.coverSpinorGenMap` (PROVISIONAL DEFINITION, a linear map of generators built from
  `coverSiteProj` and `OddCover.latticeFermionSign`): on a set `B` on which the reduction to
  `(ℤ/N)³` is injective, `e_{((z, l), a), b} ↦ σ_N(z) e_{((pr_N z, l), a), b}`
  (`Extraction.coverSpinorGenMap_single`); without the injectivity `Function.extend` keeps one
  chosen preimage of a torus generator, and the other generators over it go to `0`.
* `Extraction.coverGenMap_comp_extendByZero_lexMap_inl`: on the ordinary legs it is `coverGenMap`
  (the modes and the ordinary legs have one sign convention).
* `Extraction.diagonalGaussianMoment_coverSpinorGenMap_pair`: on a set `B` on which the reduction
  is injective it preserves the pairings of ordered products of two generators for every mode
  weights carried by the reduction (the hypothesis `hi` of
  `val_fluctuationLogarithm_image_eq_map_of_localTerms` from the cover to the torus; proof of
  thm:rgcov-step-comparison l.13277–13279, "pairings of ordered products for the identity
  covariance agree").
* `Extraction.copySpinorMap_comp_coverSpinorGenMap`,
  `Extraction.copyAlgMap_comp_map_coverSpinorGenMap_prodMap_coverGenMap`: the signed generator map
  between the two tori after the cover map of the smaller torus is the cover map of the top
  torus, on the modes and on the modes and legs together (with `copyLegMap_comp_coverGenMap`).

The covering spinors over a covering polymer of `ChamberDirac.CoverChart` (`CoverSpinor`,
`coverSpinor`) are an index map over the cubes of a polymer with no sign and no bar; the maps
here are over the site set `B` of the covering legs, so that the modes and the ordinary legs
have the same index set and sign.

NOT HERE, said first: the range of the finite activity in the image of the two cover maps, the
cover local terms, the polymer correspondence and the comparison of the logarithms. NARROWER
THAN THE PRINT: level zero only. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

namespace Extraction

open OddCover

/-- PROVISIONAL DEFINITION (data only; a linear map of generators). **The signed cover map on the
fluctuation modes over `B`** (QED3.tex 31a47c5 prop:rgcov-common-lifts l.13070–13093 at `k = 0`;
the spinor form of `coverGenMap`, `coverGenMap_comp_extendByZero_lexMap_inl`): on a set `B` on
which the reduction to `(ℤ/N)³` is injective, the generator of the mode `((z, l), a)` with bar `b`
goes to the antiperiodic sign `σ_N(z)` times the generator of `((pr_N z, l), a)` with the same bar
(`coverSpinorGenMap_single`). Without the injectivity the extension by zero (`Function.extend`)
keeps one chosen preimage of a torus generator: the other generators over it go to `0`, and no
statement is made there. -/
def coverSpinorGenMap (B : Finset (Fin 3 → ℤ)) (s : Type*) (N : ℕ) :
    ((CoverSite B × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) :=
  Function.ExtendByZero.linearMap ℂ ℂ
      (lexMap (Prod.map (coverSiteProj (B := B) N) (id : s → s))) ∘ₗ
    LinearMap.mulLeft ℂ fun g : (CoverSite B × s) ×ₗ Fin 2 ↦
      latticeFermionSign N (((ofLex g).1.1.1 : B) : Fin 3 → ℤ)

variable {B : Finset (Fin 3 → ℤ)} {s : Type*}

/-- **The signed cover map on a generator**: `e_g ↦ σ_N(g) e_{pr_N g}`, on a set `B` on which
the reduction is injective (a witness of the definition: the image is a signed generator). -/
theorem coverSpinorGenMap_single {N : ℕ} [DecidableEq ((CoverSite B × s) ×ₗ Fin 2)]
    [DecidableEq ((ChamberSite N × s) ×ₗ Fin 2)]
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) (g : (CoverSite B × s) ×ₗ Fin 2) :
    coverSpinorGenMap B s N (Pi.single g 1) =
      latticeFermionSign N (((ofLex g).1.1.1 : B) : Fin 3 → ℤ) •
        Pi.single (lexMap (Prod.map (coverSiteProj (B := B) N) (id : s → s)) g) 1 :=
  extendByZero_comp_mulLeft_single
    (lexMap_injective ((coverSiteProj_injective hB).prodMap Function.injective_id)) _ g

/-- **The signed cover map preserves the pairings of ordered products** (QED3.tex 31a47c5, proof
of thm:rgcov-step-comparison l.13277–13279; the hypothesis `hi` of
`val_fluctuationLogarithm_image_eq_map_of_localTerms`): on a set `B` on which the reduction to
`(ℤ/N)³` is injective, for mode weights `ν` of the cover and `ν'` of the torus with
`ν' (pr_N t) = ν t` (at level zero both are the constant `1/48`), the normalized Gaussian pairing
of the images of two generators is the pairing of the generators
(`diagonalGaussianMoment_extendByZero_comp_mulLeft_pair`, `latticeFermionSign_mul_self`). -/
theorem diagonalGaussianMoment_coverSpinorGenMap_pair {N : ℕ} [NeZero N] [Fintype s]
    [LinearOrder (CoverSite B × s)] [LinearOrder (ChamberSite N × s)]
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) (ν : CoverSite B × s → ℂˣ)
    (ν' : ChamberSite N × s → ℂˣ)
    (hν : ∀ t, ν' (Prod.map (coverSiteProj (B := B) N) (id : s → s) t) = ν t)
    (u v : (CoverSite B × s) ×ₗ Fin 2 → ℂ) :
    diagonalGaussianMoment ν'
        (ι ℂ (coverSpinorGenMap B s N u) * ι ℂ (coverSpinorGenMap B s N v)) =
      diagonalGaussianMoment ν (ι ℂ u * ι ℂ v) := by
  unfold coverSpinorGenMap
  exact diagonalGaussianMoment_extendByZero_comp_mulLeft_pair
    ((coverSiteProj_injective hB).prodMap Function.injective_id) ν ν' hν
    (c := fun g : (CoverSite B × s) ×ₗ Fin 2 ↦
      latticeFermionSign N (((ofLex g).1.1.1 : B) : Fin 3 → ℤ))
    (fun t ↦ latticeFermionSign_mul_self N ((t.1.1 : B) : Fin 3 → ℤ)) u v

/-- **On the ordinary legs the signed cover map of the modes is `coverGenMap`** (QED3.tex
31a47c5 prop:rgcov-common-lifts l.13070–13093; the modes and the ordinary covering legs have the
same index set `CoverSite B × s` and the same sign convention): on a set `B` on which the
reduction to `(ℤ/N)³` is injective, `coverGenMap` after the inclusion of the generators of the
ordinary covering legs is the inclusion of the generators of the ordinary legs of the torus after
`coverSpinorGenMap` (`coverGenMap_single`, `coverSpinorGenMap_single`, `extendByZero_single`). -/
theorem coverGenMap_comp_extendByZero_lexMap_inl {N sc : ℕ} [NeZero N] [Finite s]
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) :
    coverGenMap (sc := sc) hB ∘ₗ Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inl : CoverSite B × s → CoverLeg B sc s)) =
      Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inl : ChamberSite N × s → ActivityLeg N sc s)) ∘ₗ
        coverSpinorGenMap B s N := by
  classical
  have : Fintype s := Fintype.ofFinite s
  have : Fintype ((CoverSite B × s) ×ₗ Fin 2) :=
    inferInstanceAs (Fintype ((CoverSite B × s) × Fin 2))
  refine LinearMap.pi_ext' fun g ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.single_apply]
  rw [extendByZero_single (lexMap_injective Sum.inl_injective), coverGenMap_single hB,
    coverSpinorGenMap_single hB, map_smul,
    extendByZero_single (lexMap_injective Sum.inl_injective)]
  rfl

/-- **The signed generator map after the signed cover map of the smaller torus, on a generator**
([CV1, Proposition 5.1], the spinor form of `copyLegMap_coverGenMap_single`):
`Φ (ι^T e_g) = ι^{T+1} e_g` for the mode generators over `B` (the lift with nonzero sign of a
site of the copy is unique by the injectivity on `B`; `copySign_latticeProj`). -/
theorem copySpinorMap_coverSpinorGenMap_single {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hN : N₁ ∣ N₂) (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    [DecidableEq ((CoverSite B × s) ×ₗ Fin 2)] (g : (CoverSite B × s) ×ₗ Fin 2) :
    copySpinorMap hN B s (coverSpinorGenMap B s N₁ (Pi.single g 1)) =
      coverSpinorGenMap B s N₂ (Pi.single g 1) := by
  classical
  obtain ⟨⟨⟨⟨⟨z, hz⟩, l⟩, a⟩, b⟩, rfl⟩ := toLex.surjective g
  have hB₂ := injOn_latticeProj_of_dvd hN hB
  have hcopy : copySpinorMap hN B s
      (Pi.single (toLex (((latticeProj N₁ z, l), a), b) : (ChamberSite N₁ × s) ×ₗ Fin 2) 1) =
      copySign N₁ N₂ B (latticeProj N₂ z) •
        Pi.single (toLex (((latticeProj N₂ z, l), a), b) : (ChamberSite N₂ × s) ×ₗ Fin 2) 1 := by
    refine LinearMap.mulLeft_comp_funLeft_single _ _ ?_ ?_ fun j' hj' hρ ↦ ?_
    · simp only [ofLex_toLex, torusReduce_latticeProj hN]
    · rfl
    · obtain ⟨⟨⟨⟨y, l'⟩, a'⟩, b'⟩, rfl⟩ := toLex.surjective j'
      simp only [ofLex_toLex, toLex_inj, Prod.mk.injEq] at hj' hρ ⊢
      obtain ⟨⟨⟨hy, rfl⟩, rfl⟩, rfl⟩ := hρ
      refine ⟨⟨⟨?_, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨z', hz', rfl⟩ := mem_image.1 (mem_of_copySign_ne_zero hj')
      rw [torusReduce_latticeProj hN] at hy
      rw [hB (mem_coe.2 hz') (mem_coe.2 hz) hy]
  rw [coverSpinorGenMap_single hB, coverSpinorGenMap_single hB₂, map_smul]
  change latticeFermionSign N₁ z • copySpinorMap hN B s
      (Pi.single (toLex (((latticeProj N₁ z, l), a), b) : (ChamberSite N₁ × s) ×ₗ Fin 2) 1) =
    latticeFermionSign N₂ z •
      Pi.single (toLex (((latticeProj N₂ z, l), a), b) : (ChamberSite N₂ × s) ×ₗ Fin 2) 1
  rw [hcopy, smul_smul, copySign_latticeProj hB₂ hz, ← mul_assoc, latticeFermionSign_mul_self,
    one_mul]

/-- **`Φ ∘ ι^T = ι^{T+1}` on the fluctuation modes over `B`** (the linear maps; the spinor form
of `copyLegMap_comp_coverGenMap`): the signed generator map `copySpinorMap` between the tori of
sides `N₁ ∣ N₂` after the signed cover map of the smaller torus is the signed cover map of the
top torus, on a set `B` on which the reduction to the smaller torus is injective. -/
theorem copySpinorMap_comp_coverSpinorGenMap {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hN : N₁ ∣ N₂)
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ))) [Finite s] :
    copySpinorMap hN B s ∘ₗ coverSpinorGenMap B s N₁ = coverSpinorGenMap B s N₂ := by
  classical
  have : Fintype s := Fintype.ofFinite s
  have : Fintype ((CoverSite B × s) ×ₗ Fin 2) :=
    inferInstanceAs (Fintype ((CoverSite B × s) × Fin 2))
  refine LinearMap.pi_ext' fun g ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.single_apply]
  exact copySpinorMap_coverSpinorGenMap_single hN hB g

/-- **`Φ ∘ ι^T = ι^{T+1}` on the fluctuation modes and the legs over `B`** (the algebra maps of
the generators of the two level-zero logarithms; [CV1, Proposition 5.1], QED3.tex 31a47c5
prop:rgcov-common-lifts l.13070–13093): `copyAlgMap` after the algebra map of the two cover maps
of the smaller torus (`coverSpinorGenMap` on the modes, `coverGenMap` on the legs) is the algebra
map of the two cover maps of the top torus (`copySpinorMap_comp_coverSpinorGenMap`,
`copyLegMap_comp_coverGenMap`; `2 s_c < N₁` separates the two sites of a pair). -/
theorem copyAlgMap_comp_map_coverSpinorGenMap_prodMap_coverGenMap {N₁ N₂ sc : ℕ} [NeZero N₁]
    [NeZero N₂] (hN : N₁ ∣ N₂) (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    [Finite s] [LinearOrder (ActivityLeg N₁ sc s)] [LinearOrder (ActivityLeg N₂ sc s)]
    (h2 : 2 * sc < N₁) :
    (copyAlgMap hN B sc s).comp
        (ExteriorAlgebra.map ((coverSpinorGenMap B s N₁).prodMap (coverGenMap hB))) =
      ExteriorAlgebra.map ((coverSpinorGenMap B s N₂).prodMap
        (coverGenMap (injOn_latticeProj_of_dvd hN hB))) := by
  unfold copyAlgMap
  rw [ExteriorAlgebra.map_comp_map, LinearMap.prodMap_comp,
    copySpinorMap_comp_coverSpinorGenMap hN hB, copyLegMap_comp_coverGenMap hN hB h2]

end Extraction

end AbelianGauge
