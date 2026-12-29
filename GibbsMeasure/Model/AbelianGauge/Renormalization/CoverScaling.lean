/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverLegs
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLattice

/-!
# The block scaling of the covering generators

[CV1, eq:rgcov-scaling-intertwining]: "The scaling rules on the common generators are
`ψ(x) ↦ L⁻¹ ψ(x/L)` and `χ(x, x') ↦ L^{-1-α} χ(x/L, x'/L)`. They preserve the chamber label and
the period signs. Thus `S_L ι_{LŨ} = ι_Ũ S_L`."

* `coverScaleLeg`, `coverLegScaling`: the block scaling `S̃` of the covering generators over `B`,
  the covering side of `scaleLeg` and `chamberLegScaling` (chamber label, spin and bar kept, the
  factor `L⁻¹` on the ordinary and `L^{-1-α}` on the Hölder generators, pairs at sup distance at
  most `s_c ≤ s_c'`); `coverLegScaling_single`.
* `chamberLegScaling_comp_coverGenMap`: **`S_L ∘ ι = ι' ∘ S̃`**, the premise `hS` of
  `reblockFamily_eq_map_sum_coverReblockingSet` at the chamber block scaling
  (`scaleLeg_coverLegProj`, `coverGenSign_coverScaleLeg`);
  `reblockFamily_chamberLegScaling_eq_map_sum_coverReblockingSet` is that theorem at these maps.

The carrier reads the photon sites of both levels on one fine torus (`scaleLeg` relabels them
through `siteCast`; the division by `L` is the change of the cube side), so the covering set `B`
of CV1's `LŨ` and `Ũ` is one set of fine covering sites, and the period signs of a covering site
are the same at both levels.

## References

* [CV1] *Cover agreement and common tuning* (`CVM1.tex`), eq:rgcov-scaling-intertwining
  (line 1904).
* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex`),
  eq:rg-leg-scaling.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge.Extraction

open OddCover

variable {B : Finset (Fin 3 → ℤ)} {sc sc' : ℕ} {s : Type*}

/-- **The relabelling of a covering leg by the block scaling** (the covering side of `scaleLeg`):
sites, chamber label and spin are kept; a Hölder pair at sup distance at most `s_c` is a pair at
sup distance at most `s_c' ≥ s_c`. -/
def coverScaleLeg (hsc : sc ≤ sc') : CoverLeg B sc s → CoverLeg B sc' s :=
  Sum.map id fun ζ ↦
    ((⟨ζ.1.1, ζ.1.2.1, fun μ ↦ (ζ.1.2.2 μ).trans (by exact_mod_cast hsc)⟩ : CoverPair B sc'), ζ.2)

theorem coverScaleLeg_injective (hsc : sc ≤ sc') :
    Function.Injective (coverScaleLeg (B := B) (s := s) hsc) := by
  rintro (ξ | ζ) (ξ' | ζ') h <;> simp only [coverScaleLeg, Sum.map_inl, Sum.map_inr, id,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · rw [h]
  · rw [Prod.ext_iff] at h
    obtain ⟨h₁, h₂⟩ := h
    have h₁ := congrArg Subtype.val h₁
    exact congrArg Sum.inr (Prod.ext (Subtype.ext h₁) h₂)

theorem isRight_coverScaleLeg (hsc : sc ≤ sc') (ξ : CoverLeg B sc s) :
    (coverScaleLeg hsc ξ).isRight = ξ.isRight := by
  rcases ξ with ξ | ζ <;> rfl

theorem toLex_coverScaleLeg_injective (hsc : sc ≤ sc') :
    Function.Injective fun g : CoverLeg B sc s ×ₗ Fin 2 ↦
      (toLex (coverScaleLeg hsc (ofLex g).1, (ofLex g).2) : CoverLeg B sc' s ×ₗ Fin 2) :=
  fun a b h ↦ by
    have := congrArg ofLex h
    simp only [ofLex_toLex, Prod.mk.injEq] at this
    exact ofLex.injective (Prod.ext (coverScaleLeg_injective hsc this.1) this.2)

variable [Finite s] [LinearOrder (CoverLeg B sc s)]

/-- **The block scaling of the covering generators** `S̃` ([CV1, eq:rgcov-scaling-intertwining],
the covering side of `chamberLegScaling`): `ψ(x) ↦ L⁻¹ ψ(x)` and `χ(x, x') ↦ L^{-1-α} χ(x, x')`,
both bars, the pairs at sup distance at most `s_c' ≥ s_c`. -/
def coverLegScaling (hsc : sc ≤ sc') (L α : ℝ) :
    (CoverLeg B sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (CoverLeg B sc' s ×ₗ Fin 2 → ℂ) :=
  Function.ExtendByZero.linearMap ℂ ℂ
      (fun g ↦ toLex (coverScaleLeg hsc (ofLex g).1, (ofLex g).2)) ∘ₗ
    monomialSubst (Equiv.refl _) fun g ↦
      (((if (ofLex g).1.isRight then L ^ (-1 - α) else L ^ (-1 : ℝ)) : ℝ) : ℂ)

variable [DecidableEq s]

/-- **The block scaling of a covering generator**: `S̃ e_g = c_g e_{S̃ g}`. -/
theorem coverLegScaling_single (hsc : sc ≤ sc') (L α : ℝ) (g : CoverLeg B sc s ×ₗ Fin 2) :
    coverLegScaling hsc L α (Pi.single g 1) =
      (((if (ofLex g).1.isRight then L ^ (-1 - α) else L ^ (-1 : ℝ)) : ℝ) : ℂ) •
        Pi.single (toLex (coverScaleLeg hsc (ofLex g).1, (ofLex g).2)) 1 := by
  have := Fintype.ofFinite s
  have hinj := toLex_coverScaleLeg_injective (B := B) (s := s) hsc
  rw [← Pi.basisFun_apply, coverLegScaling, LinearMap.comp_apply, monomialSubst_basisFun,
    Equiv.refl_apply, map_smul, Pi.basisFun_apply]
  congr 1
  funext j
  rw [Function.ExtendByZero.linearMap_apply]
  by_cases h : ∃ i : CoverLeg B sc s ×ₗ Fin 2,
      toLex (coverScaleLeg hsc (ofLex i).1, (ofLex i).2) = j
  · obtain ⟨i, rfl⟩ := h
    rw [hinj.extend_apply, Pi.single_apply, Pi.single_apply]
    exact if_congr hinj.eq_iff.symm rfl rfl
  · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Pi.single_eq_of_ne]
    rintro rfl
    exact h ⟨g, rfl⟩

section Torus

variable {T T' : ℕ}

omit [Finite s] [LinearOrder (CoverLeg B sc s)] [DecidableEq s] in
/-- The scaling relabels the reduction of a covering leg as the reduction of its scaling. -/
theorem scaleLeg_coverLegProj [NeZero T] [NeZero T'] (hT : T = T') (hsc : sc ≤ sc')
    (hB : Set.InjOn (latticeProj T) (B : Set (Fin 3 → ℤ)))
    (hB' : Set.InjOn (latticeProj T') (B : Set (Fin 3 → ℤ))) (ξ : CoverLeg B sc s) :
    scaleLeg hT hsc (coverLegProj hB ξ) = coverLegProj hB' (coverScaleLeg hsc ξ) := by
  subst hT
  rcases ξ with ξ | ζ
  · simp [scaleLeg, coverLegProj, coverScaleLeg, siteCast_rfl]
  · simp only [scaleLeg, coverLegProj, coverScaleLeg, Sum.map_inr, Prod.map, id, siteCast_rfl,
      Sum.inr.injEq]
    exact Prod.ext (Subtype.ext (by simp [coverPairProj])) rfl

omit [Finite s] [LinearOrder (CoverLeg B sc s)] [DecidableEq s] in
theorem coverGenSign_coverScaleLeg (N : ℕ) (hsc : sc ≤ sc') (g : CoverLeg B sc s ×ₗ Fin 2) :
    coverGenSign N (toLex (coverScaleLeg hsc (ofLex g).1, (ofLex g).2) :
      CoverLeg B sc' s ×ₗ Fin 2) = coverGenSign N g := by
  rcases h : (ofLex g).1 with ξ | ζ <;> simp [coverGenSign, coverScaleLeg, h]

omit [DecidableEq s] in
/-- **The block scaling intertwines the identifications** `S_L ∘ ι = ι' ∘ S̃` ([CV1,
eq:rgcov-scaling-intertwining] at the carrier objects; the premise `hS` of
`reblockFamily_eq_map_sum_coverReblockingSet`): the chamber block scaling of the torus generators
after the identification `ι = coverGenMap` of the covering generators at the cube side `s_c` is
the identification at `s_c'` after the covering block scaling. -/
theorem chamberLegScaling_comp_coverGenMap [NeZero T] [NeZero T']
    [LinearOrder (ActivityLeg T sc s)] [LinearOrder (ActivityLeg T' sc' s)] (hT : T = T')
    (hsc : sc ≤ sc') (L α : ℝ) (hB : Set.InjOn (latticeProj T) (B : Set (Fin 3 → ℤ)))
    (hB' : Set.InjOn (latticeProj T') (B : Set (Fin 3 → ℤ))) :
    chamberLegScaling hT hsc L α ∘ₗ coverGenMap (sc := sc) (s := s) hB =
      coverGenMap (sc := sc') hB' ∘ₗ coverLegScaling hsc L α := by
  have := Classical.decEq s
  have := Fintype.ofFinite s
  refine (Pi.basisFun ℂ _).ext fun i ↦ ?_
  have hidx : toLex (scaleLeg hT hsc (ofLex (coverGenProj hB i)).1,
      (ofLex (coverGenProj hB i)).2) =
        coverGenProj hB' (toLex (coverScaleLeg hsc (ofLex i).1, (ofLex i).2)) := by
    simp only [coverGenProj, ofLex_toLex, scaleLeg_coverLegProj hT hsc hB hB']
  have hc : (ofLex (coverGenProj hB i)).1.isRight = (ofLex i).1.isRight := by
    simp only [coverGenProj, ofLex_toLex, coverLegProj, Sum.isRight_map]
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, coverGenMap_single,
    coverLegScaling_single, map_smul, map_smul, chamberLegScaling_single, coverGenMap_single,
    smul_smul, smul_smul, coverGenSign_coverScaleLeg, hidx, hc, mul_comm]
  congr 2
  exact congrArg (coverGenSign · i) hT

omit [DecidableEq s] in
/-- **The reblocked family on a flat block set at the chamber block scaling** ([CV1,
eq:rgcov-reblocked-comparison] with eq:rgcov-scaling-intertwining):
`reblockFamily_eq_map_sum_coverReblockingSet` at `S_L = chamberLegScaling` (factor `L`),
`ι = coverGenMap`, `S̃ = coverLegScaling`, its premise `hS` discharged by
`chamberLegScaling_comp_coverGenMap`. If each scaled summand at the reduction of a covering
polymer `Z` is `ι (x Z)`, the reblocked family at `Y` is `ι'` of the covering sum `∑_Z S̃ (x Z)`. -/
theorem reblockFamily_chamberLegScaling_eq_map_sum_coverReblockingSet {C₁ D₀ D₁ : Type*}
    [NeZero T] [NeZero T'] [LinearOrder (ActivityLeg T sc s)] [LinearOrder (ActivityLeg T' sc' s)]
    {L N' : ℕ} [NeZero L] [NeZero N'] {Yc : Finset (Fin 3 → ℤ)}
    [Fintype (coverReblockingSet L Yc)] [DecidableEq C₁]
    (hspan : ∀ y ∈ Yc, ∀ y' ∈ Yc, ∀ μ, |y μ - y' μ| + 2 ≤ N')
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * N')))}
    {cls : Finset (Fin 3 → ZMod (L * N')) → Finset C₁} {Y : Finset C₁}
    (h𝒳 : ∀ X, X ∈ 𝒳 ∧ cls X = Y ↔ X ∈ torusReblockingSet L N' Yc) (hT : T = T')
    (hsc : sc ≤ sc') (α : ℝ) (hB : Set.InjOn (latticeProj T) (B : Set (Fin 3 → ℤ)))
    (hB' : Set.InjOn (latticeProj T') (B : Set (Fin 3 → ℤ))) (scale : D₁ → D₀)
    (E : Finset (Fin 3 → ZMod (L * N')) → D₀ →
      ExteriorAlgebra ℂ (ActivityLeg T sc s ×ₗ Fin 2 → ℂ)) (ζ : D₁)
    (x : coverReblockingSet L Yc → ExteriorAlgebra ℂ (CoverLeg B sc s ×ₗ Fin 2 → ℂ))
    (hx : ∀ Z, E (Z.1.image (latticeProj (L * N'))) (scale ζ) = map (coverGenMap hB) (x Z)) :
    reblockFamily 𝒳 cls (chamberLegScaling hT hsc (L : ℝ) α) scale E Y ζ =
      map (coverGenMap hB') (∑ Z, map (coverLegScaling hsc (L : ℝ) α) (x Z)) :=
  reblockFamily_eq_map_sum_coverReblockingSet hspan h𝒳 _ scale E ζ
    (chamberLegScaling_comp_coverGenMap hT hsc (L : ℝ) α hB hB') x hx

end Torus

end AbelianGauge.Extraction
