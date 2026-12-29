/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFlatRemainder
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLocalInteractionCopyLift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLiftWitness
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFirstFamilyCopyLiftSeam
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPolymerCorrespondence

/-!
# The incoming remainder on the generators of the first localization, on two tori

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison: "On small polymers the common constant and
quadratic coefficients, volume and measure identify (rg-local-extractions) … thus subtraction and
(rg-adjustment-definition) preserve agreement" (l.13217–13223) and "Incoming agreement and
coefficient locality identify their values at `(A_i + t Z_i, 𝒞_i)` on every `X ⊆ U_i`"
(l.13268–13269). The local calculus of the step reads the incoming activity through its normalized
remainder on the generators of the first localization (the argument `E` of
`chamberFiniteActivity` inside `chamberActivityLogarithmOf`: `remainderFamily` at the ordinary
generators `ordinaryGen`, of the extension by zero along `Sum.inr` of the extended activity). This
file transports that remainder from a torus to a cover of it along the signed generator map
`copyFirstLegMap`, from the agreement of the incoming activities on flat polymers
(`AgreeOnFlat`) alone.

* `Extraction.map_extendByZero_lexMap_inr_remainderFamily`: the remainder on the activity legs,
  extended by zero to the generators of the first localization, is the remainder of the extended
  family there, at any cubes, small-polymer set, signs and family (the general form of
  `map_extendByZero_remainderFamily_chamber`).
* `Extraction.remainderFamily_polymerLiftSign_eq_coverGenMap`: the remainder at the reduction of
  a covering polymer is the image `ι_{X̃}` of the remainder computed on the cover without signs
  (the form of `adjustFamily_remainderFamily_polymerLiftSign_eq_coverGenMap` without the
  adjustment; the half-period premise is asked on small polymers only).
* `Extraction.map_copyFirstLegMap_map_extendByZero_lexMap_inr`: on the activity legs the signed
  generator map of the first localization is `copyLegMap` (the algebra maps).
* **`Extraction.AgreeOnFlat.map_copyFirstLegMap_remainderFamily`**: for activities that agree on
  flat polymers, the signed generator map carries the remainder of the smaller torus at the
  reduction of a flat covering polymer `X` to that of the top torus at the reduction of `X`, at
  connection pairs of the domains whose lifts agree on the links meeting `B`.
* **`map_chamberLocalInteraction_copyLift_of_agreeOnFlat`**: hence the local terms of the two
  tori correspond along the cube lift (the premise `hE` of
  `map_chamberLocalInteraction_copyLift` is proved from the incoming agreement).

HYPOTHESES kept, each the print's own: the incoming agreement on flat polymers (l.13095–13097,
the hypothesis of thm:rgcov-step-comparison l.13184–13187); the connection pairs in the domains
and agreeing on the links meeting `B` (l.13095–13097); the smallness decided alike on the two
tori (l.13217–13219). Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  SimpleGraph

namespace AbelianGauge

open Extraction Polymer OddCover

namespace Extraction

/-- **The two readings of the normalized remainder agree** (the general form of
`map_extendByZero_remainderFamily_chamber`; `map_remainder_of_single` at the inclusion of the
activity legs): for any cubes of side `s_c`, small-polymer set `𝒮`, site signs `σ`, reference
connection `ζ₀` and family `F` on the activity legs, the remainder of `F`, extended by zero along
`Sum.inr` to the generators of the first localization, is the remainder there (ordinary
generators `ordinaryGen`) of the extended family. -/
theorem map_extendByZero_lexMap_inr_remainderFamily {N K sc : ℕ} [NeZero N] {s B₁ : Type*}
    [Fintype s] [Fintype B₁] [LinearOrder (FirstLeg N sc s B₁)]
    [LinearOrder (ActivityLeg N sc s)] (𝒮 : Finset (Finset (Fin 3 → ZMod K))) (ν : ℝ)
    (σ : Finset (Fin 3 → ZMod K) → ChamberSite N → ℂ) {D : Type*} (ζ₀ : D)
    (F : Finset (Fin 3 → ZMod K) → D → ExteriorAlgebra ℂ (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))
    (X : Finset (Fin 3 → ZMod K)) (ζ : D) :
    ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s B₁)))
        (remainderFamily (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
          (fun a : ChamberSite N × s ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
          (fun a : ChamberSite N × s ↦ (toLex (Sum.inl a, 1) : ActivityLeg N sc s ×ₗ Fin 2))
          𝒮 ν σ ζ₀ F X ζ) =
      remainderFamily (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
        (ordinaryGen N sc s B₁ 0) (ordinaryGen N sc s B₁ 1) 𝒮 ν σ ζ₀
        (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s B₁))) (F X ζ)) X ζ := by
  have hdisj : ∀ a b,
      (fun a : ChamberSite N × s ↦ (toLex (Sum.inl a, 1) : ActivityLeg N sc s ×ₗ Fin 2)) a ≠
        (fun a : ChamberSite N × s ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2)) b :=
    fun a b h ↦ by
      have h' := congrArg (fun z ↦ (ofLex z).2) h
      simp at h'
  simp only [remainderFamily]
  exact map_remainder_of_single (c := fun _ ↦ 1) (lexMap_injective Sum.inr_injective)
    (fun i ↦ by rw [extendByZero_single (lexMap_injective Sum.inr_injective), one_smul])
    (Set.bijOn_id _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hdisj (fun _ _ _ _ ↦ mul_one 1) Iff.rfl ν
    (fun _ _ _ _ _ _ ↦ by simp) rfl _

/-- HYPOTHESES, said first: `B` reduces injectively to the torus `(ℤ/s_c K)³` and contains the
sites over `X`; the smallness of `X` on the cover (`𝒮`) and of its reduction (`𝒮'`) correspond;
if `X` is small, its sites differ by less than half the period `s_c K`; the family at the
reduction of `X` and its value at `ζ₀` are `ι x`, `ι x₀`.
**The normalized remainder on a flat polymer is computed on the cover** (QED3.tex 31a47c5, proof
of thm:rgcov-step-comparison l.13217–13219, "On small polymers the common constant and quadratic
coefficients, volume and measure identify"): at the chamber extraction signs `polymerLiftSign`,
`(R E')(pr X; ζ) = ι` of the remainder of `x`, `x₀` computed on the cover without signs. The
form of `adjustFamily_remainderFamily_polymerLiftSign_eq_coverGenMap` without the adjustment;
on a polymer that is not small the remainder is the family and no sign enters. -/
theorem remainderFamily_polymerLiftSign_eq_coverGenMap {B : Finset (Fin 3 → ℤ)} {sc K : ℕ}
    {s : Type*} [NeZero sc] [NeZero K] [Fintype s] [LinearOrder (CoverLeg B sc s)]
    [LinearOrder (ActivityLeg (sc * K) sc s)] {D : Type*}
    (hB : Set.InjOn (latticeProj (sc * K)) (B : Set (Fin 3 → ℤ))) {X : Finset (Fin 3 → ℤ)}
    (hBX : ∀ z, latticeCoarse sc z ∈ X → z ∈ B) {𝒮 : Finset (Finset (Fin 3 → ℤ))}
    {𝒮' : Finset (Finset (Fin 3 → ZMod K))} (h𝒮 : X.image (latticeProj K) ∈ 𝒮' ↔ X ∈ 𝒮)
    (hsmall : X ∈ 𝒮 → ∀ z z', latticeCoarse sc z ∈ X → latticeCoarse sc z' ∈ X → ∀ μ,
      2 * |z μ - z' μ| < sc * K) (ν : ℝ) {ζ₀ ζ : D}
    {E' : Finset (Fin 3 → ZMod K) → D →
      ExteriorAlgebra ℂ (ActivityLeg (sc * K) sc s ×ₗ Fin 2 → ℂ)}
    {x x₀ : ExteriorAlgebra ℂ (CoverLeg B sc s ×ₗ Fin 2 → ℂ)}
    (hE : E' (X.image (latticeProj K)) ζ = ExteriorAlgebra.map (coverGenMap hB) x)
    (hE₀ : E' (X.image (latticeProj K)) ζ₀ = ExteriorAlgebra.map (coverGenMap hB) x₀) :
    remainderFamily (fun v : ChamberSite (sc * K) ↦ cubeIndex sc K v.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (sc * K) sc s ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) 𝒮' ν (polymerLiftSign sc K) ζ₀ E'
        (X.image (latticeProj K)) ζ =
      ExteriorAlgebra.map (coverGenMap hB)
        (remainder (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ))
          (fun a ↦ (toLex (Sum.inl a, 0) : CoverLeg B sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) 𝒮 ν (fun _ _ ↦ 1) (fun _ ↦ x₀) X x) := by
  by_cases hX : X ∈ 𝒮
  · obtain ⟨ε, hε, hσ⟩ := exists_polymerLiftSign_coverSiteProj (B := B) sc K (hsmall hX)
    rw [remainderFamily, hE]
    symm
    refine map_remainder_of_single (coverGenProj_injective hB) (coverGenMap_single hB)
      (bijOn_coverSiteProj_sitesOver hB hBX) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun a b h ↦ ?_)
      (fun v _ _ _ ↦ ?_) h𝒮 ν (fun v hv v' hv' β β' ↦ ?_) (E₀' := fun Y ↦ E' Y ζ₀)
      (E₀ := fun _ ↦ x₀) hE₀ x
    · have := congrArg (fun g ↦ (ofLex g).2) h
      simp at this
    · exact latticeFermionSign_mul_self (sc * K) (v.1 : Fin 3 → ℤ)
    · rw [hσ v (mem_filter.1 hv).2, hσ v' (mem_filter.1 hv').2]
      have ha := latticeFermionSign_mul_self (sc * K) (v.1 : Fin 3 → ℤ)
      have hb := latticeFermionSign_mul_self (sc * K) (v'.1 : Fin 3 → ℤ)
      change ε * latticeFermionSign (sc * K) (v.1 : Fin 3 → ℤ) *
          (ε * latticeFermionSign (sc * K) (v'.1 : Fin 3 → ℤ)) *
          (latticeFermionSign (sc * K) (v.1 : Fin 3 → ℤ) *
            latticeFermionSign (sc * K) (v'.1 : Fin 3 → ℤ)) = 1 * 1
      linear_combination (latticeFermionSign (sc * K) (v.1 : Fin 3 → ℤ) *
          latticeFermionSign (sc * K) (v.1 : Fin 3 → ℤ) *
          (latticeFermionSign (sc * K) (v'.1 : Fin 3 → ℤ) *
            latticeFermionSign (sc * K) (v'.1 : Fin 3 → ℤ))) * hε +
        latticeFermionSign (sc * K) (v'.1 : Fin 3 → ℤ) *
          latticeFermionSign (sc * K) (v'.1 : Fin 3 → ℤ) * ha + hb
  · have hX' : X.image (latticeProj K) ∉ 𝒮' := fun h ↦ hX (h𝒮.1 h)
    simp only [remainderFamily, remainder, hX, hX', ↓reduceIte]
    exact hE

/-- **On the activity legs the signed generator map of the first localization is `copyLegMap`**
(the algebra maps; `copyFirstLegMap_comp_extendByZero_lexMap_inr`). -/
theorem map_copyFirstLegMap_map_extendByZero_lexMap_inr {N₁ N₂ Nu₁ Nu₂ sc : ℕ}
    {Bu B : Finset (Fin 3 → ℤ)} {s : Type*} (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂)
    (a : ExteriorAlgebra ℂ (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra.map (copyFirstLegMap hN hNu Bu B sc s)
        (ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inr : ActivityLeg N₁ sc s → FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁)))) a) =
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inr : ActivityLeg N₂ sc s → FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))))
        (ExteriorAlgebra.map (copyLegMap hN B sc s) a) := by
  have h : (ExteriorAlgebra.map (copyFirstLegMap hN hNu Bu B sc s)).comp
      (ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg N₁ sc s → FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))))) =
      (ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg N₂ sc s → FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))))).comp
        (ExteriorAlgebra.map (copyLegMap hN B sc s)) := by
    rw [ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map,
      copyFirstLegMap_comp_extendByZero_lexMap_inr]
  exact AlgHom.congr_fun h a

/-- HYPOTHESES, said first: the incoming activities `E₁`, `E₂` on the tori `(ℤ/s_c K_i)³`,
`s_c K₁ ∣ s_c K₂`, agree on flat polymers at the margin `r` (`AgreeOnFlat`), with the zero
connection pair in both domains; `X` is a wall-connected covering polymer, flat at the margin
`r` on both tori; its reductions are small on both tori or on neither (`h𝒮`), and when they are
small the sites over `X` differ by less than half of each period; `B` is a set of covering sites
over the one-layer enlargement of `X` on which the reduction to the smaller torus is injective,
`2 s_c < s_c K₁`; `ζ₁`, `ζ₂` are connection pairs of the domains whose lifts agree on the links
meeting `B`.
**The incoming remainders on the generators of the first localization correspond under the
signed generator map** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13217–13223 and
l.13268–13269): `map copyFirstLegMap` carries the normalized remainder of the smaller torus at
the reduction of `X` and `ζ₁` (ordinary generators, extraction signs `polymerLiftSign`, the
coefficients read at the zero connection pair, the extended activity extended by zero along
`Sum.inr`) to that of the top torus at the reduction of `X` and `ζ₂`. Both are the images of one
covering element (`remainderFamily_polymerLiftSign_eq_coverGenMap`), and
`copyLegMap ∘ ι^{(1)} = ι^{(2)}` (`map_copyLegMap_comp_map_coverGenMap`). -/
theorem AgreeOnFlat.map_copyFirstLegMap_remainderFamily {sc r K₁ K₂ N₁ N₂ Nu₁ Nu₂ : ℕ}
    [NeZero sc] [NeZero K₁] [NeZero K₂] [NeZero N₁] [NeZero N₂] [NeZero Nu₁] [NeZero Nu₂]
    (hN₁ : sc * K₁ = N₁) (hN₂ : sc * K₂ = N₂) (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂) {s : Type*}
    [Fintype s] [LinearOrder (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))]
    [LinearOrder (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))]
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ))}
    {E₁ : Finset (Fin 3 → ZMod K₁) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ)}
    {E₂ : Finset (Fin 3 → ZMod K₂) → dom₂ →
      ExteriorAlgebra ℂ (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ)}
    (h : AgreeOnFlat sc r E₁ E₂) (h0₁ : 0 ∈ dom₁) (h0₂ : 0 ∈ dom₂) {X : Finset (Fin 3 → ℤ)}
    (hX : ((cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected)
    (hflat : ∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + (r : ℤ) < (K₁ : ℤ) ∧
      |x μ - y μ| + (r : ℤ) < (K₂ : ℤ))
    {𝒮₁ : Finset (Finset (Fin 3 → ZMod K₁))} {𝒮₂ : Finset (Finset (Fin 3 → ZMod K₂))}
    (h𝒮 : X.image (latticeProj K₁) ∈ 𝒮₁ ↔ X.image (latticeProj K₂) ∈ 𝒮₂)
    (hsmall₁ : X.image (latticeProj K₁) ∈ 𝒮₁ → ∀ z z', latticeCoarse sc z ∈ X →
      latticeCoarse sc z' ∈ X → ∀ μ, 2 * |z μ - z' μ| < sc * K₁)
    (hsmall₂ : X.image (latticeProj K₂) ∈ 𝒮₂ → ∀ z z', latticeCoarse sc z ∈ X →
      latticeCoarse sc z' ∈ X → ∀ μ, 2 * |z μ - z' μ| < sc * K₂)
    (Bu : Finset (Fin 3 → ℤ)) {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBX1 : ∀ z, ∀ y ∈ X, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B) (h2 : 2 * sc < N₁)
    (ν : ℝ) (ζ₁ : dom₁) (ζ₂ : dom₂)
    (hζ : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3),
      l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
        ζ₁.1.1 (linkLatticeProj N₁ l) = ζ₂.1.1 (linkLatticeProj N₂ l) ∧
          ζ₁.1.2 (linkLatticeProj N₁ l) = ζ₂.1.2 (linkLatticeProj N₂ l)) :
    ExteriorAlgebra.map (copyFirstLegMap hN hNu Bu B sc s)
        (remainderFamily (fun v : ChamberSite N₁ ↦ cubeIndex sc K₁ v.1)
          (ordinaryGen N₁ sc s (Fin 3 → ZMod Nu₁) 0) (ordinaryGen N₁ sc s (Fin 3 → ZMod Nu₁) 1)
          𝒮₁ ν (polymerLiftSign sc K₁) 0
          (fun Y ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
            ActivityLeg N₁ sc s → FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))))
            (extendFamily dom₁ E₁ Y ζ)) (X.image (latticeProj K₁)) ζ₁.1) =
      remainderFamily (fun v : ChamberSite N₂ ↦ cubeIndex sc K₂ v.1)
        (ordinaryGen N₂ sc s (Fin 3 → ZMod Nu₂) 0) (ordinaryGen N₂ sc s (Fin 3 → ZMod Nu₂) 1)
        𝒮₂ ν (polymerLiftSign sc K₂) 0
        (fun Y ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg N₂ sc s → FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))))
          (extendFamily dom₂ E₂ Y ζ)) (X.image (latticeProj K₂)) ζ₂.1 := by
  subst hN₁ hN₂
  let _ : LinearOrder (ActivityLeg (sc * K₁) sc s) :=
    LinearOrder.lift' (Sum.inr : _ → FirstLeg (sc * K₁) sc s (Fin 3 → ZMod Nu₁))
      Sum.inr_injective
  let _ : LinearOrder (ActivityLeg (sc * K₂) sc s) :=
    LinearOrder.lift' (Sum.inr : _ → FirstLeg (sc * K₂) sc s (Fin 3 → ZMod Nu₂))
      Sum.inr_injective
  let _ : LinearOrder (CoverLeg B sc s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hB₂ := injOn_latticeProj_of_dvd hN hB
  obtain ⟨x, hx₁, hx₂⟩ := h X hX hflat B hB hB₂ hBX1 ζ₁ ζ₂ hζ
  obtain ⟨x₀, hx₀₁, hx₀₂⟩ := h X hX hflat B hB hB₂ hBX1 ⟨0, h0₁⟩ ⟨0, h0₂⟩
    (fun _ _ ↦ ⟨rfl, rfl⟩)
  have hBX : ∀ z, latticeCoarse sc z ∈ X → z ∈ B := fun z hz ↦
    hBX1 z _ hz fun μ ↦ by rw [sub_self, abs_zero]; exact zero_le_one
  obtain ⟨𝒮, hS₁⟩ : ∃ 𝒮 : Finset (Finset (Fin 3 → ℤ)),
      (X.image (latticeProj K₁) ∈ 𝒮₁ ↔ X ∈ 𝒮) :=
    ⟨if X.image (latticeProj K₁) ∈ 𝒮₁ then {X} else ∅, by split_ifs with hc <;> simp [hc]⟩
  have hS₂ : X.image (latticeProj K₂) ∈ 𝒮₂ ↔ X ∈ 𝒮 := h𝒮.symm.trans hS₁
  have hE₁ : extendFamily dom₁ E₁ (X.image (latticeProj K₁)) ζ₁.1 =
      ExteriorAlgebra.map (coverGenMap hB) x := by
    rw [extendFamily_apply_of_mem _ ζ₁.2]
    exact hx₁
  have hE₂ : extendFamily dom₂ E₂ (X.image (latticeProj K₂)) ζ₂.1 =
      ExteriorAlgebra.map (coverGenMap hB₂) x := by
    rw [extendFamily_apply_of_mem _ ζ₂.2]
    exact hx₂
  have hE₀₁ : extendFamily dom₁ E₁ (X.image (latticeProj K₁)) 0 =
      ExteriorAlgebra.map (coverGenMap hB) x₀ := by
    rw [extendFamily_apply_of_mem _ h0₁]
    exact hx₀₁
  have hE₀₂ : extendFamily dom₂ E₂ (X.image (latticeProj K₂)) 0 =
      ExteriorAlgebra.map (coverGenMap hB₂) x₀ := by
    rw [extendFamily_apply_of_mem _ h0₂]
    exact hx₀₂
  have hR₁ := remainderFamily_polymerLiftSign_eq_coverGenMap hB hBX hS₁
    (fun hXS ↦ hsmall₁ (hS₁.2 hXS)) ν hE₁ hE₀₁
  have hR₂ := remainderFamily_polymerLiftSign_eq_coverGenMap hB₂ hBX hS₂
    (fun hXS ↦ hsmall₂ (hS₂.2 hXS)) ν hE₂ hE₀₂
  obtain ⟨y, hy⟩ : ∃ y : ExteriorAlgebra ℂ (CoverLeg B sc s ×ₗ Fin 2 → ℂ),
      y = remainder (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ))
        (fun a ↦ (toLex (Sum.inl a, 0) : CoverLeg B sc s ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) 𝒮 ν (fun _ _ ↦ 1) (fun _ ↦ x₀) X x := ⟨_, rfl⟩
  rw [← hy] at hR₁ hR₂
  have b₁ := map_extendByZero_lexMap_inr_remainderFamily (B₁ := Fin 3 → ZMod Nu₁) 𝒮₁ ν
    (polymerLiftSign sc K₁) 0 (extendFamily dom₁ E₁) (X.image (latticeProj K₁)) ζ₁.1
  have b₂ := map_extendByZero_lexMap_inr_remainderFamily (B₁ := Fin 3 → ZMod Nu₂) 𝒮₂ ν
    (polymerLiftSign sc K₂) 0 (extendFamily dom₂ E₂) (X.image (latticeProj K₂)) ζ₂.1
  have hcc : ExteriorAlgebra.map (copyLegMap hN B sc s)
      (ExteriorAlgebra.map (coverGenMap hB) y) = ExteriorAlgebra.map (coverGenMap hB₂) y :=
    AlgHom.congr_fun (map_copyLegMap_comp_map_coverGenMap hN hB h2) y
  rw [← b₁, ← b₂, hR₁, hR₂, map_copyFirstLegMap_map_extendByZero_lexMap_inr, hcc]

end Extraction

/-- HYPOTHESES, said first: those of `AgreeOnFlat.map_copyFirstLegMap_remainderFamily` at every
wall-connected subset of a set `Ỹ` of covering cubes that is flat at the margin `r ≥ 1` on both
tori (`K₁ ∣ K₂`): the incoming agreement, the zero pairs in the domains, the smallness decided
alike with the half-period premise on small polymers, `B` over the one-layer enlargement of `Ỹ`,
the connection pairs of the domains agreeing on the links meeting `B`.
**The local terms of the finite activity correspond along the cube lift, from the incoming
agreement** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13268–13269 and
l.13276–13277): for a connected polymer `X` of the smaller torus inside the reduction of `Ỹ`,
`copyFirstAlgMap` carries the local term `I₁(X) = 𝓔₁^r(X; ζ₁) - [X = □] m' ⟨ψ̄, ψ⟩_□`, with
`𝓔₁^r` the incoming remainder on the generators of the first localization, to the local term of
the top torus at the cube lift of `X`. The premise `hE` of
`map_chamberLocalInteraction_copyLift` is `AgreeOnFlat.map_copyFirstLegMap_remainderFamily` at the
connected lift of `X` (`connected_induce_image_latticeProj_iff`,
`exists_subset_image_latticeProj_eq_image_copyLift`). -/
theorem map_chamberLocalInteraction_copyLift_of_agreeOnFlat {N₁ N₂ Nu₁ Nu₂ K₁ K₂ sc r : ℕ}
    [NeZero sc] [NeZero K₁] [NeZero K₂] [NeZero N₁] [NeZero N₂] [NeZero Nu₁] [NeZero Nu₂]
    (hN₁ : sc * K₁ = N₁) (hN₂ : sc * K₂ = N₂) (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂) (hK : K₁ ∣ K₂)
    {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))]
    [LinearOrder (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))]
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ))}
    {E₁ : Finset (Fin 3 → ZMod K₁) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ)}
    {E₂ : Finset (Fin 3 → ZMod K₂) → dom₂ →
      ExteriorAlgebra ℂ (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ)}
    (h : AgreeOnFlat sc r E₁ E₂) (h0₁ : 0 ∈ dom₁) (h0₂ : 0 ∈ dom₂) (hr : 1 ≤ r)
    {Bu Yt B : Finset (Fin 3 → ℤ)}
    (hflat : ∀ x ∈ Yt, ∀ y ∈ Yt, ∀ μ, |x μ - y μ| + (r : ℤ) < (K₁ : ℤ) ∧
      |x μ - y μ| + (r : ℤ) < (K₂ : ℤ))
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B) (h2 : 2 * sc < N₁)
    {𝒮₁ : Finset (Finset (Fin 3 → ZMod K₁))} {𝒮₂ : Finset (Finset (Fin 3 → ZMod K₂))}
    (h𝒮 : ∀ t ⊆ Yt, ((cubeWallGraph (Fin 3) ℤ).induce (t : Set (Fin 3 → ℤ))).Connected →
      (t.image (latticeProj K₁) ∈ 𝒮₁ ↔ t.image (latticeProj K₂) ∈ 𝒮₂))
    (hsmall₁ : ∀ t ⊆ Yt, t.image (latticeProj K₁) ∈ 𝒮₁ → ∀ z z', latticeCoarse sc z ∈ t →
      latticeCoarse sc z' ∈ t → ∀ μ, 2 * |z μ - z' μ| < sc * K₁)
    (hsmall₂ : ∀ t ⊆ Yt, t.image (latticeProj K₂) ∈ 𝒮₂ → ∀ z z', latticeCoarse sc z ∈ t →
      latticeCoarse sc z' ∈ t → ∀ μ, 2 * |z μ - z' μ| < sc * K₂)
    (ν' : ℝ) (m' : ℂ) (ζ₁ : dom₁) (ζ₂ : dom₂)
    (hζ : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3),
      l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
        ζ₁.1.1 (linkLatticeProj N₁ l) = ζ₂.1.1 (linkLatticeProj N₂ l) ∧
          ζ₁.1.2 (linkLatticeProj N₁ l) = ζ₂.1.2 (linkLatticeProj N₂ l))
    {X : Finset (Fin 3 → ZMod K₁)} (hX : X ⊆ Yt.image (latticeProj K₁))
    (hXc : X ∈ connectedPolymers K₁) :
    copyFirstAlgMap hN hNu Bu B sc s
        (ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod Nu₁) × s) ×ₗ Fin 2 → ℂ) _)
          (localInteraction (fun x : ChamberSite N₁ ↦ cubeIndex sc K₁ x.1)
            (ordinaryGen N₁ sc s (Fin 3 → ZMod Nu₁) 0)
            (ordinaryGen N₁ sc s (Fin 3 → ZMod Nu₁) 1) ν' m'
            (fun Y ↦ remainderFamily (fun v : ChamberSite N₁ ↦ cubeIndex sc K₁ v.1)
              (ordinaryGen N₁ sc s (Fin 3 → ZMod Nu₁) 0)
              (ordinaryGen N₁ sc s (Fin 3 → ZMod Nu₁) 1) 𝒮₁ ν' (polymerLiftSign sc K₁) 0
              (fun Y ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
                (lexMap (Sum.inr :
                  ActivityLeg N₁ sc s → FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))))
                (extendFamily dom₁ E₁ Y ζ)) Y ζ₁.1) X)) =
      ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod Nu₂) × s) ×ₗ Fin 2 → ℂ) _)
        (localInteraction (fun x : ChamberSite N₂ ↦ cubeIndex sc K₂ x.1)
          (ordinaryGen N₂ sc s (Fin 3 → ZMod Nu₂) 0)
          (ordinaryGen N₂ sc s (Fin 3 → ZMod Nu₂) 1) ν' m'
          (fun Y ↦ remainderFamily (fun v : ChamberSite N₂ ↦ cubeIndex sc K₂ v.1)
            (ordinaryGen N₂ sc s (Fin 3 → ZMod Nu₂) 0)
            (ordinaryGen N₂ sc s (Fin 3 → ZMod Nu₂) 1) 𝒮₂ ν' (polymerLiftSign sc K₂) 0
            (fun Y ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
              (lexMap (Sum.inr :
                ActivityLeg N₂ sc s → FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))))
              (extendFamily dom₂ E₂ Y ζ)) Y ζ₂.1) (X.image (copyLift hK Yt))) := by
  have hr' : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hspan : ∀ x ∈ Yt, ∀ y ∈ Yt, ∀ μ, |x μ - y μ| + 1 < (K₁ : ℤ) := fun x hx y hy μ ↦ by
    have h1 := (hflat x hx y hy μ).1
    linarith
  have hinj : Set.InjOn (latticeProj K₁) (Yt : Set (Fin 3 → ℤ)) :=
    injOn_latticeProj_of_abs_sub_add_one_lt hspan
  refine map_chamberLocalInteraction_copyLift hN₁ hN₂ hN hNu hK hinj hB hBY ν' m' _ _ hX ?_
  obtain ⟨Xt, hXtY, rfl, hXt₂⟩ := exists_subset_image_latticeProj_eq_image_copyLift hK hinj hX
  have hXtc : ((cubeWallGraph (Fin 3) ℤ).induce (Xt : Set (Fin 3 → ℤ))).Connected :=
    (connected_induce_image_latticeProj_iff hspan hXtY).1 (mem_connectedPolymers.1 hXc)
  rw [← hXt₂]
  exact AgreeOnFlat.map_copyFirstLegMap_remainderFamily hN₁ hN₂ hN hNu h h0₁ h0₂ hXtc
    (fun x hx y hy μ ↦ hflat x (hXtY hx) y (hXtY hy) μ) (h𝒮 Xt hXtY hXtc) (hsmall₁ Xt hXtY)
    (hsmall₂ Xt hXtY) Bu hB (fun z y hy hz ↦ hBY z y (hXtY hy) hz) h2 ν' ζ₁ ζ₂ hζ

end AbelianGauge
