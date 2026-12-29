/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLocalInteractionCopyLift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityLattice
public import GibbsMeasure.Model.AbelianGauge.SplitGram
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeCopies

/-!
# The local substitutions along the signed generator map at the levels `k ≥ 1`

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13206–13210 at `k ≥ 1` ("The
reconstruction formulas ... involve only `Δ_y`, its type-`3` bonds, and the outward boundary pair.
Their membership indicators agree by common-lift separation"), the algebra half of the premise
`hsub` of `map_chamberFiniteActivity_copyLift`: the signed generator map `copyFirstLegMap` is a
pair substitution, so it intertwines two local substitutions whenever it moves the substituted
unit labels onto each other and the rows correspond along it.

* `ExteriorAlgebra.mulLeft_comp_funLeft_lexMap_eq_pairMap`: a signed pullback along a map of the
  generators is the pair substitution by the signed incidence matrix.
* `ExteriorAlgebra.pairMap_add`: pair substitutions add with their matrices.
* `ExteriorAlgebra.eq_of_pairMap_eq_pairMap`: the left matrix is read off the unbarred
  generators.
* `Extraction.copyFirstLegMap_eq_pairMap`: `copyFirstLegMap` is the pair substitution by its own
  matrix on the unbarred generators (the same on the barred ones).
* `Extraction.copyFirstLegMap_comp_localSubstitutionMap`: the generator form of the
  intertwining, from the correspondence of the substituted labels and of the rows.
* `Extraction.copyFirstAlgMap_map_prodMap_localSubstitutionMap`: the same for `copyFirstAlgMap`
  on the exterior algebra of the modes and the generators of the first localization.

REDUCTION, said first: the correspondence of the unit labels over `U` and the identity of the
rows `T_Y` of the two tori along the copy (the finite row comparison of l.13206–13210) are the
premises of the last two statements; neither is proved here. Nothing here is a claim about a mass
gap.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace ExteriorAlgebra

variable {R κ κ' : Type*} [CommRing R] [Fintype κ]

/-- **A signed pullback along a map of the generators is a pair substitution**: the map
`v ↦ σ (v ∘ lexMap r)` (the bar kept) is `pairMap P P` with the signed incidence matrix
`P j k = [r j = k] σ j`. -/
theorem mulLeft_comp_funLeft_lexMap_eq_pairMap [LinearOrder κ] (r : κ' → κ) (σ : κ' → R) :
    LinearMap.mulLeft R (fun g : κ' ×ₗ Fin 2 ↦ σ (ofLex g).1) ∘ₗ
        LinearMap.funLeft R R (lexMap r) =
      pairMap (Matrix.of fun j k ↦ if r j = k then σ j else 0)
        (Matrix.of fun j k ↦ if r j = k then σ j else 0) := by
  refine LinearMap.ext fun v ↦ funext fun g ↦ ?_
  obtain ⟨⟨j, c⟩, rfl⟩ := toLex.surjective g
  obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  · rw [pairMap_apply_toLex_zero]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Pi.mul_apply,
      LinearMap.funLeft_apply, lexMap, ofLex_toLex, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · rw [pairMap_apply_toLex_one]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Pi.mul_apply,
      LinearMap.funLeft_apply, lexMap, ofLex_toLex, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **A pullback along a map of the generators is a pair substitution** (the unsigned case of
`mulLeft_comp_funLeft_lexMap_eq_pairMap`). -/
theorem funLeft_lexMap_eq_pairMap [LinearOrder κ] (r : κ' → κ) :
    LinearMap.funLeft R R (lexMap r) =
      pairMap (Matrix.of fun j k ↦ if r j = k then (1 : R) else 0)
        (Matrix.of fun j k ↦ if r j = k then (1 : R) else 0) := by
  rw [← mulLeft_comp_funLeft_lexMap_eq_pairMap]
  refine LinearMap.ext fun v ↦ funext fun g ↦ ?_
  simp

/-- **Pair substitutions add with their matrices.** -/
theorem pairMap_add (P P' Q Q' : Matrix κ' κ R) :
    pairMap (P + P') (Q + Q') = pairMap P Q + pairMap P' Q' := by
  refine LinearMap.ext fun v ↦ funext fun g ↦ ?_
  obtain ⟨⟨j, c⟩, rfl⟩ := toLex.surjective g
  obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  · rw [LinearMap.add_apply, Pi.add_apply, pairMap_apply_toLex_zero, pairMap_apply_toLex_zero,
      pairMap_apply_toLex_zero, ← Finset.sum_add_distrib]
    simp only [Matrix.add_apply, add_mul]
  · rw [LinearMap.add_apply, Pi.add_apply, pairMap_apply_toLex_one, pairMap_apply_toLex_one,
      pairMap_apply_toLex_one, ← Finset.sum_add_distrib]
    simp only [Matrix.add_apply, add_mul]

/-- **The left matrix of a pair substitution is read off the unbarred generators**: if
`F = pairMap P Q` then `P l j` is the `(l, 0)` coordinate of `F e_{(j, 0)}`. -/
theorem eq_of_pairMap_eq_pairMap [LinearOrder κ] {F : (κ ×ₗ Fin 2 → R) →ₗ[R] (κ' ×ₗ Fin 2 → R)}
    {P Q : Matrix κ' κ R} (hF : F = pairMap P Q) :
    P = Matrix.of fun l j ↦ F (Pi.single (toLex (j, 0)) 1) (toLex (l, 0)) := by
  ext l j
  rw [Matrix.of_apply, hF, pairMap_apply_toLex_zero]
  simp [Pi.single_apply]

end ExteriorAlgebra

namespace AbelianGauge.Extraction

open OddCover

variable {N₁ N₂ Nu₁ Nu₂ sc : ℕ} {Bu B : Finset (Fin 3 → ℤ)} {s : Type*}

/-- **`copyFirstLegMap` is the pair substitution by its own matrix** on the unbarred generators
(the same matrix on the barred ones): its two summands, `copyUnitMap` and `copyLegMap` between a
restriction and an extension by zero, are pair substitutions
(`mulLeft_comp_funLeft_lexMap_eq_pairMap`, `funLeft_lexMap_eq_pairMap`,
`extendByZero_linearMap_lexMap_eq_pairMap`), and pair substitutions compose and add. -/
theorem copyFirstLegMap_eq_pairMap [NeZero N₁] [NeZero N₂] [NeZero Nu₁] [NeZero Nu₂]
    (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂) [Fintype s]
    [LinearOrder (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))]
    [LinearOrder (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))] :
    copyFirstLegMap hN hNu Bu B sc s =
      pairMap (Matrix.of fun l j ↦ copyFirstLegMap hN hNu Bu B sc s
          (Pi.single (toLex (j, 0)) 1) (toLex (l, 0)))
        (Matrix.of fun l j ↦ copyFirstLegMap hN hNu Bu B sc s
          (Pi.single (toLex (j, 0)) 1) (toLex (l, 0))) := by
  let _ : LinearOrder ((Fin 3 → ZMod Nu₁) × s) :=
    LinearOrder.lift' (Sum.inl : _ → FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁)) Sum.inl_injective
  let _ : LinearOrder ((Fin 3 → ZMod Nu₂) × s) :=
    LinearOrder.lift' (Sum.inl : _ → FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂)) Sum.inl_injective
  let _ : LinearOrder (ActivityLeg N₁ sc s) :=
    LinearOrder.lift' (Sum.inr : _ → FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁)) Sum.inr_injective
  let _ : LinearOrder (ActivityLeg N₂ sc s) :=
    LinearOrder.lift' (Sum.inr : _ → FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂)) Sum.inr_injective
  have hu : copyUnitMap hNu Bu s = _ :=
    mulLeft_comp_funLeft_lexMap_eq_pairMap (fun a : (Fin 3 → ZMod Nu₂) × s ↦
      (torusReduce (Fin 3) hNu a.1, a.2)) (fun a ↦ copySign Nu₁ Nu₂ Bu a.1)
  have hl : copyLegMap hN B sc s = _ :=
    mulLeft_comp_funLeft_lexMap_eq_pairMap
      (Sum.map (fun a : ChamberSite N₂ × s ↦ ((torusReduce (Fin 3) hN a.1.1, a.1.2), a.2))
        (fun p : HolderPair N₂ sc × s ↦
          (HolderPair.ofSites (sc := sc) (torusReduce (Fin 3) hN p.1.1.1.1, p.1.1.1.2)
            (torusReduce (Fin 3) hN p.1.1.2.1, p.1.1.2.2), p.2)))
      (Sum.elim (fun a ↦ copySign N₁ N₂ B a.1.1) (fun p ↦ copySign N₁ N₂ B p.1.1.1.1))
  obtain ⟨M, key⟩ : ∃ M, copyFirstLegMap hN hNu Bu B sc s = pairMap M M := by
    refine ⟨?_, ?_⟩
    swap
    rw [copyFirstLegMap, hu, hl, funLeft_lexMap_eq_pairMap, funLeft_lexMap_eq_pairMap,
      extendByZero_linearMap_lexMap_eq_pairMap Sum.inl_injective,
      extendByZero_linearMap_lexMap_eq_pairMap Sum.inr_injective, pairMap_comp_pairMap,
      pairMap_comp_pairMap, pairMap_comp_pairMap, pairMap_comp_pairMap, ← pairMap_add]
  have hP := eq_of_pairMap_eq_pairMap key
  rw [← hP]
  exact key

/-- PREMISES, said first: `hP`, the matrix of `copyFirstLegMap` moves the substituted unit labels
`U₁` onto `U₂` and their complement onto the complement; `hT`, `hTb`, the rows of the two tori
correspond along that matrix on `U₁`. Neither is proved here.
**The signed generator map intertwines two local substitutions** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13206–13210): `copyFirstLegMap ∘ sub₁ = sub₂ ∘ copyFirstLegMap` on
the generators of the first localization (`pairMap_substRows_comp_pairMap` at the matrix of
`copyFirstLegMap_eq_pairMap`). -/
theorem copyFirstLegMap_comp_localSubstitutionMap [NeZero N₁] [NeZero N₂] [NeZero Nu₁]
    [NeZero Nu₂] (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂) [Fintype s]
    [LinearOrder (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))]
    [LinearOrder (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))]
    (p₁ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N₁)) (p₂ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N₂))
    (U₁ : Finset ((Fin 3 → ZMod Nu₁) × s)) (U₂ : Finset ((Fin 3 → ZMod Nu₂) × s))
    (T₁ T₂ T₁b T₂b : Matrix ((Fin 3 → ZMod Nu₁) × s) (ChamberSite N₁ × s) ℂ)
    (S₁ S₂ S₁b S₂b : Matrix ((Fin 3 → ZMod Nu₂) × s) (ChamberSite N₂ × s) ℂ)
    (hP : ∀ j l, copyFirstLegMap hN hNu Bu B sc s (Pi.single (toLex (j, 0)) 1) (toLex (l, 0)) ≠ 0 →
      (j ∈ U₁.map Function.Embedding.inl ↔ l ∈ U₂.map Function.Embedding.inl))
    (hT : ∀ j ∈ U₁.map Function.Embedding.inl, ∀ k,
      (substitutionRows (sc := sc) p₁ T₁ T₂ * (Matrix.of fun l j ↦ copyFirstLegMap hN hNu Bu B sc s
          (Pi.single (toLex (j, 0)) 1) (toLex (l, 0)))ᵀ) j k =
        ((Matrix.of fun l j ↦ copyFirstLegMap hN hNu Bu B sc s
          (Pi.single (toLex (j, 0)) 1) (toLex (l, 0)))ᵀ * substitutionRows (sc := sc) p₂ S₁ S₂) j k)
    (hTb : ∀ j ∈ U₁.map Function.Embedding.inl, ∀ k,
      (substitutionRows (sc := sc) p₁ T₁b T₂b * (Matrix.of fun l j ↦
          copyFirstLegMap hN hNu Bu B sc s (Pi.single (toLex (j, 0)) 1) (toLex (l, 0)))ᵀ) j k =
        ((Matrix.of fun l j ↦ copyFirstLegMap hN hNu Bu B sc s
          (Pi.single (toLex (j, 0)) 1) (toLex (l, 0)))ᵀ *
            substitutionRows (sc := sc) p₂ S₁b S₂b) j k) :
    copyFirstLegMap hN hNu Bu B sc s ∘ₗ localSubstitutionMap p₁ U₁ T₁ T₂ T₁b T₂b =
      localSubstitutionMap p₂ U₂ S₁ S₂ S₁b S₂b ∘ₗ copyFirstLegMap hN hNu Bu B sc s := by
  rw [copyFirstLegMap_eq_pairMap]
  exact (pairMap_substRows_comp_pairMap hP hP hT hTb).symm

/-- PREMISES, said first: `hP`, `hT`, `hTb` as in `copyFirstLegMap_comp_localSubstitutionMap`
(not proved here).
**`copyFirstAlgMap` intertwines two local substitutions on the exterior algebra** (QED3.tex
31a47c5, proof of thm:rgcov-step-comparison l.13206–13210): for every `x`,
`Φ (map (id × sub₁) x) = map (id × sub₂) (Φ x)`, the form of the premise `hsub` of
`map_chamberFiniteActivity_copyLift` (whose substitutions are `localSubstitutionMap` at the unit
labels over `U` and the reconstruction rows, `reconstructionSubstitutionMap`). -/
theorem copyFirstAlgMap_map_prodMap_localSubstitutionMap [NeZero N₁] [NeZero N₂] [NeZero Nu₁]
    [NeZero Nu₂] (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂) [Fintype s]
    [LinearOrder (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))]
    [LinearOrder (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))]
    (p₁ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N₁)) (p₂ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N₂))
    (U₁ : Finset ((Fin 3 → ZMod Nu₁) × s)) (U₂ : Finset ((Fin 3 → ZMod Nu₂) × s))
    (T₁ T₂ T₁b T₂b : Matrix ((Fin 3 → ZMod Nu₁) × s) (ChamberSite N₁ × s) ℂ)
    (S₁ S₂ S₁b S₂b : Matrix ((Fin 3 → ZMod Nu₂) × s) (ChamberSite N₂ × s) ℂ)
    (hP : ∀ j l, copyFirstLegMap hN hNu Bu B sc s (Pi.single (toLex (j, 0)) 1) (toLex (l, 0)) ≠ 0 →
      (j ∈ U₁.map Function.Embedding.inl ↔ l ∈ U₂.map Function.Embedding.inl))
    (hT : ∀ j ∈ U₁.map Function.Embedding.inl, ∀ k,
      (substitutionRows (sc := sc) p₁ T₁ T₂ * (Matrix.of fun l j ↦ copyFirstLegMap hN hNu Bu B sc s
          (Pi.single (toLex (j, 0)) 1) (toLex (l, 0)))ᵀ) j k =
        ((Matrix.of fun l j ↦ copyFirstLegMap hN hNu Bu B sc s
          (Pi.single (toLex (j, 0)) 1) (toLex (l, 0)))ᵀ * substitutionRows (sc := sc) p₂ S₁ S₂) j k)
    (hTb : ∀ j ∈ U₁.map Function.Embedding.inl, ∀ k,
      (substitutionRows (sc := sc) p₁ T₁b T₂b * (Matrix.of fun l j ↦
          copyFirstLegMap hN hNu Bu B sc s (Pi.single (toLex (j, 0)) 1) (toLex (l, 0)))ᵀ) j k =
        ((Matrix.of fun l j ↦ copyFirstLegMap hN hNu Bu B sc s
          (Pi.single (toLex (j, 0)) 1) (toLex (l, 0)))ᵀ *
            substitutionRows (sc := sc) p₂ S₁b S₂b) j k)
    (x : ExteriorAlgebra ℂ ((((Fin 3 → ZMod Nu₁) × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁) ×ₗ Fin 2 → ℂ))) :
    copyFirstAlgMap hN hNu Bu B sc s
        (map (LinearMap.prodMap LinearMap.id (localSubstitutionMap p₁ U₁ T₁ T₂ T₁b T₂b)) x) =
      map (LinearMap.prodMap LinearMap.id (localSubstitutionMap p₂ U₂ S₁ S₂ S₁b S₂b))
        (copyFirstAlgMap hN hNu Bu B sc s x) := by
  rw [copyFirstAlgMap, ← AlgHom.comp_apply, ← AlgHom.comp_apply, map_comp_map, map_comp_map,
    LinearMap.prodMap_comp, LinearMap.prodMap_comp, LinearMap.id_comp, LinearMap.comp_id,
    copyFirstLegMap_comp_localSubstitutionMap hN hNu p₁ p₂ U₁ U₂ T₁ T₂ T₁b T₂b S₁ S₂ S₁b S₂b hP
      hT hTb]

end AbelianGauge.Extraction
