/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFirstLegs

/-!
# The signed generator maps of the common lift at the levels `k ≥ 1`

QED3.tex 31a47c5, prop:rgcov-common-lifts (l.13070–13093: "The covering generators identify the
local Grassmann algebras, preserving degrees, bars and coefficient norms"), in the torus-to-torus
form at the levels `k ≥ 1`, where the generators of `chamberFiniteActivity` are the unit modes
`((ℤ/N_u)³ × s) ×ₗ Fin 2` and the generators of the first localization
`FirstLeg N sc s (Fin 3 → ZMod N_u) = ((ℤ/N_u)³ × s) ⊕ ActivityLeg N sc s` (the unit labels of
`Ψ` and the activity legs). The maps are pullbacks along the reductions of a top torus to a
smaller one, weighted by the sign `copySign` of the copy of a set of covering sites (zero off the
copy), as `copySpinorMap`, `copyLegMap` and `copyAlgMap` are at level zero; on the activity legs
the map IS `copyLegMap`.

* `Extraction.copyUnitMap` (REVIEWED, RV247): the unit modes.
* `Extraction.copyFirstLegMap` (REVIEWED, RV247): the generators of the first
  localization, `copySign` of the unit copy on a unit label and `copyLegMap`'s sign on a leg.
* `Extraction.copyFirstAlgMap` (REVIEWED, RV247): the algebra map on the modes and the
  generators of the first localization.
* `Extraction.copyFirstLegMap_comp_extendByZero_lexMap_inl`,
  `Extraction.copyFirstLegMap_comp_extendByZero_lexMap_inr`: on the unit labels it is
  `copyUnitMap`, on the activity legs it is `copyLegMap`.
* `Extraction.copyUnitMap_comp_coverUnitGenMap`,
  `Extraction.copyFirstLegMap_comp_coverFirstGenMap`,
  `Extraction.copyFirstAlgMap_comp_map_coverUnitGenMap_prodMap_coverFirstGenMap`: after the cover
  maps of the smaller torus the copy maps are the cover maps of the top torus.
* `Extraction.copyFirstAlgMap_map_inr`: on the generators of the first localization the algebra
  map is `map copyFirstLegMap`.

NOT HERE, said first: the transport of `chamberFiniteActivity` along these maps and every
identity of its ingredients. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

namespace Extraction

open OddCover

/-- **The extension by zero along `Sum.inl` at a left label** is the value there. -/
theorem extend_lexMap_inl_toLex_inl {α β γ : Type*} [Zero γ] (F : α ×ₗ Fin 2 → γ) (x : α)
    (c : Fin 2) :
    Function.extend (lexMap (Sum.inl : α → α ⊕ β)) F 0 (toLex (Sum.inl x, c)) =
      F (toLex (x, c)) :=
  (lexMap_injective Sum.inl_injective).extend_apply F 0 (toLex (x, c))

/-- **The extension by zero along `Sum.inl` at a right label** is zero. -/
theorem extend_lexMap_inl_toLex_inr {α β γ : Type*} [Zero γ] (F : α ×ₗ Fin 2 → γ) (y : β)
    (c : Fin 2) :
    Function.extend (lexMap (Sum.inl : α → α ⊕ β)) F 0 (toLex (Sum.inr y, c)) = 0 := by
  refine (Function.extend_apply' _ _ _ ?_).trans (Pi.zero_apply _)
  rintro ⟨q, hq⟩
  simp [lexMap] at hq

/-- **The extension by zero along `Sum.inr` at a right label** is the value there. -/
theorem extend_lexMap_inr_toLex_inr {α β γ : Type*} [Zero γ] (F : β ×ₗ Fin 2 → γ) (y : β)
    (c : Fin 2) :
    Function.extend (lexMap (Sum.inr : β → α ⊕ β)) F 0 (toLex (Sum.inr y, c)) =
      F (toLex (y, c)) :=
  (lexMap_injective Sum.inr_injective).extend_apply F 0 (toLex (y, c))

/-- **The extension by zero along `Sum.inr` at a left label** is zero. -/
theorem extend_lexMap_inr_toLex_inl {α β γ : Type*} [Zero γ] (F : β ×ₗ Fin 2 → γ) (x : α)
    (c : Fin 2) :
    Function.extend (lexMap (Sum.inr : β → α ⊕ β)) F 0 (toLex (Sum.inl x, c)) = 0 := by
  refine (Function.extend_apply' _ _ _ ?_).trans (Pi.zero_apply _)
  rintro ⟨q, hq⟩
  simp [lexMap] at hq

/-- REVIEWED DEFINITION (RV247; a linear map of generators). **The signed generator map on the unit
modes** (the unit-site form of `copySpinorMap`): the pullback along the reduction of the unit
sites `(ℤ/N_{u,2})³ → (ℤ/N_{u,1})³`, spins and bars kept, weighted by the sign `copySign` of the
copy of the covering unit sites `B_u` (zero off the copy). -/
def copyUnitMap {Nu₁ Nu₂ : ℕ} (hNu : Nu₁ ∣ Nu₂) (Bu : Finset (Fin 3 → ℤ)) (s : Type*) :
    (((Fin 3 → ZMod Nu₁) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (((Fin 3 → ZMod Nu₂) × s) ×ₗ Fin 2 → ℂ) :=
  LinearMap.mulLeft ℂ (fun g : ((Fin 3 → ZMod Nu₂) × s) ×ₗ Fin 2 ↦
      copySign Nu₁ Nu₂ Bu (ofLex g).1.1) ∘ₗ
    LinearMap.funLeft ℂ ℂ (fun g : ((Fin 3 → ZMod Nu₂) × s) ×ₗ Fin 2 ↦
      toLex ((torusReduce (Fin 3) hNu (ofLex g).1.1, (ofLex g).1.2), (ofLex g).2))

/-- REVIEWED DEFINITION (RV247; a linear map of generators). **The signed generator map on the
generators of the first localization** (the torus-to-torus form of `coverFirstGenMap`):
`copyUnitMap` on the unit labels plus `copyLegMap` on the activity legs, each read through the
restriction to its summand and extended by zero (the unit label `(b, β)` goes to `(pr b, β)` with
`copySign` of the copy of `B_u`, a leg as in `copyLegMap` with `copySign` of the copy of `B` at
its (first) site; zero off the copies). -/
def copyFirstLegMap {N₁ N₂ Nu₁ Nu₂ : ℕ} (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂)
    (Bu B : Finset (Fin 3 → ℤ)) (sc : ℕ) (s : Type*) :
    (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂) ×ₗ Fin 2 → ℂ) :=
  Function.ExtendByZero.linearMap ℂ ℂ (lexMap Sum.inl) ∘ₗ copyUnitMap hNu Bu s ∘ₗ
      LinearMap.funLeft ℂ ℂ (lexMap Sum.inl) +
    Function.ExtendByZero.linearMap ℂ ℂ (lexMap Sum.inr) ∘ₗ copyLegMap hN B sc s ∘ₗ
      LinearMap.funLeft ℂ ℂ (lexMap Sum.inr)

/-- REVIEWED DEFINITION (RV247). **The signed generator map `Φ` at the levels `k ≥ 1`** on the unit
modes and the generators of the first localization (the form of `copyAlgMap`). -/
def copyFirstAlgMap {N₁ N₂ Nu₁ Nu₂ : ℕ} (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂)
    (Bu B : Finset (Fin 3 → ℤ)) (sc : ℕ) (s : Type*) :
    ExteriorAlgebra ℂ ((((Fin 3 → ZMod Nu₁) × s) ×ₗ Fin 2 → ℂ) ×
        (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁) ×ₗ Fin 2 → ℂ)) →ₐ[ℂ]
      ExteriorAlgebra ℂ ((((Fin 3 → ZMod Nu₂) × s) ×ₗ Fin 2 → ℂ) ×
        (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂) ×ₗ Fin 2 → ℂ)) :=
  ExteriorAlgebra.map ((copyUnitMap hNu Bu s).prodMap (copyFirstLegMap hN hNu Bu B sc s))

variable {N₁ N₂ Nu₁ Nu₂ sc : ℕ} {Bu B : Finset (Fin 3 → ℤ)} {s : Type*}

/-- **Restriction after extension by zero along `Sum.inl`** is the identity. -/
theorem funLeft_lexMap_inl_comp_extendByZero_lexMap_inl {R α β : Type*} [Semiring R] :
    LinearMap.funLeft R R (lexMap (Sum.inl : α → α ⊕ β)) ∘ₗ
        Function.ExtendByZero.linearMap R R (lexMap (Sum.inl : α → α ⊕ β)) = LinearMap.id :=
  LinearMap.ext fun f ↦ funext fun g ↦ (lexMap_injective Sum.inl_injective).extend_apply f 0 g

/-- **Restriction after extension by zero along `Sum.inr`** is the identity. -/
theorem funLeft_lexMap_inr_comp_extendByZero_lexMap_inr {R α β : Type*} [Semiring R] :
    LinearMap.funLeft R R (lexMap (Sum.inr : β → α ⊕ β)) ∘ₗ
        Function.ExtendByZero.linearMap R R (lexMap (Sum.inr : β → α ⊕ β)) = LinearMap.id :=
  LinearMap.ext fun f ↦ funext fun g ↦ (lexMap_injective Sum.inr_injective).extend_apply f 0 g

/-- **Restriction to `Sum.inr` after extension by zero along `Sum.inl`** is zero. -/
theorem funLeft_lexMap_inr_comp_extendByZero_lexMap_inl {R α β : Type*} [Semiring R] :
    LinearMap.funLeft R R (lexMap (Sum.inr : β → α ⊕ β)) ∘ₗ
        Function.ExtendByZero.linearMap R R (lexMap (Sum.inl : α → α ⊕ β)) = 0 := by
  refine LinearMap.ext fun f ↦ funext fun g ↦ ?_
  obtain ⟨⟨y, c⟩, rfl⟩ := toLex.surjective g
  exact extend_lexMap_inl_toLex_inr f y c

/-- **Restriction to `Sum.inl` after extension by zero along `Sum.inr`** is zero. -/
theorem funLeft_lexMap_inl_comp_extendByZero_lexMap_inr {R α β : Type*} [Semiring R] :
    LinearMap.funLeft R R (lexMap (Sum.inl : α → α ⊕ β)) ∘ₗ
        Function.ExtendByZero.linearMap R R (lexMap (Sum.inr : β → α ⊕ β)) = 0 := by
  refine LinearMap.ext fun f ↦ funext fun g ↦ ?_
  obtain ⟨⟨x, c⟩, rfl⟩ := toLex.surjective g
  exact extend_lexMap_inr_toLex_inl f x c

/-- **On the unit labels the signed generator map of the first localization is `copyUnitMap`**:
after the inclusion of the unit labels it is the inclusion after `copyUnitMap`. -/
theorem copyFirstLegMap_comp_extendByZero_lexMap_inl (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂) :
    copyFirstLegMap hN hNu Bu B sc s ∘ₗ Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inl : (Fin 3 → ZMod Nu₁) × s → FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))) =
      Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inl : (Fin 3 → ZMod Nu₂) × s → FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))) ∘ₗ
        copyUnitMap hNu Bu s := by
  simp only [copyFirstLegMap, LinearMap.add_comp, LinearMap.comp_assoc,
    funLeft_lexMap_inl_comp_extendByZero_lexMap_inl,
    funLeft_lexMap_inr_comp_extendByZero_lexMap_inl, LinearMap.comp_id, LinearMap.comp_zero,
    add_zero]

/-- **On the activity legs the signed generator map of the first localization is `copyLegMap`**:
after the inclusion of the activity legs it is the inclusion after `copyLegMap`. -/
theorem copyFirstLegMap_comp_extendByZero_lexMap_inr (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂) :
    copyFirstLegMap hN hNu Bu B sc s ∘ₗ Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg N₁ sc s → FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))) =
      Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inr : ActivityLeg N₂ sc s → FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))) ∘ₗ
        copyLegMap hN B sc s := by
  simp only [copyFirstLegMap, LinearMap.add_comp, LinearMap.comp_assoc,
    funLeft_lexMap_inr_comp_extendByZero_lexMap_inr,
    funLeft_lexMap_inl_comp_extendByZero_lexMap_inr, LinearMap.comp_id, LinearMap.comp_zero,
    zero_add]

/-- **The signed generator map after the signed cover map of the smaller torus on the unit
modes, on a generator**: `Φ (ι^T e_g) = ι^{T+1} e_g` (the unit-site form of
`copySpinorMap_coverSpinorGenMap_single`). -/
theorem copyUnitMap_coverUnitGenMap_single [NeZero Nu₁] [NeZero Nu₂] (hNu : Nu₁ ∣ Nu₂)
    (hBu : Set.InjOn (latticeProj Nu₁) (Bu : Set (Fin 3 → ℤ)))
    [DecidableEq ((Bu × s) ×ₗ Fin 2)] (g : (Bu × s) ×ₗ Fin 2) :
    copyUnitMap hNu Bu s (coverUnitGenMap Bu s Nu₁ (Pi.single g 1)) =
      coverUnitGenMap Bu s Nu₂ (Pi.single g 1) := by
  classical
  obtain ⟨⟨⟨⟨z, hz⟩, β⟩, b⟩, rfl⟩ := toLex.surjective g
  have hB₂ := injOn_latticeProj_of_dvd hNu hBu
  have hcopy : copyUnitMap hNu Bu s
      (Pi.single (toLex ((latticeProj Nu₁ z, β), b) : ((Fin 3 → ZMod Nu₁) × s) ×ₗ Fin 2) 1) =
      copySign Nu₁ Nu₂ Bu (latticeProj Nu₂ z) •
        Pi.single (toLex ((latticeProj Nu₂ z, β), b) : ((Fin 3 → ZMod Nu₂) × s) ×ₗ Fin 2) 1 := by
    refine LinearMap.mulLeft_comp_funLeft_single _ _ ?_ ?_ fun j' hj' hρ ↦ ?_
    · simp only [ofLex_toLex, torusReduce_latticeProj hNu]
    · rfl
    · obtain ⟨⟨⟨y, β'⟩, b'⟩, rfl⟩ := toLex.surjective j'
      simp only [ofLex_toLex, toLex_inj, Prod.mk.injEq] at hj' hρ ⊢
      obtain ⟨⟨hy, rfl⟩, rfl⟩ := hρ
      refine ⟨⟨?_, rfl⟩, rfl⟩
      obtain ⟨z', hz', rfl⟩ := mem_image.1 (mem_of_copySign_ne_zero hj')
      rw [torusReduce_latticeProj hNu] at hy
      rw [hBu (mem_coe.2 hz') (mem_coe.2 hz) hy]
  rw [coverUnitGenMap_single hBu, coverUnitGenMap_single hB₂, map_smul]
  change latticeFermionSign Nu₁ z • copyUnitMap hNu Bu s
      (Pi.single (toLex ((latticeProj Nu₁ z, β), b) : ((Fin 3 → ZMod Nu₁) × s) ×ₗ Fin 2) 1) =
    latticeFermionSign Nu₂ z •
      Pi.single (toLex ((latticeProj Nu₂ z, β), b) : ((Fin 3 → ZMod Nu₂) × s) ×ₗ Fin 2) 1
  rw [hcopy, smul_smul, copySign_latticeProj hB₂ hz, ← mul_assoc, latticeFermionSign_mul_self,
    one_mul]

/-- **`Φ ∘ ι^T = ι^{T+1}` on the unit modes over `B_u`** (the linear maps). -/
theorem copyUnitMap_comp_coverUnitGenMap [NeZero Nu₁] [NeZero Nu₂] (hNu : Nu₁ ∣ Nu₂)
    (hBu : Set.InjOn (latticeProj Nu₁) (Bu : Set (Fin 3 → ℤ))) [Finite s] :
    copyUnitMap hNu Bu s ∘ₗ coverUnitGenMap Bu s Nu₁ = coverUnitGenMap Bu s Nu₂ := by
  classical
  have : Fintype s := Fintype.ofFinite s
  have : Fintype ((Bu × s) ×ₗ Fin 2) := inferInstanceAs (Fintype ((Bu × s) × Fin 2))
  refine LinearMap.pi_ext' fun g ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.single_apply]
  exact copyUnitMap_coverUnitGenMap_single hNu hBu g

/-- **`Φ ∘ ι^T = ι^{T+1}` on the generators of the first localization over `B_u` and `B`**
(QED3.tex 31a47c5 prop:rgcov-common-lifts l.13070–13093, at the levels `k ≥ 1`): the signed
generator map `copyFirstLegMap` between the tori after the covering generator map of the smaller
torus is the covering generator map of the top torus, on sets `B_u`, `B` on which the reductions
to the smaller torus are injective (`2 s_c < N₁` separates the two sites of a pair). -/
theorem copyFirstLegMap_comp_coverFirstGenMap [NeZero N₁] [NeZero N₂] [NeZero Nu₁] [NeZero Nu₂]
    (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂)
    (hBu : Set.InjOn (latticeProj Nu₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ))) [Finite s]
    [LinearOrder (ActivityLeg N₁ sc s)] [LinearOrder (ActivityLeg N₂ sc s)] (h2 : 2 * sc < N₁) :
    copyFirstLegMap hN hNu Bu B sc s ∘ₗ coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu₁ hB =
      coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu₂ (injOn_latticeProj_of_dvd hN hB) := by
  classical
  have : Fintype s := Fintype.ofFinite s
  have : Fintype (CoverFirstLeg Bu B sc s ×ₗ Fin 2) :=
    inferInstanceAs (Fintype (CoverFirstLeg Bu B sc s × Fin 2))
  have hBu₂ := injOn_latticeProj_of_dvd hNu hBu
  have hB₂ := injOn_latticeProj_of_dvd hN hB
  have hl : copyFirstLegMap hN hNu Bu B sc s ∘ₗ
      (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu₁ hB ∘ₗ
        Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inl : Bu × s → CoverFirstLeg Bu B sc s))) =
      coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu₂ hB₂ ∘ₗ
        Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inl : Bu × s → CoverFirstLeg Bu B sc s)) := by
    rw [coverFirstGenMap_comp_extendByZero_lexMap_inl hBu hB, ← LinearMap.comp_assoc,
      copyFirstLegMap_comp_extendByZero_lexMap_inl, LinearMap.comp_assoc,
      copyUnitMap_comp_coverUnitGenMap hNu hBu,
      coverFirstGenMap_comp_extendByZero_lexMap_inl hBu₂ hB₂]
  have hr : copyFirstLegMap hN hNu Bu B sc s ∘ₗ
      (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu₁ hB ∘ₗ
        Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inr : CoverLeg B sc s → CoverFirstLeg Bu B sc s))) =
      coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu₂ hB₂ ∘ₗ
        Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inr : CoverLeg B sc s → CoverFirstLeg Bu B sc s)) := by
    rw [coverFirstGenMap_comp_extendByZero_lexMap_inr hBu hB, ← LinearMap.comp_assoc,
      copyFirstLegMap_comp_extendByZero_lexMap_inr, LinearMap.comp_assoc,
      copyLegMap_comp_coverGenMap hN hB h2,
      coverFirstGenMap_comp_extendByZero_lexMap_inr hBu₂ hB₂]
  refine LinearMap.pi_ext' fun g ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.single_apply]
  obtain ⟨⟨a | ξ, c⟩, rfl⟩ := toLex.surjective g
  · have e : (Pi.single (toLex (Sum.inl a, c)) 1 : CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℂ) =
        Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inl : Bu × s → CoverFirstLeg Bu B sc s)) (Pi.single (toLex (a, c)) 1) :=
      by rw [extendByZero_single (lexMap_injective Sum.inl_injective)]; rfl
    rw [e]
    exact LinearMap.congr_fun hl _
  · have e : (Pi.single (toLex (Sum.inr ξ, c)) 1 : CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℂ) =
        Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inr : CoverLeg B sc s → CoverFirstLeg Bu B sc s))
          (Pi.single (toLex (ξ, c)) 1) :=
      by rw [extendByZero_single (lexMap_injective Sum.inr_injective)]; rfl
    rw [e]
    exact LinearMap.congr_fun hr _

/-- **`Φ ∘ ι^T = ι^{T+1}` on the unit modes and the generators of the first localization**
(the algebra maps of the generators of `chamberFiniteActivity` on the two tori; QED3.tex 31a47c5
prop:rgcov-common-lifts l.13070–13093 at the levels `k ≥ 1`): `copyFirstAlgMap` after the
algebra map of the cover maps of the smaller torus (`coverUnitGenMap` on the modes,
`coverFirstGenMap` on the generators) is the algebra map of the cover maps of the top torus. -/
theorem copyFirstAlgMap_comp_map_coverUnitGenMap_prodMap_coverFirstGenMap [NeZero N₁]
    [NeZero N₂] [NeZero Nu₁] [NeZero Nu₂] (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂)
    (hBu : Set.InjOn (latticeProj Nu₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ))) [Finite s]
    [LinearOrder (ActivityLeg N₁ sc s)] [LinearOrder (ActivityLeg N₂ sc s)] (h2 : 2 * sc < N₁) :
    (copyFirstAlgMap hN hNu Bu B sc s).comp (ExteriorAlgebra.map
        ((coverUnitGenMap Bu s Nu₁).prodMap
          (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu₁ hB))) =
      ExteriorAlgebra.map ((coverUnitGenMap Bu s Nu₂).prodMap
        (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu₂
          (injOn_latticeProj_of_dvd hN hB))) := by
  unfold copyFirstAlgMap
  rw [ExteriorAlgebra.map_comp_map, LinearMap.prodMap_comp,
    copyUnitMap_comp_coverUnitGenMap hNu hBu,
    copyFirstLegMap_comp_coverFirstGenMap hN hNu hBu hB h2]

/-- **`Φ ∘ map inr = map inr ∘ map copyFirstLegMap`**: on the generators of the first
localization the signed generator map is `map copyFirstLegMap` (the form of
`copyAlgMap_map_inr`). -/
theorem copyFirstAlgMap_map_inr (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂)
    (a : ExteriorAlgebra ℂ (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁) ×ₗ Fin 2 → ℂ)) :
    copyFirstAlgMap hN hNu Bu B sc s
        (map (LinearMap.inr ℂ (((Fin 3 → ZMod Nu₁) × s) ×ₗ Fin 2 → ℂ) _) a) =
      map (LinearMap.inr ℂ (((Fin 3 → ZMod Nu₂) × s) ×ₗ Fin 2 → ℂ) _)
        (map (copyFirstLegMap hN hNu Bu B sc s) a) := by
  have h : (copyUnitMap hNu Bu s).prodMap (copyFirstLegMap hN hNu Bu B sc s) ∘ₗ
      LinearMap.inr ℂ (((Fin 3 → ZMod Nu₁) × s) ×ₗ Fin 2 → ℂ)
        (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁) ×ₗ Fin 2 → ℂ) =
      LinearMap.inr ℂ (((Fin 3 → ZMod Nu₂) × s) ×ₗ Fin 2 → ℂ)
        (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂) ×ₗ Fin 2 → ℂ) ∘ₗ
        copyFirstLegMap hN hNu Bu B sc s :=
    LinearMap.ext fun v ↦ by simp
  have h2 : (copyFirstAlgMap hN hNu Bu B sc s).comp
      (map (LinearMap.inr ℂ (((Fin 3 → ZMod Nu₁) × s) ×ₗ Fin 2 → ℂ)
        (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁) ×ₗ Fin 2 → ℂ))) =
      (map (LinearMap.inr ℂ (((Fin 3 → ZMod Nu₂) × s) ×ₗ Fin 2 → ℂ)
        (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂) ×ₗ Fin 2 → ℂ))).comp
          (map (copyFirstLegMap hN hNu Bu B sc s)) := by
    rw [copyFirstAlgMap, ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map, h]
  exact AlgHom.congr_fun h2 a

end Extraction

end AbelianGauge
