/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverSubstitutionSeam
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityCopyLift

/-!
# `sub_{Y,B}` of two tori at the cube-lift sets: the premise `hsub` of the finite activity

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13195, l.13206–13210 at `k ≥ 1`
("Their membership indicators agree by common-lift separation") and prop:rgcov-common-lifts
l.13070–13088 (the lift into the copy of `Ỹ`): at the sets
`Y₁ = {x | cubeIndex s_c (L K') x ∈ U}` and `Y₂ = {x | cubeIndex s_c (L K'') x ∈ copyLift U}` of
the premise `hsub` of `map_chamberFiniteActivity_copyLift`, the membership correspondence and the
tying conditions of `copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap_seam` are proved
from the common-lift geometry of `Ỹ`, `B_u` and `B`.

* `injOn_latticeProj_setOf_latticeCoarse_mem`: the reduction to `(ℤ/ℓN)³` is injective on the
  sites of the blocks of a set `B_u` on which the reduction to `(ℤ/N)³` is injective.
* `OddCover.latticeCoarse_mem_of_injOn_of_cubeIndex_mem` (`LevelZeroCommonLiftSeamFree`):
  common-lift separation of the cubes, consumed here.
* `cubeIndex_latticeProj_mem_iff_mem_image_copyLift`: the membership correspondence `hYc`.
* `exists_mem_latticeProj_eq_of_mem_unitLabelsOver_setOf`,
  `mem_of_mem_unitLabelsOver_setOf_cubeIndex`, `mem_image_of_cubeIndex_mem_image_copyLift`:
  the tying conditions `hU`, `hblock`, `hYB`.
* `copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap_seam_copyLift`: the premise `hsub`
  of `map_chamberFiniteActivity_copyLift` at the seam connections, in its form `∀ U ⊆ Y`.
* `map_chamberFiniteActivity_copyLift_seam`: `map_chamberFiniteActivity_copyLift` at the seam
  connections with `hsub` proved.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm
  EuclideanSpace CubicalCell

namespace AbelianGauge.Extraction

open OddCover

/-- **The reduction is injective on the sites of a set of blocks** on which the reduction of the
blocks is injective: two sites of the blocks of `B_u` with the same reduction modulo `ℓ N` have
blocks with the same reduction modulo `N`, hence the same block, and the same residue modulo `ℓ`
(the separation of the period copies, QED3.tex 31a47c5 prop:rgcov-common-lifts l.13070–13088). -/
theorem injOn_latticeProj_setOf_latticeCoarse_mem {ℓ N : ℕ} [NeZero ℓ] {Bu : Set (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N) Bu) :
    Set.InjOn (latticeProj (ℓ * N)) {z | latticeCoarse ℓ z ∈ Bu} := by
  have hℓ : (ℓ : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  intro z hz z' hz' he
  have hm : ∀ μ, ∃ m : ℤ, z' μ = z μ + ℓ * (N * m) := fun μ ↦ by
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun he μ)
    exact ⟨m, by push_cast at hm; linear_combination hm⟩
  have hc : latticeCoarse ℓ z = latticeCoarse ℓ z' := hBu hz hz' (funext fun μ ↦ by
    obtain ⟨m, hm⟩ := hm μ
    simp only [latticeProj, latticeCoarse]
    rw [hm, Int.add_mul_ediv_left _ _ hℓ]
    push_cast [ZMod.natCast_self]
    ring)
  funext μ
  obtain ⟨m, hm⟩ := hm μ
  have h1 : z μ / ℓ = z' μ / ℓ := congrFun hc μ
  have h2 : z' μ % ℓ = z μ % ℓ := by rw [hm, Int.add_mul_emod_self_left]
  have e1 := Int.mul_ediv_add_emod (z μ) ℓ
  have e2 := Int.mul_ediv_add_emod (z' μ) ℓ
  rw [h1] at e1
  linarith

/-- PREMISES, said first: the reduction of `Ỹ` to `(ℤ/L K')³` is injective; the reduction of the
sites to `(ℤ/L^k N₁)³` is injective on a set `S` containing `z` and the sites over the cubes of
`Ỹ`; `U` lies in the reduction of `Ỹ`.
**The membership correspondence at the cube-lift sets** (QED3.tex 31a47c5 l.13206–13210 at
`k ≥ 1`; the premise `hYc` of `copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap`): the
cube of the reduction of `z` to the smaller site torus is in `U` iff the cube of its reduction
to the top site torus is in the cube lift of `U`. From top to small through the reduction
(`torusReduce_copyLift`) with no premise on `z`; from small to top by separation. -/
theorem cubeIndex_latticeProj_mem_iff_mem_image_copyLift {L k N₁ N₂ K' K'' sc : ℕ} [NeZero L]
    [NeZero N₁] [NeZero N₂] [NeZero K'] [NeZero K''] [NeZero sc] (hK : K' ∣ K'')
    (hN₁ : sc * (L * K') = L ^ k * N₁) (hN₂ : sc * (L * K'') = L ^ k * N₂)
    {Yt : Finset (Fin 3 → ℤ)} (hinj : Set.InjOn (latticeProj (L * K')) (Yt : Set (Fin 3 → ℤ)))
    {S : Set (Fin 3 → ℤ)} (hS : Set.InjOn (latticeProj (L ^ k * N₁)) S)
    (hYS : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ S) {U : Finset (Fin 3 → ZMod (L * K'))}
    (hU : U ⊆ Yt.image (latticeProj (L * K'))) {z : Fin 3 → ℤ} (hz : z ∈ S) :
    cubeIndex sc (L * K') (latticeProj (L ^ k * N₁) z) ∈ U ↔
      cubeIndex sc (L * K'') (latticeProj (L ^ k * N₂) z) ∈
        U.image (copyLift (mul_dvd_mul_left L hK) Yt) := by
  rw [cubeIndex_latticeProj hN₂]
  constructor
  · intro hu
    have hy := latticeCoarse_mem_of_injOn_of_cubeIndex_mem hN₁ hS hYS hz (hU hu)
    rw [cubeIndex_latticeProj hN₁] at hu
    exact mem_image.2 ⟨_, hu, copyLift_latticeProj _ hinj hy⟩
  · intro hu
    obtain ⟨c, hc, hce⟩ := mem_image.1 hu
    have h' := congrArg (torusReduce (Fin 3) (mul_dvd_mul_left L hK)) hce
    rw [torusReduce_copyLift, torusReduce_latticeProj] at h'
    rw [cubeIndex_latticeProj hN₁, ← h']
    exact hc

/-- PREMISES, said first: the sites over the cubes of `Ỹ` lie in `B`, the blocks of the sites of
`B` in `B_u`; `U` lies in the reduction of `Ỹ`.
**Every unit label over the cube set is the reduction of a unit site of `B_u`** (the tying premise
`hU` of `copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap` at
`Y₁ = {x | cubeIndex s_c (L K') x ∈ U}`). -/
theorem exists_mem_latticeProj_eq_of_mem_unitLabelsOver_setOf {L k N₁ K' sc : ℕ} [NeZero L]
    [NeZero N₁] [NeZero K'] [NeZero sc] {s : Type*} [Fintype s]
    (hN₁ : sc * (L * K') = L ^ k * N₁) {Yt Bu B : Finset (Fin 3 → ℤ)}
    (hBY : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B) (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    {U : Finset (Fin 3 → ZMod (L * K'))} (hU : U ⊆ Yt.image (latticeProj (L * K'))) :
    ∀ a ∈ unitLabelsOver (s := s)
        {x : Fin 3 → ZMod (L ^ k * N₁) | cubeIndex sc (L * K') x ∈ U},
      ∃ bt ∈ Bu, latticeProj N₁ bt = a.1 := by
  have hℓ : 0 < L ^ k := Nat.pos_of_ne_zero (NeZero.ne _)
  intro a ha
  simp only [unitLabelsOver, mem_filter, mem_univ, true_and] at ha
  have hc : cubeIndex sc (L * K')
      (latticeProj (L ^ k * N₁) (blockCenter (L ^ k) (ZMod.torusLift a.1))) ∈ U :=
    ha _ (by
      rw [torusCoarse_latticeProj, latticeCoarse_blockCenter hℓ]
      exact ZMod.torusCast_torusLift N₁ a.1)
  obtain ⟨y, hy, hyc⟩ := mem_image.1 (hU hc)
  obtain ⟨z, hz, hzc⟩ := exists_latticeCoarse_eq_of_cubeIndex hN₁ hyc.symm
  refine ⟨latticeCoarse (L ^ k) z, hBBu z (hBY z (by rw [hz]; exact hy)), ?_⟩
  rw [← torusCoarse_latticeProj, hzc, torusCoarse_latticeProj, latticeCoarse_blockCenter hℓ]
  exact ZMod.torusCast_torusLift N₁ a.1

/-- PREMISES, said first: the reduction to `(ℤ/N₁)³` is injective on `B_u`; the sites over the
cubes of `Ỹ` lie in `B`, the blocks of the sites of `B` in `B_u`; `U` lies in the reduction of
`Ỹ`. **The blocks of the unit labels of `B_u` over the cube set lie in `B`** (the tying premise
`hblock` of `copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap`; by separation,
`injOn_latticeProj_setOf_latticeCoarse_mem`). -/
theorem mem_of_mem_unitLabelsOver_setOf_cubeIndex {L k N₁ K' sc : ℕ} [NeZero L] [NeZero N₁]
    [NeZero K'] [NeZero sc] {s : Type*} [Fintype s] (hN₁ : sc * (L * K') = L ^ k * N₁)
    {Yt Bu B : Finset (Fin 3 → ℤ)} (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B) (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    {U : Finset (Fin 3 → ZMod (L * K'))} (hU : U ⊆ Yt.image (latticeProj (L * K'))) :
    ∀ bt ∈ Bu, ∀ β : s, (latticeProj N₁ bt, β) ∈ unitLabelsOver (s := s)
        {x : Fin 3 → ZMod (L ^ k * N₁) | cubeIndex sc (L * K') x ∈ U} →
      ∀ z, latticeCoarse (L ^ k) z = bt → z ∈ B := by
  intro bt hbt β hβ z hz
  simp only [unitLabelsOver, mem_filter, mem_univ, true_and] at hβ
  have hc : cubeIndex sc (L * K') (latticeProj (L ^ k * N₁) z) ∈ U :=
    hβ _ (by rw [torusCoarse_latticeProj, hz])
  refine hBY z (latticeCoarse_mem_of_injOn_of_cubeIndex_mem hN₁
    (injOn_latticeProj_setOf_latticeCoarse_mem hBu) (fun z' hz' ↦ ?_) ?_ (hU hc))
  · exact mem_coe.2 (hBBu z' (hBY z' hz'))
  · change latticeCoarse (L ^ k) z ∈ (Bu : Set (Fin 3 → ℤ))
    rw [hz]
    exact mem_coe.2 hbt

/-- PREMISES, said first: the reduction of `Ỹ` to `(ℤ/L K')³` is injective; the sites over the
cubes of `Ỹ` lie in `B`; `U` lies in the reduction of `Ỹ`. **The top cube set lies in the copy of
`B`** (the tying premise `hYB` of `copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap` at
`Y₂ = {x | cubeIndex s_c (L K'') x ∈ copyLift U}`). -/
theorem mem_image_of_cubeIndex_mem_image_copyLift {L k N₂ K' K'' sc : ℕ} [NeZero L] [NeZero N₂]
    [NeZero K'] [NeZero K''] [NeZero sc] (hK : K' ∣ K'') (hN₂ : sc * (L * K'') = L ^ k * N₂)
    {Yt B : Finset (Fin 3 → ℤ)} (hinj : Set.InjOn (latticeProj (L * K')) (Yt : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B) {U : Finset (Fin 3 → ZMod (L * K'))}
    (hU : U ⊆ Yt.image (latticeProj (L * K'))) :
    ∀ y ∈ {x : Fin 3 → ZMod (L ^ k * N₂) |
        cubeIndex sc (L * K'') x ∈ U.image (copyLift (mul_dvd_mul_left L hK) Yt)},
      y ∈ B.image (latticeProj (L ^ k * N₂)) := by
  intro y hy
  obtain ⟨c, hc, hce⟩ := mem_image.1 (show cubeIndex sc (L * K'') y ∈ _ from hy)
  obtain ⟨y₀, hy₀, rfl⟩ := mem_image.1 (hU hc)
  rw [copyLift_latticeProj _ hinj hy₀] at hce
  obtain ⟨z, hz, hzy⟩ := exists_latticeCoarse_eq_of_cubeIndex hN₂ hce.symm
  exact mem_image.2 ⟨z, hBY z (by rw [hz]; exact hy₀), hzy⟩

/-- PREMISES, said first: the cube tori `(ℤ/L K')³`, `(ℤ/L K'')³` with `K' ∣ K''` carry cubes of
side `s_c` of the site tori (`s_c L K' = L^k N₁`, `s_c L K'' = L^k N₂`); the reduction of `Ỹ` to
`(ℤ/L K')³` is injective and `Y` lies in it; the sites over the cubes of `Ỹ` lie in `B`; and the
premises of `copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap_seam` that do not mention
the cube sets: the seam-free connections agree on `R`, `R'` (injective reduction) contains `R`
with the end points of its links, `B` and the block centres of `B_u`, the reductions are
injective on `B_u` and `B`, the blocks of the sites of `B` and of their type-`3` neighbours lie in
`B_u`, the blocks of `B_u` and the points `x^{(3)} - e_μ` of `B` lie in `R`.
**The premise `hsub` of `map_chamberFiniteActivity_copyLift` at the seam connections**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13195, l.13206–13210 at `k ≥ 1`): for every
`U ⊆ Y` and every `x`, `Φ (map (id × sub_{Y₁,B}) x) = map (id × sub_{Y₂,B}) (Φ x)` at
`Y₁ = {x | cubeIndex s_c (L K') x ∈ U}`, `Y₂ = {x | cubeIndex s_c (L K'') x ∈ copyLift U}`, with
the membership correspondence and the tying conditions at the cube sets proved. -/
theorem copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap_seam_copyLift
    {L k N₁ N₂ K' K'' sc : ℕ} [NeZero L] [NeZero N₁] [NeZero N₂] [NeZero K'] [NeZero K'']
    [NeZero sc] {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (C C' : Matrix s s ℂ) (hL : Odd L)
    (hK : K' ∣ K'') (hN : N₁ ∣ N₂) (hN₁ : sc * (L * K') = L ^ k * N₁)
    (hN₂ : sc * (L * K'') = L ^ k * N₂) (hsc : 2 * (sc + 1) < L ^ k * N₁) (b μ h : ℝ) {q : ℝ}
    (hq : q ≠ 0) (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) {R : Set (Fin 3 → ℤ)}
    {R' : Finset (Fin 3 → ℤ)} (hR' : Set.InjOn (latticeProj (L ^ k * N₁)) (R' : Set (Fin 3 → ℤ)))
    (hRR' : ∀ z ∈ R, z ∈ R' ∧ ∀ ν, z + Pi.single ν 1 ∈ R')
    (h𝒜 : ∀ z ∈ R, ∀ ν, 𝒜₁ ⟨latticeProj (L ^ k * N₁) z, ν⟩ + 𝒞₁ ⟨latticeProj (L ^ k * N₁) z, ν⟩ =
      𝒜₂ ⟨latticeProj (L ^ k * N₂) z, ν⟩ + 𝒞₂ ⟨latticeProj (L ^ k * N₂) z, ν⟩)
    {Bu B : Finset (Fin 3 → ℤ)} (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBR' : ∀ z ∈ B, z ∈ R') (hcR' : ∀ bt ∈ Bu, blockCenter (L ^ k) bt ∈ R')
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    (hBBu₃ : ∀ z ∈ B, ∀ g : SignedPerm (Fin 3),
      latticeCoarse (L ^ k) (z + g • translationPart (wallReflection (Fin.last 3))) ∈ Bu)
    (hR : ∀ z, latticeCoarse (L ^ k) z ∈ Bu → z ∈ R)
    (hR₃ : ∀ z ∈ B, ∀ (g : SignedPerm (Fin 3)) ν,
      z + g • translationPart (wallReflection (Fin.last 3)) - Pi.single ν 1 ∈ R)
    {Yt : Finset (Fin 3 → ℤ)} (hinj : Set.InjOn (latticeProj (L * K')) (Yt : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B) {Y : Finset (Fin 3 → ZMod (L * K'))}
    (hY : Y ⊆ Yt.image (latticeProj (L * K'))) :
    ∀ U ⊆ Y, ∀ x : ExteriorAlgebra ℂ ((((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ)),
    copyFirstAlgMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s
        (map (LinearMap.prodMap LinearMap.id (reconstructionSubstitutionMap (sc := sc)
          (ZMod.torusCast (L ^ k * N₁)) γ w ρ C C'
            {x : Fin 3 → ZMod (L ^ k * N₁) | cubeIndex sc (L * K') x ∈ U} b μ h q
            fun y ↦ (𝒜₁ + (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * N₁)
              (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞₁ :
                LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
              (LatticeLink.equivCubicalCell.symm y))) x) =
      map (LinearMap.prodMap LinearMap.id (reconstructionSubstitutionMap (sc := sc)
          (ZMod.torusCast (L ^ k * N₂)) γ w ρ C C'
            {x : Fin 3 → ZMod (L ^ k * N₂) |
              cubeIndex sc (L * K'') x ∈ U.image (copyLift (mul_dvd_mul_left L hK) Yt)} b μ h q
            fun y ↦ (𝒜₂ + (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * N₂)
              (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞₂ :
                LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ)
              (LatticeLink.equivCubicalCell.symm y)))
        (copyFirstAlgMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s x) := by
  intro U hU x
  have hUY := hU.trans hY
  refine copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap_seam γ w ρ C C' hL hN hsc _ _
    b μ h hq 𝒜₁ 𝒞₁ 𝒜₂ 𝒞₂ hR' hRR' h𝒜 hBu hB hBR' hcR'
    (exists_mem_latticeProj_eq_of_mem_unitLabelsOver_setOf hN₁ hBY hBBu hUY)
    (mem_of_mem_unitLabelsOver_setOf_cubeIndex hN₁ hBu hBY hBBu hUY)
    (mem_image_of_cubeIndex_mem_image_copyLift hK hN₂ hinj hBY hUY) hBBu hBBu₃ hR hR₃
    (fun z hz ↦ ?_) x
  exact cubeIndex_latticeProj_mem_iff_mem_image_copyLift hK hN₁ hN₂ hinj
    (injOn_latticeProj_setOf_latticeCoarse_mem hBu)
    (fun z' hz' ↦ mem_coe.2 (hBBu z' (hBY z' hz'))) hUY (mem_coe.2 hz)

open Polymer Localization in
/-- REDUCTION in three of its four ingredients, said first: `hV`, `hI`, `hW` of
`map_chamberFiniteActivity_copyLift` stay premises (the first families, the local terms, the
shifts by `W_k^#`); the ingredient `hsub` is PROVED here
(`copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap_seam_copyLift`) from the premises
of the common lift said there: the cube sizes, the sites over the cubes of `Ỹ` in `B`, and the
premises at `R`, `R'`, `B_u`, `B` of
`copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap_seam`.
**The finite activity at the levels `k ≥ 1` along the common lift, at the seam connections**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13195, l.13206–13210, l.13245–13283):
`map_chamberFiniteActivity_copyLift` at `p_i = ZMod.torusCast`, the connection pairs
`(𝒜_i + A_χ, 𝒞_i)` with the seams `A_χ` of `α = π / q`, with `hsub` discharged. -/
theorem map_chamberFiniteActivity_copyLift_seam {L k N₁ N₂ K' K'' sc : ℕ} [NeZero L] [NeZero N₁]
    [NeZero N₂] [NeZero K'] [NeZero K''] [NeZero sc] (h : K' ∣ K'') (hN : N₁ ∣ N₂)
    (hN₁ : sc * (L * K') = L ^ k * N₁) (hN₂ : sc * (L * K'') = L ^ k * N₂)
    (hsc : 2 * (sc + 1) < L ^ k * N₁) (hL : Odd L) {s : Type*}
    [DecidableEq s] [Fintype s] {Bc₁ Bc₂ : Type*} [DecidableEq Bc₁] [DecidableEq Bc₂]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (β₁ : (Fin 3 → ZMod (L ^ k * N₁)) → Fin 3 → ZMod N₁)
    (β₂ : (Fin 3 → ZMod (L ^ k * N₂)) → Fin 3 → ZMod N₂) (m : ℝ) (Γ : Matrix s s ℂ)
    (τ₁ : (CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * N₁)) × SignedPerm (Fin 3) → ℂ))
    (τ₂ : (CubicalCell (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * N₂)) × SignedPerm (Fin 3) → ℂ))
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (ψ₁ : (CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₁) → ℂˣ)
    (ψ₂ : (CubicalCell (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₂) → ℂˣ)
    (q : ℝ) (hq : q ≠ 0) (a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (c' : ℝ) (V V' : Matrix s s ℂ)
    (bT μT hT ν' : ℝ)
    (m' : ℂ)
    (E₁ : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (E₂ : Finset (Fin 3 → ZMod (L * K'')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (y₁ : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (y₂ : Finset (Fin 3 → ZMod (L * K'')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (Z₁ : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (Z₂ : ((Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ)
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) {R : Set (Fin 3 → ℤ)}
    {R' : Finset (Fin 3 → ℤ)}
    (hR' : Set.InjOn (latticeProj (L ^ k * N₁)) (R' : Set (Fin 3 → ℤ)))
    (hRR' : ∀ z ∈ R, z ∈ R' ∧ ∀ ν, z + Pi.single ν 1 ∈ R')
    (h𝒜 : ∀ z ∈ R, ∀ ν, 𝒜₁ ⟨latticeProj (L ^ k * N₁) z, ν⟩ +
      𝒞₁ ⟨latticeProj (L ^ k * N₁) z, ν⟩ =
        𝒜₂ ⟨latticeProj (L ^ k * N₂) z, ν⟩ + 𝒞₂ ⟨latticeProj (L ^ k * N₂) z, ν⟩)
    (Bu B : Finset (Fin 3 → ℤ)) (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBR' : ∀ z ∈ B, z ∈ R') (hcR' : ∀ bt ∈ Bu, blockCenter (L ^ k) bt ∈ R')
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    (hBBu₃ : ∀ z ∈ B, ∀ g : SignedPerm (Fin 3),
      latticeCoarse (L ^ k) (z + g • translationPart (wallReflection (Fin.last 3))) ∈ Bu)
    (hR : ∀ z, latticeCoarse (L ^ k) z ∈ Bu → z ∈ R)
    (hR₃ : ∀ z ∈ B, ∀ (g : SignedPerm (Fin 3)) ν,
      z + g • translationPart (wallReflection (Fin.last 3)) - Pi.single ν 1 ∈ R)
    {Yt : Finset (Fin 3 → ℤ)} (hBY : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B)
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {Y : Finset (Fin 3 → ZMod (L * K'))} (hY : Y ⊆ Yt.image (latticeProj (L * K'))) :
    let p₁ := ZMod.torusCast (ι := Fin 3) (L ^ k * N₁)
    let p₂ := ZMod.torusCast (ι := Fin 3) (L ^ k * N₂)
    let ζ₁ := (𝒜₁ + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * N₁)
      (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), 𝒞₁)
    let ζ₂ := (𝒜₂ + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * N₂)
      (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), 𝒞₂)
    let Φ := copyFirstAlgMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s
    let f := copyLift (mul_dvd_mul_left L h) Yt
    let g := paramCopyLift L h Yt
    let P₁ := fun X : Finset (Fin 3 → ZMod (L * K')) ↦
      ({c | weakeningCells L c ⊆ X} : Finset
        (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))))
    let sub₁ := fun Y ↦ (ExteriorAlgebra.map (LinearMap.prodMap
      (LinearMap.id : ((((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _))
      (reconstructionSubstitutionMap p₁ γ w ρ V V' {x | cubeIndex sc (L * K') x ∈ Y} bT μT hT q
        (fun c ↦ (ζ₁.1 + ζ₁.2) (LatticeLink.equivCubicalCell.symm c))))).toLinearMap
    let G₁ := fun i X t ↦ map (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) _)
      (weakenedFirstFamily γ w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a b' α ℓ₁ V V' Z₁ ζ₁.1 ζ₁.2 E₁ y₁ i X t)
    let G₂ := fun i X t ↦ map (LinearMap.inr ℂ (((Fin 3 → ZMod N₂) × s) ×ₗ Fin 2 → ℂ) _)
      (weakenedFirstFamily γ w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a b' α ℓ₁ V V' Z₂ ζ₂.1 ζ₂.2 E₂ y₂ i X t)
    let W₁ := fun s'' ↦ (fluctuationShift (pairMap
      (weakenedFluctuationField (sc := sc) γ w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a b' α ℓ₁ c'
        (ζ₁.1 + ζ₁.2) s'')
      (barWeakenedFluctuationField (sc := sc) γ w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a b' α ℓ₁ V V'
        (ζ₁.1 + ζ₁.2) s''))).toLinearMap
    let W₂ := fun s'' ↦ (fluctuationShift (pairMap
      (weakenedFluctuationField (sc := sc) γ w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a b' α ℓ₁ c'
        (ζ₂.1 + ζ₂.2) s'')
      (barWeakenedFluctuationField (sc := sc) γ w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a b' α ℓ₁ V V'
        (ζ₂.1 + ζ₂.2) s''))).toLinearMap
    let I₁ := fun X ↦ map (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) _)
      (localInteraction (fun x : ChamberSite (L ^ k * N₁) ↦ cubeIndex sc (L * K') x.1)
        (ordinaryGen (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) 0)
        (ordinaryGen (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) 1) ν' m' (fun X ↦ E₁ X ζ₁) X)
    let I₂ := fun X ↦ map (LinearMap.inr ℂ (((Fin 3 → ZMod N₂) × s) ×ₗ Fin 2 → ℂ) _)
      (localInteraction (fun x : ChamberSite (L ^ k * N₂) ↦ cubeIndex sc (L * K'') x.1)
        (ordinaryGen (L ^ k * N₂) sc s (Fin 3 → ZMod N₂) 0)
        (ordinaryGen (L ^ k * N₂) sc s (Fin 3 → ZMod N₂) 1) ν' m' (fun X ↦ E₂ X ζ₂) X)
    (∀ U ⊆ Y, ∀ i, ∀ X ∈ connectedPolymers (L * K'), X ⊆ U → ∀ P ⊆ univ \ P₁ X,
        X ∪ P.biUnion (weakeningCells L) = U → ∀ Q ⊆ P,
        Φ (G₁ i X (vertex (P₁ X) + ∑ j ∈ Q, Pi.single j 1)) =
          G₂ i (X.image f) (vertex ((P₁ X).image g) + ∑ j ∈ Q.image g, Pi.single j 1)) →
    (∀ X ∈ connectedPolymers (L * K'), X ⊆ Y → Φ (I₁ X) = I₂ (X.image f)) →
    (∀ X ∈ connectedPolymers (L * K'), X ⊆ Y → ∀ Q ⊆ Y \ X,
        ∀ x ∈ ({firstActivity (connectedPolymers (L * K')) P₁
                  (fun X P ↦ X ∪ P.biUnion (weakeningCells L)) sub₁ G₁ X, I₁ X} : Set _),
          Φ (W₁ (vertex X + ∑ j ∈ Q, Pi.single j 1) x) =
            W₂ (vertex (X.image f) + ∑ j ∈ Q.image f, Pi.single j 1) (Φ x)) →
    Φ (chamberFiniteActivity γ w ρ p₁ β₁ m Γ τ₁ π₁ ψ₁ q a b' α ℓ₁ c' V V' bT μT hT ν' m' E₁ y₁
        (connectedPolymers (L * K')) Z₁ ζ₁ Y) =
      chamberFiniteActivity γ w ρ p₂ β₂ m Γ τ₂ π₂ ψ₂ q a b' α ℓ₁ c' V V' bT μT hT ν' m' E₂ y₂
        (connectedPolymers (L * K'')) Z₂ ζ₂ (Y.image f) := by
  intro p₁ p₂ ζ₁ ζ₂ Φ f g P₁ sub₁ G₁ G₂ W₁ W₂ I₁ I₂ hV hI hW
  exact map_chamberFiniteActivity_copyLift h hN γ w ρ p₁ p₂ β₁ β₂ m Γ τ₁ τ₂ π₁ π₂ ψ₁ ψ₂ q a b' α
    ℓ₁ c' V V' bT μT hT ν' m' E₁ E₂ y₁ y₂ Z₁ Z₂ ζ₁ ζ₂ Bu B hadm hY
    (copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap_seam_copyLift γ w ρ V V' hL h hN
      hN₁ hN₂ hsc bT μT hT hq 𝒜₁ 𝒞₁ 𝒜₂ 𝒞₂ hR' hRR' h𝒜 hBu hB hBR' hcR' hBBu hBBu₃ hR hR₃
      (injOn_latticeProj_of_admissible hadm) hBY hY) hV hI hW

end AbelianGauge.Extraction
