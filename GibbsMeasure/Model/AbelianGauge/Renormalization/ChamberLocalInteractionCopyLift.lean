/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityCopyLift

/-!
# The local terms of the finite activity at the levels `k ≥ 1` along the common lift

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13268–13269 at `k ≥ 1` ("Incoming
agreement and coefficient locality identify their values ... on every `X ⊆ U_i`"), for the local
terms `I(X) = 𝓔(X; 𝒜, 𝒞) - [X = □] m' ⟨ψ̄, ψ⟩_□` of `chamberFiniteActivity`: the premise `hI` of
`map_chamberFiniteActivity_copyLift`, from the correspondence of the incoming activities alone.

* `Extraction.copyFirstLegMap_gen_ordinaryGen`: the signed generator map of the first
  localization on an ordinary generator `ψ(x, β)`, `ψ̄(x, β)`.
* `map_chamberLocalInteraction_copyLift`: if `map copyFirstLegMap` carries the incoming activity
  of the smaller torus at `X` to that of the top torus at the cube lift of `X`, then
  `copyFirstAlgMap` carries the local term at `X` to the local term at the cube lift (the mass
  term is proved: `map_diagBilin_image` at the site fibres `filter_cubeIndex_image_copyLift`).

The premise on the incoming activities is the incoming agreement read under the signed generator
map; it is not discharged here. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction OddCover Polymer

namespace Extraction

/-- **The signed generator map of the first localization on an ordinary generator**: the
generator `ψ(x, β)` (bar `c`) of the smaller torus goes to `σ` times the generator of
`(e x, β)`, `e x` the lift of the site into the copy of `B` and `σ = copySign` there (the form of
`copyLegMap_gen_inl` on `FirstLeg`). -/
theorem copyFirstLegMap_gen_ordinaryGen {N₁ N₂ Nu₁ Nu₂ sc : ℕ} [NeZero N₁] [NeZero N₂]
    [NeZero Nu₁] [NeZero Nu₂] (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂) {Bu B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ))) {s : Type*} [Finite s]
    [LinearOrder (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))]
    [LinearOrder (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))] (x : ChamberSite N₁) (β : s)
    (c : Fin 2) :
    map (copyFirstLegMap hN hNu Bu B sc s) (gen (ordinaryGen N₁ sc s (Fin 3 → ZMod Nu₁) c (x, β))) =
      copySign N₁ N₂ B (copyLift hN B x.1) •
        gen (ordinaryGen N₂ sc s (Fin 3 → ZMod Nu₂) c ((copyLift hN B x.1, x.2), β)) := by
  let _ : LinearOrder (ActivityLeg N₁ sc s) :=
    LinearOrder.lift' (Sum.inr : _ → FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁)) Sum.inr_injective
  let _ : LinearOrder (ActivityLeg N₂ sc s) :=
    LinearOrder.lift' (Sum.inr : _ → FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂)) Sum.inr_injective
  have e₁ : gen (ordinaryGen N₁ sc s (Fin 3 → ZMod Nu₁) c (x, β)) =
      map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg N₁ sc s → FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))))
        (gen (toLex (Sum.inl (x, β), c) : ActivityLeg N₁ sc s ×ₗ Fin 2)) := by
    simp only [gen]
    rw [ExteriorAlgebra.map_apply_ι, extendByZero_single (lexMap_injective Sum.inr_injective)]
    rfl
  have e₂ : gen (ordinaryGen N₂ sc s (Fin 3 → ZMod Nu₂) c ((copyLift hN B x.1, x.2), β)) =
      map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg N₂ sc s → FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))))
        (gen (toLex (Sum.inl ((copyLift hN B x.1, x.2), β), c) :
          ActivityLeg N₂ sc s ×ₗ Fin 2)) := by
    simp only [gen]
    rw [ExteriorAlgebra.map_apply_ι, extendByZero_single (lexMap_injective Sum.inr_injective)]
    rfl
  rw [e₁, ← AlgHom.comp_apply, map_comp_map, copyFirstLegMap_comp_extendByZero_lexMap_inr,
    ← map_comp_map, AlgHom.comp_apply, copyLegMap_gen_inl hN hB x β c, map_smul, e₂]

end Extraction

/-- PREMISE, said first: `hE`, the incoming activities correspond at `X` under the signed
generator map of the first localization (the incoming agreement read on the two tori; not
discharged here).
**The local terms of `chamberFiniteActivity` at the levels `k ≥ 1` along the common lift**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13268–13269): let `s_c K₁ = N₁`,
`s_c K₂ = N₂`, `N₁ ∣ N₂`, `K₁ ∣ K₂`, let `Ỹ` reduce injectively to the cubes `(ℤ/K₁)³`, let `B`
reduce injectively to `(ℤ/N₁)³` and contain the sites over the cubes within one of `Ỹ`, and let
`X` lie in the reduction of `Ỹ`. If `map copyFirstLegMap` carries `𝓔₁(X; ζ₁)` to
`𝓔₂(X̃; ζ₂)`, `X̃` the cube lift of `X`, then `copyFirstAlgMap` carries the local term
`𝓔₁(X; ζ₁) - [X = □] m' ⟨ψ̄, ψ⟩_□` to the local term of the top torus at `X̃` (the mass term
by `map_diagBilin_image` at the site fibres of the lift). -/
theorem map_chamberLocalInteraction_copyLift {N₁ N₂ Nu₁ Nu₂ K₁ K₂ sc : ℕ} [NeZero sc]
    [NeZero K₁] [NeZero K₂] [NeZero N₁] [NeZero N₂] [NeZero Nu₁] [NeZero Nu₂]
    (hN₁ : sc * K₁ = N₁) (hN₂ : sc * K₂ = N₂) (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂) (hK : K₁ ∣ K₂)
    {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))]
    [LinearOrder (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))]
    {Bu Yt B : Finset (Fin 3 → ℤ)} (hinj : Set.InjOn (latticeProj K₁) (Yt : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B) (ν' : ℝ) (m' : ℂ)
    (E₁ : Finset (Fin 3 → ZMod K₁) →
      ExteriorAlgebra ℂ (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁) ×ₗ Fin 2 → ℂ))
    (E₂ : Finset (Fin 3 → ZMod K₂) →
      ExteriorAlgebra ℂ (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂) ×ₗ Fin 2 → ℂ))
    {X : Finset (Fin 3 → ZMod K₁)} (hX : X ⊆ Yt.image (latticeProj K₁))
    (hE : map (copyFirstLegMap hN hNu Bu B sc s) (E₁ X) = E₂ (X.image (copyLift hK Yt))) :
    copyFirstAlgMap hN hNu Bu B sc s
        (map (LinearMap.inr ℂ (((Fin 3 → ZMod Nu₁) × s) ×ₗ Fin 2 → ℂ) _)
          (localInteraction (fun x : ChamberSite N₁ ↦ cubeIndex sc K₁ x.1)
            (ordinaryGen N₁ sc s (Fin 3 → ZMod Nu₁) 0)
            (ordinaryGen N₁ sc s (Fin 3 → ZMod Nu₁) 1) ν' m' E₁ X)) =
      map (LinearMap.inr ℂ (((Fin 3 → ZMod Nu₂) × s) ×ₗ Fin 2 → ℂ) _)
        (localInteraction (fun x : ChamberSite N₂ ↦ cubeIndex sc K₂ x.1)
          (ordinaryGen N₂ sc s (Fin 3 → ZMod Nu₂) 0)
          (ordinaryGen N₂ sc s (Fin 3 → ZMod Nu₂) 1) ν' m' E₂ (X.image (copyLift hK Yt))) := by
  rw [copyFirstAlgMap_map_inr]
  congr 1
  have hc : ∀ x ∈ sitesOver (fun x : ChamberSite N₁ ↦ cubeIndex sc K₁ x.1) X,
      x.1 ∈ B.image (latticeProj N₁) ∧
        cubeIndex sc K₂ (copyLift hN B x.1) = copyLift hK Yt (cubeIndex sc K₁ x.1) :=
    fun x hx ↦ cubeIndex_copyLift hN₁ hN₂ hN hK hinj hB hBY (hX (mem_filter.1 hx).2)
  have hdiag := map_diagBilin_image (fun x : ChamberSite N₁ ↦ cubeIndex sc K₁ x.1)
    (fun x : ChamberSite N₂ ↦ cubeIndex sc K₂ x.1) (ordinaryGen N₁ sc s (Fin 3 → ZMod Nu₁) 0)
    (ordinaryGen N₁ sc s (Fin 3 → ZMod Nu₁) 1) (ordinaryGen N₂ sc s (Fin 3 → ZMod Nu₂) 0)
    (ordinaryGen N₂ sc s (Fin 3 → ZMod Nu₂) 1) (map (copyFirstLegMap hN hNu Bu B sc s)) X
    (X.image (copyLift hK Yt)) (e := fun x ↦ (copyLift hN B x.1, x.2))
    (by
      intro x _ y _ hxy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      exact Prod.ext (copyLift_injective hN B h1) h2)
    (filter_cubeIndex_image_copyLift hN₁ hN₂ hN hK hinj hB hBY hX)
    (fun x ↦ copySign N₁ N₂ B (copyLift hN B x.1)) (fun x ↦ copySign N₁ N₂ B (copyLift hN B x.1))
    (fun x hx ↦ copySign_mul_self ((copyLift_spec hN B x.1).2 (hc x hx).1))
    (fun x _ β ↦ copyFirstLegMap_gen_ordinaryGen hN hNu hB x β 0)
    (fun x _ β ↦ copyFirstLegMap_gen_ordinaryGen hN hNu hB x β 1) ν' 1
  simp only [localInteraction, map_sub, hE, card_image_of_injective _ (copyLift_injective hK Yt)]
  split_ifs
  · rw [map_smul, hdiag]
  · rw [map_zero]

end AbelianGauge
