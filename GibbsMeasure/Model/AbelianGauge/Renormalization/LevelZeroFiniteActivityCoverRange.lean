/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverSpinorGenMap
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionLocality
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.SignedInjectionRange

/-!
# The level-zero finite activity lies in the image of the two cover maps

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison (l.13262–13266: "the component proof in
prop:rgnl-finite-locality confines the surviving fermion columns to `U_i` itself ... thus these
are polynomials in just the identified generators") at `k = 0`, with the legs of l.13100–13102
("ordinary legs over `X̃` and admissible pair legs lie in `X̃^{~1}`"): on the torus `(ℤ/N)³`,
`N = M K`, for a covering set `Ỹ`, a set `B` of covering sites on which the reduction is
injective and which contains the sites over the cubes within one of `Ỹ`, and a polymer set `Y`
in the reduction of `Ỹ`, the level-zero `F(Y)` is the image under the two cover maps
(`coverSpinorGenMap` on the fluctuation modes, `coverGenMap` on the legs) of its signed pullback
to the covering generators over `B`.

* `Extraction.coverGenSign_mul_self`, `Extraction.coverSpinorGenMap_pullback_single`,
  `Extraction.coverGenMap_pullback_single`: each cover map after its signed pullback fixes the
  generators of the reduced covering modes and legs.
* `map_coverSpinorGenMap_prodMap_coverGenMap_levelZeroFiniteActivity` (the RANGE statement with
  its explicit preimage) and
  `levelZeroFiniteActivity_mem_range_map_coverSpinorGenMap_prodMap_coverGenMap`: from the mode
  locality `levelZeroFiniteActivity_mem_localSubalgebra`, the leg locality
  `levelZeroFiniteActivity_mem_adjoin_isActivityLeg`, the covering legs of the admissible legs
  (`Extraction.exists_coverLegProj_eq_of_isActivityLeg`) and the covering sites over the
  reduction of `Ỹ` (`Extraction.exists_mem_latticeProj_eq_of_cubeIndex`).

The statement holds for every photon field, polymer set, mass and connection pair and every
level-zero datum: it is a statement on generators only. NOT HERE, said first: the cover local
terms, the polymer correspondence and the comparison of the logarithms. Nothing here is a claim
about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

namespace Extraction

open OddCover

variable {B : Finset (Fin 3 → ℤ)} {s : Type*}

/-- **The sign of a covering generator squares to one** (`latticeFermionSign_mul_self`). -/
theorem coverGenSign_mul_self {sc : ℕ} (N : ℕ) (g : CoverLeg B sc s ×ₗ Fin 2) :
    coverGenSign N g * coverGenSign N g = 1 := by
  have h : ∀ x : CoverLeg B sc s,
      Sum.elim (fun a ↦ latticeFermionSign N (a.1.1 : Fin 3 → ℤ))
          (fun q ↦ latticeFermionSign N (q.1.1.1.1 : Fin 3 → ℤ)) x *
        Sum.elim (fun a ↦ latticeFermionSign N (a.1.1 : Fin 3 → ℤ))
          (fun q ↦ latticeFermionSign N (q.1.1.1.1 : Fin 3 → ℤ)) x = 1 := by
    rintro (a | q) <;> exact latticeFermionSign_mul_self N _
  exact h (ofLex g).1

/-- **The signed cover map on the modes after its signed pullback fixes the generator of a
reduced covering mode**: for a site `z` of `B`, on which the reduction to `(ℤ/N)³` is injective,
`e_{((pr z, l), a), b} ↦ σ_N(z) e_{((z, l), a), b} ↦ e_{((pr z, l), a), b}`
(`extendByZero_comp_mulLeft_mulLeft_comp_funLeft_single`). -/
theorem coverSpinorGenMap_pullback_single {N : ℕ}
    {_d : DecidableEq ((ChamberSite N × s) ×ₗ Fin 2)}
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) {z : Fin 3 → ℤ} (hz : z ∈ B)
    (l : SignedPerm (Fin 3)) (a : s) (b : Fin 2) :
    coverSpinorGenMap B s N
        ((LinearMap.mulLeft ℂ (fun g : (CoverSite B × s) ×ₗ Fin 2 ↦
            latticeFermionSign N (((ofLex g).1.1.1 : B) : Fin 3 → ℤ)) ∘ₗ
          LinearMap.funLeft ℂ ℂ (lexMap (Prod.map (coverSiteProj (B := B) N) (id : s → s))))
          (Pi.single (toLex (((latticeProj N z, l), a), b) : (ChamberSite N × s) ×ₗ Fin 2) 1)) =
      Pi.single (toLex (((latticeProj N z, l), a), b) : (ChamberSite N × s) ×ₗ Fin 2) 1 :=
  extendByZero_comp_mulLeft_mulLeft_comp_funLeft_single (_dJ := _d)
    (lexMap_injective ((coverSiteProj_injective hB).prodMap Function.injective_id))
    (c := fun g : (CoverSite B × s) ×ₗ Fin 2 ↦
      latticeFermionSign N (((ofLex g).1.1.1 : B) : Fin 3 → ℤ))
    (toLex ((((⟨z, hz⟩ : B), l), a), b)) (latticeFermionSign_mul_self N z)

/-- **The cover map on the legs after its signed pullback fixes the generator of a reduced
covering leg** (`coverGenSign_mul_self`). -/
theorem coverGenMap_pullback_single {N sc : ℕ} [NeZero N]
    {_d : DecidableEq (ActivityLeg N sc s ×ₗ Fin 2)}
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) (g : CoverLeg B sc s ×ₗ Fin 2) :
    coverGenMap hB
        ((LinearMap.mulLeft ℂ (coverGenSign N : CoverLeg B sc s ×ₗ Fin 2 → ℂ) ∘ₗ
          LinearMap.funLeft ℂ ℂ (coverGenProj hB)) (Pi.single (coverGenProj hB g) 1)) =
      Pi.single (coverGenProj hB g) 1 :=
  extendByZero_comp_mulLeft_mulLeft_comp_funLeft_single (_dJ := _d)
    (coverGenProj_injective hB) (c := (coverGenSign N : CoverLeg B sc s ×ₗ Fin 2 → ℂ)) g
    (coverGenSign_mul_self N g)

end Extraction

open Extraction OddCover

/-- **The level-zero `F(Y)` over the reduction of a covering set is the image under the two cover
maps of its signed pullback** (the RANGE statement; QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13262–13266 at `k = 0`, "these are polynomials in just the identified
generators"): on `(ℤ/N)³`, `N = M K`, with `p` the reduction of the covering lattice, for a set
`B` of covering sites on which the reduction is injective and which contains the sites over the
cubes within one of `Ỹ`, and `Y ⊆ pr Ỹ`, the algebra map of the cover maps
(`coverSpinorGenMap`, `coverGenMap`) carries the algebra map of the signed pullbacks
(`v ↦ σ * (v ∘ pr)` on the modes and on the legs) of `F(Y; 𝒜, 𝒞)` back to `F(Y; 𝒜, 𝒞)`, for
every photon field, polymer set, mass, connection pair and level-zero datum
(`ExteriorAlgebra.map_prodMap_map_prodMap_eq_self_of_mem_localSubalgebra_of_mem_adjoin`). -/
theorem map_coverSpinorGenMap_prodMap_coverGenMap_levelZeroFiniteActivity {M K K' N : ℕ}
    [NeZero M] [NeZero K] [NeZero K'] [NeZero N] (hMK : M * K = N) {s : Type*} [DecidableEq s]
    [Fintype s] [LinearOrder (ActivityLeg N M s)] [LinearOrder (ChamberSite N × s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B₁ : Type*} [DecidableEq B₁]
    (β : (Fin 3 → ZMod N) → B₁) (ℓ : ℕ) [NeZero ℓ] (m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (L : ℕ) (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    {Yt B : Finset (Fin 3 → ℤ)} (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    {Y : Finset (Fin 3 → ZMod K)} (hY : Y ⊆ Yt.image (latticeProj K)) :
    ExteriorAlgebra.map ((coverSpinorGenMap B s N).prodMap (coverGenMap hB))
        (ExteriorAlgebra.map
          ((LinearMap.mulLeft ℂ (fun g : (CoverSite B × s) ×ₗ Fin 2 ↦
                latticeFermionSign N (((ofLex g).1.1.1 : B) : Fin 3 → ℤ)) ∘ₗ
              LinearMap.funLeft ℂ ℂ
                (lexMap (Prod.map (coverSiteProj (B := B) N) (id : s → s)))).prodMap
            (LinearMap.mulLeft ℂ (coverGenSign N : CoverLeg B M s ×ₗ Fin 2 → ℂ) ∘ₗ
              LinearMap.funLeft ℂ ℂ (coverGenProj hB)))
          (levelZeroFiniteActivity (sc := M) γ w ρ (ZMod.torusCast N) β ℓ m Γ bL τ q α L m' Zf
            𝒳 ζ Y)) =
      levelZeroFiniteActivity (sc := M) γ w ρ (ZMod.torusCast N) β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ
        Y := by
  refine map_prodMap_map_prodMap_eq_self_of_mem_localSubalgebra_of_mem_adjoin
    (_dκ := Classical.decEq _)
    (M := WeightedEven.modesOf (fun v : ChamberSite N × s ↦ cubeIndex M K v.1.1) Y)
    (A := {ξ : ActivityLeg N M s | IsActivityLeg (ZMod.torusCast N) M K Y ξ}) _ _ _ _
    (fun q hq ↦ ?_) (fun v hv ↦ ?_)
    (levelZeroFiniteActivity_mem_localSubalgebra γ w ρ (ZMod.torusCast N) β ℓ m Γ bL τ q α L hMK
      (Nat.pos_of_ne_zero (NeZero.ne M)) m' Zf 𝒳 ζ Y)
    (levelZeroFiniteActivity_mem_adjoin_isActivityLeg γ w ρ (ZMod.torusCast N) β ℓ m Γ bL τ q α
      L m' Zf 𝒳 ζ subset_rfl)
  · obtain ⟨⟨⟨⟨x, l⟩, a⟩, b⟩, rfl⟩ := toLex.surjective q
    have hx : cubeIndex M K x ∈ Y := (mem_filter.1 (mem_pairSupp.1 hq)).2
    obtain ⟨z, hz, -, rfl⟩ := exists_mem_latticeProj_eq_of_cubeIndex hMK hBY (hY hx)
    exact coverSpinorGenMap_pullback_single hB hz l a b
  · refine (LinearMap.comp_apply _ _ v).symm.trans
      (apply_eq_self_of_mem_supportSpan
        (coverGenMap hB ∘ₗ (LinearMap.mulLeft ℂ (coverGenSign N : CoverLeg B M s ×ₗ Fin 2 → ℂ) ∘ₗ
          LinearMap.funLeft ℂ ℂ (coverGenProj hB))) (fun g hg ↦ ?_) hv)
    obtain ⟨⟨ξ, b⟩, rfl⟩ := toLex.surjective g
    obtain ⟨lg, hlg⟩ := exists_coverLegProj_eq_of_isActivityLeg hMK hB hBY hY hg
    have hlg' : coverLegProj hB lg = ξ := hlg
    subst hlg'
    rw [LinearMap.comp_apply]
    exact coverGenMap_pullback_single hB (toLex (lg, b))

/-- **The level-zero `F(Y)` over the reduction of a covering set lies in the range of the algebra
map of the two cover maps** (the RANGE statement in its membership form; hypotheses and source
as in `map_coverSpinorGenMap_prodMap_coverGenMap_levelZeroFiniteActivity`). -/
theorem levelZeroFiniteActivity_mem_range_map_coverSpinorGenMap_prodMap_coverGenMap
    {M K K' N : ℕ} [NeZero M] [NeZero K] [NeZero K'] [NeZero N] (hMK : M * K = N) {s : Type*}
    [DecidableEq s] [Fintype s] [LinearOrder (ActivityLeg N M s)]
    [LinearOrder (ChamberSite N × s)] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    {B₁ : Type*} [DecidableEq B₁] (β : (Fin 3 → ZMod N) → B₁) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
    (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (L : ℕ) (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    {Yt B : Finset (Fin 3 → ℤ)} (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    {Y : Finset (Fin 3 → ZMod K)} (hY : Y ⊆ Yt.image (latticeProj K)) :
    levelZeroFiniteActivity (sc := M) γ w ρ (ZMod.torusCast N) β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ Y ∈
      (ExteriorAlgebra.map ((coverSpinorGenMap B s N).prodMap
        (coverGenMap (sc := M) hB))).range :=
  (AlgHom.mem_range _).2 ⟨_, map_coverSpinorGenMap_prodMap_coverGenMap_levelZeroFiniteActivity hMK γ
    w ρ β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ hB hBY hY⟩

end AbelianGauge
