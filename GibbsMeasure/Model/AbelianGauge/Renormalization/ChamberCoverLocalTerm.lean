/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityCoverRange
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CouplingLipschitz

/-!
# The cover local terms of the finite activity at the levels `k ≥ 1`

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13276–13283 at `k ≥ 1` ("Common lifts
preserve the subpolymers ... The contour radii, coefficient weights and pairings of ordered
products for the identity covariance agree. Each common photon coordinate has the same normalized
truncated Gaussian law; unused coordinates and modes integrate to one"), in the cover form of the
local calculus (`val_fluctuationLogarithm_connectedPolymers_eq_map_cover`): the local terms of
the connected logarithm are the continuous even lifts, in the box coordinates, of the finite
activity (`WeightedEven.liftContinuous`, `0` when there is no continuous lift). Here the local
term of a torus is identified with the image under the cover maps of a COVER local term: the
continuous even lift of the signed pullback of the finite activity to the covering generators.

Above level zero the finite activity is not a polynomial in the photon field, and its continuity
in the box coordinates is a statement with analytic premises
(`val_liftContinuous_chamberFiniteActivity_of_continuous`). No continuity is used here: a
continuous lift of one family is carried to one of the other, and both lifts are `0` otherwise.

* `ExteriorAlgebra.mulLeft_comp_funLeft_comp_extendByZero_comp_mulLeft`: the signed pullback
  after the signed injection is the identity.
* `ExteriorAlgebra.WeightedEven.continuous_repr_val_apply`,
  `ExteriorAlgebra.WeightedEven.exists_continuousMap_val_eq_map_comp`: the coefficients of a
  continuous family of the weighted even algebra are continuous; a continuous lift is carried by
  a linear map of the generators and a continuous map of the parameters.
* **`ExteriorAlgebra.WeightedEven.val_liftContinuous_eq_map_val_liftContinuous_comp`**: if
  `g = φ_* ∘ f ∘ p` and `f = ψ_* ∘ g ∘ s` for linear maps `φ`, `ψ` of the generators and
  continuous maps `p`, `s` of the parameters, then `lift g y = φ_* lift f (p y)` in value.
* `Extraction.mulLeft_comp_funLeft_comp_coverUnitGenMap`,
  `Extraction.mulLeft_comp_funLeft_comp_coverFirstGenMap`: the signed pullbacks after the two
  cover maps are the identity.
* **`val_liftContinuous_chamberFiniteActivity_eq_map_cover`**: on one torus, for every family of
  photon fields over a topological space, the local term is the image under the cover maps of
  the cover local term (from the range statement
  `map_coverUnitGenMap_prodMap_coverFirstGenMap_chamberFiniteActivity`).
* **`val_liftContinuous_eq_map_cover_of_copyFirstAlgMap_eq`**: for two families on two parameter
  spaces related by the signed generator map `copyFirstAlgMap` along a continuous map `p` with a
  continuous right inverse, the first in the range of its cover maps, the local term of the
  second at `z` is the image under the cover maps of the top torus of the cover local term of
  the first at `p z`.

NOT HERE, said first: the measure-preserving map of the box coordinates, the comparison of the
logarithms (`Renormalization/ChamberLogarithmCoverAgreement`). Nothing here is a claim about a
mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm EuclideanSpace Localization
open scoped Kronecker NNReal

namespace ExteriorAlgebra

section SignedPullbackInjection

variable {R : Type*} [CommRing R] {I J : Type*} {g : I → J}

/-- **The signed pullback after the signed injection is the identity**: for `g` injective and
`c_i² = 1`, `v ↦ c * extend g v ↦ c * (c * v) = v` (`Function.Injective.extend_apply`); the
companion of `extendByZero_comp_mulLeft_mulLeft_comp_funLeft_single`, which composes the two maps
in the other order on the image generators. -/
theorem mulLeft_comp_funLeft_comp_extendByZero_comp_mulLeft (hg : Function.Injective g)
    {c : I → R} (hc : ∀ i, c i * c i = 1) :
    (LinearMap.mulLeft R c ∘ₗ LinearMap.funLeft R R g) ∘ₗ
        (Function.ExtendByZero.linearMap R R g ∘ₗ LinearMap.mulLeft R c) = LinearMap.id := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  have h : Function.extend g (c * v) 0 (g i) = (c * v) i := hg.extend_apply (c * v) 0 i
  calc c i * Function.extend g (c * v) 0 (g i) = c i * (c i * v i) := by rw [h]; rfl
    _ = v i := by rw [← mul_assoc, hc i, one_mul]

end SignedPullbackInjection

namespace WeightedEven

section LiftTransfer

variable {I J M N X Y : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
  {b : Module.Basis I ℂ M} {w : I → ℝ} [Fact (∀ i, 0 < w i)]
  {b' : Module.Basis J ℂ N} {w' : J → ℝ} [Fact (∀ j, 0 < w' j)]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- **The coefficients of a continuous family of the weighted even algebra are continuous**: a
coefficient is a linear functional on a finite-dimensional normed space. -/
theorem continuous_repr_val_apply (G : C(X, WeightedEven b w)) (S : Finset I) :
    Continuous fun x ↦ b.ExteriorAlgebra.repr (val b w (G x)) S := by
  have h : Continuous ((Finsupp.lapply S ∘ₗ b.ExteriorAlgebra.repr.toLinearMap) ∘ₗ
      (val b w).toLinearMap) := LinearMap.continuous_of_finiteDimensional _
  exact (h.comp G.continuous).congr fun _ ↦ rfl

/-- **A continuous even lift is carried by a linear map of the generators and a continuous map of
the parameters**: if `f` has a continuous lift into the weighted even algebra of `b`, `w`, then
`y ↦ φ_* f (p y)` has one into that of `b'`, `w'` (continuous coefficients by
`continuous_repr_val_apply` and `continuous_repr_linearMap_apply`, even values by
`map_mem_even`, then `val_liftContinuous`). -/
theorem exists_continuousMap_val_eq_map_comp (φ : M →ₗ[ℂ] N) {pc : Y → X} (hpc : Continuous pc)
    {f : X → ExteriorAlgebra ℂ M}
    (h : ∃ G : C(X, WeightedEven b w), ∀ x, val b w (G x) = f x) :
    ∃ G' : C(Y, WeightedEven b' w'), ∀ y,
      val b' w' (G' y) = ExteriorAlgebra.map φ (f (pc y)) := by
  obtain ⟨G, hG⟩ := h
  have hfc : ∀ S, Continuous fun x ↦ b.ExteriorAlgebra.repr (f x) S := fun S ↦
    (continuous_repr_val_apply G S).congr fun x ↦ by rw [hG x]
  have hfe : ∀ x, f x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ M) := fun x ↦ by
    rw [← hG x]
    exact SetLike.coe_mem (G x : CliffordAlgebra.even (0 : QuadraticForm ℂ M))
  refine ⟨liftContinuous b' w' fun y ↦ ExteriorAlgebra.map φ (f (pc y)), fun y ↦
    val_liftContinuous (fun T ↦ ?_) (fun y ↦ map_mem_even φ (hfe (pc y))) y⟩
  exact ((continuous_repr_linearMap_apply b b' (ExteriorAlgebra.map φ).toLinearMap hfc T).comp
    hpc).congr fun _ ↦ rfl

/-- **The continuous even lift along a linear map of the generators and a retraction of the
parameters** (the form of `val_liftContinuous_map` and `val_liftContinuous_comp_map` for two
modules of generators and two parameter spaces): if `g y = φ_* f (p y)` for every `y` and
`f x = ψ_* g (s x)` for every `x`, with `p`, `s` continuous, then
`lift g y = φ_* lift f (p y)` in value. A continuous lift of either family is carried to one of
the other (`exists_continuousMap_val_eq_map_comp`), and both lifts are `0` otherwise; no
continuity of `f` or `g` is used. -/
theorem val_liftContinuous_eq_map_val_liftContinuous_comp (φ : M →ₗ[ℂ] N) (ψ : N →ₗ[ℂ] M)
    {pc : Y → X} (hpc : Continuous pc) {sx : X → Y} (hsx : Continuous sx)
    {f : X → ExteriorAlgebra ℂ M} {g : Y → ExteriorAlgebra ℂ N}
    (hg : ∀ y, g y = ExteriorAlgebra.map φ (f (pc y)))
    (hf : ∀ x, f x = ExteriorAlgebra.map ψ (g (sx x))) (y : Y) :
    val b' w' (liftContinuous b' w' g y) =
      ExteriorAlgebra.map φ (val b w (liftContinuous b w f (pc y))) := by
  by_cases h : ∃ G : C(X, WeightedEven b w), ∀ x, val b w (G x) = f x
  · have h' : ∃ G' : C(Y, WeightedEven b' w'), ∀ y, val b' w' (G' y) = g y :=
      Exists.imp (fun G' hG' y ↦ (hG' y).trans (hg y).symm)
        (exists_continuousMap_val_eq_map_comp φ hpc h)
    rw [val_liftContinuous_of_exists h', val_liftContinuous_of_exists h, hg]
  · have h' : ¬ ∃ G' : C(Y, WeightedEven b' w'), ∀ y, val b' w' (G' y) = g y := fun hG' ↦
      h (Exists.imp (fun G hG x ↦ (hG x).trans (hf x).symm)
        (exists_continuousMap_val_eq_map_comp ψ hsx hG'))
    simp only [liftContinuous, h, h', ↓reduceDIte, ContinuousMap.zero_apply, map_zero]

end LiftTransfer

end WeightedEven

end ExteriorAlgebra

namespace AbelianGauge

namespace Extraction

open OddCover

variable {Bu B : Finset (Fin 3 → ℤ)} {s : Type*}

/-- **The signed pullback of the unit modes after the signed cover map is the identity** (on a
set `B_u` on which the reduction to `(ℤ/N_u)³` is injective;
`ExteriorAlgebra.mulLeft_comp_funLeft_comp_extendByZero_comp_mulLeft`,
`latticeFermionSign_mul_self`). -/
theorem mulLeft_comp_funLeft_comp_coverUnitGenMap {Nu : ℕ}
    (hBu : Set.InjOn (latticeProj Nu) (Bu : Set (Fin 3 → ℤ))) :
    (LinearMap.mulLeft ℂ (fun g : (Bu × s) ×ₗ Fin 2 ↦
          latticeFermionSign Nu (((ofLex g).1.1 : Bu) : Fin 3 → ℤ)) ∘ₗ
        LinearMap.funLeft ℂ ℂ
          (lexMap (Prod.map (fun b : Bu ↦ latticeProj Nu (b : Fin 3 → ℤ)) (id : s → s)))) ∘ₗ
      coverUnitGenMap Bu s Nu = LinearMap.id :=
  mulLeft_comp_funLeft_comp_extendByZero_comp_mulLeft
    (lexMap_injective (injective_prodMap_latticeProj_unit hBu))
    fun g ↦ latticeFermionSign_mul_self Nu (((ofLex g).1.1 : Bu) : Fin 3 → ℤ)

/-- **The signed pullback of the generators of the first localization after their cover map is
the identity** (on sets `B_u`, `B` on which the reductions are injective;
`coverFirstLegProj_injective`, `coverFirstGenSign_mul_self`). -/
theorem mulLeft_comp_funLeft_comp_coverFirstGenMap {N Nu sc : ℕ} [NeZero N]
    (hBu : Set.InjOn (latticeProj Nu) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) :
    (LinearMap.mulLeft ℂ (coverFirstGenSign N Nu : CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℂ) ∘ₗ
        LinearMap.funLeft ℂ ℂ (lexMap (coverFirstLegProj Nu hB))) ∘ₗ
      coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu hB = LinearMap.id :=
  mulLeft_comp_funLeft_comp_extendByZero_comp_mulLeft
    (lexMap_injective (coverFirstLegProj_injective hBu hB)) (coverFirstGenSign_mul_self N Nu)

end Extraction

open Extraction OddCover Polymer ExteriorAlgebra.WeightedEven

/-- HYPOTHESES, said first: those of the RANGE statement
`map_coverUnitGenMap_prodMap_coverFirstGenMap_chamberFiniteActivity` (the torus `(ℤ/L^k N₁)³`
with cubes of side `s_c`, aligned coarse blocks, the reductions injective on `B_u` and `B`, `B`
containing the sites over the cubes at distance at most one from `Ỹ`, the blocks of the sites of
`B` in `B_u`, `Y` in the reduction of `Ỹ`, the legs of the incoming activities admissible for
their polymers), a family `Zf` of photon fields over a topological space `D`, positive weights
and linear orders on the two sets of generators. No analytic premise and no continuity of the
family.
**The local term of a torus at the levels `k ≥ 1` is the image under its cover maps of the cover
local term** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13262–13266 with
l.13276–13283 at `k ≥ 1`; the premise `hV` of
`val_fluctuationLogarithm_connectedPolymers_eq_map_cover` on one torus, with the identity of the
parameters; the level `k ≥ 1` form of
`val_liftContinuous_levelZeroFiniteActivity_projectedFluctuationFamily_eq_map_cover`, for every
family): the value at `z` of the continuous even lift of `z ↦ F(Zf z, Y)` is the image under
`coverUnitGenMap` and `coverFirstGenMap` of the value at `z` of the continuous even lift of the
signed pullback of `F(Zf z, Y)` to the covering generators over `B_u`, `B`. Both lifts exist
together (`val_liftContinuous_eq_map_val_liftContinuous_comp` at the identity of `D`, from the
RANGE statement) and are `0` otherwise. -/
theorem val_liftContinuous_chamberFiniteActivity_eq_map_cover
    {L k N₁ K' Kp sc : ℕ} [NeZero L] [NeZero N₁] [NeZero K'] [NeZero Kp] [NeZero sc]
    {s : Type*} [DecidableEq s] [Fintype s] {Bc : Type*} [DecidableEq Bc]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder ((Fin 3 → ZMod N₁) × s)]
    (hK₁ : sc * (L * K') = L ^ k * N₁) (hdvd : L * L ^ k ∣ sc)
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * N₁)) × SignedPerm (Fin 3) → ℂ))
    (π : (Fin 3 → ZMod N₁) → Bc)
    (hπ : IsTorusBlocks (L * L ^ k) (π ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₁))
    (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₁) → ℂˣ)
    (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ)
    (m' : ℂ)
    {E : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ)}
    (hEs : ∀ X ζ, E X ζ ∈ supportAlg ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s |
      IsActivityLeg (ZMod.torusCast (L ^ k * N₁)) sc (L * K') X ξ}))
    (hys : ∀ X, y X ∈ supportAlg ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s |
      IsActivityLeg (ZMod.torusCast (L ^ k * N₁)) sc (L * K') X ξ}))
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    {D : Type*} [TopologicalSpace D]
    (Zf : D → ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod Kp) → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ))
    {Yt Bu B : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    {Y : Finset (Fin 3 → ZMod (L * K'))} (hY : Y ⊆ Yt.image (latticeProj (L * K')))
    (wW wWc : ℝ) (wl : FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℝ)
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2) ⊕ _))]
    [LinearOrder (Bu × s)] [LinearOrder (CoverFirstLeg Bu B sc s)]
    (wc : CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℝ)
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wWc) wc (ofLex g : ((Bu × s) ×ₗ Fin 2) ⊕ _))] (z : D) :
    val (((Pi.basisFun ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2))).reindex toLex)
      (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
      (liftContinuous _ _ (fun z : D ↦
        chamberFiniteActivity γ w ρ (ZMod.torusCast (L ^ k * N₁)) (torusBlockIndex (L ^ k) N₁) m
          Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 (Zf z) ζ Y) z) =
      ExteriorAlgebra.map ((coverUnitGenMap Bu s N₁).prodMap
          (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) N₁ hB))
        (val (((Pi.basisFun ℂ ((Bu × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (CoverFirstLeg Bu B sc s ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wWc) wc (ofLex g))
          (liftContinuous _ _ (fun z : D ↦ ExteriorAlgebra.map
            ((LinearMap.mulLeft ℂ (fun g : (Bu × s) ×ₗ Fin 2 ↦
                  latticeFermionSign N₁ (((ofLex g).1.1 : Bu) : Fin 3 → ℤ)) ∘ₗ
                LinearMap.funLeft ℂ ℂ (lexMap
                  (Prod.map (fun b : Bu ↦ latticeProj N₁ (b : Fin 3 → ℤ)) (id : s → s)))).prodMap
              (LinearMap.mulLeft ℂ
                  (coverFirstGenSign (L ^ k * N₁) N₁ : CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℂ) ∘ₗ
                LinearMap.funLeft ℂ ℂ (lexMap (coverFirstLegProj N₁ hB))))
            (chamberFiniteActivity γ w ρ (ZMod.torusCast (L ^ k * N₁))
              (torusBlockIndex (L ^ k) N₁) m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
              (Zf z) ζ Y)) z)) := by
  refine val_liftContinuous_eq_map_val_liftContinuous_comp (pc := id) (sx := id)
    ((coverUnitGenMap Bu s N₁).prodMap (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) N₁ hB))
    ((LinearMap.mulLeft ℂ (fun g : (Bu × s) ×ₗ Fin 2 ↦
          latticeFermionSign N₁ (((ofLex g).1.1 : Bu) : Fin 3 → ℤ)) ∘ₗ
        LinearMap.funLeft ℂ ℂ (lexMap
          (Prod.map (fun b : Bu ↦ latticeProj N₁ (b : Fin 3 → ℤ)) (id : s → s)))).prodMap
      (LinearMap.mulLeft ℂ
          (coverFirstGenSign (L ^ k * N₁) N₁ : CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℂ) ∘ₗ
        LinearMap.funLeft ℂ ℂ (lexMap (coverFirstLegProj N₁ hB))))
    continuous_id continuous_id (fun z ↦ ?_) (fun _ ↦ rfl) z
  exact (map_coverUnitGenMap_prodMap_coverFirstGenMap_chamberFiniteActivity hK₁ hdvd γ w ρ m Γ τ π
    hπ ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' hEs hys 𝒳 (Zf z) ζ hBu hB hBY hBBu hY).symm

/-- HYPOTHESES, said first: two tori of sides `N₁ ∣ N₂` with unit tori of sides `N_{u,1} ∣ N_{u,2}`
and `2 s_c < N₁`; the reductions to the smaller tori injective on `B_u` and `B`; two parameter
spaces with a continuous map `p : Ω₂ → Ω₁` and a continuous right inverse `s` (`p ∘ s = id`);
`hr`: the family `f₁` on `Ω₁` is fixed by its signed pullback followed by its cover maps (the
RANGE statement); `hc`: `copyFirstAlgMap (f₁ (p z)) = f₂ z` (the comparison along the signed
generator map). No continuity of `f₁`, `f₂`.
**The local terms of the top torus are the images of the cover local terms along the map of the
parameters** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13276–13283 at `k ≥ 1`; the
premise `hV` of `val_fluctuationLogarithm_connectedPolymers_eq_map_cover` on the top torus): the
value at `z` of the continuous even lift of `f₂` is the image under the cover maps of the top
torus (`coverUnitGenMap`, `coverFirstGenMap` at `N_{u,2}`) of the value at `p z` of the
continuous even lift of the signed pullback of `f₁` to the covering generators over `B_u`, `B`
(the cover local term). Proof: `f₂ = ι₂ ∘ pull₁ ∘ f₁ ∘ p`
(`copyFirstAlgMap_comp_map_coverUnitGenMap_prodMap_coverFirstGenMap`) and
`pull₁ ∘ f₁ = pull₂ ∘ f₂ ∘ s` (`mulLeft_comp_funLeft_comp_coverUnitGenMap`,
`mulLeft_comp_funLeft_comp_coverFirstGenMap`, `ExteriorAlgebra.leftInverse_map_iff`), then
`val_liftContinuous_eq_map_val_liftContinuous_comp`. -/
theorem val_liftContinuous_eq_map_cover_of_copyFirstAlgMap_eq {N₁ N₂ Nu₁ Nu₂ sc : ℕ}
    [NeZero N₁] [NeZero N₂] [NeZero Nu₁] [NeZero Nu₂] {s : Type*} [Fintype s]
    {Bu B : Finset (Fin 3 → ℤ)} (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂)
    (hBu : Set.InjOn (latticeProj Nu₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    [LinearOrder (ActivityLeg N₁ sc s)] [LinearOrder (ActivityLeg N₂ sc s)] (h2 : 2 * sc < N₁)
    [LinearOrder (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))] [LinearOrder ((Fin 3 → ZMod Nu₁) × s)]
    [LinearOrder (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))] [LinearOrder ((Fin 3 → ZMod Nu₂) × s)]
    [LinearOrder (Bu × s)] [LinearOrder (CoverFirstLeg Bu B sc s)]
    (wW wWc : ℝ) (wl₂ : FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂) ×ₗ Fin 2 → ℝ)
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl₂
      (ofLex g : (((Fin 3 → ZMod Nu₂) × s) ×ₗ Fin 2) ⊕ _))]
    (wc : CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℝ)
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wWc) wc (ofLex g : ((Bu × s) ×ₗ Fin 2) ⊕ _))]
    {Ω₁ Ω₂ : Type*} [TopologicalSpace Ω₁] [TopologicalSpace Ω₂]
    {pc : Ω₂ → Ω₁} (hpc : Continuous pc) {sx : Ω₁ → Ω₂} (hsx : Continuous sx)
    (hps : ∀ z, pc (sx z) = z)
    {f₁ : Ω₁ → ExteriorAlgebra ℂ ((((Fin 3 → ZMod Nu₁) × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁) ×ₗ Fin 2 → ℂ))}
    {f₂ : Ω₂ → ExteriorAlgebra ℂ ((((Fin 3 → ZMod Nu₂) × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂) ×ₗ Fin 2 → ℂ))}
    (hr : ∀ z, ExteriorAlgebra.map ((coverUnitGenMap Bu s Nu₁).prodMap
          (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu₁ hB))
        (ExteriorAlgebra.map
          ((LinearMap.mulLeft ℂ (fun g : (Bu × s) ×ₗ Fin 2 ↦
                latticeFermionSign Nu₁ (((ofLex g).1.1 : Bu) : Fin 3 → ℤ)) ∘ₗ
              LinearMap.funLeft ℂ ℂ (lexMap
                (Prod.map (fun b : Bu ↦ latticeProj Nu₁ (b : Fin 3 → ℤ)) (id : s → s)))).prodMap
            (LinearMap.mulLeft ℂ
                (coverFirstGenSign N₁ Nu₁ : CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℂ) ∘ₗ
              LinearMap.funLeft ℂ ℂ (lexMap (coverFirstLegProj Nu₁ hB))))
          (f₁ z)) = f₁ z)
    (hc : ∀ z, copyFirstAlgMap hN hNu Bu B sc s (f₁ (pc z)) = f₂ z) (z : Ω₂) :
    val (((Pi.basisFun ℂ (((Fin 3 → ZMod Nu₂) × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂) ×ₗ Fin 2))).reindex toLex)
      (fun g ↦ Sum.elim (fun _ ↦ wW) wl₂ (ofLex g)) (liftContinuous _ _ f₂ z) =
      ExteriorAlgebra.map ((coverUnitGenMap Bu s Nu₂).prodMap
          (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu₂ (injOn_latticeProj_of_dvd hN hB)))
        (val (((Pi.basisFun ℂ ((Bu × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (CoverFirstLeg Bu B sc s ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wWc) wc (ofLex g))
          (liftContinuous _ _ (fun z : Ω₁ ↦ ExteriorAlgebra.map
            ((LinearMap.mulLeft ℂ (fun g : (Bu × s) ×ₗ Fin 2 ↦
                  latticeFermionSign Nu₁ (((ofLex g).1.1 : Bu) : Fin 3 → ℤ)) ∘ₗ
                LinearMap.funLeft ℂ ℂ (lexMap
                  (Prod.map (fun b : Bu ↦ latticeProj Nu₁ (b : Fin 3 → ℤ)) (id : s → s)))).prodMap
              (LinearMap.mulLeft ℂ
                  (coverFirstGenSign N₁ Nu₁ : CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℂ) ∘ₗ
                LinearMap.funLeft ℂ ℂ (lexMap (coverFirstLegProj Nu₁ hB))))
            (f₁ z)) (pc z))) := by
  have hBu₂ := injOn_latticeProj_of_dvd hNu hBu
  have hB₂ := injOn_latticeProj_of_dvd hN hB
  have hcc := copyFirstAlgMap_comp_map_coverUnitGenMap_prodMap_coverFirstGenMap (sc := sc)
    (s := s) hN hNu hBu hB h2
  have hg : ∀ z, f₂ z = ExteriorAlgebra.map ((coverUnitGenMap Bu s Nu₂).prodMap
        (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu₂ hB₂))
      (ExteriorAlgebra.map
        ((LinearMap.mulLeft ℂ (fun g : (Bu × s) ×ₗ Fin 2 ↦
              latticeFermionSign Nu₁ (((ofLex g).1.1 : Bu) : Fin 3 → ℤ)) ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap
              (Prod.map (fun b : Bu ↦ latticeProj Nu₁ (b : Fin 3 → ℤ)) (id : s → s)))).prodMap
          (LinearMap.mulLeft ℂ
              (coverFirstGenSign N₁ Nu₁ : CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℂ) ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (coverFirstLegProj Nu₁ hB))))
        (f₁ (pc z))) := fun z ↦
    (hc z).symm.trans ((congrArg (copyFirstAlgMap hN hNu Bu B sc s) (hr (pc z)).symm).trans
      ((AlgHom.comp_apply _ _ _).symm.trans (DFunLike.congr_fun hcc _)))
  have hid : Function.LeftInverse
      ((LinearMap.mulLeft ℂ (fun g : (Bu × s) ×ₗ Fin 2 ↦
            latticeFermionSign Nu₂ (((ofLex g).1.1 : Bu) : Fin 3 → ℤ)) ∘ₗ
          LinearMap.funLeft ℂ ℂ (lexMap
            (Prod.map (fun b : Bu ↦ latticeProj Nu₂ (b : Fin 3 → ℤ)) (id : s → s)))).prodMap
        (LinearMap.mulLeft ℂ
            (coverFirstGenSign N₂ Nu₂ : CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℂ) ∘ₗ
          LinearMap.funLeft ℂ ℂ (lexMap (coverFirstLegProj Nu₂ hB₂))))
      ((coverUnitGenMap Bu s Nu₂).prodMap
        (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu₂ hB₂)) := fun v ↦ Prod.ext
    (LinearMap.congr_fun (mulLeft_comp_funLeft_comp_coverUnitGenMap (s := s) hBu₂) v.1)
    (LinearMap.congr_fun
      (mulLeft_comp_funLeft_comp_coverFirstGenMap (sc := sc) (s := s) hBu₂ hB₂) v.2)
  refine val_liftContinuous_eq_map_val_liftContinuous_comp _
    ((LinearMap.mulLeft ℂ (fun g : (Bu × s) ×ₗ Fin 2 ↦
          latticeFermionSign Nu₂ (((ofLex g).1.1 : Bu) : Fin 3 → ℤ)) ∘ₗ
        LinearMap.funLeft ℂ ℂ (lexMap
          (Prod.map (fun b : Bu ↦ latticeProj Nu₂ (b : Fin 3 → ℤ)) (id : s → s)))).prodMap
      (LinearMap.mulLeft ℂ
          (coverFirstGenSign N₂ Nu₂ : CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℂ) ∘ₗ
        LinearMap.funLeft ℂ ℂ (lexMap (coverFirstLegProj Nu₂ hB₂))))
    hpc hsx hg (fun z₁ ↦ ?_) z
  refine Eq.trans ?_ (congrArg _ (hg (sx z₁)).symm)
  rw [hps z₁]
  exact (ExteriorAlgebra.leftInverse_map_iff.2 hid _).symm

end AbelianGauge
