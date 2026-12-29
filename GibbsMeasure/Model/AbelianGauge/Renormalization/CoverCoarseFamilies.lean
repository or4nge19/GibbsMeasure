/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.WeightedImageConj
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverBlockAverage
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverSmallnessTransfer

/-!
# The coarse fermion families at full strength on odd covers

QED3.tex 31a47c5 sets the families of the projected system on an odd cover `p : T₂ → T₁` by
pullback (l.12952–12958) and asserts that at full strength they are the exact operators of the
smaller torus (l.12977–12978 for the parameter families, l.12982–12984 for the polymer sums).
For the weakened coarse families of eq:local-coarse-families (l.7745–7753), the mean field
`H(t)` (`weakenedMeanField`), the covariance `Γ(t)` (`weakenedCovariance`) and the Dirac
primitives `M(X)` (`weakenedDiracPrimitive`), this file proves the full-strength statements at
the carrier objects, at the signed pullback data of the cover (the link field `(z₁ ∘ p) · dσ`,
the phases `(ψ₁ ∘ p) σ`, `σ = fermionSignCircle`) and aligned torus blocks:

* `isWeightedImage_penalizedOperatorC_signedPullback`: the penalized operator `F` of the cover is
  the `fermionSign`-weighted image of that of the smaller torus (l.12944–12946), from its plain
  pullback (`isWeightedImage_penalizedOperatorC_pullback`) and the sign gauge
  (`penalizedOperatorC_signedPullback_eq_conj`);
* `isWeightedImage_inv_penalizedOperatorC_signedPullback`: so is its inverse when the cover's
  operator is invertible (l.12946–12948);
* `bijOn_blockMap_of_isTorusBlocks`, `surjective_blockMap`: the unit blocks of the two tori
  correspond through a block map `bp`, bijectively on every coarse block;
* `weakenedMeanField_one_mulVec_comp_signedPullback`,
  `sum_weakenedDiracPrimitive_mulVec_comp_signedPullback`,
  `weakenedCovariance_one_mulVec_comp_signedPullback`: `H(1)`, `∑_X M(X)` and `Γ(1)` on covers.

The last three are REDUCTIONS on the values at `t = 1` that the one-torus specification
`exists_weakenedFamiliesC_spec` gives at each torus (the invertibility of `F` and of the coarse
operator, `H(1) = a b F⁻¹ 𝒬♯`, `∑_X M(X) = a b² 𝒬 F⁻¹ 𝒬♯`, `Γ(1) = (b + c P_L - ∑_X M(X))⁻¹`);
the carrier's one-torus identifications `weakenedMeanField_one_eq_meanFieldC`,
`smul_sum_weakenedDiracPrimitive_eq_sub_coarseOperatorC`, `weakenedCovariance_one_eq_inv` take
the same values as premises. The intertwining of the inverse of `F` is NOT a premise. The block
fields of the cover are the plain pullbacks along `bp`: the signed phases carry the sign.

* `coarseFamilies_signedPullback_witness`: the hypotheses on the blocks hold at a cover of
  degree three, where the weight takes the value `-1`.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell AffineSignedPerm

namespace AbelianGauge.OddCover

/-- The antiperiodic sign does not vanish. -/
theorem fermionSign_ne_zero {J N : ℕ} {ι : Type*} [Fintype ι] (x : ι → ZMod (J * N)) :
    fermionSign J N x ≠ 0 :=
  fun h ↦ by simpa [h] using fermionSign_mul_self (J := J) (N := N) x

section Blocks

variable {n : ℕ} {J N : ℕ} [NeZero J] [NeZero N] {L ℓ₁ : ℕ} {B₁ Bc B₂ Bc₂ : Type*}
  {β₁ : (Fin (n + 1) → ZMod N) → B₁} {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂}
  {π₁ : B₁ → Bc} {π₂ : B₂ → Bc₂}

/-- **The block map is onto** when the blocks of the smaller torus are. -/
theorem surjective_blockMap (hs₁ : Surjective β₁) {bp : B₂ → B₁}
    (hbp : ∀ x, β₁ (siteProj J N x) = bp (β₂ x)) : Surjective bp := fun f ↦ by
  obtain ⟨u, rfl⟩ := hs₁ f
  exact ⟨β₂ (minimalLift J N u), by rw [← hbp, siteProj_minimalLift]⟩

/-- **The block map is a bijection on every coarse block**: for surjective aligned unit blocks of
side `ℓ₁` and coarse blocks of side `L ℓ₁` of the cover and of the smaller torus, a map `bp` of the
unit blocks with `β₁ ∘ p = bp ∘ β₂` maps the unit blocks in the coarse block of `e` bijectively
onto the unit blocks in the coarse block of `bp e` (the hypothesis of
`isWeightedImage_blockMeanUnits_comp` for the coarse mean `P_L`). -/
theorem bijOn_blockMap_of_isTorusBlocks (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂)
    (hs₁ : Surjective β₁) (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) {bp : B₂ → B₁}
    (hbp : ∀ x, β₁ (siteProj J N x) = bp (β₂ x)) (e : B₂) :
    Set.BijOn bp {e' | π₂ e' = π₂ e} {f | π₁ f = π₁ (bp e)} := by
  obtain ⟨x, rfl⟩ := hs₂ e
  have hC := bijOn_siteProj_of_isTorusBlocks (J := J) (N := N) hπ₂ hπ₁ x
  refine ⟨fun e' he' ↦ ?_, fun e₁ he₁ e₂ he₂ h ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := hs₂ e'
    have hy := hC.mapsTo (show (π₂ ∘ β₂) y = (π₂ ∘ β₂) x from he')
    change π₁ (bp (β₂ y)) = π₁ (bp (β₂ x))
    rw [← hbp, ← hbp]
    exact hy
  · obtain ⟨y₁, rfl⟩ := hs₂ e₁
    obtain ⟨y₂, rfl⟩ := hs₂ e₂
    have h' : β₁ (siteProj J N y₂) = β₁ (siteProj J N y₁) := by rw [hbp, hbp, h]
    obtain ⟨y₃, hy₃, hy₃e⟩ := (bijOn_siteProj_of_isTorusBlocks hβ₂ hβ₁ y₁).surjOn
      (show siteProj J N y₂ ∈ {y | β₁ y = β₁ (siteProj J N y₁)} from h')
    have h₃ : (π₂ ∘ β₂) y₃ = (π₂ ∘ β₂) x := by
      change π₂ (β₂ y₃) = π₂ (β₂ x)
      rw [show β₂ y₃ = β₂ y₁ from hy₃]
      exact he₁
    have e₃ := hC.injOn h₃ (show (π₂ ∘ β₂) y₂ = (π₂ ∘ β₂) x from he₂) hy₃e
    rw [← e₃, show β₂ y₃ = β₂ y₁ from hy₃]
  · obtain ⟨u, rfl⟩ := hs₁ f
    obtain ⟨y, hy, hyu⟩ := hC.surjOn
      (show u ∈ {y | (π₁ ∘ β₁) y = (π₁ ∘ β₁) (siteProj J N x)} by
        change π₁ (β₁ u) = π₁ (β₁ (siteProj J N x))
        rw [hbp]
        exact hf)
    exact ⟨β₂ y, hy, by rw [← hbp, hyu]⟩

end Blocks

section Operators

variable {n : ℕ} {J N : ℕ} [NeZero J] [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  {L ℓ₁ : ℕ} (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (Γ : Matrix s s ℂ) {B₁ Bc B₂ Bc₂ : Type*} [DecidableEq B₁] [DecidableEq Bc] [DecidableEq B₂]
  [DecidableEq Bc₂] {β₁ : (Fin (n + 1) → ZMod N) → B₁} {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂}
  {π₁ : B₁ → Bc} {π₂ : B₂ → Bc₂} {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}

/-- **The penalized operator of the cover at the signed pullback data is the `fermionSign`-weighted
image of that of the smaller torus** (QED3.tex 31a47c5 l.12944–12946, "the chamber stencils,
nested block averages and transports commute with pullback", for `F`). WEAKER THAN THE PRINT: the
blocks are aligned torus blocks (unit side `ℓ₁`, coarse side `L ℓ₁`, surjective) and the coarse
phases are pulled back, `ψL₂ ∘ β₂ = ψL₁ ∘ β₁ ∘ p`. At the link field `(z₁ ∘ p) · dσ` and the phases
`(ψ₁ ∘ p) σ`, `σ = fermionSignCircle`, for every penalty coefficient `cf`. -/
theorem isWeightedImage_penalizedOperatorC_signedPullback [NeZero ℓ₁] [Fintype B₁] [Finite Bc]
    [Fintype B₂] [Finite Bc₂] (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂)
    (hs₁ : Surjective β₁) (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ) :
    IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
        ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
      (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) := by
  rw [penalizedOperatorC_signedPullback_eq_conj γ w ρ M Γ z₁ ψ₁ cf]
  simp only [gaugeDiag, diagonal_conjTranspose]
  refine (isWeightedImage_penalizedOperatorC_pullback γ w ρ M Γ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL z₁
    ψ₁ cf).diagonal_mul_mul_diagonal_of_mul_eq (fun t ↦ ?_) fun t ↦ ?_
  · simp only [coe_fermionSignCircle, Pi.one_apply, fermionSign_mul_self]
  · simp only [Pi.star_apply, coe_fermionSignCircle, star_fermionSign, Pi.one_apply, mul_one]

/-- **REDUCTION (premise first: the penalized operator of the cover is invertible, the conjunct
`IsUnit F` of `exists_weakenedFamiliesC_spec` at the cover). The inverse of the penalized operator
of the cover is the `fermionSign`-weighted image of the inverse on the smaller torus** (QED3.tex
31a47c5 l.12946–12948: "`O₂ p^* = p^* O₁` implies `O₂⁻¹ p^* = p^* O₁⁻¹` when both inverses
exist"). WEAKER THAN THE PRINT: as `isWeightedImage_penalizedOperatorC_signedPullback`.
GENERALISATION: only the cover's inverse is assumed; the smaller torus's follows. -/
theorem isWeightedImage_inv_penalizedOperatorC_signedPullback [NeZero ℓ₁] [Fintype B₁]
    [Finite Bc] [Fintype B₂] [Finite Bc₂] (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂)
    (hs₁ : Surjective β₁) (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (hU : IsUnit (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
      ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
        fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
          (fermionSignCircle (J := J) (N := N)) l : ℂ))
      (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
        Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)) :
    IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
        ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)⁻¹
      (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf)⁻¹ := by
  have hπ : Surjective (chamberProj (s := s) (ι := Fin (n + 1)) J N) :=
    fun a ↦ ⟨chamberLift J N a, chamberProj_chamberLift J N a⟩
  exact (isWeightedImage_penalizedOperatorC_signedPullback γ w ρ M Γ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL
    z₁ ψ₁ cf).inv hπ (fun a ↦ fermionSign_ne_zero a.1.1) hU

/-- **REDUCTION (premises first: the cover's penalized operator is invertible, `hU`, and the
values `H(1) = a b F⁻¹ 𝒬♯` at both tori, `h₂`, `h₁` — the conjuncts of
`exists_weakenedFamiliesC_spec` that `weakenedMeanField_one_eq_meanFieldC` also takes). `H_k(1)`
on covers** (QED3.tex 31a47c5 l.12977–12978 at `H_k`; eq:local-coarse-families l.7747): the mean
field of the cover at parameter value one, applied to the pullback `g ∘ bp` of a block field
along the block map, is the `fermionSign`-weighted pullback of the mean field of the smaller torus
applied to `g`. WEAKER THAN THE PRINT: the values at `t = 1` are premises; the data are those of
`isWeightedImage_penalizedOperatorC_signedPullback`. The intertwining of `F⁻¹` is proved, not
assumed. -/
theorem weakenedMeanField_one_mulVec_comp_signedPullback [NeZero L] [NeZero ℓ₁] [Fintype B₁]
    [Finite Bc] [Fintype B₂] [Finite Bc₂] {sc K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂] {κ₁ κ₂ : Type*}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (X₁ : (Fin (n + 1) → ZMod K₁) → Finset κ₁) (X₂ : (Fin (n + 1) → ZMod K₂) → Finset κ₂)
    (a b : ℝ) (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (hU : IsUnit (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
      ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
        fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
          (fermionSignCircle (J := J) (N := N)) l : ℂ))
      (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
        Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) fun _ ↦ ((a * b : ℝ) : ℂ)))
    (h₂ : weakenedMeanField γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b
        ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) 1 =
      ((a * b : ℝ) : ℂ) • ((penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
        ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1))
        fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
            Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1))))
    (h₁ : weakenedMeanField γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X₁ π₁ ψL₁ a b z₁ ψ₁ 1 =
      ((a * b : ℝ) : ℂ) • ((penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁
        fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁))
    {bp : B₂ → B₁} (hbp : ∀ x, β₁ (siteProj J N x) = bp (β₂ x)) (g : B₁ × s → ℂ) :
    weakenedMeanField γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b
        ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) 1 *ᵥ
        (fun e ↦ g (bp e.1, e.2)) =
      fun x ↦ fermionSign J N x.1.1 *
        (weakenedMeanField γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X₁ π₁ ψL₁ a b z₁ ψ₁ 1 *ᵥ g)
          (chamberProj J N x) := by
  have hF := isWeightedImage_inv_penalizedOperatorC_signedPullback γ w ρ M Γ hβ₁ hβ₂ hs₁ hs₂
    hπ₁ hπ₂ hψL z₁ ψ₁ (fun _ ↦ ((a * b : ℝ) : ℂ)) hU
  have key := smul_inv_mul_blockLiftUnits_mulVec_comp (s := s)
    (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ (siteProj J N v.1, v.2))
    bp (σ := fun v ↦ Units.mk0 (fermionSign J N v.1) (fermionSign_ne_zero v.1)) hF
    (β₂ := fun v ↦ β₂ v.1) (β₁ := fun v ↦ β₁ v.1) (fun v ↦ hbp v.1)
    (fun v ↦ Units.ext (by
      simp only [Units.val_mul, Units.val_mk0, Units.val_one]
      exact fermionSign_mul_self v.1))
    (φ₂ := fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
      Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) (φ₁ := ψ₁) 1
    (fun v ↦ Units.ext (by
      simp only [Units.val_mul, Circle.toUnits_apply, Units.val_mk0, coe_fermionSignCircle,
        Pi.one_apply, mul_one]
      ring)) ((a * b : ℝ) : ℂ) g
  simp only [Pi.one_apply, Units.val_one, one_mul] at key
  rw [h₂, h₁]
  exact key

/-- **REDUCTION (premises first: `hU` and the values `∑_X M(X) = a b² 𝒬 F⁻¹ 𝒬♯` at both tori,
`h₂`, `h₁` — the conjuncts of `exists_weakenedFamiliesC_spec` that
`smul_sum_weakenedDiracPrimitive_eq_sub_coarseOperatorC` also takes). `∑_X M_k(X)` on covers**
(QED3.tex 31a47c5 l.12982–12984 at the total sum; eq:local-coarse-families l.7752): the total
Dirac primitive of the cover, applied to the pullback `g ∘ bp` of a block field, is the pullback
of the total Dirac primitive of the smaller torus applied to `g`. WEAKER THAN THE PRINT: the
values at `t = 1` are premises; the polymer-by-polymer form is not stated here; the data are those
of `isWeightedImage_penalizedOperatorC_signedPullback`. -/
theorem sum_weakenedDiracPrimitive_mulVec_comp_signedPullback [NeZero L] [NeZero ℓ₁] [Fintype B₁]
    [Finite Bc] [Fintype B₂] [Finite Bc₂] {sc K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂] {κ₁ κ₂ : Type*}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (X₁ : (Fin (n + 1) → ZMod K₁) → Finset κ₁) (X₂ : (Fin (n + 1) → ZMod K₂) → Finset κ₂)
    (a b : ℝ) (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (hU : IsUnit (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
      ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
        fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
          (fermionSignCircle (J := J) (N := N)) l : ℂ))
      (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
        Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) fun _ ↦ ((a * b : ℝ) : ℂ)))
    (h₂ : ∑ Z, weakenedDiracPrimitive γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b
        ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) Z =
      ((a * b ^ 2 : ℝ) : ℂ) • (blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
            Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) *
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
          ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
            fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
              (fermionSignCircle (J := J) (N := N)) l : ℂ))
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
            Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1))
          fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
            Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1))))
    (h₁ : ∑ Z, weakenedDiracPrimitive γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X₁ π₁ ψL₁ a b z₁
        ψ₁ Z =
      ((a * b ^ 2 : ℝ) : ℂ) • (blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ *
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁))
    {bp : B₂ → B₁} (hbp : ∀ x, β₁ (siteProj J N x) = bp (β₂ x)) (g : B₁ × s → ℂ) :
    (∑ Z, weakenedDiracPrimitive γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b
        ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) Z) *ᵥ
        (fun e ↦ g (bp e.1, e.2)) =
      fun e ↦ ((∑ Z, weakenedDiracPrimitive γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X₁ π₁ ψL₁ a b
        z₁ ψ₁ Z) *ᵥ g) (bp e.1, e.2) := by
  have hF := isWeightedImage_inv_penalizedOperatorC_signedPullback γ w ρ M Γ hβ₁ hβ₂ hs₁ hs₂
    hπ₁ hπ₂ hψL z₁ ψ₁ (fun _ ↦ ((a * b : ℝ) : ℂ)) hU
  have key := smul_blockAverageUnits_mul_inv_mul_blockLiftUnits_mulVec_comp (s := s)
    (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ (siteProj J N v.1, v.2))
    bp (σ := fun v ↦ Units.mk0 (fermionSign J N v.1) (fermionSign_ne_zero v.1)) hF
    (β₂ := fun v ↦ β₂ v.1) (β₁ := fun v ↦ β₁ v.1)
    (bijOn_chamberBlock (bijOn_siteProj_of_isTorusBlocks hβ₂ hβ₁)) (fun v ↦ hbp v.1)
    (fun e ↦ by
      obtain ⟨x, hx⟩ := hs₂ e
      exact ⟨(x, 1), hx⟩)
    (fun v ↦ Units.ext (by
      simp only [Units.val_mul, Units.val_mk0, Units.val_one]
      exact fermionSign_mul_self v.1))
    (φ₂ := fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
      Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) (φ₁ := ψ₁) 1
    (fun v ↦ Units.ext (by
      simp only [Units.val_mul, Circle.toUnits_apply, Units.val_mk0, coe_fermionSignCircle,
        Pi.one_apply, mul_one]
      ring)) ((a * b ^ 2 : ℝ) : ℂ) g
  simp only [Pi.one_apply, Units.val_one, one_mul] at key
  rw [h₂, h₁]
  exact key

/-- **REDUCTION (premises first: `hU`, the values `∑_X M(X) = a b² 𝒬 F⁻¹ 𝒬♯` at both tori, the
invertibility of the coarse operator `b + c P_L - ∑_X M(X)` of the cover, `hK`, and the values
`Γ(1) = (b + c P_L - ∑_X M(X))⁻¹` at both tori, `hG₂`, `hG₁` — the conjuncts of
`exists_weakenedFamiliesC_spec` that `weakenedCovariance_one_eq_inv` also takes). `Γ_k(1)` on
covers** (QED3.tex 31a47c5 l.12977–12978 at `Γ_k`; eq:local-coarse-families l.7749): the coarse
covariance of the cover at parameter value one commutes with the pullback of block fields along
the block map. WEAKER THAN THE PRINT: the values at `t = 1` are premises; the data are those of
`isWeightedImage_penalizedOperatorC_signedPullback`. The intertwining of `F⁻¹`, of the coarse
mean `P_L` and of the inverse of the coarse operator are proved, not assumed. -/
theorem weakenedCovariance_one_mulVec_comp_signedPullback [NeZero L] [NeZero ℓ₁] [Fintype B₁]
    [Finite Bc] [Fintype B₂] [Finite Bc₂] {sc K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂] {κ₁ κ₂ : Type*}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (X₁ : (Fin (n + 1) → ZMod K₁) → Finset κ₁) (X₂ : (Fin (n + 1) → ZMod K₂) → Finset κ₂)
    (a b c : ℝ) (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (hU : IsUnit (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
      ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
        fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
          (fermionSignCircle (J := J) (N := N)) l : ℂ))
      (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
        Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) fun _ ↦ ((a * b : ℝ) : ℂ)))
    (h₂ : ∑ Z, weakenedDiracPrimitive γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b
        ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) Z =
      ((a * b ^ 2 : ℝ) : ℂ) • (blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
            Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) *
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
          ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
            fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
              (fermionSignCircle (J := J) (N := N)) l : ℂ))
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
            Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1))
          fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
            Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1))))
    (h₁ : ∑ Z, weakenedDiracPrimitive γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X₁ π₁ ψL₁ a b z₁
        ψ₁ Z =
      ((a * b ^ 2 : ℝ) : ℂ) • (blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ *
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁))
    (hK : IsUnit ((b : ℂ) • 1 + (c : ℂ) • blockMeanUnits (s := s) π₂ ψL₂ -
      ∑ Z, weakenedDiracPrimitive γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b
        ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) Z))
    (hG₂ : weakenedCovariance γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b c
        ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) 1 =
      ((b : ℂ) • 1 + (c : ℂ) • blockMeanUnits (s := s) π₂ ψL₂ -
        ∑ Z, weakenedDiracPrimitive γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b
          ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
            fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
              (fermionSignCircle (J := J) (N := N)) l : ℂ))
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
            Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) Z)⁻¹)
    (hG₁ : weakenedCovariance γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X₁ π₁ ψL₁ a b c z₁ ψ₁ 1 =
      ((b : ℂ) • 1 + (c : ℂ) • blockMeanUnits (s := s) π₁ ψL₁ -
        ∑ Z, weakenedDiracPrimitive γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X₁ π₁ ψL₁ a b z₁ ψ₁
          Z)⁻¹)
    {bp : B₂ → B₁} (hbp : ∀ x, β₁ (siteProj J N x) = bp (β₂ x)) (g : B₁ × s → ℂ) :
    weakenedCovariance γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b c
        ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) 1 *ᵥ
        (fun e ↦ g (bp e.1, e.2)) =
      fun e ↦ (weakenedCovariance γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X₁ π₁ ψL₁ a b c z₁ ψ₁
        1 *ᵥ g) (bp e.1, e.2) := by
  have hM := sum_weakenedDiracPrimitive_mulVec_comp_signedPullback γ w ρ M Γ X₁ X₂ a b hβ₁ hβ₂
    hs₁ hs₂ hπ₁ hπ₂ hψL z₁ ψ₁ hU h₂ h₁ hbp
  have hMi : IsWeightedImage (fun e : B₂ × s ↦ (bp e.1, e.2)) 1
      (∑ Z, weakenedDiracPrimitive γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b
        ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) Z)
      (∑ Z, weakenedDiracPrimitive γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X₁ π₁ ψL₁ a b z₁ ψ₁
        Z) :=
    IsWeightedImage.of_mulVec fun ψ ↦ by simpa only [Pi.one_apply, one_mul] using hM ψ
  have hψL' : ψL₂ = fun e ↦ ψL₁ (bp e) := funext fun e ↦ by
    obtain ⟨x, rfl⟩ := hs₂ e
    rw [hψL, hbp]
  have hP : IsWeightedImage (fun e : B₂ × s ↦ (bp e.1, e.2)) 1
      (blockMeanUnits (s := s) π₂ ψL₂) (blockMeanUnits (s := s) π₁ ψL₁) := by
    rw [hψL']
    exact isWeightedImage_blockMeanUnits_comp (s := s) bp
      (bijOn_blockMap_of_isTorusBlocks hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hbp) ψL₁
  have hKi := ((IsWeightedImage.one (π := fun e : B₂ × s ↦ (bp e.1, e.2)) (w := 1)).smul
    (b : ℂ)).add (hP.smul (c : ℂ)) |>.sub hMi
  have hπ : Surjective (fun e : B₂ × s ↦ (bp e.1, e.2)) := fun f ↦ by
    obtain ⟨e, he⟩ := surjective_blockMap hs₁ hbp f.1
    exact ⟨(e, f.2), Prod.ext he rfl⟩
  have hI := (hKi.inv hπ (fun _ ↦ one_ne_zero) hK).mulVec g
  simp only [one_mul] at hI
  rw [hG₂, hG₁]
  exact hI

end Operators

section Witness

variable {n : ℕ} {s : Type*} [DecidableEq s]

/-- **Witness of the hypotheses of this file at a cover of degree three** (QED3.tex 31a47c5
l.12926: odd `J_c`): at `J = 3`, `N = 24`, unit blocks of side `2` and coarse blocks of side `6`
(`torusCoarse`) of `(ℤ/24)^{n+1}` and of its three-sheeted cover `(ℤ/72)^{n+1}`, with the block
map `bp` the reduction `(ℤ/36)^{n+1} → (ℤ/12)^{n+1}` and the coarse phases of the cover read
through it: (i) `β₁ ∘ p = bp ∘ β₂`; (ii) `bp` maps the unit blocks of every coarse block
bijectively; (iii) the penalized operator of the cover at the signed pullback data is the
`fermionSign`-weighted image of that of `(ℤ/24)^{n+1}`, for every link field, fine and coarse
phases and penalty coefficients; (iv) the weight takes the value `-1`, so (iii) is not a plain
pullback identity. It does NOT show: the invertibility of either operator, the values at `t = 1`
that the reductions of this file take as premises, any entry of `H`, `Γ` or `M`. -/
theorem coarseFamilies_signedPullback_witness [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ)
    (z₁ : CubicalCell (Fin (n + 1) → ZMod 24) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod 24) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (ψL₁ : (Fin (n + 1) → ZMod 12) → ℂˣ) (cf : Bool × Bool → ℂ) :
    (∀ x : Fin (n + 1) → ZMod (3 * 24),
      (EuclideanSpace.torusCoarse 2 12 : (Fin (n + 1) → ZMod 24) → Fin (n + 1) → ZMod 12)
          (siteProj 3 24 x) =
        fun ν ↦ (((EuclideanSpace.torusCoarse 2 36 :
          (Fin (n + 1) → ZMod (3 * 24)) → Fin (n + 1) → ZMod 36) x ν).val : ZMod 12)) ∧
    (∀ e : Fin (n + 1) → ZMod 36,
      Set.BijOn (fun e' : Fin (n + 1) → ZMod 36 ↦ fun ν ↦ ((e' ν).val : ZMod 12))
        {e' | (EuclideanSpace.torusCoarse 3 12 :
            (Fin (n + 1) → ZMod 36) → Fin (n + 1) → ZMod 12) e' =
          EuclideanSpace.torusCoarse 3 12 e}
        {f | (EuclideanSpace.torusCoarse 3 4 :
            (Fin (n + 1) → ZMod 12) → Fin (n + 1) → ZMod 4) f =
          EuclideanSpace.torusCoarse 3 4 fun ν ↦ ((e ν).val : ZMod 12)}) ∧
    IsWeightedImage (chamberProj 3 24) (fun a ↦ fermionSign 3 24 a.1.1)
      (penalizedOperatorC γ w ρ (ZMod.torusCast (3 * 24))
        (EuclideanSpace.torusCoarse 2 36 : (Fin (n + 1) → ZMod (3 * 24)) → Fin (n + 1) → ZMod 36)
        M Γ
        (EuclideanSpace.torusCoarse 3 12 : (Fin (n + 1) → ZMod 36) → Fin (n + 1) → ZMod 12)
        (fun e ↦ ψL₁ fun ν ↦ ((e ν).val : ZMod 12))
        ((fun l ↦ z₁ (linkEquiv (siteProj 3 24 (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (3 * 24))
            (fermionSignCircle (J := 3) (N := 24)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj 3 24 v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := 3) (N := 24) v.1)) cf)
      (penalizedOperatorC γ w ρ (ZMod.torusCast 24)
        (EuclideanSpace.torusCoarse 2 12 : (Fin (n + 1) → ZMod 24) → Fin (n + 1) → ZMod 12)
        M Γ
        (EuclideanSpace.torusCoarse 3 4 : (Fin (n + 1) → ZMod 12) → Fin (n + 1) → ZMod 4)
        ψL₁ z₁ ψ₁ cf) ∧
    ∃ x : Fin (n + 1) → ZMod (3 * 24), fermionSign 3 24 x = -1 := by
  have hbp : ∀ x : Fin (n + 1) → ZMod (3 * 24),
      (EuclideanSpace.torusCoarse 2 12 : (Fin (n + 1) → ZMod 24) → Fin (n + 1) → ZMod 12)
          (siteProj 3 24 x) =
        fun ν ↦ (((EuclideanSpace.torusCoarse 2 36 :
          (Fin (n + 1) → ZMod (3 * 24)) → Fin (n + 1) → ZMod 36) x ν).val : ZMod 12) :=
    fun x ↦ funext fun ν ↦ by
      simp only [EuclideanSpace.torusCoarse, ZMod.val_natCast, val_siteProj]
      rw [ZMod.natCast_eq_natCast_iff']
      omega
  refine ⟨hbp, fun e ↦ bijOn_blockMap_of_isTorusBlocks (J := 3) (N := 24) (L := 3) (ℓ₁ := 2)
    (β₁ := EuclideanSpace.torusCoarse 2 12) (β₂ := EuclideanSpace.torusCoarse 2 36)
    (π₁ := EuclideanSpace.torusCoarse 3 4) (π₂ := EuclideanSpace.torusCoarse 3 12)
    (isTorusBlocks_torusCoarse 2 12) (isTorusBlocks_torusCoarse 2 36)
    (surjective_torusCoarse 2 12) (surjective_torusCoarse 2 36)
    (isTorusBlocks_torusCoarse_torusCoarse 2 3 4) (isTorusBlocks_torusCoarse_torusCoarse 2 3 12)
    (bp := fun e' ν ↦ ((e' ν).val : ZMod 12)) hbp e,
    isWeightedImage_penalizedOperatorC_signedPullback (J := 3) (N := 24) (L := 3)
    (ℓ₁ := 2) γ w ρ M Γ (β₁ := EuclideanSpace.torusCoarse 2 12)
    (β₂ := EuclideanSpace.torusCoarse 2 36) (π₁ := EuclideanSpace.torusCoarse 3 4)
    (π₂ := EuclideanSpace.torusCoarse 3 12) (ψL₂ := fun e ↦ ψL₁ fun ν ↦ ((e ν).val : ZMod 12))
    (isTorusBlocks_torusCoarse 2 12) (isTorusBlocks_torusCoarse 2 36)
    (surjective_torusCoarse 2 12) (surjective_torusCoarse 2 36)
    (isTorusBlocks_torusCoarse_torusCoarse 2 3 4) (isTorusBlocks_torusCoarse_torusCoarse 2 3 12)
    (fun x ↦ congrArg ψL₁ (hbp x).symm) z₁ ψ₁ cf, Pi.single 0 24, ?_⟩
  have h24 : (24 : ZMod (3 * 24)).val = 24 := ZMod.val_ofNat_of_lt (by norm_num)
  rw [fermionSign, Finset.sum_eq_single (0 : Fin (n + 1))
      (fun μ _ hμ ↦ by rw [Pi.single_eq_of_ne hμ, ZMod.val_zero, Nat.zero_div])
      (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, h24]
  norm_num

end Witness

end AbelianGauge.OddCover
