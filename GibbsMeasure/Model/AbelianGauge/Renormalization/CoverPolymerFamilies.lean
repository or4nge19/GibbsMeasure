/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverCoarseFamilies

/-!
# The local Dirac primitives polymer by polymer on odd covers

QED3.tex 31a47c5 sets the polymer families of the projected system on an odd cover `p` by
`M̃(X) = ∑_{p X' = X} M₂(X')` (l.12965–12972, for `M_k(X, A)`, `k ≥ 1`) and states that the
polymer sum identities give the exact polymer operators (l.12982–12984). For the local Dirac
primitives `M(X) = a b² 𝒬 S_∞^{sy}(X) 𝒬♯` of eq:local-coarse-families (l.7752,
`weakenedDiracPrimitive`) this file proves the polymer-by-polymer form at the carrier objects,
at the signed pullback data of the cover:

* `smul_blockAverageUnits_mul_mul_blockLiftUnits_mulVec_comp`: `a b² 𝒬 S 𝒬♯` on covers for any
  kernel `S` that is a `σ`-weighted image (generic matrices);
* `sum_image_weakenedDiracPrimitive_mulVec_comp_signedPullback`: `M̃(X)` applied to the pullback
  of a block field along the block map is the pullback of `M₁(X)` applied to it.

The second is a REDUCTION on the polymer level of the symmetrized walk expansion: the sum over
the supports `Z` of the cover with `q '' Z = X` of the symmetrized polymer kernels is the
`fermionSign`-weighted image of the kernel of the smaller torus at `X`, which is the conclusion of
`isWeightedImage_sum_perturbedPolymerKernelSym_penalizedOperatorC` (under its four walk
summabilities and its deeper window).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell AffineSignedPerm

namespace AffineSignedPerm

variable {V' V s : Type*} [Fintype V'] [Fintype V] [DecidableEq s] [Fintype s]

/-- **REDUCTION (premise first: `S₂` is the `σ`-weighted image of `S₁`). `a b² 𝒬 S 𝒬♯` on
covers** (QED3.tex 31a47c5 l.12944–12946 for the two rectangular block maps, l.12982–12984 for the
polymer kernels): under the hypotheses of `blockAverageUnits_mulVec_comp`,
`a b² 𝒬₂ S₂ 𝒬♯₂ (c · bp^* g) = c · bp^* (a b² 𝒬₁ S₁ 𝒬♯₁ g)`. WEAKER THAN THE PRINT: the weighted
image of the kernel is a premise. -/
theorem smul_blockAverageUnits_mul_mul_blockLiftUnits_mulVec_comp {B₂ B₁ : Type*}
    [DecidableEq B₂] [DecidableEq B₁] [Fintype B₂] [Fintype B₁] [DecidableEq V]
    (pr : V' → V) (bp : B₂ → B₁) {σ : V' → ℂˣ}
    {S₂ : Matrix (V' × s) (V' × s) ℂ} {S₁ : Matrix (V × s) (V × s) ℂ}
    (hS : IsWeightedImage (fun a : V' × s ↦ (pr a.1, a.2)) (fun a ↦ (σ a.1 : ℂ)) S₂ S₁)
    {β₂ : V' → B₂} {β₁ : V → B₁}
    (hbij : ∀ a, Set.BijOn pr {x | β₂ x = β₂ a} {y | β₁ y = β₁ (pr a)})
    (hβ : ∀ v, β₁ (pr v) = bp (β₂ v)) (hs₂ : Function.Surjective β₂) (hσ : ∀ v, σ v * σ v = 1)
    {φ₂ : V' → ℂˣ} {φ₁ : V → ℂˣ} (c : B₂ → ℂˣ) (hφ : ∀ v, φ₂ v = σ v * φ₁ (pr v) * c (β₂ v))
    (ab2 : ℂ) (g : B₁ × s → ℂ) :
    (ab2 • (blockAverageUnits β₂ φ₂ * S₂ * blockLiftUnits β₂ φ₂)) *ᵥ
        (fun e ↦ (c e.1 : ℂ) * g (bp e.1, e.2)) =
      fun e ↦ (c e.1 : ℂ) *
        ((ab2 • (blockAverageUnits β₁ φ₁ * S₁ * blockLiftUnits β₁ φ₁)) *ᵥ g) (bp e.1, e.2) := by
  classical
  have hL := blockLiftUnits_mulVec_comp (s := s) pr bp hβ hσ c hφ g
  have hI := hS.mulVec (blockLiftUnits β₁ φ₁ *ᵥ g)
  have hA := blockAverageUnits_mulVec_comp (s := s) pr bp hbij hβ hs₂ hσ c hφ
    (S₁ *ᵥ (blockLiftUnits β₁ φ₁ *ᵥ g))
  funext e
  simp only [smul_mulVec, ← mulVec_mulVec, hL, Pi.smul_apply, smul_eq_mul]
  simp only [hI, hA]
  ring

end AffineSignedPerm

namespace AbelianGauge.OddCover

variable {n : ℕ} {J N : ℕ} [NeZero J] [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  {L ℓ₁ : ℕ} (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (Γ : Matrix s s ℂ) {B₁ Bc B₂ Bc₂ : Type*} [DecidableEq B₁] [DecidableEq Bc] [DecidableEq B₂]
  [DecidableEq Bc₂] {β₁ : (Fin (n + 1) → ZMod N) → B₁} {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂}
  {π₁ : B₁ → Bc} {π₂ : B₂ → Bc₂} {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}

/-- **REDUCTION (premise first: the polymer level of the symmetrized walk expansion of the cover
is the `fermionSign`-weighted image of that of the smaller torus at `X`, `hS` — the conclusion of
`isWeightedImage_sum_perturbedPolymerKernelSym_penalizedOperatorC`). `M̃_k(X)` on covers**
(QED3.tex 31a47c5 l.12965–12972, `M̃(X, A) = ∑_{p X' = X} M₂(X', p^* A)`, and l.12982–12984,
"the polymer sum identities give the exact polymer operators"; eq:local-coarse-families l.7752):
the sum of the local Dirac primitives of the cover over the supports `Z` with `q '' Z = X`, applied
to the pullback `g ∘ bp` of a block field along the block map, is the pullback of the local Dirac
primitive of the smaller torus at `X` applied to `g`, at the signed pullback data and aligned
torus blocks. WEAKER THAN THE PRINT: the polymer image `hS` is a premise; the support map `q`
is any map of the supports (the print's `p` on polymers). -/
theorem sum_image_weakenedDiracPrimitive_mulVec_comp_signedPullback [NeZero L] [NeZero ℓ₁]
    [Fintype B₁] [Fintype B₂] {sc K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂] {κ₁ κ₂ : Type*}
    [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (X₁ : (Fin (n + 1) → ZMod K₁) → Finset κ₁) (X₂ : (Fin (n + 1) → ZMod K₂) → Finset κ₂)
    (q : κ₂ → κ₁) (X : Finset κ₁) (a b : ℝ) (hβ₁ : IsTorusBlocks ℓ₁ β₁)
    (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₂ : Surjective β₂)
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (hS : IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ Z ∈ univ.filter (fun Z : Finset κ₂ ↦ Z.image q = X),
        perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂
            ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1,
                (linkEquiv.symm l).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
            (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1))
            fun _ ↦ ((a * b : ℝ) : ℂ))
          (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
            ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1,
                (linkEquiv.symm l).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
            (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1))
            fun _ ↦ ((a * b : ℝ) : ℂ)) X₂ Z)
      (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ)) X₁ X))
    {bp : B₂ → B₁} (hbp : ∀ x, β₁ (siteProj J N x) = bp (β₂ x)) (g : B₁ × s → ℂ) :
    (∑ Z ∈ univ.filter (fun Z : Finset κ₂ ↦ Z.image q = X),
        weakenedDiracPrimitive γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b
          ((fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1, (linkEquiv.symm l).2))) *
            fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
              (fermionSignCircle (J := J) (N := N)) l : ℂ))
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
            Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) Z) *ᵥ
        (fun e ↦ g (bp e.1, e.2)) =
      fun e ↦ (weakenedDiracPrimitive γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X₁ π₁ ψL₁ a b z₁ ψ₁
        X *ᵥ g) (bp e.1, e.2) := by
  have key := smul_blockAverageUnits_mul_mul_blockLiftUnits_mulVec_comp (s := s)
    (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ (siteProj J N v.1, v.2))
    bp (σ := fun v ↦ Units.mk0 (fermionSign J N v.1) (fermionSign_ne_zero v.1)) hS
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
  simp only [weakenedDiracPrimitive, ← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
  exact key

end AbelianGauge.OddCover
