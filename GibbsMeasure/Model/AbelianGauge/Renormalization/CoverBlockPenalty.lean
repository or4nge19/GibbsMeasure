/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPolymerFamilies

/-!
# The block maps and the coarse penalty inverse under a cover

QED3.tex 31a47c5 l.12944–12946 ("the chamber stencils, nested block averages and transports
commute with pullback") for the maps between the chamber sites and the unit blocks from which the
weakened coarse families of eq:local-coarse-families (l.7747–7755) are built. Along a projection
`pr` of sites with weight `σ` (`σ² = 1`), a block map `bp` with `β₁ ∘ pr = bp ∘ β₂` and phases
`φ₂ = σ · (φ₁ ∘ pr) · (c ∘ β₂)`, the block lift `𝒬♯` takes `c`-weighted pullbacks of block fields
along `bp` to `σ`-weighted pullbacks, and the block average `𝒬` takes them back
(`blockLiftUnits_mulVec_comp`, `blockAverageUnits_mulVec_comp` in `CoverBlockAverage`: the two
rectangular weighted images, in operator form). This file adds the three shapes from which the
families are built, for a kernel `S` that is any `σ`-weighted image (not only an inverse):

* `smul_mul_blockLiftUnits_mulVec_comp`: `c' S 𝒬♯`, the shape of `H_k(s)`, in operator form;
* `isWeightedImage_smul_blockAverageUnits_mul_mul_blockLiftUnits`: `c' 𝒬 S 𝒬♯`, the shape of
  `M_k(X)` and of the middle factor of `Γ_k(s)`, is the image of weight one along `bp`;
* `isWeightedImage_coarsePenaltyInverse_comp`: the coarse penalty inverse `𝓑_{k,y}` of the
  coarse mean at plainly pulled back coarse phases is the image of weight one along `bp`, when
  `bp` maps the unit blocks of every coarse block bijectively onto those of a coarse block.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Kronecker

namespace AffineSignedPerm

section Maps

variable {V' V s : Type*} [Fintype V'] [Fintype V] [DecidableEq s] [Fintype s]

/-- **`c' S 𝒬♯` on covers** (QED3.tex 31a47c5 l.12944–12946 for the reverse block average; the
shape `H_k(s) = b_k S_∞(s) 𝒬♯` of eq:local-coarse-families l.7747): if `S₂` is the `σ`-weighted
image of `S₁`, `β₁ ∘ pr = bp ∘ β₂`, `σ² = 1` and `φ₂ = σ · (φ₁ ∘ pr) · (c ∘ β₂)`, then
`c' S₂ 𝒬♯₂ (c · bp^* g) = σ · pr^* (c' S₁ 𝒬♯₁ g)`. The form at an inverse `S = F⁻¹` is
`smul_inv_mul_blockLiftUnits_mulVec_comp`. -/
theorem smul_mul_blockLiftUnits_mulVec_comp {B₂ B₁ : Type*} [DecidableEq B₂] [DecidableEq B₁]
    [Fintype B₂] [Fintype B₁] [DecidableEq V] (pr : V' → V) (bp : B₂ → B₁) {σ : V' → ℂˣ}
    {S₂ : Matrix (V' × s) (V' × s) ℂ} {S₁ : Matrix (V × s) (V × s) ℂ}
    (hS : IsWeightedImage (fun a : V' × s ↦ (pr a.1, a.2)) (fun a ↦ (σ a.1 : ℂ)) S₂ S₁)
    {β₂ : V' → B₂} {β₁ : V → B₁} (hβ : ∀ v, β₁ (pr v) = bp (β₂ v)) (hσ : ∀ v, σ v * σ v = 1)
    {φ₂ : V' → ℂˣ} {φ₁ : V → ℂˣ} (c : B₂ → ℂˣ) (hφ : ∀ v, φ₂ v = σ v * φ₁ (pr v) * c (β₂ v))
    (c' : ℂ) (g : B₁ × s → ℂ) :
    (c' • (S₂ * blockLiftUnits β₂ φ₂)) *ᵥ (fun e ↦ (c e.1 : ℂ) * g (bp e.1, e.2)) =
      fun a ↦ (σ a.1 : ℂ) * ((c' • (S₁ * blockLiftUnits β₁ φ₁)) *ᵥ g) (pr a.1, a.2) := by
  have hL := blockLiftUnits_mulVec_comp (s := s) pr bp hβ hσ c hφ g
  have hI := hS.mulVec (blockLiftUnits β₁ φ₁ *ᵥ g)
  funext a
  simp only [smul_mulVec, ← mulVec_mulVec, hL, Pi.smul_apply, smul_eq_mul]
  simp only [hI]
  ring

/-- **`c' 𝒬 S 𝒬♯` is the image of weight one along the block map** (QED3.tex 31a47c5
l.12944–12946 for the two rectangular block maps; the shape `M_k(X) = b_k² 𝒬 S_∞^{sy}(X) 𝒬♯` and
the middle factor of `Γ_k(s)` of eq:local-coarse-families l.7749–7755): if `S₂` is the
`σ`-weighted image of `S₁`, `pr` maps every block of `β₂` bijectively onto a block of `β₁`,
`β₁ ∘ pr = bp ∘ β₂`, every block of `β₂` is inhabited, `σ² = 1` and `φ₂ = σ · (φ₁ ∘ pr)`, then
`c' 𝒬₂ S₂ 𝒬♯₂` is the image of weight one of `c' 𝒬₁ S₁ 𝒬♯₁` along `(e, α) ↦ (bp e, α)`
(`smul_blockAverageUnits_mul_mul_blockLiftUnits_mulVec_comp` at the block character one). -/
theorem isWeightedImage_smul_blockAverageUnits_mul_mul_blockLiftUnits {B₂ B₁ : Type*}
    [DecidableEq B₂] [DecidableEq B₁] [Fintype B₂] [Fintype B₁] [DecidableEq V]
    (pr : V' → V) (bp : B₂ → B₁) {σ : V' → ℂˣ}
    {S₂ : Matrix (V' × s) (V' × s) ℂ} {S₁ : Matrix (V × s) (V × s) ℂ}
    (hS : IsWeightedImage (fun a : V' × s ↦ (pr a.1, a.2)) (fun a ↦ (σ a.1 : ℂ)) S₂ S₁)
    {β₂ : V' → B₂} {β₁ : V → B₁}
    (hbij : ∀ a, Set.BijOn pr {x | β₂ x = β₂ a} {y | β₁ y = β₁ (pr a)})
    (hβ : ∀ v, β₁ (pr v) = bp (β₂ v)) (hs₂ : Function.Surjective β₂) (hσ : ∀ v, σ v * σ v = 1)
    {φ₂ : V' → ℂˣ} {φ₁ : V → ℂˣ} (hφ : ∀ v, φ₂ v = σ v * φ₁ (pr v)) (c' : ℂ) :
    IsWeightedImage (fun e : B₂ × s ↦ (bp e.1, e.2)) 1
      (c' • (blockAverageUnits β₂ φ₂ * S₂ * blockLiftUnits β₂ φ₂))
      (c' • (blockAverageUnits β₁ φ₁ * S₁ * blockLiftUnits β₁ φ₁)) :=
  IsWeightedImage.of_mulVec fun g ↦ by
    simpa only [Pi.one_apply, Units.val_one, one_mul] using
      smul_blockAverageUnits_mul_mul_blockLiftUnits_mulVec_comp (s := s) (φ₂ := φ₂) (φ₁ := φ₁)
        pr bp hS hbij hβ hs₂ hσ 1 (fun v ↦ by rw [hφ, Pi.one_apply, mul_one]) c' g

end Maps

section Penalty

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The coarse penalty inverse is the image of weight one along the block map** (QED3.tex
31a47c5 l.12944–12946 for the penalty pieces; `𝓑_{k,0}` of eq:local-coarse-families l.7749–7751,
FBM1's `𝓑_{k,y} = (b + i γ₅ y)⁻¹ (1 - P_L) + (b + b_L + i γ₅ y)⁻¹ P_L`): if `bp` maps the unit
blocks of every coarse block of `π₂` bijectively onto the unit blocks of a coarse block of `π₁`,
the inverse `𝓑(1 ⊗ Γ, P_L(ψ_L ∘ bp))` on the blocks `B₂` is the image of weight one of
`𝓑(1 ⊗ Γ, P_L(ψ_L))` on `B₁` along `(e, α) ↦ (bp e, α)`, for every spin matrix `Γ` and all
coefficients `b`, `c`, `y` (its pieces `E_σ (1 - P_L)`, `E_σ P_L` are images,
`Matrix.IsWeightedImage.penaltyPiece`). -/
theorem isWeightedImage_coarsePenaltyInverse_comp {B₂ B₁ C₂ C₁ : Type*} [Fintype B₂]
    [Fintype B₁] [DecidableEq B₂] [DecidableEq B₁] [DecidableEq C₂] [DecidableEq C₁]
    (bp : B₂ → B₁) {π₂ : B₂ → C₂} {π₁ : B₁ → C₁}
    (hbij : ∀ e, Set.BijOn bp {x | π₂ x = π₂ e} {y | π₁ y = π₁ (bp e)}) (ψL : B₁ → ℂˣ)
    (Γ : Matrix s s ℂ) (b c y : ℝ) :
    IsWeightedImage (fun e : B₂ × s ↦ (bp e.1, e.2)) 1
      (coarsePenaltyInverse ((1 : Matrix B₂ B₂ ℂ) ⊗ₖ Γ)
        (blockMeanUnits (s := s) π₂ fun e ↦ ψL (bp e)) b c y)
      (coarsePenaltyInverse ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ)
        (blockMeanUnits (s := s) π₁ ψL) b c y) := by
  have hS : IsWeightedImage (fun e : B₂ × s ↦ (bp e.1, e.2)) 1
      ((1 : Matrix B₂ B₂ ℂ) ⊗ₖ Γ) ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) := fun e j ↦ by
    simpa only [Pi.one_apply] using
      isWeightedImage_one_kronecker (s := s) bp (fun _ ↦ (1 : ℂ)) Γ e j
  have hP := isWeightedImage_blockMeanUnits_comp (s := s) bp hbij ψL
  unfold coarsePenaltyInverse
  exact IsWeightedImage.sum univ fun x _ ↦
    (hS.penaltyPiece IsWeightedImage.one hP x).smul _

end Penalty

end AffineSignedPerm
