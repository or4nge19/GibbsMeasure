/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPhasePullback

/-!
# The fermion half of the projected system at the chain's data of the two tori

ROUTE NOTE: theorem F (the fermion expansion on the odd cover is the `σ`-weighted image of the
expansion on the smaller torus) is NOT in the print; it is the lane's route to the fermion half of
prop:rgcov-projected-system (QED3.tex 31a47c5 l.12974–13054).
`exists_projectedSystem_fermion_penalizedOperatorC_of_base` states the fermion half with the
cover's data the signed pullback `(z₁ ∘ p) dσ`, `(ψ₁ ∘ p) σ` of ARBITRARY data of the smaller torus.
This file states it at the chain's data of the two tori (l.12925–12952): the base link field and
phases of `𝒜 + A_χ` and the cover's link field and phases of `𝒜 ∘ p + A_χ`.

* `OddCover.exists_projectedSystem_fermion_chain`.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix AffineSignedPerm
open scoped Kronecker NNReal

universe u v

namespace AbelianGauge.OddCover

section Chain

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (2 + 1) → Matrix s s ℂ) (w : Fin (2 + 2) → ℝ) (ρ : ℝ)

/-- **The fermion half of prop:rgcov-projected-system on theorem F at the chain's data of the two
tori** (ROUTE NOTE: theorem F is not in the print; ALTERNATIVE PROOF of the fermion half of
prop:rgcov-projected-system, QED3.tex 31a47c5 l.12974–13054, NARROWER than the print). NARROWER
(said first): every narrowing of `exists_projectedSystem_fermion_penalizedOperatorC_of_base` (only
`S'`, `S'_L`, `S'^{sy}` of one positive level; the constants of the polymer specification, not
`(α₀, γ_w, κ_w; C_w)`; the lane's smallness conditions, not the print's polydisc and connection
domains as sets; one universe for the block types); dimension three; the connection `𝒜` of the
smaller torus is ARBITRARY and the connection of the top torus is DEFINED as its pullback `𝒜 ∘ p`
(the print's `Õ(s, A) = O₂(p*s, p*A)`, l.12952): that the chain's photon field of the top torus is
this pullback (eq:photon-minimizer-cover-consistency, l.6356–6358) is NOT stated; the phases are
the nested phases of a depth `kph` with `L^kph ∣ N` (the identification with the unit blocks
`ℓ₁ = L^k` is not imposed); the coarse phases `ψ_L` stay free. WHAT IS NEW against the base
statement: the cover's operators are at the chain's data of the top torus, the link field
`e^{i q (𝒜 ∘ p + A_χ)}` and the phases `e^{i q τ_k (𝒜 ∘ p + A_χ)}` (`J` odd, antiperiodic
character `e^{i q α_χ{ν}} = -1`, l.12927–12929), against the base data `e^{i q (𝒜 + A_χ)}`,
`e^{i q τ_k (𝒜 + A_χ)}`: the link field of the cover is the signed pullback
(`linkPhaseC_add_chamberSeamField_signedPullback`), its phases are the UNSIGNED pullback
(`chamberSitePhase_pullback_add_chamberSeamField`), and the sign `σ`, constant on the coarse
blocks, cancels from the operators (`penalizedOperatorC_mul_of_block_eq`). The constants are bound
before `J`, `N`, `K` and every datum (uniform in the volume, the cover degree and `𝒜`). -/
theorem exists_projectedSystem_fermion_chain
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {J N K : ℕ} [NeZero J] [NeZero N] [NeZero K] {B₁ B₂ : Type u} {Bc Bc₂ : Type v}
      [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] [Finite Bc] [DecidableEq B₂] [Fintype B₂]
      [DecidableEq Bc₂] [Finite Bc₂] (ℓ₁ : ℕ) [NeZero ℓ₁]
      (β₁ : (Fin (2 + 1) → ZMod N) → B₁) (β₂ : (Fin (2 + 1) → ZMod (J * N)) → B₂)
      (π₁ : B₁ → Bc) (π₂ : B₂ → Bc₂) (ψL₁ : B₁ → ℂˣ) (ψL₂ : B₂ → ℂˣ),
      IsTorusBlocks ℓ₁ β₁ → IsTorusBlocks ℓ₁ β₂ → Surjective β₁ → Surjective β₂ →
      IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁) → IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂) →
      (∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x))) →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ sc : ℕ, sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ₂ κ₁ : Type) [Fintype κ₂] [DecidableEq κ₂] [Fintype κ₁] [DecidableEq κ₁]
        (X₂ : (Fin (2 + 1) → ZMod (J * K)) → Finset κ₂) (X₁ : (Fin (2 + 1) → ZMod K) → Finset κ₁)
        (q : κ₂ → κ₁), (∀ k, X₁ (siteProj J K k) = (X₂ k).image q) →
      ∀ Kc : ℕ, (∀ k, #(X₁ k) ≤ Kc) → (∀ k, #(X₂ k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (M qc : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ), Odd J →
      (∀ ν, Complex.exp (Complex.I * qc * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
      ∀ (𝒜 : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (kph : ℕ), L ^ kph ∣ N →
      ∀ (cf : Bool × Bool → ℂ) (v : ℝ),
      2 * v * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (2 + 3) * r ^ Kc * (CC / sc + v) * (C * ℓ₁) ≤ 1 / 2 →
      ∀ φ₁ : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → Circle,
      blockMean (s := s)
          (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ (π₁ ∘ β₁) v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ (π₁ ∘ β₁) v.1) 1 →
      ∀ (u₁ : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → Circle)
        (φ₁' φL₁ : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → Circle)
        (g₁ : (Fin (2 + 1) → ZMod K) → (Fin (2 + 1) → ZMod N) → Circle)
        (δ₁ : ℝ), 0 ≤ δ₁ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u₁ (linkEquiv (x, μ)) : ℂ) -
          gaugeLinkField (ZMod.torusCast N) (g₁ k) (linkEquiv (x, μ))‖ ≤ δ₁) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g₁ k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ₁) →
      (∀ k, ∃ cL : Bc → Circle, ∀ v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL₁ v : ℂ) -
            (g₁ k v.1 * cL ((π₁ ∘ β₁) v.1) : Circle)‖ ≤ ℓ₁ * δ₁) →
      CV * δ₁ * (C * ℓ₁) ≤ 1 / 2 →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ (linkPhaseC qc
              (𝒜 + chamberSeamField N αχ)) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin
              (2 + 1)) ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1) cf -
            blockedChamberDirac γ w ρ (ZMod.torusCast N) (m + ρ / 2 * ∑ i, w i) u₁
            (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ (π₁ ∘ β₁) v.1) φL₁) c) : ℝ) ≤
        v →
      (∀ k : Fin (2 + 1) → ZMod K, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (2 + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (2 + 1))) × s ↦ torusDist x.1.1 x'.1.1))
          ((chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁
              (linkPhaseC qc (𝒜 + chamberSeamField N αχ)) (fun v : (Fin
              (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ chamberSitePhase L kph qc
              (𝒜 + chamberSeamField N αχ) v.1)
              cf) k -
            chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i)
            (3 * (sc / (L * ℓ₁)) / 2) sc k u₁ Γ φ₁' φL₁ c) : ℝ) ≤ v) →
      (∀ Z₁ : Finset κ₁,
      IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
        (∑ Z ∈ univ.filter (fun Z : Finset κ₂ ↦ Z.image q = Z₁),
          perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂
              (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField
                  (J * N) αχ))
              (fun v : (Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
                  ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField
                  (J * N) αχ))
              (fun v : (Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
                  ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField
                  (J * N) αχ) v.1) cf) X₂ Z)
        (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁
              (linkPhaseC qc (𝒜 + chamberSeamField N αχ)) (fun v : (Fin
              (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ chamberSitePhase L kph qc
              (𝒜 + chamberSeamField N αχ) v.1)
              cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ (linkPhaseC qc
              (𝒜 + chamberSeamField N αχ)) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin
              (2 + 1)) ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1) cf) X₁ Z₁) ∧
      IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
        (∑ Z ∈ univ.filter (fun Z : Finset κ₂ ↦ Z.image q = Z₁),
          perturbedPolymerKernelLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂
              (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField
                  (J * N) αχ))
              (fun v : (Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
                  ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField
                  (J * N) αχ))
              (fun v : (Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
                  ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField
                  (J * N) αχ) v.1) cf) X₂ Z)
        (perturbedPolymerKernelLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁
              (linkPhaseC qc (𝒜 + chamberSeamField N αχ)) (fun v : (Fin
              (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ chamberSitePhase L kph qc
              (𝒜 + chamberSeamField N αχ) v.1)
              cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ (linkPhaseC qc
              (𝒜 + chamberSeamField N αχ)) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin
              (2 + 1)) ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1) cf) X₁ Z₁) ∧
      IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
        (∑ Z ∈ univ.filter (fun Z : Finset κ₂ ↦ Z.image q = Z₁),
          perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂
              (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField
                  (J * N) αχ))
              (fun v : (Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
                  ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField
                  (J * N) αχ))
              (fun v : (Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
                  ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField
                  (J * N) αχ) v.1) cf) X₂ Z)
        (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁
              (linkPhaseC qc (𝒜 + chamberSeamField N αχ)) (fun v : (Fin
              (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ chamberSitePhase L kph qc
              (𝒜 + chamberSeamField N αχ) v.1)
              cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ (linkPhaseC qc
              (𝒜 + chamberSeamField N αχ)) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin
              (2 + 1)) ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1) cf) X₁ Z₁)) ∧
      (∀ Z₁ : Finset κ₁,
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁
                (linkPhaseC qc (𝒜 + chamberSeamField N αχ)) (fun v : (Fin
                (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ chamberSitePhase L kph qc
                (𝒜 + chamberSeamField N αχ) v.1)
              cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ (linkPhaseC qc
                (𝒜 + chamberSeamField N αχ)) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin
                (2 + 1)) ↦ chamberSitePhase L kph qc
                (𝒜 + chamberSeamField N αχ) v.1) cf) X₁ Z₁) : ℝ) ≤
          2 ^ (2 + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z₁ ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (perturbedPolymerKernelLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁
                (linkPhaseC qc (𝒜 + chamberSeamField N αχ)) (fun v : (Fin
                (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ chamberSitePhase L kph qc
                (𝒜 + chamberSeamField N αχ) v.1)
              cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ (linkPhaseC qc
                (𝒜 + chamberSeamField N αχ)) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin
                (2 + 1)) ↦ chamberSitePhase L kph qc
                (𝒜 + chamberSeamField N αχ) v.1) cf) X₁ Z₁) : ℝ) ≤
          2 ^ (2 + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z₁) ∧
      ∑ Z₁ : Finset κ₁, perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁
              (linkPhaseC qc (𝒜 + chamberSeamField N αχ)) (fun v : (Fin
              (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ chamberSitePhase L kph qc
              (𝒜 + chamberSeamField N αχ) v.1)
              cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ (linkPhaseC qc
              (𝒜 + chamberSeamField N αχ)) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin
              (2 + 1)) ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1) cf) X₁ Z₁ =
        Ring.inverse (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ (linkPhaseC qc
            (𝒜 + chamberSeamField N αχ)) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin
            (2 + 1)) ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1) cf) ∧
      ∑ Z₁ : Finset κ₁, perturbedPolymerKernelLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁
              (linkPhaseC qc (𝒜 + chamberSeamField N αχ)) (fun v : (Fin
              (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ chamberSitePhase L kph qc
              (𝒜 + chamberSeamField N αχ) v.1)
              cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ (linkPhaseC qc
              (𝒜 + chamberSeamField N αχ)) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin
              (2 + 1)) ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1) cf) X₁ Z₁ =
        Ring.inverse (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ (linkPhaseC qc
            (𝒜 + chamberSeamField N αχ)) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin
            (2 + 1)) ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1) cf) ∧
      IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
        (Ring.inverse (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField
                  (J * N) αχ))
              (fun v : (Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
                  ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1) cf))
        (Ring.inverse (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ (linkPhaseC qc
            (𝒜 + chamberSeamField N αχ)) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin
            (2 + 1)) ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1) cf)) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, H⟩ :=
    exists_projectedSystem_fermion_penalizedOperatorC_of_base γ w ρ (by norm_num) hγ hγγ hw hρ hw0
      L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {J N K} _ _ _ {B₁ B₂ Bc Bc₂} _ _ _ _ _ _ _ _ ℓ₁ _
    β₁ β₂ π₁ π₂ ψL₁ ψL₂ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc hN
    hdvd hodd hN3 hsc κ₂ κ₁ _ _ _ _ X₂ X₁ q hX Kc hX₁ hX₂ r hr M qc αχ hJ hχ 𝒜 kph hk cf v hvG hrq
    φ₁ hL₁ u₁ φ₁' φL₁ g₁ δ₁ hδ₁ hu₁ hφ₁ hφL₁ hsmall₁ hV₁ hR₁ ↦ ?_⟩
  have H' := H ℓ₁ β₁ β₂ π₁ π₂ ψL₁ ψL₂ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL Γ hΓ hΓΓ c hdisk hfine hcoarse m
    hm0 hm1 sc hN hdvd hodd hN3 hsc κ₂ κ₁ X₂ X₁ q hX Kc hX₁ hX₂ r hr M
    (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
    (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦
      chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1) cf v hvG hrq φ₁ hL₁ u₁ φ₁'
    φL₁ g₁ δ₁ hδ₁ hu₁ hφ₁ hφL₁ hsmall₁ hV₁ hR₁
  have hℓ : 0 < ℓ₁ := NeZero.pos ℓ₁
  have hc : ∀ x x', π₂ (β₂ x) = π₂ (β₂ x') →
      Circle.toUnits (fermionSignCircle (J := J) (N := N) x) =
        Circle.toUnits (fermionSignCircle (J := J) (N := N) x') := fun x x' h ↦
    congrArg Circle.toUnits (fermionSignCircle_eq_of_isTorusBlocks hπ₁.1 hπ₂ h)
  have hz := (linkPhaseC_add_chamberSeamField_signedPullback hJ hχ 𝒜).symm
  have hψ : (fun v : (Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin (2 + 1)) ↦
        chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) (siteProj J N v.1)) =
      fun v ↦ chamberSitePhase L kph qc
        ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1 :=
    funext fun v ↦ (chamberSitePhase_pullback_add_chamberSeamField L kph hk qc αχ 𝒜 v.1).symm
  have hF : ∀ z, penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z
      (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) (siteProj J N v.1) *
        Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf =
      penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z
        (fun v ↦ chamberSitePhase L kph qc
          ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1) cf :=
    fun z ↦ (penalizedOperatorC_mul_of_block_eq γ w ρ _ hℓ hβ₂ hs₂ M Γ π₂ ψL₂ z
      (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) (siteProj J N v.1)) _ hc
      cf).trans (congrArg (fun ψ ↦ penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
        z ψ cf) hψ)
  have hR : ∀ z, chartPenalizedOperatorC (K := J * K) γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc
      Γ π₂ ψL₂ z
      (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) (siteProj J N v.1) *
        Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf =
      chartPenalizedOperatorC (K := J * K) γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z
        (fun v ↦ chamberSitePhase L kph qc
          ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1) cf :=
    fun z ↦ funext fun k : Fin (2 + 1) → ZMod (J * K) ↦
      (chartPenalizedOperatorC_mul_of_block_eq γ w ρ L hβ₂ hs₂ M
      (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z
      (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) (siteProj J N v.1)) _ hc
      cf k).trans (congrArg (fun ψ ↦ chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M
        (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z ψ cf k) hψ)
  simpa only [hz, hF, hR] using H'

end Chain

end AbelianGauge.OddCover
