/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPenalizedPolymerLeft
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPenalizedPolymerSpec

/-!
# The fermion half of the projected system on theorem F

ROUTE NOTE: theorem F (the fermion expansion on the odd cover is the `σ`-weighted image of the
expansion on the smaller torus) is NOT in the print; it is the lane's route to the fermion half of
prop:rgcov-projected-system (QED3.tex 31a47c5 l.12941–13054). The print projects the polymer
families of the cover, `Õ(X) = ∑_{p X' = X} O₂(X')` (l.12965–12972), to the smaller torus by the
signed image kernel (eq:rgcov-signed-image-kernel, l.12966–12970) and proves that the projected
families satisfy the kernel hypotheses of thm:rgnl-current-step with constants independent of the
cover degree and scale, and that at full strength they are the exact smaller-torus operators
(l.12983–12993). On theorem F's route the projected right, left and symmetrized polymer
propagators ARE the propagators of the smaller torus, so they inherit its bounds with the
constants of `exists_perturbedPolymerKernelSym_spec` (chosen before the torus), and they add up to
its inverse operator; the inverse of the cover projects to the inverse of the smaller torus.

* `AffineSignedPerm.summable_walkProd_perturbedParametrix_of_le`,
  `AffineSignedPerm.summable_walkProdLeft_perturbedParametrixLeft_of_le`: the walk series converge
  at majorants below one.
* `OddCover.exists_projectedSystem_fermion_penalizedOperatorC`: the fermion half.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix AffineSignedPerm
open scoped Kronecker NNReal

universe u v

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

/-- **The walk series converge at majorants below one**: if the majorants of the pieces and
defects of `F'` with the auxiliary operators `R` are at most `A` and `q < 1` in the weighted row
norm of weight `e^{(ϑ / ℓ₁) d}`, the walk series of every support converges
(`Matrix.summable_polymerKernel`). -/
theorem summable_walkProd_perturbedParametrix_of_le {N K : ℕ} [NeZero N] [NeZero K] {L ℓ₁ J sc : ℕ}
    [NeZero L] [NeZero ℓ₁]
    {R : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ} {ϑ A q : ℝ} (hϑ : 0 ≤ ϑ)
    (hP : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k, (perturbedParametrixPiece L ℓ₁ J sc R F' k).map (‖·‖)) : ℝ) ≤ A)
    (hT : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k, (perturbedParametrixDefect L ℓ₁ J sc R F' k).map (‖·‖)) : ℝ) ≤ q)
    (hq : q < 1) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (Z : Finset κ') :
    Summable fun ω : (j : ℕ) × (Fin (j + 1) → Fin (n + 1) → ZMod K) ↦
      if X' (ω.2 0) ∪ walkSupport X' ω.2 = Z then
        walkProd (perturbedParametrixPiece L ℓ₁ J sc R F')
          (perturbedParametrixDefect L ℓ₁ J sc R F') ω.2
      else 0 := by
  have hA : 0 ≤ A := (NNReal.coe_nonneg _).trans hP
  have hq0 : 0 ≤ q := (NNReal.coe_nonneg _).trans hT
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hD : weightedRowNorm (expWeight (ϑ / ℓ₁)
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1))
      (∑ k, ((1 : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
          (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) *
          perturbedParametrixPiece L ℓ₁ J sc R F' k).map (‖·‖)) ≤ ⟨A, hA⟩ := by
    simp only [Matrix.one_mul]
    exact NNReal.coe_le_coe.1 hP
  have key := summable_polymerKernel (expWeight_ne_zero _ _)
    (expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1)
    (fun ω : (j : ℕ) × (Fin (j + 1) → Fin (n + 1) → ZMod K) ↦ X' (ω.2 0) ∪ walkSupport X' ω.2) 1
    (perturbedParametrixPiece L ℓ₁ J sc R F') (perturbedParametrixDefect L ℓ₁ J sc R F') hD
    (q := ⟨q, hq0⟩) (NNReal.coe_le_coe.1 hT) (NNReal.coe_lt_coe.1 hq) Z
  simpa only [Matrix.one_mul] using key

/-- **The left walk series converge at majorants below one**: if the majorants of the left pieces
and defects of `F'` with the auxiliary operators `R` are at most `A` and `q < 1` in the weighted row
norm of weight `e^{(ϑ / ℓ₁) d}`, the left walk series of every support converges
(`Matrix.summable_polymerKernelLeft`). -/
theorem summable_walkProdLeft_perturbedParametrixLeft_of_le {N K : ℕ} [NeZero N] [NeZero K]
    {L ℓ₁ J sc : ℕ}
    [NeZero L] [NeZero ℓ₁]
    {R : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ} {ϑ A q : ℝ} (hϑ : 0 ≤ ϑ)
    (hP : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k, (perturbedParametrixPieceLeft L ℓ₁ J sc R F' k).map (‖·‖)) : ℝ) ≤ A)
    (hT : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k, (perturbedParametrixDefectLeft L ℓ₁ J sc R F' k).map (‖·‖)) : ℝ) ≤ q)
    (hq : q < 1) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (Z : Finset κ') :
    Summable fun ω : (j : ℕ) × (Fin (j + 1) → Fin (n + 1) → ZMod K) ↦
      if X' (ω.2 0) ∪ walkSupport X' ω.2 = Z then
        walkProdLeft (perturbedParametrixPieceLeft L ℓ₁ J sc R F')
          (perturbedParametrixDefectLeft L ℓ₁ J sc R F') ω.2
      else 0 := by
  have hA : 0 ≤ A := (NNReal.coe_nonneg _).trans hP
  have hq0 : 0 ≤ q := (NNReal.coe_nonneg _).trans hT
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  exact summable_polymerKernelLeft (expWeight_ne_zero _ _)
    (expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1)
    (fun ω : (j : ℕ) × (Fin (j + 1) → Fin (n + 1) → ZMod K) ↦ X' (ω.2 0) ∪ walkSupport X' ω.2)
    (perturbedParametrixPieceLeft L ℓ₁ J sc R F') (perturbedParametrixDefectLeft L ℓ₁ J sc R F')
    (C := ⟨A, hA⟩) (q := ⟨q, hq0⟩) (NNReal.coe_le_coe.1 hP) (NNReal.coe_le_coe.1 hT)
    (NNReal.coe_lt_coe.1 hq) Z

end AffineSignedPerm

namespace AbelianGauge.OddCover

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **Label RV124-g:** "ROUTE NOTE: theorem F is not in the print; ALTERNATIVE PROOF, NARROWER than
prop:rgcov-projected-system. Gives, for the right, left and symmetrized polymer propagators of one
positive level only: (i) the signed image of the cover's fibre sums IS the smaller torus's kernel;
(ii) the smaller torus's own spec bounds; (iii)–(iv) the sums and the cover's inverse project to
`Ring.inverse F₁` (the print's 'at full strength … exact smaller-torus operators' for these
propagators). Under the spec's smallness ASSUMED on both tori. The cover's data are the signed
pullback of an arbitrary base link field, for every J: that the top torus's chain data (its seam
character, J odd) are that pullback is not stated. Not given: M_k, H_k, Γ_k, the photon half, the
kernel hypotheses other than this norm bound, the constants (α₀, γ_w, κ_w; C_w), level zero and the
sentence on (1+y)⁻¹."

**The fermion half of prop:rgcov-projected-system, on theorem F** (ROUTE NOTE: theorem F is not
in the print; ALTERNATIVE PROOF of the fermion half of prop:rgcov-projected-system, NARROWER than
the print). NARROWER (said first): only the fermion polymer propagators `S'`, `S'_L`, `S'^{sy}` of
one level (not `M_k`, `H_k`, `Γ_k`, the photon half, row derivatives, Hölder and block norms,
component restrictions, holomorphy); the bounds are those of
`exists_perturbedPolymerKernelSym_spec`, not the constants `(α₀, γ_w, κ_w; C_w)` of
thm:rgnl-current-step; the smallness hypotheses of that spec are assumed on BOTH tori, the
cover's at its own data (the signed pullback `z₂`, `ψ₂`), while the print derives them by
pullback (l.12941); the block types of the two tori share one universe.
With the spec's constants (uniform in the volume and in the cover degree `J`), at the spec's window
`J_c` and for cube supports with `X₁ (p k) = q '' X₂ k`: (i) for every support `Z₁` the sums of the
right, left and symmetrized polymer kernels of the cover over the supports `Z` with `q '' Z = Z₁`
are the `fermionSign`-weighted images (eq:rgcov-signed-image-kernel) of those of the smaller torus
at `Z₁`; (ii) the right and left kernels of the smaller torus obey
`N(S'(Z₁)) ≤ 2^(n+4) r^{K_c} C ℓ₁ / r^{#Z₁}`; (iii) at full strength they add up to the exact
inverse `F₁⁻¹` of the smaller torus, and `F₂⁻¹` of the cover is the weighted image of `F₁⁻¹`
(each `Z` occurs once under `Z₁ = q '' Z`, l.12990–12993). -/
theorem exists_projectedSystem_fermion_penalizedOperatorC (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {J N K : ℕ} [NeZero J] [NeZero N] [NeZero K] {B₁ B₂ : Type u} {Bc Bc₂ : Type v}
      [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] [Finite Bc] [DecidableEq B₂] [Fintype B₂]
      [DecidableEq Bc₂] [Finite Bc₂] (ℓ₁ : ℕ) [NeZero ℓ₁]
      (β₁ : (Fin (n + 1) → ZMod N) → B₁) (β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂)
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
        (X₂ : (Fin (n + 1) → ZMod (J * K)) → Finset κ₂) (X₁ : (Fin (n + 1) → ZMod K) → Finset κ₁)
        (q : κ₂ → κ₁), (∀ k, X₁ (siteProj J K k) = (X₂ k).image q) →
      ∀ Kc : ℕ, (∀ k, #(X₁ k) ≤ Kc) → (∀ k, #(X₂ k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (M : ℝ) (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
        (v : ℝ),
      2 * v * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + v) * (C * ℓ₁) ≤ 1 / 2 →
      ∀ φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle,
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ (π₁ ∘ β₁) v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ (π₁ ∘ β₁) v.1) 1 →
      ∀ (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g₁ : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle)
        (δ₁ : ℝ), 0 ≤ δ₁ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u₁ (linkEquiv (x, μ)) : ℂ) -
          gaugeLinkField (ZMod.torusCast N) (g₁ k) (linkEquiv (x, μ))‖ ≤ δ₁) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g₁ k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ₁) →
      (∀ k, ∃ cL : Bc → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL₁ v : ℂ) -
            (g₁ k v.1 * cL ((π₁ ∘ β₁) v.1) : Circle)‖ ≤ ℓ₁ * δ₁) →
      CV * δ₁ * (C * ℓ₁) ≤ 1 / 2 →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf -
            blockedChamberDirac γ w ρ (ZMod.torusCast N) (m + ρ / 2 * ∑ i, w i) u₁
            (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ (π₁ ∘ β₁) v.1) φL₁) c) : ℝ) ≤
        v →
      (∀ k : Fin (n + 1) → ZMod K, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
          ((chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
              cf) k -
            chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i)
            (3 * (sc / (L * ℓ₁)) / 2) sc k u₁ Γ φ₁' φL₁ c) : ℝ) ≤ v) →
      ∀ φ₂ : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) → Circle,
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ (π₂ ∘ β₂) v.1) 1 *
          blockMean (fun v ↦ β₂ v.1) φ₂ = blockMean (fun v ↦ (π₂ ∘ β₂) v.1) 1 →
      ∀ (u₂ : CubicalCell (Fin (n + 1) → ZMod (J * N)) (Fin (n + 1)) 1 → Circle)
        (φ₂' φL₂ : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) → Circle)
        (g₂ : (Fin (n + 1) → ZMod (J * K)) → (Fin (n + 1) → ZMod (J * N)) → Circle)
        (δ₂ : ℝ), 0 ≤ δ₂ →
      (∀ k x μ, x ∈ cubeSites sc (J * K) (cubeNeighbours k) →
        ‖(u₂ (linkEquiv (x, μ)) : ℂ) -
          gaugeLinkField (ZMod.torusCast (J * N)) (g₂ k) (linkEquiv (x, μ))‖ ≤ δ₂) →
      (∀ k, ∃ c₁ : B₂ → Circle, ∀ v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc (J * K) (cubeNeighbours k) → ‖(φ₂' v : ℂ) -
            (φ₂ v * g₂ k v.1 * c₁ (β₂ v.1) : Circle)‖ ≤ ℓ₁ * δ₂) →
      (∀ k, ∃ cL : Bc₂ → Circle, ∀ v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc (J * K) (cubeNeighbours k) → ‖(φL₂ v : ℂ) -
            (g₂ k v.1 * cL ((π₂ ∘ β₂) v.1) : Circle)‖ ≤ ℓ₁ * δ₂) →
      CV * δ₂ * (C * ℓ₁) ≤ 1 / 2 →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf -
            blockedChamberDirac γ w ρ (ZMod.torusCast (J * N)) (m + ρ / 2 * ∑ i, w i) u₂
            (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₂ v.1) φ₂') (blockMean (fun v ↦ (π₂ ∘ β₂) v.1) φL₂) c) : ℝ) ≤
        v →
      (∀ k : Fin (n + 1) → ZMod (J * K), (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
          ((chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf) k -
            chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i)
            (3 * (sc / (L * ℓ₁)) / 2) sc k u₂ Γ φ₂' φL₂ c) : ℝ) ≤ v) →
      (∀ Z₁ : Finset κ₁,
      IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
        (∑ Z ∈ univ.filter (fun Z : Finset κ₂ ↦ Z.image q = Z₁),
          perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf) X₂ Z)
        (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
              cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) X₁ Z₁) ∧
      IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
        (∑ Z ∈ univ.filter (fun Z : Finset κ₂ ↦ Z.image q = Z₁),
          perturbedPolymerKernelLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf) X₂ Z)
        (perturbedPolymerKernelLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
              cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) X₁ Z₁) ∧
      IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
        (∑ Z ∈ univ.filter (fun Z : Finset κ₂ ↦ Z.image q = Z₁),
          perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf) X₂ Z)
        (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
              cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) X₁ Z₁)) ∧
      (∀ Z₁ : Finset κ₁,
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
              cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) X₁ Z₁) : ℝ) ≤
          2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z₁ ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (perturbedPolymerKernelLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
              cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) X₁ Z₁) : ℝ) ≤
          2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z₁) ∧
      ∑ Z₁ : Finset κ₁, perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
              cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) X₁ Z₁ =
        Ring.inverse (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) ∧
      ∑ Z₁ : Finset κ₁, perturbedPolymerKernelLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
              cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) X₁ Z₁ =
        Ring.inverse (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) ∧
      IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
        (Ring.inverse (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf))
        (Ring.inverse (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf)) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_perturbedPolymerKernelSym_spec γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {J N K} _ _ _ {B₁ B₂ Bc Bc₂} _ _ _ _ _ _ _ _ ℓ₁ _
    β₁ β₂ π₁ π₂ ψL₁ ψL₂ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc hN
    hdvd hodd hN3 hsc κ₂ κ₁ _ _ _ _ X₂ X₁ q hX Kc hX₁ hX₂ r hr M z₁ ψ₁ cf v hvG hrq
    φ₁ hL₁ u₁ φ₁' φL₁ g₁ δ₁ hδ₁ hu₁ hφ₁ hφL₁ hsmall₁ hV₁ hR₁
    φ₂ hL₂ u₂ φ₂' φL₂ g₂ δ₂ hδ₂ hu₂ hφ₂ hφL₂ hsmall₂ hV₂ hR₂ ↦ ?_⟩
  have hE : 2 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2 + 1)) ≤ N :=
    (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3
  have hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2)) :=
    window_range_three_mul_div_two hdvd hodd (by omega)
  have hN₂ : sc * (J * K) = J * N := by rw [← hN]; ring
  have hN3₂ : 3 * sc + L * ℓ₁ ≤ J * N :=
    hN3.trans (by simpa using Nat.mul_le_mul_right N (NeZero.one_le : 1 ≤ J))
  have hv : 0 ≤ v := (NNReal.coe_nonneg _).trans hV₁
  have hq : (2 : ℝ) ^ (n + 3) * (CC / sc + v) * (C * ℓ₁) < 1 := by
    have h1 : (1 : ℝ) ≤ r ^ Kc := one_le_pow₀ hr
    have hq0 : 0 ≤ (2 : ℝ) ^ (n + 3) * (CC / sc + v) * (C * ℓ₁) :=
      mul_nonneg (mul_nonneg (by positivity) (add_nonneg (by positivity) hv)) (by positivity)
    calc (2 : ℝ) ^ (n + 3) * (CC / sc + v) * (C * ℓ₁)
        ≤ r ^ Kc * ((2 : ℝ) ^ (n + 3) * (CC / sc + v) * (C * ℓ₁)) := le_mul_of_one_le_left hq0 h1
      _ = (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + v) * (C * ℓ₁) := by ring
      _ ≤ 1 / 2 := hrq
      _ < 1 := by norm_num
  have A₁ := hspec N (ZMod.torusCast N) (ZMod.torusCast_single N) ℓ₁ (π₁ ∘ β₁) hπ₁ β₁ hβ₁ φ₁ hL₁
    Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K hN hdvd hodd hN3 hsc κ₁ X₁ Kc hX₁ r hr u₁ φ₁'
    φL₁ g₁ δ₁ hδ₁ hu₁ hφ₁ hφL₁ hsmall₁
    (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) v hV₁
    (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁ cf) hR₁
    (fun x e h ↦ torusSupDist_le_of_penalizedOperatorC_ne_zero (L := L) (ℓ₁ := ℓ₁) γ w ρ M Γ hπ₁
      ψL₁ z₁ ψ₁ cf h) hvG hrq
  have A₂ := hspec (J * N) (ZMod.torusCast (J * N)) (ZMod.torusCast_single (J * N)) ℓ₁ (π₂ ∘ β₂)
    hπ₂ β₂ hβ₂ φ₂ hL₂ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc (J * K) hN₂ hdvd hodd hN3₂ hsc
    κ₂ X₂ Kc hX₂ r hr u₂ φ₂' φL₂ g₂ δ₂ hδ₂
    hu₂ hφ₂ hφL₂ hsmall₂
    (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
      ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
        (linkEquiv.symm c).2))) *
      fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
        (fermionSignCircle (J := J) (N := N)) l : ℂ))
      (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
      Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf) v hV₂
    (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂
      ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
        (linkEquiv.symm c).2))) *
      fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
        (fermionSignCircle (J := J) (N := N)) l : ℂ))
      (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
      Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf) hR₂
    (fun x e h ↦ torusSupDist_le_of_penalizedOperatorC_ne_zero (L := L) (ℓ₁ := ℓ₁) γ w ρ M Γ hπ₂
      ψL₂ _ _ cf h) hvG hrq
  have hS₁ := fun Z ↦ summable_walkProd_perturbedParametrix_of_le hϑ.le A₁.2.2.2.1 A₁.2.2.2.2.1 hq
    X₁ Z
  have hSL₁ := fun Z ↦ summable_walkProdLeft_perturbedParametrixLeft_of_le hϑ.le A₁.2.2.2.2.2.1
    A₁.2.2.2.2.2.2.1 hq X₁ Z
  have hS₂ := fun Z ↦ summable_walkProd_perturbedParametrix_of_le hϑ.le A₂.2.2.2.1 A₂.2.2.2.2.1 hq
    X₂ Z
  have hSL₂ := fun Z ↦ summable_walkProdLeft_perturbedParametrixLeft_of_le hϑ.le A₂.2.2.2.2.2.1
    A₂.2.2.2.2.2.2.1 hq X₂ Z
  have hR := fun Z₁ ↦ isWeightedImage_sum_perturbedPolymerKernel_penalizedOperatorC γ w ρ M Γ
    hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL hN hE hwin z₁ ψ₁ cf X₂ X₁ q hX Z₁ hS₂ (hS₁ Z₁)
  refine ⟨fun Z₁ ↦ ⟨hR Z₁, ?_, ?_⟩, fun Z₁ ↦ A₁.2.2.2.2.2.2.2.1 Z₁, A₁.2.2.2.2.2.2.2.2.1,
    A₁.2.2.2.2.2.2.2.2.2.1, ?_⟩
  · exact isWeightedImage_sum_perturbedPolymerKernelLeft_penalizedOperatorC γ w ρ M Γ
      hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL hN hE hwin z₁ ψ₁ cf X₂ X₁ q hX Z₁ hSL₂ (hSL₁ Z₁)
  · exact isWeightedImage_sum_perturbedPolymerKernelSym_penalizedOperatorC γ w ρ M Γ
      hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL hN hE hwin z₁ ψ₁ cf X₂ X₁ q hX Z₁ hS₂ (hS₁ Z₁) hSL₂ (hSL₁ Z₁)
  · have h := IsWeightedImage.sum univ fun Z₁ _ ↦ hR Z₁
    rw [Finset.sum_fiberwise, A₂.2.2.2.2.2.2.2.2.1, A₁.2.2.2.2.2.2.2.2.1] at h
    exact h

end AbelianGauge.OddCover
