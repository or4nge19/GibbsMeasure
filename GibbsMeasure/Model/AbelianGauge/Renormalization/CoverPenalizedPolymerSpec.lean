/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPenalizedPolymer
public import GibbsMeasure.Model.ChamberDirac.PerturbationSummable

/-!
# Theorem F at the polymer level without the summability premises

ROUTE NOTE: theorem F (the fermion expansion on the odd cover is the `σ`-weighted image of the
expansion on the smaller torus) is NOT in the print; it is the lane's route to the fermion half of
prop:rgcov-projected-system (QED3.tex 31a47c5 l.12941–13054). The polymer level of
`CoverPenalizedPolymer` is a REDUCTION on the summability of the two walk series; here the two
premises are discharged at the data of `exists_perturbedPolymerKernel_spec` on each torus, with the
spec's constants (chosen before the torus: the same for both volumes and every cover degree). At
the spec's window `J_c = ⌊3 (s_c / (L ℓ₁)) / 2⌋` the deeper window `3 s_c + 4 L ℓ₁ + 3 ≤ 4 L ℓ₁ J_c`
and the enlargement `2 L ℓ₁ (J_c + 1) ≤ N` of the defect level hold
(`window_range_three_mul_div_two`, `two_mul_mul_three_mul_div_two_add_one`).

NARROWER than the print: the smallness hypotheses of the spec are assumed on BOTH tori, on the
cover at its own data (the signed pullback `z₂`, `ψ₂` of `z₁`, `ψ₁`); the print derives the cover's
from the smaller torus's ("Pullback preserves the parameter polydisc and the connection domains",
l.12941). Not compiled here: that transfer (the pointwise hypotheses transfer verbatim; the two
weighted-norm hypotheses need the norm of a local signed lift and the chart identification at the
real blocked operator).

* `OddCover.exists_isWeightedImage_sum_perturbedPolymerKernel_penalizedOperatorC`.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix AffineSignedPerm
open scoped Kronecker NNReal

universe u v

namespace AbelianGauge.OddCover

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **Theorem F at the polymer level, without the summability premises** (ROUTE NOTE: theorem F is
not in the print; ALTERNATIVE PROOF of the fermion half of prop:rgcov-projected-system, narrower
than the print). NARROWER (said first): the smallness hypotheses of
`exists_perturbedPolymerKernel_spec` are assumed on the smaller torus AND on the cover, the cover's
at its own data (the signed pullback `z₂`, `ψ₂`), while the print derives them by pullback
(QED3.tex 31a47c5 l.12941); the block types of the two tori share one universe (and so do the
coarse ones), so that one choice of the spec's constants serves both. With the spec's constants
(uniform in the volume and in the cover degree `J`) and at the spec's window `J_c`, for cube
supports with `X₁ (p k) = q '' X₂ k`, the sum of the polymer kernels of the cover over the supports
`Z` with `q '' Z = Z₁` is the `fermionSign`-weighted image of the polymer kernel of the smaller
torus at `Z₁` (`isWeightedImage_sum_perturbedPolymerKernel_penalizedOperatorC` with its premises
from `exists_summable_walkProd_penalizedOperatorC` on each torus). -/
theorem exists_isWeightedImage_sum_perturbedPolymerKernel_penalizedOperatorC (hn : 1 ≤ n)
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
      v * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + v) * (C * ℓ₁) ≤ 1 / 2 →
      ∀ φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle,
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ (π₁ ∘ β₁) v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ (π₁ ∘ β₁) v.1) 1 →
      ∀ (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g₁ : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ₁ : ℝ), 0 ≤ δ₁ →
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
            blockedChamberDirac γ w ρ (ZMod.torusCast N) (m + ρ / 2 * ∑ i, w i) u₁ (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ (π₁ ∘ β₁) v.1) φL₁) c) : ℝ) ≤
        v →
      (∀ k : Fin (n + 1) → ZMod K, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
            cf k -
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
      ∀ Z₁ : Finset κ₁,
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
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁ cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) X₁ Z₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hsum⟩ :=
    exists_summable_walkProd_penalizedOperatorC γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {J N K} _ _ _ {B₁ B₂ Bc Bc₂} _ _ _ _ _ _ _ _ ℓ₁ _
    β₁ β₂ π₁ π₂ ψL₁ ψL₂ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc hN
    hdvd hodd hN3 hsc κ₂ κ₁ _ _ _ _ X₂ X₁ q hX Kc hX₁ hX₂ r hr M z₁ ψ₁ cf v hvG hrq
    φ₁ hL₁ u₁ φ₁' φL₁ g₁ δ₁ hδ₁ hu₁ hφ₁ hφL₁ hsmall₁ hV₁ hR₁
    φ₂ hL₂ u₂ φ₂' φL₂ g₂ δ₂ hδ₂ hu₂ hφ₂ hφL₂ hsmall₂ hV₂ hR₂ Z₁ ↦ ?_⟩
  have hE : 2 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2 + 1)) ≤ N :=
    (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3
  have hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2)) :=
    window_range_three_mul_div_two hdvd hodd (by omega)
  have hN₂ : sc * (J * K) = J * N := by rw [← hN]; ring
  have hN3₂ : 3 * sc + L * ℓ₁ ≤ J * N :=
    hN3.trans (by simpa using Nat.mul_le_mul_right N (NeZero.one_le : 1 ≤ J))
  have hS₁ := hsum N ℓ₁ β₁ hβ₁ π₁ hπ₁ φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K hN hdvd
    hodd hN3 hsc κ₁ X₁ Kc hX₁ r hr u₁ φ₁' φL₁ g₁ δ₁ hδ₁ hu₁ hφ₁ hφL₁ hsmall₁ M ψL₁ z₁ ψ₁ cf v hV₁
    hR₁ hvG hrq Z₁
  have hS₂ := hsum (J * N) ℓ₁ β₂ hβ₂ π₂ hπ₂ φ₂ hL₂ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc
    (J * K) hN₂ hdvd hodd hN3₂ hsc κ₂ X₂ Kc hX₂ r hr u₂ φ₂' φL₂ g₂ δ₂ hδ₂ hu₂ hφ₂ hφL₂ hsmall₂ M ψL₂
    ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
        (linkEquiv.symm c).2))) *
      fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
        (fermionSignCircle (J := J) (N := N)) l : ℂ))
    (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
      Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf v hV₂ hR₂ hvG hrq
  exact isWeightedImage_sum_perturbedPolymerKernel_penalizedOperatorC γ w ρ M Γ hβ₁ hβ₂ hs₁ hs₂
    hπ₁ hπ₂ hψL hN hE hwin z₁ ψ₁ cf X₂ X₁ q hX Z₁ hS₂ hS₁

end AbelianGauge.OddCover
