/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverProjectedFermion
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverSmallnessTransfer

/-!
# The fermion half of the projected system on the hypotheses of the smaller torus

ROUTE NOTE: theorem F (the fermion expansion on the odd cover is the `σ`-weighted image of the
expansion on the smaller torus) is NOT in the print; it is the lane's route to the fermion half of
prop:rgcov-projected-system (QED3.tex 31a47c5 l.12941–13054). The statement
`exists_projectedSystem_fermion_penalizedOperatorC` assumed the smallness hypotheses of the polymer
specification on BOTH tori, the cover's at its own background. The print derives them by pullback
(l.12941: "Pullback preserves the parameter polydisc and the connection domains"). This file
completes the transfer of the route (with `CoverSmallnessTransfer`) and states the fermion half on
the hypotheses of the smaller torus only:

* `chartBlockedChamberDirac_signedPullback_eq`: at the signed pullback background the local
  blocked operator of the cover at a corner `k` is that of the smaller torus at `p k` conjugated
  by the diagonal of `σ` along the folded chart of `k`;
* `weightedRowNorm_chartSignedPullback_sub_eq`: (c) of the transfer, `‖R₂ k - F_aux,₂ k‖ =
  ‖R₁ (p k) - F_aux,₁ (p k)‖` in every weighted row norm of the auxiliary torus;
* `exists_projectedSystem_fermion_penalizedOperatorC_of_base`: the fermion half with the cover's
  hypotheses DERIVED (alongside the statement with them assumed, which is not edited).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix AffineSignedPerm
open scoped Kronecker NNReal

universe u v

namespace AbelianGauge.OddCover

section Chart

variable {n : ℕ} {J N K : ℕ} [NeZero J] [NeZero N] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

omit [NeZero N] in
/-- **The sign gauge of the local blocked operator of the cover** (ROUTE NOTE: theorem F is not in
the print): for `s_c K = N` and `L ℓ₁ ∣ N`, at the signed pullback background `(u₁ ∘ p) · dσ`,
`(φ₁' ∘ p) σ`, `(φL₁ ∘ p) σ` the local blocked operator of the cover at a corner `k` is that of the
smaller torus at `p k` conjugated by the diagonal of the antiperiodic sign `σ` along the folded
chart of `k` (the same diagonal as for the local penalized operator,
`chartPenalizedOperatorC_signedPullback_eq_of_isTorusBlocks`). -/
theorem chartBlockedChamberDirac_signedPullback_eq {Jc sc : ℕ} (hN : sc * K = N)
    (ha : L * ℓ₁ ∣ N) (M' : ℝ) (k : Fin (n + 1) → ZMod (J * K))
    (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) (Γ : Matrix s s ℂ)
    (φ₁' φL₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (c : Bool × Bool → ℂ) :
    chartBlockedChamberDirac γ w ρ L ℓ₁ M' Jc sc k
        ((fun c ↦ u₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
          gaugeLinkField (ZMod.torusCast (J * N)) (fermionSignCircle (J := J) (N := N))) Γ
        (fun v ↦ φ₁' (siteProj J N v.1, v.2) * fermionSignCircle (J := J) (N := N) v.1)
        (fun v ↦ φL₁ (siteProj J N v.1, v.2) * fermionSignCircle (J := J) (N := N) v.1) c =
      (gaugeDiag (n := n) (s := s) (fermionSignCircle (J := J) (N := N) ∘
          (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)))ᴴ *
        chartBlockedChamberDirac γ w ρ L ℓ₁ M' Jc sc (siteProj J K k) u₁ Γ φ₁' φL₁ c *
        gaugeDiag (n := n) (s := s) (fermionSignCircle (J := J) (N := N) ∘
          (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)) := by
  unfold chartBlockedChamberDirac
  rw [chartFoldLinkField_mul, chartFoldLinkField_pullback_siteProj Jc sc hN ha k u₁,
    chartFoldLinkField_gaugeLinkField]
  simp only [siteProj_chartSite Jc sc hN ha k]
  exact blockedChamberDirac_mul_gaugeLinkField (ZMod.torusCast (chartSide (L * ℓ₁) Jc)) γ w ρ _ _
    M' _ (fun y ↦ fermionSignCircle (J := J) (N := N)
      (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k (chartFold (L * ℓ₁) Jc y))) Γ _ _ c

variable (M : ℝ) {B₁ Bc B₂ Bc₂ : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] [Finite Bc]
  [DecidableEq B₂] [Fintype B₂] [DecidableEq Bc₂] [Finite Bc₂]
  {β₁ : (Fin (n + 1) → ZMod N) → B₁} {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂}
  {π₁ : B₁ → Bc} {π₂ : B₂ → Bc₂} {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}

/-- **(c) of the transfer: the local smallness of the cover is that of the smaller torus**
(ROUTE NOTE: theorem F is not in the print; this is the part of l.12941 "pullback preserves the
parameter polydisc and the connection domains" that the route uses for the hypothesis
`‖R k - F_aux k‖ ≤ v` of the polymer specification, not the print's domains as sets). For
`s_c K = N`, `2 L ℓ₁ (J_c + 1) ≤ N`, surjective aligned unit blocks of side `ℓ₁` and coarse blocks
of side `L ℓ₁` of each torus and coarse phases with `ψL₂ ∘ β₂ = ψL₁ ∘ β₁ ∘ p`, at the signed
pullback data and background of the cover: in every weighted row norm `ω` of the auxiliary torus,
the difference of the local penalized and the local blocked operator of the cover at a corner `k`
has the norm of that of the smaller torus at `p k` (both are conjugated by one diagonal unitary). -/
theorem weightedRowNorm_chartSignedPullback_sub_eq {Jc sc : ℕ} (hβ₁ : IsTorusBlocks ℓ₁ β₁)
    (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁) (hs₂ : Surjective β₂)
    (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁)) (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂))
    (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x))) (hN : sc * K = N)
    (hE : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N) (Γ : Matrix s s ℂ)
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (M' : ℝ) (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (φ₁' φL₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (c : Bool × Bool → ℂ)
    (ω : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s →
      ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s → ℝ≥0)
    (k : Fin (n + 1) → ZMod (J * K)) :
    weightedRowNorm ω
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
            ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
            (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf k -
          chartBlockedChamberDirac γ w ρ L ℓ₁ M' Jc sc k
            ((fun c ↦ u₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
              gaugeLinkField (ZMod.torusCast (J * N)) (fermionSignCircle (J := J) (N := N))) Γ
            (fun v ↦ φ₁' (siteProj J N v.1, v.2) * fermionSignCircle (J := J) (N := N) v.1)
            (fun v ↦ φL₁ (siteProj J N v.1, v.2) * fermionSignCircle (J := J) (N := N) v.1) c) =
      weightedRowNorm ω
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf (siteProj J K k) -
          chartBlockedChamberDirac γ w ρ L ℓ₁ M' Jc sc (siteProj J K k) u₁ Γ φ₁' φL₁ c) := by
  rw [chartPenalizedOperatorC_signedPullback_eq_of_isTorusBlocks γ w ρ M Γ hβ₁ hβ₂ hs₁ hs₂ hπ₁
      hπ₂ hψL hN hE z₁ ψ₁ cf k,
    chartBlockedChamberDirac_signedPullback_eq γ w ρ hN hπ₁.1 M' k u₁ Γ φ₁' φL₁ c,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact weightedRowNorm_conj_diagonal
    (d := fun a : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s ↦
      ((fermionSignCircle (J := J) (N := N)
        (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k (chartFold (L * ℓ₁) Jc a.1.1)) :
          Circle) : ℂ))
    (fun a ↦ Circle.norm_coe _) ω _

end Chart

section Fermion

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The fermion half of prop:rgcov-projected-system on theorem F, on the hypotheses of the
smaller torus** (ROUTE NOTE: theorem F is not in the print; ALTERNATIVE PROOF of the fermion half
of prop:rgcov-projected-system, NARROWER than the print). NARROWER (said first): only the right,
left and symmetrized polymer propagators `S'`, `S'_L`, `S'^{sy}` of one positive level (not `M_k`,
`H_k`, `Γ_k`, the photon half, the kernel hypotheses other than the norm bound, row derivatives,
Hölder and block norms, holomorphy, level zero, the sentence on `(1 + y)⁻¹`); the constants are
those of `exists_perturbedPolymerKernelSym_spec`, not `(α₀, γ_w, κ_w; C_w)`; the smallness
hypotheses of that spec are the lane's conditions, not the print's polydisc and connection domains
as sets; the cover's data are the signed pullback `(z₁ ∘ p) · dσ`, `(ψ₁ ∘ p) σ` of an ARBITRARY
link field and phases of the smaller torus, for every `J`: that the chain's data of the top torus
(its seam character, `J` odd) are that pullback is NOT stated here; the block types of the two tori
share one universe. WHAT IS NEW against `exists_projectedSystem_fermion_penalizedOperatorC`: the
cover's smallness hypotheses are DERIVED, not assumed (the print's l.12941 for these hypotheses):
at the cover background `(u₁ ∘ p) · dσ`, `(φ₁' ∘ p) σ`, `(φL₁ ∘ p) σ`, `φ₁ ∘ p`, `σ (g₁ (p k) ∘ p)`,
`δ₁`, the pointwise ones by `CoverSmallnessTransfer`, the global one by
`weightedRowNorm_signedPullback_sub_le` (`4 L ℓ₁ < N` from the spec's numbers), the local ones by
`weightedRowNorm_chartSignedPullback_sub_eq`. With the spec's constants (bound before `J`, `N`,
`K` and every datum: uniform in the volume and the cover degree), the hypotheses of the smaller
torus only and cube supports with `X₁ (p k) = q '' X₂ k`: the conclusions (i)–(iv) of
`exists_projectedSystem_fermion_penalizedOperatorC`. -/
theorem exists_projectedSystem_fermion_penalizedOperatorC_of_base (hn : 1 ≤ n)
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
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, H⟩ :=
    exists_projectedSystem_fermion_penalizedOperatorC γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {J N K} _ _ _ {B₁ B₂ Bc Bc₂} _ _ _ _ _ _ _ _ ℓ₁ _
    β₁ β₂ π₁ π₂ ψL₁ ψL₂ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc hN
    hdvd hodd hN3 hsc κ₂ κ₁ _ _ _ _ X₂ X₁ q hX Kc hX₁ hX₂ r hr M z₁ ψ₁ cf v hvG hrq
    φ₁ hL₁ u₁ φ₁' φL₁ g₁ δ₁ hδ₁ hu₁ hφ₁ hφL₁ hsmall₁ hV₁ hR₁ ↦ ?_⟩
  have hN4 : 4 * (L * ℓ₁) < N := by omega
  have hE : 2 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2 + 1)) ≤ N :=
    (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3
  have hV₂ := (NNReal.coe_le_coe.2 (weightedRowNorm_signedPullback_sub_le γ w ρ M Γ hϑ.le hβ₁ hβ₂
    hs₁ hs₂ hπ₁ hπ₂ hψL hN4 z₁ ψ₁ cf (m + ρ / 2 * ∑ i, w i) u₁ φ₁' φL₁ c)).trans hV₁
  exact H ℓ₁ β₁ β₂ π₁ π₂ ψL₁ ψL₂ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0
    hm1 sc hN hdvd hodd hN3 hsc κ₂ κ₁ X₂ X₁ q hX Kc hX₁ hX₂ r hr M z₁ ψ₁ cf v hvG hrq φ₁ hL₁ u₁ φ₁'
    φL₁ g₁ δ₁ hδ₁ hu₁ hφ₁ hφL₁ hsmall₁ hV₁ hR₁
    (fun v ↦ φ₁ (siteProj J N v.1, v.2))
    (blockMean_one_mul_blockMean_pullback_eq hβ₂ hβ₁ π₂ π₁ φ₁ hL₁)
    ((fun c ↦ u₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
      gaugeLinkField (ZMod.torusCast (J * N)) (fermionSignCircle (J := J) (N := N)))
    (fun v ↦ φ₁' (siteProj J N v.1, v.2) * fermionSignCircle (J := J) (N := N) v.1)
    (fun v ↦ φL₁ (siteProj J N v.1, v.2) * fermionSignCircle (J := J) (N := N) v.1)
    (fun k y ↦ fermionSignCircle (J := J) (N := N) y * g₁ (siteProj J K k) (siteProj J N y)) δ₁
    hδ₁ (fun k x μ hx ↦ norm_signedPullback_sub_gaugeLinkField_le hN u₁ g₁ hu₁ k x μ hx)
    (fun k ↦ exists_norm_signedPullback_phase_sub_le hN hβ₂ hβ₁ φ₁ φ₁' g₁ hφ₁ k)
    (fun k ↦ exists_norm_signedPullback_coarsePhase_sub_le hN hπ₂ hπ₁ φL₁ g₁ hφL₁ k) hsmall₁ hV₂
    (fun k ↦ (congrArg (fun t : ℝ≥0 ↦ (t : ℝ)) (weightedRowNorm_chartSignedPullback_sub_eq γ w ρ M
      hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL hN hE Γ z₁ ψ₁ cf (m + ρ / 2 * ∑ i, w i) u₁ φ₁' φL₁ c _
      k)).trans_le (hR₁ (siteProj J K k)))

end Fermion

end AbelianGauge.OddCover
