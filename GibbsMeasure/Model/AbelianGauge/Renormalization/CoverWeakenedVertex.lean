/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverBlockPenalty
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPolymerFamiliesSpec
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.WeakenedSumImage

/-!
# The weakened mean field and covariance at the vertices on odd covers

ROUTE NOTE: theorem F (the fermion expansion on the odd cover is the `σ`-weighted image of the
expansion on the smaller torus) and the identification at the vertices are NOT in the print.
QED3.tex 31a47c5 sets the parameter families of the projected system by pullback,
`Õ(s, A) = O₂(p^* s, p^* A)` (l.12955), and asserts that AT FULL STRENGTH they are the exact
smaller-torus operators (prop:rgcov-projected-system, l.12974–12984). The step reads its families
at the vertices `s = 1_U` only (eq:rgnl-finite-difference, l.11435–11441: coefficient locality is
checked at indicator families). This file proves the identification AT EVERY VERTEX for the
weakened mean field `H_k(s) = b_k S_∞(s) 𝒬♯` and the weakened covariance
`Γ_k(s) = 𝓑 + b_k² 𝓑 𝒬 S_0^{sy}(s) 𝒬♯ 𝓑` of eq:local-coarse-families (l.7747–7752), at the
signed pullback phases `(ψ₁ ∘ p) σ` (`σ = fermionSignCircle`) and aligned torus blocks: for `t`
with values in `{0, 1}` on the parameter cubes of the smaller torus, the family of the cover at
`t ∘ q` is the weighted image of the family of the smaller torus at `t`. The proof composes the
polymer images of theorem F (clause (i) of `exists_projectedSystem_fermion_penalizedOperatorC`;
`isWeightedImage_sum_perturbedPolymerKernel_penalizedOperatorC` and its symmetrized form) with
the regrouping at the vertices (`Matrix.IsWeightedImage.weakenedSum_comp_of_vertex`) and the block
maps (`CoverBlockPenalty`).

AT THE VERTICES ONLY. Off the vertices the regrouping fails in general
(`Parametrix.exists_weakenedSum_comp_ne`, an abstract family): for the walk families the term
that breaks it is a walk whose cubes wrap the smaller torus, where `(t ∘ q)^Z` repeats a factor
of `t`; no such term is shown non-zero here.

* `weakenedMeanField_comp_mulVec_comp_signedPullback_of_vertex`: `H_k(p^* t)` on block fields
  pulled back along the block map; a REDUCTION on the polymer images of the right kernels;
* `isWeightedImage_weakenedCovariance_comp_signedPullback_of_vertex`: `Γ_k(p^* t)` is the image
  of weight one of `Γ_k(t)` along the block map; a REDUCTION on the polymer images of the
  symmetrized kernels of `F_0`;
* `weakenedMeanField_comp_mulVec_comp_signedPullback_of_vertex_of_le`,
  `isWeightedImage_weakenedCovariance_comp_signedPullback_of_vertex_of_le`: the same with the
  polymer images discharged by theorem F at the majorants of the pieces and defects of the walk
  expansions on both tori, at FBM1's window.

The polymer family `M_k(X)` at every polymer is
`sum_image_weakenedDiracPrimitive_mulVec_comp_signedPullback_of_le` (`CoverPolymerFamiliesSpec`);
the level-zero diagonal family `H_0(p^* t)` at every `t` is
`isWeightedImage_levelZeroDiagonal_torusReduce` (`FermionCoverLevelZeroProducts`).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell AffineSignedPerm
open scoped Kronecker

namespace AbelianGauge.OddCover

variable {n : ℕ} {J N : ℕ} [NeZero J] [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  {L ℓ₁ : ℕ} (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (Γ : Matrix s s ℂ) {B₁ Bc B₂ Bc₂ : Type*} [DecidableEq B₁] [DecidableEq Bc] [DecidableEq B₂]
  [DecidableEq Bc₂] {β₁ : (Fin (n + 1) → ZMod N) → B₁} {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂}
  {π₁ : B₁ → Bc} {π₂ : B₂ → Bc₂} {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}

/-- **REDUCTION (premise first: the polymer images of the right kernels, `hS`, clause (i) of
`exists_projectedSystem_fermion_penalizedOperatorC` at the coefficient `a b`). `H_k` AT A VERTEX
on covers** (ROUTE NOTE: not in the print, which asserts the identification at full strength
only, QED3.tex 31a47c5 l.12982–12984; the parameter family `Õ(s) = O₂(p^* s)` of l.12955;
eq:local-coarse-families l.7747): for `t` with values in `{0, 1}`, the weakened mean field of
the cover at `t ∘ q`, applied to the pullback `g ∘ bp` of a block field along the block map, is
the `fermionSign`-weighted pullback of the mean field of the smaller torus at `t` applied to `g`.
The phases of the cover are the signed pullback `(ψ₁ ∘ p) σ`; the link field `z₂` enters only
through `hS`. WEAKER THAN THE PRINT: nothing at full strength (`t = 1` is a vertex); the
identification off the vertices is not claimed. -/
theorem weakenedMeanField_comp_mulVec_comp_signedPullback_of_vertex [NeZero L] [NeZero ℓ₁]
    [Fintype B₁] [Fintype B₂] {sc K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂] {κ₁ κ₂ : Type*}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (X₁ : (Fin (n + 1) → ZMod K₁) → Finset κ₁) (X₂ : (Fin (n + 1) → ZMod K₂) → Finset κ₂)
    (q : κ₂ → κ₁) (a b : ℝ)
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    {z₂ : CubicalCell (Fin (n + 1) → ZMod (J * N)) (Fin (n + 1)) 1 → ℂ}
    {ψ₂ : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hψ₂ : ψ₂ = fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
      Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1))
    (hS : ∀ Z₁ : Finset κ₁, IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ Z ∈ univ.filter (fun Z : Finset κ₂ ↦ Z.image q = Z₁),
        perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z₂ ψ₂
            fun _ ↦ ((a * b : ℝ) : ℂ))
          (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z₂ ψ₂
            fun _ ↦ ((a * b : ℝ) : ℂ)) X₂ Z)
      (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ)) X₁ Z₁))
    {t : κ₁ → ℂ} (ht : ∀ u, t u = 0 ∨ t u = 1) {bp : B₂ → B₁}
    (hbp : ∀ x, β₁ (siteProj J N x) = bp (β₂ x)) (g : B₁ × s → ℂ) :
    weakenedMeanField γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b z₂ ψ₂ (t ∘ q) *ᵥ
        (fun e ↦ g (bp e.1, e.2)) =
      fun x ↦ fermionSign J N x.1.1 *
        (weakenedMeanField γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X₁ π₁ ψL₁ a b z₁ ψ₁ t *ᵥ g)
          (chamberProj J N x) := by
  subst hψ₂
  have hv := Matrix.IsWeightedImage.weakenedSum_comp_of_vertex q hS ht
  have key := smul_mul_blockLiftUnits_mulVec_comp (s := s)
    (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ (siteProj J N v.1, v.2))
    bp (σ := fun v ↦ Units.mk0 (fermionSign J N v.1) (fermionSign_ne_zero v.1)) hv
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
  unfold weakenedMeanField
  exact key

/-- **REDUCTION (premise first: the polymer images of the symmetrized kernels of `F_0`, `hS`,
clause (i) of `exists_projectedSystem_fermion_penalizedOperatorC` at FBM1's penalty coefficients
`blockPenaltyCoeffs a b c 0`). `Γ_k` AT A VERTEX on covers** (ROUTE NOTE: not in the print, which
asserts the identification at full strength only, QED3.tex 31a47c5 l.12982–12984; the parameter
family `Õ(s) = O₂(p^* s)` of l.12955; eq:local-coarse-families l.7749–7751): for `t` with values
in `{0, 1}`, the weakened covariance of the cover at `t ∘ q` is the image of weight one, along the
block map `(e, α) ↦ (bp e, α)`, of the weakened covariance of the smaller torus at `t`. The phases
of the cover are the signed pullback `(ψ₁ ∘ p) σ`, its coarse phases the plain pullback; the link
field `z₂` enters only through `hS`. WEAKER THAN THE PRINT: aligned torus blocks; the
identification off the vertices is not claimed. -/
theorem isWeightedImage_weakenedCovariance_comp_signedPullback_of_vertex [NeZero L] [NeZero ℓ₁]
    [Fintype B₁] [Fintype B₂] {sc K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂] {κ₁ κ₂ : Type*}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (X₁ : (Fin (n + 1) → ZMod K₁) → Finset κ₁) (X₂ : (Fin (n + 1) → ZMod K₂) → Finset κ₂)
    (q : κ₂ → κ₁) (a b c : ℝ) (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂)
    (hs₁ : Surjective β₁) (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    {z₂ : CubicalCell (Fin (n + 1) → ZMod (J * N)) (Fin (n + 1)) 1 → ℂ}
    {ψ₂ : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hψ₂ : ψ₂ = fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
      Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1))
    (hS : ∀ Z₁ : Finset κ₁, IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ Z ∈ univ.filter (fun Z : Finset κ₂ ↦ Z.image q = Z₁),
        perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z₂ ψ₂
            (blockPenaltyCoeffs a b c 0))
          (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z₂ ψ₂
            (blockPenaltyCoeffs a b c 0)) X₂ Z)
      (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁
          (blockPenaltyCoeffs a b c 0)) X₁ Z₁))
    {t : κ₁ → ℂ} (ht : ∀ u, t u = 0 ∨ t u = 1) {bp : B₂ → B₁}
    (hbp : ∀ x, β₁ (siteProj J N x) = bp (β₂ x)) :
    IsWeightedImage (fun e : B₂ × s ↦ (bp e.1, e.2)) 1
      (weakenedCovariance γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b c z₂ ψ₂
        (t ∘ q))
      (weakenedCovariance γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X₁ π₁ ψL₁ a b c z₁ ψ₁ t) := by
  subst hψ₂
  have hv := Matrix.IsWeightedImage.weakenedSum_comp_of_vertex q hS ht
  have hQ := isWeightedImage_smul_blockAverageUnits_mul_mul_blockLiftUnits (s := s)
    (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ (siteProj J N v.1, v.2))
    bp (σ := fun v ↦ Units.mk0 (fermionSign J N v.1) (fermionSign_ne_zero v.1)) hv
    (β₂ := fun v ↦ β₂ v.1) (β₁ := fun v ↦ β₁ v.1)
    (bijOn_chamberBlock (bijOn_siteProj_of_isTorusBlocks hβ₂ hβ₁)) (fun v ↦ hbp v.1)
    (fun e ↦ by
      obtain ⟨x, hx⟩ := hs₂ e
      exact ⟨(x, 1), hx⟩)
    (fun v ↦ Units.ext (by
      simp only [Units.val_mul, Units.val_mk0, Units.val_one]
      exact fermionSign_mul_self v.1))
    (φ₂ := fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
      Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) (φ₁ := ψ₁)
    (fun v ↦ Units.ext (by
      simp only [Units.val_mul, Circle.toUnits_apply, Units.val_mk0, coe_fermionSignCircle]
      ring)) ((a * b ^ 2 : ℝ) : ℂ)
  have hψL' : ψL₂ = fun e ↦ ψL₁ (bp e) := funext fun e ↦ by
    obtain ⟨x, rfl⟩ := hs₂ e
    rw [hψL, hbp]
  have hB : IsWeightedImage (fun e : B₂ × s ↦ (bp e.1, e.2)) 1
      (coarsePenaltyInverse ((1 : Matrix B₂ B₂ ℂ) ⊗ₖ Γ) (blockMeanUnits (s := s) π₂ ψL₂) b c 0)
      (coarsePenaltyInverse ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) (blockMeanUnits (s := s) π₁ ψL₁) b c
        0) := by
    rw [hψL']
    exact isWeightedImage_coarsePenaltyInverse_comp (s := s) bp
      (bijOn_blockMap_of_isTorusBlocks hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hbp) ψL₁ Γ b c 0
  have h := hB.add ((hB.mul hQ).mul hB)
  unfold weakenedCovariance
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] at h ⊢
  exact h

/-- **`H_k` AT A VERTEX on covers, on the walk majorants** (ROUTE NOTE: theorem F and the
identification at the vertices are not in the print; QED3.tex 31a47c5 l.12955, l.12982–12984;
eq:local-coarse-families l.7747): `weakenedMeanField_comp_mulVec_comp_signedPullback_of_vertex`
with its premise discharged by theorem F
(`isWeightedImage_sum_perturbedPolymerKernel_penalizedOperatorC`) at the signed pullback data
`z₂`, `ψ₂` and FBM1's window `J_c = ⌊3 (s_c / (L ℓ₁)) / 2⌋`, whose walk summabilities follow from
the majorants of the pieces and defects of the right walk expansions on BOTH tori (`hP₁ hT₁` on
the smaller torus, `hP₂ hT₂` on the cover, defect majorant `q' < 1`; conjuncts of
`exists_perturbedPolymerKernel_spec` on each torus). WEAKER THAN THE PRINT: the majorants on both
tori are premises (the print obtains the cover's bounds by pullback, l.12941–12944); the support
map `q` is any map with `X₁ (p k) = q '' X₂ k`; the identification off the vertices is not
claimed. -/
theorem weakenedMeanField_comp_mulVec_comp_signedPullback_of_vertex_of_le [NeZero L] [NeZero ℓ₁]
    [Fintype B₁] [Finite Bc] [Fintype B₂] [Finite Bc₂] {sc K : ℕ} [NeZero K] {κ₁ κ₂ : Type*}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (X₁ : (Fin (n + 1) → ZMod K) → Finset κ₁) (X₂ : (Fin (n + 1) → ZMod (J * K)) → Finset κ₂)
    (q : κ₂ → κ₁) (hX : ∀ k, X₁ (siteProj J K k) = (X₂ k).image q) (a b : ℝ)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (hN : sc * K = N) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ N) (hsc : 2 * (L * ℓ₁) < sc)
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    {z₂ : CubicalCell (Fin (n + 1) → ZMod (J * N)) (Fin (n + 1)) 1 → ℂ}
    (hz₂ : z₂ = (fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1,
        (linkEquiv.symm l).2))) *
      fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N)) (fermionSignCircle (J := J) (N := N)) l : ℂ))
    {ψ₂ : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hψ₂ : ψ₂ = fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
      Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1))
    {ϑ A q' : ℝ} (hϑ : 0 ≤ ϑ) (hq : q' < 1)
    (hP₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod K, (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (‖·‖)) : ℝ) ≤ A)
    (hT₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod K, (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (‖·‖)) : ℝ) ≤ q')
    (hP₂ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod (J * K),
        (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z₂ ψ₂
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z₂ ψ₂
          fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (‖·‖)) : ℝ) ≤ A)
    (hT₂ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod (J * K),
        (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z₂ ψ₂
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z₂ ψ₂
          fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (‖·‖)) : ℝ) ≤ q')
    {t : κ₁ → ℂ} (ht : ∀ u, t u = 0 ∨ t u = 1) {bp : B₂ → B₁}
    (hbp : ∀ x, β₁ (siteProj J N x) = bp (β₂ x)) (g : B₁ × s → ℂ) :
    weakenedMeanField γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b z₂ ψ₂ (t ∘ q) *ᵥ
        (fun e ↦ g (bp e.1, e.2)) =
      fun x ↦ fermionSign J N x.1.1 *
        (weakenedMeanField γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X₁ π₁ ψL₁ a b z₁ ψ₁ t *ᵥ g)
          (chamberProj J N x) := by
  subst hz₂ hψ₂
  have hE : 2 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2 + 1)) ≤ N :=
    (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3
  have hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2)) :=
    window_range_three_mul_div_two hdvd hodd hsc
  exact weakenedMeanField_comp_mulVec_comp_signedPullback_of_vertex γ w ρ M Γ X₁ X₂ q a b z₁ ψ₁
    rfl (fun Z₁ ↦ isWeightedImage_sum_perturbedPolymerKernel_penalizedOperatorC γ w ρ M Γ hβ₁
      hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL hN hE hwin z₁ ψ₁ _ X₂ X₁ q hX Z₁
      (fun Z ↦ summable_walkProd_perturbedParametrix_of_le hϑ hP₂ hT₂ hq X₂ Z)
      (summable_walkProd_perturbedParametrix_of_le hϑ hP₁ hT₁ hq X₁ Z₁)) ht hbp g

/-- **`Γ_k` AT A VERTEX on covers, on the walk majorants** (ROUTE NOTE: theorem F and the
identification at the vertices are not in the print; QED3.tex 31a47c5 l.12955, l.12982–12984;
eq:local-coarse-families l.7749–7751):
`isWeightedImage_weakenedCovariance_comp_signedPullback_of_vertex` with its premise discharged by
the symmetrized form of theorem F at FBM1's penalty coefficients
(`isWeightedImage_sum_perturbedPolymerKernelSym_penalizedOperatorC`) at the signed pullback data
`z₂`, `ψ₂` and FBM1's window, whose walk summabilities follow from
the majorants of the pieces and defects of the right and left walk expansions of `F_0` on BOTH
tori (`hP₁ hT₁ hPL₁ hTL₁` on the smaller torus, `hP₂ hT₂ hPL₂ hTL₂` on the cover, defect majorant
`q' < 1`; conjuncts of `exists_perturbedPolymerKernelSym_spec` on each torus). WEAKER THAN THE
PRINT: the majorants on both tori are premises (the print obtains the cover's bounds by pullback,
l.12941–12944); aligned torus blocks; the identification off the vertices is not claimed. -/
theorem isWeightedImage_weakenedCovariance_comp_signedPullback_of_vertex_of_le [NeZero L]
    [NeZero ℓ₁] [Fintype B₁] [Finite Bc] [Fintype B₂] [Finite Bc₂] {sc K : ℕ} [NeZero K]
    {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (X₁ : (Fin (n + 1) → ZMod K) → Finset κ₁) (X₂ : (Fin (n + 1) → ZMod (J * K)) → Finset κ₂)
    (q : κ₂ → κ₁) (hX : ∀ k, X₁ (siteProj J K k) = (X₂ k).image q) (a b c : ℝ)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (hN : sc * K = N) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ N) (hsc : 2 * (L * ℓ₁) < sc)
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    {z₂ : CubicalCell (Fin (n + 1) → ZMod (J * N)) (Fin (n + 1)) 1 → ℂ}
    (hz₂ : z₂ = (fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1,
        (linkEquiv.symm l).2))) *
      fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N)) (fermionSignCircle (J := J) (N := N)) l : ℂ))
    {ψ₂ : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hψ₂ : ψ₂ = fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
      Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1))
    {ϑ A q' : ℝ} (hϑ : 0 ≤ ϑ) (hq : q' < 1)
    (hP₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod K, (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁
          (blockPenaltyCoeffs a b c 0)) k).map (‖·‖)) : ℝ) ≤ A)
    (hT₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod K, (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁
          (blockPenaltyCoeffs a b c 0)) k).map (‖·‖)) : ℝ) ≤ q')
    (hPL₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod K, (perturbedParametrixPieceLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁
          (blockPenaltyCoeffs a b c 0)) k).map (‖·‖)) : ℝ) ≤ A)
    (hTL₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod K, (perturbedParametrixDefectLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁
          (blockPenaltyCoeffs a b c 0)) k).map (‖·‖)) : ℝ) ≤ q')
    (hP₂ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod (J * K),
        (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z₂ ψ₂
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z₂ ψ₂
          (blockPenaltyCoeffs a b c 0)) k).map (‖·‖)) : ℝ) ≤ A)
    (hT₂ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod (J * K),
        (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z₂ ψ₂
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z₂ ψ₂
          (blockPenaltyCoeffs a b c 0)) k).map (‖·‖)) : ℝ) ≤ q')
    (hPL₂ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod (J * K),
        (perturbedParametrixPieceLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z₂ ψ₂
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z₂ ψ₂
          (blockPenaltyCoeffs a b c 0)) k).map (‖·‖)) : ℝ) ≤ A)
    (hTL₂ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod (J * K),
        (perturbedParametrixDefectLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z₂ ψ₂
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z₂ ψ₂
          (blockPenaltyCoeffs a b c 0)) k).map (‖·‖)) : ℝ) ≤ q')
    {t : κ₁ → ℂ} (ht : ∀ u, t u = 0 ∨ t u = 1) {bp : B₂ → B₁}
    (hbp : ∀ x, β₁ (siteProj J N x) = bp (β₂ x)) :
    IsWeightedImage (fun e : B₂ × s ↦ (bp e.1, e.2)) 1
      (weakenedCovariance γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b c z₂ ψ₂
        (t ∘ q))
      (weakenedCovariance γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X₁ π₁ ψL₁ a b c z₁ ψ₁ t) := by
  subst hz₂ hψ₂
  have hE : 2 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2 + 1)) ≤ N :=
    (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3
  have hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2)) :=
    window_range_three_mul_div_two hdvd hodd hsc
  exact isWeightedImage_weakenedCovariance_comp_signedPullback_of_vertex γ w ρ M Γ X₁ X₂ q a b c
    hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL z₁ ψ₁ rfl
    (fun Z₁ ↦ isWeightedImage_sum_perturbedPolymerKernelSym_penalizedOperatorC γ w ρ M Γ hβ₁ hβ₂
      hs₁ hs₂ hπ₁ hπ₂ hψL hN hE hwin z₁ ψ₁ _ X₂ X₁ q hX Z₁
      (fun Z ↦ summable_walkProd_perturbedParametrix_of_le hϑ hP₂ hT₂ hq X₂ Z)
      (summable_walkProd_perturbedParametrix_of_le hϑ hP₁ hT₁ hq X₁ Z₁)
      (fun Z ↦ summable_walkProdLeft_perturbedParametrixLeft_of_le hϑ hPL₂ hTL₂ hq X₂ Z)
      (summable_walkProdLeft_perturbedParametrixLeft_of_le hϑ hPL₁ hTL₁ hq X₁ Z₁)) ht hbp

end AbelianGauge.OddCover
