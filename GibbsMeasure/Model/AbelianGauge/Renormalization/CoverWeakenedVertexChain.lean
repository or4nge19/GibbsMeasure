/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverWeakenedVertex
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverProjectedFermionChain
public import GibbsMeasure.Model.ChamberDirac.LevelZeroFamilies
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.WeightedImageWeight

/-!
# The weakened mean field and covariance at the vertices, at the chain's data of two tori

ROUTE NOTE: theorem F (the fermion expansion on the odd cover is the `σ`-weighted image of the
expansion on the smaller torus) and the identification at the vertices are NOT in the print.
QED3.tex 31a47c5 sets the families of the projected system by pullback (l.12955) and asserts the
identification at full strength only (prop:rgcov-projected-system, l.12974–12984); the step
reads its families at the vertices `s = 1_U` (eq:rgnl-finite-difference, l.11435–11441).
`CoverWeakenedVertex` proves the identification at the vertices for `H_k(s)` and `Γ_k(s)` of
eq:local-coarse-families (l.7747–7752) at the SIGNED pullback phases `(ψ₁ ∘ p) σ`. At the chain's
data of the two tori (l.12925–12952; `exists_projectedSystem_fermion_chain`) the link field of the
cover, `e^{i q (𝒜 ∘ p + A_χ)}`, is the signed pullback of `e^{i q (𝒜 + A_χ)}`, but its phases
`e^{i q τ_k (𝒜 ∘ p + A_χ)}` are the UNSIGNED pullback
(`chamberSitePhase_pullback_add_chamberSeamField`).
The operators do not see the difference (`σ` is constant on the coarse blocks,
`penalizedOperatorC_mul_of_block_eq`); the block maps `𝒬`, `𝒬♯` do: at the chain's data the
families are images with the block sign `sgn` (`sgn (β₂ x) = σ x`) as the weight on the blocks.

* `isWeightedImage_smul_blockAverageUnits_mul_mul_blockLiftUnits_of_weight`,
  `isWeightedImage_coarsePenaltyInverse_comp_of_weight`: `c' 𝒬 S 𝒬♯` and `𝓑` as images with a
  weight `c` on the blocks (`c` constant on the coarse blocks for `𝓑`);
* `exists_blockSign`: the block sign exists (`σ` is constant on aligned blocks);
* `weakenedMeanField_comp_mulVec_comp_chain_of_vertex_of_le`,
  `isWeightedImage_weakenedCovariance_comp_chain_of_vertex_of_le`: `H_k` and `Γ_k` at the vertices
  at the chain's data, theorem F discharged on the walk majorants of both tori;
* `isWeightedImage_levelZeroCovariance_comp_of_vertex`: the level-zero covariance
  `Γ_0(s) = S_0^{sy}(s)` (eq:local-level-zero-families, l.7764) at the vertices, a REDUCTION on the
  polymer images of the level-zero symmetrized kernels (theorem F at level zero is not on the
  carrier). The level-zero diagonal `H_0(p^* t)` at every `t` is
  `isWeightedImage_levelZeroDiagonal_torusReduce`.

AT THE VERTICES ONLY: off the vertices the regrouping fails in general
(`Parametrix.exists_weakenedSum_comp_ne`).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix AffineSignedPerm
open scoped Kronecker NNReal

namespace AffineSignedPerm

section Weight

variable {V' V s : Type*} [Fintype V'] [Fintype V] [DecidableEq s] [Fintype s]

/-- **`c' 𝒬 S 𝒬♯` is the image of weight `c` along the block map** (QED3.tex 31a47c5
l.12944–12946 for the two rectangular block maps): under the hypotheses of
`smul_blockAverageUnits_mul_mul_blockLiftUnits_mulVec_comp`
(phases `φ₂ = σ · (φ₁ ∘ pr) · (c ∘ β₂)`),
`c' 𝒬₂ S₂ 𝒬♯₂` is the image of weight `c` of `c' 𝒬₁ S₁ 𝒬♯₁` along `(e, α) ↦ (bp e, α)`. At
`c = 1` it is `isWeightedImage_smul_blockAverageUnits_mul_mul_blockLiftUnits`. -/
theorem isWeightedImage_smul_blockAverageUnits_mul_mul_blockLiftUnits_of_weight {B₂ B₁ : Type*}
    [DecidableEq B₂] [DecidableEq B₁] [Fintype B₂] [Fintype B₁] [DecidableEq V]
    (pr : V' → V) (bp : B₂ → B₁) {σ : V' → ℂˣ}
    {S₂ : Matrix (V' × s) (V' × s) ℂ} {S₁ : Matrix (V × s) (V × s) ℂ}
    (hS : IsWeightedImage (fun a : V' × s ↦ (pr a.1, a.2)) (fun a ↦ (σ a.1 : ℂ)) S₂ S₁)
    {β₂ : V' → B₂} {β₁ : V → B₁}
    (hbij : ∀ a, Set.BijOn pr {x | β₂ x = β₂ a} {y | β₁ y = β₁ (pr a)})
    (hβ : ∀ v, β₁ (pr v) = bp (β₂ v)) (hs₂ : Function.Surjective β₂) (hσ : ∀ v, σ v * σ v = 1)
    {φ₂ : V' → ℂˣ} {φ₁ : V → ℂˣ} (c : B₂ → ℂˣ) (hφ : ∀ v, φ₂ v = σ v * φ₁ (pr v) * c (β₂ v))
    (c' : ℂ) :
    IsWeightedImage (fun e : B₂ × s ↦ (bp e.1, e.2)) (fun e ↦ (c e.1 : ℂ))
      (c' • (blockAverageUnits β₂ φ₂ * S₂ * blockLiftUnits β₂ φ₂))
      (c' • (blockAverageUnits β₁ φ₁ * S₁ * blockLiftUnits β₁ φ₁)) :=
  IsWeightedImage.of_mulVec fun g ↦
    smul_blockAverageUnits_mul_mul_blockLiftUnits_mulVec_comp (s := s) pr bp hS hbij hβ hs₂ hσ c
      hφ c' g

/-- **The coarse penalty inverse is the image of weight `c` along the block map**, for a weight
`c` constant on the coarse blocks of `π₂` (QED3.tex 31a47c5 l.12944–12946 for the penalty pieces;
`𝓑_{k,0}` of eq:local-coarse-families l.7749–7751): under the hypotheses of
`isWeightedImage_coarsePenaltyInverse_comp` (its case `c = 1`), `𝓑(1 ⊗ Γ, P_L(ψ_L ∘ bp))` is the
image of weight `c` of `𝓑(1 ⊗ Γ, P_L(ψ_L))` (the coarse mean is an image of weight one and its
entries vanish across the coarse blocks, `Matrix.IsWeightedImage.mul_weight`). -/
theorem isWeightedImage_coarsePenaltyInverse_comp_of_weight {B₂ B₁ C₂ C₁ : Type*} [Fintype B₂]
    [Fintype B₁] [DecidableEq B₂] [DecidableEq B₁] [DecidableEq C₂] [DecidableEq C₁]
    (bp : B₂ → B₁) {π₂ : B₂ → C₂} {π₁ : B₁ → C₁}
    (hbij : ∀ e, Set.BijOn bp {x | π₂ x = π₂ e} {y | π₁ y = π₁ (bp e)}) (ψL : B₁ → ℂˣ)
    (Γ : Matrix s s ℂ) (b c y : ℝ) (σ : B₂ → ℂ) (hσ : ∀ e e', π₂ e = π₂ e' → σ e = σ e') :
    IsWeightedImage (fun e : B₂ × s ↦ (bp e.1, e.2)) (fun e ↦ σ e.1)
      (coarsePenaltyInverse ((1 : Matrix B₂ B₂ ℂ) ⊗ₖ Γ)
        (blockMeanUnits (s := s) π₂ fun e ↦ ψL (bp e)) b c y)
      (coarsePenaltyInverse ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ)
        (blockMeanUnits (s := s) π₁ ψL) b c y) := by
  have hS := isWeightedImage_one_kronecker (s := s) bp σ Γ
  have hP : IsWeightedImage (fun e : B₂ × s ↦ (bp e.1, e.2)) (fun e ↦ σ e.1)
      (blockMeanUnits (s := s) π₂ fun e ↦ ψL (bp e)) (blockMeanUnits (s := s) π₁ ψL) := by
    have h := (isWeightedImage_blockMeanUnits_comp (s := s) bp hbij ψL).mul_weight
      (fun e ↦ σ e.1) fun e e' he ↦ by
        rw [blockMeanUnits_apply] at he
        split_ifs at he with h
        · exact (hσ _ _ h.1).symm
        · exact absurd rfl he
    simpa only [Pi.one_apply, mul_one] using h
  unfold coarsePenaltyInverse
  exact IsWeightedImage.sum univ fun x _ ↦ (hS.penaltyPiece IsWeightedImage.one hP x).smul _

end Weight

end AffineSignedPerm

namespace AbelianGauge.OddCover

section General

variable {n : ℕ} {J N : ℕ} [NeZero J] [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- **The block sign**: for blocks `β₂` of the cover aligned at a side `a ∣ N`, the antiperiodic
sign `σ = fermionSign` is constant on the blocks (`fermionSignCircle_eq_of_isTorusBlocks`), so it
is `sgn ∘ β₂` for a unit-valued `sgn` on the blocks. -/
theorem exists_blockSign {a : ℕ} {B₂ : Type*} {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂}
    (ha : a ∣ N) (hβ₂ : IsTorusBlocks a β₂) (hs₂ : Surjective β₂) :
    ∃ sgn : B₂ → ℂˣ, ∀ x, (sgn (β₂ x) : ℂ) = fermionSign J N x :=
  ⟨fun e ↦ Circle.toUnits (fermionSignCircle (J := J) (N := N) (Function.surjInv hs₂ e)),
    fun x ↦ by
      have h := fermionSignCircle_eq_of_isTorusBlocks ha hβ₂ (Function.surjInv_eq hs₂ (β₂ x))
      simp only [Circle.toUnits_apply, Units.val_mk0, h, coe_fermionSignCircle]⟩

/-- **REDUCTION (premise first: the polymer images of the level-zero symmetrized kernels, `hS`,
the level-zero form of clause (i) of `exists_projectedSystem_fermion_penalizedOperatorC`, which
is NOT on the carrier). `Γ_0` AT A VERTEX on covers** (ROUTE NOTE: not in the print, which
asserts the identification at full strength only, QED3.tex 31a47c5 l.12982–12984; the parameter
family `Õ(s) = O₂(p^* s)` of l.12955; `Γ_0(s) = S_0^{sy}(s)`, eq:local-level-zero-families
l.7764): for `t` with values in `{0, 1}`, the level-zero covariance of the cover at `t ∘ q` is
the `fermionSign`-weighted image of the level-zero covariance of the smaller torus at `t`
(`Matrix.IsWeightedImage.weakenedSum_comp_of_vertex`). The data of the two tori enter only
through `hS`. WEAKER THAN THE PRINT: the polymer images are a premise; nothing off the
vertices. -/
theorem isWeightedImage_levelZeroCovariance_comp_of_vertex (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂]
    (p₁ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
    (p₂ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (J * N))) {C₁ C₂ : Type*} [DecidableEq C₁]
    [DecidableEq C₂] (β₁ : (Fin (n + 1) → ZMod N) → C₁) (β₂ : (Fin (n + 1) → ZMod (J * N)) → C₂)
    (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) (sc : ℕ)
    (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (u₂ : CubicalCell (Fin (n + 1) → ZMod (J * N)) (Fin (n + 1)) 1 → ℂ)
    (φL₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (φL₂ : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) → ℂˣ) {κ₁ κ₂ : Type*}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (X₁ : (Fin (n + 1) → ZMod K₁) → Finset κ₁) (X₂ : (Fin (n + 1) → ZMod K₂) → Finset κ₂)
    (q : κ₂ → κ₁)
    (hS : ∀ Z₁ : Finset κ₁, IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ Z ∈ univ.filter (fun Z : Finset κ₂ ↦ Z.image q = Z₁),
        levelZeroPolymerKernelSym γ w ρ p₂ β₂ ℓ M Γ bL sc u₂ φL₂ X₂ Z 0)
      (levelZeroPolymerKernelSym γ w ρ p₁ β₁ ℓ M Γ bL sc u₁ φL₁ X₁ Z₁ 0))
    {t : κ₁ → ℂ} (ht : ∀ u, t u = 0 ∨ t u = 1) :
    IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (levelZeroCovariance γ w ρ p₂ β₂ ℓ M Γ bL sc u₂ φL₂ X₂ (t ∘ q))
      (levelZeroCovariance γ w ρ p₁ β₁ ℓ M Γ bL sc u₁ φL₁ X₁ t) :=
  Matrix.IsWeightedImage.weakenedSum_comp_of_vertex q hS ht

end General

section Chain

variable {J N : ℕ} [NeZero J] [NeZero N] {s : Type*} [DecidableEq s] [Fintype s] {L ℓ₁ : ℕ}
  (γ : Fin (2 + 1) → Matrix s s ℂ) (w : Fin (2 + 2) → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ)
  {B₁ Bc B₂ Bc₂ : Type*} [DecidableEq B₁] [DecidableEq Bc] [DecidableEq B₂] [DecidableEq Bc₂]
  {β₁ : (Fin (2 + 1) → ZMod N) → B₁} {β₂ : (Fin (2 + 1) → ZMod (J * N)) → B₂}
  {π₁ : B₁ → Bc} {π₂ : B₂ → Bc₂} {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}

/-- **`H_k` AT A VERTEX at the chain's data of the two tori, on the walk majorants** (ROUTE NOTE:
neither theorem F nor the identification at the vertices is in the print; QED3.tex 31a47c5
l.12925–12955, l.12982–12984; eq:local-coarse-families l.7747): at the link field
`e^{i q (𝒜 + A_χ)}` and the nested phases `e^{i q τ_k (𝒜 + A_χ)}` of the smaller torus and those
of `𝒜 ∘ p + A_χ` on the cover (`J` odd, antiperiodic character), for `t` with values in `{0, 1}`,
the weakened mean field of the cover at `t ∘ q`, applied to the `sgn`-weighted pullback of a block
field along the block map (`sgn ∘ β₂ = σ`), is the `fermionSign`-weighted pullback of the mean
field of the smaller torus at `t`. Theorem F is discharged at FBM1's window on the majorants of the
pieces and defects of the right walk expansions at these data on BOTH tori (`hP₁ hT₁`, `hP₂ hT₂`),
through the identities of the operators at the signed and the unsigned phases. WEAKER THAN THE
PRINT: the majorants on both tori are premises; the coarse phases `ψ_L` are free (with `hψL`);
nothing off the vertices. -/
theorem weakenedMeanField_comp_mulVec_comp_chain_of_vertex_of_le [NeZero L] [NeZero ℓ₁]
    [Fintype B₁] [Finite Bc] [Fintype B₂] [Finite Bc₂] {sc K : ℕ} [NeZero K] {κ₁ κ₂ : Type*}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (X₁ : (Fin (2 + 1) → ZMod K) → Finset κ₁) (X₂ : (Fin (2 + 1) → ZMod (J * K)) → Finset κ₂)
    (q : κ₂ → κ₁) (hX : ∀ k, X₁ (siteProj J K k) = (X₂ k).image q) (a b : ℝ)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (hN : sc * K = N) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ N) (hsc : 2 * (L * ℓ₁) < sc) (hJ : Odd J) {qc : ℝ}
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * qc * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (𝒜 : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) {kph : ℕ} (hk : L ^ kph ∣ N)
    {ϑ A q' : ℝ} (hϑ : 0 ≤ ϑ) (hq : q' < 1)
    (hP₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (2 + 1) → ZMod K, (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁
          (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
          (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁
          (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
          (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
          fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (‖·‖)) : ℝ) ≤ A)
    (hT₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (2 + 1) → ZMod K, (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁
          (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
          (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁
          (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
          (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
          fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (‖·‖)) : ℝ) ≤ q')
    (hP₂ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin (2 + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (2 + 1) → ZMod (J * K),
        (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂
          (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) +
            chamberSeamField (J * N) αχ))
          (fun v ↦ chamberSitePhase L kph qc
            ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
          (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) +
            chamberSeamField (J * N) αχ))
          (fun v ↦ chamberSitePhase L kph qc
            ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
          fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (‖·‖)) : ℝ) ≤ A)
    (hT₂ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin (2 + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (2 + 1) → ZMod (J * K),
        (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂
          (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) +
            chamberSeamField (J * N) αχ))
          (fun v ↦ chamberSitePhase L kph qc
            ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
          (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) +
            chamberSeamField (J * N) αχ))
          (fun v ↦ chamberSitePhase L kph qc
            ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
          fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (‖·‖)) : ℝ) ≤ q')
    {t : κ₁ → ℂ} (ht : ∀ u, t u = 0 ∨ t u = 1) {bp : B₂ → B₁}
    (hbp : ∀ x, β₁ (siteProj J N x) = bp (β₂ x)) (sgn : B₂ → ℂˣ)
    (hsgn : ∀ x, (sgn (β₂ x) : ℂ) = fermionSign J N x) (g : B₁ × s → ℂ) :
    weakenedMeanField γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b
        (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ))
        (fun v ↦ chamberSitePhase L kph qc
          ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
        (t ∘ q) *ᵥ (fun e ↦ (sgn e.1 : ℂ) * g (bp e.1, e.2)) =
      fun x ↦ fermionSign J N x.1.1 *
        (weakenedMeanField γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X₁ π₁ ψL₁ a b
          (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
          (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1) t *ᵥ g)
          (chamberProj J N x) := by
  have hE : 2 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2 + 1)) ≤ N :=
    (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3
  have hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2)) :=
    window_range_three_mul_div_two hdvd hodd hsc
  have hℓ : 0 < ℓ₁ := NeZero.pos ℓ₁
  have hσb : ∀ x x', π₂ (β₂ x) = π₂ (β₂ x') →
      Circle.toUnits (fermionSignCircle (J := J) (N := N) x) =
        Circle.toUnits (fermionSignCircle (J := J) (N := N) x') := fun x x' h ↦
    congrArg Circle.toUnits (fermionSignCircle_eq_of_isTorusBlocks hπ₁.1 hπ₂ h)
  have hz := (linkPhaseC_add_chamberSeamField_signedPullback hJ hχ 𝒜).symm
  have hψ : (fun v : (Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin (2 + 1)) ↦
        chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) (siteProj J N v.1)) =
      fun v ↦ chamberSitePhase L kph qc
        ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1 :=
    funext fun v ↦ (chamberSitePhase_pullback_add_chamberSeamField L kph hk qc αχ 𝒜 v.1).symm
  have hF : ∀ z (cf : Bool × Bool → ℂ),
      penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z
        (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) (siteProj J N v.1) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf =
      penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z
        (fun v ↦ chamberSitePhase L kph qc
          ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1) cf :=
    fun z cf ↦ (penalizedOperatorC_mul_of_block_eq γ w ρ _ hℓ hβ₂ hs₂ M Γ π₂ ψL₂ z
      (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) (siteProj J N v.1)) _ hσb
      cf).trans (congrArg (fun ψ ↦ penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂
        ψL₂ z ψ cf) hψ)
  have hR : ∀ z (cf : Bool × Bool → ℂ),
      chartPenalizedOperatorC (K := J * K) γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc
        Γ π₂ ψL₂ z
        (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) (siteProj J N v.1) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf =
      chartPenalizedOperatorC (K := J * K) γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂
        ψL₂ z (fun v ↦ chamberSitePhase L kph qc
          ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1) cf :=
    fun z cf ↦ funext fun k : Fin (2 + 1) → ZMod (J * K) ↦
      (chartPenalizedOperatorC_mul_of_block_eq γ w ρ L hβ₂ hs₂ M
      (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z
      (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) (siteProj J N v.1)) _ hσb
      cf k).trans (congrArg (fun ψ ↦ chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M
        (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z ψ cf k) hψ)
  have hS : ∀ Z₁ : Finset κ₁, IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ Z ∈ univ.filter (fun Z : Finset κ₂ ↦ Z.image q = Z₁),
        perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂
            (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) +
              chamberSeamField (J * N) αχ))
            (fun v ↦ chamberSitePhase L kph qc
              ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
            fun _ ↦ ((a * b : ℝ) : ℂ))
          (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
            (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) +
              chamberSeamField (J * N) αχ))
            (fun v ↦ chamberSitePhase L kph qc
              ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
            fun _ ↦ ((a * b : ℝ) : ℂ)) X₂ Z)
      (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁
          (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
          (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁
          (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
          (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
          fun _ ↦ ((a * b : ℝ) : ℂ)) X₁ Z₁) := fun Z₁ ↦ by
    simpa only [hz, hF, hR] using isWeightedImage_sum_perturbedPolymerKernel_penalizedOperatorC
      γ w ρ M Γ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL hN hE hwin (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
      (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
      (fun _ ↦ ((a * b : ℝ) : ℂ)) X₂ X₁ q hX Z₁
      (fun Z ↦ by
        simpa only [hz, hF, hR] using
          summable_walkProd_perturbedParametrix_of_le hϑ hP₂ hT₂ hq X₂ Z)
      (summable_walkProd_perturbedParametrix_of_le hϑ hP₁ hT₁ hq X₁ Z₁)
  have hv := Matrix.IsWeightedImage.weakenedSum_comp_of_vertex q hS ht
  have key' : ∀ u e : ℂ, e * e = 1 → u = e * u * e := fun u e he ↦ by
    linear_combination (-u) * he
  have key := smul_mul_blockLiftUnits_mulVec_comp (s := s)
    (fun v : (Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin (2 + 1)) ↦ (siteProj J N v.1, v.2))
    bp (σ := fun v ↦ Units.mk0 (fermionSign J N v.1) (fermionSign_ne_zero v.1)) hv
    (β₂ := fun v ↦ β₂ v.1) (β₁ := fun v ↦ β₁ v.1) (fun v ↦ hbp v.1)
    (fun v ↦ Units.ext (by
      simp only [Units.val_mul, Units.val_mk0, Units.val_one]
      exact fermionSign_mul_self v.1))
    (φ₂ := fun v ↦ chamberSitePhase L kph qc
      ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
    (φ₁ := fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1) sgn
    (fun v ↦ Units.ext (by
      simp only [Units.val_mul, Units.val_mk0, hsgn,
        chamberSitePhase_pullback_add_chamberSeamField L kph hk qc αχ 𝒜 v.1]
      exact key' _ _ (fermionSign_mul_self v.1))) ((a * b : ℝ) : ℂ) g
  unfold weakenedMeanField
  exact key

/-- **`Γ_k` AT A VERTEX at the chain's data of the two tori, on the walk majorants** (ROUTE NOTE:
neither theorem F nor the identification at the vertices is in the print; QED3.tex 31a47c5
l.12925–12955, l.12982–12984; eq:local-coarse-families l.7749–7751): at the data of
`weakenedMeanField_comp_mulVec_comp_chain_of_vertex_of_le`, for `t` with values in `{0, 1}`, the
weakened covariance of the cover at `t ∘ q` is the image of weight `sgn` (`sgn ∘ β₂ = σ`), along
the block map `(e, α) ↦ (bp e, α)`, of the weakened covariance of the smaller torus at `t`.
Theorem F (its symmetrized form at FBM1's penalty coefficients `blockPenaltyCoeffs a b c 0`) is
discharged on the majorants of the pieces and defects of the right and left walk expansions of
`F_0` at these data on BOTH tori (`hP₁ hT₁ hPL₁ hTL₁`, `hP₂ hT₂ hPL₂ hTL₂`). The coarse penalty
inverse is an image of weight `sgn` since `σ` is constant on the coarse blocks. WEAKER THAN THE
PRINT: the majorants on both tori are premises; aligned torus blocks; the coarse phases `ψ_L`
are free (with `hψL`); nothing off the vertices. -/
theorem isWeightedImage_weakenedCovariance_comp_chain_of_vertex_of_le [NeZero L] [NeZero ℓ₁]
    [Fintype B₁] [Finite Bc] [Fintype B₂] [Finite Bc₂] {sc K : ℕ} [NeZero K] {κ₁ κ₂ : Type*}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (X₁ : (Fin (2 + 1) → ZMod K) → Finset κ₁) (X₂ : (Fin (2 + 1) → ZMod (J * K)) → Finset κ₂)
    (q : κ₂ → κ₁) (hX : ∀ k, X₁ (siteProj J K k) = (X₂ k).image q) (a b c : ℝ)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (hN : sc * K = N) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ N) (hsc : 2 * (L * ℓ₁) < sc) (hJ : Odd J) {qc : ℝ}
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * qc * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (𝒜 : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) {kph : ℕ} (hk : L ^ kph ∣ N)
    {ϑ A q' : ℝ} (hϑ : 0 ≤ ϑ) (hq : q' < 1)
    (hP₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (2 + 1) → ZMod K,
        (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁
          (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
          (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁
          (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
          (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
          (blockPenaltyCoeffs a b c 0)) k).map (‖·‖)) : ℝ) ≤ A)
    (hT₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (2 + 1) → ZMod K,
        (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁
          (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
          (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁
          (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
          (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
          (blockPenaltyCoeffs a b c 0)) k).map (‖·‖)) : ℝ) ≤ q')
    (hPL₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (2 + 1) → ZMod K,
        (perturbedParametrixPieceLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁
          (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
          (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁
          (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
          (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
          (blockPenaltyCoeffs a b c 0)) k).map (‖·‖)) : ℝ) ≤ A)
    (hTL₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (2 + 1) → ZMod K,
        (perturbedParametrixDefectLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁
          (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
          (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁
          (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
          (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
          (blockPenaltyCoeffs a b c 0)) k).map (‖·‖)) : ℝ) ≤ q')
    (hP₂ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin (2 + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (2 + 1) → ZMod (J * K),
        (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂
          (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) +
            chamberSeamField (J * N) αχ))
          (fun v ↦ chamberSitePhase L kph qc
            ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
          (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) +
            chamberSeamField (J * N) αχ))
          (fun v ↦ chamberSitePhase L kph qc
            ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
          (blockPenaltyCoeffs a b c 0)) k).map (‖·‖)) : ℝ) ≤ A)
    (hT₂ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin (2 + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (2 + 1) → ZMod (J * K),
        (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂
          (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) +
            chamberSeamField (J * N) αχ))
          (fun v ↦ chamberSitePhase L kph qc
            ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
          (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) +
            chamberSeamField (J * N) αχ))
          (fun v ↦ chamberSitePhase L kph qc
            ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
          (blockPenaltyCoeffs a b c 0)) k).map (‖·‖)) : ℝ) ≤ q')
    (hPL₂ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin (2 + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (2 + 1) → ZMod (J * K),
        (perturbedParametrixPieceLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂
          (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) +
            chamberSeamField (J * N) αχ))
          (fun v ↦ chamberSitePhase L kph qc
            ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
          (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) +
            chamberSeamField (J * N) αχ))
          (fun v ↦ chamberSitePhase L kph qc
            ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
          (blockPenaltyCoeffs a b c 0)) k).map (‖·‖)) : ℝ) ≤ A)
    (hTL₂ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin (2 + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (2 + 1) → ZMod (J * K),
        (perturbedParametrixDefectLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂
          (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) +
            chamberSeamField (J * N) αχ))
          (fun v ↦ chamberSitePhase L kph qc
            ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
          (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) +
            chamberSeamField (J * N) αχ))
          (fun v ↦ chamberSitePhase L kph qc
            ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
          (blockPenaltyCoeffs a b c 0)) k).map (‖·‖)) : ℝ) ≤ q')
    {t : κ₁ → ℂ} (ht : ∀ u, t u = 0 ∨ t u = 1) {bp : B₂ → B₁}
    (hbp : ∀ x, β₁ (siteProj J N x) = bp (β₂ x)) (sgn : B₂ → ℂˣ)
    (hsgn : ∀ x, (sgn (β₂ x) : ℂ) = fermionSign J N x) :
    IsWeightedImage (fun e : B₂ × s ↦ (bp e.1, e.2)) (fun e ↦ (sgn e.1 : ℂ))
      (weakenedCovariance γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b c
        (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ))
        (fun v ↦ chamberSitePhase L kph qc
          ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
        (t ∘ q))
      (weakenedCovariance γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X₁ π₁ ψL₁ a b c
        (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
        (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1) t) := by
  have hE : 2 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2 + 1)) ≤ N :=
    (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3
  have hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2)) :=
    window_range_three_mul_div_two hdvd hodd hsc
  have hℓ : 0 < ℓ₁ := NeZero.pos ℓ₁
  have hσb : ∀ x x', π₂ (β₂ x) = π₂ (β₂ x') →
      Circle.toUnits (fermionSignCircle (J := J) (N := N) x) =
        Circle.toUnits (fermionSignCircle (J := J) (N := N) x') := fun x x' h ↦
    congrArg Circle.toUnits (fermionSignCircle_eq_of_isTorusBlocks hπ₁.1 hπ₂ h)
  have hz := (linkPhaseC_add_chamberSeamField_signedPullback hJ hχ 𝒜).symm
  have hψ : (fun v : (Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin (2 + 1)) ↦
        chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) (siteProj J N v.1)) =
      fun v ↦ chamberSitePhase L kph qc
        ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1 :=
    funext fun v ↦ (chamberSitePhase_pullback_add_chamberSeamField L kph hk qc αχ 𝒜 v.1).symm
  have hF : ∀ z (cf : Bool × Bool → ℂ),
      penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z
        (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) (siteProj J N v.1) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf =
      penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z
        (fun v ↦ chamberSitePhase L kph qc
          ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1) cf :=
    fun z cf ↦ (penalizedOperatorC_mul_of_block_eq γ w ρ _ hℓ hβ₂ hs₂ M Γ π₂ ψL₂ z
      (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) (siteProj J N v.1)) _ hσb
      cf).trans (congrArg (fun ψ ↦ penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂
        ψL₂ z ψ cf) hψ)
  have hR : ∀ z (cf : Bool × Bool → ℂ),
      chartPenalizedOperatorC (K := J * K) γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc
        Γ π₂ ψL₂ z
        (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) (siteProj J N v.1) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf =
      chartPenalizedOperatorC (K := J * K) γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂
        ψL₂ z (fun v ↦ chamberSitePhase L kph qc
          ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1) cf :=
    fun z cf ↦ funext fun k : Fin (2 + 1) → ZMod (J * K) ↦
      (chartPenalizedOperatorC_mul_of_block_eq γ w ρ L hβ₂ hs₂ M
      (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z
      (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) (siteProj J N v.1)) _ hσb
      cf k).trans (congrArg (fun ψ ↦ chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M
        (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z ψ cf k) hψ)
  have hS : ∀ Z₁ : Finset κ₁, IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ Z ∈ univ.filter (fun Z : Finset κ₂ ↦ Z.image q = Z₁),
        perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂
            (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) +
              chamberSeamField (J * N) αχ))
            (fun v ↦ chamberSitePhase L kph qc
              ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
            (blockPenaltyCoeffs a b c 0))
          (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
            (linkPhaseC qc ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) +
              chamberSeamField (J * N) αχ))
            (fun v ↦ chamberSitePhase L kph qc
              ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
            (blockPenaltyCoeffs a b c 0)) X₂ Z)
      (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁
          (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
          (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
          (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁
          (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
          (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
          (blockPenaltyCoeffs a b c 0)) X₁ Z₁) := fun Z₁ ↦ by
    simpa only [hz, hF, hR] using
      isWeightedImage_sum_perturbedPolymerKernelSym_penalizedOperatorC γ w ρ M Γ hβ₁ hβ₂ hs₁ hs₂
        hπ₁ hπ₂ hψL hN hE hwin (linkPhaseC qc (𝒜 + chamberSeamField N αχ))
        (fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1)
        (blockPenaltyCoeffs a b c 0) X₂ X₁ q hX Z₁
        (fun Z ↦ by
          simpa only [hz, hF, hR] using
            summable_walkProd_perturbedParametrix_of_le hϑ hP₂ hT₂ hq X₂ Z)
        (summable_walkProd_perturbedParametrix_of_le hϑ hP₁ hT₁ hq X₁ Z₁)
        (fun Z ↦ by
          simpa only [hz, hF, hR] using
            summable_walkProdLeft_perturbedParametrixLeft_of_le hϑ hPL₂ hTL₂ hq X₂ Z)
        (summable_walkProdLeft_perturbedParametrixLeft_of_le hϑ hPL₁ hTL₁ hq X₁ Z₁)
  have hv := Matrix.IsWeightedImage.weakenedSum_comp_of_vertex q hS ht
  have key' : ∀ u e : ℂ, e * e = 1 → u = e * u * e := fun u e he ↦ by
    linear_combination (-u) * he
  have hQ := isWeightedImage_smul_blockAverageUnits_mul_mul_blockLiftUnits_of_weight (s := s)
    (fun v : (Fin (2 + 1) → ZMod (J * N)) × SignedPerm (Fin (2 + 1)) ↦ (siteProj J N v.1, v.2))
    bp (σ := fun v ↦ Units.mk0 (fermionSign J N v.1) (fermionSign_ne_zero v.1)) hv
    (β₂ := fun v ↦ β₂ v.1) (β₁ := fun v ↦ β₁ v.1)
    (bijOn_chamberBlock (bijOn_siteProj_of_isTorusBlocks hβ₂ hβ₁)) (fun v ↦ hbp v.1)
    (fun e ↦ by
      obtain ⟨x, hx⟩ := hs₂ e
      exact ⟨(x, 1), hx⟩)
    (fun v ↦ Units.ext (by
      simp only [Units.val_mul, Units.val_mk0, Units.val_one]
      exact fermionSign_mul_self v.1))
    (φ₂ := fun v ↦ chamberSitePhase L kph qc
      ((fun l ↦ 𝒜 ⟨siteProj J N l.site, l.dir⟩) + chamberSeamField (J * N) αχ) v.1)
    (φ₁ := fun v ↦ chamberSitePhase L kph qc (𝒜 + chamberSeamField N αχ) v.1) sgn
    (fun v ↦ Units.ext (by
      simp only [Units.val_mul, Units.val_mk0, hsgn,
        chamberSitePhase_pullback_add_chamberSeamField L kph hk qc αχ 𝒜 v.1]
      exact key' _ _ (fermionSign_mul_self v.1))) ((a * b ^ 2 : ℝ) : ℂ)
  have hψL' : ψL₂ = fun e ↦ ψL₁ (bp e) := funext fun e ↦ by
    obtain ⟨x, rfl⟩ := hs₂ e
    rw [hψL, hbp]
  have hsgnc : ∀ e e', π₂ e = π₂ e' → (sgn e : ℂ) = sgn e' := fun e e' h ↦ by
    obtain ⟨x, rfl⟩ := hs₂ e
    obtain ⟨x', rfl⟩ := hs₂ e'
    rw [hsgn, hsgn, ← coe_fermionSignCircle, ← coe_fermionSignCircle,
      fermionSignCircle_eq_of_isTorusBlocks hπ₁.1 hπ₂ h]
  have hB : IsWeightedImage (fun e : B₂ × s ↦ (bp e.1, e.2)) (fun e ↦ (sgn e.1 : ℂ))
      (coarsePenaltyInverse ((1 : Matrix B₂ B₂ ℂ) ⊗ₖ Γ) (blockMeanUnits (s := s) π₂ ψL₂) b c 0)
      (coarsePenaltyInverse ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) (blockMeanUnits (s := s) π₁ ψL₁) b c
        0) := by
    rw [hψL']
    exact isWeightedImage_coarsePenaltyInverse_comp_of_weight (s := s) bp
      (bijOn_blockMap_of_isTorusBlocks hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hbp) ψL₁ Γ b c 0
      (fun e ↦ (sgn e : ℂ)) hsgnc
  have h := hB.add ((hB.mul hQ).mul hB)
  unfold weakenedCovariance
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] at h ⊢
  exact h

end Chain

end AbelianGauge.OddCover
