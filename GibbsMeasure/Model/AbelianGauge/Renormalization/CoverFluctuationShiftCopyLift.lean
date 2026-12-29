/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFluctuationFieldCopyLiftAgree
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionLocality
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.FluctuationShiftIntertwine

/-!
# The shifts by `W_k^#`, `W̄_k^#` along the signed generator map at the levels `k ≥ 1`

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13270 at `k ≥ 1` ("The same rows at
`B_i(0)` identify `W_k^#`"): the ingredient `hW` of `map_chamberFiniteActivity_copyLift` (the
second localization shifts the old generators by the fluctuation fields `W_k^# = H_k^# Γ_k`,
`W̄_k^# = H̄_k^#`, NLM1 §5.2) from the entries of the fluctuation fields along the reduced covering
legs. The level-zero forms are `copySpinorMap_pairMap_eq_of_coverLegProj`
(`Renormalization/LevelZeroCommonLiftColumns`) and `levelZeroShift_copyLift_of_columns`
(`Renormalization/LevelZeroCommonLiftShift`).

* `AbelianGauge.firstActivity_map_inr`: the first activity among the old and fluctuation
  generators is the embedded first activity of the old generators.
* **`Extraction.copyUnitMap_pairMap_eq_of_coverLegProj`**: the column identity under the signed
  generator maps `copyUnitMap`, `copyFirstLegMap`, from the entries of the columns.
* **`Extraction.chamberShift_copyLift_of_columns`**: the ingredient `hW` REDUCED to the column
  identity, for incoming activities with their legs admissible for their polymers.
* `Extraction.copyUnitMap_pairMap_weakenedFluctuationField_chain_of_agree`: the column identity at
  the phase maps of the chain and the seam connections, from the agreement of the lifts.
* **`Extraction.chamberShift_chain_copyLift_of_agree`**: the ingredient `hW` at the phase maps of
  the chain, the `L^k`-blocks and the seam connections.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm EuclideanSpace Localization
open scoped Kronecker NNReal

universe v

namespace AbelianGauge

section OldGenerators

variable {B ι T M N : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype T]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- **The first activity among the old and fluctuation generators** ([NL1, §5.2]; home:
`Renormalization/FiniteActivity`, with `localize_secondFamily_map_inr_firstActivity`): the first
activity of the families `map inr ∘ Gᵢ` with the substitutions `map (id × g Y)`, which fix the
fluctuation generators, is `map inr` of the first activity of the families `Gᵢ` with the
substitutions `map (g Y)` (`map_firstActivity`, `ExteriorAlgebra.map_prodMap_id_map_inr`). -/
theorem firstActivity_map_inr (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (g : Finset B → M →ₗ[ℂ] M)
    (G : T → Finset B → (ι → ℂ) → ExteriorAlgebra ℂ M) (Y : Finset B) :
    firstActivity 𝒳 P₀ Y'
        (fun Y ↦ (ExteriorAlgebra.map (LinearMap.prodMap LinearMap.id (g Y))).toLinearMap)
        (fun i X t ↦ ExteriorAlgebra.map (LinearMap.inr ℂ N M) (G i X t)) Y =
      ExteriorAlgebra.map (LinearMap.inr ℂ N M)
        (firstActivity 𝒳 P₀ Y' (fun Y ↦ (ExteriorAlgebra.map (g Y)).toLinearMap) G Y) := by
  have h := map_firstActivity (ExteriorAlgebra.map (LinearMap.inr ℂ N M)).toLinearMap 𝒳 P₀ Y'
    (fun Y ↦ (ExteriorAlgebra.map (g Y)).toLinearMap)
    (fun Y ↦ (ExteriorAlgebra.map (LinearMap.prodMap LinearMap.id (g Y))).toLinearMap)
    (fun Y x ↦ by
      simp only [AlgHom.toLinearMap_apply]
      exact (ExteriorAlgebra.map_prodMap_id_map_inr (g Y) x).symm) G Y
  simp only [AlgHom.toLinearMap_apply] at h
  exact h.symm

end OldGenerators

end AbelianGauge

namespace AbelianGauge.Extraction

open OddCover Polymer
/-- HYPOTHESES, said first: the sizes and the common lift of
`copyFirstLegMap_pairMap_shiftRows_eq_of_coverLegProj` (`s_c K = N₁`, `N₁ ∣ N₂`,
`N_{u,1} ∣ N_{u,2}`, `2 s_c < N₁`, `B` reducing injectively and containing the sites over the cubes
at distance at most one from `Ỹ`, the polymer `X` in the reduction of `Ỹ`); `hP`, `hQ`: the
entries of the two pairs of matrices correspond at every unit label of the top torus and every
reduced covering leg over `B`, with the signs `copySign` of the copies of `B_u` (unit labels)
and of `B` (legs).
**The column identity under the signed generator maps at the levels `k ≥ 1`** (QED3.tex 31a47c5,
proof of thm:rgcov-step-comparison l.13259–13270; the form on the generators `FirstLeg` of
`copySpinorMap_pairMap_eq_of_coverLegProj`): for `v` in the span of the legs admissible for `X`,
`copyUnitMap` carries the substitution `(P₁, Q₁) v` of the smaller torus to the substitution
`(P₂, Q₂)` of `copyFirstLegMap v`. Every admissible leg is a reduced covering leg
(`exists_coverLegProj_eq_of_isActivityLeg`) and the map on its generator is
`copyFirstLegMap_single_inr_coverLegProj`. -/
theorem copyUnitMap_pairMap_eq_of_coverLegProj {N₁ N₂ Nu₁ Nu₂ sc K : ℕ}
    [NeZero N₁] [NeZero N₂] [NeZero Nu₁] [NeZero Nu₂] [NeZero sc] [NeZero K] (hN : N₁ ∣ N₂)
    (hNu : Nu₁ ∣ Nu₂) (hMK : sc * K = N₁) (Bu : Finset (Fin 3 → ℤ)) {Yt B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B) (h2 : 2 * sc < N₁)
    {s : Type*} [Fintype s] [LinearOrder (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))]
    [LinearOrder (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))] {X : Finset (Fin 3 → ZMod K)}
    (hX : X ⊆ Yt.image (latticeProj K))
    (P₁ Q₁ : Matrix ((Fin 3 → ZMod Nu₁) × s) (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁)) ℂ)
    (P₂ Q₂ : Matrix ((Fin 3 → ZMod Nu₂) × s) (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂)) ℂ)
    (hP : ∀ (u : (Fin 3 → ZMod Nu₂) × s) (lg : CoverLeg B sc s),
      copySign Nu₁ Nu₂ Bu u.1 *
          P₁ (torusReduce (Fin 3) hNu u.1, u.2) (Sum.inr (coverLegProj hB lg)) =
        copySign N₁ N₂ B (legSite (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg)) *
          P₂ u (Sum.inr (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg)))
    (hQ : ∀ (u : (Fin 3 → ZMod Nu₂) × s) (lg : CoverLeg B sc s),
      copySign Nu₁ Nu₂ Bu u.1 *
          Q₁ (torusReduce (Fin 3) hNu u.1, u.2) (Sum.inr (coverLegProj hB lg)) =
        copySign N₁ N₂ B (legSite (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg)) *
          Q₂ u (Sum.inr (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg)))
    {v : FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁) ×ₗ Fin 2 → ℂ}
    (hv : v ∈ supportSpan ℂ (Sum.inr '' {ξ : ActivityLeg N₁ sc s |
      IsActivityLeg (ZMod.torusCast N₁) sc K X ξ})) :
    copyUnitMap hNu Bu s (pairMap P₁ Q₁ v) =
      pairMap P₂ Q₂ (copyFirstLegMap hN hNu Bu B sc s v) := by
  have hsingle : ∀ g : FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁) ×ₗ Fin 2,
      (ofLex g).1 ∈ Sum.inr '' {ξ : ActivityLeg N₁ sc s |
        IsActivityLeg (ZMod.torusCast N₁) sc K X ξ} →
      ((copyUnitMap hNu Bu s).comp (pairMap P₁ Q₁) -
        (pairMap P₂ Q₂).comp (copyFirstLegMap hN hNu Bu B sc s)) (Pi.single g 1) ∈
        (⊥ : Submodule ℂ (((Fin 3 → ZMod Nu₂) × s) ×ₗ Fin 2 → ℂ)) := by
    intro g hg
    rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply,
      LinearMap.comp_apply]
    obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective g
    simp only [ofLex_toLex] at hg
    obtain ⟨ξ, hξ, rfl⟩ := hg
    obtain ⟨lg, rfl⟩ := exists_coverLegProj_eq_of_isActivityLeg hMK hB hBY hX hξ
    rw [copyFirstLegMap_single_inr_coverLegProj hN hNu Bu hB h2 lg b, map_smul]
    funext g₂
    obtain ⟨⟨u, c⟩, rfl⟩ := toLex.surjective g₂
    rw [Pi.smul_apply, smul_eq_mul]
    change copySign Nu₁ Nu₂ Bu u.1 *
      pairMap P₁ Q₁ (Pi.single (toLex (Sum.inr (coverLegProj hB lg), b)) 1)
        (toLex ((torusReduce (Fin 3) hNu u.1, u.2), c)) = _
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · rw [pairMap_single_zero_toLex_apply, pairMap_single_zero_toLex_apply]
      split_ifs
      · exact hP u lg
      · simp
    · rw [pairMap_single_one_toLex_apply, pairMap_single_one_toLex_apply]
      split_ifs
      · exact hQ u lg
      · simp
  have key := apply_mem_supportSpan _ hsingle hv
  rwa [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at key
/-- REDUCTION, premises first. `hcol`: the column identity of the fluctuation fields
`(W_k^#, W̄_k^#)` of the two tori under the signed generator maps, at every connected `X ⊆ Y`,
`Q ⊆ Y \ X` and every vector of the legs admissible for `X` (QED3.tex 31a47c5 l.13259–13270;
its instance at the phase maps of the chain is
`copyUnitMap_pairMap_weakenedFluctuationField_chain_of_agree`). `hEs`, `hys`: the incoming
activities `E`, `y` of the smaller torus are polynomials in the legs admissible for their polymers
(the activity space, NLM1 §2.2; QED3.tex 31a47c5 l.11584–11585). `hn`, `hsc`, `cube`, `hcube`,
`hβ`, `hblk`: the cube and block geometry of
`firstActivity_weakenedFirstFamily_mem_supportAlg_inr_isActivityLeg` (the blocks `β₁` are the
`L^k`-blocks, the cubes are unions of blocks, the coarse blocks `π₁` stay within three quarters
of a cube; at the chamber cubes these are `chamberCube_conditions`).
**The ingredient `hW` of `map_chamberFiniteActivity_copyLift` from the columns of `W_k^#`**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13270 at `k ≥ 1`; the form at the
levels `k ≥ 1` of `levelZeroShift_copyLift_of_columns`): both shifts fix the fluctuation
generators (`ExteriorAlgebra.map_prodMap_fluctuationShift_of_mem_adjoin`), and the first
activity and the local term of `X` lie in the subalgebra of the old generators admissible for
`X` (`firstActivity_map_inr`,
`firstActivity_weakenedFirstFamily_mem_supportAlg_inr_isActivityLeg`,
`localInteraction_mem_supportAlg_of_mem`). -/
theorem chamberShift_copyLift_of_columns {L k N₁ N₂ K' K'' sc : ℕ} [NeZero L] [NeZero N₁] [NeZero
    N₂] [NeZero K'] [NeZero K''] (h : K' ∣ K'') (hN : N₁ ∣ N₂) {s : Type*} [DecidableEq s] [Fintype
    s] {Bc₁ Bc₂ : Type*} [DecidableEq Bc₁] [DecidableEq Bc₂]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p₁ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N₁)))
    (p₂ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N₂)))
    (β₁ : (Fin 3 → ZMod (L ^ k * N₁)) → Fin 3 → ZMod N₁)
    (β₂ : (Fin 3 → ZMod (L ^ k * N₂)) → Fin 3 → ZMod N₂)
    (m : ℝ) (Γ : Matrix s s ℂ)
    (τ₁ : (CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ) →ₗ[ℂ] ((Fin 3 → ZMod (L ^ k * N₁))
        × SignedPerm (Fin 3) → ℂ))
    (τ₂ : (CubicalCell (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) 1 → ℂ) →ₗ[ℂ] ((Fin 3 → ZMod (L ^ k * N₂))
        × SignedPerm (Fin 3) → ℂ))
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (ψ₁ : (CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₁) → ℂˣ)
    (ψ₂ : (CubicalCell (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₂) → ℂˣ)
    (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    (E₁ : Finset (Fin 3 → ZMod (L * K')) → (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) → ExteriorAlgebra ℂ (FirstLeg (L ^ k *
        N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (y₁ : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 →
        ZMod N₁) ×ₗ Fin 2 → ℂ))
    (Z₁ : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) → LatticeLink (Fin 3 → ZMod (L ^ k *
        N₁)) (Fin 3) → ℂ)
    (ζ₁ : (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k
        * N₁)) (Fin 3) → ℂ))
    (ζ₂ : (LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k
        * N₂)) (Fin 3) → ℂ))
    (Bu B Yt : Finset (Fin 3 → ℤ)) (Y : Finset (Fin 3 → ZMod (L * K')))
    (hn : sc * (L * K') = L ^ k * N₁) (hsc : 0 < sc)
    (cube : (Fin 3 → ZMod N₁) → Fin 3 → ZMod (L * K'))
    (hcube : ∀ x, cube (β₁ x) = cubeIndex sc (L * K') x) (hβ : ∀ x, β₁ x = torusCoarse (L ^ k) N₁ x)
    (hblk : ∀ (v : (Fin 3 → ZMod N₁) × s) d, π₁ (β₁ d) = π₁ v.1 → ∃ d', cubeIndex sc (L * K') d' =
        cube v.1 ∧ ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc)
    (hEs : ∀ X ζ, E₁ X ζ ∈ supportAlg ℂ (Sum.inr '' {ξ | IsActivityLeg p₁ sc (L * K') X ξ}))
    (hys : ∀ X, y₁ X ∈ supportAlg ℂ (Sum.inr '' {ξ | IsActivityLeg p₁ sc (L * K') X ξ}))
    (hcol : ∀ X ∈ connectedPolymers (L * K'), X ⊆ Y → ∀ Q ⊆ Y \ X, ∀ v ∈ supportSpan ℂ (Sum.inr ''
        {ξ : ActivityLeg (L ^ k * N₁) sc s | IsActivityLeg p₁ sc (L * K') X ξ}), copyUnitMap hN Bu s
        (pairMap (weakenedFluctuationField (sc := sc) γ w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a b' α ℓ₁ c'
        (ζ₁.1 + ζ₁.2) (vertex X + ∑ j ∈ Q, Pi.single j 1)) (barWeakenedFluctuationField (sc := sc) γ
        w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a b' α ℓ₁ V V' (ζ₁.1 + ζ₁.2) (vertex X + ∑ j ∈ Q, Pi.single j 1))
        v) = pairMap (weakenedFluctuationField (sc := sc) γ w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a b' α ℓ₁ c'
        (ζ₂.1 + ζ₂.2) (vertex (X.image (copyLift (mul_dvd_mul_left L h) Yt)) + ∑ j ∈ Q.image
        (copyLift (mul_dvd_mul_left L h) Yt), Pi.single j 1)) (barWeakenedFluctuationField (sc :=
        sc) γ w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a b' α ℓ₁ V V' (ζ₂.1 + ζ₂.2) (vertex (X.image (copyLift
        (mul_dvd_mul_left L h) Yt)) + ∑ j ∈ Q.image (copyLift (mul_dvd_mul_left L h) Yt), Pi.single
        j 1)) (copyFirstLegMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s v)) :
    let Φ := copyFirstAlgMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s
    let f := copyLift (mul_dvd_mul_left L h) Yt
    let P₁ := fun X : Finset (Fin 3 → ZMod (L * K')) ↦ ({c | weakeningCells L c ⊆ X} : Finset (((Fin
        3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))))
    let sub₁ := fun Y ↦ (ExteriorAlgebra.map (LinearMap.prodMap (LinearMap.id : ((((Fin 3 → ZMod N₁)
        × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _)) (reconstructionSubstitutionMap p₁ γ w ρ V V' {x | cubeIndex sc
        (L * K') x ∈ Y} bT μT hT q (fun c ↦ (ζ₁.1 + ζ₁.2) (LatticeLink.equivCubicalCell.symm
        c))))).toLinearMap
    let G₁ := fun i X t ↦ ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 →
        ℂ) _) (weakenedFirstFamily γ w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a b' α ℓ₁ V V' Z₁ ζ₁.1 ζ₁.2 E₁ y₁ i
        X t)
    let W₁ := fun s'' ↦ (fluctuationShift (pairMap (weakenedFluctuationField (sc := sc) γ w ρ p₁ L
        β₁ m Γ τ₁ π₁ ψ₁ q a b' α ℓ₁ c' (ζ₁.1 + ζ₁.2) s'') (barWeakenedFluctuationField (sc := sc) γ
        w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a b' α ℓ₁ V V' (ζ₁.1 + ζ₁.2) s''))).toLinearMap
    let W₂ := fun s'' ↦ (fluctuationShift (pairMap (weakenedFluctuationField (sc := sc) γ w ρ p₂ L
        β₂ m Γ τ₂ π₂ ψ₂ q a b' α ℓ₁ c' (ζ₂.1 + ζ₂.2) s'') (barWeakenedFluctuationField (sc := sc) γ
        w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a b' α ℓ₁ V V' (ζ₂.1 + ζ₂.2) s''))).toLinearMap
    let I₁ := fun X ↦ ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) _)
        (localInteraction (fun x : ChamberSite (L ^ k * N₁) ↦ cubeIndex sc (L * K') x.1)
        (ordinaryGen (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) 0) (ordinaryGen (L ^ k * N₁) sc s (Fin 3 →
        ZMod N₁) 1) ν' m' (fun X ↦ E₁ X ζ₁) X)
    ∀ X ∈ connectedPolymers (L * K'), X ⊆ Y → ∀ Q ⊆ Y \ X, ∀ x ∈
        ({firstActivity (connectedPolymers (L * K')) P₁
            (fun X P ↦ X ∪ P.biUnion (weakeningCells L)) sub₁ G₁ X, I₁ X} : Set _), Φ (W₁
        (vertex X + ∑ j ∈ Q, Pi.single j 1) x) = W₂ (vertex (X.image f) + ∑ j ∈ Q.image f, Pi.single
        j 1) (Φ x) := by
  dsimp only [AlgHom.toLinearMap_apply]
  intro X hX hXY Q hQ x hx
  have hmem : x ∈ Algebra.adjoin ℂ
      (Set.range (fun u ↦ ι ℂ (LinearMap.inl ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ)
          (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ) u)) ∪
        (fun v ↦ ι ℂ (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ)
          (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ) v)) ''
          (supportSpan ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s |
            IsActivityLeg p₁ sc (L * K') X ξ} :
              Set (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))) :
            Set (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))) := by
    rcases hx with rfl | rfl
    · rw [firstActivity_map_inr]
      exact map_inr_mem_adjoin (firstActivity_weakenedFirstFamily_mem_supportAlg_inr_isActivityLeg
        γ w ρ p₁ β₁ m Γ τ₁ π₁ ψ₁ q a b' α ℓ₁ hn hsc cube hcube hβ hblk V V' bT μT hT _ Z₁ ζ₁.1 ζ₁.2
        hEs hys (connectedPolymers (L * K')) X)
    · exact map_inr_mem_adjoin (localInteraction_mem_supportAlg_of_mem _ ν' m' (hEs X ζ₁)
        (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩) (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩))
  exact map_prodMap_fluctuationShift_of_mem_adjoin _ _ _ _
    (fun v hv ↦ hcol X hX hXY Q hQ v hv) hmem

section Chain

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (2 + 1) → Matrix s s ℂ)
  (w : Fin (2 + 2) → ℝ) (ρ : ℝ)
/-- HYPOTHESES, said first: those of
`copySign_mul_evalMatrix_weakenedMeanField_mul_weakenedCovariance_coverLegProj_of_agree` (the
sizes, the common lift with `B` over the cubes at distance at most one from `Ỹ`, `P̃ ⊆ Ỹ`, the
parameters vanishing off the reductions of `P̃` and agreeing along the lift), a polymer `X` in
the reduction of `Ỹ`, and `h0`: the seam-free connections `A_i + 𝒞_i` have equal lifts on the
links based within one cube of `Ỹ` (QED3.tex 31a47c5 l.13095–13097). No analytic premise.
**The column identity of `(W_k^#, W̄_k^#)` at the phase maps of the chain and the seam
connections** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13270 at `k ≥ 1`,
"The same rows at `B_i(0)` identify `W_k^#`"): for `v` in the span of the legs admissible for
`X`, `copyUnitMap` carries the substitution by the fluctuation fields of the smaller torus at
`(A₁ + A_χ) + 𝒞₁` and `t₁` to that of the top torus at `(A₂ + A_χ) + 𝒞₂` and `t₂`, at
`copyFirstLegMap v` (`copyUnitMap_pairMap_eq_of_coverLegProj` with the entries of `H^# Γ` and of
`H̄^#` along the reduced covering legs). -/
theorem copyUnitMap_pairMap_weakenedFluctuationField_chain_of_agree {L k N₁ N₂ J K₁ K₂ sc : ℕ}
    [NeZero L] [NeZero N₁] [NeZero N₂] [NeZero J] [NeZero K₁] [NeZero K₂] [NeZero sc]
    {Bc₁ Bc₂ : Type v} [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))]
    (hN : N₁ ∣ N₂) (hJ : Odd J) (hN₂ : N₂ = J * N₁) (hK₁ : sc * K₁ = L ^ k * N₁) (hK₂ : sc * K₂ = L
        ^ k * N₂) (hdvd : L * L ^ k ∣ sc) (hodd : Odd (sc / (L * L ^ k))) (hN3 : 3 * sc + L * L ^ k
        ≤ L ^ k * N₁) (hsc : 4 * (L * L ^ k) < sc) (hL : Odd L) (hLN₁ : L ∣ N₁) (hLN₂ : L ∣ N₂)
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * L ^ k) (π₁ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₁))
    (hπ₂ : IsTorusBlocks (L * L ^ k) (π₂ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₂))
    (Γ : Matrix s s ℂ) (m q : ℝ) (hq : q ≠ 0) (a b' c' α : ℝ) (V V' : Matrix s s ℂ)
    {Bu B Yt Pt : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu) (hPt : Pt ⊆ Yt)
    (hYt : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, |y μ - y' μ| + 2 ≤ (K₁ : ℤ))
    {X : Finset (Fin 3 → ZMod K₁)} (hX : X ⊆ Yt.image (latticeProj K₁))
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod
        (L ^ k * N₂)) (Fin 3) → ℂ)
    (h0 : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), (∃ y ∈ Yt, ∀ μ, |latticeCoarse sc l.site μ - y μ| ≤
        1) → (𝒜₁ + 𝒞₁) (linkLatticeProj (L ^ k * N₁) l) = (𝒜₂ + 𝒞₂) (linkLatticeProj (L ^ k * N₂)
        l))
    {t₁ : (Fin 3 → ZMod K₁) → ℂ} {t₂ : (Fin 3 → ZMod K₂) → ℂ}
    (ht₁ : ∀ a, a ∉ Pt.image (latticeProj K₁) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ Pt.image (latticeProj K₂) → t₂ a = 0)
    (ht : ∀ p ∈ Pt, t₁ (latticeProj K₁ p) = t₂ (latticeProj K₂ p))
    {v : FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ}
    (hv : v ∈ supportSpan ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s | IsActivityLeg
        (ZMod.torusCast (L ^ k * N₁)) sc K₁ X ξ})) :
    copyUnitMap hN Bu s (pairMap (weakenedFluctuationField (sc := sc) γ w ρ (ZMod.torusCast (L ^ k *
        N₁)) L (torusBlockIndex (L ^ k) N₁) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k
        ZMod.torusLift) π₁ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₁)) L k N₁)) q
        a b' α (L ^ k) c' (𝒜₁ + (chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) + 𝒞₁) t₁)
        (barWeakenedFluctuationField (sc := sc) γ w ρ (ZMod.torusCast (L ^ k * N₁)) L
        (torusBlockIndex (L ^ k) N₁) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k
        ZMod.torusLift) π₁ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₁)) L k N₁)) q
        a b' α (L ^ k) V V' (𝒜₁ + (chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) + 𝒞₁) t₁) v) =
        pairMap (weakenedFluctuationField (sc := sc) γ w ρ (ZMod.torusCast (L ^ k * N₂)) L
        (torusBlockIndex (L ^ k) N₂) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * N₂)) L k
        ZMod.torusLift) π₂ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₂)) L k N₂)) q
        a b' α (L ^ k) c' (𝒜₂ + (chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) + 𝒞₂) t₂)
        (barWeakenedFluctuationField (sc := sc) γ w ρ (ZMod.torusCast (L ^ k * N₂)) L
        (torusBlockIndex (L ^ k) N₂) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * N₂)) L k
        ZMod.torusLift) π₂ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₂)) L k N₂)) q
        a b' α (L ^ k) V V' (𝒜₂ + (chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) + 𝒞₂) t₂)
        (copyFirstLegMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s v) := by
  have hsc0 : 0 < sc := NeZero.pos sc
  have h2 : 2 * sc < L ^ k * N₁ := lt_of_lt_of_le (by omega) ((Nat.le_add_right (3 * sc) (L * L ^
      k)).trans hN3)
  have hE := copySign_mul_evalMatrix_weakenedMeanField_mul_weakenedCovariance_coverLegProj_of_agree
      γ w ρ hN hJ hN₂ hK₁ hK₂ hdvd hodd hN3 hsc hL hLN₁ hLN₂ π₁ π₂ hπ₁ hπ₂ Γ (m + ρ / 2 * ∑ i, w i)
      q hq a b' c' α hBu hB hBY hBBu hPt hYt (𝒜₁ + 𝒞₁) (𝒜₂ + 𝒞₂) h0 ht₁ ht₂ ht
  have hEb := (copySign_mul_evalMatrix_weakenedMeanField_coverLegProj_of_agree γ w ρ hN hJ hN₂ hK₁
      hK₂ hdvd hodd hN3 hsc hL hLN₁ hLN₂ π₁ π₂ hπ₁ hπ₂ Γ (m + ρ / 2 * ∑ i, w i) q hq a b' α hBu hB
      hBY hBBu hPt hYt (𝒜₁ + 𝒞₁) (𝒜₂ + 𝒞₂) h0 ht₁ ht₂ ht).2 V V'
  have e₁ : 𝒜₁ + 𝒞₁ + chamberSeamField (L ^ k * N₁) (fun _ ↦ Real.pi / q) = 𝒜₁ + chamberSeamField (L
      ^ k * N₁) (fun _ ↦ Real.pi / q) + 𝒞₁ := add_right_comm _ _ _
  have e₂ : 𝒜₂ + 𝒞₂ + chamberSeamField (L ^ k * N₂) (fun _ ↦ Real.pi / q) = 𝒜₂ + chamberSeamField (L
      ^ k * N₂) (fun _ ↦ Real.pi / q) + 𝒞₂ := add_right_comm _ _ _
  rw [e₁, e₂] at hE hEb
  refine copyUnitMap_pairMap_eq_of_coverLegProj (mul_dvd_mul_left (L ^ k) hN) hN hK₁ Bu hB hBY h2 hX
      _ _ _ _ (fun u lg ↦ ?_) (fun u lg ↦ ?_) hv
  · simp only [weakenedFluctuationField, fromCols_apply_inr]
    exact hE u lg
  · simp only [barWeakenedFluctuationField, fromCols_apply_inr]
    exact hEb u lg

/-- HYPOTHESES, said first. The sizes and the common lift of
`copyUnitMap_pairMap_weakenedFluctuationField_chain_of_agree` at the cube tori `(ℤ/L K')³`,
`(ℤ/L K'')³`, a polymer set `Y` in the reduction of `Ỹ`; `h0`: the seam-free connections
`A_i + 𝒞_i` have equal lifts on the links based within one cube of `Ỹ` (QED3.tex 31a47c5
l.13095–13097). `hEs`, `hys`: the incoming activities `E`, `y` of the smaller torus are
polynomials in the legs admissible for their polymers (the activity space, NLM1 §2.2; QED3.tex
31a47c5 l.11584–11585). `cube`, `hcube`, `hblk`: the cubes are unions of the `L^k`-blocks and
the coarse blocks `π₁` stay within three quarters of a cube (the geometry of
`firstActivity_weakenedFirstFamily_mem_supportAlg_inr_isActivityLeg`; at the chamber cubes
`chamberCube_conditions`). No analytic premise.
**The ingredient `hW` of `map_chamberFiniteActivity_copyLift` at the phase maps of the chain,
the `L^k`-blocks and the seam connections** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13259–13270 at `k ≥ 1`): for every connected `X ⊆ Y`, `Q ⊆ Y \ X`
and `x` the first activity or the local term of `X`, `copyFirstAlgMap` carries the shift of `x`
by `(W_k^#, W̄_k^#)` of the smaller torus at the indicator parameters `vertex X + ∑_{j ∈ Q} e_j`
to the shift of `copyFirstAlgMap x` by those of the top torus at the lifted parameters
(`chamberShift_copyLift_of_columns` with the column identity
`copyUnitMap_pairMap_weakenedFluctuationField_chain_of_agree` at the indicator parameters, which
vanish off `X ∪ Q` and agree along the cube lift). -/
theorem chamberShift_chain_copyLift_of_agree {L k N₁ N₂ J K' K'' sc : ℕ} [NeZero L] [NeZero N₁]
    [NeZero N₂] [NeZero J] [NeZero K'] [NeZero K''] [NeZero sc]
    {Bc₁ Bc₂ : Type v} [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))]
    (h : K' ∣ K'')
    (hN : N₁ ∣ N₂) (hJ : Odd J) (hN₂ : N₂ = J * N₁) (hK₁ : sc * (L * K') = L ^ k * N₁) (hK₂ : sc *
        (L * K'') = L ^ k * N₂) (hdvd : L * L ^ k ∣ sc) (hodd : Odd (sc / (L * L ^ k))) (hN3 : 3 *
        sc + L * L ^ k ≤ L ^ k * N₁) (hsc : 4 * (L * L ^ k) < sc) (hL : Odd L) (hLN₁ : L ∣ N₁) (hLN₂
        : L ∣ N₂)
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * L ^ k) (π₁ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₁))
    (hπ₂ : IsTorusBlocks (L * L ^ k) (π₂ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₂))
    (Γ : Matrix s s ℂ) (m q : ℝ) (hq : q ≠ 0) (a b' c' α : ℝ) (V V' : Matrix s s ℂ)
    (bT μT hT ν' : ℝ) (m' : ℂ)
    (E₁ : Finset (Fin 3 → ZMod (L * K')) → (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) → ExteriorAlgebra ℂ (FirstLeg (L ^ k *
        N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (y₁ : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 →
        ZMod N₁) ×ₗ Fin 2 → ℂ))
    (Z₁ : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) → LatticeLink (Fin 3 → ZMod (L ^ k *
        N₁)) (Fin 3) → ℂ)
    {Bu B Yt : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    (hYt : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, |y μ - y' μ| + 2 ≤ ((L * K' : ℕ) : ℤ))
    {Y : Finset (Fin 3 → ZMod (L * K'))} (hY : Y ⊆ Yt.image (latticeProj (L * K')))
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod
        (L ^ k * N₂)) (Fin 3) → ℂ)
    (h0 : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), (∃ y ∈ Yt, ∀ μ, |latticeCoarse sc l.site μ - y μ| ≤
        1) → (𝒜₁ + 𝒞₁) (linkLatticeProj (L ^ k * N₁) l) = (𝒜₂ + 𝒞₂) (linkLatticeProj (L ^ k * N₂)
        l))
    (cube : (Fin 3 → ZMod N₁) → Fin 3 → ZMod (L * K'))
    (hcube : ∀ x : Fin 3 → ZMod (L ^ k * N₁), cube (torusBlockIndex (L ^ k) N₁ x) = cubeIndex sc (L
        * K') x)
    (hblk : ∀ (v : (Fin 3 → ZMod N₁) × s) (d : Fin 3 → ZMod (L ^ k * N₁)), π₁ (torusBlockIndex (L ^
        k) N₁ d) = π₁ v.1 → ∃ d' : Fin 3 → ZMod (L ^ k * N₁), cubeIndex sc (L * K') d' = cube v.1 ∧
        ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc)
    (hEs : ∀ X ζ, E₁ X ζ ∈ supportAlg ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s |
        IsActivityLeg (ZMod.torusCast (L ^ k * N₁)) sc (L * K') X ξ}))
    (hys : ∀ X, y₁ X ∈ supportAlg ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s | IsActivityLeg
        (ZMod.torusCast (L ^ k * N₁)) sc (L * K') X ξ})) :
    let ζ₁ := (𝒜₁ + (chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q), 𝒞₁)
    let ζ₂ := (𝒜₂ + (chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q), 𝒞₂)
    let Φ := copyFirstAlgMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s
    let f := copyLift (mul_dvd_mul_left L h) Yt
    let P₁ := fun X : Finset (Fin 3 → ZMod (L * K')) ↦ ({c | weakeningCells L c ⊆ X} : Finset (((Fin
        3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))))
    let sub₁ := fun Y ↦ (ExteriorAlgebra.map (LinearMap.prodMap (LinearMap.id : ((((Fin 3 → ZMod N₁)
        × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _)) (reconstructionSubstitutionMap (ZMod.torusCast (L ^ k * N₁)) γ
        w ρ V V' {x | cubeIndex sc (L * K') x ∈ Y} bT μT hT q (fun c ↦ (ζ₁.1 + ζ₁.2)
        (LatticeLink.equivCubicalCell.symm c))))).toLinearMap
    let G₁ := fun i X t ↦ ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 →
        ℂ) _) (weakenedFirstFamily γ w ρ (ZMod.torusCast (L ^ k * N₁)) L (torusBlockIndex (L ^ k)
        N₁) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k ZMod.torusLift) π₁ (expPhaseC q
        (coarseTransportMap (ZMod.torusCast (L ^ k * N₁)) L k N₁)) q a b' α (L ^ k) V V' Z₁ ζ₁.1
        ζ₁.2 E₁ y₁ i X t)
    let W₁ := fun s'' ↦ (fluctuationShift (pairMap (weakenedFluctuationField (sc := sc) γ w ρ
        (ZMod.torusCast (L ^ k * N₁)) L (torusBlockIndex (L ^ k) N₁) m Γ (nestedPhaseMap
        (ZMod.torusCast (L ^ k * N₁)) L k ZMod.torusLift) π₁ (expPhaseC q (coarseTransportMap
        (ZMod.torusCast (L ^ k * N₁)) L k N₁)) q a b' α (L ^ k) c' (ζ₁.1 + ζ₁.2) s'')
        (barWeakenedFluctuationField (sc := sc) γ w ρ (ZMod.torusCast (L ^ k * N₁)) L
        (torusBlockIndex (L ^ k) N₁) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k
        ZMod.torusLift) π₁ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₁)) L k N₁)) q
        a b' α (L ^ k) V V' (ζ₁.1 + ζ₁.2) s''))).toLinearMap
    let W₂ := fun s'' ↦ (fluctuationShift (pairMap (weakenedFluctuationField (sc := sc) γ w ρ
        (ZMod.torusCast (L ^ k * N₂)) L (torusBlockIndex (L ^ k) N₂) m Γ (nestedPhaseMap
        (ZMod.torusCast (L ^ k * N₂)) L k ZMod.torusLift) π₂ (expPhaseC q (coarseTransportMap
        (ZMod.torusCast (L ^ k * N₂)) L k N₂)) q a b' α (L ^ k) c' (ζ₂.1 + ζ₂.2) s'')
        (barWeakenedFluctuationField (sc := sc) γ w ρ (ZMod.torusCast (L ^ k * N₂)) L
        (torusBlockIndex (L ^ k) N₂) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * N₂)) L k
        ZMod.torusLift) π₂ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₂)) L k N₂)) q
        a b' α (L ^ k) V V' (ζ₂.1 + ζ₂.2) s''))).toLinearMap
    let I₁ := fun X ↦ ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) _)
        (localInteraction (fun x : ChamberSite (L ^ k * N₁) ↦ cubeIndex sc (L * K') x.1)
        (ordinaryGen (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) 0) (ordinaryGen (L ^ k * N₁) sc s (Fin 3 →
        ZMod N₁) 1) ν' m' (fun X ↦ E₁ X ζ₁) X)
    ∀ X ∈ connectedPolymers (L * K'), X ⊆ Y → ∀ Q ⊆ Y \ X, ∀ x ∈
        ({firstActivity (connectedPolymers (L * K')) P₁
            (fun X P ↦ X ∪ P.biUnion (weakeningCells L)) sub₁ G₁ X, I₁ X} : Set _), Φ (W₁
        (vertex X + ∑ j ∈ Q, Pi.single j 1) x) = W₂ (vertex (X.image f) + ∑ j ∈ Q.image f, Pi.single
        j 1) (Φ x) := by
  have hinj : Set.InjOn (latticeProj (L * K')) (Yt : Set (Fin 3 → ℤ)) :=
    injOn_latticeProj_of_abs_sub_lt fun z hz z' hz' μ ↦ by
      have h1 := hYt z (mem_coe.1 hz) z' (mem_coe.1 hz') μ
      linarith
  refine chamberShift_copyLift_of_columns h hN γ w ρ (ZMod.torusCast (L ^ k * N₁)) (ZMod.torusCast
      (L ^ k * N₂)) (torusBlockIndex (L ^ k) N₁) (torusBlockIndex (L ^ k) N₂) m Γ (nestedPhaseMap
      (ZMod.torusCast (L ^ k * N₁)) L k ZMod.torusLift) (nestedPhaseMap (ZMod.torusCast (L ^ k *
      N₂)) L k ZMod.torusLift) π₁ π₂ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₁))
      L k N₁)) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₂)) L k N₂)) q a b' α (L ^
      k) c' V V' bT μT hT ν' m' E₁ y₁ Z₁ (𝒜₁ + (chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q),
      𝒞₁) (𝒜₂ + (chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q), 𝒞₂) Bu B Yt Y hK₁ (NeZero.pos
      sc) cube hcube (fun _ ↦ rfl) hblk hEs hys ?_
  intro X _ hXY Q hQ v hv
  have hXQ : X ∪ Q ⊆ Yt.image (latticeProj (L * K')) :=
    (union_subset hXY (hQ.trans sdiff_subset)).trans hY
  obtain ⟨P, hPY, hPmem⟩ : ∃ P : Finset (Fin 3 → ℤ), P ⊆ Yt ∧
      ∀ y ∈ Yt, (y ∈ P ↔ latticeProj (L * K') y ∈ X ∪ Q) :=
    ⟨Yt.filter fun y ↦ latticeProj (L * K') y ∈ X ∪ Q, filter_subset _ _,
      fun y hy ↦ by simp [hy]⟩
  have hcl : ∀ c ∈ X ∪ Q, ∃ y ∈ P, latticeProj (L * K') y = c := fun c hc ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (hXQ hc)
    exact ⟨y, (hPmem y hy).2 hc, rfl⟩
  have ht₁ : ∀ a, a ∉ P.image (latticeProj (L * K')) →
      (vertex X + ∑ j ∈ Q, Pi.single j (1 : ℂ)) a = 0 := fun a ha ↦
    vertex_add_sum_single_apply_eq_zero fun hmem ↦ ha (by
      obtain ⟨y, hy, rfl⟩ := hcl a hmem
      exact mem_image_of_mem _ hy)
  have hcopy : ∀ y ∈ Yt, copyLift (mul_dvd_mul_left L h) Yt (latticeProj (L * K') y) =
      latticeProj (L * K'') y := fun y hy ↦
    copyLift_latticeProj (mul_dvd_mul_left L h) hinj hy
  have ht₂ : ∀ a, a ∉ P.image (latticeProj (L * K'')) →
      (vertex (X.image (copyLift (mul_dvd_mul_left L h) Yt)) +
        ∑ j ∈ Q.image (copyLift (mul_dvd_mul_left L h) Yt), Pi.single j (1 : ℂ)) a = 0 :=
    fun a ha ↦ vertex_add_sum_single_apply_eq_zero fun hmem ↦ ha (by
      rw [← image_union] at hmem
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hmem
      obtain ⟨y, hy, rfl⟩ := hcl c hc
      rw [hcopy y (hPY hy)]
      exact mem_image_of_mem _ hy)
  have ht : ∀ p ∈ P, (vertex X + ∑ j ∈ Q, Pi.single j (1 : ℂ)) (latticeProj (L * K') p) =
      (vertex (X.image (copyLift (mul_dvd_mul_left L h) Yt)) +
        ∑ j ∈ Q.image (copyLift (mul_dvd_mul_left L h) Yt), Pi.single j (1 : ℂ))
        (latticeProj (L * K'') p) := fun p hp ↦ by
    rw [← hcopy p (hPY hp), vertex_image_add_sum_single_image_apply
      (copyLift_injective (mul_dvd_mul_left L h) Yt)]
  exact copyUnitMap_pairMap_weakenedFluctuationField_chain_of_agree γ w ρ hN hJ hN₂ hK₁ hK₂ hdvd
      hodd hN3 hsc hL hLN₁ hLN₂ π₁ π₂ hπ₁ hπ₂ Γ m q hq a b' c' α V V' hBu hB hBY hBBu hPY hYt
      (hXY.trans hY) 𝒜₁ 𝒞₁ 𝒜₂ 𝒞₂ h0 ht₁ ht₂ ht hv

end Chain

end AbelianGauge.Extraction
