/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverShiftRowsCopyLiftProjected
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberIncomingRemainderCopyLift

/-!
# The clauses `i = 1, 2` of `hV` at the projected photon family and the incoming remainder

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13270 at `k ≥ 1`. The clauses
`i = 1, 2` of the ingredient `hV` of `map_chamberFiniteActivity_copyLift` at the projected photon
family (`Renormalization/CoverShiftRowsCopyLiftProjected`) keep four premises on the incoming
activities: `hsupp`, `hE0`, `hEZ` (`i = 1`) and `hsupp`, `hy` (`i = 2`). Here the incoming
activity is the one of the flow, the normalized remainder of an incoming family `𝓔_i` read at
the connection with the seam subtracted (`chamberActivityLogarithmOf`), and `y_i` is the mass
term; the four premises are PROVED from the theorems of
`Renormalization/ChamberIncomingRemainderCopyLift` ("Incoming agreement and coefficient locality
identify their values at `(A_i + t Z_i, 𝒞_i)` on every `X ⊆ U_i`", l.13268–13269).

* `map_copyFirstLegMap_chamberLocalInteraction_copyLift`: the local terms correspond under
  `map copyFirstLegMap` (the form on the generators of the first localization of
  `map_chamberLocalInteraction_copyLift`).
* `remainderFamily_mem_supportAlg_inr_isActivityLeg_of_extendFamily`: the remainder of an incoming
  family with admissible legs has its legs admissible for its polymer.
* **`Extraction.copyFirstAlgMap_map_inr_weakenedFirstFamily_one_chain_copyLift_incoming`**: the
  clause `i = 1` at the incoming remainder, with `hsupp`, `hE0`, `hEZ` proved.
* **`Extraction.copyFirstAlgMap_map_inr_weakenedFirstFamily_two_chain_copyLift_mass`**: the
  clause `i = 2` at the mass terms, with `hsupp`, `hy` proved.

HYPOTHESES kept in the clause `i = 1`, each the print's own: the incoming families agree on flat
polymers and lie in the activity space (legs admissible for their polymers), l.13184–13187 with
l.8612–8614; `Ỹ` flat at the margin of the agreement (l.13066–13068); the connections
`A_i ∈ R̃_k^-`, `𝒞_i ∈ 𝔛_k`, the photon fields `|Z_i|_*` at most `½ e^{-ε/2}` and `1 ≤ r₁`
(prop:rgnl-contour-domains, l.13256–13258; the print has `r₁ > 1`, l.13267); `A_i`, `𝒞_i` agree
on the links meeting `B` (l.13095–13097); `K', K'' ≥ 6`. NARROWER THAN THE PRINT, said first: the
photon family only (the projection of the top torus's own family). Nothing here is a claim about
a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm EuclideanSpace Localization
open scoped Kronecker NNReal

universe v

namespace AbelianGauge

open Extraction Polymer OddCover

/-- HYPOTHESES, said first: those of `map_chamberLocalInteraction_copyLift`.
**The local terms correspond under the signed generator map of the first localization** (QED3.tex
31a47c5, proof of thm:rgcov-step-comparison l.13268–13269, l.13276–13277): if
`map copyFirstLegMap` carries `𝓔₁(X)` to `𝓔₂(X̃)`, `X̃` the cube lift of `X`, it carries the
local term `𝓔₁(X) - [X = □] m' ⟨ψ̄, ψ⟩_□` to the local term of the top torus at `X̃`. This is
`map_chamberLocalInteraction_copyLift` read on the generators of the first localization alone:
`copyFirstAlgMap ∘ map inr = map inr ∘ map copyFirstLegMap` (`copyFirstAlgMap_map_inr`) and
`map inr` is injective (`ExteriorAlgebra.map_injective`). -/
theorem map_copyFirstLegMap_chamberLocalInteraction_copyLift {N₁ N₂ Nu₁ Nu₂ K₁ K₂ sc : ℕ}
    [NeZero sc] [NeZero K₁] [NeZero K₂] [NeZero N₁] [NeZero N₂] [NeZero Nu₁] [NeZero Nu₂]
    (hN₁ : sc * K₁ = N₁) (hN₂ : sc * K₂ = N₂) (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂) (hK : K₁ ∣ K₂)
    {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))]
    [LinearOrder (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))]
    {Bu Yt B : Finset (Fin 3 → ℤ)} (hinj : Set.InjOn (latticeProj K₁) (Yt : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B) (ν' : ℝ) (m' : ℂ)
    (E₁ : Finset (Fin 3 → ZMod K₁) →
      ExteriorAlgebra ℂ (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁) ×ₗ Fin 2 → ℂ))
    (E₂ : Finset (Fin 3 → ZMod K₂) →
      ExteriorAlgebra ℂ (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂) ×ₗ Fin 2 → ℂ))
    {X : Finset (Fin 3 → ZMod K₁)} (hX : X ⊆ Yt.image (latticeProj K₁))
    (hE : ExteriorAlgebra.map (copyFirstLegMap hN hNu Bu B sc s) (E₁ X) =
      E₂ (X.image (copyLift hK Yt))) :
    ExteriorAlgebra.map (copyFirstLegMap hN hNu Bu B sc s)
        (localInteraction (fun x : ChamberSite N₁ ↦ cubeIndex sc K₁ x.1)
          (ordinaryGen N₁ sc s (Fin 3 → ZMod Nu₁) 0)
          (ordinaryGen N₁ sc s (Fin 3 → ZMod Nu₁) 1) ν' m' E₁ X) =
      localInteraction (fun x : ChamberSite N₂ ↦ cubeIndex sc K₂ x.1)
        (ordinaryGen N₂ sc s (Fin 3 → ZMod Nu₂) 0)
        (ordinaryGen N₂ sc s (Fin 3 → ZMod Nu₂) 1) ν' m' E₂ (X.image (copyLift hK Yt)) := by
  have h := map_chamberLocalInteraction_copyLift hN₁ hN₂ hN hNu hK (Bu := Bu) hinj hB hBY ν' m'
    E₁ E₂ hX hE
  rw [copyFirstAlgMap_map_inr] at h
  have hinjr : Function.Injective (ExteriorAlgebra.map
      (LinearMap.inr ℂ (((Fin 3 → ZMod Nu₂) × s) ×ₗ Fin 2 → ℂ)
        (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂) ×ₗ Fin 2 → ℂ))) :=
    ExteriorAlgebra.map_injective ⟨LinearMap.snd ℂ _ _, rfl⟩
  exact hinjr h

/-- HYPOTHESIS, said first: `h𝓔`, the extension by zero of the incoming family `𝓔` has its legs
admissible for its polymers (the activity space, QED3.tex 31a47c5 l.8612–8614; the premise of
`isLocal_chamberActivityLogarithm`).
**The remainder of an incoming family has its legs admissible for its polymer** (QED3.tex 31a47c5
l.8612–8614 for the incoming activity, l.11584–11585 for its use): the normalized remainder
`𝓔^r(X; ζ)` of the extension of `𝓔` by zero (off the domain, and to the generators of the first
localization) lies in the subalgebra of the activity legs admissible for `X`: the counterterm is
a multiple of `1` and the mass form over `X` (`remainder_mem_supportAlg_of_mem`,
`map_extendByZero_lexMap_mem_supportAlg_image`). The form for every spinor type and every family
with admissible legs of `remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberActivitySpace`
(`Renormalization/ChamberSubvolume`, at the chamber spinors and a family of the activity
space). -/
theorem remainderFamily_mem_supportAlg_inr_isActivityLeg_of_extendFamily {N sc K : ℕ} [NeZero N]
    {s B₁ : Type*} [Fintype s] [Fintype B₁] [LinearOrder (FirstLeg N sc s B₁)]
    {dom : Set ((LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))}
    {𝓔 : Finset (Fin 3 → ZMod K) → dom → ExteriorAlgebra ℂ (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)}
    (h𝓔 : ∀ X ζ, extendFamily dom 𝓔 X ζ ∈ supportAlg ℂ
      {ξ : ActivityLeg N sc s | IsActivityLeg (ZMod.torusCast N) sc K X ξ})
    (𝒮 : Finset (Finset (Fin 3 → ZMod K))) (ν : ℝ)
    (σs : Finset (Fin 3 → ZMod K) → ChamberSite N → ℂ) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)) :
    remainderFamily (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
        (ordinaryGen N sc s B₁ 0) (ordinaryGen N sc s B₁ 1) 𝒮 ν σs 0
        (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg N sc s → FirstLeg N sc s B₁))) (extendFamily dom 𝓔 X ζ)) X ζ ∈
      supportAlg ℂ (Sum.inr '' {ξ : ActivityLeg N sc s |
        IsActivityLeg (ZMod.torusCast N) sc K X ξ}) :=
  remainder_mem_supportAlg_of_mem (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
    (ψ := ordinaryGen N sc s B₁ 0) (ψb := ordinaryGen N sc s B₁ 1) (X := X)
    (A := Sum.inr '' {ξ : ActivityLeg N sc s | IsActivityLeg (ZMod.torusCast N) sc K X ξ})
    (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩) (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩) 𝒮 ν σs _
    (map_extendByZero_lexMap_mem_supportAlg_image Sum.inr_injective (h𝓔 X ζ))

namespace Extraction

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (2 + 1) → Matrix s s ℂ)
  (w : Fin (2 + 2) → ℝ) (ρ : ℝ)

/-- HYPOTHESES, said first. The sizes, the aligned coarse blocks, the common lift and the photon
data of `copyFirstAlgMap_map_inr_weakenedFirstFamily_one_chain_copyLift_projected`, with `B` over
the cubes of the admissible set `Ũ` (`hBn`) and `X` connected. Incoming: the families `𝓔₁`, `𝓔₂`
on the domains `R̃_k × 𝔛_k` of the two tori agree on flat polymers at a margin `r ≥ 1`
(QED3.tex 31a47c5 l.13184–13187, l.13095–13097), the zero pairs lie in the domains, `Ỹ` is flat
at the margin `r` on both tori (l.13066–13068), `K', K'' ≥ 6`, and `h𝓔`: the extension by zero of
`𝓔₁` has its legs admissible for its polymers (the activity space, l.8612–8614). Contour
(prop:rgnl-contour-domains, l.13256–13258): `0 < e ≤ 1`, `ε ≥ 0`, `e^{1/4} + e^ε ≤ 1`, `1 ≤ r₁`,
`A_i ∈ R̃_k^-`, `𝒞_i ∈ 𝔛_k`, and the photon fields `Z_i` of the vertex and of its lift have
`|Z_i|_*` at most `½ e^{-ε/2}`. `hζ`: `A_i` and `𝒞_i` have equal lifts on the links meeting `B`
(l.13095–13097). No analytic premise beyond the print's domains, and no hypothesis on the
connections at `t = 1`.
**The clause `i = 1` of the ingredient `hV` at the projected photon family and the incoming
remainder of the flow** (NLM1 eq:rgnl-G2; QED3.tex 31a47c5, proof of thm:rgcov-step-comparison
l.13245–13269 at `k ≥ 1`): `copyFirstAlgMap` carries `G₂(σ₁, X)` of the smaller torus, built on
the remainder of `𝓔₁` read at the connection with the seam subtracted, to `G₂(σ₂, copyLift '' X)`
of the top torus. The premises of
`copyFirstAlgMap_map_inr_weakenedFirstFamily_one_chain_copyLift_projected` are PROVED: `hsupp` by
`remainderFamily_mem_supportAlg_inr_isActivityLeg_of_extendFamily`; `hE0` by
`map_copyFirstLegMap_incomingRemainder_copyLift` at the pairs `(A_i, 𝒞_i)` (in the domains by
`contourDomain_mem` at `t = 0`); `hEZ` by
`map_copyFirstLegMap_incomingRemainder_copyLift_contour` at `(A_i + Z_i, 𝒞_i)`, the photon fields
agreeing on the links meeting `B` by `projectedFluctuationFamily_vertex_linkLatticeProj_eq`. -/
theorem copyFirstAlgMap_map_inr_weakenedFirstFamily_one_chain_copyLift_incoming
    {L k M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] {Bc₁ Bc₂ : Type v}
    [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂] (h : K' ∣ K'')
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s
      (Fin 3 → ZMod (L * (M * K''))))]
    (hL : Odd L) (hL1 : 1 < L) (hk : 1 ≤ k) (hM : Odd M) (hK'' : Odd K'') (hLM : L ∣ M)
    (h3 : 3 * M + L ≤ L * (M * K')) (h4 : 4 * L < M)
    (π₁ : (Fin 3 → ZMod (L * (M * K'))) → Bc₁) (π₂ : (Fin 3 → ZMod (L * (M * K''))) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * L ^ k)
      (π₁ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) (L * (M * K'))))
    (hπ₂ : IsTorusBlocks (L * L ^ k)
      (π₂ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) (L * (M * K''))))
    (Γ : Matrix s s ℂ) (m q : ℝ) (hq : q ≠ 0) (a b' α : ℝ) (V V' : Matrix s s ℂ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (z₂ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ)
    (y₁ : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (y₂ : Finset (Fin 3 → ZMod (L * K'')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K''))) ×ₗ Fin 2 → ℂ))
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ)
    {Bu B Yt Yn : Finset (Fin 3 → ℤ)} {X : Finset (Fin 3 → ZMod (L * K'))}
    (hBu : Set.InjOn (latticeProj (L * (M * K'))) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse (L ^ k * M) z μ - y μ| ≤ 1) → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    (hBn : ∀ z ∈ B, latticeCoarse (L ^ k * M) z ∈ Yn)
    (hX : X ⊆ Yt.image (latticeProj (L * K'))) (hXc : X ∈ connectedPolymers (L * K'))
    (hYn : ∀ c : Fin 3 → ℤ, (∃ y ∈ Yt, ∀ μ, |c μ - y μ| ≤ 1) → c ∈ Yn)
    (hadm : ∀ y ∈ Yn, ∀ y' ∈ Yn, ∀ μ, y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    (P₀ Q : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))))
    (hP : ∀ c ∈ P₀ ∪ Q, weakeningCells L c ⊆ Yt.image (latticeProj (L * K')))
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ, cubeIndex M (L * K'') x ∈ Yn.image (latticeProj
        (L * K''))) → z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ)
    (hK'6 : 6 ≤ K') (hK''6 : 6 ≤ K'') {Md r : ℕ} {R θ e ε : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤
        ε) (hsmall : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1) (hr₁ : 1 ≤ contourRadius₁ e ε)
    {𝓔₁ : Finset (Fin 3 → ZMod (L * K')) → ↥(connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) Md
        R θ (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
        (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) → ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K')))
        (L ^ k * M) s ×ₗ Fin 2 → ℂ)}
    {𝓔₂ : Finset (Fin 3 → ZMod (L * K'')) → ↥(connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K''))
        Md R θ (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) → ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M *
        K''))) (L ^ k * M) s ×ₗ Fin 2 → ℂ)}
    (hagree : AgreeOnFlat (L ^ k * M) r 𝓔₁ 𝓔₂)
    (h0₁ : 0 ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) Md R θ (connectionThreshold e ε
        1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 *
        ε)))
    (h0₂ : 0 ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K'')) Md R θ (connectionThreshold e ε
        1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 *
        ε)))
    (hr : 1 ≤ r)
    (hflat : ∀ x ∈ Yt, ∀ y ∈ Yt, ∀ μ, |x μ - y μ| + (r : ℤ) < ((L * K' : ℕ) : ℤ) ∧ |x μ - y μ| + (r
        : ℤ) < ((L * K'' : ℕ) : ℤ))
    (h𝓔 : ∀ X ζ, extendFamily _ 𝓔₁ X ζ ∈ supportAlg ℂ {ξ : ActivityLeg (L ^ k * (L * (M * K'))) (L ^
        k * M) s | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X
        ξ})
    (ν' : ℝ)
    (hA₁ : 𝒜₁ ∈ splitGaugeDomain (L ^ k) (L * (M * K')) Md R θ ((1 - e ^ ε) * connectionThreshold e
        ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hA₂ : 𝒜₂ ∈ splitGaugeDomain (L ^ k) (L * (M * K'')) Md R θ ((1 - e ^ ε) * connectionThreshold e
        ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hC₁ : 𝒞₁ ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (hC₂ : 𝒞₂ ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (hZ₁ : IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) /
        2) ((projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k
        bE) z₁) fun i ↦ (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) (.inl i)))
    (hZ₂ : IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) /
        2) ((weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE z₂) fun i ↦ (vertex (P₀.image
        (paramCopyLift L h Yt)) + ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ)) (.inl
        i)))
    (hζ : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) → 𝒜₁
        (linkLatticeProj (L ^ k * (L * (M * K'))) l) = 𝒜₂ (linkLatticeProj (L ^ k * (L * (M * K'')))
        l) ∧ 𝒞₁ (linkLatticeProj (L ^ k * (L * (M * K'))) l) = 𝒞₂ (linkLatticeProj (L ^ k * (L * (M
        * K''))) l)) :
    copyFirstAlgMap (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h)))
        (mul_dvd_mul_left L (mul_dvd_mul_left M h)) Bu B (L ^ k * M) s (ExteriorAlgebra.map
        (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) _) (weakenedFirstFamily
        γ w ρ (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K'))) m
        Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift) π₁
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M *
        K')))) q a b' α (L ^ k) V V' (projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^
        k) L M (L * K'') M K'' k bE) z₁) (𝒜₁ + chamberSeamField (L ^ k * (L * (M * K'))) fun _ ↦
        Real.pi / q) 𝒞₁ (fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) →
        ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦ remainderFamily
        (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))) 1)
        (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k
        * (L * (M * K'))) (L ^ k * M) s → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 →
        ZMod (L * (M * K')))))) (extendFamily _ 𝓔₁ X ζ)) X (ζ.1 - (chamberSeamField (L ^ k * (L * (M
        * K'))) fun _ ↦ Real.pi / q), ζ.2)) y₁ 1 X (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)))) =
        ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K''))) × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily γ w ρ (ZMod.torusCast (L ^ k * (L * (M * K'')))) L (torusBlockIndex (L
        ^ k) (L * (M * K''))) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K'')))) L k
        ZMod.torusLift) π₂ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M *
        K'')))) L k (L * (M * K'')))) q a b' α (L ^ k) V V' (weakenedBasisFluctuation (L ^ k) L M (L
        * K'') M K'' k bE z₂) (𝒜₂ + chamberSeamField (L ^ k * (L * (M * K''))) fun _ ↦ Real.pi / q)
        𝒞₂ (fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ)) ↦ remainderFamily (fun x
        : ChamberSite (L ^ k * (L * (M * K''))) ↦ cubeIndex (L ^ k * M) (L * K'') x.1) (ordinaryGen
        (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K''))) 0) (ordinaryGen (L ^
        k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K''))) 1) (smallPolymers (L *
        K'') L) ν' (polymerLiftSign (L ^ k * M) (L * K'')) 0 (fun X ζ ↦ ExteriorAlgebra.map
        (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'')))
        (L ^ k * M) s → FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M *
        K'')))))) (extendFamily _ 𝓔₂ X ζ)) X (ζ.1 - (chamberSeamField (L ^ k * (L * (M * K''))) fun
        _ ↦ Real.pi / q), ζ.2)) y₂ 1 (X.image (copyLift (mul_dvd_mul_left L h) Yt)) (vertex
        (P₀.image (paramCopyLift L h Yt)) + ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 :
        ℂ))) := by
  have hYY : Yt ⊆ Yn := fun y hy ↦ hYn y ⟨y, hy, fun μ ↦ by
    rw [sub_self, abs_zero]
    exact zero_le_one⟩
  have hsz₁ : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  have hsz₂ : L ^ k * M * (L * K'') = L ^ k * (L * (M * K'')) := by ring
  have hLkM : 0 < L ^ k * M := Nat.pos_of_ne_zero (NeZero.ne _)
  have h5 : L ^ k * (3 * M + L) ≤ L ^ k * (L * (M * K')) := Nat.mul_le_mul_left _ h3
  have h6 : L ^ k * (3 * M + L) = 3 * (L ^ k * M) + L ^ k * L := by ring
  have h2 : 2 * (L ^ k * M) < L ^ k * (L * (M * K')) := by omega
  have hζ₀ : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), (∃ y ∈ Yt, ∀ μ, |latticeCoarse (L ^ k * M)
      l.site μ - y μ| ≤ 1) → (𝒜₁ + 𝒞₁) (linkLatticeProj (L ^ k * (L * (M * K'))) l) = (𝒜₂ + 𝒞₂)
      (linkLatticeProj (L ^ k * (L * (M * K''))) l) := fun l ⟨y, hy, hly⟩ ↦ congrArg₂ (· + ·) (hζ l
      (Or.inl (mem_coe.2 (hBY _ y hy hly)))).1 (hζ l (Or.inl (mem_coe.2 (hBY _ y hy hly)))).2
  have hZag : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
      ((projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE)
      z₁) fun i ↦ (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) (.inl i)) (linkLatticeProj (L ^ k * (L
      * (M * K'))) l) = ((weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE z₂) fun i ↦
      (vertex (P₀.image (paramCopyLift L h Yt)) + ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j
      (1 : ℂ)) (.inl i)) (linkLatticeProj (L ^ k * (L * (M * K''))) l) := fun l hl ↦
      projectedFluctuationFamily_vertex_linkLatticeProj_eq hL hL1 hk hM hK'' h hLM bE z₁ z₂ hYY hadm
      P₀ Q hP hz l (Or.imp (fun h1 ↦ hBn _ (mem_coe.1 h1)) (fun h1 ↦ hBn _ (mem_coe.1 h1)) hl)
  have ht0 : ‖(0 : ℂ)‖ ≤ contourRadius₁ e ε := by
    rw [_root_.norm_zero]
    exact zero_le_one.trans hr₁
  have hm₁ := (contourDomain_mem he he1 hε hsmall hA₁ hC₁ hZ₁ ht0).1
  have hm₂ := (contourDomain_mem he he1 hε hsmall hA₂ hC₂ hZ₂ ht0).1
  rw [zero_smul, add_zero] at hm₁ hm₂
  have hE0 : ExteriorAlgebra.map (copyFirstLegMap (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L
      (mul_dvd_mul_left M h))) (mul_dvd_mul_left L (mul_dvd_mul_left M h)) Bu B (L ^ k * M) s)
      (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L *
      K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))) 1)
      (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k *
      (L * (M * K'))) (L ^ k * M) s → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod
      (L * (M * K')))))) (extendFamily _ 𝓔₁ X ζ)) X (𝒜₁ + (chamberSeamField (L ^ k * (L * (M * K')))
      fun _ ↦ Real.pi / q) - (chamberSeamField (L ^ k * (L * (M * K'))) fun _ ↦ Real.pi / q), 𝒞₁)) =
      remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K''))) ↦ cubeIndex (L ^ k * M) (L *
      K'') x.1) (ordinaryGen (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'')))
      0) (ordinaryGen (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K''))) 1)
      (smallPolymers (L * K'') L) ν' (polymerLiftSign (L ^ k * M) (L * K'')) 0 (fun X ζ ↦
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k *
      (L * (M * K''))) (L ^ k * M) s → FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 →
      ZMod (L * (M * K'')))))) (extendFamily _ 𝓔₂ X ζ)) (X.image (copyLift (mul_dvd_mul_left L h)
      Yt)) (𝒜₂ + (chamberSeamField (L ^ k * (L * (M * K''))) fun _ ↦ Real.pi / q) -
      (chamberSeamField (L ^ k * (L * (M * K''))) fun _ ↦ Real.pi / q), 𝒞₂) := by
    rw [add_sub_cancel_right, add_sub_cancel_right]
    exact map_copyFirstLegMap_incomingRemainder_copyLift h (mul_dvd_mul_left L (mul_dvd_mul_left M
        h)) hsz₁ hsz₂ hK'6 hK''6 hagree h0₁ h0₂ hr hflat Bu hB hBY h2 ν' ⟨(𝒜₁, 𝒞₁), hm₁⟩ ⟨(𝒜₂, 𝒞₂),
        hm₂⟩ hζ hX hXc
  have hEZ : ExteriorAlgebra.map (copyFirstLegMap (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L
      (mul_dvd_mul_left M h))) (mul_dvd_mul_left L (mul_dvd_mul_left M h)) Bu B (L ^ k * M) s)
      (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L *
      K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))) 1)
      (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k *
      (L * (M * K'))) (L ^ k * M) s → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod
      (L * (M * K')))))) (extendFamily _ 𝓔₁ X ζ)) X (𝒜₁ + (chamberSeamField (L ^ k * (L * (M * K')))
      fun _ ↦ Real.pi / q) + ((projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ k) L M
      (L * K'') M K'' k bE) z₁) fun i ↦ (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) (.inl i)) -
      (chamberSeamField (L ^ k * (L * (M * K'))) fun _ ↦ Real.pi / q), 𝒞₁)) = remainderFamily (fun x
      : ChamberSite (L ^ k * (L * (M * K''))) ↦ cubeIndex (L ^ k * M) (L * K'') x.1) (ordinaryGen (L
      ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K''))) 0) (ordinaryGen (L ^ k *
      (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K''))) 1) (smallPolymers (L * K'') L)
      ν' (polymerLiftSign (L ^ k * M) (L * K'')) 0 (fun X ζ ↦ ExteriorAlgebra.map
      (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K''))) (L
      ^ k * M) s → FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M *
      K'')))))) (extendFamily _ 𝓔₂ X ζ)) (X.image (copyLift (mul_dvd_mul_left L h) Yt)) (𝒜₂ +
      (chamberSeamField (L ^ k * (L * (M * K''))) fun _ ↦ Real.pi / q) + ((weakenedBasisFluctuation
      (L ^ k) L M (L * K'') M K'' k bE z₂) fun i ↦ (vertex (P₀.image (paramCopyLift L h Yt)) + ∑ j ∈
      Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ)) (.inl i)) - (chamberSeamField (L ^ k * (L
      * (M * K''))) fun _ ↦ Real.pi / q), 𝒞₂) := by
    rw [add_right_comm 𝒜₁, add_right_comm 𝒜₂, add_sub_cancel_right, add_sub_cancel_right]
    exact map_copyFirstLegMap_incomingRemainder_copyLift_contour h (mul_dvd_mul_left L
        (mul_dvd_mul_left M h)) hsz₁ hsz₂ hK'6 hK''6 he he1 hε hsmall hr₁ hagree h0₁ h0₂ hr hflat Bu
        hB hBY h2 ν' hA₁ hA₂ hC₁ hC₂ hZ₁ hZ₂ (fun l hl ↦ ⟨(hζ l hl).1, hZag l hl, (hζ l hl).2⟩) hX
        hXc
  refine copyFirstAlgMap_map_inr_weakenedFirstFamily_one_chain_copyLift_projected γ w ρ h hL hL1 hk
      hM hK'' hLM h3 h4 π₁ π₂ hπ₁ hπ₂ Γ m q hq a b' α V V' bE z₁ z₂ _ y₁ 𝒜₁ 𝒞₁ _ y₂ 𝒜₂ 𝒞₂ hBu hB hBY
      hBBu hX hYn hadm P₀ Q hP hz hζ₀ ?_ ?_ ?_
  · exact remainderFamily_mem_supportAlg_inr_isActivityLeg_of_extendFamily h𝓔 _ _ _ X _
  · exact hE0
  · exact hEZ

/-- HYPOTHESES, said first: those of
`copyFirstAlgMap_map_inr_weakenedFirstFamily_two_chain_copyLift_projected` on the sizes, the
aligned coarse blocks, the common lift, the photon data and the connections (`h𝒜`: `A_i + 𝒞_i`
have equal lifts on the links based within one cube of `Ỹ`, QED3.tex 31a47c5 l.13095–13097). No
premise on the family `y`: it is the mass term `-[X = □] m' ⟨ψ̄, ψ⟩_□` of the flow with a common
`m'` (l.13217–13220, "so `m'` is common").
**The clause `i = 2` of the ingredient `hV` at the projected photon family and the mass terms**
(NLM1 eq:rgnl-G3; QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13267 at
`k ≥ 1`): `copyFirstAlgMap` carries `G₃(σ₁, X)` of the smaller torus to `G₃(σ₂, copyLift '' X)`
of the top torus. The premises of
`copyFirstAlgMap_map_inr_weakenedFirstFamily_two_chain_copyLift_projected` are PROVED: `hsupp`
by `localInteraction_mem_supportAlg_of_mem` (the mass form has its legs over `X`), `hy` by
`map_copyFirstLegMap_chamberLocalInteraction_copyLift` at the zero families. -/
theorem copyFirstAlgMap_map_inr_weakenedFirstFamily_two_chain_copyLift_mass
    {L k M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] {Bc₁ Bc₂ : Type v}
    [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂] (h : K' ∣ K'')
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s
      (Fin 3 → ZMod (L * (M * K''))))]
    (hL : Odd L) (hL1 : 1 < L) (hk : 1 ≤ k) (hM : Odd M) (hK'' : Odd K'') (hLM : L ∣ M)
    (h3 : 3 * M + L ≤ L * (M * K')) (h4 : 4 * L < M)
    (π₁ : (Fin 3 → ZMod (L * (M * K'))) → Bc₁) (π₂ : (Fin 3 → ZMod (L * (M * K''))) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * L ^ k)
      (π₁ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) (L * (M * K'))))
    (hπ₂ : IsTorusBlocks (L * L ^ k)
      (π₂ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) (L * (M * K''))))
    (Γ : Matrix s s ℂ) (m q : ℝ) (hq : q ≠ 0) (a b' α : ℝ) (V V' : Matrix s s ℂ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (z₂ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ)
    (E₁ : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (E₂ : Finset (Fin 3 → ZMod (L * K'')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K''))) ×ₗ Fin 2 → ℂ))
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ)
    {Bu B Yt Yn : Finset (Fin 3 → ℤ)} {X : Finset (Fin 3 → ZMod (L * K'))}
    (hBu : Set.InjOn (latticeProj (L * (M * K'))) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse (L ^ k * M) z μ - y μ| ≤ 1) → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    (hX : X ⊆ Yt.image (latticeProj (L * K')))
    (hYn : ∀ c : Fin 3 → ℤ, (∃ y ∈ Yt, ∀ μ, |c μ - y μ| ≤ 1) → c ∈ Yn)
    (hadm : ∀ y ∈ Yn, ∀ y' ∈ Yn, ∀ μ, y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    (P₀ Q : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))))
    (hP : ∀ c ∈ P₀ ∪ Q, weakeningCells L c ⊆ Yt.image (latticeProj (L * K')))
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ, cubeIndex M (L * K'') x ∈ Yn.image (latticeProj
        (L * K''))) → z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ)
    (h𝒜 : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), (∃ y ∈ Yt, ∀ μ, |latticeCoarse (L ^ k * M) l.site μ
        - y μ| ≤ 1) → (𝒜₁ + 𝒞₁) (linkLatticeProj (L ^ k * (L * (M * K'))) l) = (𝒜₂ + 𝒞₂)
        (linkLatticeProj (L ^ k * (L * (M * K''))) l))
    (ν' : ℝ) (m' : ℂ) :
    copyFirstAlgMap (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h)))
        (mul_dvd_mul_left L (mul_dvd_mul_left M h)) Bu B (L ^ k * M) s (ExteriorAlgebra.map
        (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) _) (weakenedFirstFamily
        γ w ρ (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K'))) m
        Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift) π₁
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M *
        K')))) q a b' α (L ^ k) V V' (projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^
        k) L M (L * K'') M K'' k bE) z₁) (𝒜₁ + chamberSeamField (L ^ k * (L * (M * K'))) fun _ ↦
        Real.pi / q) 𝒞₁ E₁ (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin
        3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 →
        ZMod (L * (M * K'))) 1) ν' m' 0) 2 X (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)))) =
        ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K''))) × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily γ w ρ (ZMod.torusCast (L ^ k * (L * (M * K'')))) L (torusBlockIndex (L
        ^ k) (L * (M * K''))) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K'')))) L k
        ZMod.torusLift) π₂ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M *
        K'')))) L k (L * (M * K'')))) q a b' α (L ^ k) V V' (weakenedBasisFluctuation (L ^ k) L M (L
        * K'') M K'' k bE z₂) (𝒜₂ + chamberSeamField (L ^ k * (L * (M * K''))) fun _ ↦ Real.pi / q)
        𝒞₂ E₂ (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K''))) ↦ cubeIndex (L ^ k *
        M) (L * K'') x.1) (ordinaryGen (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M
        * K''))) 0) (ordinaryGen (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M *
        K''))) 1) ν' m' 0) 2 (X.image (copyLift (mul_dvd_mul_left L h) Yt)) (vertex (P₀.image
        (paramCopyLift L h Yt)) + ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ))) := by
  have hYY : Yt ⊆ Yn := fun y hy ↦ hYn y ⟨y, hy, fun μ ↦ by
    rw [sub_self, abs_zero]
    exact zero_le_one⟩
  have hsz₁ : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  have hsz₂ : L ^ k * M * (L * K'') = L ^ k * (L * (M * K'')) := by ring
  have hadmY : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ)
      := fun y hy y' hy' μ ↦ hadm y (hYY hy) y' (hYY hy') μ
  have hinj := injOn_latticeProj_of_admissible hadmY
  refine copyFirstAlgMap_map_inr_weakenedFirstFamily_two_chain_copyLift_projected γ w ρ h hL hL1 hk
      hM hK'' hLM h3 h4 π₁ π₂ hπ₁ hπ₂ Γ m q hq a b' α V V' bE z₁ z₂ E₁ _ 𝒜₁ 𝒞₁ E₂ _ 𝒜₂ 𝒞₂ hBu hB hBY
      hBBu hX hYn hadm P₀ Q hP hz h𝒜 ?_ ?_
  · exact localInteraction_mem_supportAlg_of_mem _ ν' m' (zero_mem _) (fun a ha ↦ ⟨Sum.inl a, ha,
      rfl⟩) (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩)
  · exact map_copyFirstLegMap_chamberLocalInteraction_copyLift hsz₁ hsz₂ (mul_dvd_mul_left (L ^ k)
      (mul_dvd_mul_left L (mul_dvd_mul_left M h))) (mul_dvd_mul_left L (mul_dvd_mul_left M h))
      (mul_dvd_mul_left L h) hinj hB hBY ν' m' 0 0 hX (map_zero _)

end Extraction

end AbelianGauge
