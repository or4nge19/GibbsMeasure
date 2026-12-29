/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityCopyLiftChain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFirstFamilyCopyLiftProjected
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverShiftRowsCopyLiftIncoming
public import GibbsMeasure.Model.LatticeGauge.LargeField.TermSubstitution

/-!
# The finite activity along the common lift at the data of the flow, `hV` and `hI` discharged

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13195, l.13206–13210, l.13245–13283 at
`k ≥ 1`. `map_chamberFiniteActivity_copyLift_seam_chain`
(`Renormalization/ChamberFiniteActivityCopyLiftChain`) reduces the finite activity along the
common lift, at the phase maps of the chain, to the ingredients `hV` (the first families
`G₁, G₂, G₃`) and `hI` (the local terms). Here both are supplied at the data of the flow: the
smaller torus carries the projection of the top torus's own weakened photon family, the incoming
activity is the normalized remainder of an incoming family read at the connection with the seam
subtracted (`chamberActivityLogarithmOf`), and `y` is the mass term with a common `m'`.

* `Localization.vertex_add_sum_single_apply_eq_zero_or_eq_one`: a localization vertex
  `vertex P₀ + ∑_{j ∈ Q} e_j` with `P₀`, `Q` disjoint has its coordinates in `{0, 1}`.
* `Extraction.add_apply_eq_torusReduce_of_cubeIndex_mem_image_copyLift`: connections whose lifts
  agree on the links meeting `B` agree, in the form on the two tori, on the links of the top
  torus with an end over the cube lift of a polymer set.
* **`Extraction.map_chamberFiniteActivity_copyLift_seam_chain_projected`**: the finite activity
  along the common lift at the data of the flow, with no premise on the first families and the
  local terms.

NARROWER THAN THE PRINT, said first: the photon family only (the projection of the top torus's
own family); the connection pairs are compared on the links meeting the neighbourhood `R'`, as
for a pair and its global pullback (l.13097–13100). Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm EuclideanSpace Localization
open scoped Kronecker NNReal

universe v

namespace Localization

/-- **The vertices read by the localization have their coordinates in `{0, 1}`**: for disjoint
`P₀`, `Q`, the point `vertex P₀ + ∑_{j ∈ Q} e_j` is `1` on `P₀ ∪ Q` and `0` elsewhere (the
parameter values at which the interpolated terms of the first localization are read, QED3.tex
31a47c5 l.13246–13248: "its contained parameter cubes common values in their polydiscs, and all
others zero"): the point is the vertex of `Q ∪ P₀` (`vertex_add_sum_single`), the indicator of
`Q ∪ P₀` (`vertex_eq_indicator`, `Set.indicator_eq_zero_or_self`). -/
theorem vertex_add_sum_single_apply_eq_zero_or_eq_one {ι : Type*} [DecidableEq ι]
    {P₀ Q : Finset ι} (h : Disjoint P₀ Q) (c : ι) :
    (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) c = 0 ∨
      (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) c = 1 := by
  rw [vertex_add_sum_single h.symm, vertex_eq_indicator]
  exact Set.indicator_eq_zero_or_self _ _ c

end Localization

namespace AbelianGauge.Extraction

open OddCover Polymer

/-- HYPOTHESES, said first: the cube tori `(ℤ/L K')³`, `(ℤ/L K'')³` with `K' ∣ K''` carry cubes of
side `s_c` of the top site torus (`s_c L K'' = L^k N₂`), `N₁ ∣ N₂`; the reduction of `Ỹ` to
`(ℤ/L K')³` is injective, the sites over the cubes of `Ỹ` lie in `B`, and `X` lies in the
reduction of `Ỹ`; `hζ`: `A_i` and `𝒞_i` have equal lifts on the links meeting `B` (QED3.tex
31a47c5 l.13095–13097).
**Connections agreeing on the links meeting `B` agree on the links of the top torus with an end
over the cube lift** (QED3.tex 31a47c5 prop:rgcov-supported-rows l.13121–13124, "connections
agreeing on bonds meeting `X̃`", in the form on the two tori read by the clause `i = 0` of `hV`):
a site of the top torus whose cube lies in the cube lift of `X` is the reduction of a site of `B`
(`mem_image_of_cubeIndex_mem_image_copyLift`), so a link of the top torus with an end over the
cube lift is the reduction of a link meeting `B`, and its reduction to the smaller torus is the
reduction of the same link (`torusReduce_latticeProj`). -/
theorem add_apply_eq_torusReduce_of_cubeIndex_mem_image_copyLift {L k N₁ N₂ K' K'' sc : ℕ}
    [NeZero L] [NeZero N₁] [NeZero N₂] [NeZero K'] [NeZero K''] [NeZero sc] (h : K' ∣ K'')
    (hN : N₁ ∣ N₂) (hN₂ : sc * (L * K'') = L ^ k * N₂) {Yt B : Finset (Fin 3 → ℤ)}
    (hinj : Set.InjOn (latticeProj (L * K')) (Yt : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B) {X : Finset (Fin 3 → ZMod (L * K'))}
    (hX : X ⊆ Yt.image (latticeProj (L * K')))
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ)
    (hζ : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3),
      l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
        𝒜₁ (linkLatticeProj (L ^ k * N₁) l) = 𝒜₂ (linkLatticeProj (L ^ k * N₂) l) ∧
          𝒞₁ (linkLatticeProj (L ^ k * N₁) l) = 𝒞₂ (linkLatticeProj (L ^ k * N₂) l))
    (x : Fin 3 → ZMod (L ^ k * N₂)) (μ : Fin 3)
    (hx : cubeIndex sc (L * K'') x ∈ X.image (copyLift (mul_dvd_mul_left L h) Yt) ∨
      cubeIndex sc (L * K'') (x + ZMod.torusCast (L ^ k * N₂) (Pi.single μ 1)) ∈
        X.image (copyLift (mul_dvd_mul_left L h) Yt)) :
    (𝒜₂ + 𝒞₂) ⟨x, μ⟩ =
      (𝒜₁ + 𝒞₁) ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hN) x, μ⟩ := by
  have hmem := mem_image_of_cubeIndex_mem_image_copyLift (k := k) h hN₂ hinj hBY hX
  have hfin : ∀ z : Fin 3 → ℤ, latticeProj (L ^ k * N₂) z = x →
      (⟨z, μ⟩ : LatticeLink (Fin 3 → ℤ) (Fin 3)).Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
      (𝒜₂ + 𝒞₂) ⟨x, μ⟩ =
        (𝒜₁ + 𝒞₁) ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hN) x, μ⟩ := by
    rintro z rfl hl
    rw [torusReduce_latticeProj]
    exact (congrArg₂ (· + ·) (hζ ⟨z, μ⟩ hl).1 (hζ ⟨z, μ⟩ hl).2).symm
  rcases hx with hx | hx
  · obtain ⟨z, hz, hzx⟩ := mem_image.1 (hmem x hx)
    exact hfin z hzx (Or.inl (mem_coe.2 hz))
  · obtain ⟨z, hz, hzx⟩ := mem_image.1 (hmem _ hx)
    refine hfin (z - Pi.single μ 1) ?_ (Or.inr ?_)
    · have h1 : latticeProj (L ^ k * N₂) (z - Pi.single μ 1 + Pi.single μ 1) =
          x + Pi.single μ 1 := by
        rw [sub_add_cancel, hzx, ZMod.torusCast_single]
      rw [latticeProj_add, latticeProj_single] at h1
      exact add_right_cancel h1
    · change z - Pi.single μ 1 + Pi.single μ 1 ∈ (B : Set (Fin 3 → ℤ))
      rw [sub_add_cancel]
      exact mem_coe.2 hz

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (2 + 1) → Matrix s s ℂ)
  (w : Fin (2 + 2) → ℝ) (ρ : ℝ)

/-- HYPOTHESES, said first. Sizes: odd `L > 1`, `k ≥ 1`, odd `M`, `K''`, `K' ∣ K''`, `L ∣ M`,
`3 M + L ≤ L M K'`, `4 L < M`, `K', K'' ≥ 6` (the tori of sides `L^k L M K'` and `L^k L M K''`,
cubes of side `L^k M`, unit blocks of side `L^k`, aligned coarse blocks `π_i` of side `L L^k`).
The common lift of `map_chamberFiniteActivity_copyLift_seam_chain` at `R`, `R'`, `B_u`, `B`, with
`B` over the cubes of the admissible set `Ũ` (`hBn`) and containing the sites over the cubes at
distance at most one from `Ỹ`; `Ũ` contains the one-layer enlargement of `Ỹ` and spans with
margin `2L + 1` below the side `L K'`; `Y` lies in the reduction of `Ỹ`. Photon (QED3.tex 31a47c5
l.13246–13248): the pulled-back coordinates `z₁ ∘ ρ` agree with `z₂` over the copy of `Ũ`.
Incoming (l.13184–13187, l.13095–13097): the families `𝓔₁`, `𝓔₂` on the domains `R̃_k × 𝔛_k` of
the two tori agree on flat polymers at a margin `r ≥ 1`, the zero pairs lie in the domains, `Ỹ`
is flat at the margin `r` on both tori (l.13066–13068), and `h𝓔`: the extension by zero of `𝓔₁`
has its legs admissible for its polymers (the activity space, l.8612–8614). Contour
(prop:rgnl-contour-domains, l.13256–13258): `0 < e ≤ 1`, `ε ≥ 0`, `e^{1/4} + e^ε ≤ 1`, `1 ≤ r₁`,
`A_i ∈ R̃_k^-`, `𝒞_i ∈ 𝔛_k`, and `hZ_i`: at every parameter point with coordinates in `{0, 1}`
the photon field of each torus has `|Z_i|_*` at most `½ e^{-ε/2}`. `hζ`: `A_i` and `𝒞_i` have
equal lifts on the links meeting `R'` (l.13095–13097). No analytic premise beyond the print's
domains, and no premise on the first families or the local terms.
**The finite activity at the levels `k ≥ 1` along the common lift, at the data of the flow**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13270 with l.13276–13277):
`copyFirstAlgMap` carries the finite activity `F(Y)` of the smaller torus, built on the
projection of the top photon family, the normalized remainder of `𝓔₁` read at the connection
with the seam subtracted and the mass term of `m'`, to the finite activity `F(copyLift '' Y)` of
the top torus built on its own photon family, the remainder of `𝓔₂` and the same mass term. It is
`map_chamberFiniteActivity_copyLift_seam_chain` with its two premises PROVED: `hV` at `i = 0` by
`copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_chain_copyLift_projected` (the agreement on the
two tori by `add_apply_eq_torusReduce_of_cubeIndex_mem_image_copyLift`), at `i = 1` by
`copyFirstAlgMap_map_inr_weakenedFirstFamily_one_chain_copyLift_incoming`, at `i = 2` by
`copyFirstAlgMap_map_inr_weakenedFirstFamily_two_chain_copyLift_mass`, each at the vertices
`vertex P₀(X) + ∑_{j ∈ Q} e_j` with the cells of `P₀(X) ∪ Q` inside
`X ∪ ⋃_{c ∈ P} cells c = U ⊆ Y`; `hI` by
`map_chamberLocalInteraction_copyLift_shift_of_agreeOnFlat` at the seams, the pairs `(A_i, 𝒞_i)`
lying in the domains by `contourDomain_mem` at `t = 0`. -/
theorem map_chamberFiniteActivity_copyLift_seam_chain_projected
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
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ)
    (c' bT μT hT ν' : ℝ) (m' : ℂ)
    {R : Set (Fin 3 → ℤ)} {R' Bu B Yt Yn : Finset (Fin 3 → ℤ)}
    (hR' : Set.InjOn (latticeProj (L ^ k * (L * (M * K')))) (R' : Set (Fin 3 → ℤ)))
    (hRR' : ∀ z ∈ R, z ∈ R' ∧ ∀ ν, z + Pi.single ν 1 ∈ R')
    (hBu : Set.InjOn (latticeProj (L * (M * K'))) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
    (hBR' : ∀ z ∈ B, z ∈ R') (hcR' : ∀ bt ∈ Bu, blockCenter (L ^ k) bt ∈ R')
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    (hBBu₃ : ∀ z ∈ B, ∀ g : SignedPerm (Fin 3), latticeCoarse (L ^ k) (z + g • translationPart
        (wallReflection (Fin.last 3))) ∈ Bu)
    (hR : ∀ z, latticeCoarse (L ^ k) z ∈ Bu → z ∈ R)
    (hR₃ : ∀ z ∈ B, ∀ (g : SignedPerm (Fin 3)) ν, z + g • translationPart (wallReflection (Fin.last
        3)) - Pi.single ν 1 ∈ R)
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse (L ^ k * M) z μ - y μ| ≤ 1) → z ∈ B)
    (hBn : ∀ z ∈ B, latticeCoarse (L ^ k * M) z ∈ Yn)
    (hYn : ∀ c : Fin 3 → ℤ, (∃ y ∈ Yt, ∀ μ, |c μ - y μ| ≤ 1) → c ∈ Yn)
    (hadm : ∀ y ∈ Yn, ∀ y' ∈ Yn, ∀ μ, y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {Y : Finset (Fin 3 → ZMod (L * K'))} (hY : Y ⊆ Yt.image (latticeProj (L * K')))
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ, cubeIndex M (L * K'') x ∈ Yn.image (latticeProj
        (L * K''))) → z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ)
    (hK'6 : 6 ≤ K') (hK''6 : 6 ≤ K'') {Md r : ℕ} {Rg θ e ε : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤
        ε) (hsmall : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1) (hr₁ : 1 ≤ contourRadius₁ e ε)
    {𝓔₁ : Finset (Fin 3 → ZMod (L * K')) → ↥(connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) Md
        Rg θ (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e
        ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) → ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M *
        K'))) (L ^ k * M) s ×ₗ Fin 2 → ℂ)}
    {𝓔₂ : Finset (Fin 3 → ZMod (L * K'')) → ↥(connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K''))
        Md Rg θ (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) → ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M *
        K''))) (L ^ k * M) s ×ₗ Fin 2 → ℂ)}
    (hagree : AgreeOnFlat (L ^ k * M) r 𝓔₁ 𝓔₂)
    (h0₁ : 0 ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) Md Rg θ (connectionThreshold e ε
        1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 *
        ε)))
    (h0₂ : 0 ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K'')) Md Rg θ (connectionThreshold e
        ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3
        * ε)))
    (hr : 1 ≤ r)
    (hflat : ∀ x ∈ Yt, ∀ y ∈ Yt, ∀ μ, |x μ - y μ| + (r : ℤ) < ((L * K' : ℕ) : ℤ) ∧ |x μ - y μ| + (r
        : ℤ) < ((L * K'' : ℕ) : ℤ))
    (h𝓔 : ∀ X ζ, extendFamily _ 𝓔₁ X ζ ∈ supportAlg ℂ {ξ : ActivityLeg (L ^ k * (L * (M * K'))) (L ^
        k * M) s | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X
        ξ})
    (hA₁ : 𝒜₁ ∈ splitGaugeDomain (L ^ k) (L * (M * K')) Md Rg θ ((1 - e ^ ε) * connectionThreshold e
        ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hA₂ : 𝒜₂ ∈ splitGaugeDomain (L ^ k) (L * (M * K'')) Md Rg θ ((1 - e ^ ε) * connectionThreshold
        e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hC₁ : 𝒞₁ ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (hC₂ : 𝒞₂ ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (hZ₁ : ∀ σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ, (∀ c, σ' c = 0 ∨ σ' c = 1) →
        IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        ((projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k
        bE) z₁) σ'))
    (hZ₂ : ∀ σ' : (Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'') → ℂ, (∀ c, σ' c = 0 ∨ σ' c = 1) →
        IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        ((weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE z₂) σ'))
    (hζ : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), l.Meets (Pi.single · 1) (R' : Set (Fin 3 → ℤ)) → 𝒜₁
        (linkLatticeProj (L ^ k * (L * (M * K'))) l) = 𝒜₂ (linkLatticeProj (L ^ k * (L * (M * K'')))
        l) ∧ 𝒞₁ (linkLatticeProj (L ^ k * (L * (M * K'))) l) = 𝒞₂ (linkLatticeProj (L ^ k * (L * (M
        * K''))) l)) :
    copyFirstAlgMap (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h)))
        (mul_dvd_mul_left L (mul_dvd_mul_left M h)) Bu B (L ^ k * M) s (chamberFiniteActivity γ w ρ
        (ZMod.torusCast (L ^ k * (L * (M * K')))) (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift) π₁ (expPhaseC
        q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q a b'
        α (L ^ k) c' V V' bT μT hT ν' m' (fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M *
        K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
        remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L *
        K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K')))
        0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))) 1)
        (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k
        * (L * (M * K'))) (L ^ k * M) s → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 →
        ZMod (L * (M * K')))))) (extendFamily _ 𝓔₁ X ζ)) X (ζ.1 - (chamberSeamField (L ^ k * (L * (M
        * K'))) fun _ ↦ Real.pi / q), ζ.2)) (localInteraction (fun x : ChamberSite (L ^ k * (L * (M
        * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k *
        M) s (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K'))) 1) ν' m' 0) (connectedPolymers (L * K'))
        (projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE)
        z₁) (𝒜₁ + (chamberSeamField (L ^ k * (L * (M * K'))) fun _ ↦ Real.pi / q), 𝒞₁) Y) =
        chamberFiniteActivity γ w ρ (ZMod.torusCast (L ^ k * (L * (M * K'')))) (torusBlockIndex (L ^
        k) (L * (M * K''))) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K'')))) L k
        ZMod.torusLift) π₂ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M *
        K'')))) L k (L * (M * K'')))) q a b' α (L ^ k) c' V V' bT μT hT ν' m' (fun X (ζ :
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 →
        ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ)) ↦ remainderFamily (fun x : ChamberSite (L ^ k
        * (L * (M * K''))) ↦ cubeIndex (L ^ k * M) (L * K'') x.1) (ordinaryGen (L ^ k * (L * (M *
        K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K''))) 0) (ordinaryGen (L ^ k * (L * (M *
        K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K''))) 1) (smallPolymers (L * K'') L) ν'
        (polymerLiftSign (L ^ k * M) (L * K'')) 0 (fun X ζ ↦ ExteriorAlgebra.map
        (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'')))
        (L ^ k * M) s → FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M *
        K'')))))) (extendFamily _ 𝓔₂ X ζ)) X (ζ.1 - (chamberSeamField (L ^ k * (L * (M * K''))) fun
        _ ↦ Real.pi / q), ζ.2)) (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K''))) ↦
        cubeIndex (L ^ k * M) (L * K'') x.1) (ordinaryGen (L ^ k * (L * (M * K''))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K''))) 0) (ordinaryGen (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin
        3 → ZMod (L * (M * K''))) 1) ν' m' 0) (connectedPolymers (L * K''))
        (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE z₂) (𝒜₂ + (chamberSeamField (L ^
        k * (L * (M * K''))) fun _ ↦ Real.pi / q), 𝒞₂) (Y.image (copyLift (mul_dvd_mul_left L h)
        Yt)) := by
  obtain ⟨J, hJe⟩ := id h
  have hKJ : Odd (K' * J) := by
    rw [← hJe]
    exact hK''
  have hJ : Odd J := (Nat.odd_mul.1 hKJ).2
  have : NeZero J := ⟨fun h0 ↦ NeZero.ne K'' (by rw [hJe, h0, mul_zero])⟩
  have hN₂ : L * (M * K'') = J * (L * (M * K')) := by
    rw [hJe]
    ring
  have hLk : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hdvd : L * L ^ k ∣ L ^ k * M := by
    rw [mul_comm L (L ^ k)]
    exact mul_dvd_mul_left _ hLM
  have hodd : Odd (L ^ k * M / (L * L ^ k)) := by
    rw [mul_comm L (L ^ k), Nat.mul_div_mul_left _ _ hLk]
    have h1 : Odd (L * (M / L)) := by
      rw [Nat.mul_div_cancel' hLM]
      exact hM
    exact (Nat.odd_mul.1 h1).2
  have hN3 : 3 * (L ^ k * M) + L * L ^ k ≤ L ^ k * (L * (M * K')) := by
    rw [show 3 * (L ^ k * M) + L * L ^ k = L ^ k * (3 * M + L) by ring]
    exact Nat.mul_le_mul_left _ h3
  have hsc : 4 * (L * L ^ k) < L ^ k * M := by
    rw [show 4 * (L * L ^ k) = L ^ k * (4 * L) by ring]
    exact (Nat.mul_lt_mul_left hLk).2 h4
  have hsz₁ : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  have hsz₂ : L ^ k * M * (L * K'') = L ^ k * (L * (M * K'')) := by ring
  have hLkM : 0 < L ^ k * M := Nat.pos_of_ne_zero (NeZero.ne _)
  have h5 : L ^ k * (3 * M + L) ≤ L ^ k * (L * (M * K')) := Nat.mul_le_mul_left _ h3
  have h6 : L ^ k * (3 * M + L) = 3 * (L ^ k * M) + L ^ k * L := by ring
  have h2 : 2 * (L ^ k * M) < L ^ k * (L * (M * K')) := by omega
  have hYY : Yt ⊆ Yn := fun y hy ↦ hYn y ⟨y, hy, fun μ ↦ by
    rw [sub_self, abs_zero]
    exact zero_le_one⟩
  have hadmY : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ)
      := fun y hy y' hy' μ ↦ hadm y (hYY hy) y' (hYY hy') μ
  have hinj := injOn_latticeProj_of_admissible hadmY
  have hBY' : ∀ z, latticeCoarse (L ^ k * M) z ∈ Yt → z ∈ B := fun z hz ↦ hBY z _ hz fun μ ↦ by
    rw [sub_self, abs_zero]
    exact zero_le_one
  have hζB : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
      𝒜₁ (linkLatticeProj (L ^ k * (L * (M * K'))) l) = 𝒜₂ (linkLatticeProj (L ^ k * (L * (M *
      K''))) l) ∧ 𝒞₁ (linkLatticeProj (L ^ k * (L * (M * K'))) l) = 𝒞₂ (linkLatticeProj (L ^ k * (L
      * (M * K''))) l) := fun l hl ↦ hζ l (by
    rcases hl with h1 | h1
    · exact Or.inl (mem_coe.2 (hBR' _ (mem_coe.1 h1)))
    · exact Or.inr (mem_coe.2 (hBR' _ (mem_coe.1 h1))))
  have hζ₀ : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), (∃ y ∈ Yt, ∀ μ, |latticeCoarse (L ^ k * M)
      l.site μ - y μ| ≤ 1) → (𝒜₁ + 𝒞₁) (linkLatticeProj (L ^ k * (L * (M * K'))) l) = (𝒜₂ + 𝒞₂)
      (linkLatticeProj (L ^ k * (L * (M * K''))) l) := fun l ⟨y, hy, hly⟩ ↦ congrArg₂ (· + ·) (hζB l
      (Or.inl (mem_coe.2 (hBY _ y hy hly)))).1 (hζB l (Or.inl (mem_coe.2 (hBY _ y hy hly)))).2
  have h𝒜R : ∀ z ∈ R, ∀ ν, 𝒜₁ ⟨latticeProj (L ^ k * (L * (M * K'))) z, ν⟩ + 𝒞₁ ⟨latticeProj (L ^ k *
      (L * (M * K'))) z, ν⟩ = 𝒜₂ ⟨latticeProj (L ^ k * (L * (M * K''))) z, ν⟩ + 𝒞₂ ⟨latticeProj (L ^
      k * (L * (M * K''))) z, ν⟩ := fun z hz ν ↦ congrArg₂ (· + ·) (hζ ⟨z, ν⟩ (Or.inl (mem_coe.2
      (hRR' z hz).1))).1 (hζ ⟨z, ν⟩ (Or.inl (mem_coe.2 (hRR' z hz).1))).2
  have hzY : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ, cubeIndex M (L * K'') x ∈ Yt.image
      (latticeProj (L * K''))) → z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ := fun
      Υ hΥ ↦ hz Υ fun x hx ↦ image_subset_image hYY (hΥ x hx)
  have ht0 : ‖(0 : ℂ)‖ ≤ contourRadius₁ e ε := by
    rw [_root_.norm_zero]
    exact zero_le_one.trans hr₁
  have hm₁ := (contourDomain_mem he he1 hε hsmall hA₁ hC₁ (hZ₁ 0 fun _ ↦ Or.inl rfl) ht0).1
  have hm₂ := (contourDomain_mem he he1 hε hsmall hA₂ hC₂ (hZ₂ 0 fun _ ↦ Or.inl rfl) ht0).1
  rw [zero_smul, add_zero] at hm₁ hm₂
  refine map_chamberFiniteActivity_copyLift_seam_chain γ w ρ (L := L) (k := k) (N₁ := L * (M * K'))
      (N₂ := L * (M * K'')) (J := J) (K' := K') (K'' := K'') (sc := L ^ k * M) h (mul_dvd_mul_left L
      (mul_dvd_mul_left M h)) hJ hN₂ hsz₁ hsz₂ hdvd hodd hN3 hsc hL (dvd_mul_right L _)
      (dvd_mul_right L _) π₁ π₂ hπ₁ hπ₂ Γ m q hq a b' c' α V V' bT μT hT ν' m' _ _ _ _ _ _ 𝒜₁ 𝒞₁ 𝒜₂
      𝒞₂ hR' hRR' h𝒜R hBu hB hBR' hcR' hBBu hBBu₃ hR hR₃ hBY hadmY hY ?_ ?_ ?_ ?_
  · exact fun X ζ ↦ remainderFamily_mem_supportAlg_inr_isActivityLeg_of_extendFamily h𝓔 _ _ _ X _
  · exact fun X ↦ localInteraction_mem_supportAlg_of_mem _ ν' m' (zero_mem _) (fun a ha ↦ ⟨Sum.inl
      a, ha, rfl⟩) (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩)
  · intro U hU i X hXc hXU P hP hPU Q hQ
    have hX : X ⊆ Yt.image (latticeProj (L * K')) := hXU.trans (hU.trans hY)
    have hPc : ∀ c ∈ ({c | weakeningCells L c ⊆ X} : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 →
        ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))) ∪ Q, weakeningCells L c ⊆ Yt.image (latticeProj (L *
        K')) := fun c hc ↦ by
      rcases mem_union.1 hc with h1 | h1
      · exact ((mem_filter.1 h1).2.trans hXU).trans (hU.trans hY)
      · have hcU : weakeningCells L c ⊆ U := fun x hx ↦ by
          rw [← hPU]
          exact mem_union_right _ (mem_biUnion.2 ⟨c, hQ h1, hx⟩)
        exact hcU.trans (hU.trans hY)
    have hdisj : Disjoint ({c | weakeningCells L c ⊆ X} : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3
        → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))) Q := Finset.disjoint_left.2 fun c h1 h2 ↦
        (mem_sdiff.1 (hP (hQ h2))).2 h1
    have hdisj₂ : Disjoint (({c | weakeningCells L c ⊆ X} : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin
        3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))).image (paramCopyLift L h Yt)) (Q.image
        (paramCopyLift L h Yt)) := (Finset.disjoint_image (paramCopyLift_injective h hadmY)).2 hdisj
    have hZ₁v := hZ₁ (fun i ↦ (vertex ({c | weakeningCells L c ⊆ X} : Finset (((Fin 3 → ZMod (L *
        K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))) + ∑ j ∈ Q, Pi.single j (1 : ℂ)) (.inl
        i)) fun c ↦ vertex_add_sum_single_apply_eq_zero_or_eq_one hdisj (.inl c)
    have hZ₂v := hZ₂ (fun i ↦ (vertex (({c | weakeningCells L c ⊆ X} : Finset (((Fin 3 → ZMod (L *
        K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))).image (paramCopyLift L h Yt)) + ∑ j ∈
        Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ)) (.inl i)) fun c ↦
        vertex_add_sum_single_apply_eq_zero_or_eq_one hdisj₂ (.inl c)
    fin_cases i
    · exact copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_chain_copyLift_projected γ w ρ h hL hL1
        hk hM hK'' hLM h3 h4 π₁ π₂ hπ₁ hπ₂ Γ m q hq a b' α V V' bE z₁ z₂ _ _ 𝒜₁ 𝒞₁ _ _ 𝒜₂ 𝒞₂ hBu
        hBY' hBBu hX hadmY _ Q hPc hzY fun x μ hx ↦
        add_apply_eq_torusReduce_of_cubeIndex_mem_image_copyLift h (mul_dvd_mul_left L
        (mul_dvd_mul_left M h)) hsz₂ hinj hBY' hX 𝒜₁ 𝒞₁ 𝒜₂ 𝒞₂ hζB x μ hx
    · exact copyFirstAlgMap_map_inr_weakenedFirstFamily_one_chain_copyLift_incoming γ w ρ h hL hL1
        hk hM hK'' hLM h3 h4 π₁ π₂ hπ₁ hπ₂ Γ m q hq a b' α V V' bE z₁ z₂ _ 𝒜₁ 𝒞₁ _ 𝒜₂ 𝒞₂ hBu hB hBY
        hBBu hBn hX hXc hYn hadm _ Q hPc hz hK'6 hK''6 he he1 hε hsmall hr₁ hagree h0₁ h0₂ hr hflat
        h𝓔 ν' hA₁ hA₂ hC₁ hC₂ hZ₁v hZ₂v hζB
    · exact copyFirstAlgMap_map_inr_weakenedFirstFamily_two_chain_copyLift_mass γ w ρ h hL hL1 hk hM
        hK'' hLM h3 h4 π₁ π₂ hπ₁ hπ₂ Γ m q hq a b' α V V' bE z₁ z₂ _ 𝒜₁ 𝒞₁ _ 𝒜₂ 𝒞₂ hBu hB hBY hBBu
        hX hYn hadm _ Q hPc hz hζ₀ ν' m'
  · intro X hXc hXY
    exact map_chamberLocalInteraction_copyLift_shift_of_agreeOnFlat h (mul_dvd_mul_left L
        (mul_dvd_mul_left M h)) hsz₁ hsz₂ hK'6 hK''6 hagree h0₁ h0₂ hr hflat Bu hB hBY h2 ν' m'
        (chamberSeamField (L ^ k * (L * (M * K'))) fun _ ↦ Real.pi / q) 𝒜₁ 𝒞₁ (chamberSeamField (L ^
        k * (L * (M * K''))) fun _ ↦ Real.pi / q) 𝒜₂ 𝒞₂ hm₁ hm₂ hζB (hXY.trans hY) hXc

end AbelianGauge.Extraction
