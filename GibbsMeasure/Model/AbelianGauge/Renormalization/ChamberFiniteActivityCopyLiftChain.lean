/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFluctuationShiftCopyLift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverSubstitutionCopyLift

/-!
# The finite activity along the common lift at the phase maps of the chain, `hW` discharged

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13195, l.13206–13210, l.13245–13283 at
`k ≥ 1`. `map_chamberFiniteActivity_copyLift_seam` (`Renormalization/CoverSubstitutionCopyLift`)
reduces the finite activity along the common lift to the ingredients `hV` (first families), `hI`
(local terms) and `hW` (the shifts by `W_k^#`, `W̄_k^#`). Here it is read at the data of the chain
(the `L^k`-blocks `torusBlockIndex (L^k) N_i`, the nested phase maps, the coarse transports) and
`hW` is supplied by `chamberShift_chain_copyLift_of_agree`
(`Renormalization/CoverFluctuationShiftCopyLift`), whose cube and block premises `cube`, `hcube`,
`hblk` are proved from the aligned coarse blocks.

* `LatticeGauge.cubeIndex_div_torusBlockIndex`: for `ℓ ∣ s_c`, the cube of side `s_c / ℓ` of the
  block of side `ℓ` of a site is the cube of side `s_c` of the site.
* `AffineSignedPerm.exists_cubeIndex_eq_div_of_isTorusBlocks`: for aligned coarse blocks of a side
  `a ∣ s_c` read on the blocks of side `ℓ ∣ s_c`, a site whose block lies in the coarse block of
  the unit site `v` lies in the cube of `v`.
* **`Extraction.chamberShift_chain_copyLift`**: the ingredient `hW` at the phase maps of the
  chain, with no premise on the cubes.
* **`Extraction.map_chamberFiniteActivity_copyLift_seam_chain`**: the finite activity along the
  common lift at the phase maps of the chain, from `hV` and `hI` alone.

REDUCTION, said first: `hV` and `hI` stay premises of the last statement. Nothing here is a claim
about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm EuclideanSpace Localization
open scoped Kronecker NNReal

universe v

namespace LatticeGauge

/-- **The cubes of the blocks** (the data condition `hcube` at blocks of a side dividing the cube
side): on the torus `(ℤ/ℓ J)^ι`, for `ℓ ∣ s_c`, the cube of side `s_c / ℓ` of the block of side
`ℓ` of `x` is the cube of side `s_c` of `x` (`cubeIndex_torusBlockIndex`). -/
theorem cubeIndex_div_torusBlockIndex {ι : Type*} {ℓ J K sc : ℕ} [NeZero ℓ] [NeZero J]
    (hℓ : ℓ ∣ sc) (x : ι → ZMod (ℓ * J)) :
    cubeIndex (sc / ℓ) K (torusBlockIndex ℓ J x) = cubeIndex sc K x := by
  rw [cubeIndex_torusBlockIndex, Nat.div_mul_cancel hℓ]

end LatticeGauge

namespace AffineSignedPerm

/-- **Aligned coarse blocks lie in the cubes of their unit sites** (QED3.tex 31a47c5
l.7859–7860, "every unit block and every `L`-block belongs to a single `M`-cube"; the data
condition `hblk` of `firstActivity_weakenedFirstFamily_mem_supportAlg_inr_isActivityLeg` at
`cube = cubeIndex (s_c / ℓ) K`): on the torus `(ℤ/ℓ N)^{n+1}`, let `π ∘ torusBlockIndex ℓ N` be
the aligned blocks of a side `a ∣ s_c`, and `ℓ ∣ s_c`. A site `d` whose block of side `ℓ` lies in
the coarse block of the unit site `v` lies in the cube of side `s_c / ℓ` of `v` (`d' = d`): `d`
and the centre of the block `v` lie in one aligned block, hence in one cube
(`cubeIndex_eq_of_block_eq`). -/
theorem exists_cubeIndex_eq_div_of_isTorusBlocks {n ℓ a N K sc : ℕ} [NeZero ℓ] [NeZero N]
    {Bc s : Type*} (hℓ : ℓ ∣ sc) (ha : a ∣ sc) {π : (Fin (n + 1) → ZMod N) → Bc}
    (hπ : IsTorusBlocks a (π ∘ torusBlockIndex (ι := Fin (n + 1)) ℓ N))
    (v : (Fin (n + 1) → ZMod N) × s) (d : Fin (n + 1) → ZMod (ℓ * N))
    (h : π (torusBlockIndex ℓ N d) = π v.1) :
    ∃ d' : Fin (n + 1) → ZMod (ℓ * N), cubeIndex sc K d' = cubeIndex (sc / ℓ) K v.1 ∧
      ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc := by
  refine ⟨d, ?_, fun μ ↦ by simp [circleDist]⟩
  have hb : (π ∘ torusBlockIndex (ι := Fin (n + 1)) ℓ N) d =
      (π ∘ torusBlockIndex (ι := Fin (n + 1)) ℓ N) (torusBlockCenter ℓ N v.1) := by
    simp only [Function.comp_apply, torusBlockIndex_torusBlockCenter]
    exact h
  rw [cubeIndex_eq_of_block_eq ha hπ hb, ← cubeIndex_div_torusBlockIndex hℓ,
    torusBlockIndex_torusBlockCenter]

end AffineSignedPerm

namespace AbelianGauge.Extraction

open OddCover Polymer

section Chain

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (2 + 1) → Matrix s s ℂ)
  (w : Fin (2 + 2) → ℝ) (ρ : ℝ)
/-- HYPOTHESES, said first: those of `chamberShift_chain_copyLift_of_agree` without `cube`,
`hcube`, `hblk`. The sizes and the common lift at the cube tori `(ℤ/L K')³`, `(ℤ/L K'')³`, aligned
coarse blocks `π_i` of side `L L^k ∣ s_c`, a polymer set `Y` in the reduction of `Ỹ`; `h0`: the
seam-free connections `A_i + 𝒞_i` have equal lifts on the links based within one cube of `Ỹ`
(QED3.tex 31a47c5 l.13095–13097); `hEs`, `hys`: the incoming activities `E`, `y` of the smaller
torus are polynomials in the legs admissible for their polymers (the activity space, NLM1 §2.2;
QED3.tex 31a47c5 l.11584–11585). No analytic premise.
**The ingredient `hW` of `map_chamberFiniteActivity_copyLift` at the phase maps of the chain,
with the cube and block geometry proved** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison
l.13259–13270 at `k ≥ 1`): `chamberShift_chain_copyLift_of_agree` at
`cube = cubeIndex (s_c / L^k) (L K')`, which is the cube of side `s_c` of the sites of a block
(`cubeIndex_div_torusBlockIndex`) and contains the sites of the coarse block of a unit site
(`exists_cubeIndex_eq_div_of_isTorusBlocks`, from `IsTorusBlocks (L L^k)` and `L L^k ∣ s_c`). -/
theorem chamberShift_chain_copyLift {L k N₁ N₂ J K' K'' sc : ℕ} [NeZero L] [NeZero N₁]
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
  have hk : L ^ k ∣ sc := (dvd_mul_left (L ^ k) L).trans hdvd
  exact chamberShift_chain_copyLift_of_agree γ w ρ h hN hJ hN₂ hK₁ hK₂ hdvd hodd hN3 hsc hL hLN₁
      hLN₂ π₁ π₂ hπ₁ hπ₂ Γ m q hq a b' c' α V V' bT μT hT ν' m' E₁ y₁ Z₁ hBu hB hBY hBBu hYt hY 𝒜₁
      𝒞₁ 𝒜₂ 𝒞₂ h0 (cubeIndex (sc / L ^ k) (L * K')) (cubeIndex_div_torusBlockIndex hk) (fun v d hd ↦
      exists_cubeIndex_eq_div_of_isTorusBlocks hk hdvd hπ₁ v d hd) hEs hys

/-- REDUCTION in two of its four ingredients, said first: `hV` (the first families) and `hI` (the
local terms) stay premises; `hsub` and `hW` are PROVED. HYPOTHESES: the sizes of
`chamberShift_chain_copyLift` (`N₂ = J N₁`, `J`, `L` odd, `s_c L K' = L^k N₁`,
`s_c L K'' = L^k N₂`, `L L^k ∣ s_c` with odd quotient, `3 s_c + L L^k ≤ L^k N₁`,
`4 L L^k < s_c`, `L ∣ N_i`), aligned coarse blocks `π_i` of side `L L^k`; the common lift of
`map_chamberFiniteActivity_copyLift_seam` at `R`, `R'`, `B_u`, `B` (the seam-free connections
agree on the links based in `R`, QED3.tex 31a47c5 l.13095–13097), with `B` over the cubes at
distance at most one from `Ỹ`, and `Ỹ` spanning with margin `2L + 1` below the side `L K'`;
`hEs`, `hys`: the incoming activities `E`, `y` of the smaller torus are polynomials in the legs
admissible for their polymers (QED3.tex 31a47c5 l.11584–11585). No analytic premise and no
premise on the cubes.
**The finite activity at the levels `k ≥ 1` along the common lift, at the phase maps of the
chain** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13195, l.13206–13210,
l.13245–13283): `map_chamberFiniteActivity_copyLift_seam` at the `L^k`-blocks
`torusBlockIndex (L^k) N_i`, the nested phase maps, the coarse transports and `ℓ₁ = L^k`, with
the ingredient `hW` supplied by `chamberShift_chain_copyLift` (the agreement `h0` on the links
based within one cube of `Ỹ` follows from the agreement on `R`: those sites lie in `B`, their
blocks in `B_u`, the blocks of `B_u` in `R`). -/
theorem map_chamberFiniteActivity_copyLift_seam_chain {L k N₁ N₂ J K' K'' sc : ℕ} [NeZero L] [NeZero
    N₁] [NeZero N₂] [NeZero J] [NeZero K'] [NeZero K''] [NeZero sc]
    {Bc₁ Bc₂ : Type v} [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))]
    (h : K' ∣ K'') (hN : N₁ ∣ N₂) (hJ : Odd J) (hN₂ : N₂ = J * N₁) (hK₁ : sc * (L * K') = L ^ k *
        N₁) (hK₂ : sc * (L * K'') = L ^ k * N₂) (hdvd : L * L ^ k ∣ sc) (hodd : Odd (sc / (L * L ^
        k))) (hN3 : 3 * sc + L * L ^ k ≤ L ^ k * N₁) (hsc : 4 * (L * L ^ k) < sc) (hL : Odd L) (hLN₁
        : L ∣ N₁) (hLN₂ : L ∣ N₂)
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * L ^ k) (π₁ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₁))
    (hπ₂ : IsTorusBlocks (L * L ^ k) (π₂ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₂))
    (Γ : Matrix s s ℂ) (m q : ℝ) (hq : q ≠ 0) (a b' c' α : ℝ) (V V' : Matrix s s ℂ)
    (bT μT hT ν' : ℝ) (m' : ℂ)
    (E₁ : Finset (Fin 3 → ZMod (L * K')) → (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) → ExteriorAlgebra ℂ (FirstLeg (L ^ k *
        N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (E₂ : Finset (Fin 3 → ZMod (L * K'')) → (LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) → ExteriorAlgebra ℂ (FirstLeg (L ^ k *
        N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (y₁ : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 →
        ZMod N₁) ×ₗ Fin 2 → ℂ))
    (y₂ : Finset (Fin 3 → ZMod (L * K'')) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₂) sc s (Fin 3 →
        ZMod N₂) ×ₗ Fin 2 → ℂ))
    (Z₁ : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) → LatticeLink (Fin 3 → ZMod (L ^ k *
        N₁)) (Fin 3) → ℂ)
    (Z₂ : ((Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'') → ℂ) → LatticeLink (Fin 3 → ZMod (L ^ k *
        N₂)) (Fin 3) → ℂ)
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod
        (L ^ k * N₂)) (Fin 3) → ℂ)
    {R : Set (Fin 3 → ℤ)} {R' : Finset (Fin 3 → ℤ)}
    (hR' : Set.InjOn (latticeProj (L ^ k * N₁)) (R' : Set (Fin 3 → ℤ)))
    (hRR' : ∀ z ∈ R, z ∈ R' ∧ ∀ ν, z + Pi.single ν 1 ∈ R')
    (h𝒜 : ∀ z ∈ R, ∀ ν, 𝒜₁ ⟨latticeProj (L ^ k * N₁) z, ν⟩ + 𝒞₁ ⟨latticeProj (L ^ k * N₁) z, ν⟩ = 𝒜₂
        ⟨latticeProj (L ^ k * N₂) z, ν⟩ + 𝒞₂ ⟨latticeProj (L ^ k * N₂) z, ν⟩)
    {Bu B : Finset (Fin 3 → ℤ)} (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBR' : ∀ z ∈ B, z ∈ R') (hcR' : ∀ bt ∈ Bu, blockCenter (L ^ k) bt ∈ R')
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    (hBBu₃ : ∀ z ∈ B, ∀ g : SignedPerm (Fin 3), latticeCoarse (L ^ k) (z + g • translationPart
        (wallReflection (Fin.last 3))) ∈ Bu)
    (hR : ∀ z, latticeCoarse (L ^ k) z ∈ Bu → z ∈ R)
    (hR₃ : ∀ z ∈ B, ∀ (g : SignedPerm (Fin 3)) ν, z + g • translationPart (wallReflection (Fin.last
        3)) - Pi.single ν 1 ∈ R)
    {Yt : Finset (Fin 3 → ℤ)}
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B)
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {Y : Finset (Fin 3 → ZMod (L * K'))} (hY : Y ⊆ Yt.image (latticeProj (L * K')))
    (hEs : ∀ X ζ, E₁ X ζ ∈ supportAlg ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s |
        IsActivityLeg (ZMod.torusCast (L ^ k * N₁)) sc (L * K') X ξ}))
    (hys : ∀ X, y₁ X ∈ supportAlg ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s | IsActivityLeg
        (ZMod.torusCast (L ^ k * N₁)) sc (L * K') X ξ})) :
    let ζ₁ := (𝒜₁ + (chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q), 𝒞₁)
    let ζ₂ := (𝒜₂ + (chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q), 𝒞₂)
    let Φ := copyFirstAlgMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s
    let f := copyLift (mul_dvd_mul_left L h) Yt
    let g := paramCopyLift L h Yt
    let P₁ := fun X : Finset (Fin 3 → ZMod (L * K')) ↦ ({c | weakeningCells L c ⊆ X} : Finset (((Fin
        3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))))
    let G₁ := fun i X t ↦ ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 →
        ℂ) _) (weakenedFirstFamily γ w ρ (ZMod.torusCast (L ^ k * N₁)) L (torusBlockIndex (L ^ k)
        N₁) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k ZMod.torusLift) π₁ (expPhaseC q
        (coarseTransportMap (ZMod.torusCast (L ^ k * N₁)) L k N₁)) q a b' α (L ^ k) V V' Z₁ ζ₁.1
        ζ₁.2 E₁ y₁ i X t)
    let G₂ := fun i X t ↦ ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₂) × s) ×ₗ Fin 2 →
        ℂ) _) (weakenedFirstFamily γ w ρ (ZMod.torusCast (L ^ k * N₂)) L (torusBlockIndex (L ^ k)
        N₂) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * N₂)) L k ZMod.torusLift) π₂ (expPhaseC q
        (coarseTransportMap (ZMod.torusCast (L ^ k * N₂)) L k N₂)) q a b' α (L ^ k) V V' Z₂ ζ₂.1
        ζ₂.2 E₂ y₂ i X t)
    let I₁ := fun X ↦ ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) _)
        (localInteraction (fun x : ChamberSite (L ^ k * N₁) ↦ cubeIndex sc (L * K') x.1)
        (ordinaryGen (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) 0) (ordinaryGen (L ^ k * N₁) sc s (Fin 3 →
        ZMod N₁) 1) ν' m' (fun X ↦ E₁ X ζ₁) X)
    let I₂ := fun X ↦ ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₂) × s) ×ₗ Fin 2 → ℂ) _)
        (localInteraction (fun x : ChamberSite (L ^ k * N₂) ↦ cubeIndex sc (L * K'') x.1)
        (ordinaryGen (L ^ k * N₂) sc s (Fin 3 → ZMod N₂) 0) (ordinaryGen (L ^ k * N₂) sc s (Fin 3 →
        ZMod N₂) 1) ν' m' (fun X ↦ E₂ X ζ₂) X)
    (∀ U ⊆ Y, ∀ i, ∀ X ∈ connectedPolymers (L * K'), X ⊆ U → ∀ P ⊆ univ \ P₁ X, X ∪ P.biUnion
        (weakeningCells L) = U → ∀ Q ⊆ P, Φ (G₁ i X (vertex (P₁ X) + ∑ j ∈ Q, Pi.single j 1)) = G₂ i
        (X.image f) (vertex ((P₁ X).image g) + ∑ j ∈ Q.image g, Pi.single j 1)) →
    (∀ X ∈ connectedPolymers (L * K'), X ⊆ Y → Φ (I₁ X) = I₂ (X.image f)) →
    Φ (chamberFiniteActivity γ w ρ (ZMod.torusCast (L ^ k * N₁)) (torusBlockIndex (L ^ k) N₁) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k ZMod.torusLift) π₁ (expPhaseC q
        (coarseTransportMap (ZMod.torusCast (L ^ k * N₁)) L k N₁)) q a b' α (L ^ k) c' V V' bT μT hT
        ν' m' E₁ y₁ (connectedPolymers (L * K')) Z₁ ζ₁ Y) = chamberFiniteActivity γ w ρ
        (ZMod.torusCast (L ^ k * N₂)) (torusBlockIndex (L ^ k) N₂) m Γ (nestedPhaseMap
        (ZMod.torusCast (L ^ k * N₂)) L k ZMod.torusLift) π₂ (expPhaseC q (coarseTransportMap
        (ZMod.torusCast (L ^ k * N₂)) L k N₂)) q a b' α (L ^ k) c' V V' bT μT hT ν' m' E₂ y₂
        (connectedPolymers (L * K'')) Z₂ ζ₂ (Y.image f) := by
  intro ζ₁ ζ₂ Φ f g P₁ G₁ G₂ I₁ I₂ hV hI
  have hLk : 0 < L * L ^ k := Nat.pos_of_ne_zero (NeZero.ne _)
  have hsc2 : 2 * (sc + 1) < L ^ k * N₁ := by omega
  have hYt : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, |y μ - y' μ| + 2 ≤ ((L * K' : ℕ) : ℤ) := fun y hy y' hy' μ ↦
      by
    have h1 := hadm y hy y' hy' μ
    have h2 := hadm y' hy' y hy μ
    have h5 : (1 : ℤ) ≤ ((2 * L + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left 1 (2 * L)
    have h6 : |y μ - y' μ| ≤ ((L * K' : ℕ) : ℤ) - 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have h0 : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), (∃ y ∈ Yt, ∀ μ, |latticeCoarse sc l.site μ - y μ|
      ≤ 1) → (𝒜₁ + 𝒞₁) (linkLatticeProj (L ^ k * N₁) l) = (𝒜₂ + 𝒞₂) (linkLatticeProj (L ^ k * N₂) l)
      := fun l ⟨y, hy, hly⟩ ↦ h𝒜 l.site (hR _ (hBBu _ (hBY _ y hy hly))) l.dir
  have hBY' : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B := fun z hz ↦ hBY z _ hz fun μ ↦ by
    rw [sub_self, abs_zero]
    exact zero_le_one
  have hW := chamberShift_chain_copyLift γ w ρ h hN hJ hN₂ hK₁ hK₂ hdvd hodd hN3 hsc hL hLN₁ hLN₂ π₁
      π₂ hπ₁ hπ₂ Γ m q hq a b' c' α V V' bT μT hT ν' m' E₁ y₁ Z₁ hBu hB hBY hBBu hYt hY 𝒜₁ 𝒞₁ 𝒜₂ 𝒞₂
      h0 hEs hys
  exact map_chamberFiniteActivity_copyLift_seam h hN hK₁ hK₂ hsc2 hL γ w ρ (torusBlockIndex (L ^ k)
      N₁) (torusBlockIndex (L ^ k) N₂) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k
      ZMod.torusLift) (nestedPhaseMap (ZMod.torusCast (L ^ k * N₂)) L k ZMod.torusLift) π₁ π₂
      (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₁)) L k N₁)) (expPhaseC q
      (coarseTransportMap (ZMod.torusCast (L ^ k * N₂)) L k N₂)) q hq a b' α (L ^ k) c' V V' bT μT
      hT ν' m' E₁ E₂ y₁ y₂ Z₁ Z₂ 𝒜₁ 𝒞₁ 𝒜₂ 𝒞₂ hR' hRR' h𝒜 Bu B hBu hB hBR' hcR' hBBu hBBu₃ hR hR₃
      hBY' hadm hY hV hI hW

end Chain

end AbelianGauge.Extraction
