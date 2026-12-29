/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFlatAgreement
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverChainImage
public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuity
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoreGeometry

/-!
# The natural remainder preserves agreement on flat polymers

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison, "Finite formulas and extraction"
(l.13217–13223): "On small polymers the common constant and quadratic coefficients, volume and
measure identify (rg-local-extractions) … The intrinsic shortest chains and all their transports
identify (rg-chain-homomorphism); thus subtraction and (rg-adjustment-definition) preserve
agreement." This is the first half of the `(R𝓔)^{nat}` entry of the outgoing activity
(eq:rgnl-full-step), before reblocking and scaling.

* `Extraction.TransportChain.image_eq_smul_of`: scaling the Hölder legs and the last leg of a
  transport chain by `ε` scales its image by `ε`.
* `Extraction.coverChainImg_const_sign`: the chain images on the cover do not depend on a constant
  polymer sign `ε` with `ε² = 1` (the signs enter the mean images in pairs). The extraction signs
  of the two tori at one covering polymer are `ε_i` times the covering signs with possibly
  different `ε₁`, `ε₂` (`exists_polymerLiftSign_coverSiteProj`); this removes the difference.
* `Extraction.meets_of_mem_pathLinks_of_latticeCoarse_mem`: a link of a six-path between two sites
  over `X` at sup distance at most `s_c` meets every set of covering sites containing the sites
  over the cubes at distance at most one from `X`.
* `Extraction.AgreeOnFlat.exists_adjustFamily_remainderFamily_eq` (**subtraction and adjustment
  preserve agreement**): for activities that agree on flat polymers, at a flat covering polymer
  `X` with a common smallness decision on the two tori, the adjusted natural remainders (the
  chamber chain images `chamberChainImg` at the extraction signs `polymerLiftSign`, the remainder
  read at the zero connection) at the reductions of `X`, at two connection pairs whose lifts agree
  on the links meeting `B`, are the images `ι_{X̃}` of one covering element.

The reblocking and scaling of this entry, the determinant entry and the connected logarithm are
not treated in this file.

## References

* QED3.tex (31a47c5): thm:rgcov-step-comparison and its proof (l.13179–13319),
  prop:rgcov-common-lifts (l.13070–13093).
* [CV1] *Cover agreement and common tuning* (`CVM1.tex`), eq:rgcov-adjustment-intertwining.
* [RN1] *Relevant extraction and contraction of local interactions*, eq:rg-chain-homomorphism,
  eq:rg-normalized-remainder, eq:rg-adjustment-definition.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian EuclideanSpace SimpleGraph

namespace AbelianGauge

open Extraction Polymer OddCover

namespace Extraction

/-! ### The chain images under a constant sign -/

/-- **Scaling the legs of a transport chain scales its image**: if two chains have the same
length, transports and weights, and the Hölder legs and the last leg of the second are `ε` times
those of the first, the image of the second is `ε` times that of the first. -/
theorem TransportChain.image_eq_smul_of {M : Type*} [AddCommGroup M] [Module ℂ M]
    {c c' : TransportChain M} (ε : ℂ) (hl : c'.length = c.length)
    (ht : c'.transport = c.transport) (hw : c'.weight = c.weight)
    (hh : ∀ i, c'.holder i = ε • c.holder i) (hlast : c'.last = ε • c.last) :
    c'.image = ε • c.image := by
  have hP : ∀ i, c'.partialTransport i = c.partialTransport i := fun i ↦ by
    simp only [TransportChain.partialTransport, ht]
  rw [TransportChain.image, TransportChain.image, smul_sub, Finset.smul_sum, hl, hP, hlast]
  congr 1
  · exact smul_comm _ _ _
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hP, hw, hh]
    exact smul_comm _ _ _

/-- **The chain images on the cover do not depend on a constant sign** ([RN1,
eq:rg-chain-homomorphism]: in the mean image `σ_v Vol⁻¹ ∑ Mn [U σ_{v'} gen(v') - ∑ U d σ_{p_i}
leg]` the polymer signs enter in pairs): for `ε² = 1` the covering chain images with the constant
sign `ε` are those with the sign `1`. -/
theorem coverChainImg_const_sign {B : Finset (Fin 3 → ℤ)} {sc : ℕ} {s : Type*} [Fintype s]
    [DecidableEq s]
    (n : ℕ) (q α : ℝ) {ε : ℂ} (hε : ε * ε = 1) (X : Finset (CoverCube B sc))
    (ζ : (LatticeLink (Fin 3 → ℤ) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ℤ) (Fin 3) → ℂ)) :
    coverChainImg (s := s) n q α (fun _ _ ↦ ε) X ζ = coverChainImg n q α (fun _ _ ↦ 1) X ζ := by
  have himg : ∀ (tr : CoverSite B → CoverSite B → ℂ) (dα : CoverSite B → CoverSite B → ℝ)
      (leg : CoverSite B → CoverSite B → CoverLeg B sc s ×ₗ Fin 2)
      (l : CoverLeg B sc s ×ₗ Fin 2) {m : ℕ} (f : Fin (m + 1) → CoverCube B sc)
      (v v' : CoverSite B),
      (chainOf (fun _ ↦ ε) tr dα leg l coverCubeCentre f v v').image =
        ε • (chainOf (fun _ ↦ 1) tr dα leg l coverCubeCentre f v v').image :=
    fun tr dα leg l m f v v' ↦ TransportChain.image_eq_smul_of ε rfl rfl rfl
      (fun i ↦ by simp [chainOf]) (by simp [chainOf])
  have hmean : ∀ (Y : Finset (CoverCube B sc)) (S : Finset (CoverSite B))
      (tr : CoverSite B → CoverSite B → ℂ) (dα : CoverSite B → CoverSite B → ℝ)
      (leg : CoverSite B → CoverSite B → CoverLeg B sc s ×ₗ Fin 2)
      (gen : CoverSite B → CoverLeg B sc s ×ₗ Fin 2) (v : CoverSite B),
      meanImage (coverCubeGraph B sc) coverCube coverCubeCentre Y S (fun _ ↦ ε) tr dα leg gen v =
        meanImage (coverCubeGraph B sc) coverCube coverCubeCentre Y S (fun _ ↦ 1) tr dα leg gen
          v := by
    intro Y S tr dα leg gen v
    simp only [meanImage, himg, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun v' _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
    congr 1
    linear_combination (S.card : ℂ)⁻¹ *
      ((shortestChains (coverCubeGraph B sc) Y (coverCube v) (coverCube v')).card : ℂ)⁻¹ * hε
  funext g
  simp only [coverChainImg, chainImg]
  split_ifs
  · exact hmean _ _ _ _ _ _ _
  · exact hmean _ _ _ _ _ _ _
  · rfl

/-! ### The six-path links between sites over a polymer -/

/-- **The six-path links between two sites over `X` meet the sites over its one-layer
enlargement** ([CV1, Proposition 5.1]: short pairs and their paths lie in `X̃^{∼1}`): if `B`
contains every covering site whose cube is at distance at most one from a cube of `X`, every link
of a coordinate-order path from a site `v` over `X` to a site `v'` at sup distance at most `s_c`
has its first end point in `B`. -/
theorem meets_of_mem_pathLinks_of_latticeCoarse_mem {sc : ℕ} [NeZero sc]
    {X B : Finset (Fin 3 → ℤ)}
    (hBX1 : ∀ z, ∀ y ∈ X, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B) {v v' : Fin 3 → ℤ}
    (hv : latticeCoarse sc v ∈ X) (hvv' : ∀ μ, |v' μ - v μ| ≤ sc)
    {w : List (Fin 3 × Bool)} (hw : w ∈ contourFamily (v' - v))
    {l : LatticeLink (Fin 3 → ℤ) (Fin 3)}
    (hl : l ∈ pathLinks (fun ν ↦ (Pi.single ν 1 : Fin 3 → ℤ)) v w) :
    l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) := by
  have hscN : 0 < sc := Nat.pos_of_ne_zero (NeZero.ne sc)
  have hsc : (0 : ℤ) < sc := by exact_mod_cast hscN
  obtain ⟨q, hq, -, hsite⟩ := exists_eq_of_mem_pathLinks_of_mem_contourFamily hw hl
  refine Or.inl (Finset.mem_coe.2 (hBX1 l.site _ hv fun μ ↦ ?_))
  have hsμ : l.site μ = v μ + q μ := by
    rw [hsite]
    simp [Finset.sum_apply, Pi.single_apply]
  have hd := abs_le.1 (hvv' μ)
  obtain ⟨hq1, hq2⟩ := hq μ
  have hlo : -(sc : ℤ) ≤ q μ :=
    le_trans (le_min (by linarith) (by simp only [Pi.sub_apply]; linarith)) hq1
  have hhi : q μ ≤ sc := le_trans hq2 (max_le hsc.le (by simp only [Pi.sub_apply]; linarith))
  have hdiff : |l.site μ - v μ| ≤ ((sc : ℕ) : ℤ) :=
    abs_le.2 ⟨by rw [hsμ]; linarith, by rw [hsμ]; linarith⟩
  have h1 := LatticeGauge.LargeField.abs_ediv_sub_ediv_le hscN hdiff
  have h2 : (sc + sc - 1) / sc = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [h2, Nat.cast_one] at h1
  exact h1

/-! ### The adjusted natural remainder on two tori -/

/-- **Subtraction and adjustment preserve agreement on flat polymers** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13217–13223; [CV1, eq:rgcov-adjustment-intertwining]): let the
activities `E₁`, `E₂` on the tori `(ℤ/s_c K_i)³` agree on flat polymers (`AgreeOnFlat`), with the
zero connection pair in both domains. Let `X` be a wall-connected flat covering polymer of span at
most `K_i - 2` (`K_i ≥ 3`) whose sites differ by less than half of each period, `B` a set of
covering sites over the one-layer enlargement of `X` on which both reductions are injective, the
smallness of `X` decided alike on the two tori, and `ζ₁`, `ζ₂` connection pairs of the domains
whose lifts agree on the links meeting `B`. Then the adjusted natural remainders
`(R𝓔_i)^{nat}(pr_i X; ζ_i)` (the chamber chain images at the extraction signs `polymerLiftSign`,
the remainder read at the zero connection) are the images `ι_{X̃}` of one covering element. -/
theorem AgreeOnFlat.exists_adjustFamily_remainderFamily_eq {sc r K₁ K₂ N₁ N₂ : ℕ} [NeZero sc]
    [NeZero K₁] [NeZero K₂] [NeZero N₁] [NeZero N₂] (hN₁ : sc * K₁ = N₁) (hN₂ : sc * K₂ = N₂)
    [LinearOrder (ActivityLeg N₁ sc (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg N₂ sc (Fin 2 ⊕ Fin 2))]
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ))}
    {E₁ : Finset (Fin 3 → ZMod K₁) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg N₁ sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    {E₂ : Finset (Fin 3 → ZMod K₂) → dom₂ →
      ExteriorAlgebra ℂ (ActivityLeg N₂ sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h : AgreeOnFlat sc r E₁ E₂) (h0₁ : 0 ∈ dom₁) (h0₂ : 0 ∈ dom₂) {X : Finset (Fin 3 → ℤ)}
    (hX : ((cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected)
    (hflat : ∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + (r : ℤ) < (K₁ : ℤ) ∧
      |x μ - y μ| + (r : ℤ) < (K₂ : ℤ))
    (hspan₁ : ∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + 2 ≤ K₁)
    (hspan₂ : ∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + 2 ≤ K₂) (hK₁ : 3 ≤ K₁) (hK₂ : 3 ≤ K₂)
    (hsmall₁ : ∀ z z', latticeCoarse sc z ∈ X → latticeCoarse sc z' ∈ X → ∀ μ,
      2 * |z μ - z' μ| < sc * K₁)
    (hsmall₂ : ∀ z z', latticeCoarse sc z ∈ X → latticeCoarse sc z' ∈ X → ∀ μ,
      2 * |z μ - z' μ| < sc * K₂)
    {B : Finset (Fin 3 → ℤ)} (hB₁ : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hB₂ : Set.InjOn (latticeProj N₂) (B : Set (Fin 3 → ℤ)))
    (hBX1 : ∀ z, ∀ y ∈ X, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B)
    {𝒮₁ : Finset (Finset (Fin 3 → ZMod K₁))} {𝒮₂ : Finset (Finset (Fin 3 → ZMod K₂))}
    (h𝒮 : X.image (latticeProj K₁) ∈ 𝒮₁ ↔ X.image (latticeProj K₂) ∈ 𝒮₂) (ν : ℝ) (n : ℕ)
    (q α : ℝ) (ζ₁ : dom₁) (ζ₂ : dom₂)
    (hζ : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3),
      l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
        ζ₁.1.1 (linkLatticeProj N₁ l) = ζ₂.1.1 (linkLatticeProj N₂ l) ∧
          ζ₁.1.2 (linkLatticeProj N₁ l) = ζ₂.1.2 (linkLatticeProj N₂ l)) :
    ∃ y : ExteriorAlgebra ℂ (CoverLeg B sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ),
      adjustFamily (fun S ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false) 𝒮₁
          (chamberChainImg hN₁ n q α (polymerLiftSign sc K₁))
          (remainderFamily (fun v : ChamberSite N₁ ↦ cubeIndex sc K₁ v.1)
            (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N₁ sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
            (fun a ↦ toLex (Sum.inl a, 1)) 𝒮₁ ν (polymerLiftSign sc K₁) 0
            (extendFamily dom₁ E₁))
          (X.image (latticeProj K₁)) ζ₁.1 = ExteriorAlgebra.map (coverGenMap hB₁) y ∧
        adjustFamily (fun S ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false) 𝒮₂
          (chamberChainImg hN₂ n q α (polymerLiftSign sc K₂))
          (remainderFamily (fun v : ChamberSite N₂ ↦ cubeIndex sc K₂ v.1)
            (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N₂ sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
            (fun a ↦ toLex (Sum.inl a, 1)) 𝒮₂ ν (polymerLiftSign sc K₂) 0
            (extendFamily dom₂ E₂))
          (X.image (latticeProj K₂)) ζ₂.1 = ExteriorAlgebra.map (coverGenMap hB₂) y := by
  subst hN₁ hN₂
  obtain ⟨x, hx₁, hx₂⟩ := h X hX hflat B hB₁ hB₂ hBX1 ζ₁ ζ₂ hζ
  obtain ⟨x₀, hx₀₁, hx₀₂⟩ := h X hX hflat B hB₁ hB₂ hBX1 ⟨0, h0₁⟩ ⟨0, h0₂⟩
    (fun _ _ ↦ ⟨rfl, rfl⟩)
  have hBX : ∀ z, latticeCoarse sc z ∈ X → z ∈ B := fun z hz ↦
    hBX1 z _ hz fun μ ↦ by rw [sub_self, abs_zero]; exact zero_le_one
  obtain ⟨ζc, hζc₁, hζc₂⟩ : ∃ ζc : (LatticeLink (Fin 3 → ℤ) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ℤ) (Fin 3) → ℂ),
      (∀ l, ζc.1 l = ζ₁.1.1 (linkLatticeProj (sc * K₁) l)) ∧
        ∀ l, ζc.2 l = ζ₁.1.2 (linkLatticeProj (sc * K₁) l) :=
    ⟨(fun l ↦ ζ₁.1.1 (linkLatticeProj (sc * K₁) l), fun l ↦ ζ₁.1.2 (linkLatticeProj (sc * K₁) l)),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨𝒮, hS₁⟩ : ∃ 𝒮 : Finset (Finset (Fin 3 → ℤ)),
      (X.image (latticeProj K₁) ∈ 𝒮₁ ↔ X ∈ 𝒮) :=
    ⟨if X.image (latticeProj K₁) ∈ 𝒮₁ then {X} else ∅, by split_ifs with hc <;> simp [hc]⟩
  have hS₂ : X.image (latticeProj K₂) ∈ 𝒮₂ ↔ X ∈ 𝒮 := h𝒮.symm.trans hS₁
  let _ : LinearOrder (CoverLeg B sc (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  obtain ⟨ε₁, hε₁, hσ₁⟩ := exists_polymerLiftSign_coverSiteProj (B := B) sc K₁ hsmall₁
  obtain ⟨ε₂, hε₂, hσ₂⟩ := exists_polymerLiftSign_coverSiteProj (B := B) sc K₂ hsmall₂
  have hE₁ : extendFamily dom₁ E₁ (X.image (latticeProj K₁)) ζ₁.1 =
      ExteriorAlgebra.map (coverGenMap hB₁) x := by
    rw [extendFamily_apply_of_mem _ ζ₁.2]
    exact hx₁
  have hE₂ : extendFamily dom₂ E₂ (X.image (latticeProj K₂)) ζ₂.1 =
      ExteriorAlgebra.map (coverGenMap hB₂) x := by
    rw [extendFamily_apply_of_mem _ ζ₂.2]
    exact hx₂
  have hE₀₁ : extendFamily dom₁ E₁ (X.image (latticeProj K₁)) 0 =
      ExteriorAlgebra.map (coverGenMap hB₁) x₀ := by
    rw [extendFamily_apply_of_mem _ h0₁]
    exact hx₀₁
  have hE₀₂ : extendFamily dom₂ E₂ (X.image (latticeProj K₂)) 0 =
      ExteriorAlgebra.map (coverGenMap hB₂) x₀ := by
    rw [extendFamily_apply_of_mem _ h0₂]
    exact hx₀₂
  have hpath : ∀ v v' : CoverSite B, latticeCoarse sc (v.1 : Fin 3 → ℤ) ∈ X →
      latticeCoarse sc (v'.1 : Fin 3 → ℤ) ∈ X →
      (∀ μ, |(v'.1 : Fin 3 → ℤ) μ - (v.1 : Fin 3 → ℤ) μ| ≤ sc) →
      ∀ w ∈ contourFamily ((v'.1 : Fin 3 → ℤ) - (v.1 : Fin 3 → ℤ)),
        ∀ l ∈ pathLinks (fun ν ↦ (Pi.single ν 1 : Fin 3 → ℤ)) (v.1 : Fin 3 → ℤ) w,
          ζc.1 l + ζc.2 l = ζ₂.1.1 (linkLatticeProj (sc * K₂) l) +
            ζ₂.1.2 (linkLatticeProj (sc * K₂) l) := by
    intro v v' hv _ hvv' w hw l hl
    obtain ⟨e1, e2⟩ := hζ l (meets_of_mem_pathLinks_of_latticeCoarse_mem hBX1 hv hvv' hw hl)
    rw [hζc₁, hζc₂, e1, e2]
  refine ⟨if X ∈ 𝒮 then
      adjust (coverChainImg n q α (fun _ _ ↦ 1) (coverPolymer B sc X) ζc)
        (fun S ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
        (remainder (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ))
          (fun a ↦ (toLex (Sum.inl a, 0) : CoverLeg B sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) 𝒮 ν (fun _ _ ↦ 1) (fun _ ↦ x₀) X x)
    else remainder (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ))
          (fun a ↦ (toLex (Sum.inl a, 0) : CoverLeg B sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) 𝒮 ν (fun _ _ ↦ 1) (fun _ ↦ x₀) X x, ?_, ?_⟩
  · rw [← coverChainImg_const_sign (s := Fin 2 ⊕ Fin 2) n q α hε₁ (coverPolymer B sc X) ζc]
    exact adjustFamily_remainderFamily_chamberChainImg_eq_coverGenMap hB₁ hBX hspan₁ hK₁ hS₁ ν n
      q α hε₁ hσ₁ (p := fun S ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
      (p' := fun S ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
      (pairPart_map_coverGenProj_iff hB₁) (ζc := ζc)
      (fun _ _ _ _ _ _ _ l _ ↦ by rw [hζc₁, hζc₂]) hE₁ hE₀₁
  · rw [← coverChainImg_const_sign (s := Fin 2 ⊕ Fin 2) n q α hε₂ (coverPolymer B sc X) ζc]
    exact adjustFamily_remainderFamily_chamberChainImg_eq_coverGenMap hB₂ hBX hspan₂ hK₂ hS₂ ν n
      q α hε₂ hσ₂ (p := fun S ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
      (p' := fun S ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
      (pairPart_map_coverGenProj_iff hB₂) (ζc := ζc) hpath hE₂ hE₀₂

end Extraction

end AbelianGauge
