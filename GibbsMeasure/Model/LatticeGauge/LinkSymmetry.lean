/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LayerStack
public import GibbsMeasure.Model.LatticeGauge.AdjacentAntisymmetry
public import GibbsMeasure.Model.LatticeGauge.MirrorGroup

/-!
# Bond-reflection symmetry of the periodic Wilson DLR states

YM4/LP Theorem `lp:thm-link-symmetry` (`YM4/LP/YM4_LP.tex` L657–662, upstream `58f1e2e`): at
`β > 0` every periodic Wilson DLR state is invariant under the reflection in every coordinate bond
mirror, and in particular under the translations of `2ℤ^{d+1}`
(`measurePreserving_mirrorReflection_and_linkShift_of_mem_GP`), for a compact metrizable group with
a faithful continuous unitary representation and its Haar probability (LP: `SU(2)`, the defining
representation).

The proof is LP's induction on stacks of layers symmetric about the mirror (L945–971), in
uniqueness form: instead of LP's elimination `f̂` on smooth functions (L876–943, which needs the
Peter–Weyl series of the convolution), two Wilson DLR states agreeing on a stack `[a, b]` agree on
`[a − 1, b]` (`LayerStack.eq_on_layerStack_sub_one`, from the bijectivity of the Wilson block
convolution on each polynomial space, `OuterLayer.map_eq_of_outerLayer`).

* `toFun_bondReflection`, `sites_bondReflection`: the reflection in the coordinate mirror
  `2 x_μ = m` on the link fields and on the links.
* `map_swap_transportedPair`: LP (eq:lp-adjacent-antisymmetry) in law form — the two arrays of a
  block across a time step are exchangeable (`integral_transportedPair_eq_zero_of_antisymm`).
* `map_bondReflection_eq_on_layerStack_zero_one` (LP L945–950): a periodic Wilson DLR state and its
  reflection in `x_μ = ½` agree on the slab `[0, 1]`, through the gauge average of a test, the
  temporal gauge (`gaugeTransform_eq_stackGlue`) and a common gauge of the two arrays
  (`stackGlue_gaugeTransform`).
* `measurePreserving_bondReflection`: invariance under `x_μ ↦ 1 − x_μ` (downward from the slab,
  reflection, downward again).
* `measurePreserving_mirrorReflection_single_odd`, `toFun_mirrorReflection_three_one`,
  `measurePreserving_mirrorReflection_and_linkShift_of_mem_GP`: every bond mirror (translates), the
  period `2ℤ^{d+1}` (two parallel bond reflections), as printed.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure Potential Matrix Filter Set AffineSignedPerm
open scoped NNReal ENNReal

namespace LatticeGauge

variable {d : ℕ}

/-! ### The reflection in a bond mirror -/

section Reflection

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]

theorem single_dotProduct_single_dvd_two (μ : Fin (d + 1)) :
    (Pi.single μ (1 : ℤ) : Fin (d + 1) → ℤ) ⬝ᵥ Pi.single μ 1 ∣ 2 := by
  simp [dotProduct, Pi.single_apply]

/-- **The reflection in the coordinate mirror `2 x_μ = m`**: `x_μ ↦ m − x_μ`. -/
theorem mirrorReflection_single_smul (μ : Fin (d + 1)) (m : ℤ) (x : Fin (d + 1) → ℤ) :
    mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) m • x =
      x + (m - 2 * x μ) • Pi.single μ 1 := by
  rw [mirrorReflection_smul (R := ℤ)]
  have h1 : (Pi.single μ (1 : ℤ) : Fin (d + 1) → ℤ) ⬝ᵥ Pi.single μ 1 = 1 := by
    simp [dotProduct, Pi.single_apply]
  have h2 : (fun i ↦ ((Pi.single μ (1 : ℤ) : Fin (d + 1) → ℤ) i : ℤ)) ⬝ᵥ x = x μ := by
    simp [dotProduct, Pi.single_apply]
  simp only [Int.cast_id, h1, h2]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

/-- **The bond reflection** `x_μ ↦ 1 − x_μ`. -/
theorem bondReflection_smul (μ : Fin (d + 1)) (x : Fin (d + 1) → ℤ) :
    mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1 • x =
      x + (1 - 2 * x μ) • Pi.single μ 1 :=
  mirrorReflection_single_smul μ 1 x

theorem bondReflection_right (μ : Fin (d + 1)) (m : ℤ) :
    (mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) m).right =
      SemidirectProduct.inl (Pi.mulSingle μ (-1)) :=
  SignedPerm.reflection_single μ (single_dotProduct_single_dvd_two μ)

/-- **The reflection in a coordinate mirror on the link fields**: a spatial link `⟨x, ν⟩` reads the
link `⟨θ x, ν⟩`, the time link `⟨x, μ⟩` the inverse of the time link `⟨θ x − e_μ, μ⟩`. -/
theorem toFun_bondReflection (μ : Fin (d + 1)) (m : ℤ)
    (ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)
    (l : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) :
    (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) m)).toFun ω l =
      if l.dir = μ then (ω ⟨mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ)
        m • l.site - Pi.single μ 1, μ⟩)⁻¹
      else ω ⟨mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) m • l.site,
        l.dir⟩ := by
  set θ := mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) m with hθ
  have hsymm := latticeIsometry_mirrorReflection_sites_symm (G := G)
    (single_dotProduct_single_dvd_two μ) m
  have hr : θ.right = SemidirectProduct.inl (Pi.mulSingle μ (-1)) := bondReflection_right μ m
  change (latticeIsometry (R := ℤ) (G := G) θ).spin l
    (ω ((latticeIsometry (R := ℤ) (G := G) θ).sites.symm l)) = _
  rw [hsymm]
  simp only [latticeIsometry_apply, cubicalTransformation, linkMap_apply, edgeLink, ← hθ,
    MulAction.toPerm_apply]
  rw [hr]
  by_cases hl : l.dir = μ
  · simp [hl]
  · simp [hl]

/-- **The bond reflection on the links**: `θ⟨x, ν⟩ = ⟨θ x, ν⟩` for a spatial link and
`θ⟨x, μ⟩ = ⟨θ x − e_μ, μ⟩` for a time link (reversed). -/
theorem sites_bondReflection (μ : Fin (d + 1))
    (l : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) :
    (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1)).sites l =
      if l.dir = μ then ⟨mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ)
        1 • l.site - Pi.single μ 1, μ⟩
      else ⟨mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1 • l.site,
        l.dir⟩ := by
  set θ := mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1 with hθ
  have hr : θ.right = SemidirectProduct.inl (Pi.mulSingle μ (-1)) := bondReflection_right μ 1
  simp only [latticeIsometry_apply, cubicalTransformation, linkMap_apply, edgeLink,
    MulAction.toPerm_apply]
  rw [hr]
  by_cases hl : l.dir = μ
  · simp [hl]
  · simp [hl]

/-- The bond reflection exchanges the layers `x_μ = 0` and `x_μ = 1`. -/
theorem bondReflection_smul_of_eq_zero (μ : Fin (d + 1)) {y : Fin (d + 1) → ℤ} (hy : y μ = 0) :
    mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1 • y =
      y + Pi.single μ 1 := by
  rw [bondReflection_smul, hy]
  simp

theorem bondReflection_smul_add_of_eq_zero (μ : Fin (d + 1)) {y : Fin (d + 1) → ℤ}
    (hy : y μ = 0) :
    mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1 •
      (y + Pi.single μ 1) = y := by
  rw [bondReflection_smul]
  simp [hy]

end Reflection

/-! ### The lattice isometries act on the Wilson DLR states -/

section Isometry

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Every lattice isometry maps Wilson DLR states to Wilson DLR states** (the specification is
invariant, `isInvariant_cubicalTransformation_gibbsSpecification`; the prior inversion
invariant). -/
theorem map_mem_GP_latticeIsometry (ρ : G →ₜ* unitaryGroup n ℂ) (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsInvInvariant] (β : ℝ)
    {μG : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμG : μG ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (g : AffineSignedPerm (Fin (d + 1))) :
    Specification.IsGibbsMeasure (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β)
      ((μG : Measure _).map (latticeIsometry (R := ℤ) (G := G) g).toFun) := by
  have hinv : Specification.IsInvariant (latticeIsometry (R := ℤ) (G := G) g)
      (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) := by
    rw [latticeIsometry_apply]
    exact isInvariant_cubicalTransformation_gibbsSpecification _ ν β
      (fun x i ↦ AffineSignedPerm.smul_add_single g x i) (wilsonEnergy_mul_mul_inv ρ)
      (wilsonEnergy_inv ρ)
  exact hinv.map_isGibbsMeasure (by exact hμG)

end Isometry

/-! ### The law of the two arrays of a block is symmetric -/

section Swap

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [TopologicalSpace.PseudoMetrizableSpace G] {n : Type} [Fintype n] [DecidableEq n]

/-- **YM4/LP (eq:lp-adjacent-antisymmetry), in law form**: under a periodic Wilson DLR state
(`β > 0`) the two arrays of a block of the layer `x_μ = 0` (`transportedPair`) are exchangeable —
the law of the pair is invariant under the swap (`integral_transportedPair_eq_zero_of_antisymm` at
`f − f ∘ swap` for every bounded continuous `f`). -/
theorem map_swap_transportedPair (ρ : G →ₜ* unitaryGroup n ℂ) (hρ : Function.Injective ρ)
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    {β : ℝ} (hβ : 0 < β)
    {μG : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμG : μG ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (hper : IsLatticePeriodic (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)))
    (μ : Fin (d + 1)) {B : Type} [Finite B]
    (bond : B → LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) (hinj : Function.Injective bond)
    (hbond : ∀ b, (bond b).site μ = 0 ∧ (bond b).dir ≠ μ) :
    (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)).map
        (Prod.swap ∘ transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond) =
      (μG : Measure _).map (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond) := by
  have hm := measurable_transportedPair (G := G) (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) μ bond
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hY := integral_transportedPair_eq_zero_of_antisymm ρ hρ ν hβ hμG hper μ bond hinj hbond
    ⟨fun x ↦ f x - f x.swap, f.continuous.sub (f.continuous.comp continuous_swap)⟩
    fun x y ↦ by simp
  have hi1 : Integrable (fun U ↦ f (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond U))
      (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) :=
    Integrable.of_bound (f.continuous.measurable.comp hm).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun U ↦ f.norm_coe_le_norm _)
  have hi2 : Integrable (fun U ↦ f (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond U).swap)
      (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) :=
    Integrable.of_bound ((f.continuous.comp continuous_swap).measurable.comp
      hm).aestronglyMeasurable ‖f‖ (Eventually.of_forall fun U ↦ f.norm_coe_le_norm _)
  rw [integral_map (measurable_swap.comp hm).aemeasurable
      f.continuous.aestronglyMeasurable,
    integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  simp only [ContinuousMap.coe_mk] at hY
  rw [integral_sub hi1 hi2, sub_eq_zero] at hY
  exact hY.symm

end Swap

/-! ### The slab of the two layers next to a bond mirror -/

section Slab

variable {G : Type*} [Group G]

/-- On a slab `Λ' ⊆ [0, 1]` whose bonds of the layer `x_μ = 1` lie above its bonds of the layer
`x_μ = 0`, the glued field does not read the rest of the stack. -/
theorem stackGlue_congr_rest (μ : Fin (d + 1))
    {Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))}
    (hDΛ : ∀ l ∈ Λ, l.site μ = 1 → l.dir ≠ μ → l ∈ blockAbove μ 0 Λ)
    (w u : blockAbove μ 0 Λ → G)
    (r r' : (layerStack μ 1 1 \ (blockAbove μ 0 Λ : Set _) : Set _) → G)
    {l : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))} (hl : l ∈ Λ) :
    stackGlue μ 1 1 (blockAbove μ 0 Λ) (w, u, r) l =
      stackGlue μ 1 1 (blockAbove μ 0 Λ) (w, u, r') l := by
  classical
  unfold stackGlue
  by_cases h1 : l ∈ blockAbove μ 0 Λ
  · simp only [h1, dite_true]
  · have h2 : l ∉ layerStack μ 1 1 \ (blockAbove μ 0 Λ : Set _) := by
      rintro ⟨hst, -⟩
      refine h1 (hDΛ l hl (le_antisymm ?_ hst.1) fun hdir ↦ ?_)
      · have := hst.2
        have h0 : (0 : ℤ) ≤ (Pi.single l.dir (1 : ℤ) : Fin (d + 1) → ℤ) μ := by
          simp only [Pi.single_apply]; split_ifs <;> omega
        simp only [Pi.add_apply] at this
        omega
      · have := hst.2
        simp only [Pi.add_apply, hdir, Pi.single_eq_same] at this
        have := hst.1
        omega
    simp only [h1, dite_false, h2]

/-- **A common gauge of the two arrays is a gauge of the slab**: on a slab `Λ ⊆ [0, 1]` whose bonds
of the layer `x_μ = 1` lie above its bonds of the layer `x_μ = 0`, gauging both arrays of the
block above `Λ` by `h` at the sites of the layer `x_μ = 0` is gauging the glued field by `h` on the
layer `x_μ = 0` and by `h(· − e_μ)` on the layer `x_μ = 1` (the glued time links are `1`). -/
theorem stackGlue_gaugeTransform (μ : Fin (d + 1))
    {Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))}
    (hΛ : (Λ : Set _) ⊆ layerStack μ 0 1)
    (hDΛ : ∀ l ∈ Λ, l.site μ = 1 → l.dir ≠ μ → l ∈ blockAbove μ 0 Λ)
    (h : (Fin (d + 1) → ℤ) → G) (w u : blockAbove μ 0 Λ → G)
    (r : (layerStack μ 1 1 \ (blockAbove μ 0 Λ : Set _) : Set _) → G)
    {l : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))} (hl : l ∈ Λ) :
    stackGlue μ 1 1 (blockAbove μ 0 Λ)
        (gaugeTransform (fun b : blockAbove μ 0 Λ ↦ b.1.site - Pi.single μ 1)
          (fun b : blockAbove μ 0 Λ ↦ b.1.site - Pi.single μ 1 + Pi.single b.1.dir 1) h w,
        gaugeTransform (fun b : blockAbove μ 0 Λ ↦ b.1.site - Pi.single μ 1)
          (fun b : blockAbove μ 0 Λ ↦ b.1.site - Pi.single μ 1 + Pi.single b.1.dir 1) h u, r) l =
      gaugeTransform LatticeLink.site
        (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ))
        (fun z ↦ if z μ = 0 then h z else h (z - Pi.single μ 1))
        (stackGlue μ 1 1 (blockAbove μ 0 Λ) (w, u, r)) l := by
  classical
  obtain ⟨hl1, hl2⟩ := hΛ (Finset.mem_coe.2 hl)
  have hμ1 : (Pi.single μ (1 : ℤ) : Fin (d + 1) → ℤ) μ = 1 := Pi.single_eq_same _ _
  have hsp : ∀ ν : Fin (d + 1), ν ≠ μ → (Pi.single ν (1 : ℤ) : Fin (d + 1) → ℤ) μ = 0 :=
    fun ν hν ↦ Pi.single_eq_of_ne (Ne.symm hν) _
  have h0 : (0 : ℤ) ≤ (Pi.single l.dir (1 : ℤ) : Fin (d + 1) → ℤ) μ := by
    simp only [Pi.single_apply]; split_ifs <;> omega
  simp only [Pi.add_apply] at hl2
  unfold stackGlue
  simp only [gaugeTransform_apply, LatticeLink.target]
  by_cases h1 : l ∈ blockAbove μ 0 Λ
  · obtain ⟨hs1, hd1⟩ := site_dir_of_mem_blockAbove l h1
    have ht : (l.site + Pi.single l.dir (1 : ℤ) : Fin (d + 1) → ℤ) μ ≠ 0 := by
      simp only [Pi.add_apply, hsp _ hd1]; omega
    simp only [h1, dite_true, show l.site μ ≠ 0 by omega, ht, ite_false,
      show l.site + Pi.single l.dir 1 - Pi.single μ 1 = l.site - Pi.single μ 1 +
        Pi.single l.dir 1 by abel]
  · have h2 : l ∉ layerStack μ 1 1 \ (blockAbove μ 0 Λ : Set _) := by
      rintro ⟨hst, -⟩
      have := hst.2
      simp only [Pi.add_apply] at this
      refine h1 (hDΛ l hl (by have := hst.1; omega) fun hdir ↦ ?_)
      rw [hdir, hμ1] at this
      have := hst.1
      omega
    simp only [h1, dite_false, h2]
    by_cases h3 : (⟨l.site + Pi.single μ 1, l.dir⟩ : LatticeLink _ _) ∈ blockAbove μ 0 Λ
    · obtain ⟨hs3, hd3⟩ := site_dir_of_mem_blockAbove _ h3
      have hs0 : l.site μ = 0 := by simp only [Pi.add_apply, hμ1] at hs3; omega
      have ht : (l.site + Pi.single l.dir (1 : ℤ) : Fin (d + 1) → ℤ) μ = 0 := by
        simp only [Pi.add_apply, hsp _ hd3, hs0, add_zero]
      simp only [h3, dite_true, hs0, ht, ite_true, add_sub_cancel_right]
    · -- a time link of the slab: glued to `1`
      have hdir : l.dir = μ := by
        by_contra hd
        rcases (show l.site μ = 0 ∨ l.site μ = 1 by
          rw [hsp _ hd] at hl2; omega) with hs | hs
        · exact h3 (Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨hl, hs, hd⟩, rfl⟩)
        · exact h1 (hDΛ l hl hs hd)
      have hs0 : l.site μ = 0 := by rw [hdir, hμ1] at hl2; omega
      obtain ⟨x, ν⟩ := l
      simp only at hdir hs0 h3 ⊢
      subst ν
      have ht : (x + Pi.single μ (1 : ℤ) : Fin (d + 1) → ℤ) μ ≠ 0 := by
        simp only [Pi.add_apply, hμ1, hs0]; omega
      simp only [h3, dite_false, hs0, ite_true, ht, ite_false, add_sub_cancel_right, mul_one,
        mul_inv_cancel]

/-- **The arrays of the block above `Λ` read in the layer `x_μ = 1`** (`transportUp` and the block
itself) are the pair of the block below (`transportedPair`, read in the layer `x_μ = 0`) gauged by
the inverse time links at the sites of the layer `x_μ = 0`. -/
theorem transportUp_eq_gaugeTransform_transportedPair (μ : Fin (d + 1))
    (Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))
    (ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) :
    ((fun b : blockAbove μ 0 Λ ↦ transportUp μ ω b), (fun b : blockAbove μ 0 Λ ↦ ω b)) =
      (gaugeTransform (fun b : blockAbove μ 0 Λ ↦ b.1.site - Pi.single μ 1)
          (fun b : blockAbove μ 0 Λ ↦ b.1.site - Pi.single μ 1 + Pi.single b.1.dir 1)
          (fun z ↦ (ω ⟨z, μ⟩)⁻¹)
          (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ
            (fun b : blockAbove μ 0 Λ ↦ ⟨b.1.site - Pi.single μ 1, b.1.dir⟩) ω).1,
        gaugeTransform (fun b : blockAbove μ 0 Λ ↦ b.1.site - Pi.single μ 1)
          (fun b : blockAbove μ 0 Λ ↦ b.1.site - Pi.single μ 1 + Pi.single b.1.dir 1)
          (fun z ↦ (ω ⟨z, μ⟩)⁻¹)
          (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ
            (fun b : blockAbove μ 0 Λ ↦ ⟨b.1.site - Pi.single μ 1, b.1.dir⟩) ω).2) := by
  refine Prod.ext (funext fun b ↦ ?_) (funext fun b ↦ ?_)
  · simp only [transportUp, transportedPair, gaugeTransform_apply, inv_inv]
  · simp only [transportedPair, gaugeTransform_apply, inv_inv, sub_add_cancel]
    group

end Slab

/-! ### The bond reflection of the slab -/

section SlabReflection

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]

/-- **The bond reflection exchanges the two arrays**: the arrays of the block above `Λ` (read in
the layer `x_μ = 1`) of the reflected field are the pair of the block below, swapped. -/
theorem transportUp_bondReflection (μ : Fin (d + 1))
    (Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))
    (ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) :
    ((fun b : blockAbove μ 0 Λ ↦ transportUp μ ((latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1)).toFun ω) b),
      (fun b : blockAbove μ 0 Λ ↦ (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1)).toFun ω b)) =
      Prod.swap (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ
        (fun b : blockAbove μ 0 Λ ↦ ⟨b.1.site - Pi.single μ 1, b.1.dir⟩) ω) := by
  have hμ1 : (Pi.single μ (1 : ℤ) : Fin (d + 1) → ℤ) μ = 1 := Pi.single_eq_same _ _
  refine Prod.ext (funext fun b ↦ ?_) (funext fun b ↦ ?_)
  · obtain ⟨hs, hd⟩ := site_dir_of_mem_blockAbove b.1 b.2
    have hy : (b.1.site - Pi.single μ 1 : Fin (d + 1) → ℤ) μ = 0 := by
      simp only [Pi.sub_apply, hs, hμ1]; omega
    have hy' : (b.1.site - Pi.single μ 1 + Pi.single b.1.dir 1 : Fin (d + 1) → ℤ) μ = 0 := by
      simp only [Pi.add_apply, hy, Pi.single_eq_of_ne (Ne.symm hd), add_zero]
    simp only [transportUp, toFun_bondReflection, hd, ite_true, ite_false,
      bondReflection_smul_of_eq_zero μ hy, bondReflection_smul_of_eq_zero μ hy',
      add_sub_cancel_right, inv_inv, transportedPair, Prod.swap_prod_mk]
  · obtain ⟨hs, hd⟩ := site_dir_of_mem_blockAbove b.1 b.2
    have hy : (b.1.site - Pi.single μ 1 : Fin (d + 1) → ℤ) μ = 0 := by
      simp only [Pi.sub_apply, hs, hμ1]; omega
    have hb : b.1.site = b.1.site - Pi.single μ 1 + Pi.single μ 1 := (sub_add_cancel _ _).symm
    simp only [toFun_bondReflection, hd, ite_false, transportedPair, Prod.swap_prod_mk]
    rw [hb, bondReflection_smul_add_of_eq_zero μ hy]
    simp

end SlabReflection

/-! ### The base case: the slab next to a bond mirror -/

section Base

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [TopologicalSpace.PseudoMetrizableSpace G] {n : Type} [Fintype n] [DecidableEq n]

/-- **A periodic Wilson DLR state and its bond reflection agree on the slab `[0, 1]`** (YM4/LP
L945–950, the first step of the proof of `lp:thm-link-symmetry`): a local test of the slab is
averaged over the gauges of its sites, which makes it a function `Ψ` of the two arrays of the block
above it read in the layer `x_μ = 1` (`gaugeTransform_eq_stackGlue`), invariant under a common gauge
of the arrays (`stackGlue_gaugeTransform`); the arrays are the pair of the block below gauged by
the time links (`transportUp_eq_gaugeTransform_transportedPair`), and swapped for the reflected
field (`transportUp_bondReflection`); the law of the pair is symmetric (`map_swap_transportedPair`,
LP (eq:lp-adjacent-antisymmetry)). -/
theorem map_bondReflection_eq_on_layerStack_zero_one (ρ : G →ₜ* unitaryGroup n ℂ)
    (hρ : Function.Injective ρ) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    {β : ℝ} (hβ : 0 < β)
    {μG : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμG : μG ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (hper : IsLatticePeriodic (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)))
    (μ : Fin (d + 1)) :
    ∀ A, MeasurableSet[cylinderEvents (layerStack μ 0 1)] A →
      (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)).map
        (latticeIsometry (R := ℤ) (G := G)
          (mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1)).toFun A =
        (μG : Measure _) A := by
  classical
  set T := latticeIsometry (R := ℤ) (G := G)
    (mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1) with hT
  have hμT : (⟨(μG : Measure _).map T.toFun,
      (Measure.isProbabilityMeasure_map_iff T.measurable_toFun.aemeasurable).2 inferInstance⟩ :
        ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ∈
      GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) :=
    map_mem_GP_latticeIsometry ρ ν β hμG _
  refine Specification.eq_on_cylinderEvents_of_forall_finset _ fun Λ hΛ A hA ↦ ?_
  -- the slab `Λ'`: `Λ` and the bonds under its bonds of the layer `x_μ = 1`
  set Λ' : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) := Λ ∪
    (Λ.filter fun l ↦ l.site μ = 1 ∧ l.dir ≠ μ).image
      fun l ↦ (⟨l.site - Pi.single μ 1, l.dir⟩ : LatticeLink _ _) with hΛ'd
  have hμ1 : (Pi.single μ (1 : ℤ) : Fin (d + 1) → ℤ) μ = 1 := Pi.single_eq_same _ _
  have hΛ' : (Λ' : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))) ⊆ layerStack μ 0 1 := by
    intro l hl
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hl) with hl | hl
    · exact hΛ (Finset.mem_coe.2 hl)
    · obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hl'
      exact mem_layerStack_of_site_eq le_rfl zero_le_one (by simp [h1]) h2
  have hDΛ : ∀ l ∈ Λ', l.site μ = 1 → l.dir ≠ μ → l ∈ blockAbove μ 0 Λ' := by
    intro l hl h1 h2
    have hlΛ : l ∈ Λ := by
      rcases Finset.mem_union.1 hl with hl | hl
      · exact hl
      · obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hl
        obtain ⟨-, h1', -⟩ := Finset.mem_filter.1 hl'
        simp [h1'] at h1
    refine Finset.mem_image.2 ⟨⟨l.site - Pi.single μ 1, l.dir⟩, Finset.mem_filter.2
      ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨hlΛ, h1, h2⟩, rfl⟩),
        by simp [h1], h2⟩, by simp⟩
  set V : Finset (Fin (d + 1) → ℤ) := Λ'.image LatticeLink.site ∪
    Λ'.image (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) with hV
  set D := blockAbove μ 0 Λ' with hDd
  have hAm : MeasurableSet A := cylinderEvents_le_pi _ hA
  have hAΛ' : MeasurableSet[cylinderEvents (Λ' : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))]
      A := cylinderEvents_mono (Finset.coe_subset.2 Finset.subset_union_left) _ hA
  set F : (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) → ℝ := A.indicator fun _ ↦ 1 with hFd
  have hFm : Measurable F := measurable_const.indicator hAm
  have hFb : ∃ C, ∀ ω, |F ω| ≤ C := ⟨1, fun ω ↦ by by_cases h : ω ∈ A <;> simp [hFd, h]⟩
  set Fbar : (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) → ℝ := fun ω ↦
    ∫ h, F (gaugeTransform LatticeLink.site
      (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ))
      (fun x ↦ if hx : x ∈ V then h ⟨x, hx⟩ else 1) ω) ∂Measure.pi (fun _ : V ↦ ν) with hFbar
  have hFbm : Measurable Fbar :=
    ((hFm.comp (measurable_gaugeTransform_finGauge (G := G) LatticeLink.site
      (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ))
        V)).stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : V ↦ ν)).measurable
  have hFbb : ∀ ω, |Fbar ω| ≤ 1 := fun ω ↦ by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun k ↦ ?_)).trans
      (by rw [probReal_univ, mul_one])
    by_cases h : gaugeTransform LatticeLink.site
      (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ))
      (fun x ↦ if hx : x ∈ V then k ⟨x, hx⟩ else 1) ω ∈ A <;> simp [hFd, h]
  -- the average reads `Λ'` only
  have hloc : ∀ ω ω' : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G,
      (∀ l ∈ Λ', ω l = ω' l) → Fbar ω = Fbar ω' := by
    intro ω ω' h
    refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
    have hmem := Specification.mem_iff_of_measurableSet_cylinderEvents hAΛ'
      (ω := gaugeTransform LatticeLink.site
        (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ))
        (fun x ↦ if hx : x ∈ V then k ⟨x, hx⟩ else 1) ω)
      (ω' := gaugeTransform LatticeLink.site
        (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ))
        (fun x ↦ if hx : x ∈ V then k ⟨x, hx⟩ else 1) ω')
      fun l hl ↦ by simp only [gaugeTransform_apply, h l (Finset.mem_coe.1 hl)]
    simp only [hFd, Set.indicator, hmem]
  -- a gauge equal on the end points of `Λ'` acts alike on `Λ'`
  have hgauge : ∀ (g g' : (Fin (d + 1) → ℤ) → G), (∀ x ∈ V, g x = g' x) →
      ∀ ω, ∀ l ∈ Λ', gaugeTransform LatticeLink.site
        (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) g ω l =
          gaugeTransform LatticeLink.site
            (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) g' ω l := by
    intro g g' hg ω l hl
    simp only [gaugeTransform_apply]
    rw [hg _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl)),
      hg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl))]
  set Ψ : (D → G) × (D → G) → ℝ := fun x ↦ Fbar (stackGlue μ 1 1 D (x.1, x.2, fun _ ↦ 1))
    with hΨd
  have hΨm : Measurable Ψ := hFbm.comp ((measurable_stackGlue μ 1 1 D).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  -- (i) the average is a function of the arrays of the block above `Λ'`
  have hfix : ∀ ω, Fbar ω = Ψ ((fun b : D ↦ transportUp μ ω b), (fun b : D ↦ ω b)) := by
    intro ω
    have hinv := integral_gaugeTransform_mul (G := G) LatticeLink.site
      (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) V ν F
      (fun x ↦ if x.1 μ = 0 then (ω ⟨x.1, μ⟩)⁻¹ else 1) ω
    refine hinv.symm.trans (hloc _ _ fun l hl ↦ ?_)
    have key := gaugeTransform_eq_stackGlue μ (by norm_num : (1 : ℤ) = 0 + 1) hΛ' ω hl
    rw [stackGlue_congr_rest μ hDΛ _ _ (fun _ ↦ 1) _ hl, ← key]
    refine hgauge _ _ (fun x hx ↦ ?_) ω l hl
    simp only [hx, dite_true, layerSites, Finset.mem_filter]
    by_cases h0 : x μ = 0
    · simp [h0, hV ▸ hx]
    · simp [h0]
  -- (ii) `Ψ` is invariant under a common gauge of the two arrays
  have hcg : ∀ (h : (Fin (d + 1) → ℤ) → G) (x : (D → G) × (D → G)),
      Ψ (gaugeTransform (fun b : D ↦ b.1.site - Pi.single μ 1)
          (fun b : D ↦ b.1.site - Pi.single μ 1 + Pi.single b.1.dir 1) h x.1,
        gaugeTransform (fun b : D ↦ b.1.site - Pi.single μ 1)
          (fun b : D ↦ b.1.site - Pi.single μ 1 + Pi.single b.1.dir 1) h x.2) = Ψ x := by
    intro h x
    have hinv := integral_gaugeTransform_mul (G := G) LatticeLink.site
      (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) V ν F
      (fun z ↦ if z.1 μ = 0 then h z.1 else h (z.1 - Pi.single μ 1))
      (stackGlue μ 1 1 D (x.1, x.2, fun _ ↦ 1))
    refine (hloc _ _ fun l hl ↦ ?_).trans hinv
    rw [stackGlue_gaugeTransform μ hΛ' hDΛ h x.1 x.2 _ hl]
    refine hgauge _ _ (fun z hz ↦ ?_) _ l hl
    simp [hz]
  -- (iii) the integrals
  have hbond : ∀ b : D, (⟨b.1.site - Pi.single μ 1, b.1.dir⟩ :
      LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))).site μ = 0 ∧ b.1.dir ≠ μ := fun b ↦ by
    obtain ⟨hs, hd⟩ := site_dir_of_mem_blockAbove b.1 b.2
    exact ⟨by simp only [Pi.sub_apply, hs, hμ1]; omega, hd⟩
  have hinj : Function.Injective fun b : D ↦
      (⟨b.1.site - Pi.single μ 1, b.1.dir⟩ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) := by
    intro b b' hbb'
    simp only [LatticeLink.mk.injEq, sub_left_inj] at hbb'
    exact Subtype.ext (LatticeLink.ext hbb'.1 hbb'.2)
  have hpm := measurable_transportedPair (G := G) (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) μ
    (fun b : D ↦ (⟨b.1.site - Pi.single μ 1, b.1.dir⟩ :
      LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))
  have havg : ∀ μ₀ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G),
      μ₀ ∈ GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) →
      (μ₀ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)).real A =
        ∫ ω, Fbar ω ∂(μ₀ : Measure _) := fun μ₀ hμ₀ ↦ by
    rw [← integral_indicator_one hAm]
    exact integral_eq_integral_integral_gaugeTransform LatticeLink.site
      (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) V ν
      (fun k ↦ measurePreserving_gaugeTransform_of_mem_GP ρ ν β hμ₀ V
        fun x hx ↦ by simp [hx]) hFm hFb
  have h1 : (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)).real A =
      ∫ ω, Ψ (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ
        (fun b : D ↦ ⟨b.1.site - Pi.single μ 1, b.1.dir⟩) ω) ∂(μG : Measure _) := by
    rw [havg μG hμG]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [hfix ω, transportUp_eq_gaugeTransform_transportedPair μ Λ' ω]
    exact hcg _ _
  have h2 : ((μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)).map T.toFun).real A =
      ∫ ω, Ψ (Prod.swap (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ
        (fun b : D ↦ ⟨b.1.site - Pi.single μ 1, b.1.dir⟩) ω)) ∂(μG : Measure _) := by
    refine (havg _ hμT).trans ?_
    change ∫ ω, Fbar ω ∂((μG : Measure _).map T.toFun) = _
    rw [integral_map T.measurable_toFun.aemeasurable hFbm.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [hfix, ← transportUp_bondReflection μ Λ' ω]
  have hswap := map_swap_transportedPair ρ hρ ν hβ hμG hper μ _ hinj hbond
  have h3 : ∫ ω, Ψ (Prod.swap (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ
        (fun b : D ↦ ⟨b.1.site - Pi.single μ 1, b.1.dir⟩) ω)) ∂(μG : Measure _) =
      ∫ ω, Ψ (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ
        (fun b : D ↦ ⟨b.1.site - Pi.single μ 1, b.1.dir⟩) ω) ∂(μG : Measure _) := by
    calc _ = ∫ x, Ψ x ∂(μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)).map
          (Prod.swap ∘ transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ
            (fun b : D ↦ ⟨b.1.site - Pi.single μ 1, b.1.dir⟩)) :=
          (integral_map (f := Ψ) (measurable_swap.comp hpm).aemeasurable
            hΨm.aestronglyMeasurable).symm
      _ = ∫ x, Ψ x ∂(μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)).map
          (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ
            (fun b : D ↦ ⟨b.1.site - Pi.single μ 1, b.1.dir⟩)) := by rw [hswap]
      _ = _ := integral_map (f := Ψ) hpm.aemeasurable hΨm.aestronglyMeasurable
  have hreal : ((μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)).map
      T.toFun).real A = (μG : Measure _).real A := by
    rw [h2, h3, h1]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hreal

end Base

/-! ### Bond-reflection symmetry -/

section Symmetry

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [TopologicalSpace.PseudoMetrizableSpace G] {n : Type} [Fintype n] [DecidableEq n]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [BorelSpace G]
  [SecondCountableTopology G] [TopologicalSpace.PseudoMetrizableSpace G] in
/-- The bond reflection maps the links of the stack `[1 − b, 1 − a]` onto those of `[a, b]`. -/
theorem sites_bondReflection_preimage_layerStack_subset [MeasurableInv G] (μ : Fin (d + 1))
    (a b : ℤ) :
    (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1)).sites ⁻¹'
      layerStack μ a b ⊆ layerStack μ (1 - b) (1 - a) := by
  intro l hl
  have hμ1 : (Pi.single μ (1 : ℤ) : Fin (d + 1) → ℤ) μ = 1 := Pi.single_eq_same _ _
  have hθ : (mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1 • l.site) μ =
      1 - l.site μ := by
    rw [bondReflection_smul]; simp; ring
  rw [Set.mem_preimage, sites_bondReflection] at hl
  by_cases hd : l.dir = μ
  · simp only [hd, ite_true] at hl
    obtain ⟨h1, h2⟩ := hl
    simp only [Pi.sub_apply, hθ, hμ1, Pi.add_apply, sub_add_cancel] at h1 h2
    refine ⟨by omega, ?_⟩
    simp only [Pi.add_apply, hd, hμ1]
    omega
  · simp only [hd, ite_false] at hl
    obtain ⟨h1, h2⟩ := hl
    simp only [hθ, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hd), add_zero] at h1 h2
    refine ⟨by omega, ?_⟩
    simp only [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hd), add_zero]
    omega

/-- **YM4/LP Theorem `lp:thm-link-symmetry`, at the bond mirror `x_μ = ½`** (L657–662, proof
L945–971 in uniqueness form): for `β > 0`, a compact metrizable group `G` with a faithful
continuous unitary representation and its Haar probability, every periodic Wilson DLR state on
the bonds of `ℤ^{d+1}` is invariant under the reflection `x_μ ↦ 1 − x_μ`. The state and its
reflection agree on the slab `[0, 1]` (`map_bondReflection_eq_on_layerStack_zero_one`), hence on
every stack `[−k, 1]` (`eq_on_layerStack_sub_one`), hence by reflection on every stack `[0, c]`,
hence on every stack `[−k, c]`, hence everywhere. -/
theorem measurePreserving_bondReflection (ρ : G →ₜ* unitaryGroup n ℂ) (hρ : Function.Injective ρ)
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} (hβ : 0 < β)
    {μG : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμG : μG ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (hper : IsLatticePeriodic (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)))
    (μ : Fin (d + 1)) :
    MeasurePreserving (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1)).toFun
      (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μG := by
  set T := latticeIsometry (R := ℤ) (G := G)
    (mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1) with hT
  set μT : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) :=
    ⟨(μG : Measure _).map T.toFun,
      (Measure.isProbabilityMeasure_map_iff T.measurable_toFun.aemeasurable).2 inferInstance⟩
    with hμTd
  have hμT : μT ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) :=
    map_mem_GP_latticeIsometry ρ ν β hμG _
  have hTT : ∀ ω, T.toFun (T.toFun ω) = ω := fun ω ↦ by
    have e : (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1 *
          mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1)).toFun ω =
        T.toFun (T.toFun ω) := by
      rw [map_mul]
      exact Transformation.comp_toFun _ _ ω
    rw [← e, mirrorReflection_mul_self, map_one]
    exact Transformation.id_toFun ω
  -- downward from a stack `[a, b]`
  have hdown : ∀ (a b : ℤ), a < b →
      (∀ A, MeasurableSet[cylinderEvents (layerStack μ a b)] A →
        (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) A = (μT : Measure _) A) →
      ∀ k : ℕ, ∀ A, MeasurableSet[cylinderEvents (layerStack μ (a - k) b)] A →
        (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) A =
          (μT : Measure _) A := by
    intro a b hab h k
    induction k with
    | zero =>
      intro A hA
      rw [Nat.cast_zero, sub_zero] at hA
      exact h A hA
    | succ k ih =>
      have := eq_on_layerStack_sub_one ρ hρ ν hβ hμG hμT μ (by omega : a - k < b) ih
      intro A hA
      rw [Nat.cast_succ, ← sub_sub] at hA
      exact this A hA
  -- the slab, then the stacks `[−k, 1]`
  have h01 := hdown 0 1 zero_lt_one fun A hA ↦
    (map_bondReflection_eq_on_layerStack_zero_one ρ hρ ν hβ hμG hper μ A hA).symm
  -- by reflection, the stacks `[0, c + 1]`
  have h0c : ∀ c : ℕ, ∀ A, MeasurableSet[cylinderEvents (layerStack μ 0 (c + 1))] A →
      (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) A = (μT : Measure _) A := by
    intro c A hA
    have hpre : MeasurableSet[cylinderEvents (layerStack μ (0 - c) 1)] (T.toFun ⁻¹' A) := by
      have hm := T.measurable_toFun_cylinderEvents (layerStack μ 0 (c + 1))
      refine cylinderEvents_mono ?_ _ (hm hA)
      have := sites_bondReflection_preimage_layerStack_subset (G := G) μ 0 (c + 1)
      simpa using this
    have hAm : MeasurableSet A := cylinderEvents_le_pi _ hA
    have hTA : T.toFun ⁻¹' (T.toFun ⁻¹' A) = A := by
      ext ω; simp [hTT]
    have hμTd' : (μT : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) =
        (μG : Measure _).map T.toFun := rfl
    rw [hμTd', Measure.map_apply T.measurable_toFun hAm, h01 c _ hpre, hμTd',
      Measure.map_apply T.measurable_toFun (cylinderEvents_le_pi _ hpre), hTA]
  -- everywhere
  have hall : (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) = μT := by
    refine Measure.ext fun A hA ↦ ?_
    refine Specification.eq_on_cylinderEvents_of_forall_finset Set.univ (fun Λ _ B hB ↦ ?_) A
      (by rw [cylinderEvents_univ]; exact hA)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ l ∈ Λ, -(k : ℤ) ≤ l.site μ ∧ l.site μ ≤ k := by
      refine ⟨(Λ.sup fun l ↦ (l.site μ).natAbs), fun l hl ↦ ?_⟩
      have := Finset.le_sup (f := fun l ↦ (l.site μ).natAbs) hl
      constructor <;> omega
    have hsub : (Λ : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))) ⊆
        layerStack μ (0 - k) (k + 1) := by
      intro l hl
      obtain ⟨h1, h2⟩ := hk l (Finset.mem_coe.1 hl)
      have h0 : (Pi.single l.dir (1 : ℤ) : Fin (d + 1) → ℤ) μ ≤ 1 := by
        simp only [Pi.single_apply]; split_ifs <;> omega
      refine ⟨by omega, ?_⟩
      simp only [Pi.add_apply]
      omega
    exact hdown 0 (k + 1) (by omega) (h0c k) k B (cylinderEvents_mono hsub _ hB)
  exact ⟨T.measurable_toFun, hall.symm⟩

end Symmetry

/-! ### All bond mirrors and the period `2ℤ^{d+1}` -/

section AllBondMirrors

theorem linkShift_linkShift {G : Type*} (v w : Fin (d + 1) → ℤ)
    (U : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) :
    linkShift v (linkShift w U) = linkShift (v + w) U := by
  funext l
  simp only [linkShift, add_assoc]

theorem linkShift_zero {G : Type*} (U : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) :
    linkShift 0 U = U := by
  funext l
  simp [linkShift]

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]

/-- **A bond mirror `2 x_μ = 2k + 1` is the bond mirror `2 x_μ = 1` translated by `k e_μ`.** -/
theorem toFun_mirrorReflection_single_odd (μ : Fin (d + 1)) (k : ℤ)
    (ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) :
    (latticeIsometry (R := ℤ) (G := G) (mirrorReflection (Pi.single μ 1)
        (single_dotProduct_single_dvd_two μ) (2 * k + 1))).toFun ω =
      linkShift (-(k • Pi.single μ 1)) ((latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1)).toFun
          (linkShift (k • Pi.single μ 1) ω)) := by
  funext l
  have hμ1 : (Pi.single μ (1 : ℤ) : Fin (d + 1) → ℤ) μ = 1 := Pi.single_eq_same _ _
  have hθ : ∀ x : Fin (d + 1) → ℤ,
      mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1 •
          (x + -(k • Pi.single μ 1)) + k • Pi.single μ 1 =
        mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) (2 * k + 1) • x := by
    intro x
    rw [mirrorReflection_single_smul, mirrorReflection_single_smul]
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hμ1]
    ring
  have hθ' : ∀ x : Fin (d + 1) → ℤ,
      mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1 •
          (x + -(k • Pi.single μ 1)) - Pi.single μ 1 + k • Pi.single μ 1 =
        mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) (2 * k + 1) • x -
          Pi.single μ 1 := by
    intro x
    rw [← hθ x]
    abel
  by_cases hd : l.dir = μ
  · simp only [toFun_bondReflection, linkShift, hd, ite_true, hθ']
  · simp only [toFun_bondReflection, linkShift, hd, ite_false, hθ]

/-- **Two parallel bond reflections compose to a translation by two lattice steps**:
`x_μ ↦ 1 − x_μ ↦ 3 − (1 − x_μ) = x_μ + 2`, read on the fields as `linkShift (−2 e_μ)`. -/
theorem toFun_mirrorReflection_three_one (μ : Fin (d + 1))
    (ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) :
    (latticeIsometry (R := ℤ) (G := G) (mirrorReflection (Pi.single μ 1)
        (single_dotProduct_single_dvd_two μ) 3)).toFun ((latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1)).toFun ω) =
      linkShift (-(2 • Pi.single μ 1)) ω := by
  funext l
  have hμ1 : (Pi.single μ (1 : ℤ) : Fin (d + 1) → ℤ) μ = 1 := Pi.single_eq_same _ _
  have hs : ∀ x : Fin (d + 1) → ℤ,
      mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1 •
          (mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 3 • x) =
        x + -(2 • Pi.single μ 1) := by
    intro x
    rw [mirrorReflection_single_smul, mirrorReflection_single_smul]
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hμ1]
    ring
  have ht : ∀ x : Fin (d + 1) → ℤ,
      mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 1 •
          (mirrorReflection (Pi.single μ 1) (single_dotProduct_single_dvd_two μ) 3 • x -
            Pi.single μ 1) - Pi.single μ 1 = x + -(2 • Pi.single μ 1) := by
    intro x
    rw [mirrorReflection_single_smul, mirrorReflection_single_smul]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hμ1]
    ring
  by_cases hd : l.dir = μ
  · simp only [toFun_bondReflection, linkShift, hd, ite_true, inv_inv, ht]
  · simp only [toFun_bondReflection, linkShift, hd, ite_false, hs]

variable [TopologicalSpace G] [OpensMeasurableSpace G] [MeasurableMul₂ G] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- **A translate of a Wilson DLR state is a Wilson DLR state.** -/
theorem map_linkShift_isGibbsMeasure (ρ : G →ₜ* unitaryGroup n ℂ) (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsInvInvariant] (β : ℝ)
    {μG : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμG : μG ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (v : Fin (d + 1) → ℤ) :
    Specification.IsGibbsMeasure (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β)
      ((μG : Measure _).map (linkShift v)) := by
  have hinv : Specification.IsInvariant (cubicalTransformation (G := G)
      (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) (Equiv.addRight (-v)) 1 1)
      (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) :=
    isInvariant_cubicalTransformation_gibbsSpecification _ ν β
      (fun x i ↦ by simp only [Equiv.coe_addRight, Pi.one_apply, Units.val_one, one_smul,
        Equiv.Perm.coe_one, id_eq]; abel)
      (wilsonEnergy_mul_mul_inv ρ) (wilsonEnergy_inv ρ)
  have h := hinv.map_isGibbsMeasure (μ := (μG : Measure _)) (by exact hμG)
  rwa [← actionShift_eq_cubicalTransformation, actionShift_neg_toFun_eq_linkShift] at h

omit [Group G] [TopologicalSpace G] [OpensMeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G] in
/-- **A translate of a periodic law is periodic** (the translations commute). -/
theorem isLatticePeriodic_map_linkShift
    {μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hper : IsLatticePeriodic μG) (w : Fin (d + 1) → ℤ) :
    IsLatticePeriodic (μG.map (linkShift w)) := by
  obtain ⟨Γ, hΓ, h⟩ := hper
  refine ⟨Γ, hΓ, fun v hv ↦ ?_⟩
  have hc : linkShift (G := G) v ∘ linkShift w = linkShift w ∘ linkShift v := by
    funext U
    simp only [Function.comp_apply, linkShift_linkShift, add_comm]
  rw [Measure.map_map (measurable_linkShift v) (measurable_linkShift w), hc,
    ← Measure.map_map (measurable_linkShift w) (measurable_linkShift v), h v hv]

end AllBondMirrors

/-! ### `lp:thm-link-symmetry`: every bond mirror and the common period `2ℤ^{d+1}` -/

section LinkSymmetry

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [TopologicalSpace.PseudoMetrizableSpace G] {n : Type} [Fintype n] [DecidableEq n]

/-- **Every bond mirror `2 x_μ = 2k + 1`**: the translate by `k e_μ` of a periodic Wilson DLR
state is one, invariant under the bond reflection `x_μ ↦ 1 − x_μ`
(`measurePreserving_bondReflection`), and the mirror is that one translated
(`toFun_mirrorReflection_single_odd`). -/
theorem measurePreserving_mirrorReflection_single_odd (ρ : G →ₜ* unitaryGroup n ℂ)
    (hρ : Function.Injective ρ) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    {β : ℝ} (hβ : 0 < β)
    {μG : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμG : μG ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (hper : IsLatticePeriodic (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)))
    (μ : Fin (d + 1)) (k : ℤ) :
    MeasurePreserving (latticeIsometry (R := ℤ) (G := G) (mirrorReflection (Pi.single μ 1)
        (single_dotProduct_single_dvd_two μ) (2 * k + 1))).toFun
      (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μG := by
  set w : Fin (d + 1) → ℤ := k • Pi.single μ 1 with hw
  set μ' : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) :=
    ⟨(μG : Measure _).map (linkShift w),
      (Measure.isProbabilityMeasure_map_iff (measurable_linkShift w).aemeasurable).2
        inferInstance⟩ with hμ'
  have hμ'G : μ' ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) :=
    map_linkShift_isGibbsMeasure ρ ν β hμG w
  have hT1 := measurePreserving_bondReflection ρ hρ ν hβ hμ'G
    (isLatticePeriodic_map_linkShift hper w) μ
  have hS : MeasurePreserving (linkShift w)
      (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ' :=
    ⟨measurable_linkShift w, rfl⟩
  have hS' : MeasurePreserving (linkShift (-w)) (μ' : Measure _)
      (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) := by
    refine ⟨measurable_linkShift _, ?_⟩
    change ((μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)).map
      (linkShift w)).map (linkShift (-w)) = _
    rw [Measure.map_map (measurable_linkShift _) (measurable_linkShift w)]
    have hid : linkShift (G := G) (-w) ∘ linkShift w = id := by
      funext U
      simp [linkShift_linkShift, linkShift_zero]
    rw [hid, Measure.map_id]
  have he : (latticeIsometry (R := ℤ) (G := G) (mirrorReflection (Pi.single μ 1)
      (single_dotProduct_single_dvd_two μ) (2 * k + 1))).toFun =
      linkShift (-w) ∘ (latticeIsometry (R := ℤ) (G := G) (mirrorReflection (Pi.single μ 1)
        (single_dotProduct_single_dvd_two μ) 1)).toFun ∘ linkShift w :=
    funext fun ω ↦ toFun_mirrorReflection_single_odd μ k ω
  rw [he]
  exact hS'.comp (hT1.comp hS)

/-- **YM4/LP Theorem `lp:thm-link-symmetry`, bond-reflection symmetry** (L657–662; proof
L945–971 in uniqueness form, see `measurePreserving_bondReflection`): for `β > 0`, a compact
metrizable group `G` with a faithful continuous unitary representation and its Haar probability,
every periodic Wilson DLR state on the bonds of `ℤ^{d+1}` is invariant under the reflection in every
coordinate bond mirror (`mirrorReflection n hn m`, `n ⬝ᵥ n = 1`, i.e. `n = ±e_μ`, and `m` odd: the
mirror `x_μ = ±m/2`), and "in particular" under all translations of `2ℤ^{d+1}`
(`Potential.piPeriods 2`): two parallel bond reflections compose to a translation by two steps
(`toFun_mirrorReflection_three_one`). -/
theorem measurePreserving_mirrorReflection_and_linkShift_of_mem_GP (ρ : G →ₜ* unitaryGroup n ℂ)
    (hρ : Function.Injective ρ) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    {β : ℝ} (hβ : 0 < β)
    {μG : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμG : μG ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (hper : IsLatticePeriodic (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))) :
    (∀ (n : Fin (d + 1) → ℤ) (hn : n ⬝ᵥ n ∣ 2), n ⬝ᵥ n = 1 → ∀ m : ℤ, Odd m →
      MeasurePreserving (latticeIsometry (R := ℤ) (G := G) (mirrorReflection n hn m)).toFun
        (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μG) ∧
    ∀ v ∈ Potential.piPeriods fun _ : Fin (d + 1) ↦ (2 : ℤ),
      MeasurePreserving (linkShift v)
        (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μG := by
  have hodd := measurePreserving_mirrorReflection_single_odd ρ hρ ν hβ hμG hper
  refine ⟨fun n' hn h1 m hm ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨i, u, rfl⟩ := exists_eq_single_of_dotProduct_self_eq_one h1
    obtain ⟨k, rfl⟩ := hm
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact hodd i k
    · have key : ∀ (n'' : Fin (d + 1) → ℤ) (hn'' : n'' ⬝ᵥ n'' ∣ 2), n'' = -Pi.single i 1 →
          mirrorReflection n'' hn'' (2 * k + 1) = mirrorReflection (Pi.single i 1)
            (single_dotProduct_single_dvd_two i) (2 * (-k - 1) + 1) := by
        rintro n'' hn'' rfl
        have h := mirrorReflection_neg (single_dotProduct_single_dvd_two i) hn''
          (2 * (-k - 1) + 1)
        rw [show -(2 * (-k - 1) + 1) = 2 * k + 1 by ring] at h
        exact h
      rw [key _ hn (by simp [Pi.single_neg])]
      exact hodd i (-k - 1)
  · -- the translations preserving the state form a subgroup containing every `2 e_μ`
    let S : AddSubgroup (Fin (d + 1) → ℤ) :=
      { carrier := {v | MeasurePreserving (linkShift v)
          (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μG}
        add_mem' := fun {v w} hv hw ↦ by
          have h := hv.comp hw
          have e : linkShift (G := G) v ∘ linkShift w = linkShift (v + w) :=
            funext fun U ↦ linkShift_linkShift v w U
          rwa [e] at h
        zero_mem' := by
          have e : linkShift (G := G) (0 : Fin (d + 1) → ℤ) = id := funext linkShift_zero
          change MeasurePreserving (linkShift 0) _ _
          rw [e]
          exact MeasurePreserving.id _
        neg_mem' := fun {v} hv ↦ by
          refine ⟨measurable_linkShift _, ?_⟩
          conv_lhs => rw [← hv.map_eq]
          rw [Measure.map_map (measurable_linkShift _) (measurable_linkShift v)]
          have hid : linkShift (G := G) (-v) ∘ linkShift v = id := by
            funext U
            simp [linkShift_linkShift, linkShift_zero]
          rw [hid, Measure.map_id] }
    have h2 : ∀ μ : Fin (d + 1), (2 • Pi.single μ (1 : ℤ) : Fin (d + 1) → ℤ) ∈ S := by
      intro μ
      have h := (hodd μ 1).comp (hodd μ 0)
      have e : (latticeIsometry (R := ℤ) (G := G) (mirrorReflection (Pi.single μ 1)
          (single_dotProduct_single_dvd_two μ) (2 * 1 + 1))).toFun ∘
          (latticeIsometry (R := ℤ) (G := G) (mirrorReflection (Pi.single μ 1)
            (single_dotProduct_single_dvd_two μ) (2 * 0 + 1))).toFun =
          linkShift (-(2 • Pi.single μ 1)) := funext fun ω ↦ by
        simpa using toFun_mirrorReflection_three_one (G := G) μ ω
      rw [e] at h
      simpa using S.neg_mem (show -(2 • Pi.single μ (1 : ℤ)) ∈ S from h)
    obtain ⟨r, rfl⟩ := Potential.mem_piPeriods_const_iff.1 hv
    have hsum : (2 : ℤ) • r = ∑ μ, r μ • (2 • Pi.single μ (1 : ℤ) : Fin (d + 1) → ℤ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
      ring
    have : (2 : ℤ) • r ∈ S := by
      rw [hsum]
      exact S.sum_mem fun μ _ ↦ S.zsmul_mem (h2 μ) _
    exact this

end LinkSymmetry

end LatticeGauge
