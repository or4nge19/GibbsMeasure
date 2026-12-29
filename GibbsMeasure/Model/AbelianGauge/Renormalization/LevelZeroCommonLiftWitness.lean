/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLiftColumns

/-!
# The signed generator map on the covering generators, and a joint witness of the comparison

The common lift of QED3.tex 31a47c5 prop:rgcov-common-lifts (l.13070–13088) and the comparison at
the chamber data of `Renormalization/LevelZeroCommonLiftColumns`.

* `Extraction.copyLegMap_coverGenMap_single`, `Extraction.copyLegMap_comp_coverGenMap`,
  `Extraction.map_copyLegMap_comp_map_coverGenMap`: `Φ ∘ ι^T = ι^{T+1}` on the covering legs over
  `B` ([CV1, Proposition 5.1]: the sign `σ_T σ_{T+1}` of the copy times `σ_T` is `σ_{T+1}`).
* `map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_chamber_singleton`: the
  comparison at the single cube `Ỹ = {0}` with every premise discharged (the box `B` of
  `exists_coverSiteBox`, `z₂ = z₁ ∘ sliceIndexReduce`, the pulled-back connections of any pair on
  the smaller torus).
* `chamberCommonLiftWindow_five`: its numerical hypotheses at `L = 5`, `M = 25`, `K' = 13`,
  `K'' = 39`.

NARROWER THAN THE PRINT: the photon family only, at level zero. Nothing here is a claim about a
mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction OddCover Localization

namespace Extraction

/-- **The signed generator map after the covering generator map of the smaller torus, on a
covering generator** ([CV1, Proposition 5.1]): `Φ (ι^T e_g) = ι^{T+1} e_g`
(`copyLegMap_single_coverLegProj`, `copySign_latticeProj`, `latticeFermionSign_mul_self`). -/
theorem copyLegMap_coverGenMap_single {N₁ N₂ sc : ℕ} [NeZero N₁] [NeZero N₂] (hN : N₁ ∣ N₂)
    {B : Finset (Fin 3 → ℤ)} (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ))) {s : Type*}
    [LinearOrder (ActivityLeg N₁ sc s)] [LinearOrder (ActivityLeg N₂ sc s)]
    [DecidableEq (CoverLeg B sc s ×ₗ Fin 2)] (h2 : 2 * sc < N₁) (g : CoverLeg B sc s ×ₗ Fin 2) :
    copyLegMap hN B sc s (coverGenMap hB (Pi.single g 1)) =
      coverGenMap (injOn_latticeProj_of_dvd hN hB) (Pi.single g 1) := by
  obtain ⟨⟨lg, b⟩, rfl⟩ := toLex.surjective g
  have hsign : coverGenSign N₁ (toLex (lg, b)) *
      copySign N₁ N₂ B (legSite (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg)) =
        coverGenSign N₂ (toLex (lg, b)) := by
    rcases lg with ⟨v, β⟩ | ⟨r, β⟩
    · rw [show legSite (coverLegProj (injOn_latticeProj_of_dvd hN hB) (Sum.inl (v, β))) =
          latticeProj N₂ (v.1 : Fin 3 → ℤ) from rfl,
        copySign_latticeProj (injOn_latticeProj_of_dvd hN hB) v.1.2]
      simp only [coverGenSign, ofLex_toLex, Sum.elim_inl]
      rw [← mul_assoc, latticeFermionSign_mul_self, one_mul]
    · rw [show legSite (coverLegProj (injOn_latticeProj_of_dvd hN hB) (Sum.inr (r, β))) =
          latticeProj N₂ (r.1.1.1 : Fin 3 → ℤ) from rfl,
        copySign_latticeProj (injOn_latticeProj_of_dvd hN hB) r.1.1.1.2]
      simp only [coverGenSign, ofLex_toLex, Sum.elim_inr]
      rw [← mul_assoc, latticeFermionSign_mul_self, one_mul]
  rw [coverGenMap_single, coverGenMap_single, map_smul,
    show coverGenProj hB (toLex (lg, b)) = toLex (coverLegProj hB lg, b) from rfl,
    copyLegMap_single_coverLegProj hN hB h2 lg b, smul_smul, hsign]
  rfl

/-- **`Φ ∘ ι^T = ι^{T+1}` on the covering legs over `B`** (the linear maps). -/
theorem copyLegMap_comp_coverGenMap {N₁ N₂ sc : ℕ} [NeZero N₁] [NeZero N₂] (hN : N₁ ∣ N₂)
    {B : Finset (Fin 3 → ℤ)} (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ))) {s : Type*}
    [Finite s] [LinearOrder (ActivityLeg N₁ sc s)] [LinearOrder (ActivityLeg N₂ sc s)]
    (h2 : 2 * sc < N₁) :
    copyLegMap hN B sc s ∘ₗ coverGenMap hB = coverGenMap (injOn_latticeProj_of_dvd hN hB) := by
  classical
  have : Fintype s := Fintype.ofFinite s
  have : Fintype (CoverLeg B sc s ×ₗ Fin 2) := inferInstanceAs (Fintype (CoverLeg B sc s × Fin 2))
  refine LinearMap.pi_ext' fun g ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.single_apply]
  exact copyLegMap_coverGenMap_single hN hB h2 g

/-- **`Φ ∘ ι^T = ι^{T+1}` on the covering legs over `B`** (the algebra maps; the torus side of
`ι_{X̃}` on the two tori, [CV1, Proposition 5.1]). -/
theorem map_copyLegMap_comp_map_coverGenMap {N₁ N₂ sc : ℕ} [NeZero N₁] [NeZero N₂]
    (hN : N₁ ∣ N₂) {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ))) {s : Type*} [Finite s]
    [LinearOrder (ActivityLeg N₁ sc s)] [LinearOrder (ActivityLeg N₂ sc s)] (h2 : 2 * sc < N₁) :
    (ExteriorAlgebra.map (copyLegMap hN B sc s)).comp (ExteriorAlgebra.map (coverGenMap hB)) =
      ExteriorAlgebra.map (coverGenMap (injOn_latticeProj_of_dvd hN hB)) := by
  rw [ExteriorAlgebra.map_comp_map, copyLegMap_comp_coverGenMap hN hB h2]

end Extraction

/-- **The level-zero comparison at the chamber at a single cube, with every premise discharged**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13288 at `k = 0`, at the flat
polymer `Ỹ = {0}`): at the chamber data with the window conditions of
`map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_chamber`, `3 ≤ K'` and
`10 ≤ L K'`, for every basis, mass, charge, photon coordinates `z₁` of the smaller torus and
connection pair `(𝒜₁, 𝒞₁)` of the smaller torus, there is a set `B` of covering sites on which the
reduction is injective and which contains the sites over the cubes within one of `0`
(`exists_coverSiteBox`), and the signed generator map carries the finite activity of the smaller
torus at the projected family to that of the top torus at its own family, at the photon
coordinates `z₁ ∘ sliceIndexReduce` (the global pullback, l.13195) and the pulled-back
connections. A joint witness of the premises of the chamber comparison. -/
theorem map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_chamber_singleton
    {L M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] (hL : Odd L) (hL2 : 2 ≤ L)
    (hM : Odd M) (hK'' : Odd K'') (h : K' ∣ K'') (hLM : L ∣ M) (hoddM : Odd (M / L))
    (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K')) (hK3 : 3 ≤ K') (h10 : 10 ≤ L * K')
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) M s)]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K''))) M s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) {q : ℝ}
    (hq : q ≠ 0) (α : ℝ) (m' : ℂ)
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) :
    ∃ B : Finset (Fin 3 → ℤ),
      Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) (B : Set (Fin 3 → ℤ)) ∧
      (∀ z, (∀ μ, |latticeCoarse M z μ| ≤ 1) → z ∈ B) ∧
      copyAlgMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) B M s
          (levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α L
            m' (projectedFluctuationFamily hL h
              (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) z₁)
            (connectedPolymers (L * K'))
            (𝒜₁ + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K')))
              (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), 𝒞₁)
            (({0} : Finset (Fin 3 → ℤ)).image (latticeProj (L * K')))) =
        levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K''))))
            (fun x ↦ torusCoarse L (M * K'') (torusCoarse (L ^ 0) (L * (M * K'')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) L 1 ZMod.torusLift) q α L
            m' (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE
              fun Υ ↦ z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
            (connectedPolymers (L * K''))
            ((fun l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) ↦
                𝒜₁ ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L
                  (mul_dvd_mul_left M h))) l.site, l.dir⟩) +
              fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'')))
                (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ),
              fun l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) ↦
                𝒞₁ ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L
                  (mul_dvd_mul_left M h))) l.site, l.dir⟩)
            ((({0} : Finset (Fin 3 → ℤ)).image (latticeProj (L * K'))).image
              (copyLift (mul_dvd_mul_left L h) {0})) := by
  have hZL : treeLength Set.univ (unitCube '' (({0} : Finset (Fin 3 → ℤ)) :
      Set (Fin 3 → ℤ))) ≤ ((0 : ℕ) : ENNReal) := by
    have h0 : treeLength Set.univ (unitCube '' (({0} : Finset (Fin 3 → ℤ)) :
        Set (Fin 3 → ℤ))) = 0 := by
      refine treeLength_eq_zero_of_mem
        (Set.mem_univ (WithLp.toLp 2 fun i ↦ ((0 : Fin 3 → ℤ) i : ℝ))) ?_
      rintro Q ⟨n, hn, rfl⟩
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hn
      subst hn
      exact toLp_mem_unitCube 0
    rw [h0]
    exact zero_le
  have hKK : L * K' ≤ L * K'' :=
    Nat.mul_le_mul_left L (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne K'')) h)
  obtain ⟨B, hB₁, -, hBX1, -, -, -⟩ := exists_coverSiteBox (sc := M) (K₁ := L * K')
    (K₂ := L * K'') (N₁ := L ^ 0 * (L * (M * K'))) (N₂ := L ^ 0 * (L * (M * K''))) (L := 0)
    (by ring) (by ring) (by rw [mul_zero, zero_add]; exact h10)
    (by rw [mul_zero, zero_add]; exact h10.trans hKK) (mem_singleton_self 0) hZL
  have h22 : 2 * L + 1 + 1 ≤ L * K' := by nlinarith
  have hadm : ∀ y ∈ ({0} : Finset (Fin 3 → ℤ)), ∀ y' ∈ ({0} : Finset (Fin 3 → ℤ)), ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ) := by
    intro y hy y' hy' μ
    rw [mem_singleton.1 hy, mem_singleton.1 hy', sub_self, zero_add]
    exact_mod_cast (show 1 + (2 * L + 1) ≤ L * K' by rw [add_comm]; exact h22)
  refine ⟨B, hB₁, fun z hz ↦ hBX1 z 0 (mem_singleton_self 0) fun μ ↦ by simpa using hz μ, ?_⟩
  exact map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_chamber hL hL2 hM hK''
    h hLM hoddM h4 h3 bE rfl γ w ρ m Γ bL hq α m' z₁ _ hadm hB₁ hBX1 (fun Υ _ ↦ rfl) 𝒜₁ 𝒞₁ _ _
    (fun l _ ↦ ⟨by simp only [linkLatticeProj, torusReduce_latticeProj],
      by simp only [linkLatticeProj, torusReduce_latticeProj]⟩) subset_rfl

/-- **The numerical hypotheses of the single-cube comparison hold at `L = 5`, `M = 25`, `K' = 13`,
`K'' = 39`.** -/
theorem chamberCommonLiftWindow_five :
    Odd 5 ∧ 2 ≤ 5 ∧ Odd 25 ∧ Odd 39 ∧ 13 ∣ 39 ∧ 5 ∣ 25 ∧ Odd (25 / 5) ∧ 4 * 5 < 25 ∧
      3 * 25 + 5 ≤ 5 * (25 * 13) ∧ 3 ≤ 13 ∧ 10 ≤ 5 * 13 := by
  decide

end AbelianGauge
