/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLiftLocalTerm

/-!
# A joint witness of the local-term comparison along the common lift

The premises of
`exists_measurePreserving_copyAlgMap_val_liftContinuous_levelZeroFiniteActivity_chamber`
(`Renormalization/LevelZeroCommonLiftLocalTerm`) hold together at the single cube `Ỹ = {0}`: the
set `B` of covering sites is the box of `exists_coverSiteBox`, the connections of the top torus
are the pullbacks of those of the smaller torus (QED3.tex 31a47c5 l.13195, "first compare a
connection pair with its global pullback"), and the conclusion holds with a measure-preserving map
of the box coordinates. The numerical hypotheses are those of `chamberCommonLiftWindow_five`
(`L = 5`, `M = 25`, `K' = 13`, `K'' = 39`).

NARROWER THAN THE PRINT: the photon family only. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra ExteriorAlgebra.WeightedEven LatticeGauge
  LatticeGauge.Abelian CubicalCell Parametrix AffineSignedPerm MeasureTheory EuclideanSpace

namespace AbelianGauge

open Extraction OddCover Polymer

/-- **The local-term comparison at the chamber at a single cube, with every premise discharged**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13288 at `k = 0`, at the flat
polymer `Ỹ = {0}`): at the chamber data with the window conditions of
`map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_chamber`, `3 ≤ K'` and
`10 ≤ L K'`, for every basis, mass, nonzero charge, box radius `p₀ > 0`, leg weights and
connection pair `(𝒜₁, 𝒞₁)` of the smaller torus there are a set `B` of covering sites on which
the reduction is injective and which contains the sites over the cubes within one of `0`, and a
map `p` of the box coordinates of the top torus to those of the smaller torus carrying the
product of the box Gaussians to the product of the box Gaussians, such that at every box point
`z₂` of the top torus the signed generator map carries the local term of the smaller torus at the
projected family at `p z₂` to the local term of the top torus at the pulled-back connections at
`z₂`. A joint witness of the premises of
`exists_measurePreserving_copyAlgMap_val_liftContinuous_levelZeroFiniteActivity_chamber`. -/
theorem exists_measurePreserving_copyAlgMap_val_liftContinuous_levelZeroFiniteActivity_singleton
    {L M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] (hL : Odd L) (hL2 : 2 ≤ L)
    (hM : Odd M) (hK'' : Odd K'') (h : K' ∣ K'') (hLM : L ∣ M) (hoddM : Odd (M / L))
    (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K')) (hK3 : 3 ≤ K') (h10 : 10 ≤ L * K')
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) M s)]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K''))) M s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K''))) × s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) {q : ℝ}
    (hq : q ≠ 0) (α : ℝ) (m' : ℂ) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl₁ : ActivityLeg (L ^ 0 * (L * (M * K'))) M s ×ₗ Fin 2 → ℝ)
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl₁
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (wl₂ : ActivityLeg (L ^ 0 * (L * (M * K''))) M s ×ₗ Fin 2 → ℝ)
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl₂
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K''))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) :
    ∃ B : Finset (Fin 3 → ℤ),
      Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) (B : Set (Fin 3 → ℤ)) ∧
      (∀ z, (∀ μ, |latticeCoarse M z μ| ≤ 1) → z ∈ B) ∧
      ∃ pc : (∀ _ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K''),
          Set.Icc (-p₀) p₀) →
          (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
            Set.Icc (-p₀) p₀),
        MeasurePreserving pc (Measure.pi fun _ ↦ ProbabilityTheory.boxGaussian p₀)
          (Measure.pi fun _ ↦ ProbabilityTheory.boxGaussian p₀) ∧
        ∀ z₂ : ∀ _ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K''),
          Set.Icc (-p₀) p₀,
        copyAlgMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) B M s
          (val (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2)).prod
                (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) M s ×ₗ Fin 2))).reindex toLex)
              (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl₁ (ofLex g))
              (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
                  NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
                levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                  (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x))
                  L m Γ bL
                  (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α
                  L m'
                  (projectedFluctuationFamily hL h
                    (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) fun c ↦ (z c : ℝ))
                  (connectedPolymers (L * K'))
                  (𝒜₁ + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K')))
                    (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), 𝒞₁)
                  (({0} : Finset (Fin 3 → ℤ)).image (latticeProj (L * K')))) (pc z₂))) =
          val (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K''))) × s) ×ₗ Fin 2)).prod
              (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K''))) M s ×ₗ Fin 2))).reindex toLex)
            (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl₂ (ofLex g))
            (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K'')) × κb ⊕
                NoncentralFace (Fin 3) L (M * K''), Set.Icc (-p₀) p₀ ↦
              levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K''))))
                (fun x ↦ torusCoarse L (M * K'') (torusCoarse (L ^ 0) (L * (M * K'')) x))
                L m Γ bL
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) L 1 ZMod.torusLift) q α
                L m'
                (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE fun c ↦ (z c : ℝ))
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
                  (copyLift (mul_dvd_mul_left L h) {0}))) z₂) := by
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
  obtain ⟨pc, hpc, H⟩ :=
    exists_measurePreserving_copyAlgMap_val_liftContinuous_levelZeroFiniteActivity_chamber hL
      hL2 hM hK'' h hLM hoddM h4 h3 bE rfl γ w ρ m Γ bL hq α m' p₀ wl₁ wl₂ hadm hB₁ hBX1
  refine ⟨B, hB₁, fun z hz ↦ hBX1 z 0 (mem_singleton_self 0) fun μ ↦ by simpa using hz μ, pc,
    hpc, fun z₂ ↦ ?_⟩
  exact H 𝒜₁ 𝒞₁ _ _ (fun l _ ↦ ⟨by simp only [linkLatticeProj, torusReduce_latticeProj],
    by simp only [linkLatticeProj, torusReduce_latticeProj]⟩) _ subset_rfl z₂

end AbelianGauge
