/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalRegularityTorus

/-!
# Witnesses for the torus estimates

The constant retained datum tests the volume weights. At the flat field the chart
equations and the hypotheses of the critical extension hold at positive tolerances.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.LargeField

open Multiscale
open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [Fintype n] [DecidableEq n] {L : ℕ} [NeZero L]

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- On the full tower the lift of the constant datum has line sum equal to the block
volume on every coarse bond. At positive depth this detects omission of the weight. -/
theorem exists_levelLineSumMatrix_mulVec_towerFlatVariationalH_ne_one
    (hL : 2 ≤ L) (N K : ℕ) [NeZero N] (hK : 0 < K) (o : List ι)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    let Ω := fun _ : ℕ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))
    let S := BondOn (univ : Finset (ι → ZMod (towerSize L N K))) Unit
    let Q := (levelLineSumMatrix univ o L K Ω
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
          (Subtype.val : S → _)
    let Y := ScaledSup.toFun (towerFlatVariationalH ℂ L K N Ω o (fun _ _ ↦ 1))
    ∃ (ϱ : ℝ) (hΩ : IsDomainSequence L N K 1 ϱ Ω),
      ∀ l : LatticeLink (ι → ZMod (towerSize L N 0)) ι,
      ∃ b : retainedBonds L N K Ω 0, b.1 = l ∧
        let v := (Q *ᵥ fun c : S ↦ Y ⟨c.1.1.1, c.1.1.2⟩) (retainedLevelBond hΩ 0 b, ())
        v = (L : ℂ) ^ (K * Fintype.card ι) ∧ v ≠ 1 := by
  intro Ω S Q Y
  obtain ⟨_, ϱ, -, h⟩ := exists_rightInverse_towerFlatVariationalH (ι := ι) ℂ L hL
  have hΩ : IsDomainSequence L N K 1 ϱ Ω :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y,
      fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  refine ⟨ϱ, hΩ, fun l ↦ ?_⟩
  have hl : l ∈ retainedBonds L N K Ω 0 := by
    simp only [Ω, retainedBonds_univ, Fin.val_zero, ↓reduceIte]
    exact mem_univ _
  let b : retainedBonds L N K Ω 0 := ⟨l, hl⟩
  refine ⟨b, rfl, ?_⟩
  intro v
  have he := levelLineSumMatrix_mulVec_eq_map_fderiv_structureNewCoordC hΩ o
    (towerFlatVariationalH ℂ L K N Ω o (fun _ _ ↦ 1)) LinearMap.id 0 b
  rw [(h ϱ le_rfl N K 1 Ω hΩ o ho ho').1] at he
  have hv : v = (L : ℂ) ^ (K * Fintype.card ι) := by
    simpa only [LinearMap.id_apply, Fin.val_zero, Nat.sub_zero, mul_one, pow_mul] using he
  refine ⟨hv, ?_⟩
  rw [hv]
  have hpos : 0 < K * Fintype.card ι := Nat.mul_pos hK Fintype.card_pos
  exact_mod_cast (Nat.one_lt_pow hpos.ne' (show 1 < L from hL)).ne'

/-- The constant unit datum gives all three estimates at the actual observation
spacing, simultaneously for every complete axial order and depth. -/
theorem exists_stencil_le_towerFlatVariationalH_of_layerDist_one
    (hL : 2 ≤ L) :
    ∃ B ≥ (1 : ℝ), ∀ (N K : ℕ) [NeZero N] (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      let Ω := fun _ : ℕ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))
      let H := ScaledSup.toFun (towerFlatVariationalH ℂ L K N Ω o (fun _ _ ↦ 1))
      let σ := (layerScale L K Ω l.site)⁻¹
      let e := fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))
      let U := (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary ℂ)
      ‖H l‖ ≤ B / 4 * σ ∧ (∀ μ, ‖covariantGrad e 1 U H μ l‖ ≤ B / 4 * σ ^ 2) ∧
        ‖curlAdjointCurl e U 1 H l‖ ≤ B / 4 * σ ^ 3 := by
  obtain ⟨B, ρ, ϱ, hB, -, -, h⟩ :=
    exists_stencil_le_towerFlatVariationalH_of_layerDist ι L hL zero_le_one
  refine ⟨B, hB, ?_⟩
  intro N K _ o ho ho' l Ω H σ e U
  have hΩ : IsDomainSequence L N K 1 ϱ Ω :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y,
      fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  have hσ := le_mul_of_one_le_left (inv_pos.mpr
    (layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site)).le
    (show (1 : ℝ) ≤ L by exact_mod_cast NeZero.one_le)
  have hc := h le_rfl hΩ o ho ho' (fun _ _ ↦ (1 : ℂ)) l.site (le_refl 0) zero_le_one
    (fun _ _ ↦ Or.inl (by
      simp only [norm_one, one_mul, mul_one]
      exact le_add_of_nonneg_left (layerDist_nonneg (Nat.cast_nonneg L) _ _)))
    l (by rw [torusDist_self]; norm_num) σ hσ
  rwa [mul_one, zero_div, max_eq_left (zero_le_one.trans hB)] at hc

/-- The zero argument and zero forcing pass all scalar null tests. -/
theorem exists_norm_sub_towerFlatVariationalH_le_of_source_stencil_zero
    (hL : 2 ≤ L) :
    ∃ C ≥ 0, ∀ (N K : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      let Ω := fun _ : ℕ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))
      let o := (univ : Finset ι).toList
      ‖ScaledSup.toFun (0 - towerFlatVariationalH ℂ L K N Ω o
          (towerFlatLinearizingMap ℂ L K N Ω o 0)) l‖ ≤
        C * (layerScale L K Ω l.site)⁻¹ := by
  obtain ⟨a, ha, C, hC, ϱ, h⟩ :=
    exists_norm_sub_towerFlatVariationalH_le_of_source_stencil ι ℂ L hL 1 1
  refine ⟨C, hC, ?_⟩
  intro N K _ hN l Ω o
  have hΩ : IsDomainSequence L N K 1 ϱ Ω :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y,
      fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  have hσ := le_mul_of_one_le_left (inv_pos.mpr
    (layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site)).le
    (show (1 : ℝ) ≤ L by exact_mod_cast NeZero.one_le)
  have hc := (h le_rfl hΩ rfl hN o (nodup_toList _) (by simp [o]) 0 0 1
    (by simp) (by rwa [norm_zero])
    (fun φ ↦ by
      simp only [ScaledSup.toFun_zero, Pi.zero_apply, map_zero]
      exact Matrix.mulVec_zero (flatLandauCodiff Unit o L K Ω))
    (fun δ _ ↦ by
      simp [ScaledSup.toFun_zero, curlAdjointCurl_eq, covariantSquareCurl_apply])
    (fun l ↦ by
      rw [Pi.zero_apply, norm_zero]
      have := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site
      positivity)
    l _ hσ).1
  simpa only [map_zero, ScaledSup.toFun_zero, sub_zero, one_pow, mul_one] using hc

/-- The flat critical field admits the cut at arbitrarily small positive caps. -/
theorem exists_localTorusUnitExtension_of_isCriticalConfiguration_one
    [Nonempty n] (hL : 2 ≤ L) (ϱ₀ : ℝ) :
    ∃ N₀ : ℕ, ∀ (N K k : ℕ) [NeZero N], N₀ ≤ N → 1 ≤ K → k ≤ K →
      ∀ x : ι → ZMod (towerSize L N K), ∀ η > (0 : ℝ),
      ∃ (Ξ : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
        (E : LevelField ι n L N K),
      IsDomainSequence L N K 1 ϱ₀ Ξ ∧ Ξ 0 = univ ∧
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          torusDist x l.site ≤ 2 →
          E l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l) ∧
        ∀ i b, ‖(mixedData Ξ E i b : Matrix n n ℂ) - 1‖ < η := by
  obtain ⟨_, -, _, -, -, hc⟩ :=
    exists_localTorusUnitExtension_of_isCriticalConfiguration (ι := ι) n L hL
  obtain ⟨N₀, ϱ₁, g, hg, δ, hδ, h⟩ := hc 1 ϱ₀
  refine ⟨N₀, ?_⟩
  intro N K k _ hN hK hk x η hη
  let Ω := fun _ : ℕ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))
  let Δ := truncatedDomains Ω k
  let U := (1 : LevelField ι n L N K)
  let ϱ := max ϱ₁ (2 * (Fintype.card ι : ℝ) * L)
  have hΩ : IsDomainSequence L N K 1 ϱ Ω :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y,
      fun _ _ z hz ↦ absurd (mem_univ z) hz⟩
  obtain ⟨ε, hε, hge⟩ := exists_pos_mul_lt (lt_min hδ hη) (max 1 g)
  have he := ((le_mul_of_one_le_left hε.le (le_max_left 1 g)).trans_lt hge).le.trans
    (min_le_left _ _)
  have hΦ : MixedCurvatureSmall Δ ε (mixedData Δ U) := by
    refine (mixedCurvatureSmall_mixedData_iff_of_isDomainSequence
      (isDomainSequence_truncatedDomains hΩ k)
      ((truncatedDomains_of_le (Nat.zero_le _)).trans rfl) (le_max_right _ _)).2 fun i p _ ↦ ?_
    rw [show U = 1 from rfl, finestAverage_one]
    simpa [plaquetteHolonomy, squareHolonomy] using hε
  have hmem : toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε)
      (fun _ ↦ ε) Ω k (Ω 0 : Set (ι → ZMod (towerSize L N K))) := by
    rw [show U = 1 from rfl, toUnitaryLevelField_one]
    exact one_mem_domainRegularSet _ (plaquetteDivergence_one _ 1) (NeZero.pos L) _ _ _
      (fun _ _ ↦ hε) (fun _ _ ↦ hε)
  have h1 := one_mem_rowCriticalSet Ω (retainedBonds L N K Δ)
    (fun j (V : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) V)
  have hU := (isCriticalConfiguration_iff_of_mem_domainRegularSet
    (continuous_plaquetteDivergence _ 1) hmem
    (M := mixedData Δ) (V := mixedData Δ U)).2 h1
  obtain ⟨Ξ, u, E, hΞ, h0, -, hu, -, hm, -⟩ :=
    h hN (le_max_left _ _) hΩ rfl hK hk hε hε.le le_rfl he _ U hΦ hU x
  exact ⟨Ξ, u, E, hΞ, h0, hu, fun i b ↦ (hm i b).trans_lt
    (((mul_le_mul_of_nonneg_right (le_max_right 1 g) hε.le).trans_lt hge).trans_le
      (min_le_right _ _))⟩

local notation "Mat" => Matrix n n ℂ

/-- The chart conclusion at the actual flat field for positive thresholds. -/
theorem exists_flatChart_of_levelField_one
    (hL : 2 ≤ L) :
    ∃ ϱ₀ : ℝ, ∀ {N K : ℕ} [NeZero N] {ϱ ε : ℝ}
      {Ξ : ℕ → Finset (ι → ZMod (towerSize L N K))},
      ϱ₀ ≤ ϱ → IsDomainSequence L N K 1 ϱ Ξ →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → 0 < ε →
      let E := (1 : LevelField ι n L N K)
      ∃ (o : List ι) (Z : ScaledSup (layerCurlScaling Mat L K N Ξ))
        (f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Mat)
        (v : (ι → ZMod (towerSize L N K)) → unitary Mat)
        (Y₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint Mat),
      let Y := ScaledSup.toFun Z
      let S := BondOn (univ : Finset (ι → ZMod (towerSize L N K))) Unit
      let e' := fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))
      let U' := (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary Mat)
      let Q := (levelLineSumMatrix univ o L K Ξ
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
            (Subtype.val : S → _)
      (∀ φ : Mat →ₗ[ℂ] ℂ, flatLandauCodiff Unit o L K Ξ *ᵥ
        (fun b : S ↦ φ (Y ⟨b.1.1.1, b.1.1.2⟩)) = 0) ∧
      (∀ δ, Q *ᵥ δ = 0 → ∑ b : S, star (δ b) •
        (curlAdjointCurl e' U' 1 Y ⟨b.1.1.1, b.1.1.2⟩ + f ⟨b.1.1.1, b.1.1.2⟩) = 0) ∧
      (∀ l, ‖f l‖ ≤ 1 * ε ^ 2 * (layerScale L K Ξ l.site ^ 3)⁻¹) ∧
      let w := fderiv ℂ (fun Z : ScaledSup (layerCurlScaling Mat L K N Ξ) ↦
        structureNewCoordC contourFamily U' (retainedBonds L N K Ξ) (ScaledSup.toFun Z)) 0 Z
      o.Nodup ∧ (∀ μ, μ ∈ o) ∧ ‖Z‖ ≤ 1 * ε ∧
      (∀ i b, star (w i b) = w i b) ∧
      w = correctedDatum contourFamily 1 Ξ
        (fun i b ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ E i b)) ∧
      (fun l ↦ (Y₀ l : Mat)) = ScaledSup.toFun (Z - towerFlatVariationalH Mat L K N Ξ o
        (towerFlatLinearizingMap Mat L K N Ξ o Z)) ∧
      gaugeTransform LatticeLink.site (LatticeLink.target e') v (toUnitaryLevelField E) =
        twistField 1 Y₀ := by
  obtain ⟨a, ha, P, -, _, -, ϱ₀, -, hd⟩ :=
    towerFlatLinearizingMap_spec_via_isLayeredChart (ι := ι) Mat L hL
  obtain ⟨r, hr, hc⟩ := exists_norm_correctedDatum_le_of_mem_blocks (ι := ι) Mat L hL
  refine ⟨ϱ₀, ?_⟩
  intro N K _ ϱ ε Ξ hϱ hΞ hN hε E
  let o := (univ : Finset ι).toList
  have ho : o.Nodup := nodup_toList _
  have ho' : ∀ μ, μ ∈ o := by simp [o]
  have hlin : towerFlatLinearizingMap Mat L K N Ξ o 0 = 0 := by
    have hh := ((hd ϱ hϱ N K 1 Ξ hΞ hN o ho ho').2.1 0 (Metric.mem_ball_self ha)).2.1
    simpa using hh
  let V := fun i b ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ E i b)
  have he (i) (b : retainedBonds L N K Ξ i) :
      ‖(V i b : Mat) - levelFieldN Mat L N K 1 i b.1‖ ≤ 0 := by
    rw [levelFieldN_one, Pi.one_apply, OneMemClass.coe_one]
    change ‖(finestAverage L N i (1 : LevelField ι n L N K) b.1 : Mat) - 1‖ ≤ 0
    simp [finestAverage_one_apply]
  refine ⟨o, 0, 0, 1, 0, ?_, ?_, ?_, ho, ho', ?_, ?_, ?_, ?_, ?_⟩
  · intro φ
    simp only [ScaledSup.toFun_zero, Pi.zero_apply, map_zero]
    exact Matrix.mulVec_zero (flatLandauCodiff Unit o L K Ξ)
  · intro δ _
    simp [ScaledSup.toFun_zero, curlAdjointCurl_eq, covariantSquareCurl_apply]
  · intro l
    rw [Pi.zero_apply, norm_zero]
    have := layerScale_pos (k := K) (Ω := Ξ) (NeZero.pos L) l.site
    positivity
  · simpa using hε.le
  · simp
  · funext i b
    have hi := hc isContourChoice_contourFamily 1 Ξ V i b hr (he i b)
      (fun _ _ _ _ l _ _ ↦ he _ l)
    rw [mul_zero, norm_le_zero_iff] at hi
    rw [map_zero]
    exact hi.symm
  · funext l
    simp [hlin, ScaledSup.toFun_zero]
  · rw [gaugeTransform_one, show E = 1 from rfl, toUnitaryLevelField_one, twistField_zero]

/-- info:
'LatticeGauge.LargeField.exists_levelLineSumMatrix_mulVec_towerFlatVariationalH_ne_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_levelLineSumMatrix_mulVec_towerFlatVariationalH_ne_one

/-- info:
'LatticeGauge.LargeField.exists_stencil_le_towerFlatVariationalH_of_layerDist_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_stencil_le_towerFlatVariationalH_of_layerDist_one

/-- info:
'LatticeGauge.LargeField.exists_norm_sub_towerFlatVariationalH_le_of_source_stencil_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_sub_towerFlatVariationalH_le_of_source_stencil_zero

/-- info:
'LatticeGauge.LargeField.exists_localTorusUnitExtension_of_isCriticalConfiguration_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_localTorusUnitExtension_of_isCriticalConfiguration_one

/-- info:
'LatticeGauge.LargeField.exists_flatChart_of_levelField_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_flatChart_of_levelField_one

end LatticeGauge.LargeField
