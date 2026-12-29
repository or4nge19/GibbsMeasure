/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionNonconstant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionInstance

/-!
# The level-zero scaled correction is not the zero family

QED3.tex 31a47c5, eq:rgnl-scaled-correction (l.12509–12515) and prop:rgnl-scaled-correction
(l.12525–12544) at `k = 0`, on the level-zero ball `{(m', 0)}` (l.8688–8690); route of record NV0
(review RV84 F1 (c), RV87 F3), steps 6 and 7.

* `exists_isUnit_levelZeroCovariance_one_splitGaugeDomain`: step 5 on `R̃_0^- × 𝔛_0` (the unit
  `Γ_0(1, 𝒜 + 𝒞)` at every pair of the split domain, through its reference data).
* `sum_levelZeroFluctuationLogarithm_eq_val_sum`: sums of `E_0^#` are values of sums of connected
  logarithms (definitional).
* `exists_chargeCeiling_levelZeroScaledCorrection_ne` (step 6, at the chamber data): below one
  charge ceiling there are a real mass `m₁ ≠ 0` of `Ball_0^x(1)` and a level-`1` polymer `Y` with
  `E_0^*(Y; m₁) ≠ E_0^*(Y; 0)` at the connection pair `(0, 0)`. The generic step
  `exists_algebraMapInv_val_sum_fluctuationLogarithm_levelZero_ne` is instantiated here, the only
  place where the concrete torus `(ℤ/L M K')³` meets it.
* `exists_levelZeroScaledCorrection_spec_instance_and_ne` (step 7): the closed instance
  `exists_levelZeroScaledCorrection_spec_instance` with this witness added.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge CubicalCell AffineSignedPerm Filter
  SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix Topology
  ExteriorAlgebra.WeightedEven

namespace AbelianGauge

open Extraction Polymer

/-- **`Γ_0(1, B)` is a unit on `R̃_0^- × 𝔛_0`** (QED3.tex 31a47c5 eq:level-zero-covariance
l.7730–7733 and eq:local-level-zero-families l.7764–7767 at `k = 0`, at the connection pairs of
prop:rgnl-finite-locality, l.11580–11590): with the constants `G₀, C_V, C_C` of
`exists_levelZeroCovariance_one_eq_inv_and_isUnit_of_gauge` at the chamber data, on the torus
`(ℤ/L M K')³` (written `L^0 L M K'`) with the `L`-blocks, FBM1's phases at depth one and cubes of
side `M` (`L ∣ M`, `M/L` odd, `4L < M`, `3M + L ≤ L M`, `3M/2 + 3L + 2 ≤ L M`,
`2⁵ C_C G₀ ≤ M`), at every pair `ζ = (𝒜, 𝒞) ∈ R̃_0^- × 𝔛_0` with `r₁ > 1`,
`θ₀ ≥ e^{-3/4+ε}`, `θ₁ ≥ e^{-3/4+ε} + e^{-1+2ε} + e^{-3/4+4ε}/4`, `2 e (3 L θ₁) ≤ 1` and
`C_V e 3L(θ₀ + 2θ₁) G₀ ≤ 1/2`, the covariance `Γ_0(1, 𝒜 + 𝒞)` is a unit: the reference of `ζ`
(`exists_levelZeroReference_of_mem_splitGaugeDomain`) gives FBM1's data near local pure gauges. -/
theorem exists_isUnit_levelZeroCovariance_one_splitGaugeDomain (w : Fin 4 → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'] (m : ℝ), 0 ≤ m → L ∣ M → Odd (M / L) → 4 * L < M →
      3 * M + L ≤ L * M → 3 * (M : ℝ) / 2 + 3 * L + 2 ≤ L * M → (2 : ℝ) ^ 5 * CC * G₀ ≤ M →
      ∀ (e ε θ θ₀ θ₁ : ℝ), 0 < e → 1 < contourRadius₁ e ε → e ^ (-3 / 4 + ε) ≤ θ₀ →
      e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ →
      2 * e * (3 * L * θ₁) ≤ 1 → CV * (e * (3 * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
      ζ ∈ splitGaugeDomain (L ^ 0) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      IsUnit (levelZeroCovariance chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L
        (m + ρ / 2 * ∑ i, w i) Γ bL (L ^ 0 * M)
        (expLinkC e fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC e (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift)
          fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
        (cubeNeighbours (ι := Fin 3) (N := L * K')) 1) := by
  obtain ⟨G₀, hG₀, CV, hCV, CC, hCC, HU⟩ :=
    exists_levelZeroCovariance_one_eq_inv_and_isUnit_of_gauge (s := Fin 2 ⊕ Fin 2) chamberGamma w
      ρ (by norm_num) isHermitian_chamberGamma chamberGamma_mul_add_chamberGamma_mul hρ hw0 L hL
      hbL
  refine ⟨G₀, hG₀, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti M K' _ _ m hm hdvd hodd h4L h3ML hRM hM2
    e ε θ θ₀ θ₁ he hr₁ hθ₀n hθ₁n hqθ hsmall ζ hζ ↦ ?_⟩
  have hM' : L ^ 0 * M = M := by rw [pow_zero, one_mul]
  have hNK : L ^ 0 * M * (L * K') = L ^ 0 * (L * (M * K')) := by ring
  have hR0 : 3 * ((L ^ 0 * M : ℕ) : ℝ) / 2 + 3 * L + 2 ≤ L * M := by rw [hM']; exact hRM
  obtain ⟨A₀, ν, hA₀, hB⟩ := exists_levelZeroReference_of_mem_splitGaugeDomain (L := L)
    (N' := M * K') (sc := L ^ 0 * M) (K := L * K') (M := M) he hr₁ (NeZero.pos M) hNK hR0 hθ₀n
    hθ₁n hζ
  have hβ : IsTorusBlocks L fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
      torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x) := by
    have h := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin 3) (L ^ 0) L (M * K')
    rwa [show L * L ^ 0 = L by rw [pow_zero, mul_one]] at h
  have hb : ∀ x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))), blockIndex L (ZMod.torusLift x) =
      ZMod.torusLift (torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) := fun x ↦ by
    have h := blockIndex_pow_succ_torusLift (L := L) (N' := M * K') 0 x
    rwa [zero_add, pow_one] at h
  have hc : ∀ z : Fin 3 → ℤ, torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K'))
      (ZMod.torusCast (L ^ 0 * (L * (M * K'))) z)) = ZMod.torusCast (M * K') (blockIndex L z) :=
    fun z ↦ by
      have h := torusCoarse_torusCoarse_torusCast (L := L) (N' := M * K') 0 z
      rwa [zero_add, pow_one] at h
  have hp : ∀ μ : Fin 3,
      ZMod.torusCast (L ^ 0 * (L * (M * K'))) (Pi.single μ 1 : Fin 3 → ℤ) = Pi.single μ 1 :=
    fun μ ↦ ZMod.torusCast_single _ μ
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  have hN3 : 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')) := by
    rw [hM', pow_zero, one_mul]
    exact h3ML.trans (Nat.mul_le_mul_left L (Nat.le_mul_of_pos_right M (NeZero.pos K')))
  exact (HU Γ hΓ hΓΓ hanti (L ^ 0 * (L * (M * K'))) (ZMod.torusCast _) hp _ hβ m hm
    (L ^ 0 * M) (L * K') hNK (by rw [hM']; exact hdvd) (by rw [hM']; exact hodd) hN3
    (by rw [hM']; exact h4L) (by rw [hM']; exact hM2) e ZMod.torusLift
    (ZMod.torusCast_torusLift _) (fun x x' hxx ↦ by rw [hb, hb]; exact congrArg ZMod.torusLift hxx)
    (fun z x hzx ↦ by rw [hc, hzx, hb, ZMod.torusCast_torusLift]) A₀ ν θ₀ θ₁
    ((Real.rpow_pos_of_pos he _).le.trans hθ₀n) hA₀ (by rw [h3, abs_of_pos he]; exact hqθ)
    (by rw [h3, abs_of_pos he]; exact hsmall) (Fin 3 → ZMod (L * K')) cubeNeighbours _ hB).2

section LevelZeroValues

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The sums of `E_0^#` are values of sums of connected logarithms** (definitional: `E_0^#` is
`fluctuationActivity` at the level-zero local terms, whose values are `val` of the connected
logarithm, and `val` is an algebra map). -/
theorem sum_levelZeroFluctuationLogarithm_eq_val_sum {sc K : ℕ} [NeZero K] {s : Type*}
    [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*} [DecidableEq B]
    (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
    (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ)) (q α : ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ P : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) :
    ∑ X ∈ P, levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ X ζ =
      val (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2)) wl
        (∑ X ∈ P, fluctuationLogarithm
          (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2)) wl (Real.sqrt 48)
          (Ω := fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
            Set.Icc (-p₀) p₀)
          (fun _ : ChamberSite (L ^ 0 * (L * (M * K'))) × s ↦
            Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
          (fun _ ↦ ProbabilityTheory.boxGaussian p₀) (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K))
          (fun t ↦ liftContinuous _ _ fun z ↦
            levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L m'
              (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun i ↦ (z i : ℝ)) 𝒳 ζ t.1)
          Λ X) := by
  rw [map_sum]
  rfl

end LevelZeroValues

/-- **The level-zero scaled correction is not constant in the mass, below one charge ceiling**
(route of record NV0 step 6 at the chamber data; [NL1, prop:rgnl-cluster-logarithm] and
eq:rgnl-scaled-correction at `k = 0`, QED3.tex 31a47c5 l.12509–12515, on the level-zero ball
`{(m', 0)}`, l.8688–8690): with the quantifiers and fixed data of
`exists_chargeCeiling_levelZeroFiniteBounds` (`0 < ρ ≤ 1`, `w > 0` with `w₃ = 6`, `κ ≥ 7κ₀ + 7`,
odd `L ≥ 5` with `L (κ - 6κ₀ - 4) - 1 ≥ κ`, `b_L > 0`, `0 ≤ θ < 1`), for every large power `M` of
`L`, every `0 < ε ≤ 1/200` and cutoff exponent `p`, there is ONE ceiling `ē > 0` such that for every
charge `0 < e ≤ ē`, every `Γ` with the three relations, `K' ≥ 13`, `m, α ≥ 0`, every fermion
boundary character `α_χ`, the four families of all wall-connected polymers and the weights `h_0/4`,
there are a REAL mass `m₁ ≠ 0` with `|m₁| ≤ e^{3/4-8ε}` (`Ball_0^x(1)`) and a level-`1` polymer `Y`
with `E_0^*(Y; m₁) ≠ E_0^*(Y; 0)` at the connection pair `(0, 0)`. Every hypothesis is data:
`hFb` is clause (a) of `exists_chargeCeiling_levelZeroFiniteBounds`, the box locality is
`dependsOn_levelZeroFiniteActivity_box`, `IsUnit Γ_0(1, B)` is
`exists_levelZeroCovariance_one_eq_inv_and_isUnit_of_gauge` at the reference data of the scaled
pair (`exists_levelZeroReference_of_mem_splitGaugeDomain`), its constants intersected with the
others through `exists_chargeCeiling_levelZeroFiniteBounds_conditions`; the scaled pair
`(𝒜_L + A_χ, 𝒞_L)` of `(0, 0)` lies in `R̃_0^- × 𝔛_0`
(`connectionScale_add_seam_mem_splitGaugeDomain_prod`). The transfer from `E_0^#` to `E_0^*` is
`sum_reblockFamily` and `algebraMapInv_map` (`S_L` has no scalar part). Exact: the mass `m₁` is
not fixed. -/
theorem exists_chargeCeiling_levelZeroScaledCorrection_ne (w : Fin 4 → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hw0 : ∀ i, 0 < w i) (hw6 : w (Fin.last 3) = 6) {κ : ℝ}
    (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L)
    (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {bL : ℝ} (hbL : 0 < bL) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε p : ℝ), 0 < ε → ε ≤ 1 / 200 →
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (K' : ℕ) [NeZero K'], 13 ≤ K' → ∀ (m : ℝ), 0 ≤ m → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
          [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        ∃ m₁ : ℝ, m₁ ≠ 0 ∧ |m₁| ≤ e ^ (3 / 4 - 8 * ε) ∧ ∃ Y : Finset (Fin 3 → ZMod K'),
          levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
              (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
              (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ
              (m₁ : ℂ) 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳' Y (0, 0) ≠
            levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
              (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
              (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ
              0 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳' Y (0, 0) := by
  have hd₀ : 0 ≤ decay₀ := decay₀_nonneg
  obtain ⟨G₀, hG₀, CV, hCV, CC, hCC, HU⟩ :=
    exists_isUnit_levelZeroCovariance_one_splitGaugeDomain w ρ hρ hw0 L hL hbL
  obtain ⟨κ₉, -, -, Hcond⟩ := exists_chargeCeiling_levelZeroFiniteBounds_conditions
  obtain ⟨cγ, -, -, -, hev⟩ := (Hcond L hL hL5).2 κb G₀ CV CC 0 1 hG₀ hCV hCC one_pos (1 / 2)
    (by norm_num) (by norm_num)
  filter_upwards [exists_chargeCeiling_levelZeroFiniteBounds w ρ hρ hρ1 hw0 hw6 hκ L hL hL5 hLκ
    hbL hθ0 hθ1 b, hev] with M hM hMc
  intro _ ε p hε hε'
  obtain ⟨ē₁, hē₁, H₁⟩ := hM ε p hε hε'
  obtain ⟨hdvd, hodd, h4L, hL2, h3ML, hRM, hr1, hrsc, -, -, hCw⟩ := hMc
  obtain ⟨-, -, -, -, hall⟩ := hCw 0 _ rfl
  obtain ⟨ē₂, hē₂, H₂⟩ := hall ε p hε hε'
  obtain ⟨ē₃, hē₃, H₃⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    (eventually_levelZeroScaled_smallCharge κ L hε hε')
  refine ⟨min ē₁ (min ē₂ ē₃), lt_min hē₁ (lt_min hē₂ hē₃), fun e he he' ↦ ?_⟩
  obtain ⟨-, Ha, -, -⟩ := H₁ e he (he'.trans (min_le_left _ _))
  obtain ⟨he1, hcL, hqθ, hsmall, -, h88, -, -, -, -, -, -⟩ :=
    H₂ e he (he'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨hcS, -⟩ := H₃ e he (he'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  intro Γ hΓ hΓΓ hanti K' _ hK' m hm α hα αχ _ _ _ 𝒳 𝒴 Λ 𝒳' h𝒳 h𝒴 hΛ h𝒳' _ wl _ _ hwl
  have hwl' : wl = fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4)
      (ofLex g).1 := funext hwl
  subst hwl'
  -- the scaled pair of `(0, 0)` lies in `R̃_0^- × 𝔛_0`
  have hL3 : 3 ≤ L := by omega
  have hLe : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast NeZero.pos L) _) he
  have h0mem : ((0 : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ),
      (0 : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)) ∈
      connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)) :=
    zero_mem_connectionDomain _ _ (connectionThreshold_pos hLe 1) (connectionThreshold_pos hLe 2)
      (connectionThreshold_pos hLe 3) (Real.rpow_pos_of_pos hLe _) (Real.rpow_pos_of_pos hLe _)
  obtain ⟨ζ₀, hζ₀e⟩ : ∃ ζ₀ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
      ζ₀ = ((connectionScale L (L ^ 0) (M * K') (0, 0)).1 + (fun l ↦
        ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)),
        (connectionScale L (L ^ 0) (M * K') (0, 0)).2) :=
    ⟨_, rfl⟩
  have hζ₀ := connectionScale_add_seam_mem_splitGaugeDomain_prod (k := 0) hL3 hK' he
    (by linarith) hθ0 hcL αχ h0mem
  rw [← hζ₀e] at hζ₀
  -- `Γ_0(1, B)` is a unit at the scaled pair (step 5 on `R̃_0^- × 𝔛_0`)
  have hr₁ : 1 < contourRadius₁ e ε :=
    one_lt_contourRadius₁_of_small he he1.le hε.le hε' (by exact_mod_cast NeZero.one_le) h88
  have hθ₁0 : 0 ≤ e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 := by positivity
  have h2LN : 2 * L ≤ M := le_trans (by rw [sq]; exact Nat.mul_le_mul_right L (by omega)) hL2
  have h2LM : (2 : ℝ) * L ≤ M := by exact_mod_cast h2LN
  have hqθ' : 2 * e * (3 * L * (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) +
      e ^ (-3 / 4 + 4 * ε) / 4)) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h2LM (mul_nonneg he.le hθ₁0)
    calc _ = 3 * (e * (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4) *
          (2 * L)) := by ring
      _ ≤ 3 * (e * (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4) * M) := by
          linarith
      _ = e * (3 * M * (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)) := by
          ring
      _ ≤ 1 := hqθ
  have hM2 : (2 : ℝ) ^ 5 * CC * G₀ ≤ M := by
    have h27 : (1 : ℝ) ≤ ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 := one_le_pow₀ hr1
    have hCG : 0 ≤ CC * G₀ := mul_nonneg hCC hG₀
    calc (2 : ℝ) ^ 5 * CC * G₀ = 2 ^ 5 * 1 * (CC * G₀) := by ring
      _ ≤ 2 ^ 5 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * (CC * G₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h27 (by norm_num)) hCG
      _ = 2 ^ 5 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * CC * G₀ := by ring
      _ ≤ M := hrsc
  have hU := HU Γ hΓ hΓΓ hanti M K' m hm hdvd hodd h4L h3ML hRM hM2 e ε θ (e ^ (-3 / 4 + ε))
    (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4) he hr₁ le_rfl le_rfl hqθ'
    hsmall ζ₀ hζ₀
  have hM' : L ^ 0 * M = M := by rw [pow_zero, one_mul]
  have hNK : L ^ 0 * M * (L * K') = L ^ 0 * (L * (M * K')) := by ring
  have hβ : IsTorusBlocks L fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
      torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x) := by
    have h := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin 3) (L ^ 0) L (M * K')
    rwa [show L * L ^ 0 = L by rw [pow_zero, mul_one]] at h
  have hp : ∀ μ : Fin 3,
      ZMod.torusCast (L ^ 0 * (L * (M * K'))) (Pi.single μ 1 : Fin 3 → ℤ) = Pi.single μ 1 :=
    fun μ ↦ ZMod.torusCast_single _ μ
  -- the generic step 6 at the chamber data, on the real window of masses
  obtain ⟨lblk, hlblk⟩ := exists_lblk (L := L) (N := M * K') (K := L * K') (M := M) (κb := κb)
  have ha0 : 0 < e ^ (3 / 4 - 8 * ε) := Real.rpow_pos_of_pos he _
  have hS : ((fun r : ℝ ↦ (r : ℂ)) ''
      Set.Icc (-e ^ (3 / 4 - 8 * ε)) (e ^ (3 / 4 - 8 * ε))).Infinite :=
    Set.Infinite.image Complex.ofReal_injective.injOn (Set.Icc_infinite (by linarith))
  have hS8 : ∀ c ∈ (fun r : ℝ ↦ (r : ℂ)) '' Set.Icc (-e ^ (3 / 4 - 8 * ε)) (e ^ (3 / 4 - 8 * ε)),
      ‖c‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) := by
    rintro _ ⟨r, hr, rfl⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_le.2 hr]
  have h𝒳ne : ∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun X hX ↦
    ⟨Finset.coe_nonempty.1 (Set.nonempty_coe_sort.1 ((h𝒳 X).1 hX).nonempty), (h𝒳 X).1 hX⟩
  have hZf : ∀ σ' l, Continuous fun z : (Fin 3 → ZMod (M * K')) × κb ⊕
      NoncentralFace (Fin 3) L (M * K') → Set.Icc (-(-Real.log e) ^ p) ((-Real.log e) ^ p) ↦
      weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 b (fun i ↦ (z i : ℝ)) σ' l :=
    fun σ' l ↦ by
      simp only [weakenedBasisFluctuation, mulVec, dotProduct]
      exact continuous_finsetSum _ fun Υ _ ↦ continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_apply Υ)))
  obtain ⟨c, ⟨r, hr, rfl⟩, hne⟩ := exists_algebraMapInv_val_sum_fluctuationLogarithm_levelZero_ne
    (sc := L ^ 0 * M) (K := L * K') (K' := K') chamberGamma w ρ
    (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
    (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
    (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α L
    hp hNK (by rw [hM']; exact NeZero.pos M) (by rw [hM']; exact h2LN) (NeZero.one_le) hβ
    (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)
    ((-Real.log e) ^ p)
    (fun z ↦ weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 b fun i ↦ (z i : ℝ)) hZf lblk
    h𝒳 h𝒴 hΛ ζ₀ hS (c₀ := 0) ⟨0, ⟨by linarith, ha0.le⟩, by simp⟩
    (fun c _ Y _ ↦ dependsOn_levelZeroFiniteActivity_box (sc := L ^ 0 * M) chamberGamma w ρ
      (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
      (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
      (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α c 𝒳 hL
      (by ring) b ((-Real.log e) ^ p) lblk hlblk ζ₀ Y)
    hκ he.le hcS
    (fun c hc Y hY z ↦ Ha Γ hΓ hΓΓ hanti K' m hm α hα c (hS8 c hc) 𝒳 h𝒳ne ζ₀ hζ₀ Y
      ((h𝒴 Y).1 hY) z) hU
  beta_reduce at hne
  refine ⟨r, fun h0 ↦ hne (by rw [h0, Complex.ofReal_zero]), abs_le.2 hr, ?_⟩
  -- the transfer to `E_0^*`: `∑_Y E_0^*(Y; (0, 0)) = S_L ∑_{X ∈ 𝒳'} E_0^#(X; ζ₀)`
  by_contra hY
  push Not at hY
  apply hne
  have key : ∀ c' : ℂ, algebraMapInv (∑ Y : Finset (Fin 3 → ZMod K'),
      levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ c' 𝒳
        b ((-Real.log e) ^ p)
        (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)
        𝒴 Λ 𝒳' Y (0, 0)) =
      algebraMapInv (∑ X ∈ (Λ.biUnion id).powerset,
        levelZeroFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α c' 𝒳 b
          ((-Real.log e) ^ p)
          (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)
          𝒴 Λ X ζ₀) := fun c' ↦ by
    rw [← sum_levelZeroFluctuationLogarithm_eq_sum_powerset (sc := L ^ 0 * M) (K := L * K')
      chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
      (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
      (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α c' 𝒳 b
      ((-Real.log e) ^ p)
      (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)
      𝒴 hΛ h𝒳' ζ₀, hζ₀e]
    unfold levelZeroScaledCorrection
    rw [sum_reblockFamily _ _ _ _ _ (fun _ _ ↦ mem_univ _), algebraMapInv_map]
  rw [← sum_levelZeroFluctuationLogarithm_eq_val_sum (sc := L ^ 0 * M) (K := L * K')
      chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
      (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
      (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α (r : ℂ) 𝒳
      b ((-Real.log e) ^ p)
      (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)
      𝒴 Λ _ ζ₀,
    ← sum_levelZeroFluctuationLogarithm_eq_val_sum (sc := L ^ 0 * M) (K := L * K')
      chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
      (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
      (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α 0 𝒳
      b ((-Real.log e) ^ p)
      (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)
      𝒴 Λ _ ζ₀, ← key, ← key, Finset.sum_congr rfl fun Y _ ↦ hY Y]

/-- **The closed instance of [NL1, prop:rgnl-scaled-correction] at `k = 0` with a nonvanishing
witness** (route of record NV0 step 7; review RV84 F1 (c), RV87 F3; added alongside
`exists_levelZeroScaledCorrection_spec_instance`, whose binders and five conjuncts it repeats
verbatim): at `L = 7^400`, MBM1's reflection eigenbasis, `ε = 1/200`, `p₀ = 9`, `κ = 9κ₀ + 7`,
`θ = 399/400`, `ρ = 1/2`, `b_L = 1/L` and the standard weights, there are a block side `M = L^j`,
`j ≥ 2`, and a ceiling `ē > 0` such that for every charge `0 < e ≤ ē`, `e < 1`, every volume
`K' = L K''` (`K''` odd `≥ 13`) and all data, the five conjuncts of the instance hold AND there are
a REAL mass `m₁ ≠ 0` with `|m₁| ≤ e^{3/4-8ε}` (in `Ball_0^x(1)`) and a level-`1` polymer `Y` with
`E_0^*(Y; (0, 0); m₁) ≠ E_0^*(Y; (0, 0); 0)` (`exists_chargeCeiling_levelZeroScaledCorrection_ne`;
same `M` by intersecting the two "eventually", the smaller ceiling). What it shows: one of the two
real-mass families `E_0^*(m₁)`, `E_0^*(0)` of the ball is not the zero family, also at `𝒞 = 0`, so
the certified conjuncts are not statements about the zero family alone and the Lipschitz
conjunct (4) is not the bound of a constant. What it does not show: `E_0^*(m') ≠ 0` at a given
`m'`, or the identification of the carrier's chain with the printed `E_0^*` ((EX₀)/(IN₀)). -/
theorem exists_levelZeroScaledCorrection_spec_instance_and_ne (L : ℕ) [NeZero L]
    (hL : L = 7 ^ 400) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) L))) ℝ
      (blockAxialKernel (Fin 3) L), IsReflectionEigenbasis b ∧
    ∃ M : ℕ, ∃ _ : NeZero M, (∃ j, 2 ≤ j ∧ M = L ^ j) ∧ ∃ ē : ℝ, 0 < ē ∧
    ∀ e : ℝ, 0 < e → e ≤ ē → e < 1 → 0 < (-Real.log e) ^ (9 : ℝ) ∧
    ∀ (K'' K' : ℕ) [NeZero K'], Odd K'' → 13 ≤ K'' → K' = L * K'' →
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (m : ℝ), 0 ≤ m → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
        ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * (1 / 200 : ℝ)) →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ (9 : ℝ))]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + (1 / 200 : ℝ)) / 4)
            (ofLex g).1) →
        (-- (1) `E_0^* ∈ K_1^{x,ℂ}` (l.12526–12528)
        restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M)
            (399 / 400 : ℝ)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * (1 / 200 : ℝ)))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * (1 / 200 : ℝ))))
          (levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) (ZMod.torusCast
              (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ (L : ℝ)⁻¹
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
            αχ m' 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳') ∈
          chamberActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e)
              (1 / 200 : ℝ) (399 / 400 : ℝ) (9 * decay₀ + 7)
            ((L : ℝ) * M) ∧
        -- (2) `‖E_0^*‖_1^x ≤ e^{1/4-6ε}` (l.12529–12530)
        activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + (1 / 200 : ℝ))) (ofLex g).1)
                  (9 * decay₀ + 7) (size K')
          (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) (399 / 400 : ℝ)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * (1 / 200 : ℝ)))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * (1 / 200 : ℝ))))
          (levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) (ZMod.torusCast
              (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ (L : ℝ)⁻¹
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
            αχ m' 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳') ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * (1 / 200 : ℝ))) ∧
        -- (3) for real data, `E_0^* ∈ K_1^x` (l.12532)
        (Γ = chamberGammaFive → starRingEnd ℂ m' = m' →
          ∃ E ∈ chamberRealActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e)
              (1 / 200 : ℝ)
              (399 / 400 : ℝ) (9 * decay₀ + 7) ((L : ℝ) * M),
            E.1 = restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M
                ((L : ℝ) * M) (399 / 400 : ℝ) (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e)
                    (1 / 200 : ℝ) 1)
                (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 2)
                (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 3)
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * (1 / 200 : ℝ)))
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * (1 / 200 : ℝ))))
              (levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
                (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ
                    (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e
                α αχ m' 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳')) ∧
        -- (4) eq:rgnl-coupling-Lipschitz on `Ball_0^x(1)` (l.12533–12541)
        (∀ m₂ : ℂ, ‖m'‖ ≤ e ^ (3 / 4 - 8 * (1 / 200 : ℝ)) → ‖m₂‖ ≤ e ^ (3 / 4 - 8 * (1 / 200 : ℝ)) →
          activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + (1 / 200 : ℝ))) (ofLex g).1)
                    (9 * decay₀ + 7) (size K')
            (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) (399 / 400 : ℝ)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 3)
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * (1 / 200 : ℝ)))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * (1 / 200 : ℝ))))
            (levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
                (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ
                    (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e
                α αχ m' 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳' -
              levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
                (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ
                    (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e
                α αχ m₂ 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳') ≤
            ENNReal.ofReal (e ^ (1 / 4 - 6 * (1 / 200 : ℝ)) * (‖m' - m₂‖ / e ^ (3 / 4 - 8 *
                (1 / 200 : ℝ))))) ∧
        -- (5) the restriction to `𝒞 = 0` (l.12542–12543)
        restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M)
            (399 / 400 : ℝ)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 3))
          (fun Y A ↦ levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
            (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ (L : ℝ)⁻¹
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ
            m' 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳' Y (A, 0)) ∈
          chamberSingleActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e)
              (1 / 200 : ℝ) (399 / 400 : ℝ) (9 * decay₀ + 7)
            ((L : ℝ) * M) ∧
        activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + (1 / 200 : ℝ))) (ofLex g).1)
                  (9 * decay₀ + 7) (size K') Set.univ
          (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M)
              (399 / 400 : ℝ)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 3))
          (fun Y A ↦ levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
            (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ (L : ℝ)⁻¹
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ
            m' 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳' Y (A, 0))) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * (1 / 200 : ℝ))) ∧
        (Γ = chamberGammaFive → starRingEnd ℂ m' = m' →
          ∃ E ∈ chamberRealSingleActivitySpace (L * L ^ 0) (M * K') M K'
              ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) (399 / 400 : ℝ) (9 * decay₀ + 7)
                  ((L : ℝ) * M),
            E.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M)
                (399 / 400 : ℝ)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 3))
            (fun Y A ↦ levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
              (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
              (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ
                  (L : ℝ)⁻¹
              (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
              αχ m' 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳' Y (A, 0)))) ∧
        -- (6) the nonvanishing witness: one of two real-mass families of the ball is not the zero
        -- family, also as a family on the level-`1` pairs (route of record NV0 step 7)
        ∃ m₁ : ℝ, m₁ ≠ 0 ∧ |m₁| ≤ e ^ (3 / 4 - 8 * (1 / 200 : ℝ)) ∧
          ∃ Y : Finset (Fin 3 → ZMod K'),
            levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
                (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ
                  (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
                αχ (m₁ : ℂ) 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳' Y (0, 0) ≠
            levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
                (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ
                  (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
                αχ 0 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳' Y (0, 0) := by
  obtain ⟨h1, h13, -, -, -, hκL, -, -⟩ := odd_and_constantsL_seven_pow_fourHundred
  rw [← hL] at h1 h13 hκL
  obtain ⟨b, hb⟩ := exists_isReflectionEigenbasis (ι := Fin 3) h1
  have hL5 : 5 ≤ L := le_trans (by norm_num) h13
  have hd₀ : 0 ≤ decay₀ := decay₀_nonneg
  have hLκ := (hκL (9 * decay₀ + 7) (by linarith [decay₀_nonneg])).1
  have hw0 : ∀ i, 0 < (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> simp
  have H := exists_chargeCeiling_levelZeroScaledCorrection_spec ![6, 6 * √2, 6 * √2, 6] (1 / 2)
    (by norm_num) (by norm_num) hw0 rfl (by linarith : 7 * decay₀ + 7 ≤ 9 * decay₀ + 7) L h1 hL5
    hLκ (bL := (L : ℝ)⁻¹) (by positivity) (θ := 399 / 400) (by norm_num) (by norm_num) hb
  have H₆ := exists_chargeCeiling_levelZeroScaledCorrection_ne ![6, 6 * √2, 6 * √2, 6] (1 / 2)
    (by norm_num) (by norm_num) hw0 rfl (by linarith : 7 * decay₀ + 7 ≤ 9 * decay₀ + 7) L h1 hL5
    hLκ (bL := (L : ℝ)⁻¹) (by positivity) (θ := 399 / 400) (by norm_num) (by norm_num) b
  have hpow : ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∃ j, 2 ≤ j ∧ M = L ^ j :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 2).mono fun j hj ↦ ⟨j, hj, rfl⟩)
  obtain ⟨M, hPM, hP₆, j, hj2, hMj⟩ := (H.and (H₆.and hpow)).exists
  have hM : NeZero M := ⟨by rw [hMj]; exact pow_ne_zero _ (NeZero.ne L)⟩
  obtain ⟨ē₁, hē₁, Hē⟩ := hPM (1 / 200) 9 (by norm_num) (by norm_num)
  obtain ⟨ē₂, hē₂, Hē₆⟩ := hP₆ (1 / 200) 9 (by norm_num) (by norm_num)
  refine ⟨b, hb, M, hM, ⟨j, hj2, hMj⟩, min ē₁ ē₂, lt_min hē₁ hē₂, fun e he heē he1 ↦
    ⟨Real.rpow_pos_of_pos (neg_pos.2 (Real.log_neg he he1)) _, ?_⟩⟩
  intro K'' K' _ hK''o hK''13 hK' Γ hΓ hΓΓ hanti m hm α hα αχ hχ m' hm' _ _ _ 𝒳 𝒴 Λ 𝒳' h𝒳 h𝒴
    hΛ h𝒳' _ wl _ _ hwl
  have h13' : 13 ≤ K' := by
    rw [hK']
    exact hK''13.trans (Nat.le_mul_of_pos_left K'' (NeZero.pos L))
  have hodd : Odd K' := by
    rw [hK']
    exact h1.mul hK''o
  exact ⟨Hē e he (heē.trans (min_le_left _ _)) Γ hΓ hΓΓ hanti K' m hm h13' hodd α hα αχ hχ m' hm'
      h𝒳 h𝒴 hΛ h𝒳' wl hwl,
    Hē₆ e he (heē.trans (min_le_right _ _)) Γ hΓ hΓΓ hanti K' h13' m hm α hα αχ h𝒳 h𝒴 hΛ h𝒳' wl
      hwl⟩

end AbelianGauge
