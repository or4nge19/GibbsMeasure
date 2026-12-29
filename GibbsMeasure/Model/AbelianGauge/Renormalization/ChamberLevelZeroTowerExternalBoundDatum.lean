/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import
  GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroTowerExternalBoundWitness
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceDimension
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceSymmetry

/-!
# The integrated step at level zero at an external field, at displayed parameters

QED3.tex 31a47c5 eq:rgnl-integrated-step (l.12710–12716) at `k = 0` on `A' ∈ Dom_1`,
`𝒞' ∈ 𝔛_1` (l.12699–12701): the statement
`berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField_witness` with no parameter
left as a binder.

* `berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField_at_datum`: at `ρ = 1`,
  `L = 5`, `ε = 1/200`, `θ = 0`, `p = 2`, the basis named by choice; the kernel dimension `176`.

## References

* QED3.tex 31a47c5: l.6237–6238, l.8688–8689, l.12699–12716.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace CubicalCell

section LevelZeroTowerExternalBoundDatum

/-- **The integrated step at level zero at an external field, at displayed parameters** (QED3.tex
31a47c5 eq:rgnl-integrated-step l.12710–12716 at `k = 0` on `A' ∈ Dom_1`, `𝒞' ∈ 𝔛_1`,
l.12699–12701). SAID FIRST, WHAT IT DOES NOT SHOW: neither side of the identity is shown
non-zero; the block field `A` is named by choice (`exists_ne_zero_mem_chamberPhotonDomain`; `A ≠ 0`
is shown), not displayed by an equation; the basis is named by choice; the exponent threshold
`N₀`, the cube side `M = 5^{N₀}` and the charge ceiling `ē` are the constants of
`exists_pow_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField`
named by choice, not numerals. It is not a witness of that statement in the sense of a fully
displayed datum with a non-trivial value: it is the application
`berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField_witness` at displayed
parameters. THE PARAMETERS, the non-arithmetic ones first: the index type `Fin (dim ker τ_0)` of
the basis is non-empty (`dim ker τ_0 + 3 L² = 2 L³ + 1`, `finrank_blockAxialKernel_fin_three`,
so `dim ker τ_0 = 176` at `L = 5`); the basis `bE` is a common orthonormal eigenbasis of the
coordinate reflections, by choice (`exists_isReflectionEigenbasis`); the generator type of the
exterior algebra is `G = Unit` (only the zero map `f` of the datum reads it). Then `ρ = 1`,
`L = 5`, `ε = 1/200`, `θ = 0` and `p = 2`. The frame has no condition on the block factor
beyond `L` odd and `L ≥ 5`, so `L = 5` is allowed. CONCLUSION, in this order: `0 < dim ker τ_0`;
`dim ker τ_0 = 176`; the eigenbasis property; every condition of the frame (`L` odd, `5 ≤ L`,
`0 < ρ ≤ 1`, `0 < ε ≤ 1/200`, `0 ≤ θ < 1`); then the conclusion of
`berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField_witness` at these
parameters: every hypothesis of the theorem at its datum (the charge `q = min ē (1/2)`,
`K' = 13`, `μ = 1`, `α_χ = π/q`, `Γ = γ₅`, the constant external field
`𝒞' = e_1^{-1+2ε}/(2L)`, the other components as there), `A ≠ 0`, `𝒞' ≠ 0`, the two domain
premises, the pair of the step in `R̃_0^- × 𝔛_0` and the identity of the integrated step. -/
theorem berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField_at_datum :
    let ρ : ℝ := 1
    let L : ℕ := 5
    let iL : NeZero L := ⟨Nat.succ_ne_zero 4⟩
    let hLo : Odd L := (⟨2, rfl⟩ : Odd (5 : ℕ))
    let hL5 : 5 ≤ L := le_rfl
    let ε : ℝ := 1 / 200
    let κb : Type := Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) L))
    let iκb : Fintype κb := Fin.fintype _
    let bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L) :=
      Classical.choose (exists_isReflectionEigenbasis (ι := Fin 3) (L := L) hLo)
    let G : Type := Unit
    let θ : ℝ := 0
    let p : ℝ := 2
    let hρ : 0 < ρ := one_pos
    let hρ1 : ρ ≤ 1 := le_rfl
    let hε : 0 < ε := (by norm_num : (0 : ℝ) < 1 / 200)
    let hε' : ε ≤ 1 / 200 := le_rfl
    let hθ : 0 ≤ θ := le_rfl
    let hθ1 : θ < 1 := one_pos
    0 < Module.finrank ℝ (blockAxialKernel (Fin 3) L) ∧
      Module.finrank ℝ (blockAxialKernel (Fin 3) L) = 176 ∧ IsReflectionEigenbasis bE ∧
      Odd L ∧ 5 ≤ L ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 / 200 ∧ 0 ≤ θ ∧ θ < 1 ∧
    (let H :=
      exists_pow_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField
        (κb := κb) (G := G) hρ hρ1 L hLo hL5 hε hε' bE hθ hθ1 p
    let N₀ : ℕ := (Filter.eventually_atTop.1 (Filter.eventually_map.1 H)).choose
    let M : ℕ := L ^ N₀
    let iM : NeZero M := ⟨pow_ne_zero N₀ (NeZero.ne L)⟩
    let ē : ℝ :=
      Exists.choose ((Filter.eventually_atTop.1 (Filter.eventually_map.1 H)).choose_spec N₀ le_rfl)
    let hē :=
      Exists.choose_spec
        ((Filter.eventually_atTop.1 (Filter.eventually_map.1 H)).choose_spec N₀ le_rfl)
    let q : ℝ := min ē (1 / 2)
    let hq₀ : 0 < q := lt_min hē.1 (by norm_num)
    let hq₁ : q < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let K' : ℕ := 13
    let iK : NeZero K' := ⟨Nat.succ_ne_zero 12⟩
    let μ : ℝ := 1
    let αχ : Set.powersetCard (Fin 3) 1 → ℝ := fun _ ↦ Real.pi / q
    let Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := chamberGammaFive
    let α : ℝ := 0
    let εv : ℂ := 0
    let m : ℂ := 0
    let 𝔓 : Finset (Fin 3 → ZMod (L * K')) →
        (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ := fun _ _ ↦ 0
    let o₁ : LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2)) :=
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    let o₂ : LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2)) :=
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    let o₃ : LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) :=
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    let o₄ : LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) :=
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    let p₀ : ℝ := (-Real.log q) ^ p
    let iP : Fact (0 < p₀) := ⟨Real.rpow_pos_of_pos (neg_pos.2 (Real.log_neg hq₀ hq₁)) p⟩
    let hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K') := by
      rw [pow_zero, mul_one, zero_add, pow_one]
    let 𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))) := connectedPolymers (L * K')
    let wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ :=
      fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) (ofLex g).1
    let hwl : ∀ j, 0 < wl j := fun j ↦ Extraction.activityLegWeight_pos
      (div_pos (Real.rpow_pos_of_pos hq₀ _) (by norm_num))
      (div_pos (Real.rpow_pos_of_pos hq₀ _) (by norm_num)) (ofLex j).1
    let iW₁ : Fact (∀ j, 0 < wl j) := ⟨hwl⟩
    let iW₂ : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ sumElim_sqrt_fortyEight_pos hwl (ofLex g)⟩
    let lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
        Fin 3 → ZMod (L * K') :=
      fun Υ ↦ cubeIndex M (L * K') (sliceBasisPoints_nonempty (L := L) Υ).choose
    let f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) := 0
    let cube : ChamberSite (L * L ^ 0 * (M * K')) → (Fin 3 → ZMod K') := fun _ ↦ 0
    let S : ℕ := M * K'
    let iS : NeZero S := ⟨mul_ne_zero (pow_ne_zero N₀ (NeZero.ne L)) (Nat.succ_ne_zero 12)⟩
    let hS : S = M * K' := rfl
    let hT : L * S = L ^ 0 * (L * (M * K')) := by
      change L * (M * K') = L ^ 0 * (L * (M * K'))
      rw [pow_zero, one_mul]
    let A₀ : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ :=
      (exists_ne_zero_mem_chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M
        (e := (L : ℝ) ^ (1 / 2 : ℝ) * q)
        (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) (1 / 2 : ℝ)) hq₀) ε
        hθ).choose
    let A : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ := (linkTransport hS).symm A₀
    let c₀ : ℝ := ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε) / (2 * ((L * L ^ 0 : ℕ) : ℝ))
    let C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ := fun _ ↦ (c₀ : ℂ)
    0 < ē ∧ 0 < q ∧ q ≤ ē ∧ 0 < (-Real.log q) ^ p ∧ 13 ≤ K' ∧ 0 < μ ∧ μ ≤ 1 ∧
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) ∧
      Γ.IsHermitian ∧ Γ * Γ = 1 ∧ (∀ i, Γ * chamberGamma i * Γ = -chamberGamma i) ∧
      0 ≤ α ∧ ‖m‖ ≤ 8 * q ^ (3 / 4 - 8 * ε) ∧ p₀ = (-Real.log q) ^ p ∧
      (∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) ∧
      (∀ j, 0 < wl j) ∧
      (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) ∧
      (∀ g, wl g = activityLegWeight (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4)
        (ofLex g).1) ∧
      (∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ) ∧
      L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K') ∧ S = M * K' ∧
      L * S = L ^ 0 * (L * (M * K')) ∧ A ≠ 0 ∧ C' ≠ 0 ∧
      linkTransport hS A ∈ chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε θ ∧
      C' ∈ differenceDomain (ι := Fin 3) (L * L ^ 0)
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) ∧
      ((connectionScale L (L ^ 0) (M * K')
          (chamberPhotonField L (0 + 1) (M * K') hT' (linkTransport hS A), C')).1 +
        (fun l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) ↦
          ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)),
        (connectionScale L (L ^ 0) (M * K')
          (chamberPhotonField L (0 + 1) (M * K') hT' (linkTransport hS A), C')).2) ∈
        splitGaugeDomain (L ^ 0) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - q ^ ε) * connectionThreshold q ε 1) ((1 - q ^ ε) * connectionThreshold q ε 2)
          ((1 - q ^ ε) * connectionThreshold q ε 3) (connectionThreshold q ε 1)
          (connectionThreshold q ε 2) (connectionThreshold q ε 3) ×ˢ
          differenceDomain (L ^ 0) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) ∧
      berezin (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (
      chamberInputDensity ρ ((L : ℝ) * μ) L (0 + 1) (M * K') (L * L ^ 0 * M) hT' cube
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) α ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)
        ((L : ℂ) ^ 3 * (εv + (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ))) ((L : ℂ) * m)
        (connectedPolymers K')
        (fun (Y : Finset (Fin 3 → ZMod K'))
            (C'' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ↦
          ∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
            (𝔓 X (connectionScale L (L ^ 0) (M * K') (C'', 0)).1 +
              externalDeterminant (chamberDeterminantTerm ρ L M K' 0 μ q αχ) X
                (connectionScale L (L ^ 0) (M * K') (C'', 0)).1))
        (fun (Y : Finset (Fin 3 → ZMod K'))
            (ζ' : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)) ↦
          reblockFamily 𝒳 (fun X : Finset (Fin 3 → ZMod (L * K')) ↦ X.image (torusCoarse L K')) f
              (connectionScale L (L ^ 0) (M * K'))
              (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
                (determinantShift (chamberDeterminantTerm ρ L M K' 0 μ q αχ) X ζ)) Y ζ' +
            levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
              (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
                torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ Γ
              (1 / (L : ℝ)) (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1
                ZMod.torusLift) q α αχ m 𝒳 bE p₀ wl 𝒳 𝒳 𝒳 Y ζ')
        (levelZeroStepActivity_mem_even chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
            torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ Γ (1 / (L : ℝ))
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ m
          𝒳 bE p₀ wl 𝒳 𝒳 𝒳 f (chamberDeterminantTerm ρ L M K' 0 μ q αχ))
        (linkTransport hS A) C')) =
      ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
        berezin (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2))
          (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ μ (L ^ 0 * (L * (M * K'))) q αχ εv m
            (connectedPolymers (L * K')) 𝔓 (linkTransport hT (chamberBlockField L S 0 bE A z))
            (connectionScale L (L ^ 0) (M * K') (C', 0)).1))
        ∂(Measure.pi fun _ : (Fin 3 → ZMod S) × κb ⊕ NoncentralFace (Fin 3) L S ↦
          ProbabilityTheory.gaussianReal 0 1)) := by
  have hdim : ∀ f : ℕ, f + 3 * 5 ^ 2 = 2 * 5 ^ 3 + 1 → f = 176 := fun f hf ↦ by
    norm_num at hf
    omega
  intro ρ L iL hLo hL5 ε κb iκb bE G θ p hρ hρ1 hε hε' hθ hθ1
  have h176 : Module.finrank ℝ (blockAxialKernel (Fin 3) L) = 176 :=
    hdim _ (finrank_blockAxialKernel_fin_three hLo)
  exact ⟨by omega, h176,
    Classical.choose_spec (exists_isReflectionEigenbasis (ι := Fin 3) (L := L) hLo), hLo, hL5, hρ,
    hρ1, hε, hε', hθ, hθ1,
    berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField_witness (κb := κb) (G := G)
      hρ hρ1 L hLo hL5 hε hε' bE hθ hθ1 p⟩

end LevelZeroTowerExternalBoundDatum

end AbelianGauge
