/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroTowerExternalBound
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberMassCounterterm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrection

/-!
# A witness of the integrated step at level zero at an external field, the bound of `F` supplied

QED3.tex 31a47c5 eq:rgnl-integrated-step (l.12710–12716) at `k = 0` on `A' ∈ Dom_1`,
`𝒞' ∈ 𝔛_1` (l.12699–12701), in the print's order of constants: the statement
`exists_pow_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField` at
its constants named by choice and at a displayed datum, every hypothesis shown.

* `sumElim_sqrt_fortyEight_pos`: the weights `Sum.elim √48 w` of a positive `w` are positive.
* `berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField_witness`: the witness.

## References

* QED3.tex 31a47c5: l.6237–6238, l.8688–8689, l.12699–12716, l.20847–20849, l.20912–20921,
  l.21145–21148.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace CubicalCell

section LevelZeroTowerExternalBoundWitness

/-- **The weights `Sum.elim √48 w` are positive when `w` is**: the second positivity condition on
the weight of the integrated step at level zero (the chamber modes carry `√48`, the activity legs
the weight `w`). -/
theorem sumElim_sqrt_fortyEight_pos {α β : Type*} {w : β → ℝ} (hw : ∀ j, 0 < w j) (s : α ⊕ β) :
    0 < Sum.elim (fun _ ↦ Real.sqrt 48) w s := by
  rcases s with a | b
  · exact Real.sqrt_pos.2 (by norm_num)
  · exact hw b

/-- **Witness, form (i), of the integrated step at level zero at an external field with the bound
of `F` supplied** (QED3.tex 31a47c5 eq:rgnl-integrated-step l.12710–12716 at `k = 0` on
`A' ∈ Dom_1`, `𝒞' ∈ 𝔛_1`, l.12699–12701). SAID FIRST, WHAT IT DOES NOT SHOW: neither side of the
identity is shown non-zero; the block field `A` is named by choice (the field of
`exists_ne_zero_mem_chamberPhotonDomain`, transported to the side `S`; `A ≠ 0` is shown), not
displayed by an equation; the block field is not shown to carry curvature or a fluctuation; the
parameters `(ρ, L, ε, bE, θ, p)` are bound with the theorem's own conditions on them (odd
`L ≥ 5`, `0 < ρ ≤ 1`, `0 < ε ≤ 1/200`, `0 ≤ θ < 1`; they hold for instance at `ρ = 1`, `L = 5`,
`ε = 1/200`, `θ = 0`, `p = 2` with any orthonormal basis `bE` of the block kernel, whose dimension
is `2L³ + 1 - 3L² > 0` by `finrank_blockAxialKernel_fin_three`), so the witness is stated at
every value of them. THE CONSTANTS BY CHOICE, as `let`s: `N₀`, the threshold of the eventual set
of the theorem in the exponent of `L`; the cube side `M = L^{N₀}`; the charge ceiling `ē` of
that statement at `M`. THE DATUM, every other component by an equation (`let`s): the charge
`q = min ē (1/2)`, `K' = 13`, `μ = 1`, the antiperiodic character `α_χ = π/q`, `Γ = γ₅`,
`α = 0`, `ε^v = 0`, `m = 0`, `𝔓 = 0`, the four orders lifted from `Fin` by `Fintype.equivFin`,
`p₀ = (-log q)^p` (l.6237–6238), `𝒳` the connected polymers, `wl` the printed weight `h_0/4`,
`lblk` the cube of a chosen point of each slice basis set, `f = 0`, `cube = 0`, `S = M K'`, and
the constant external field `𝒞' = e_1^{-1+2ε}/(2L)` of `𝔛_1` (`e_1 = L^{1/2} q`). CONCLUSION:
every hypothesis of the theorem at that datum, as a conjunct (`0 < ē`, `0 < q ≤ ē`,
`(-log q)^p > 0`, `13 ≤ K'`, `0 < μ ≤ 1`, the character, the three conditions on `Γ`, `0 ≤ α`,
the mass slot `‖m‖ ≤ 8 q^{3/4-8ε}` (l.8688–8689), `p₀`, the polymers, the two weight
positivities and the weight equation, the block labels, the three side equations), `A ≠ 0`,
`𝒞' ≠ 0`, the two domain premises `A ∈ Dom_1` and `𝒞' ∈ 𝔛_1`, and the conclusion of the theorem
there: the pair of the step in `R̃_0^- × 𝔛_0` and the identity of the integrated step. -/
theorem berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField_witness
    {κb : Type*} [Fintype κb] {G : Type*}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (p : ℝ) :
    let H :=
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
          ProbabilityTheory.gaussianReal 0 1) := by
  intro H N₀ M iM ē hē q hq₀ hq₁ K' iK μ αχ Γ α εv m 𝔓 o₁ o₂ o₃ o₄ p₀ iP hT' 𝒳 wl hwl iW₁ iW₂
    lblk f cube S iS hS hT A₀ A c₀ C'
  have hanti : ∀ i, chamberGammaFive * chamberGamma i * chamberGammaFive = -chamberGamma i :=
    fun i ↦ by
      rw [chamberGammaFive_mul_chamberGamma, Matrix.neg_mul, Matrix.mul_assoc,
        chamberGammaFive_mul_self, Matrix.mul_one]
  have hχ : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1 := fun I ↦ by
    have hq0' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq₀.ne'
    have e1 : Complex.I * (q : ℂ) * ((Real.pi / q : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      rw [mul_assoc, mul_comm (q : ℂ), Complex.ofReal_div, div_mul_cancel₀ _ hq0', mul_comm]
    rw [show ((αχ I : ℝ) : ℂ) = ((Real.pi / q : ℝ) : ℂ) from rfl, e1, Complex.exp_pi_mul_I]
    norm_num
  have hm : ‖m‖ ≤ 8 * q ^ (3 / 4 - 8 * ε) := by
    change ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hq₀.le _)
  have h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun _ ↦ mem_connectedPolymers
  have hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ :=
    fun Υ ↦ ⟨_, sliceBasisPoints_subset_sliceBasisSites Υ
      (sliceBasisPoints_nonempty (L := L) Υ).choose_spec, rfl⟩
  have hLq : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq₀
  have hA₀ := (exists_ne_zero_mem_chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M hLq ε
    hθ).choose_spec
  have hA : A ≠ 0 := (linkTransport hS).symm.map_ne_zero_iff.2 hA₀.1
  have hAD : linkTransport hS A ∈ chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M
      ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε θ := by
    rw [show linkTransport hS A = A₀ from (linkTransport hS).apply_symm_apply A₀]
    exact hA₀.2.2
  have hn : (0 : ℝ) < ((L * L ^ 0 : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (NeZero.pos L) (pow_pos (NeZero.pos L) 0))
  have ht₁ : 0 < ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε) := Real.rpow_pos_of_pos hLq _
  have ht₂ : 0 < ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε) := Real.rpow_pos_of_pos hLq _
  have hc0 : 0 < c₀ := div_pos ht₁ (mul_pos two_pos hn)
  have key : ∀ x n : ℝ, n ≠ 0 → n * (x / (2 * n)) = x / 2 := fun x n hn ↦ by
    rw [mul_div_assoc', mul_comm 2 n, mul_div_mul_left x 2 hn]
  have hX : C' ∈ differenceDomain (ι := Fin 3) (L * L ^ 0)
      (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) := by
    refine ⟨((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε) / 2, half_lt_self ht₁, 0, ht₂,
      fun y ν ↦ ?_, fun y β ν ↦ ?_⟩
    · simp only [C', Complex.norm_real, Real.norm_of_nonneg hc0.le]
      exact (key _ _ hn.ne').le
    · simp only [C', sub_self, mul_zero, norm_zero, le_refl]
  have hC0 : C' ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, 0⟩
    simp only [C', Pi.zero_apply, Complex.ofReal_eq_zero] at h0
    exact hc0.ne' h0
  have h3 := (hē.2 q hq₀ (min_le_left _ _)).2
  have H₂ := h3 K' le_rfl μ one_pos le_rfl αχ hχ Γ isHermitian_chamberGammaFive
    chamberGammaFive_mul_self hanti α le_rfl εv m hm 𝔓 p₀ rfl hT' h𝒳 wl (fun _ ↦ rfl) lblk hlblk
    f cube S hS hT A C' hAD hX
  exact ⟨hē.1, hq₀, min_le_left _ _, (hē.2 q hq₀ (min_le_left _ _)).1, le_rfl, one_pos, le_rfl, hχ,
    isHermitian_chamberGammaFive, chamberGammaFive_mul_self, hanti, le_rfl, hm, rfl, h𝒳, hwl,
    iW₂.out, fun _ ↦ rfl, hlblk, hT', rfl, hT, hA, hC0, hAD, hX, H₂⟩

end LevelZeroTowerExternalBoundWitness

end AbelianGauge
