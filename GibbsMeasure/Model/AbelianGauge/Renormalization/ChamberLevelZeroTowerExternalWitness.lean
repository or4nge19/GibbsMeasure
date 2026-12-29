/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroTowerExternalStep

/-!
# The integrated step at level zero applied at a non-zero external field

Application of
`exists_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField`
(QED3.tex 31a47c5 eq:rgnl-integrated-step l.12710–12716 at `k = 0`, on the domain `Dom_1 × 𝔛_1` of
l.12699–12701) (the constants are the theorem's in the proof; the statement binds them again), at
a non-zero block field of `Dom_1` and
a non-zero constant external field of `𝔛_1`; a REDUCTION on the bound of `F`, as the theorem.

* `exists_chargeCeiling_exists_ne_zero_berezin_chamberInputDensity_levelZero_externalField`.

## References

* QED3.tex 31a47c5: l.11822–11824, l.12699–12716, l.14173–14184.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace CubicalCell

/-- Label RV141-d. APPLICATION AT NON-ZERO MEMBERS OF Dom_1 AND 𝔛_1; A REDUCTION ON hFb IN THE FRAME
OF LABEL RV138-f; NOT A WITNESS. Said first: the statement binds ē₀ and M₀ again (they are those of
exists_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField in the proof
only); the fields are bound existentially and the statement shows of them only A ≠ 0, A ∈ Dom_1, 𝒞′
≠ 0, 𝒞′ ∈ 𝔛_1 (that they are constants, A the field of exists_ne_zero_mem_chamberPhotonDomain and 𝒞′
= e_1^{-1+2ε}/(2L), is in the proof); the bound of F (hFb, eq:rgnl-F-bound l.11822–11824 at k = 0)
stays a premise, and the premise and the conclusion are token for token those of the theorem. It
shows that the two domain premises of the theorem hold at non-zero members, at every charge 0 < q ≤
ē₀, every side of the frame and every θ ≥ 0. It does not show: that hFb holds at these fields for
any data (no statement applies the theorem with hFb supplied;
exists_pow_chargeCeiling_levelZeroFiniteActivity_bound gives the bound of F at its own data below a
ceiling that depends on M); that the hypotheses of the theorem are jointly satisfiable; curvature, a
fluctuation, a trajectory's a^{[1]}; a non-zero value of either side. The frame binds ē₀ and M₀
after (ρ, L, ε), before the charge q and the cube side M: label RV138-f applies to this statement
and to the theorem.
Label RV138-f. REDUCTION ON hFb IN A FRAME THAT IS NOT THE PRINT'S ORDER OF CONSTANTS. The frame
binds one charge ceiling ē₀ and one cube floor M₀ after (ρ, L, ε), before the charge q and the cube
side M. QED3.tex 31a47c5 chooses M, a large power of L (l.20912–20921), before the charge ceiling
(l.20847–20849, l.21145–21148), and its charge conditions contain M (3Me^ε ≤ 1, 96M³e^{1/4} ≤ 1,
88M³e^{1/4−6ε} ≤ 1, l.11252–11258; 'All are imposed by the fixed choice of the charge ceiling',
l.11268). The premise hFb is supplied on the carrier only below a ceiling that depends on M:
exists_pow_chargeCeiling_levelZeroFiniteActivity_bound gives it for a basis bE, 0 ≤ θ < 1 and p
fixed first, every sufficiently large power M of L and 0 < q ≤ ē(M), at κ = 9κ₀ + 7, e_F = q, ε_F =
ε, the printed weight h_0/4, the printed radius p₀ = (−log q)^p, ‖m‖ ≤ 8q^{3/4−8ε}, μ ≥ 0, α ≥ 0.
With no premise on F this statement is therefore known at those data and at q ≤ min(ē₀, ē(M)) only
[ChamberLevelZeroTowerExternalWitness:53: no statement at 83d91693 applies it with the premise
supplied]. For ē(M) < q ≤ ē₀, for M not a power of L, for θ ≥ 1, another weight, radius or mass
slot, no statement supplies hFb and it is not shown that hFb holds: the uniformity of ē₀ in M is a
property of the reduction, not of the exact step.
**Application: the integrated step at level zero applies at a non-zero external field of `𝔛_1`**
(QED3.tex 31a47c5 eq:rgnl-integrated-step l.12710–12716 at `k = 0` with `A' ∈ Dom_1`,
`𝒞' ∈ 𝔛_1`, l.12699–12701; the first step of l.14173–14184). WHAT IT DOES NOT SHOW, said first:
the bound of `F` (`hFb`, eq:rgnl-F-bound l.11822–11824 at `k = 0`) stays the one named premise, so
this is a REDUCTION on it, as the theorem; the block field is one constant field (no curvature, no
fluctuation) and the external field `𝒞'` is one non-zero CONSTANT field of `𝔛_1` (its first
differences vanish), not the trajectory's `a^{[1]}`; the data of the step and the free data stay
universally quantified, as do `μ`, `α_χ` and `Γ` with their conditions; the frame of
`exists_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField`
applies. STATEMENT: at that theorem's ceiling `ē₀` and threshold `M₀` (taken by `obtain`), for
every charge `0 < q ≤ ē₀`, cube side `M` and torus factor `K'` of the frame, every `θ ≥ 0` and
every side `S = M K'`, there are a block field `A ≠ 0` on `S` with `A ∈ Dom_1` (read on `M K'`, at
`e_1 = L^{1/2} q`) and an external field `𝒞' ≠ 0` of `𝔛_1` (the constant `e_1^{-1+2ε}/(2L)`) at
which the theorem's conclusion holds for all data of the step satisfying `hFb`
(`exists_ne_zero_mem_chamberPhotonDomain`, then the theorem). BINDER ORDER: that of the theorem
with `hT'`, `θ`, `S`, `hS` before `∃ A`, `∃ 𝒞'`; then `μ`, `α_χ`, `Γ`, the data, `hT`, `hFb`. -/
theorem exists_chargeCeiling_exists_ne_zero_berezin_chamberInputDensity_levelZero_externalField
    {κb : Type*} [Fintype κb] {G : Type*}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M →
      13 ≤ K' → ∀ (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K')) (θ : ℝ), 0 ≤ θ →
      ∀ (S : ℕ) [NeZero S] (hS : S = M * K'),
      ∃ A : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ, A ≠ 0 ∧
      linkTransport hS A ∈ chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε θ ∧
      ∃ C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ, C' ≠ 0 ∧
      C' ∈ differenceDomain (ι := Fin 3) (L * L ^ 0)
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) ∧
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
      ∀ Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, Γ.IsHermitian → Γ * Γ = 1 →
      (∀ i, Γ * chamberGamma i * Γ = -chamberGamma i) →
      ∀
    (α : ℝ) (εv m : ℂ)
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)]
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (_ : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    {κ eF εF : ℝ}
    (_ : 7 * decay₀ + 7 ≤ κ) (_ : 0 ≤ eF)
    (_ : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * eF ^ (1 / 4 - 5 * εF) ≤ 1)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * K'))
    (_ : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ)
    (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (cube : ChamberSite (L * L ^ 0 * (M * K')) → (Fin 3 → ZMod K'))
    (hT : L * S = L ^ 0 * (L * (M * K'))),
      (∀ Y ∈ 𝒳,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
            (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
            torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ Γ (1 / (L : ℝ))
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α L m
          (weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 bE fun c ↦ (z c : ℝ)) 𝒳
          ((connectionScale L (L ^ 0) (M * K')
              (chamberPhotonField L (0 + 1) (M * K') hT' (linkTransport hS A), C')).1 +
            fun l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) ↦
              ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ),
            (connectionScale L (L ^ 0) (M * K')
              (chamberPhotonField L (0 + 1) (M * K') hT' (linkTransport hS A), C')).2) Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * eF ^ (1 / 4 - 5 * εF) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * K') Y)) →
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
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField
      (κb := κb) (G := G) hρ hρ1 L hLo hL5 hε hε'
  refine ⟨ē₀, hē₀, M₀, ?_⟩
  intro q hq hqē M K' _ _ hLM hodd h4 hM₀ hK' hT' θ hθ S _ hS
  have hLq : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  obtain ⟨A', hA0, -, hAD⟩ :=
    exists_ne_zero_mem_chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M hLq ε hθ
  have hn : (0 : ℝ) < ((L * L ^ 0 : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (NeZero.pos L) (pow_pos (NeZero.pos L) 0))
  have ht₁ : 0 < ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε) := Real.rpow_pos_of_pos hLq _
  have ht₂ : 0 < ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε) := Real.rpow_pos_of_pos hLq _
  have key : ∀ x n : ℝ, n ≠ 0 → n * (x / (2 * n)) = x / 2 := fun x n hn ↦ by
    rw [mul_div_assoc', mul_comm 2 n, mul_div_mul_left x 2 hn]
  set c₀ : ℝ := ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε) / (2 * ((L * L ^ 0 : ℕ) : ℝ)) with hc₀
  have hc0 : 0 < c₀ := div_pos ht₁ (mul_pos two_pos hn)
  have hX : (fun _ ↦ (c₀ : ℂ) : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ∈
      differenceDomain (ι := Fin 3) (L * L ^ 0)
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) := by
    refine ⟨((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε) / 2, half_lt_self ht₁, 0, ht₂,
      fun y μ ↦ ?_, fun y α μ ↦ ?_⟩
    · simp only [Complex.norm_real, Real.norm_of_nonneg hc0.le]
      rw [hc₀]
      exact (key _ _ hn.ne').le
    · simp only [sub_self, mul_zero, norm_zero, le_refl]
  have hC0 : (fun _ ↦ (c₀ : ℂ) : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ≠
      0 := by
    intro h
    have h0 := congrFun h ⟨0, 0⟩
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at h0
    exact hc0.ne' h0
  have hA : (linkTransport hS).symm A' ≠ 0 := (linkTransport hS).symm.map_ne_zero_iff.2 hA0
  have hD : linkTransport hS ((linkTransport hS).symm A') ∈
      chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε θ := by
    rw [(linkTransport hS).apply_symm_apply A']
    exact hAD
  refine ⟨(linkTransport hS).symm A', hA, hD, fun _ ↦ (c₀ : ℂ), hC0, hX, ?_⟩
  intro μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti α εv m 𝔓 _ _ _ _ bE p₀ _ 𝒳 h𝒳 wl _ _ κ eF εF hκ he hcS
    lblk hlblk f cube hT hFb
  exact H q hq hqē M K' hLM hodd h4 hM₀ hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti θ hθ α εv m 𝔓 bE p₀
    hT' h𝒳 wl hκ he hcS lblk hlblk f cube S hS hT ((linkTransport hS).symm A')
    (fun _ ↦ (c₀ : ℂ)) hD hX hFb

end AbelianGauge
