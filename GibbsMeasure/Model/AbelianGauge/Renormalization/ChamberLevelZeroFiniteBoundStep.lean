/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroPhotonDomainStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrection

/-!
# The bound of `F` at level zero, and the exact step at level zero without it

QED3.tex 31a47c5 prop:rgnl-finite-bounds (eq:rgnl-F-bound, l.11822–11824) at `k = 0`, and
thm:rgnl-current-step at `k = 0` (l.12695–12741) on the printed domain `Dom_1 × 𝔛_1`
(l.12699–12701): the bound of the level-zero local term `F` in the form of the premise of the
exact step at level zero, with its three constants; the exact step with that premise discharged;
an application at a non-zero member of the domain. The constants are in the order of the print
(l.20847–20849 and l.21145–21148, the power `M` l.20912–20921, the charge range
l.11236–11268): the cube side `M` is a
power of `L` fixed before the charge ceiling, and the ceiling depends on `M`
(`96 M³ e^{1/4} ≤ 1`, l.11256).

* `AbelianGauge.exists_pow_chargeCeiling_levelZeroFiniteActivity_bound`: the bound of `F` at
  `k = 0`, token for token the premise of the exact step, at `κ = 9κ₀ + 7`, `e_F = q`, `ε_F = ε`.
* `AbelianGauge.exists_pow_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero`: the
  exact step at level zero on `Dom_1 × 𝔛_1` without the premise on `F`.
* `exists_pow_chargeCeiling_exists_ne_zero_stepTransform_eq_chamberInputDensity_levelZero` (in
  `AbelianGauge`): an application, a non-zero block field of `Dom_1` with `𝒞' = 0` below the ceiling
  of every large power of `L`, at which the exact step holds.

## References

* QED3.tex 31a47c5: l.6237–6238, l.8688–8689, l.11236–11268, l.11822–11824, l.12695–12741,
  l.20847–20849, l.20912–20921, l.21145–21148.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace CubicalCell

section LevelZeroFiniteBoundStep

/-- **eq:rgnl-F-bound at `k = 0` in the form of the premise of the exact step at level zero,
with its three constants** (QED3.tex 31a47c5 prop:rgnl-finite-bounds l.11822–11824 at `k = 0`, at
the data of prop:rgnl-finite-locality l.11580–11590). WHAT REMAINS, said first: no premise of the
bound; its data equations are hypotheses: the weight `wl` is the printed `h_0/4`
(`activityLegWeight (q^{-1/4}/4) (q^{-1/4+ε}/4)`), the box radius is the printed
`p_{0,0} = (-log q)^p` (l.6237–6238, `p` the print's cutoff exponent `p_0`), the mass slot lies in
the level-zero ball `‖m‖ ≤ 8 q^{3/4-8ε}` (l.8688–8689), `μ, α ≥ 0`, and the pair `ζ₀` lies in
`R̃_0^- × 𝔛_0` (enlargement `R = L M`). WEAKER THAN THE PRINT, said first: the basis `bE` of the
block axial kernel, the Hölder exponent `0 ≤ θ < 1` and `p` are fixed before the constants; the
fermion constants are the carrier's existential ones (inside the proof). THE ORDER
(l.20847–20849 and l.21145–21148, the charge range l.11236–11268): after
`(ρ, L, ε, bE, θ, p)` the rate `κ = 9κ₀ + 7 ≥ 7κ₀ + 7`, then every sufficiently large power `M`
of `L` (l.20912), then a charge ceiling `ē` that depends on `M` (`96 M³ e^{1/4} ≤ 1`, l.11256).
CONCLUSION: for `0 < q ≤ ē`, `(-log q)^p > 0`, the constants `e_F = q ≥ 0` and `ε_F = ε` with
`c_S q^{1/4-5ε} ≤ 1` (l.11260), and for all data, every `Y ∈ 𝒳` and every box point
`z ∈ [-p₀, p₀]`: `‖F(z, Y)‖_{(h_0/4; w_W)} ≤ 36 c_X² K₀² q^{1/4-5ε} e^{-(κ-2κ₀-2) d_M(Y)}`, token
for token the premise on `F` of
`exists_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero_of_photonDomain` at
`(κ, q, ε)`. Proof: clause (a) of `exists_chargeCeiling_levelZeroFiniteBounds` (the photon box
bound of prop:rgnl-contour-domains l.11297–11300 is discharged there), the rate of
`exists_chargeCeiling_levelZeroFiniteBounds_conditions`, and `eventually_mul_rpow_le`. -/
theorem exists_pow_chargeCeiling_levelZeroFiniteActivity_bound {κb : Type*} [Fintype κb] {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (p : ℝ) :
    ∃ κ : ℝ, 7 * decay₀ + 7 ≤ κ ∧
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) Filter.atTop, ∀ [NeZero M], ∃ ē : ℝ, 0 < ē ∧
      ∀ q : ℝ, 0 < q → q ≤ ē → 0 < (-Real.log q) ^ p ∧ 0 ≤ q ∧
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * q ^ (1 / 4 - 5 * ε) ≤ 1 ∧
      ∀ (K' : ℕ) [NeZero K'] (μ : ℝ), 0 ≤ μ →
      ∀ Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, Γ.IsHermitian → Γ * Γ = 1 →
      (∀ i, Γ * chamberGamma i * Γ = -chamberGamma i) → ∀ α : ℝ, 0 ≤ α →
      ∀ m : ℂ, ‖m‖ ≤ 8 * q ^ (3 / 4 - 8 * ε) →
      ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))),
      (∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ p₀ : ℝ, p₀ = (-Real.log q) ^ p →
      ∀ wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ,
      (∀ g, wl g = activityLegWeight (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
      ∀ ζ₀ ∈ splitGaugeDomain (L ^ 0) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - q ^ ε) * connectionThreshold q ε 1) ((1 - q ^ ε) * connectionThreshold q ε 2)
          ((1 - q ^ ε) * connectionThreshold q ε 3) (connectionThreshold q ε 1)
          (connectionThreshold q ε 2) (connectionThreshold q ε 3) ×ˢ
          differenceDomain (L ^ 0) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)),
      ∀ Y ∈ 𝒳,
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
          (weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 bE fun c ↦ (z c : ℝ)) 𝒳 ζ₀ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * q ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * K') Y) := by
  obtain ⟨κ, hκ7, -, HC⟩ := exists_chargeCeiling_levelZeroFiniteBounds_conditions.{0}
  have hLκ := (HC L hLo hL5).1
  have hw0 : ∀ i, 0 < (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> simp
  have hbL : (0 : ℝ) < 1 / (L : ℝ) := one_div_pos.2 (Nat.cast_pos.2 (NeZero.pos L))
  have h5 : 0 < 1 / 4 - 5 * ε := by linarith
  obtain ⟨ē₂, hē₂, H₂⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    (eventually_mul_rpow_le (10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ)) one_pos h5)
  refine ⟨κ, hκ7, ?_⟩
  filter_upwards [exists_chargeCeiling_levelZeroFiniteBounds ![6, 6 * √2, 6 * √2, 6] ρ hρ hρ1 hw0
    rfl hκ7 L hLo hL5 hLκ hbL hθ hθ1 bE] with M hM
  intro hM0
  obtain ⟨ē₁, hē₁, H₁⟩ := @hM hM0 ε p hε hε'
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun q hq hqē ↦ ?_⟩
  obtain ⟨hp, Ha, -, -⟩ := H₁ q hq (hqē.trans (min_le_left _ _))
  refine ⟨hp, hq.le, H₂ q hq (hqē.trans (min_le_right _ _)), ?_⟩
  intro K' _ μ hμ Γ hΓ hΓΓ hanti α hα m hm _ _ 𝒳 h𝒳 p₀ hp₀ wl hwl ζ₀ hζ₀ Y hY z
  subst hp₀
  obtain rfl : wl = fun j ↦ activityLegWeight (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4)
      (ofLex j).1 := funext hwl
  have h𝒳' : ∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun X hX ↦ by
    have hc := (h𝒳 X).1 hX
    obtain ⟨⟨x, hx⟩⟩ := hc.nonempty
    exact ⟨⟨x, Finset.mem_coe.1 hx⟩, hc⟩
  exact Ha Γ hΓ hΓΓ hanti K' μ hμ α hα m hm 𝒳 h𝒳' ζ₀ hζ₀ Y ((h𝒳 Y).1 hY) z

/-- **The exact step at level zero on the printed domain `Dom_1 × 𝔛_1` without the premise on
`F`** (QED3.tex 31a47c5 thm:rgnl-current-step at `k = 0`: eq:rgnl-exact-step l.12702–12706 for
`A' ∈ Dom_1` and `𝒞' ∈ 𝔛_1`, l.12699–12701, with the data l.12730–12741). WHAT REMAINS, said
first: no premise on `F`: eq:rgnl-F-bound at `k = 0` (l.11822–11824) is supplied by
`exists_pow_chargeCeiling_levelZeroFiniteActivity_bound`; its data equations are hypotheses of the
step: `0 ≤ α`, the mass slot `‖m‖ ≤ 8 q^{3/4-8ε}` (l.8688–8689), the printed box radius
`p₀ = (-log q)^p` (l.6237–6238) and the printed weight `wl = h_0/4`. WEAKER THAN THE PRINT, said
first: the frame of
`exists_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero_of_photonDomain` (`K' ≥ 13`;
a unit-mesh mass `μ ∈ (0, 1]`; a real character `α_χ`; the matrix `Γ` hermitian, an involution,
anticommuting with the chamber gammas; the output density is the carrier's
`chamberInputDensity`; `ε^{v,+} = L³(ε^v + δε_0^0)` exactly); the basis `bE`, the Hölder exponent
`0 ≤ θ < 1` and the cutoff exponent `p` are fixed before the constants. THE ORDER IS THE PRINT'S
(l.20847–20849 and l.21145–21148, the charge range l.11236–11268): every sufficiently large
power `M` of `L` (l.20912), then a charge ceiling `ē` that depends on `M`; the frame's ceiling,
uniform in `M`, is not reached by the bound of `F`, whose conditions couple `M` and the charge
(`96 M³ e^{1/4} ≤ 1`, l.11256). Below `ē` the box radius `(-log q)^p` is positive. Proof: the
frame; the pair of the step in `R̃_0^- × 𝔛_0`
(`connectionScale_add_seam_mem_splitGaugeDomain_prod_of_mem_chamberPhotonDomain`); the bound of
`F` at that pair; `L ∣ M`, `M/L` odd, `4L < M` and the frame's threshold for the large powers of
`L`. BINDER ORDER: `κb`, `G`, `ρ`, `L`, `ε`, `bE`, `θ`, `p`; `∀ᶠ M`; `∃ ē`; `q`; `K'`; `μ`;
`α_χ`; `Γ`; the data of the frame, with `0 ≤ α` after `α`, the mass condition after `m`,
`p₀ = (-log q)^p` after `p₀` and the weight equation after the positivity of `wl`. -/
theorem exists_pow_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero
    {κb : Type*} [Fintype κb] {G : Type*}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (p : ℝ) :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) Filter.atTop, ∀ [NeZero M], ∃ ē : ℝ, 0 < ē ∧
      ∀ q : ℝ, 0 < q → q ≤ ē → 0 < (-Real.log q) ^ p ∧ ∀ (K' : ℕ) [NeZero K'],
      13 ≤ K' → ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
      ∀ Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, Γ.IsHermitian → Γ * Γ = 1 →
      (∀ i, Γ * chamberGamma i * Γ = -chamberGamma i) →
      ∀
    (α : ℝ) (_ : 0 ≤ α) (εv m : ℂ) (_ : ‖m‖ ≤ 8 * q ^ (3 / 4 - 8 * ε))
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
    (p₀ : ℝ) [Fact (0 < p₀)] (_ : p₀ = (-Real.log q) ^ p)
    (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K')) (h₁ : L * (M * K') = L ^ 0 * (L * (M * K')))
    (_ : towerSize L (M * K') 1 = L ^ 0 * (L * (M * K')))
    (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K'))
    (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K'))
    (_ : L * L ^ 0 * (M * K') = L ^ 0 * (L * (M * K')))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (_ : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
      (connectionScale L (L ^ 0) (M * K') (C', 0)).1 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (_ : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (_ : ∀ g, wl g = activityLegWeight (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4)
      (ofLex g).1)
    (ζ₀ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (_ : ζ₀ = ((connectionScale L (L ^ 0) (M * K')
        (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).1 +
      fun l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) ↦
        ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ),
      (connectionScale L (L ^ 0) (M * K') (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).2))
    (_ : A' ∈ chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M
      ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε θ)
    (_ : C' ∈ differenceDomain (ι := Fin 3) (L * L ^ 0)
      (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)))
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * K'))
    (_ : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ)
    (φ : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
    (_ : φ =
      ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (1 / (L : ℝ)))ᵀ
        (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)ᵀ
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ (chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))⁻¹)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ (chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))⁻¹)
        (1 / (L : ℝ)))ᵀ))
    (u : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (_ : WeightedEven.val _ 1 u = ExteriorAlgebra.map φ (gaussianForm (((48 : ℂ)⁻¹ * m) •
      (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) (ChamberSite (L ^ 0 * (L
          * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ))))
    (Ψ : Finset (Fin 3 → ZMod (L * K')) →
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (_ : ∀ X ∈ connectedPolymers (L * K'), WeightedEven.val _ 1 (Ψ X) =
      ExteriorAlgebra.map (φ ∘ₗ pairMap
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (ζ₀.1 + ζ₀.2) y.1.1.1 y.1.2.1)))
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (-(ζ₀.1 + ζ₀.2)) y.1.1.1 y.1.2.1))))
      (levelZeroFluctuationLogarithm chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ 0 * (L * (M * K')))) (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
          torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ Γ (1 / (L : ℝ))
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α m 𝒳 bE
        p₀ wl 𝒳 𝒳 X ζ₀))
    (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (cube : ChamberSite (L * L ^ 0 * (M * K')) → (Fin 3 → ZMod K')),
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
          (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            x.1))
          (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
            chamberStepBlockPhase L 0 (M * K') q αχ A' C' (siteCast h₀ x.1)) (1 / L) L
          (chamberStepOutgoingPhase L 0 (M * K') q A')
          (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ ↦
            chamberLevelZeroDensity ρ μ (L ^ 0 * (L * (M * K'))) q αχ εv m
            (connectedPolymers (L * K')) 𝔓
            (linkTransport h₁ (chamberBlockField L (M * K') 0 bE A' z))
            (connectionScale L (L ^ 0) (M * K') (C', 0)).1) =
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
        A' C' := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero_of_photonDomain
      (κb := κb) (G := G) hρ hρ1 L hLo hL5 hε hε'
  obtain ⟨κ, hκ, HF⟩ :=
    exists_pow_chargeCeiling_levelZeroFiniteActivity_bound hρ hρ1 L hLo hL5 hε hε' bE hθ hθ1 p
  have hL1n : 1 < L := by omega
  have hL1 : (1 : ℝ) < L := Nat.one_lt_cast.2 hL1n
  have hc0 : 0 < 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL1 (by linarith))
  obtain ⟨ē₂, hē₂, H₂⟩ :=
    exists_pos_forall_le_of_eventually_nhdsGT (eventually_mul_rpow_le 1 hc0 hε)
  have hLt : Filter.Tendsto (fun j : ℕ ↦ ((L ^ j : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hL1n)
  have hside : ∀ᶠ M : ℕ in Filter.map (L ^ ·) Filter.atTop,
      L ∣ M ∧ Odd (M / L) ∧ 4 * L < M ∧ M₀ ≤ (M : ℝ) := by
    refine Filter.eventually_map.2 ?_
    filter_upwards [Filter.eventually_ge_atTop 2,
      hLt.eventually (Filter.eventually_ge_atTop M₀)] with j hj hjM
    try beta_reduce
    refine ⟨dvd_pow_self L (by omega), ?_, ?_, hjM⟩
    · have h := Nat.pow_div (show 1 ≤ j by omega) (NeZero.pos L)
      rw [pow_one] at h
      rw [h]
      exact hLo.pow
    · calc 4 * L < 5 * L := by omega
        _ ≤ L * L := Nat.mul_le_mul_right L hL5
        _ = L ^ 2 := (sq L).symm
        _ ≤ L ^ j := Nat.pow_le_pow_right (NeZero.pos L) hj
  filter_upwards [HF, hside] with M hFM hsM
  intro hM0
  obtain ⟨hdvd, hodd, h4L, hM₀⟩ := hsM
  obtain ⟨ē₁, hē₁, HF'⟩ := @hFM hM0
  refine ⟨min ē₀ (min ē₁ ē₂), lt_min hē₀ (lt_min hē₁ hē₂), fun q hq hqē ↦ ?_⟩
  have hq₀ : q ≤ ē₀ := hqē.trans (min_le_left _ _)
  have hq₁ : q ≤ ē₁ := hqē.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq₂ : q ≤ ē₂ := hqē.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hp, -, hcS, HFq⟩ := HF' q hq hq₁
  refine ⟨hp, ?_⟩
  intro K' _ hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti α hα εv m hm 𝔓 _ _ _ _ p₀ _ hp₀ A' C' h₀ h₁ h₂ h
    hT' e B hB 𝒳 h𝒳 wl _ _ hwl ζ₀ hζ₀ hA' hC' lblk hlblk φ hφ u hu Ψ hΨ f cube
  have hc : q ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    (one_mul (q ^ ε)).symm.le.trans (H₂ q hq hq₂)
  have hzdom :=
    connectionScale_add_seam_mem_splitGaugeDomain_prod_of_mem_chamberPhotonDomain (k := 0)
      (by omega) hK' hq (by linarith) hθ hc αχ hT' hA' hC'
  have hFb := HFq K' μ hμ.le Γ hΓ hΓΓ hanti α hα m hm 𝒳 h𝒳 p₀ hp₀ wl hwl ζ₀
    (by rw [hζ₀]; exact hzdom)
  exact H q hq hq₀ M K' hdvd hodd h4L hM₀ hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti θ hθ α εv m 𝔓 bE p₀
    A' C' h₀ h₁ h₂ h hT' e B hB h𝒳 wl ζ₀ hζ₀ hA' hC' hFb hκ hq.le hcS lblk hlblk φ hφ u hu Ψ hΨ
    f cube

/-- Label RV138-g. APPLICATION AT A NON-ZERO MEMBER OF THE DOMAIN; NOT A WITNESS AT ITS OWN
CONSTANTS. Said first: the statement binds the eventual set of M and the ceiling ē again; they are
those of exists_pow_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero in the proof only
(as label RV134-k). It shows that the two domain premises of that theorem (A′ ∈ Dom_1, 𝒞′ ∈ 𝔛_1)
hold at a non-zero constant block field with 𝒞′ = 0; that datum exists at every positive charge and
every side (exists_ne_zero_mem_chamberPhotonDomain, zero_mem_differenceDomain_chamber), so in
particular below the theorem's own ceiling. It does not show: curvature or a fluctuation; 𝒞′ ≠ 0;
that the remaining data (B, 𝒳, wl with its two positivity instances, ζ₀, lblk, φ, u, Ψ, p₀ > 0, μ,
α_χ, Γ) are jointly satisfiable; a non-zero value of either side.

**Application at a non-zero member of the domain: the exact step at level zero without the premise
on `F` applies at a non-zero block field** (QED3.tex 31a47c5 thm:rgnl-current-step at `k = 0`,
l.12699–12706, at `𝒞' = 0`).
WHAT IT DOES NOT SHOW, said first: the block field is one constant field (no curvature, no
fluctuation) and `𝒞' = 0`; the data of the step stay universally quantified with their equations
(`B`, `𝒳`, `wl`, `ζ₀`, `lblk`, `φ`, `u`, `Ψ`, the weight `wl = h_0/4`, `p₀ = (-log q)^p`), as do
`μ`, `α_χ`, `Γ`, `α`, `m` with their conditions (which hold at `μ = 1`, `α_χ = 0`, `Γ = γ₅`,
`α = 0`, `m = 0`); the positivity of the printed weight is not shown here. The power `M` and the
ceiling `ē` are those of `exists_pow_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero`,
taken in the proof and not changed; the statement binds them again. The weaker-than-print items of
that theorem apply. STATEMENT: for odd `L ≥ 5`, `0 < ε ≤ 1/200`, `0 < ρ ≤ 1`, the basis `bE`,
`0 ≤ θ < 1` and `p`, for every sufficiently large power `M` of `L` there is a ceiling `ē > 0` such
that for every `0 < q ≤ ē`: `(-log q)^p > 0`, and for every `K' ≥ 13` there is a block field
`A' ≠ 0` with `H_1^ph A' ≠ 0` and `A' ∈ Dom_1` at `e_1 = L^{1/2} q`, while `0 ∈ 𝔛_1`, at which the
exact step holds for `𝒞' = 0` and all data (`exists_ne_zero_mem_chamberPhotonDomain`,
`zero_mem_differenceDomain_chamber`). BINDER ORDER: `κb`, `G`, `ρ`, `L`, `ε`, `bE`, `θ`, `p`;
`∀ᶠ M`; `∃ ē`; `q`; `K'`; `hT'`; `∃ A'`; `μ`; `α_χ`; `Γ`; the data with `𝒞'` and `𝒞' = 0`. -/
theorem exists_pow_chargeCeiling_exists_ne_zero_stepTransform_eq_chamberInputDensity_levelZero
    {κb : Type*} [Fintype κb] {G : Type*}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (p : ℝ) :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) Filter.atTop, ∀ [NeZero M], ∃ ē : ℝ, 0 < ē ∧
      ∀ q : ℝ, 0 < q → q ≤ ē → 0 < (-Real.log q) ^ p ∧ ∀ (K' : ℕ) [NeZero K'], 13 ≤ K' →
      ∀ (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K')),
      ∃ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ, A' ≠ 0 ∧
        chamberPhotonField L (0 + 1) (M * K') hT' A' ≠ 0 ∧
        A' ∈ chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε θ ∧
        (0 : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ∈
          differenceDomain (ι := Fin 3) (L * L ^ 0) (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) ∧
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
      ∀ Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, Γ.IsHermitian → Γ * Γ = 1 →
      (∀ i, Γ * chamberGamma i * Γ = -chamberGamma i) →
      ∀
    (α : ℝ) (_ : 0 ≤ α) (εv m : ℂ) (_ : ‖m‖ ≤ 8 * q ^ (3 / 4 - 8 * ε))
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
    (p₀ : ℝ) [Fact (0 < p₀)] (_ : p₀ = (-Real.log q) ^ p)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) (_ : C' = 0)
    (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K')) (h₁ : L * (M * K') = L ^ 0 * (L * (M * K')))
    (_ : towerSize L (M * K') 1 = L ^ 0 * (L * (M * K')))
    (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K'))
    (_ : L * L ^ 0 * (M * K') = L ^ 0 * (L * (M * K')))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (_ : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
      (connectionScale L (L ^ 0) (M * K') (C', 0)).1 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (_ : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (_ : ∀ g, wl g = activityLegWeight (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4)
      (ofLex g).1)
    (ζ₀ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (_ : ζ₀ = ((connectionScale L (L ^ 0) (M * K')
        (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).1 +
      fun l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) ↦
        ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ),
      (connectionScale L (L ^ 0) (M * K') (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).2))
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * K'))
    (_ : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ)
    (φ : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
    (_ : φ =
      ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (1 / (L : ℝ)))ᵀ
        (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)ᵀ
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ (chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))⁻¹)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ (chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))⁻¹)
        (1 / (L : ℝ)))ᵀ))
    (u : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (_ : WeightedEven.val _ 1 u = ExteriorAlgebra.map φ (gaussianForm (((48 : ℂ)⁻¹ * m) •
      (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) (ChamberSite (L ^ 0 * (L
          * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ))))
    (Ψ : Finset (Fin 3 → ZMod (L * K')) →
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (_ : ∀ X ∈ connectedPolymers (L * K'), WeightedEven.val _ 1 (Ψ X) =
      ExteriorAlgebra.map (φ ∘ₗ pairMap
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (ζ₀.1 + ζ₀.2) y.1.1.1 y.1.2.1)))
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (-(ζ₀.1 + ζ₀.2)) y.1.1.1 y.1.2.1))))
      (levelZeroFluctuationLogarithm chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ 0 * (L * (M * K')))) (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
          torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ Γ (1 / (L : ℝ))
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α m 𝒳 bE
        p₀ wl 𝒳 𝒳 X ζ₀))
    (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (cube : ChamberSite (L * L ^ 0 * (M * K')) → (Fin 3 → ZMod K')),
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
          (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            x.1))
          (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
            chamberStepBlockPhase L 0 (M * K') q αχ A' C' (siteCast h₀ x.1)) (1 / L) L
          (chamberStepOutgoingPhase L 0 (M * K') q A')
          (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ ↦
            chamberLevelZeroDensity ρ μ (L ^ 0 * (L * (M * K'))) q αχ εv m
            (connectedPolymers (L * K')) 𝔓
            (linkTransport h₁ (chamberBlockField L (M * K') 0 bE A' z))
            (connectionScale L (L ^ 0) (M * K') (C', 0)).1) =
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
        A' C' := by
  filter_upwards [exists_pow_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero
    (G := G) hρ hρ1 L hLo hL5 hε hε' bE hθ hθ1 p] with M hM
  intro hM0
  obtain ⟨ē, hē, H⟩ := @hM hM0
  refine ⟨ē, hē, fun q hq hqē ↦ ?_⟩
  obtain ⟨hp, H'⟩ := H q hq hqē
  refine ⟨hp, fun K' _ hK' hT' ↦ ?_⟩
  have hLq : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  obtain ⟨A', hA0, hH0, hAD⟩ :=
    exists_ne_zero_mem_chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M hLq ε hθ
  have hX := zero_mem_differenceDomain_chamber (n := L * L ^ 0) (N := M * K') (ε := ε) hLq
  refine ⟨A', hA0, hH0, hAD, hX, ?_⟩
  intro μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti α hα εv m hm 𝔓 _ _ _ _ p₀ _ hp₀ C' hC0 h₀ h₁ h₂ h e B hB
    𝒳 h𝒳 wl _ _ hwl ζ₀ hζ₀ lblk hlblk φ hφ u hu Ψ hΨ f cube
  subst hC0
  exact H' K' hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti α hα εv m hm 𝔓 p₀ hp₀ A' 0 h₀ h₁ h₂ h hT' e B hB
    h𝒳 wl hwl ζ₀ hζ₀ hAD hX lblk hlblk φ hφ u hu Ψ hΨ f cube

end LevelZeroFiniteBoundStep

end AbelianGauge
