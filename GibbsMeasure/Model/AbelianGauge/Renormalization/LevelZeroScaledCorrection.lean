/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteBounds

/-!
# The level-zero scaled correction below one charge ceiling

QED3.tex 31a47c5 at `k = 0`: the finite bounds of prop:rgnl-finite-bounds (l.11822–11824), the
holomorphy of `E_0^#` (l.12579) and the norm clause of prop:rgnl-scaled-correction
(l.12526–12530) with the constants chosen in the order of prop:ordered-constants
(l.20853–20918) and NO scalar hypothesis left: the fixed parameters, then every sufficiently
large power `M` of `L`, every `ε` and cutoff exponent `p`, ONE charge ceiling `ē > 0`, and below
it all data.

## Main results

* `eventually_le_rpow_sub_one_map_pow`: every large power `M` of `L` has `M^{1/54} - 1 ≥ c`
  (the parameter radius of eq:constants-M at every rate `κ`).
* `exists_chargeCeiling_levelZeroFiniteBounds`: for every rate `κ ≥ 7κ₀ + 7` and every odd
  `L ≥ 5` with `L(κ - 6κ₀ - 4) - 1 ≥ κ`, the `F`-bound at `k = 0`, the holomorphy of `E_0^#`
  and `‖E_0^*‖_1^x ≤ e^{1/4-6ε}` for every charge `0 < e ≤ ē` and all data.
* `Extraction.activityLegWeight_pos`, `levelZeroChargeCeiling_data`: the data hypotheses of
  `exists_chargeCeiling_levelZeroFiniteBounds` hold together (`Γ = γ₅`, `K' = 13`, a nonzero
  connection of `R̃_0^- × 𝔛_0`, the box, the weights, the labels, a nonzero charge).
* `finiteActivity_lineMap_local`, `levelZeroFiniteActivity_lineMap`: the level-zero `F` is
  affine in the mass `m'` (it enters only through the local terms `-[X = □] m' ⟨ψ̄, ψ⟩_□`).
* `activityNorm_sub_reblockFamily_levelZeroFluctuationLogarithm_le`,
  `activityNorm_sub_levelZeroScaledCorrection_le`: eq:rgnl-coupling-Lipschitz at `k = 0` reduced
  to the `F`-bound along the complex line of masses (Schwarz's lemma on the disc `|t| δ < 3`).
* `exists_chargeCeiling_levelZeroScaledCorrection_lipschitz`: eq:rgnl-coupling-Lipschitz at
  `k = 0` (l.12531–12541, the second quotient absent) at the printed constant
  `e^{1/4-6ε} |m₁ - m₂| / w_0^m` on `Ball_0^x(1)`, below one charge ceiling, no scalar
  hypothesis left; `exists_ne_norm_le_levelZeroMassWindow` (two distinct masses of the ball).
* `exists_chargeCeiling_isAnalyticOn_levelZeroScaledCorrection`: the holomorphy clause of
  `E_0^* ∈ K_1^{x,ℂ}` (l.12526–12528, l.12579) on the level-`1` connection domain, below one
  charge ceiling, no scalar hypothesis left.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5), l.11236–11268,
  l.11822–11824, l.12526–12579; MBM1 l.6225–6252; prop:ordered-constants l.20853–20932.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge CubicalCell AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer

section LevelZeroChargeCeilingForm

open SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix Filter Topology

/-- **Every large power of `L` has a large `54`-th root** (the parameter radius
`M^{α₀} - 1 ≥ e^{κ̂}` of eq:constants-M, QED3.tex 31a47c5 l.20914, at any right-hand side): for
`L > 1` and every `c`, `c ≤ M^{1/54} - 1` for every sufficiently large power `M` of `L`. -/
theorem eventually_le_rpow_sub_one_map_pow (c : ℝ) {L : ℕ} (hL : 1 < L) :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, c ≤ (M : ℝ) ^ (1 / 54 : ℝ) - 1 := by
  have hLt : Tendsto (fun j : ℕ ↦ ((L ^ j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hL)
  refine Filter.eventually_map.2 ?_
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 54)).comp
    hLt).eventually_ge_atTop (c + 1)] with j hj
  have hj' : c + 1 ≤ ((L ^ j : ℕ) : ℝ) ^ (1 / 54 : ℝ) := hj
  change c ≤ ((L ^ j : ℕ) : ℝ) ^ (1 / 54 : ℝ) - 1
  linarith

/-- **eq:rgnl-F-bound, the holomorphy of `E_0^#` and the norm of `E_0^*` at `k = 0` below one
charge ceiling, with no scalar hypothesis** (QED3.tex 31a47c5: prop:rgnl-finite-bounds
l.11822–11824 at the data of prop:rgnl-finite-locality l.11580–11590; the holomorphy of `E_k^#`,
l.12579, and prop:rgnl-scaled-correction l.12526–12530, at `k = 0`). The quantifiers in the
order of prop:ordered-constants (l.20853–20918) and §RGNL (l.11236–11268):
* fixed data: `0 < ρ ≤ 1` and weights `w > 0` with `w₃ = 6` (l.20854, "the standard chamber
  weights"); a rate `κ ≥ 7κ₀ + 7` (l.20880); an odd `L ≥ 5` with `L(κ - 6κ₀ - 4) - 1 ≥ κ`
  (l.20883–20886, the third line of eq:constants-L; eq:rg-contraction-polymer-parameters
  l.10016–10018); the block data `b_L > 0`, `0 ≤ θ < 1` and the basis `b`;
* every sufficiently large power `M = s_c` of `L` (eq:constants-M, l.20913–20918);
* every `0 < ε ≤ 1/200` and cutoff exponent `p` (l.20929–20932, l.6236–6238);
* ONE ceiling `ē > 0` (l.11247–11268, l.6250–6252), and for every `0 < e ≤ ē`: the box radius
  `p_{0,0} = (-log e)^p` (l.6238) is positive, and for all data the three clauses hold — (a)
  `‖F(z, Y)‖_{(h_0/4; w_W)} ≤ 36 c_X² K₀² e^{1/4-5ε} e^{-(κ-2κ₀-2) d_M(Y)}` at every
  `ζ ∈ R̃_0^- × 𝔛_0` (`K = L K'`, `R = L M`) and box point `z ∈ [-p_{0,0}, p_{0,0}]`; (b)
  `E_0^#` holomorphic on `R̃_0^- × 𝔛_0`; (c) `‖E_0^*‖_1^x ≤ e^{1/4-6ε}` on the level-`1`
  connection domain.
Inside the proof the constants are chosen in the source's order after `L`: the fermion and
photon constants `G₀, C_V, C_C, C_P, γ_P` (`exists_photonConstants_levelZeroFiniteBounds`;
`G₀, C_V, C_C` are the carrier's existential constants, not yet the printed `a'`, Divergences
DEF-CHAMBER-HK-PHASE, so the ceiling depends on them), `γ_w = γ_P/2`, `c_γ ≥ 8G₀` bounding the
row sums, `M`, the printed `C_w = topConst C^F (116 C_P M^{402α₀}) γ_w M` (at `C^F = 0`; every
`C^F` gives a ceiling), `ε, p`, then `ē` (`exists_chargeCeiling_levelZeroFiniteBounds_conditions`
and `eventually_levelZeroScaled_smallCharge` at `κ`). These constants do not occur in (a)–(c),
so they are not quantified in the statement. The remaining hypotheses are data: `Γ` hermitian
with `Γ² = 1` anticommuting with the `γ_μ`, `K' ≥ 1` (`K' ≥ 13` in (c): the seam does not wrap),
`m, α ≥ 0`, `|m'| ≤ 8e^{3/4-8ε}` (the level-zero ball `Ball_0^x(8)` of eq:rg-windows,
l.8681–8689), the polymers, the weights `h_0/4` with their positivity instances, the labels
`lblk`, the domain `dom'`; all are witnessed together by `levelZeroChargeCeiling_data`. -/
theorem exists_chargeCeiling_levelZeroFiniteBounds (w : Fin 4 → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hw0 : ∀ i, 0 < w i) (hw6 : w (Fin.last 3) = 6) {κ : ℝ}
    (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L)
    (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {bL : ℝ} (hbL : 0 < bL) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε p : ℝ), 0 < ε → ε ≤ 1 / 200 →
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē → 0 < (-Real.log e) ^ p ∧
      (∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (K' : ℕ) [NeZero K'] (m : ℝ), 0 ≤ m → ∀ α : ℝ, 0 ≤ α →
        ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))),
        (∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ ζ ∈ splitGaugeDomain (L ^ 0) (L * (M * K')) M ((L : ℝ) * M) θ
            ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
            ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
            (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
            differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
        ∀ Y : Finset (Fin 3 → ZMod (L * K')), ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (Y : Set (Fin 3 → ZMod (L * K')))).Connected →
        ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
          Set.Icc (-(-Real.log e) ^ p) ((-Real.log e) ^ p)),
          weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M *
                K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
            (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48)
              (fun j ↦ activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1)
              (ofLex g))
            (levelZeroFiniteActivity chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
              (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
              (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
              L m' (weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 b fun c ↦ (z c : ℝ))
              𝒳 ζ Y) ≤
            36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
              Real.exp (-(κ - 2 * decay₀ - 2) * size (L * K') Y)) ∧
      (∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (K' : ℕ) [NeZero K'] (m : ℝ), 0 ≤ m → ∀ α : ℝ, 0 ≤ α →
        ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))),
        (∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ {Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}, (∀ Y, Y ∈ Λ ↔
          ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
            (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
        IsAnalyticOn (splitGaugeDomain (L ^ 0) (L * (M * K')) M ((L : ℝ) * M) θ
            ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
            ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
            (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
            differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) fun X ζ ↦
          levelZeroFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α m'
            𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ X ζ) ∧
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (K' : ℕ) [NeZero K'] (m : ℝ), 0 ≤ m → 13 ≤ K' → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m' : ℂ), ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))),
        (∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ {Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}, (∀ Y, Y ∈ Λ ↔
          ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
            (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
          Fin 3 → ZMod (L * K')),
        (∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ) →
        ∀ {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))},
        dom' = connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)) →
        activityNorm (fun j : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1) κ (size K') dom'
          (levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ
            m' 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳') ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
  have hd₀ : 0 ≤ decay₀ := decay₀_nonneg
  have hκa : decay₀ ≤ κ - decay₀ - 1 := by linarith
  obtain ⟨κ₉, -, -, Hcond⟩ := exists_chargeCeiling_levelZeroFiniteBounds_conditions
  obtain ⟨G₀, hG₀, CV, hCV, CC, hCC, CP, γP, -, hγP, -, Ha, Hb, Hc⟩ :=
    exists_photonConstants_levelZeroFiniteBounds w ρ hρ hw0 L hL hbL hθ0 hθ1 b
  obtain ⟨cγ, hcγ1, -, hrows, hev⟩ := (Hcond L hL hL5).2 κb G₀ CV CC CP γP hG₀ hCV hCC hγP
    (γP / 2) (half_pos hγP) le_rfl
  filter_upwards [hev, eventually_le_rpow_sub_one_map_pow
    (Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst))) (by omega : 1 < L)]
    with M hM hMκ
  intro _ ε p hε hε'
  obtain ⟨hdvd, hodd, h4L, hL2, h3ML, hRM, hr1, hrsc, hlog, -, hCw⟩ := hM
  obtain ⟨-, hr8, hCwcγ, hCwP, hall⟩ := hCw 0 _ rfl
  obtain ⟨ē₁, hē₁, he₁⟩ := hall ε p hε hε'
  obtain ⟨ē₂, hē₂, he₂⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    (eventually_levelZeroScaled_smallCharge κ L hε hε')
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun e he he' ↦ ?_⟩
  obtain ⟨he1, hcL, hqθ, hsmall, h96, h88, h112, -, -, hp0, hp, hph⟩ :=
    he₁ e he (he'.trans (min_le_left _ _))
  obtain ⟨hcS, hcSL⟩ := he₂ e he (he'.trans (min_le_right _ _))
  have hM' : L ^ 0 * M = M := by rw [pow_zero, one_mul]
  have hdvd0 : L ∣ L ^ 0 * M := by rw [hM']; exact hdvd
  have hodd0 : Odd (L ^ 0 * M / L) := by rw [hM']; exact hodd
  have h4L0 : 4 * L < L ^ 0 * M := by rw [hM']; exact h4L
  have hL20 : L ^ 2 ≤ L ^ 0 * M := by rw [hM']; exact hL2
  have hN3 : ∀ K' : ℕ, 0 < K' → 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')) := fun K' hK' ↦ by
    rw [hM', pow_zero, one_mul]
    exact h3ML.trans (Nat.mul_le_mul_left L (Nat.le_mul_of_pos_right M hK'))
  have hrsc0 : (2 : ℝ) ^ 5 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * CC * G₀ ≤ ((L ^ 0 * M : ℕ) : ℝ) := by
    rw [hM']; exact hrsc
  have hR0 : 3 * ((L ^ 0 * M : ℕ) : ℝ) / 2 + 3 * L + 2 ≤ L * M := by rw [hM']; exact hRM
  have hqθ0 : e * (3 * ((L ^ 0 * M : ℕ) : ℝ) * (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) +
      e ^ (-3 / 4 + 4 * ε) / 4)) ≤ 1 := by rw [hM']; exact hqθ
  have h960 : 96 * ((L ^ 0 * M : ℕ) : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) ≤ 1 := by rw [hM']; exact h96
  have h880 : 88 * ((L ^ 0 * M : ℕ) : ℝ) ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 := by
    rw [hM']; exact h88
  refine ⟨hp0, ?_, ?_, ?_⟩
  · intro Γ hΓ hΓΓ hanti K' _ m hm α hα m' hm' _ _ 𝒳 h𝒳 ζ hζ Y hY z
    exact Ha Γ hΓ hΓΓ hanti M K' m hm (L ^ 0 * M) (L * K') (by ring) rfl hdvd0 hodd0
      (hN3 K' (NeZero.pos K')) h4L0 hL5 hL20 hw6 hρ1 _ hr1 hrsc0 e ε ((L : ℝ) * M)
      (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4) κ _ cγ
      he he1.le hε.le hε' hR0 le_rfl le_rfl hqθ0 hsmall h960 h880 hcγ1 hr8 hCwcγ h112 hκa hMκ α
      hα m' hm' 𝒳 h𝒳 ((-Real.log e) ^ p) (γP / 2) hp0.le hp (half_pos hγP) le_rfl
      (hrows (M * K')).1 (hrows (M * K')).2 hlog hCwP hph ζ hζ Y hY z
  · intro Γ hΓ hΓΓ hanti K' _ m hm α hα m' hm' _ _ 𝒳 h𝒳 _ wl _ _ hwl 𝒴 h𝒴 Λ hΛ
    exact Hb Γ hΓ hΓΓ hanti M K' m hm (L ^ 0 * M) (L * K') (by ring) rfl hdvd0 hodd0
      (hN3 K' (NeZero.pos K')) h4L0 hL5 hL20 hw6 hρ1 _ hr1 hrsc0 e ε ((L : ℝ) * M)
      (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4) κ _ cγ
      he he1.le hε.le hε' hR0 le_rfl le_rfl hqθ0 hsmall h960 h880 hcγ1 hr8 hCwcγ h112 hκ hcS hMκ
      α hα m' hm' 𝒳 h𝒳 ((-Real.log e) ^ p) wl hwl (γP / 2) hp (half_pos hγP) le_rfl
      (hrows (M * K')).1 (hrows (M * K')).2 hlog hCwP hph h𝒴 hΛ
  · intro Γ hΓ hΓΓ hanti K' _ m hm hK' α hα αχ m' hm' _ _ _ 𝒳 h𝒳 _ wl _ _ hwl 𝒴 h𝒴 Λ hΛ 𝒳'
      h𝒳' lblk hlblk dom' hdom'
    exact Hc Γ hΓ hΓΓ hanti M K' m hm hdvd0 hodd0 (hN3 K' (NeZero.pos K')) h4L0 hL5 hL20 hK' hw6
      hρ1 _ hr1 hrsc0 e ε (e ^ (-3 / 4 + ε))
      (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4) κ _ cγ he he1.le hε.le hε'
      hcL le_rfl le_rfl hqθ0 hsmall h960 h880 hcγ1 hr8 hCwcγ h112 hκ hMκ hcS hLκ hcSL α hα αχ m'
      hm' 𝒳 h𝒳 ((-Real.log e) ^ p) wl hwl (γP / 2) hp (half_pos hγP) le_rfl
      (hrows (M * K')).1 (hrows (M * K')).2 hlog hCwP hph h𝒴 hΛ h𝒳' lblk hlblk hdom'

/-- **The activity-leg weights are positive** at positive `h_{k,1}`, `h_{k,2}` (home:
`ActivityLegs`, after `activityLegWeight_nonneg`). -/
theorem Extraction.activityLegWeight_pos {N sc : ℕ} {s : Type*} {h₁ h₂ : ℝ} (h₁0 : 0 < h₁)
    (h₂0 : 0 < h₂) (ξ : ActivityLeg N sc s) : 0 < activityLegWeight h₁ h₂ ξ := by
  rcases ξ with ξ | ξ
  · exact h₁0
  · exact h₂0

/-- **The data hypotheses of `exists_chargeCeiling_levelZeroFiniteBounds` hold together** (its
nontrivial witness): for every `L ≥ 5` (odd in the theorem), every `M` and box index type, every
charge `0 < e < 1` (in particular every `0 < e ≤ min(ē, 1/2)`), `ε > 0`, cutoff exponent `p` and
Hölder exponent `θ`, at `K' = 13`, `m = α = 0`, `m' = 0`, `α_χ = 0`: the rate `κ = 9κ₀ + 7` has
`κ ≥ 7κ₀ + 7` and `L(κ - 6κ₀ - 4) - 1 ≥ κ`; `Γ = γ₅` is hermitian, squares to one and
anticommutes with the `γ_μ`; the mass `0` lies in `Ball_0^x(8)`; the three leg types carry linear
orders; `𝒳 = 𝒴 = 𝒳' = {{0}}` consist of nonempty wall-connected polymers and `Y = {0}` is
wall-connected; the connected polymers form a finset `Λ`; the box radius `(-log e)^p` is
positive and the box is inhabited; the weights `h_0/4` and `(√48, h_0/4)` are positive; the
labels `lblk` exist (`exists_lblk`); and `R̃_0^- × 𝔛_0` contains the NONZERO pair `(0, C)`,
`C ≡ e^{-1+3ε}/4`, while the level-`1` domain contains `0`. -/
theorem levelZeroChargeCeiling_data (L M : ℕ) [NeZero L] [NeZero M] (hL5 : 5 ≤ L)
    (κb : Type*) {e ε θ : ℝ} (p : ℝ) (he : 0 < e) (he1 : e < 1) (hε : 0 < ε) :
    (7 * decay₀ + 7 ≤ 9 * decay₀ + 7 ∧
      9 * decay₀ + 7 ≤ L * ((9 * decay₀ + 7) - 6 * decay₀ - 4) - 1) ∧
    (chamberGammaFive.IsHermitian ∧ chamberGammaFive * chamberGammaFive = 1 ∧
      ∀ μ, chamberGammaFive * chamberGamma μ * chamberGammaFive = -chamberGamma μ) ∧
    ‖(0 : ℂ)‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) ∧
    Nonempty (LinearOrder (ActivityLeg (L ^ 0 * (L * (M * 13))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))) ∧
    Nonempty (LinearOrder (ActivityLeg (L * L ^ 0 * (M * 13)) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))) ∧
    Nonempty (LinearOrder (ChamberSite (L ^ 0 * (L * (M * 13))) × (Fin 2 ⊕ Fin 2))) ∧
    (∀ X ∈ ({{0}} : Finset (Finset (Fin 3 → ZMod (L * 13)))), X.Nonempty ∧
      ((cubeWallGraph (Fin 3) (ZMod (L * 13))).induce (X : Set (Fin 3 → ZMod (L * 13)))).Connected)
      ∧
    ((cubeWallGraph (Fin 3) (ZMod (L * 13))).induce
      (({0} : Finset (Fin 3 → ZMod (L * 13))) : Set (Fin 3 → ZMod (L * 13)))).Connected ∧
    (∃ Λ : Finset (Finset (Fin 3 → ZMod (L * 13))), ∀ Y, Y ∈ Λ ↔
      ((cubeWallGraph (Fin 3) (ZMod (L * 13))).induce (Y : Set (Fin 3 → ZMod (L * 13)))).Connected)
      ∧
    0 < (-Real.log e) ^ p ∧
    Nonempty (∀ _ : (Fin 3 → ZMod (M * 13)) × κb ⊕ NoncentralFace (Fin 3) L (M * 13),
      Set.Icc (-(-Real.log e) ^ p) ((-Real.log e) ^ p)) ∧
    (∀ j : ActivityLeg (L ^ 0 * (L * (M * 13))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1) ∧
    (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
      (fun j : ActivityLeg (L ^ 0 * (L * (M * 13))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1)
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * 13))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) ∧
    (∃ lblk : (Fin 3 → ZMod (M * 13)) × κb ⊕ NoncentralFace (Fin 3) L (M * 13) →
        Fin 3 → ZMod (L * 13),
      ∀ Υ, ∃ x ∈ sliceBasisSites L (M * 13) Υ, cubeIndex M (L * 13) x = lblk Υ) ∧
    (∃ ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * 13)))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * 13)))) (Fin 3) → ℂ),
      ζ ∈ splitGaugeDomain (L ^ 0) (L * (M * 13)) M ((L : ℝ) * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ∧ ζ ≠ 0) ∧
    (0 : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * 13))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * 13))) (Fin 3) → ℂ)) ∈
      connectionDomain (ι := Fin 3) (L * L ^ 0) (M * 13) M ((L : ℝ) * M) θ
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)) := by
  classical
  have hd₀ : 0 ≤ decay₀ := decay₀_nonneg
  have hL5' : (5 : ℝ) ≤ L := by exact_mod_cast hL5
  have hlog : 0 < -Real.log e := neg_pos.2 (Real.log_neg he he1)
  have hp0 : 0 < (-Real.log e) ^ p := Real.rpow_pos_of_pos hlog p
  have hw₁ : 0 < e ^ (-1 / 4 : ℝ) / 4 := by have := Real.rpow_pos_of_pos he (-1 / 4 : ℝ); positivity
  have hw₂ : 0 < e ^ (-1 / 4 + ε) / 4 := by have := Real.rpow_pos_of_pos he (-1 / 4 + ε); positivity
  have hconn : ∀ x : Fin 3 → ZMod (L * 13), ((cubeWallGraph (Fin 3) (ZMod (L * 13))).induce
      (({x} : Finset (Fin 3 → ZMod (L * 13))) : Set (Fin 3 → ZMod (L * 13)))).Connected :=
    fun x ↦ by rw [Finset.coe_singleton, SimpleGraph.induce_singleton_eq_top]; exact connected_top
  have heε : e ^ ε < 1 := Real.rpow_lt_one he.le he1 hε
  have ht : ∀ i : ℕ, 0 < (1 - e ^ ε) * connectionThreshold e ε i := fun i ↦
    mul_pos (by linarith) (connectionThreshold_pos he i)
  have heε0 := Real.rpow_pos_of_pos he ε
  have htu : ∀ i : ℕ, (1 - e ^ ε) * connectionThreshold e ε i ≤ connectionThreshold e ε i :=
    fun i ↦ mul_le_of_le_one_left (connectionThreshold_pos he i).le (by linarith)
  have hc3 : 0 < e ^ (-1 + 3 * ε) := Real.rpow_pos_of_pos he _
  have hc32 : e ^ (-1 + 3 * ε) ≤ e ^ (-1 + 2 * ε) :=
    Real.rpow_le_rpow_of_exponent_ge he he1.le (by linarith)
  have hLe : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast NeZero.pos L) _) he
  have hκL : 9 * decay₀ + 7 ≤ L * ((9 * decay₀ + 7) - 6 * decay₀ - 4) - 1 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ L - 5) (by linarith : (0 : ℝ) ≤ 3 * decay₀ + 3)]
  refine ⟨⟨by linarith, hκL⟩, ⟨isHermitian_chamberGammaFive,
      chamberGammaFive_mul_self, fun μ ↦ by
        rw [chamberGammaFive_mul_chamberGamma, Matrix.neg_mul, Matrix.mul_assoc,
          chamberGammaFive_mul_self, Matrix.mul_one]⟩,
    by rw [norm_zero]; positivity, (exists_wellFoundedLT _).nonempty,
    (exists_wellFoundedLT _).nonempty, (exists_wellFoundedLT _).nonempty,
    fun X hX ↦ ?_, hconn 0, ⟨univ.filter fun Y ↦ ((cubeWallGraph (Fin 3) (ZMod (L * 13))).induce
      (Y : Set (Fin 3 → ZMod (L * 13)))).Connected, fun Y ↦ by simp⟩, hp0,
    ⟨fun _ ↦ ⟨0, neg_nonpos.2 hp0.le, hp0.le⟩⟩,
    fun j ↦ activityLegWeight_pos hw₁ hw₂ _, fun g ↦ ?_,
    exists_lblk (L := L) (N := M * 13) (K := L * 13) (M := M) (κb := κb), ?_,
    zero_mem_connectionDomain _ _ (connectionThreshold_pos hLe 1) (connectionThreshold_pos hLe 2)
      (connectionThreshold_pos hLe 3) (Real.rpow_pos_of_pos hLe _)
      (Real.rpow_pos_of_pos hLe _)⟩
  · rw [Finset.mem_singleton] at hX
    subst hX
    exact ⟨Finset.singleton_nonempty _, hconn 0⟩
  · match ofLex g with
    | Sum.inl _ => exact Real.sqrt_pos.2 (by norm_num)
    | Sum.inr j => exact activityLegWeight_pos hw₁ hw₂ _
  · set c : ℝ := e ^ (-1 + 3 * ε) / 4 with hcdef
    have hc0 : 0 ≤ c := by positivity
    refine ⟨(0, fun _ ↦ (c : ℂ)), ⟨?_, ?_⟩, fun h ↦ ?_⟩
    · have h0 := (zero_mem_connectionDomain (ι := Fin 3) (L ^ 0) (L * (M * 13)) (M := M)
        (R := (L : ℝ) * M) (θ := θ) (ht 1) (ht 2) (ht 3) hc3 hc3).1
      exact splitGaugeDomain_mono le_rfl le_rfl le_rfl (htu 1) (htu 2) (htu 3) h0
    · have hb := isDifferenceBounded_of_norm_le (n := L ^ 0) (c := c)
        (C := fun _ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * 13)))) (Fin 3) ↦ (c : ℂ))
        fun _ ↦ by rw [Complex.norm_real, Real.norm_of_nonneg hc0]
      refine mem_differenceDomain_of_lt hb ?_ ?_
      · simp only [pow_zero, Nat.cast_one, one_mul]; linarith
      · simp only [pow_zero, Nat.cast_one, one_mul]; linarith
    · have h1 := congrFun (congrArg Prod.snd h)
        (⟨0, 0⟩ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * 13)))) (Fin 3))
      simp only [Prod.snd_zero, Pi.zero_apply, Complex.ofReal_eq_zero] at h1
      linarith

end LevelZeroChargeCeilingForm

section LevelZeroMassLine

variable {B ι ι₂ T E : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype ι₂]
  [DecidableEq ι₂] [Fintype T] [AddCommGroup E] [Module ℂ E]

/-- **The localized fluctuation activity along a line of local terms** (the affine dependence in
the last sentence of prop:rgnl-finite-bounds, QED3.tex 31a47c5 l.11826–11827, on the local terms
alone; home: `FiniteActivity`, after `finiteActivity_add`): at fixed first families,
`F[lineMap I₁ I₂ t] = lineMap F[I₁] F[I₂] t` (`finiteActivity_add`, `finiteActivity_smul`). -/
theorem finiteActivity_lineMap_local (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (sub : Finset B → E →ₗ[ℂ] E)
    (G : T → Finset B → (ι → ℂ) → E) (𝒴 : Finset (Finset B)) (P₀₂ : Finset B → Finset ι₂)
    (Y'₂ : Finset B → Finset ι₂ → Finset B) (shift : (ι₂ → ℂ) → E →ₗ[ℂ] E)
    (I₁ I₂ : Finset B → E) (Y : Finset B) (t : ℂ) :
    finiteActivity 𝒳 P₀ Y' sub G 𝒴 P₀₂ Y'₂ shift (AffineMap.lineMap I₁ I₂ t) Y =
      AffineMap.lineMap (finiteActivity 𝒳 P₀ Y' sub G 𝒴 P₀₂ Y'₂ shift I₁ Y)
        (finiteActivity 𝒳 P₀ Y' sub G 𝒴 P₀₂ Y'₂ shift I₂ Y) t := by
  have hG : G = (1 - t) • G + t • G := by rw [← add_smul, sub_add_cancel, one_smul]
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  conv_lhs => rw [hG]
  rw [finiteActivity_add, finiteActivity_smul, finiteActivity_smul]

end LevelZeroMassLine

section LevelZeroMassActivity

variable {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
  {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ) (L : ℕ)

/-- **The level-zero finite activity along a line of masses** (the last sentence of
prop:rgnl-finite-bounds, QED3.tex 31a47c5 l.11826–11827, at `k = 0`, where the data are the mass
`m'` alone; used at l.12598, "Since `F` is affine in the data"):
`F[lineMap m₁ m₂ t] = lineMap F[m₁] F[m₂] t` — the mass enters only through the local terms
`-[X = □] m' ⟨ψ̄, ψ⟩_□` (`finiteActivity_lineMap_local`). -/
theorem levelZeroFiniteActivity_lineMap [LinearOrder (ActivityLeg N sc s)] (m₁ m₂ : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) (t : ℂ) :
    levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L (AffineMap.lineMap m₁ m₂ t) Zf
        𝒳 ζ Y =
      AffineMap.lineMap (levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L m₁ Zf 𝒳 ζ Y)
        (levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L m₂ Zf 𝒳 ζ Y) t := by
  unfold levelZeroFiniteActivity
  rw [← finiteActivity_lineMap_local]
  congr 1
  funext X
  simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hX : X.card = 1
  · simp only [localInteraction, ite_eq_left hX, Pi.zero_apply, zero_sub, map_neg, map_smul]
    module
  · simp only [localInteraction, ite_eq_right hX, Pi.zero_apply, sub_zero, map_zero, smul_zero,
      add_zero]

end LevelZeroMassActivity

section LevelZeroMassLipschitz

open SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix ExteriorAlgebra.WeightedEven

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The reblocked `E_0^#` is Lipschitz in the mass along a line** (reduction of
eq:rgnl-coupling-Lipschitz at `k = 0`, QED3.tex 31a47c5 l.12531–12541, to eq:rgnl-F-bound along
the complex line of masses; the `k = 0` form of
`activityNorm_sub_reblockFamily_chamberFluctuationLogarithm_le_of_domains`, through
`activityNorm_sub_reblockFamily_fluctuationActivity_le`; REDUCTION to `hFb`): if at every
`ζ ∈ dom'` and every point `t` of the disc `‖t‖ δ < 3` the local terms
`F(z, Y; ζ_L)` at the mass `lineMap m₁ m₂ t` obey
`36 c_X² K₀² e^{1/4-5ε} e^{-(κ-2κ₀-2) d_M(Y)}` (`hFb`), `0 ≤ δ < 3`, under the conditions of
`activityNorm_reblockFamily_levelZeroFluctuationLogarithm_le`, then the reblockings of `E_0^#` at
the masses `m₂`, `m₁` differ by at most `e^{1/4-6ε} (2δ/3)` on `dom'`. The level-zero `F` is
affine in the mass (`levelZeroFiniteActivity_lineMap`), so along the line the lifted local terms
are the affine combinations of the lifts at the ends (`WeightedEven.liftContinuous_lineMap`). -/
theorem activityNorm_sub_reblockFamily_levelZeroFluctuationLogarithm_le {sc Kc : ℕ} [NeZero Kc]
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*} [DecidableEq B]
    (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
    (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ)) (q α : ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m₁ m₂ : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Kc)))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    {𝒴 : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {Λ : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {𝒳' : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (h𝒳' : ∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (X : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {D' : Type*} [NormedAddCommGroup D'] [NormedSpace ℂ D']
    (scale : D' → (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) {dom' : Set D'}
    (hsK : sc * (L * Kc) = L ^ 0 * (L * (M * K'))) (hsc : 0 < sc) (hL : Odd L)
    (hMK : M * (L * Kc) = L * (M * K'))
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * Kc))
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * Kc) x = lblk Υ)
    {κ e ε δ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 < e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ : δ < 3)
    (hFb : ∀ ζ ∈ dom', ∀ t : ℂ, ‖t‖ * δ < 3 → ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ
          Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ
            Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L (AffineMap.lineMap m₁ m₂ t)
          (weakenedBasisFluctuation (L ^ 0) L M (L * Kc) M K' 0 b fun c ↦ (z c : ℝ)) 𝒳
          (scale ζ) Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * Kc) Y))
    {J : Type*} [Fintype J] [LinearOrder J]
    (f : (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (J → ℂ))
    {w' : J → ℝ} (hw' : 0 ≤ w')
    (hf : ∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w' (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ
      (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2) g))) ≤ wl g)
    (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1)
    (hcSL : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * L ^ 3 * e ^ ε ≤ 1) :
    activityNorm w' κ (size Kc) dom'
      (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f scale (fun X ζ ↦
          levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m₂ 𝒳 b p₀ wl 𝒴 Λ X ζ) -
        reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f scale (fun X ζ ↦
          levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m₁ 𝒳 b p₀ wl 𝒴 Λ X ζ)) ≤
      ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (2 * δ / 3)) := by
  have hν : ∀ t : ChamberSite (L ^ 0 * (L * (M * K'))) × s,
      ‖((((fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero :
        ChamberSite (L ^ 0 * (L * (M * K'))) × s → ℂˣ) t)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.sqrt 48 ^ 2 := fun t ↦ by
    rw [Real.sq_sqrt (by norm_num)]
    simp
  have hc0 : 0 ≤ count₀ := by rw [count₀]; positivity
  have hH : ∀ Y, 0 ≤ 36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
      Real.exp (-(κ - 2 * decay₀ - 2) * size (L * Kc) Y) := fun Y ↦ by
    have := Real.rpow_nonneg he.le (1 / 4 - 5 * ε)
    positivity
  exact activityNorm_sub_reblockFamily_fluctuationActivity_le wl (Real.sqrt 48)
    (fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
    (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.boxGaussian p₀) scale (Real.sqrt_nonneg _) hν
    (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) × s ↦ cubeIndex sc (L * Kc) v.1.1) lblk
    (sup := (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod (L * Kc))))
    (V₁ := fun ζ Y ↦ liftContinuous _ _ fun z ↦
      levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m₁
        (weakenedBasisFluctuation (L ^ 0) L M (L * Kc) M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y)
    (V₂ := fun ζ Y ↦ liftContinuous _ _ fun z ↦
      levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m₂
        (weakenedBasisFluctuation (L ^ 0) L M (L * Kc) M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y)
    (fun t ↦ h𝒴 t.1 t.2) Subtype.val_injective
    (fun ζ _ t ↦ liftContinuous_mem_fieldLocal _ wl (Real.sqrt 48) _ lblk t.1
      (fun _ ↦ levelZeroFiniteActivity_mem_localSubalgebra γ w ρ p β ℓ m Γ bL τ q α L hsK hsc m₁
        _ 𝒳 _ t.1)
      (dependsOn_levelZeroFiniteActivity_box (sc := sc) γ w ρ p β ℓ m Γ bL τ q α m₁ 𝒳 hL hMK b p₀
        lblk hlblk (scale ζ) t.1))
    (fun ζ _ t ↦ liftContinuous_mem_fieldLocal _ wl (Real.sqrt 48) _ lblk t.1
      (fun _ ↦ levelZeroFiniteActivity_mem_localSubalgebra γ w ρ p β ℓ m Γ bL τ q α L hsK hsc m₂
        _ 𝒳 _ t.1)
      (dependsOn_levelZeroFiniteActivity_box (sc := sc) γ w ρ p β ℓ m Γ bL τ q α m₂ 𝒳 hL hMK b p₀
        lblk hlblk (scale ζ) t.1)) hκ he hcS hδ0 hδ (fun ζ hζ z hz t ↦ by
      have hl := WeightedEven.liftContinuous_lineMap
        ⟨_, val_liftContinuous_levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α m₁ 𝒳 b p₀ wl
          (scale ζ) t.1⟩
        ⟨_, val_liftContinuous_levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α m₂ 𝒳 b p₀ wl
          (scale ζ) t.1⟩ z
      refine (congrArg norm hl.symm).le.trans (norm_liftContinuous_le (hH t.1) fun x ↦ ?_)
      exact (congrArg (weightedCoeffNorm _ _) (levelZeroFiniteActivity_lineMap γ w ρ p β ℓ m Γ
        bL τ q α L m₁ m₂ (weakenedBasisFluctuation (L ^ 0) L M (L * Kc) M K' 0 b fun c ↦
          (x c : ℝ)) 𝒳 (scale ζ) t.1 z)).symm.le.trans (hFb ζ hζ z hz t.1 t.2 x))
    hΛ h𝒳' f hw' hf hLκ hcSL

/-- **Reduction of eq:rgnl-coupling-Lipschitz at `k = 0` to eq:rgnl-F-bound along the line of
masses** (QED3.tex 31a47c5 l.12531–12541 at `k = 0`, "the second quotient is absent"; the
`k = 0` form of `activityNorm_sub_reblockFamily_chamberFluctuationLogarithm_le_of_domains`;
REDUCTION to `hFb`, discharged below one charge ceiling in
`exists_chargeCeiling_levelZeroScaledCorrection_lipschitz`): under the conditions of
`activityNorm_levelZeroScaledCorrection_le`, if at every `ζ ∈ dom'` and every `t` of the disc
`‖t‖ δ < 3` (`0 ≤ δ < 3`) the level-zero local terms at the mass `lineMap m₁ m₂ t` and the scaled
pair `(𝒜_L + A_χ, 𝒞_L)` obey `36 c_X² K₀² e^{1/4-5ε} e^{-(κ-2κ₀-2) d_M(Y)}` (`hFb`), then
`‖E_0^*(m₂) - E_0^*(m₁)‖_1^x ≤ e^{1/4-6ε} (2δ/3)` on `dom'` at the printed level-`1` weights. -/
theorem activityNorm_sub_levelZeroScaledCorrection_le
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ)
    [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m₁ m₂ : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (Y : Set (Fin 3 → ZMod (L * K')))).Connected)
    {Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (Y : Set (Fin 3 → ZMod (L * K')))).Connected)
    {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳' : ∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hL : Odd L) (hL4 : 4 ≤ L)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * K'))
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ)
    {κ e ε δ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 < e) (hα : 0 ≤ α) (hε : ε ≤ 1 / 4)
    (hwl : ∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1)
    (hcSL : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * L ^ 3 * e ^ ε ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ : δ < 3)
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))}
    (hFb : ∀ ζ ∈ dom', ∀ t : ℂ, ‖t‖ * δ < 3 → ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
            (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L (AffineMap.lineMap m₁ m₂ t)
          (weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 b fun c ↦ (z c : ℝ)) 𝒳
          ((connectionScale L (L ^ 0) (M * K') ζ).1 +
            (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), (connectionScale L (L ^ 0) (M * K') ζ).2)
          Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * K') Y)) :
    activityNorm (fun j : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1) κ (size K') dom'
      (levelZeroScaledCorrection γ w ρ p β ℓ m Γ bL τ q α αχ m₂ 𝒳 b p₀ wl 𝒴 Λ 𝒳' -
        levelZeroScaledCorrection γ w ρ p β ℓ m Γ bL τ q α αχ m₁ 𝒳 b p₀ wl 𝒴 Λ 𝒳') ≤
      ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (2 * δ / 3)) := by
  have hLe : 0 ≤ (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _) he.le
  have hw' : 0 ≤ fun j : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
      Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1 :=
    fun j ↦ activityLegWeight_nonneg (Real.rpow_nonneg hLe _) (Real.rpow_nonneg hLe _) _
  have hf := fun g ↦ (weightedCoeffNorm_ι_chamberLegScaling_le (s := Fin 2 ⊕ Fin 2)
    (L := (L : ℝ)) (e := e) (α := α) (ε := ε)
    (show L ^ 0 * (L * (M * K')) = L * L ^ 0 * (M * K') by ring)
    (show L ^ 0 * M ≤ L * L ^ 0 * M by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L))
    (by exact_mod_cast hL4) he hα hε g).trans_eq (hwl g).symm
  have hsc : 0 < L ^ 0 * M := by rw [pow_zero, one_mul]; exact NeZero.pos M
  have hB := activityNorm_sub_reblockFamily_levelZeroFluctuationLogarithm_le (sc := L ^ 0 * M)
    (Kc := K') γ w ρ p β ℓ m Γ bL τ q α m₁ m₂ 𝒳 b p₀ wl h𝒴 hΛ h𝒳'
    (fun ζ ↦ ((connectionScale L (L ^ 0) (M * K') ζ).1 +
      (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), (connectionScale L (L ^ 0) (M * K') ζ).2))
    (by ring) hsc hL (by ring) lblk hlblk hκ he hcS hδ0 hδ hFb _ hw' hf hLκ hcSL
  unfold levelZeroScaledCorrection
  unfold reblockFamily at hB ⊢
  beta_reduce at hB ⊢
  exact hB

end LevelZeroMassLipschitz

section LevelZeroChargeCeilingLipschitz

open SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix Filter Topology

/-- **eq:rgnl-coupling-Lipschitz at `k = 0` below one charge ceiling** (QED3.tex 31a47c5
prop:rgnl-scaled-correction l.12531–12541 at `k = 0`, where "the second quotient is absent", on
`Ball_0^x(1) = {(m, 0) : |m| ≤ w_0^m}`, `w_0^m = e^{3/4-8ε}`, eq:rg-windows l.8681–8689): with
the quantifiers and fixed data of `exists_chargeCeiling_levelZeroFiniteBounds` (every rate
`κ ≥ 7κ₀ + 7`, every odd `L ≥ 5` with `L(κ - 6κ₀ - 4) - 1 ≥ κ`, every large power `M` of `L`,
every `ε, p`, one ceiling `ē > 0`), for every `0 < e ≤ ē`, all data of the norm clause and two
masses `|m₁|, |m₂| ≤ e^{3/4-8ε}`:
`‖E_0^*(m₁) - E_0^*(m₂)‖_1^x ≤ e^{1/4-6ε} |m₁ - m₂| / e^{3/4-8ε}`, the printed constant (the
proof gives the factor `2/3`: Schwarz's lemma on the disc `|t| δ < 3`, δ = |m₁ - m₂|/w_0^m ≤ 2,
`activityNorm_sub_levelZeroScaledCorrection_le`). Along the disc the masses stay in
`Ball_0^x(4)` (`norm_lineMap_le_of_le`), where the `F`-bound (a) of
`exists_chargeCeiling_levelZeroFiniteBounds` holds at the scaled pairs
(`connectionScale_add_seam_mem_splitGaugeDomain_prod`); the ceiling is the smaller of that of
`exists_chargeCeiling_levelZeroFiniteBounds` and those of `c_S e^{1/4-5ε} ≤ 1`, `c_S L³ e^ε ≤ 1`,
`e^ε ≤ 1 - L^{-7/8+ε/2}`. No scalar hypothesis is left; the data hypotheses are those of the norm
clause (witness `levelZeroChargeCeiling_data`) and `|mᵢ| ≤ e^{3/4-8ε}` (two distinct masses:
`exists_ne_norm_le_levelZeroMassWindow`). -/
theorem exists_chargeCeiling_levelZeroScaledCorrection_lipschitz (w : Fin 4 → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hw0 : ∀ i, 0 < w i) (hw6 : w (Fin.last 3) = 6) {κ : ℝ}
    (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L)
    (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {bL : ℝ} (hbL : 0 < bL) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε p : ℝ), 0 < ε → ε ≤ 1 / 200 →
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (K' : ℕ) [NeZero K'] (m : ℝ), 0 ≤ m → 13 ≤ K' → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m₁ m₂ : ℂ), ‖m₁‖ ≤ e ^ (3 / 4 - 8 * ε) →
        ‖m₂‖ ≤ e ^ (3 / 4 - 8 * ε) →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))),
        (∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ {Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}, (∀ Y, Y ∈ Λ ↔
          ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
            (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
          Fin 3 → ZMod (L * K')),
        (∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ) →
        ∀ {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))},
        dom' = connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)) →
        activityNorm (fun j : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1) κ (size K') dom'
          (levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
              (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
              (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
              αχ m₁ 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳' -
            levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
              (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
              (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
              αχ m₂ 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳') ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε))) := by
  filter_upwards [exists_chargeCeiling_levelZeroFiniteBounds w ρ hρ hρ1 hw0 hw6 hκ L hL hL5 hLκ
    hbL hθ0 hθ1 b] with M hB
  intro _ ε p hε hε'
  obtain ⟨ē, hē, H⟩ := hB ε p hε hε'
  have hLc : 0 < 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < L))
      (by linarith))
  obtain ⟨ē₂, hē₂, H₂⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    ((eventually_levelZeroScaled_smallCharge κ L hε hε').and (eventually_mul_rpow_le 1 hLc hε))
  refine ⟨min ē ē₂, lt_min hē hē₂, fun e he he' ↦ ?_⟩
  obtain ⟨-, Ha, -, -⟩ := H e he (he'.trans (min_le_left _ _))
  obtain ⟨⟨hcS, hcSL⟩, hcL⟩ := H₂ e he (he'.trans (min_le_right _ _))
  rw [one_mul] at hcL
  intro Γ hΓ hΓΓ hanti K' _ m hm hK' α hα αχ m₁ m₂ hm₁ hm₂ _ _ _ 𝒳 h𝒳 _ wl _ _ hwl 𝒴 h𝒴 Λ hΛ 𝒳'
    h𝒳' lblk hlblk dom' hdom'
  have hw : 0 < e ^ (3 / 4 - 8 * ε) := Real.rpow_pos_of_pos he _
  have hδ0 : 0 ≤ ‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) := div_nonneg (norm_nonneg _) hw.le
  have hδ2 : ‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) < 3 := by
    rw [div_lt_iff₀ hw]
    linarith [norm_sub_le m₁ m₂]
  have hdist : ‖m₁ - m₂‖ ≤ ‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) * e ^ (3 / 4 - 8 * ε) := by
    rw [div_mul_cancel₀ _ hw.ne']
  have hwl' : wl = fun j ↦
      activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1 := funext hwl
  refine (activityNorm_sub_levelZeroScaledCorrection_le chamberGamma w ρ
    (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
    (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
    (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ m₂ m₁ 𝒳 b
    ((-Real.log e) ^ p) wl h𝒴 hΛ h𝒳' hL (by omega) lblk hlblk hκ he hα (by linarith) hwl hcS hLκ
    hcSL hδ0 hδ2 fun ζ hζ t ht Y hY z ↦ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [hwl']
    exact Ha Γ hΓ hΓΓ hanti K' m hm α hα (AffineMap.lineMap m₂ m₁ t)
      ((norm_lineMap_le_of_le hw.le hm₂ hdist ht.le).trans (by linarith)) 𝒳 h𝒳 _
      (connectionScale_add_seam_mem_splitGaugeDomain_prod (k := 0) (by omega) hK' he
        (by linarith) hθ0 hcL αχ (hdom' ▸ hζ)) Y (h𝒴 Y hY) z
  · exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg he.le _)

/-- **Two distinct masses of `Ball_0^x(1)`** (witness of the mass hypotheses of
`exists_chargeCeiling_levelZeroScaledCorrection_lipschitz`): `0` and `w_0^m = e^{3/4-8ε}`
(eq:rg-windows, QED3.tex 31a47c5 l.8681–8689). -/
theorem exists_ne_norm_le_levelZeroMassWindow {e : ℝ} (he : 0 < e) (ε : ℝ) :
    ∃ m₁ m₂ : ℂ, m₁ ≠ m₂ ∧ ‖m₁‖ ≤ e ^ (3 / 4 - 8 * ε) ∧ ‖m₂‖ ≤ e ^ (3 / 4 - 8 * ε) := by
  have hw := Real.rpow_pos_of_pos he (3 / 4 - 8 * ε)
  refine ⟨0, ((e ^ (3 / 4 - 8 * ε) : ℝ) : ℂ), fun h ↦ hw.ne' (Complex.ofReal_eq_zero.1 h.symm),
    by rw [norm_zero]; exact hw.le, ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg hw.le]

end LevelZeroChargeCeilingLipschitz

section LevelZeroChargeCeilingHolomorphy

open SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix Filter Topology

/-- **The holomorphy clause of `E_0^* ∈ K_1^{x,ℂ}` below one charge ceiling, with no scalar
hypothesis** (QED3.tex 31a47c5 prop:rgnl-scaled-correction l.12526–12528 at `k = 0`, the
requirement "holomorphic on `R̃_1 × 𝔛_1`" of l.8612–8613 at level `1`; the source's argument
l.12579: "the scaled-domain inclusion gives analytic kernels"): with the quantifiers and fixed
data of `exists_chargeCeiling_levelZeroFiniteBounds` (every rate `κ ≥ 7κ₀ + 7`, every odd `L ≥ 5`
with `L(κ - 6κ₀ - 4) - 1 ≥ κ`, every large power `M` of `L`, every `ε, p`, one ceiling `ē > 0`),
for every `0 < e ≤ ē`, every fermion boundary character `α_χ`, every reblocking family `𝒳'` and
the data of the holomorphy clause (b) of that theorem, `E_0^*` is holomorphic on the level-`1`
connection domain (charge `L^{1/2} e`, radius `L M`) — the premise `han` of
`restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn`. Proof: (b) gives `E_0^#` holomorphic
on `R̃_0^- × 𝔛_0`; the connection scaling followed by `𝒜 ↦ 𝒜 + A_χ` maps the level-`1` domain
into it (`connectionScale_add_seam_mem_splitGaugeDomain_prod` at `k = 0`,
eq:rg-scaled-domain-inclusion) once `e^ε ≤ 1 - L^{-7/8+ε/2}`, which holds below a second ceiling
(`eventually_mul_rpow_le`); the ceiling is the smaller of the two
(`isAnalyticOn_levelZeroScaledCorrection_of_isAnalyticOn`). No scalar hypothesis is left; the
data hypotheses are among those of the norm clause (c), witnessed together by
`levelZeroChargeCeiling_data` (`K' = 13`, `Γ = γ₅`, `m = α = m' = 0`, `α_χ = 0`; the level-`1`
domain contains `0`). -/
theorem exists_chargeCeiling_isAnalyticOn_levelZeroScaledCorrection (w : Fin 4 → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hw0 : ∀ i, 0 < w i) (hw6 : w (Fin.last 3) = 6) {κ : ℝ}
    (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L)
    (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {bL : ℝ} (hbL : 0 < bL) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε p : ℝ), 0 < ε → ε ≤ 1 / 200 →
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (K' : ℕ) [NeZero K'] (m : ℝ), 0 ≤ m → 13 ≤ K' → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m' : ℂ), ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))),
        (∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ {Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}, (∀ Y, Y ∈ Λ ↔
          ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
            (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ (𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
          {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))},
        dom' = connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)) →
        IsAnalyticOn dom'
          (levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ
            m' 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳') := by
  filter_upwards [exists_chargeCeiling_levelZeroFiniteBounds w ρ hρ hρ1 hw0 hw6 hκ L hL hL5 hLκ
    hbL hθ0 hθ1 b] with M hB
  intro _ ε p hε hε'
  obtain ⟨ē, hē, H⟩ := hB ε p hε hε'
  have hLc : 0 < 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < L))
      (by linarith))
  obtain ⟨ē₂, hē₂, H₂⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    (eventually_mul_rpow_le 1 hLc hε)
  refine ⟨min ē ē₂, lt_min hē hē₂, fun e he he' ↦ ?_⟩
  obtain ⟨-, -, Hb, -⟩ := H e he (he'.trans (min_le_left _ _))
  have hcL := H₂ e he (he'.trans (min_le_right _ _))
  rw [one_mul] at hcL
  intro Γ hΓ hΓΓ hanti K' _ m hm hK' α hα αχ m' hm' _ _ _ 𝒳 h𝒳 _ wl _ _ hwl 𝒴 h𝒴 Λ hΛ 𝒳' dom'
    hdom'
  have hE := Hb Γ hΓ hΓΓ hanti K' m hm α hα m' hm' 𝒳 h𝒳 wl hwl h𝒴 hΛ
  exact isAnalyticOn_levelZeroScaledCorrection_of_isAnalyticOn chamberGamma w ρ
    (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
    (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
    (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ m' 𝒳 b
    ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳' hE fun ζ hζ ↦
      connectionScale_add_seam_mem_splitGaugeDomain_prod (k := 0) (by omega) hK' he
        (by linarith) hθ0 hcL αχ (hdom' ▸ hζ)

end LevelZeroChargeCeilingHolomorphy

end AbelianGauge
