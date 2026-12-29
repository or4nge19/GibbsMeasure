/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroTowerExternalStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroFiniteBoundStep

/-!
# The integrated step at level zero at an external field, the bound of `F` supplied

QED3.tex 31a47c5 eq:rgnl-integrated-step (l.12710–12716) at `k = 0` on the printed domain
`A' ∈ Dom_1`, `𝒞' ∈ 𝔛_1` (l.12699–12701), with eq:rgnl-F-bound at `k = 0` (l.11822–11824)
supplied by `exists_pow_chargeCeiling_levelZeroFiniteActivity_bound`, in the order of constants
of the print (l.20847–20849, l.20912–20921, l.21145–21148): the cube side `M` a large power of
`L`, then a charge ceiling that depends on `M`.

* `exists_pow_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField`
  (in `AbelianGauge`): the pair of the step in the domain of the supply, and the step.

## References

* QED3.tex 31a47c5: l.6237–6238, l.8688–8689, l.11252–11268, l.11822–11824, l.12699–12716,
  l.14175–14195, l.20847–20849, l.20912–20921, l.21145–21148.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace CubicalCell

section LevelZeroTowerExternalBound

/-- **The integrated step at level zero at an external field of `𝔛_1`, with the bound of `F`
supplied, in the print's order of constants** (QED3.tex 31a47c5 eq:rgnl-integrated-step
l.12710–12716 at `k = 0` on `A' ∈ Dom_1`, `𝒞' ∈ 𝔛_1`, l.12699–12701; eq:rgnl-F-bound
l.11822–11824 at `k = 0` supplied by `exists_pow_chargeCeiling_levelZeroFiniteActivity_bound`),
an APPLICATION of
`exists_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField`
with its premise on `F` discharged. SAID FIRST, what remains and what is weaker than the print:
no premise on `F`; the data equations of the supply are hypotheses: `0 ≤ α`, the mass slot
`‖m‖ ≤ 8 q^{3/4-8ε}` (l.8688–8689), the box radius `p₀ = (-log q)^p` (l.6237–6238) and the
weight `wl = h_0/4`; the basis `bE`, the Hölder exponent `0 ≤ θ < 1` and the cutoff exponent `p`
are fixed before the constants; otherwise the frame of the step (`L ≥ 5` odd, `0 < ε ≤ 1/200`,
`K' ≥ 13`, `μ ∈ (0, 1]`, a real character, the conditions on `Γ`; `ε^v` and `m` complex); the
`y_j^x` are the carrier's counting Berezin integrals with the unnormalised box Gaussian
(l.14195); the data of level one are the output of the exact step at `𝒞'`, not those of a
trajectory (l.14185–14186 is not stated). THE ORDER IS THE PRINT'S (l.20847–20849,
l.20912–20921, l.21145–21148): after `(ρ, L, ε)`, the two index types, `bE`, `θ` and `p`, every
sufficiently large power `M` of `L`, then a charge ceiling `ē` that depends on `M`: the minimum
of the step's ceiling (uniform in `M`), the ceiling of the supply (chosen after `M`;
`96 M³ e^{1/4} ≤ 1`, l.11256) and the ceiling of the side condition `q^ε ≤ 1 - L^{-7/8+ε/2}`;
`L ∣ M`, `M/L` odd, `4L < M` and the step's threshold hold for the large powers. THE PAIR OF THE
STEP IN THE DOMAIN OF THE SUPPLY is shown, as the first conjunct:
`((ζ_L).1 + A_χ, (ζ_L).2) ∈ R̃_0^- × 𝔛_0` for `ζ = (H_1^ph A, 𝒞')`, from `A ∈ Dom_1` and
`𝒞' ∈ 𝔛_1` (`connectionScale_add_seam_mem_splitGaugeDomain_prod_of_mem_chamberPhotonDomain`).
CONCLUSION: that membership, and the identity of the step: the counting Berezin integral of the
input density of level one at `(A read on M K', 𝒞')` is the box integral of the counting Berezin
integral of the level-zero density at `A_0^min(A) + Sq_0 ζ` and `𝒞'_L`; below `ē` also
`(-log q)^p > 0`. No statement applies this one at a datum. BINDER ORDER: `κb`, `G`, `ρ`, `L`,
`ε`, `bE`, `θ`, `p`; `∀ᶠ M`; `∃ ē`; `q`; `K'`; `μ`; `α_χ`; `Γ`; the data of the step, with
`0 ≤ α` after `α`, the mass condition after `m`, `p₀ = (-log q)^p` after `p₀` and the weight
equation after the positivity of `wl`; `S`, `A`, `𝒞'`; the two domain premises. -/
theorem exists_pow_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField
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
    (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K'))
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (_ : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (_ : ∀ g, wl g = activityLegWeight (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4)
      (ofLex g).1)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * K'))
    (_ : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ)
    (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (cube : ChamberSite (L * L ^ 0 * (M * K')) → (Fin 3 → ZMod K'))
    (S : ℕ) [NeZero S] (hS : S = M * K') (hT : L * S = L ^ 0 * (L * (M * K')))
    (A : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ),
      linkTransport hS A ∈ chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε θ →
      C' ∈ differenceDomain (ι := Fin 3) (L * L ^ 0)
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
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
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField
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
  intro K' _ hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti α hα εv m hm 𝔓 _ _ _ _ p₀ _ hp₀ hT' 𝒳 h𝒳 wl _ _
    hwl lblk hlblk f cube S _ hS hT A C' hA hC'
  have hc : q ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    (one_mul (q ^ ε)).symm.le.trans (H₂ q hq hq₂)
  have hzdom :=
    connectionScale_add_seam_mem_splitGaugeDomain_prod_of_mem_chamberPhotonDomain (k := 0)
      (by omega) hK' hq (by linarith) hθ hc αχ hT' hA hC'
  have hFb := HFq K' μ hμ.le Γ hΓ hΓΓ hanti α hα m hm 𝒳 h𝒳 p₀ hp₀ wl hwl _ hzdom
  exact ⟨hzdom, H q hq hq₀ M K' hdvd hodd h4L hM₀ hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti θ hθ α εv m
    𝔓 bE p₀ hT' h𝒳 wl hκ hq.le hcS lblk hlblk f cube S hS hT A C' hA hC' hFb⟩

end LevelZeroTowerExternalBound

end AbelianGauge
