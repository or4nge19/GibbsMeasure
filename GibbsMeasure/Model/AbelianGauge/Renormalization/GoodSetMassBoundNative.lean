/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.GoodSetMassBound
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerWilsonNative
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairBareMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairMassLink

/-!
# The good-set bounds of Steps 2 and 5 at the native law, and the anchor at the tuned pair

QED3_supplement.tex 4c4750b, proof of Proposition 6.2: Step 2 (l.5186–5194), Step 5
(l.5231–5250) and the display of Step 10 (l.5361–5365), on the native measure `𝖯^{A'}`
proportional to `det B` on the box of the tower (l.5144), at the terminal field `A + c_θ` with
`A` coclosed of mean zero (l.5140–5141). This file owns:

* `AbelianGauge.towerLandauGood_goodSet_bounds`: Step 2 at `𝓑 = 𝒢` and Step 5 integrated over
  `𝒢` against `det B`, normalised by `∫_box det B`: `c(A') ≤ L^k X + ¼ 𝖯^{A'}(𝒢ᶜ)` and
  `X ≤ 6 ρ c_b⁻¹ L^{-2k} 𝖤^{A'}‖Φ‖² + β 𝖤^{A'}[‖ψ‖²; 𝒢]`, `X = 𝖤^{A'}[μ ‖ψ‖² + W; 𝒢]`, at
  every real mass `μ` of either sign; these are the premises `h2`, `h5` (and `hE`) of
  `neg_mul_sq_le_of_goodSet_bounds`;
* `AbelianGauge.neg_mul_sq_le_of_towerLandauGood`: the anchor `φ ≥ -C_W e²` at the native law
  of one terminal pair, `μ = φ η`, as a REDUCTION to the step facts of Steps 7, 8 and 9 and the
  clauses of l.5366–5370;
* `AbelianGauge.neg_mul_sq_le_chamberTunedPair_of_towerLandauGood`: the same at the native law
  of the tuned pair, whose lattice mass `μ̂_K + m_c` is `φ_N(L^{-i}) η`,
  `φ_N(x) = x + L^N m_{0,N}(e)` (`depthMass_add_chamberTunedFlowPair_fst_eq_totalLatticeMass`),
  and whose charge is `e √η`: the conclusion is the anchor of Proposition 6.2 (a) at the class
  top `L^{-i}`, a REDUCTION to Steps 7, 8, 9 and the clauses.

## References

* QED3_supplement.tex 4c4750b: l.4843, Proposition 6.2 l.4895–4925, proof l.5130–5377.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian
  AffineSignedPerm CubicalCell

namespace AbelianGauge

open Extraction Polymer

/-- **The normalised good-set bounds from an unnormalised Step 2 and a pointwise Step 5**
(QED3_supplement.tex 4c4750b l.5186–5194 and l.5231–5250, the passage to the measure
`𝖯 ∝ D` on `S`): for a weight `D ≥ 0` and nonnegative `FΦ`, `Fψ` with `D FΦ`, `D Fψ`, `D W`
integrable on `S`, if `∫_S D Fc ≤ Lk ∫_{S ∩ G} D (m Fψ + W) + ¼ ∫_{S \ G} D` and
`m Fψ + W ≤ a (b FΦ) + β Fψ` almost everywhere on `S ∩ G`, with `a, b ≥ 0`, then, dividing by
`I = ∫_S D`, `𝖤 Fc ≤ Lk X + ¼ 𝖯(Gᶜ)`, `X ≤ a (b 𝖤 FΦ) + β 𝖤[Fψ; G]` and `𝖤[Fψ; G] ≥ 0`, with
`X = 𝖤[m Fψ + W; G]`. Where `I = 0` the normalised numbers are `0`. -/
theorem goodSet_bounds_of_setIntegral_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {S G : Set Ω} (hS : MeasurableSet S) (hG : MeasurableSet G) {D Fc FΦ Fψ W : Ω → ℝ}
    {m a b β Lk : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : ∀ z, 0 ≤ D z) (hFΦ : ∀ z, 0 ≤ FΦ z)
    (hFψ : ∀ z, 0 ≤ Fψ z) (hiΦ : IntegrableOn (fun z ↦ D z * FΦ z) S ν)
    (hiψ : IntegrableOn (fun z ↦ D z * Fψ z) S ν) (hiW : IntegrableOn (fun z ↦ D z * W z) S ν)
    (h2 : ∫ z in S, D z * Fc z ∂ν ≤
      Lk * ∫ z in S ∩ G, D z * (m * Fψ z + W z) ∂ν + 1 / 4 * ∫ z in S \ G, D z ∂ν)
    (h5 : ∀ᵐ z ∂ν.restrict (S ∩ G), m * Fψ z + W z ≤ a * (b * FΦ z) + β * Fψ z) :
    let I := ∫ z in S, D z ∂ν
    let X := (∫ z in S ∩ G, D z * (m * Fψ z + W z) ∂ν) / I
    (∫ z in S, D z * Fc z ∂ν) / I ≤ Lk * X + 1 / 4 * ((∫ z in S \ G, D z ∂ν) / I) ∧
      X ≤ a * (b * ((∫ z in S, D z * FΦ z ∂ν) / I)) +
        β * ((∫ z in S ∩ G, D z * Fψ z ∂ν) / I) ∧
      0 ≤ (∫ z in S ∩ G, D z * Fψ z ∂ν) / I := by
  intro I X
  have hSG : MeasurableSet (S ∩ G) := hS.inter hG
  have hI0 : 0 ≤ I := setIntegral_nonneg hS fun z _ ↦ hD z
  have hiΦ' : IntegrableOn (fun z ↦ D z * FΦ z) (S ∩ G) ν := hiΦ.mono_set Set.inter_subset_left
  have hiψ' : IntegrableOn (fun z ↦ D z * Fψ z) (S ∩ G) ν := hiψ.mono_set Set.inter_subset_left
  have hiW' : IntegrableOn (fun z ↦ D z * W z) (S ∩ G) ν := hiW.mono_set Set.inter_subset_left
  have hL : IntegrableOn (fun z ↦ D z * (m * Fψ z + W z)) (S ∩ G) ν :=
    ((hiψ'.const_mul m).add hiW').congr (ae_of_all _ fun z ↦ by simp only [Pi.add_apply]; ring)
  have hR : IntegrableOn (fun z ↦ a * b * (D z * FΦ z) + β * (D z * Fψ z)) (S ∩ G) ν :=
    (hiΦ'.const_mul (a * b)).add (hiψ'.const_mul β)
  have h5' : ∫ z in S ∩ G, D z * (m * Fψ z + W z) ∂ν ≤
      ∫ z in S ∩ G, (a * b * (D z * FΦ z) + β * (D z * Fψ z)) ∂ν := by
    refine setIntegral_mono_ae_restrict hL hR ?_
    filter_upwards [h5] with z hz
    calc D z * (m * Fψ z + W z) ≤ D z * (a * (b * FΦ z) + β * Fψ z) :=
          mul_le_mul_of_nonneg_left hz (hD z)
      _ = a * b * (D z * FΦ z) + β * (D z * Fψ z) := by ring
  rw [integral_add (hiΦ'.const_mul (a * b)) (hiψ'.const_mul β), integral_const_mul,
    integral_const_mul] at h5'
  have hΦm : ∫ z in S ∩ G, D z * FΦ z ∂ν ≤ ∫ z in S, D z * FΦ z ∂ν :=
    setIntegral_mono_set hiΦ (ae_of_all _ fun z ↦ mul_nonneg (hD z) (hFΦ z))
      Set.inter_subset_left.eventuallySubset
  have hX : ∫ z in S ∩ G, D z * (m * Fψ z + W z) ∂ν ≤
      a * b * ∫ z in S, D z * FΦ z ∂ν + β * ∫ z in S ∩ G, D z * Fψ z ∂ν :=
    h5'.trans (add_le_add (mul_le_mul_of_nonneg_left hΦm (mul_nonneg ha hb)) le_rfl)
  refine ⟨?_, ?_, div_nonneg (setIntegral_nonneg hSG fun z _ ↦ mul_nonneg (hD z) (hFψ z)) hI0⟩
  · refine (div_le_div_of_nonneg_right h2 hI0).trans_eq ?_
    simp only [X]
    ring
  · refine (div_le_div_of_nonneg_right hX hI0).trans_eq ?_
    ring

/-- **Steps 2 and 5 of Proposition 6.2 integrated over the good set at the native law**
(QED3_supplement.tex 4c4750b l.5186–5194 with `𝓑 = 𝒢`, l.5231–5250, as used in l.5361–5365).
At the doubled spins `diag(σ_μ, -σ_μ)` of a Hermitian Clifford family, the standard weights,
`0 < ρ ≤ 1`, depth `k ≥ 1`, every real mass `m` (of either sign), the terminal field `A + c`
with `A` coclosed of mean zero and `|curl A| ≤ c_k r_1` (at every twist `c`: a superset of
the print's set `𝖭`, l.5292, whose twists are `θ ∈ [π - r_1, π]³`), the hypotheses
of `mass_add_wilsonEnergy_le_towerCoarseOperator_of_terminalSmallness` (the kernel bound of
`C_0`, the first clause of the terminal smallness, the cut `2 j_1 ≤ k` and the radii
`q_j ≤ v_0^p`), `det B` a unit almost everywhere on the box (Step 1 (i)), the `U(1)` fields `u z`
of the fine link field and a unit coarse vector `v`: with `I = ∫_box det B`,
`c(A') = I⁻¹ ∫_box det B (Re z - b_k⁻¹ ‖Φ‖²)`, `X = I⁻¹ ∫_{box ∩ 𝒢} det B (m ‖ψ‖² + W)`,
`𝖤‖Φ‖² = I⁻¹ ∫_box det B ‖Φ‖²`, `𝖤[‖ψ‖²; 𝒢] = I⁻¹ ∫_{box ∩ 𝒢} det B ‖ψ‖²` and
`𝖯(𝒢ᶜ) = I⁻¹ ∫_{box \ 𝒢} det B`, the smallness clause of Step 5 (l.5373) gives
`c(A') ≤ L^k X + ¼ 𝖯(𝒢ᶜ)`, `X ≤ 6 ρ c_b⁻¹ (L^{-k})² 𝖤‖Φ‖² + β 𝖤[‖ψ‖²; 𝒢]` and
`𝖤[‖ψ‖²; 𝒢] ≥ 0`, with `β = m + 6 ρ c_b⁻¹ m² + 4 ρ C₅ L^{-2k} + 540 ρ C₅ κ₁² q²`. Where `I = 0`
all five numbers are `0` and the bounds hold trivially. -/
theorem towerLandauGood_goodSet_bounds {κb s : Type*} [Fintype κb] [DecidableEq s] [Fintype s]
    (L M : ℕ) [NeZero L] [NeZero M] (hL : Odd L) (h4 : 4 ≤ L)
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {k : ℕ} (hk : 1 ≤ k) (N : ℕ)
    [NeZero N] (hN : ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ N = M * t) (qb : Fin k → ℝ) {v₀ p : ℝ}
    (hv₀ : 1 ≤ v₀) (hp : 0 ≤ p) (hqb : ∀ i, qb i ≤ v₀ ^ p)
    (hcut : 2 * ⌈2 * p * Real.logb L v₀⌉₊ ≤ k) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (c : Fin 3 → ℝ) {C₀ : ℝ}
    (hC₀ : ∀ (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (β : ℝ),
      (∀ c, |B c| ≤ β) → ∀ l, (L : ℝ) ^ k * |lineLandauMinimizer L N k B l| ≤ C₀ * β)
    (hdiv : LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0)
    (hmean : ∀ μ, ∑ z, A ⟨z, μ⟩ = 0) {r₁ bm μs ε : ℝ}
    (hcurl : ∀ P, |LatticeGauge.Abelian.curl (Pi.single · 1) A P| ≤
      towerCurlScale L (Fin 3) k * r₁)
    (hbm : 0 < bm) (hbm1 : bm ≤ 1) (hμs : 0 ≤ μs) (hε : ε ≤ 4)
    (he1 : |q| * towerCurlScale L (Fin 3) k ≤ 1)
    (hsmall : 8 * C₀ ^ 2 * (N : ℝ) ^ 6 * (bm⁻¹ + μs⁻¹) ≤
      (|q| * towerCurlScale L (Fin 3) k) ^ (-ε / 2)) (hr₁ : r₁ ≤ 1)
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (m : ℝ)
    (hae : ∀ᵐ z ∂((Measure.pi fun _ ↦ gaussianReal 0 1).restrict
        (towerBox (Fin 3) L (κ := κb) k N qb)),
      IsUnit (towerBlockedOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
        ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m
        (A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ c l.dir)
        (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩)).det)
    (u : (TowerBasisIndex (Fin 3) L κb N k → ℝ) →
      CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → Circle)
    (hu : ∀ z, towerSeamLinkField L k N q αχ
      (A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ c l.dir)
      (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩) = fun e ↦ (u z e : ℂ))
    (vc : (Fin 3 → ZMod N) × (s ⊕ s) → ℂ) (hvc : ∑ i, ‖vc i‖ ^ 2 = 1) :
    let γ : Fin 3 → Matrix (s ⊕ s) (s ⊕ s) ℂ := fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)
    let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
    let cb := freeCoercivityConst w ρ
    let C₅ := 108 / cb + 6
    let R := (lineFluctuationRowSup (Fin 3) L M bE).toReal
    let J := ⌈2 * p * Real.logb L v₀⌉₊
    let ℓ := L ^ (2 * J)
    let C := 1 / (8 * (min (w (Fin.last 3)) (internalGap w) / (6 * (3 : ℝ)))) +
      (internalGap w)⁻¹
    let β := m + 6 * ρ / cb * m ^ 2 + 4 * ρ * C₅ * ((L : ℝ) ^ k)⁻¹ ^ 2 +
      540 * ρ * C₅ * R ^ 2 * q ^ 2
    let G := towerLandauGood L bE k N J ℓ (by omega) R
    let S := towerBox (Fin 3) L (κ := κb) k N qb
    let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N k ↦ gaussianReal 0 1
    let ζ : (TowerBasisIndex (Fin 3) L κb N k → ℝ) → TowerFluct (Fin 3) L N k :=
      fun z i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩
    let B := fun z ↦ towerBlockedOperator L γ w ρ k N q αχ m
      (A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ c l.dir) (ζ z)
    let 𝒟 := fun z ↦ towerCoarseOperator L γ w ρ k N q αχ m
      (A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ c l.dir) (ζ z)
    let ψ := fun z ↦ ((((L : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
      (meanFieldC (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
        (towerSeamLinkField L k N q αχ
          (A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ c l.dir) (ζ z))
        (towerSitePhase L k N q αχ
          (A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ c l.dir) (ζ z)) *ᵥ vc)
    let I := ∫ z in S, ‖(B z).det‖ ∂ν
    let cA := (∫ z in S, ‖(B z).det‖ * ((star vc ⬝ᵥ (𝒟 z *ᵥ vc)).re -
      (blockPenaltyCoeff (L : ℝ) k)⁻¹ * ∑ i, ‖(𝒟 z *ᵥ vc) i‖ ^ 2) ∂ν) / I
    let X := (∫ z in S ∩ G, ‖(B z).det‖ * (m * (1 / 48 * ∑ i, ‖ψ z i‖ ^ 2) +
      ρ / 2 * (1 / 48 * chamberEnergy (ZMod.torusCast (towerSize L N k)) (u z) w (ψ z)))
        ∂ν) / I
    let Φ2 := (∫ z in S, ‖(B z).det‖ * ∑ i, ‖(𝒟 z *ᵥ vc) i‖ ^ 2 ∂ν) / I
    let Eψ := (∫ z in S ∩ G, ‖(B z).det‖ * (1 / 48 * ∑ i, ‖ψ z i‖ ^ 2) ∂ν) / I
    let Pc := (∫ z in S \ G, ‖(B z).det‖ ∂ν) / I
    64 * C₅ * C * R ^ 2 * (L : ℝ) ^ 4 * q ^ 2 * v₀ ^ (10 * p) ≤ 1 →
      cA ≤ (L : ℝ) ^ k * X + 1 / 4 * Pc ∧
        X ≤ 6 * ρ / cb * (((L : ℝ) ^ k)⁻¹ ^ 2 * Φ2) + β * Eψ ∧ 0 ≤ Eψ := by
  intro γ w cb C₅ R J ℓ C β G S ν ζ B 𝒟 ψ I cA X Φ2 Eψ Pc hsm
  have hγ : ∀ μ, (γ μ).IsHermitian := fun μ ↦ (hσ μ).fromBlocks (by simp) (hσ μ).neg
  have hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0 :=
    Matrix.fromBlocks_neg_anticomm hσσ
  have hL1 : 1 < L := by omega
  have hw : ∀ i, 0 ≤ w i := fun i ↦ (standardWeights_pos i).le
  have hcb : 0 < cb := freeCoercivityConst_standard_pos hρ
  have hSm : MeasurableSet S :=
    (isClosed_towerBox (ι := Fin 3) (L := L) (κ := κb) k N qb).measurableSet
  have hGm : MeasurableSet G := (isClosed_towerLandauGood L bE k N J ℓ _ R).measurableSet
  have hT := integrableOn_norm_det_mul_towerSumRule_terms L hσ w hw
    sum_smul_bondDirection_standard hρ.le hL1 bE hk N q αχ m
    (A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ c l.dir) qb hae u hu vc
  -- Step 2 at `𝓑 = 𝒢`
  have hS2 := setIntegral_norm_det_mul_re_sub_le_of_sumRule hσ w hw
    sum_smul_bondDirection_standard hρ.le hL1 bE hk N q αχ m
    (A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ c l.dir) qb hae u hu vc
    hvc hGm
  -- Step 5 almost everywhere on `box ∩ 𝒢`
  have h5 : ∀ᵐ z ∂ν.restrict (S ∩ G), m * (1 / 48 * ∑ i, ‖ψ z i‖ ^ 2) +
      ρ / 2 * (1 / 48 * chamberEnergy (ZMod.torusCast (towerSize L N k)) (u z) w (ψ z)) ≤
      6 * ρ / cb * (((L : ℝ) ^ k)⁻¹ ^ 2 * ∑ i, ‖(𝒟 z *ᵥ vc) i‖ ^ 2) +
        β * (1 / 48 * ∑ i, ‖ψ z i‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hae,
      ae_restrict_mem (hSm.inter hGm)] with z hz hzm
    have hco : towerBasisCoord (Fin 3) L bE k N (fun x ↦ ζ z x.1 x.2) = z :=
      towerBasisCoord_towerFluctOfBasis bE k N z
    exact mass_add_wilsonEnergy_le_towerCoarseOperator_of_terminalSmallness L M hL h4 bE k N hN
      qb hv₀ hp hqb hcut q αχ A c (ζ z) (by rw [hco]; exact hzm.1) hC₀ hdiv hmean hcurl hbm hbm1
      hμs hε he1 hsmall hr₁ hγ hγγ hρ hρ1 m hz vc (u z) (hu z) (by rw [hco]; exact hzm.2) hsm
  have ha : 0 ≤ 6 * ρ / cb := div_nonneg (by positivity) hcb.le
  have hb : (0 : ℝ) ≤ ((L : ℝ) ^ k)⁻¹ ^ 2 := by positivity
  exact goodSet_bounds_of_setIntegral_le (Ω := TowerBasisIndex (Fin 3) L κb N k → ℝ) (ν := ν)
    (S := S) (G := G) hSm hGm
    (D := fun (z : TowerBasisIndex (Fin 3) L κb N k → ℝ) ↦ ‖(B z).det‖)
    (Fc := fun (z : TowerBasisIndex (Fin 3) L κb N k → ℝ) ↦ (star vc ⬝ᵥ (𝒟 z *ᵥ vc)).re -
      (blockPenaltyCoeff (L : ℝ) k)⁻¹ * ∑ i, ‖(𝒟 z *ᵥ vc) i‖ ^ 2)
    (FΦ := fun (z : TowerBasisIndex (Fin 3) L κb N k → ℝ) ↦ ∑ i, ‖(𝒟 z *ᵥ vc) i‖ ^ 2)
    (Fψ := fun (z : TowerBasisIndex (Fin 3) L κb N k → ℝ) ↦ 1 / 48 * ∑ i, ‖ψ z i‖ ^ 2)
    (W := fun (z : TowerBasisIndex (Fin 3) L κb N k → ℝ) ↦ ρ / 2 *
      (1 / 48 * chamberEnergy (ZMod.torusCast (towerSize L N k)) (u z) w (ψ z)))
    (m := m) (a := 6 * ρ / cb) (b := ((L : ℝ) ^ k)⁻¹ ^ 2) (β := β) (Lk := (L : ℝ) ^ k) ha hb
    (fun z ↦ norm_nonneg _) (fun z ↦ sum_nonneg fun i _ ↦ sq_nonneg _)
    (fun z ↦ mul_nonneg (by norm_num) (sum_nonneg fun i _ ↦ sq_nonneg _)) hT.2.1 hT.1 hT.2.2 hS2
    h5

/-- **Step 10 of Proposition 6.2 at the native law of one terminal pair** (QED3_supplement.tex
4c4750b l.5360–5376; Proposition 6.2 (a), l.4911–4912, as a REDUCTION, NOT the source statement:
Steps 7, 8 and 9 and the clauses of l.5366–5370 are premises). PREMISES, named first, at the
native law `𝖯^{A'} ∝ det B` on the box at the terminal field `A + c` and the lattice mass
`m = φ η`: Step 8, `c_⋆/2 ≤ c(A')` and `𝖤^{A'}‖Φ‖² ≤ 2` (l.5338–5341); Step 9,
`𝖯^{A'}(𝒢ᶜ) ≤ e_⋆^{5/4-12ε} + 3 P₀` (l.5358); Step 7, `P₀ ≤ ϖ μ̄(𝒢ᶜ)` (l.5304, `P₀` the
number `𝖯^{0,A'}(𝒢ᶜ)`); the terminal smallness `e_⋆ > 0`, `c_⋆ ≥ (8/3) e_⋆^{ε/2}`,
`e_⋆^{5/4-12.5ε} ≤ 1/8` (l.5366); the large-`N` clauses `12 ρ c_b⁻¹ L^{-k} ≤ c_⋆/8`,
`(3/4) ϖ μ̄(𝒢ᶜ) ≤ c_⋆/16`, `6 ρ c_b⁻¹ |m| ≤ ½` for `m < 0`, `4 L^{-2k} ≤ 60 κ₁² q²`
(l.5367–5370) and the smallness clause of Step 5 (l.5373); and the hypotheses of
`towerLandauGood_goodSet_bounds` other than the almost-everywhere invertibility of `B` and the
`U(1)` fields, which are proved here: `c_⋆ > 0` and Step 8 force `∫_box det B > 0`, so `det B`
does not vanish identically and its zero set is null
(`ae_isUnit_det_towerBlockedOperator_towerFluctOfBasis`, Step 1 (i), l.5160–5166). CONCLUSION:
`φ ≥ -C_W e²`, `C_W = 1200 ρ C₅ κ₁²` (l.4843), with `q² = e² η`. Proof: Steps 2 and 5 by
`towerLandauGood_goodSet_bounds`, then `neg_mul_sq_le_of_goodSet_bounds`. -/
theorem neg_mul_sq_le_of_towerLandauGood {κb s : Type*} [Fintype κb] [DecidableEq s]
    [Fintype s] (L M : ℕ) [NeZero L] [NeZero M] (hL : Odd L) (h4 : 4 ≤ L)
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {k : ℕ} (hk : 1 ≤ k) (N : ℕ)
    [NeZero N] (hN : ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ N = M * t) (qb : Fin k → ℝ) {v₀ p : ℝ}
    (hv₀ : 1 ≤ v₀) (hp : 0 ≤ p) (hqb : ∀ i, qb i ≤ v₀ ^ p)
    (hcut : 2 * ⌈2 * p * Real.logb L v₀⌉₊ ≤ k) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (c : Fin 3 → ℝ) {C₀ : ℝ}
    (hC₀ : ∀ (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (β : ℝ),
      (∀ c, |B c| ≤ β) → ∀ l, (L : ℝ) ^ k * |lineLandauMinimizer L N k B l| ≤ C₀ * β)
    (hdiv : LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0)
    (hmean : ∀ μ, ∑ z, A ⟨z, μ⟩ = 0) {r₁ bm μs ε : ℝ}
    (hcurl : ∀ P, |LatticeGauge.Abelian.curl (Pi.single · 1) A P| ≤
      towerCurlScale L (Fin 3) k * r₁)
    (hbm : 0 < bm) (hbm1 : bm ≤ 1) (hμs : 0 ≤ μs) (hε : ε ≤ 4)
    (he1 : |q| * towerCurlScale L (Fin 3) k ≤ 1)
    (hsmall : 8 * C₀ ^ 2 * (N : ℝ) ^ 6 * (bm⁻¹ + μs⁻¹) ≤
      (|q| * towerCurlScale L (Fin 3) k) ^ (-ε / 2)) (hr₁ : r₁ ≤ 1)
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {φ η : ℝ} (hη : 0 < η) (m : ℝ) (hm : m = φ * η) {e : ℝ}
    (hqe : q ^ 2 = e ^ 2 * η) (vc : (Fin 3 → ZMod N) × (s ⊕ s) → ℂ)
    (hvc : ∑ i, ‖vc i‖ ^ 2 = 1) {cs es ϖμ P₀ : ℝ} :
    let γ : Fin 3 → Matrix (s ⊕ s) (s ⊕ s) ℂ := fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)
    let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
    let cb := freeCoercivityConst w ρ
    let C₅ := 108 / cb + 6
    let R := (lineFluctuationRowSup (Fin 3) L M bE).toReal
    let J := ⌈2 * p * Real.logb L v₀⌉₊
    let ℓ := L ^ (2 * J)
    let C := 1 / (8 * (min (w (Fin.last 3)) (internalGap w) / (6 * (3 : ℝ)))) +
      (internalGap w)⁻¹
    let G := towerLandauGood L bE k N J ℓ (by omega) R
    let S := towerBox (Fin 3) L (κ := κb) k N qb
    let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N k ↦ gaussianReal 0 1
    let ζ : (TowerBasisIndex (Fin 3) L κb N k → ℝ) → TowerFluct (Fin 3) L N k :=
      fun z i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩
    let B := fun z ↦ towerBlockedOperator L γ w ρ k N q αχ m
      (A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ c l.dir) (ζ z)
    let 𝒟 := fun z ↦ towerCoarseOperator L γ w ρ k N q αχ m
      (A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ c l.dir) (ζ z)
    let I := ∫ z in S, ‖(B z).det‖ ∂ν
    let cA := (∫ z in S, ‖(B z).det‖ * ((star vc ⬝ᵥ (𝒟 z *ᵥ vc)).re -
      (blockPenaltyCoeff (L : ℝ) k)⁻¹ * ∑ i, ‖(𝒟 z *ᵥ vc) i‖ ^ 2) ∂ν) / I
    let Φ2 := (∫ z in S, ‖(B z).det‖ * ∑ i, ‖(𝒟 z *ᵥ vc) i‖ ^ 2 ∂ν) / I
    let Pc := (∫ z in S \ G, ‖(B z).det‖ ∂ν) / I
    64 * C₅ * C * R ^ 2 * (L : ℝ) ^ 4 * q ^ 2 * v₀ ^ (10 * p) ≤ 1 →
    0 < es → 8 / 3 * es ^ (ε / 2) ≤ cs → es ^ (5 / 4 - 25 / 2 * ε) ≤ 1 / 8 →
    12 * (ρ / cb) / (L : ℝ) ^ k ≤ cs / 8 → 3 / 4 * ϖμ ≤ cs / 16 →
    (m < 0 → 6 * ρ / cb * |m| ≤ 1 / 2) → 4 * ((L : ℝ) ^ k)⁻¹ ^ 2 ≤ 60 * R ^ 2 * q ^ 2 →
    cs / 2 ≤ cA → Φ2 ≤ 2 → Pc ≤ es ^ (5 / 4 - 12 * ε) + 3 * P₀ → P₀ ≤ ϖμ →
      -(1200 * ρ * C₅ * R ^ 2 * e ^ 2) ≤ φ := by
  subst hm
  intro γ w cb C₅ R J ℓ C G S ν ζ B 𝒟 I cA Φ2 Pc hsm hes hcs he8 h1 h3 hμ hd h8 hΦ h9 h7
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hcb : 0 < cb := freeCoercivityConst_standard_pos hρ
  have hSm : MeasurableSet S :=
    (isClosed_towerBox (ι := Fin 3) (L := L) (κ := κb) k N qb).measurableSet
  have hcs0 : 0 < cs := lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hes _)) hcs
  -- Step 8 and `c_⋆ > 0` force `∫_box det B > 0`
  have hI : 0 < I := by
    rcases (setIntegral_nonneg hSm fun z _ ↦ norm_nonneg _ : 0 ≤ I).eq_or_lt with h0 | h0
    · have hI0 : I = 0 := h0.symm
      have hcA : cA = 0 := by simp only [cA, hI0, div_zero]
      linarith only [hcA, h8, hcs0]
    · exact h0
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, (B z₀).det ≠ 0 := by
    by_contra hcon
    have h0 : I = 0 := setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ by
      rw [not_not.1 (not_exists.1 hcon z), norm_zero]
    exact hI.ne' h0
  -- Step 1 (i): `det B` is a unit almost everywhere; the `U(1)` fields
  have hae := ae_isUnit_det_towerBlockedOperator_towerFluctOfBasis L γ w ρ bE k N q αχ (φ * η)
    (A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ c l.dir) qb (z₀ := z₀) hz₀
  choose u hu using fun (z : TowerBasisIndex (Fin 3) L κb N k → ℝ) ↦
    exists_circle_towerSeamLinkField L k N q αχ
      (A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ c l.dir) (ζ z)
  -- Steps 2 and 5
  have hT := towerLandauGood_goodSet_bounds L M hL h4 bE hk N hN qb hv₀ hp hqb hcut q αχ A c hC₀
    hdiv hmean hcurl hbm hbm1 hμs hε he1 hsmall hr₁ hσ hσσ hρ hρ1 (φ * η) hae u hu vc hvc hsm
  exact neg_mul_sq_le_of_goodSet_bounds (cb := cb) (C₅ := C₅) (R := R) (c := cA) (Φ2 := Φ2)
    (Pc := Pc) (Lk := (L : ℝ) ^ k) hη hρ.le (add_nonneg (div_nonneg (by norm_num) hcb.le)
      (by norm_num)) hqe (pow_pos hL0 k) hT.2.2 hes hcs he8 h1 h3 hμ hd (div_nonneg hρ.le hcb.le)
    h8 hΦ hT.1 hT.2.1 h9 h7

/-- **The anchor of Proposition 6.2 (a) at the tuned pair, from Steps 7, 8 and 9 at its native
law** (QED3_supplement.tex 4c4750b l.4911–4912, proof Steps 2, 5, 10, l.5186–5371; a REDUCTION,
NOT the source statement). The native law of the tuned pair at the class top `x = L^{-i}`,
the cutoff `N` with `N + i ≥ 3` and the charge `e > 0` (the data of `P_N(e)`:
`v = -log(e L^{i/2})`, `K = N + i`, `T = n + i_0`) has the lattice mass
`μ̂_K + m_c = φ_N(x) η`, `φ_N(x) = x + L^N m_{0,N}(e)`, `η = L^{-N}` (l.5135), and the charge
`q = e^{-v̂_K} = e √η` (`depthMass_add_chamberTunedFlowPair_fst_eq_totalLatticeMass`): proved
here. PREMISES, named first, at that law at depth `k`, the twist character `αχ` and the terminal
field `A + c` with `A` coclosed of mean zero: Step 8 (`c_⋆/2 ≤ c(A')`, `𝖤‖Φ‖² ≤ 2`), Step 9
(`𝖯(𝒢ᶜ) ≤ e_⋆^{5/4-12ε} + 3 P₀`), Step 7 (`P₀ ≤ ϖ μ̄(𝒢ᶜ)`), the terminal smallness and the
large-`N` clauses of l.5366–5370 and l.5373, and the hypotheses of Step 5 on `A` (as in
`neg_mul_sq_le_of_towerLandauGood`). CONCLUSION: `φ_N(L^{-i}) ≥ -C_W e²`,
`C_W = 1200 ρ C₅ κ₁²` (l.4843). -/
theorem neg_mul_sq_le_chamberTunedPair_of_towerLandauGood {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L M : ℕ) [NeZero L] [NeZero M] (hL : Odd L) (h4 : 4 ≤ L) (n : ℕ) {ε α κd : ℝ}
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (p0 : ℝ) [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {e : ℝ} (he : 0 < e) (i N : ℕ)
    (hNi : 3 ≤ N + i) {k : ℕ} (hk : 1 ≤ k) (Ns : ℕ) [NeZero Ns]
    (hN : ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ Ns = M * t) (qb : Fin k → ℝ) {v₀ p : ℝ} (hv₀ : 1 ≤ v₀)
    (hp : 0 ≤ p) (hqb : ∀ j, qb j ≤ v₀ ^ p) (hcut : 2 * ⌈2 * p * Real.logb L v₀⌉₊ ≤ k)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) → ℝ)
    (c : Fin 3 → ℝ) {C₀ : ℝ}
    (hC₀ : ∀ (B : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) → ℝ) (β : ℝ),
      (∀ c, |B c| ≤ β) → ∀ l, (L : ℝ) ^ k * |lineLandauMinimizer L Ns k B l| ≤ C₀ * β)
    (hdiv : LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0)
    (hmean : ∀ μ, ∑ z, A ⟨z, μ⟩ = 0) {r₁ bm μs : ℝ}
    (hcurl : ∀ P, |LatticeGauge.Abelian.curl (Pi.single · 1) A P| ≤
      towerCurlScale L (Fin 3) k * r₁)
    (hbm : 0 < bm) (hbm1 : bm ≤ 1) (hμs : 0 ≤ μs) (hε : ε ≤ 4) (hr₁ : r₁ ≤ 1)
    (vc : (Fin 3 → ZMod Ns) × (Fin 2 ⊕ Fin 2) → ℂ) (hvc : ∑ j, ‖vc j‖ ^ 2 = 1)
    {cs es ϖμ P₀ : ℝ} :
    let x : ℝ := ((L : ℝ) ^ i)⁻¹
    let v : ℝ := -Real.log (e * √((L ^ i : ℕ) : ℝ))
    let q := Real.exp (-depthLogCharge L v (N + i))
    let μN := depthMass L x (N + i) + (chamberTunedFlowPair L n (n + depthSizeExp L 2 v 0)
      (N + i) v ε α κd ρ bE x p0 2).1
    let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
    let cb := freeCoercivityConst w ρ
    let C₅ := 108 / cb + 6
    let R := (lineFluctuationRowSup (Fin 3) L M bE).toReal
    let J := ⌈2 * p * Real.logb L v₀⌉₊
    let ℓ := L ^ (2 * J)
    let C := 1 / (8 * (min (w (Fin.last 3)) (internalGap w) / (6 * (3 : ℝ)))) +
      (internalGap w)⁻¹
    let G := towerLandauGood L bE k Ns J ℓ (by omega) R
    let S := towerBox (Fin 3) L (κ := κb) k Ns qb
    let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb Ns k ↦ gaussianReal 0 1
    let ζ : (TowerBasisIndex (Fin 3) L κb Ns k → ℝ) → TowerFluct (Fin 3) L Ns k :=
      fun z j l ↦ towerFluctOfBasis (Fin 3) L bE k Ns z ⟨j, l⟩
    let B := fun z ↦ towerBlockedOperator L chamberGamma w ρ k Ns q αχ μN
      (A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦ c l.dir) (ζ z)
    let 𝒟 := fun z ↦ towerCoarseOperator L chamberGamma w ρ k Ns q αχ μN
      (A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦ c l.dir) (ζ z)
    let I := ∫ z in S, ‖(B z).det‖ ∂ν
    let cA := (∫ z in S, ‖(B z).det‖ * ((star vc ⬝ᵥ (𝒟 z *ᵥ vc)).re -
      (blockPenaltyCoeff (L : ℝ) k)⁻¹ * ∑ j, ‖(𝒟 z *ᵥ vc) j‖ ^ 2) ∂ν) / I
    let Φ2 := (∫ z in S, ‖(B z).det‖ * ∑ j, ‖(𝒟 z *ᵥ vc) j‖ ^ 2 ∂ν) / I
    let Pc := (∫ z in S \ G, ‖(B z).det‖ ∂ν) / I
    |q| * towerCurlScale L (Fin 3) k ≤ 1 →
    8 * C₀ ^ 2 * (Ns : ℝ) ^ 6 * (bm⁻¹ + μs⁻¹) ≤ (|q| * towerCurlScale L (Fin 3) k) ^ (-ε / 2) →
    64 * C₅ * C * R ^ 2 * (L : ℝ) ^ 4 * q ^ 2 * v₀ ^ (10 * p) ≤ 1 →
    0 < es → 8 / 3 * es ^ (ε / 2) ≤ cs → es ^ (5 / 4 - 25 / 2 * ε) ≤ 1 / 8 →
    12 * (ρ / cb) / (L : ℝ) ^ k ≤ cs / 8 → 3 / 4 * ϖμ ≤ cs / 16 →
    (μN < 0 → 6 * ρ / cb * |μN| ≤ 1 / 2) → 4 * ((L : ℝ) ^ k)⁻¹ ^ 2 ≤ 60 * R ^ 2 * q ^ 2 →
    cs / 2 ≤ cA → Φ2 ≤ 2 → Pc ≤ es ^ (5 / 4 - 12 * ε) + 3 * P₀ → P₀ ≤ ϖμ →
      -(1200 * ρ * C₅ * R ^ 2 * e ^ 2) ≤
        x + (L : ℝ) ^ N * (chamberTunedPair ρ L n 2 ε α κd bE x p0 N e).1 := by
  intro x v q μN w cb C₅ R J ℓ C G S ν ζ B 𝒟 I cA Φ2 Pc he1 hsmall hsm hes hcs he8 h1 h3 hμ hd h8
    hΦ h9 h7
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  have hx0 : 0 < x := inv_pos.2 (pow_pos hL0 i)
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1.le)
  have htn : (Int.log L x⁻¹).toNat = i := toNat_intLog_inv_eq_of_mem_class (by omega)
    ((inv_lt_inv₀ (pow_pos hL0 (i + 1)) (pow_pos hL0 i)).2
      (pow_lt_pow_right₀ hL1 (Nat.lt_succ_self i))) le_rfl
  -- the identification of the native mass and charge with `φ_N(x) η` and `e √η`
  obtain ⟨hmf, hmc, -, hq⟩ := depthMass_add_chamberTunedFlowPair_fst_eq_totalLatticeMass ρ L n 2
    ε α κd bE x p0 ![6, 6 * √2, 6 * √2, 6] hx0 hx1 N he (by rw [htn]; exact hNi)
    (T := n + depthSizeExp L 2 v 0) (K := N + i) (vK := v) (mf := depthMass L x (N + i))
    (mc := (chamberTunedFlowPair L n (n + depthSizeExp L 2 v 0) (N + i) v ε α κd ρ bE x p0 2).1)
    (q := q) (by rw [htn]) rfl (by rw [htn]) rfl rfl rfl
  have hLN : (L : ℝ) ^ (-(N : ℤ)) = ((L : ℝ) ^ N)⁻¹ := by rw [_root_.zpow_neg, _root_.zpow_natCast]
  have hm : μN = (x + (L : ℝ) ^ N * (chamberTunedPair ρ L n 2 ε α κd bE x p0 N e).1) *
      ((L : ℝ) ^ N)⁻¹ := by
    have h1 : (L : ℝ) ^ N * ((L : ℝ) ^ N)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hL0.ne')
    have h2 : μN = x * ((L : ℝ) ^ N)⁻¹ + (chamberTunedPair ρ L n 2 ε α κd bE x p0 N e).1 := by
      simp only [μN]
      rw [hmf, hmc, hLN]
    rw [h2]
    generalize (chamberTunedPair ρ L n 2 ε α κd bE x p0 N e).1 = c1
    linear_combination (-c1) * h1
  have hqe : q ^ 2 = e ^ 2 * ((L : ℝ) ^ N)⁻¹ := by
    rw [hq, mul_pow, Real.sq_sqrt (zpow_nonneg hL0.le _), hLN]
  exact neg_mul_sq_le_of_towerLandauGood L M hL h4 bE hk Ns hN qb hv₀ hp hqb hcut q αχ A c hC₀
    hdiv hmean hcurl hbm hbm1 hμs hε he1 hsmall hr₁ isHermitian_pauli pauli_mul_add_pauli_mul hρ
    hρ1 (inv_pos.2 (pow_pos hL0 N)) μN hm hqe vc hvc hsm hes hcs he8 h1 h3 hμ hd h8 hΦ h9 h7

section TunedMass

open Filter Topology

/-- WEAKER than the print, said first: the frame of
`eventually_exists_chargeCeiling_abs_chamberTunedPair_fst_le` (eventually in the block exponent
`n`, an existential ceiling `ē`, `r = 2`, the step maps truncated). **The native lattice mass of
the tuned pair tends to `0` with the cutoff** (QED3_supplement.tex 4c4750b l.5135,
`𝛍 = φ_N(m) η`, and l.5367, "for large `N` one has `6 ρ c_b⁻¹ |𝛍| ≤ ½`"): at the class top
`x = L^{-i}`, for `e > 0` with `e L^{i/2} ≤ ē`, the lattice mass `μ̂_{N+i} + m_c = x η + m_{0,N}(e)`
of the native law of `P_N(e)` tends to `0` as `N → ∞`. Proof: `|m_{0,N}(e)| ≤ ⅛ (e √η)^{3/4-8ε}`
(eq:rgfl-bare-mass-bound) and `η = L^{-N} → 0`. -/
theorem eventually_exists_chargeCeiling_tendsto_depthMass_add_chamberTunedFlowPair_fst
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α) (p0 : ℝ) (hp0 : 1 ≤ p0) :
    ∀ᶠ n in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → ∀ i : ℕ, e * √((L : ℝ) ^ i) ≤ ē →
      Tendsto (fun N : ℕ ↦ depthMass L ((L : ℝ) ^ i)⁻¹ (N + i) +
        (chamberTunedFlowPair L n (n + depthSizeExp L 2 (-Real.log (e * √((L ^ i : ℕ) : ℝ))) 0)
          (N + i) (-Real.log (e * √((L ^ i : ℕ) : ℝ))) ε α κd ρ bE ((L : ℝ) ^ i)⁻¹ p0 2).1)
        atTop (𝓝 0) := by
  have hL1n : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL1n
  have ha : 0 < 3 / 4 - 8 * ε := by linarith
  filter_upwards [eventually_exists_chargeCeiling_abs_chamberTunedPair_fst_le hρ hρ1 L hL hLfl
    hα0 hα1 bE hbE κd hκd1 hκd2 ε hε hε1 hεα p0 hp0 2 le_rfl] with n hn
  obtain ⟨ē, hē, H⟩ := hn
  refine ⟨min ē (1 / 3), lt_min hē (by norm_num), fun e he i hei ↦ ?_⟩
  have hx0 : (0 : ℝ) < ((L : ℝ) ^ i)⁻¹ := inv_pos.2 (pow_pos hL0 i)
  have hx1 : ((L : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1.le)
  have htn : (Int.log L ((L : ℝ) ^ i)⁻¹⁻¹).toNat = i := toNat_intLog_inv_eq_of_mem_class hL1n
    ((inv_lt_inv₀ (pow_pos hL0 (i + 1)) (pow_pos hL0 i)).2
      (pow_lt_pow_right₀ hL1 (Nat.lt_succ_self i))) le_rfl
  have hLN : ∀ N : ℕ, (L : ℝ) ^ (-(N : ℤ)) = ((L : ℝ) ^ N)⁻¹ := fun N ↦ by
    rw [_root_.zpow_neg, _root_.zpow_natCast]
  have hbd : ∀ᶠ N : ℕ in atTop, ‖depthMass L ((L : ℝ) ^ i)⁻¹ (N + i) +
      (chamberTunedFlowPair L n (n + depthSizeExp L 2 (-Real.log (e * √((L ^ i : ℕ) : ℝ))) 0)
        (N + i) (-Real.log (e * √((L ^ i : ℕ) : ℝ))) ε α κd ρ bE ((L : ℝ) ^ i)⁻¹ p0 2).1‖ ≤
      ((L : ℝ) ^ i)⁻¹ * ((L : ℝ) ^ N)⁻¹ +
        1 / 8 * (e * √(((L : ℝ) ^ N)⁻¹)) ^ (3 / 4 - 8 * ε) := by
    filter_upwards [eventually_ge_atTop 3] with N hN
    obtain ⟨hmf, hmc, -, -⟩ := depthMass_add_chamberTunedFlowPair_fst_eq_totalLatticeMass ρ L n 2
      ε α κd bE ((L : ℝ) ^ i)⁻¹ p0 ![6, 6 * √2, 6 * √2, 6] hx0 hx1 N he (by rw [htn]; omega)
      (T := n + depthSizeExp L 2 (-Real.log (e * √((L ^ i : ℕ) : ℝ))) 0) (K := N + i)
      (vK := -Real.log (e * √((L ^ i : ℕ) : ℝ))) (mf := depthMass L ((L : ℝ) ^ i)⁻¹ (N + i))
      (mc := (chamberTunedFlowPair L n (n + depthSizeExp L 2 (-Real.log (e * √((L ^ i : ℕ) : ℝ)))
        0) (N + i) (-Real.log (e * √((L ^ i : ℕ) : ℝ))) ε α κd ρ bE ((L : ℝ) ^ i)⁻¹ p0 2).1)
      (q := Real.exp (-depthLogCharge L (-Real.log (e * √((L ^ i : ℕ) : ℝ))) (N + i)))
      (by rw [htn]) rfl (by rw [htn]) rfl rfl rfl
    have hm := H (min ē (1 / 3)) (lt_min hē (by norm_num)) (min_le_left _ _) (min_le_right _ _)
      ((L : ℝ) ^ i)⁻¹ hx0 hx1 N e he (by rw [htn, Nat.cast_pow]; exact hei)
    rw [hLN] at hm
    rw [Real.norm_eq_abs, hmf, hmc, hLN]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_of_pos (mul_pos hx0 (inv_pos.2 (pow_pos hL0 N)))).le hm)
  refine squeeze_zero_norm' hbd ?_
  have hη : Tendsto (fun N : ℕ ↦ ((L : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hL1)
  have h1 : Tendsto (fun N : ℕ ↦ ((L : ℝ) ^ i)⁻¹ * ((L : ℝ) ^ N)⁻¹) atTop (𝓝 0) := by
    have h := hη.const_mul ((L : ℝ) ^ i)⁻¹
    rwa [mul_zero] at h
  have hs : Tendsto (fun N : ℕ ↦ e * √(((L : ℝ) ^ N)⁻¹)) atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.tendsto 0).comp hη).const_mul e
    rw [Real.sqrt_zero, mul_zero] at h
    exact h
  have h2 : Tendsto (fun N : ℕ ↦ 1 / 8 * (e * √(((L : ℝ) ^ N)⁻¹)) ^ (3 / 4 - 8 * ε)) atTop
      (𝓝 0) := by
    have hr := ((Real.continuousAt_rpow_const 0 (3 / 4 - 8 * ε) (Or.inr ha.le)).tendsto).comp hs
    rw [Real.zero_rpow ha.ne'] at hr
    have h := hr.const_mul (1 / 8)
    rw [mul_zero] at h
    exact h
  have h := h1.add h2
  rwa [add_zero] at h

/-- WEAKER than the print, said first: the frame of
`eventually_exists_chargeCeiling_tendsto_depthMass_add_chamberTunedFlowPair_fst`. **The mass
clause of Step 10 of Proposition 6.2 at the tuned pair** (QED3_supplement.tex 4c4750b l.5367,
"for large `N` one has `6 ρ c_b⁻¹ |𝛍| ≤ ½`", there from [QEDConstruction, (16.19)]): at the class
top `L^{-i}` and every `e > 0` with `e L^{i/2} ≤ ē`, eventually in the cutoff `N` the native
lattice mass `𝛍` of `P_N(e)` satisfies `6 ρ c_b⁻¹ |𝛍| ≤ ½`, at every sign of `𝛍`; this is the
premise `μN < 0 → 6 ρ c_b⁻¹ |μN| ≤ ½` of `neg_mul_sq_le_chamberTunedPair_of_towerLandauGood`. -/
theorem eventually_exists_chargeCeiling_mul_abs_depthMass_add_chamberTunedFlowPair_fst_le
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α) (p0 : ℝ) (hp0 : 1 ≤ p0) :
    ∀ᶠ n in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → ∀ i : ℕ, e * √((L : ℝ) ^ i) ≤ ē →
      ∀ᶠ N : ℕ in atTop,
        6 * ρ / freeCoercivityConst (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ *
          |depthMass L ((L : ℝ) ^ i)⁻¹ (N + i) +
            (chamberTunedFlowPair L n
              (n + depthSizeExp L 2 (-Real.log (e * √((L ^ i : ℕ) : ℝ))) 0) (N + i)
              (-Real.log (e * √((L ^ i : ℕ) : ℝ))) ε α κd ρ bE ((L : ℝ) ^ i)⁻¹ p0 2).1| ≤
          1 / 2 := by
  have hcb : 0 < freeCoercivityConst (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ :=
    freeCoercivityConst_standard_pos hρ
  filter_upwards [eventually_exists_chargeCeiling_tendsto_depthMass_add_chamberTunedFlowPair_fst
    hρ hρ1 L hL hLfl hα0 hα1 bE hbE κd hκd1 hκd2 ε hε hε1 hεα p0 hp0] with n hn
  obtain ⟨ē, hē, H⟩ := hn
  refine ⟨ē, hē, fun e he i hei ↦ ?_⟩
  have hC : 0 < freeCoercivityConst (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ / (12 * ρ) :=
    div_pos hcb (mul_pos (by norm_num) hρ)
  filter_upwards [Metric.tendsto_nhds.1 (H e he i hei) _ hC] with N hN
  rw [Real.dist_eq, sub_zero] at hN
  have h6 : 6 * ρ * |depthMass L ((L : ℝ) ^ i)⁻¹ (N + i) +
      (chamberTunedFlowPair L n (n + depthSizeExp L 2 (-Real.log (e * √((L ^ i : ℕ) : ℝ))) 0)
        (N + i) (-Real.log (e * √((L ^ i : ℕ) : ℝ))) ε α κd ρ bE ((L : ℝ) ^ i)⁻¹ p0 2).1| ≤
      freeCoercivityConst (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ / 2 := by
    have h := mul_le_mul_of_nonneg_left hN.le (mul_pos (by norm_num : (0 : ℝ) < 6) hρ).le
    calc _ ≤ 6 * ρ * (freeCoercivityConst (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ / (12 * ρ)) := h
      _ = _ := by
        rw [mul_div_assoc', show (12 : ℝ) * ρ = 6 * ρ * 2 by ring,
          mul_div_mul_left _ _ (mul_pos (by norm_num : (0 : ℝ) < 6) hρ).ne']
  rw [div_mul_eq_mul_div, div_le_iff₀ hcb]
  linarith

end TunedMass

end AbelianGauge

/-! ### Witnesses -/

open MeasureTheory in
/-- `goodSet_bounds_of_setIntegral_le` on `Bool` with the point mass at `true`, the
non-constant weight `D = (1, 2)` and `Fψ = FΦ = (1, 0)`, `G = {true}`, `W = 0`, `m = 0`,
`Fc = 0`, `a = b = β = L_k = 1`; every premise is discharged. -/
example := AbelianGauge.goodSet_bounds_of_setIntegral_le (ν := Measure.dirac true)
  (S := Set.univ) (G := {true}) MeasurableSet.univ (MeasurableSet.singleton true)
  (D := fun b : Bool ↦ if b then (1 : ℝ) else 2) (Fc := fun _ ↦ 0)
  (FΦ := fun b : Bool ↦ if b then (1 : ℝ) else 0) (Fψ := fun b : Bool ↦ if b then (1 : ℝ) else 0)
  (W := fun _ ↦ 0) (m := 0) (a := 1) (b := 1) (β := 1) (Lk := 1) zero_le_one zero_le_one
  (fun b ↦ by cases b <;> norm_num) (fun b ↦ by cases b <;> norm_num)
  (fun b ↦ by cases b <;> norm_num) Integrable.of_finite Integrable.of_finite Integrable.of_finite
  (by
    simp only [mul_zero, zero_mul, add_zero, integral_zero, zero_add]
    exact mul_nonneg (by norm_num) (setIntegral_nonneg
      (MeasurableSet.univ.diff (MeasurableSet.singleton true)) fun b _ ↦ by cases b <;> norm_num))
  (ae_of_all _ fun b ↦ by cases b <;> norm_num)

/-! ### Axiom guards -/

/-- info: 'AbelianGauge.goodSet_bounds_of_setIntegral_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.goodSet_bounds_of_setIntegral_le

/-- info: 'AbelianGauge.towerLandauGood_goodSet_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerLandauGood_goodSet_bounds

/-- info: 'AbelianGauge.neg_mul_sq_le_of_towerLandauGood' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.neg_mul_sq_le_of_towerLandauGood

/-- info: 'AbelianGauge.neg_mul_sq_le_chamberTunedPair_of_towerLandauGood' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.neg_mul_sq_le_chamberTunedPair_of_towerLandauGood

/-- info:
'AbelianGauge.eventually_exists_chargeCeiling_tendsto_depthMass_add_chamberTunedFlowPair_fst'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.eventually_exists_chargeCeiling_tendsto_depthMass_add_chamberTunedFlowPair_fst

/-- info:
'AbelianGauge.eventually_exists_chargeCeiling_mul_abs_depthMass_add_chamberTunedFlowPair_fst_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.eventually_exists_chargeCeiling_mul_abs_depthMass_add_chamberTunedFlowPair_fst_le
