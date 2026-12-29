/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroPairTransport

/-!
# `ev = ev' S_L` at level zero

QED3.tex 31a47c5 thm:rgnl-current-step at `k = 0` (l.12730–12741), proof l.12831–12832: "Finally
`ev = ev' S_L`, where `ev'` inserts the outgoing fields", with `ev` of l.12761–12762 (old
generators to `ψ^{0,#}`), `H_0 = 1` (l.10435–10438, l.10501–10502) and the scalings
l.10863–10874. The level-zero exponent of the step evaluates the activity legs at the identity
field map and then substitutes `L⁻¹ pairMap (b_L F_0⁻¹ 𝒜_0♯)ᵀ (b_L (F_0ᵀ)⁻¹ 𝒜_0♯(χ⁻¹))ᵀ`; this
file identifies that composite with the outgoing evaluation after the block scaling.

* `AbelianGauge.smul_pairMap_transpose_comp_pairMap_evalMatrix_one`: the substitution
  `c • pairMap Hᵀ H̄ᵀ` after the evaluation at the identity field map is `c` times the evaluation
  at `H`, `H̄`.
* `AbelianGauge.smul_pairMap_terminalFieldMaps_comp_pairMap_evalMatrix_one_levelZero`: the
  level-zero evaluation in mean-field form (`H_1(B)`, `H̄_1(B)`, quotients
  `chamberPairQuotient L 0`), for every connection `B`.
* `AbelianGauge.comp_pairMap_evalMatrix_one_eq_comp_chamberLegScaling_levelZero`: at the data of
  the step, the level-zero evaluation is `ev' ∘ S_L`
  (`pairMap_evalMatrix_meanFieldC_comp_chamberLegScaling_chamberStep` at `k = 0`).
* `AbelianGauge.connectionScale_fst_add_snd_add_chamberSeamField_levelZero`: the scaled outgoing
  pair of the step plus the seam is the background of the step.

## References

* QED3.tex 31a47c5: l.10435–10438, l.10444–10454, l.10467–10486, l.10501–10502, l.10622–10629,
  l.10863–10874, l.12761–12762, l.12831–12832.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction

section Generic

/-- **The evaluation at field maps after the evaluation at the identity field map** (QED3.tex
31a47c5 l.12761–12762, `ev` sends the old generators to `ψ^{0,#} = H^#(B) Ψ^c`, with `H_0 = 1`,
l.10501–10502): for every scalar `c`, field maps `H`, `H̄` and quotient matrices `δ`, `δ̄`, the
substitution `c • pairMap Hᵀ H̄ᵀ` after the evaluation `pairMap (evalMatrix 1 δ) (evalMatrix 1 δ̄)`
at the identity field map is `c` times the evaluation `pairMap (evalMatrix H δ) (evalMatrix H̄ δ̄)`
at `H`, `H̄` (`pairMap_comp_pairMap`, `transpose_mul_evalMatrix`). -/
theorem smul_pairMap_transpose_comp_pairMap_evalMatrix_one {C Q V : Type*} [Fintype C]
    [DecidableEq C] [LinearOrder C] [Fintype Q] [LinearOrder (C ⊕ Q)] [Finite V]
    [LinearOrder V] (c : ℂ) (H Hb : Matrix C V ℂ) (δ δb : Matrix Q C ℂ) :
    (c • pairMap Hᵀ Hbᵀ) ∘ₗ pairMap (evalMatrix (1 : Matrix C C ℂ) δ) (evalMatrix 1 δb) =
      c • pairMap (evalMatrix H δ) (evalMatrix Hb δb) := by
  rw [LinearMap.smul_comp, pairMap_comp_pairMap, transpose_mul_evalMatrix,
    transpose_mul_evalMatrix, Matrix.one_mul, Matrix.one_mul]


end Generic

section LevelZero

variable (L : ℕ) [NeZero L]

/-- **The level-zero evaluation in mean-field form** (QED3.tex 31a47c5 l.12761–12762 at `k = 0`
with eq:rg-step-coarse-scaling l.10470–10471, `b_L Γ_0 𝒜_0♯ = H_1`, and its barred companion
eq:rg-step-induced-fields l.10483–10486; the Hölder quotients l.10622–10629 at `η_0 = 1`): on the
level-zero torus, for every complex connection `B`, the evaluation of the level-zero activity legs
in the level-zero exponent, `L⁻¹ pairMap (b_L F_0⁻¹ 𝒜_0♯)ᵀ (b_L (F_0ᵀ)⁻¹ 𝒜_0♯(χ⁻¹))ᵀ` after the
evaluation at the identity field map with the level-zero quotients of `±B`, is `L⁻¹` times the
evaluation at the level-one mean fields `H_1(B)`, `H̄_1(B)` with the quotients
`chamberPairQuotient L 0` of `±B`. A THEOREM WITHOUT PREMISE
(`terminalFieldMaps_levelZero_eq_meanFieldC`, `terminalFieldMaps_levelZero_eq_barMeanFieldC`,
`chamberPairQuotient_level_zero`). -/
theorem smul_pairMap_terminalFieldMaps_comp_pairMap_evalMatrix_one_levelZero (N : ℕ) [NeZero N]
    {T : ℕ} [NeZero T] (hL : 1 < L) (h₀ : T = L * N) (hT : T = L ^ 0 * (L * N))
    (h : T = L ^ (0 + 1) * N) {sc : ℕ} [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ μ q α : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (1 / (L : ℝ)))ᵀ
        (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ (linkPhaseC q B) i +
          (μ : ℂ) • 1)ᵀ
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        (1 / (L : ℝ)))ᵀ) ∘ₗ
      pairMap (evalMatrix (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair T sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q B y.1.1.1 y.1.2.1)))
        (evalMatrix (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair T sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (-B) y.1.1.1 y.1.2.1))) =
      (L : ℂ)⁻¹ • pairMap (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast h x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (0 + 1)) (L * μ) (linkPhaseC q B) (chamberSitePhase L (0 + 1) q B))
          (chamberPairQuotient L 0 sc q α B))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast h x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (0 + 1)) (L * μ) (linkPhaseC q B) (chamberSitePhase L (0 + 1) q B))
          (chamberPairQuotient L 0 sc q α (-B))) := by
  rw [terminalFieldMaps_levelZero_eq_meanFieldC L N hL h₀ hT h γ w ρ μ q B,
    terminalFieldMaps_levelZero_eq_barMeanFieldC L N hL h₀ hT h γ w ρ μ q B,
    chamberPairQuotient_level_zero L sc q α B, chamberPairQuotient_level_zero L sc q α (-B),
    smul_pairMap_transpose_comp_pairMap_evalMatrix_one]

/-- **`ev = ev' S_L` at level zero** (QED3.tex 31a47c5 l.12831–12832 at `k = 0`: "Finally
`ev = ev' S_L`, where `ev'` inserts the outgoing fields"; `ev` of l.12761–12762 with `H_0 = 1`;
the scalings l.10863–10874): at the data of the level-zero step — the background
`B = L^{1/2} H_1^ph A' + 𝒞'_L + A_χ` of `(ℤ/L^0 (L N))³` (bound by `hB`) and the outgoing
connection `B' = H_1^ph A' + 𝒞' + A_{χ'}` of `(ℤ/L L^0 N)³` (bound by `hB'`) — the map `φ` of the
level-zero exponent (`L⁻¹ pairMap (b_L F_0⁻¹ 𝒜_0♯)ᵀ (b_L (F_0ᵀ)⁻¹ 𝒜_0♯(χ⁻¹))ᵀ`, bound by `hφ`)
after the level-zero evaluation of the activity legs (identity field map, quotients of `±B` at
`q`) is the outgoing evaluation `ev'` (the level-one mean fields `H_1(B')`, `H̄_1(B')` of the
output density at the charge `L^{1/2} q`, mass `L μ`, with the quotients
`chamberPairQuotient L 1` of `±B'`) after the block scaling `S_L = chamberLegScaling`, at every
pair of cutoffs `sc ≤ sc'`. A THEOREM WITHOUT PREMISE: the level-zero mean-field form
(`smul_pairMap_terminalFieldMaps_comp_pairMap_evalMatrix_one_levelZero`) and
`pairMap_evalMatrix_meanFieldC_comp_chamberLegScaling_chamberStep` at `k = 0`. -/
theorem comp_pairMap_evalMatrix_one_eq_comp_chamberLegScaling_levelZero (N : ℕ) [NeZero N]
    (hL : 1 < L) {sc sc' : ℕ} [LinearOrder (ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * N)) sc (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * N) sc' (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    (hT : L ^ 0 * (L * N) = L * L ^ 0 * N) (hsc : sc ≤ sc')
    (hT' : L * L ^ 0 * N = L ^ (0 + 1) * N) (h₀ : L ^ 0 * (L * N) = L * N)
    (h : L ^ 0 * (L * N) = L ^ (0 + 1) * N)
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ μ q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * N)) (Fin 3) → ℂ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) N h A' +
      (connectionScale L (L ^ 0) N (C', 0)).1 + chamberSeamField (L ^ 0 * (L * N)) αχ)
    (B' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * N)) (Fin 3) → ℂ)
    (hB' : B' = chamberPhotonField L (0 + 1) N hT' A' + C' +
      chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))
    (φ : ((ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
    (hφ : φ =
      ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) γ w ρ (linkPhaseC q B) i +
          (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (1 / (L : ℝ)))ᵀ
        (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) γ w ρ (linkPhaseC q B) i +
          (μ : ℂ) • 1)ᵀ
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        (1 / (L : ℝ)))ᵀ)) :
    φ ∘ₗ pairMap (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * N)) sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q B y.1.1.1 y.1.2.1)))
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * N)) sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (-B) y.1.1.1 y.1.2.1))) =
      pairMap (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L * L ^ 0 * N)) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast hT' x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (0 + 1)) (L * μ) (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) B')
          (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) B'))
          (chamberPairQuotient L (0 + 1) sc' ((L : ℝ) ^ (1 / 2 : ℝ) * q) α B'))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L * L ^ 0 * N)) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast hT' x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (0 + 1)) (L * μ) (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) B')
          (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) B'))
          (chamberPairQuotient L (0 + 1) sc' ((L : ℝ) ^ (1 / 2 : ℝ) * q) α (-B'))) ∘ₗ
        chamberLegScaling hT hsc (L : ℝ) α := by
  subst hφ hB'
  rw [smul_pairMap_terminalFieldMaps_comp_pairMap_evalMatrix_one_levelZero L N hL h₀ rfl h γ w ρ μ
    q α B]
  subst hB
  exact (pairMap_evalMatrix_meanFieldC_comp_chamberLegScaling_chamberStep L 0 N hT hsc hT' h γ w ρ
    _ _ _ q α αχ A' C').symm

/-- **The scaled outgoing pair of the level-zero step sums to its background** (QED3.tex 31a47c5
eq:rg-connection-scaling l.10444–10454 at `k = 0`, with l.12746: `B = A + 𝒞`, `A = 𝒜'_L`): for the
outgoing pair `ζ = (H_1^ph A', 𝒞')` of `(ℤ/L L^0 N)³` and its scaling
`ζ_L = connectionScale L (L^0) N ζ`, `ζ_L.1 + ζ_L.2 + A_χ` is the background
`L^{1/2} H_1^ph A' + 𝒞'_L + A_χ` of the level-zero step
(`connectionScale_chamberPhotonField_fst`). -/
theorem connectionScale_fst_add_snd_add_chamberSeamField_levelZero (N : ℕ) [NeZero N]
    (hT' : L * L ^ 0 * N = L ^ (0 + 1) * N) (h : L ^ 0 * (L * N) = L ^ (0 + 1) * N)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * N)) (Fin 3) → ℂ) :
    (connectionScale L (L ^ 0) N (chamberPhotonField L (0 + 1) N hT' A', C')).1 +
        (connectionScale L (L ^ 0) N (chamberPhotonField L (0 + 1) N hT' A', C')).2 +
        chamberSeamField (L ^ 0 * (L * N)) αχ =
      (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) N h A' +
        (connectionScale L (L ^ 0) N (C', 0)).1 + chamberSeamField (L ^ 0 * (L * N)) αχ := by
  rw [connectionScale_chamberPhotonField_fst L 0 N hT' h A' C',
    show (connectionScale L (L ^ 0) N (chamberPhotonField L (0 + 1) N hT' A', C')).2 =
      (connectionScale L (L ^ 0) N (C', 0)).1 from rfl]

end LevelZero

end AbelianGauge
