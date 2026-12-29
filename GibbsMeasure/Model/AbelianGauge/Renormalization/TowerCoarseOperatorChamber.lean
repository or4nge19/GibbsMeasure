/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerBlockedDeterminant

/-!
# The photon tower at the chamber spin matrices and the standard weights

The chamber spin matrices `γ_μ = diag(σ_μ, -σ_μ)` (QED3.tex l.744) are a Hermitian family of
doubled spins, and the standard weights `(6, 6√2, 6√2, 6)` (QED3.tex l.731–734) are positive and
balance the bond directions (`∑ᵢ wᵢ nᵢ = 0`, QED3.tex l.770). So the statements on the coarse
operator of the photon tower hold at these data for every Wilson parameter `ρ ≥ 0`, in particular
for `0 < ρ < 1` (QED3_supplement.tex l.4412, "Let `0 < ρ < 1`, let the weights be standard").
This file owns, at `chamberGamma` and `![6, 6 * √2, 6 * √2, 6]`:

* `AbelianGauge.chamberGamma_eq_fromBlocks`: the chamber spin matrices are the doubled Pauli
  matrices;
* `AbelianGauge.towerCoarseOperator_chamberGamma_standard_zero`: at zero fluctuation the coarse
  operator of the tower is the level-`k` coarse operator, for every terminal field;
* `AbelianGauge.towerCoarseOperator_chamberGamma_standard_zero_mulVec_towerConstantMode` and
  `…_pi`: the constant-mode relation `D_{k⋆}(Ω) Ψ_u = d_⋆ Ψ_u` (QED3_supplement.tex
  l.4577–4580);
* `AbelianGauge.isUnit_det_towerBlockedOperator_and_towerCoarseOperator_chamberGamma_standard`,
  `AbelianGauge.towerCoarseOperator_chamberGamma_standard_succ`: invertibility and the step of
  the tower at a positive lattice mass, with no invertibility premise;
* `AbelianGauge.det_towerBlockedOperator_chamberGamma_standard_pos`: `det B(ζ) > 0` at a positive
  lattice mass (QED3_supplement.tex l.4458–4460, l.4562–4568).

## References

* QED3.tex: the standard weights (l.731–734), the spin matrices (l.744), the balance of the
  standard weights (l.770).
* QED3_supplement.tex: Theorem 5.16 (l.4410–4466) and its proof, Steps 1–7 (l.4493–4580).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian
  AffineSignedPerm CubicalCell
open scoped ComplexOrder

namespace AbelianGauge

open Extraction

section ChamberData

/-- **The chamber spin matrices are the doubled Pauli matrices** (QED3.tex l.744,
`γ_μ = diag(σ_μ, -σ_μ)`): the form of the spin family for which the blocked determinant of the
tower is a squared modulus. -/
theorem chamberGamma_eq_fromBlocks :
    chamberGamma = fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ) :=
  rfl

variable (L : ℕ) [NeZero L]

/-- **The coarse operator of the tower at zero fluctuation, at the chamber spin matrices and the
standard weights** (QED3_supplement.tex l.4444–4447 at `ζ = 0`, l.4652–4659): it is the level-`k`
coarse operator at the photon field of the terminal field and the boundary character, for every
terminal field, every Wilson parameter and every lattice mass. -/
theorem towerCoarseOperator_chamberGamma_standard_zero (ρ : ℝ) (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A 0 =
      coarseOperatorC (n := 2) (ZMod.torusCast (towerSize L N k)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (towerBlockMap L k N) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
        (linkPhaseC q (chamberPhotonField L k N (towerSize_eq k) A +
          chamberSeamField (towerSize L N k) αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N (towerSize_eq k) A +
          chamberSeamField (towerSize L N k) αχ)) :=
  towerCoarseOperator_zero L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    sum_smul_bondDirection_standard k N q αχ m A

/-- **The constant-mode relation at the chamber spin matrices and the standard weights**
(QED3_supplement.tex l.4577–4580, `D_{k⋆}(Ω) Ψ_u = d_⋆ Ψ_u`, `d = (b⁻¹ + μ⁻¹)⁻¹`, l.4424): for
`ρ ≥ 0`, `L > 1`, `k ≥ 1`, a nonzero charge, a positive lattice mass and holonomies `θ` with
`θ_ν + q α_χ{ν} ∈ 2πℤ` in every direction, the coarse operator of the tower at zero fluctuation
and the constant terminal field `θ / (q N)` sends the constant mode to `b_k μ / (μ + b_k)` times
itself, `μ = L^k m`. -/
theorem towerCoarseOperator_chamberGamma_standard_zero_mulVec_towerConstantMode {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] {q : ℝ} (hq : q ≠ 0)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m) (θ : Fin 3 → ℝ)
    (hθ : ∀ ν, ∃ n : ℤ, θ ν + q * αχ (Set.powersetCard.ofCard (Finset.card_singleton ν)) =
      2 * Real.pi * n) (u : Fin 2 ⊕ Fin 2 → ℂ) :
    towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m
        (fun l ↦ θ l.dir / (q * N)) 0 *ᵥ towerConstantMode N θ u =
      ((blockPenaltyCoeff L k * ((L : ℝ) ^ k * m) /
        ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) : ℝ) : ℂ) • towerConstantMode N θ u :=
  towerCoarseOperator_zero_mulVec_towerConstantMode L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun μ ↦ (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg)
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ hL hk N hq αχ hm θ
    hθ u

/-- **The constant-mode relation at the antiperiodic data, the chamber spin matrices and the
standard weights** (QED3_supplement.tex l.4437, l.4455, l.4577–4580): at zero fluctuation, the
constant terminal field `Ω = π / (q N)` (`q Ω_ν N = π`) and the antiperiodic boundary character
`α_χ = π / q`, the coarse operator of the tower sends the constant mode `e^{-i π ∑_ν y_ν / N} u`
to `b_k μ / (μ + b_k)` times itself, `μ = L^k m`. -/
theorem towerCoarseOperator_chamberGamma_standard_zero_mulVec_towerConstantMode_pi {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] {q : ℝ} (hq : q ≠ 0)
    {m : ℝ} (hm : 0 < m) (u : Fin 2 ⊕ Fin 2 → ℂ) :
    towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q (fun _ ↦ Real.pi / q)
        m (fun _ ↦ Real.pi / (q * N)) 0 *ᵥ towerConstantMode N (fun _ ↦ Real.pi) u =
      ((blockPenaltyCoeff L k * ((L : ℝ) ^ k * m) /
        ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) : ℝ) : ℂ) •
          towerConstantMode N (fun _ ↦ Real.pi) u :=
  towerCoarseOperator_zero_mulVec_towerConstantMode_pi L chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ
    (fun μ ↦ (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg)
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ hL hk N hq hm u

/-- **The blocked and the coarse operator of the tower are invertible at a positive lattice
mass, at the chamber spin matrices and the standard weights** (QED3_supplement.tex l.4444–4447,
l.4517–4531): for `ρ ≥ 0`, `L > 1`, `k ≥ 1`, at every charge, boundary character, terminal field
and fluctuation. -/
theorem isUnit_det_towerBlockedOperator_and_towerCoarseOperator_chamberGamma_standard {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    IsUnit (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A
        ζ).det ∧
      IsUnit (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A
        ζ).det :=
  isUnit_det_towerBlockedOperator_and_towerCoarseOperator L chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ
    (fun μ ↦ (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg)
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ hL hk N q αχ hm A ζ

/-- **The step of the tower at a positive lattice mass, at the chamber spin matrices and the
standard weights** (QED3_supplement.tex l.4507–4515,
`𝒟_{j+1} = L [b_L - b_L² R_j G_j⁻¹ R_j^*]`, with l.4517–4531): for `ρ ≥ 0`, `L > 1`, `k ≥ 1`
and a positive lattice mass, at every terminal field and every fluctuation, with no
invertibility premise. -/
theorem towerCoarseOperator_chamberGamma_standard_succ {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L)
    {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    {m : ℝ} (hm : 0 < m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : TowerFluct (Fin 3) L N (k + 1)) :
    towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (k + 1) N q αχ m A ζ =
      ((L : ℝ) : ℂ) • ChamberDirac.terminalCoarseMaps
        (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k (L * N) q αχ m
          (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
          (towerStepPhase L k N q αχ A))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
          (towerStepPhase L k N q αχ A))
        (1 / (L : ℝ)) :=
  towerCoarseOperator_succ_of_pos L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun μ ↦ (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg)
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ hL hk N q αχ hm A ζ

/-- **The blocked determinant of the tower is positive at a positive lattice mass, at the
chamber spin matrices and the standard weights** (QED3_supplement.tex l.4458–4460,
l.4562–4568, `det B = |det B⁺|² ≥ 0`): for `ρ ≥ 0`, `L > 1`, `k ≥ 1`, `det B(ζ)` is a positive
real number at every charge, boundary character, terminal field and fluctuation. -/
theorem det_towerBlockedOperator_chamberGamma_standard_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L)
    {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    {m : ℝ} (hm : 0 < m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : TowerFluct (Fin 3) L N k) :
    0 < (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A ζ).det :=
  det_towerBlockedOperator_pos L isHermitian_pauli (fun i ↦ (standardWeights_pos i).le)
    sum_smul_bondDirection_standard hρ hL hk N q αχ hm A ζ

end ChamberData

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.towerCoarseOperator_chamberGamma_standard_zero_mulVec_towerConstantMode_pi'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.towerCoarseOperator_chamberGamma_standard_zero_mulVec_towerConstantMode_pi

/-- info:
'AbelianGauge.towerCoarseOperator_chamberGamma_standard_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerCoarseOperator_chamberGamma_standard_succ

/-- info:
'AbelianGauge.det_towerBlockedOperator_chamberGamma_standard_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.det_towerBlockedOperator_chamberGamma_standard_pos
