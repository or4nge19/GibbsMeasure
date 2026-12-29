/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityNullSet

/-!
# The coarse operator of the photon tower is integrable against the weight `det B`

QED3_supplement.tex l.5144, l.5176-5178 (Proposition 6.2, proof, Step 1): `𝖤^{A'}` is the mean
under the measure proportional to `det B mup`, and `𝖤^{A'} 𝒟` enters (ii); `𝒟` is defined off
the null set `{det B = 0}` only (l.5161), so the mean needs the integrability of `det B · 𝒟`.
Since `𝒟 = b - b² 𝓡 B⁻¹ 𝓡^*` and `det B · B⁻¹` is the adjugate of `B`, the product `det B · 𝒟`
agrees off the singular set with a function which is continuous everywhere. This file proves:

* `AbelianGauge.continuous_det_smul_towerCoarseOperator_rep`: the continuous representative
  `b det B - b² 𝓡 adj(B) 𝓡^*`, in the terminal field and the fluctuations, at every real mass;
* `AbelianGauge.det_smul_towerCoarseOperator_eq`: where `det B` is a unit it is `det B · 𝒟`;
* `AbelianGauge.integrableOn_det_mul_towerCoarseOperator_apply`: every entry of `det B · 𝒟` is
  integrable on the box wherever `det B` is a unit almost everywhere;
* `AbelianGauge.integrableOn_det_mul_towerCoarseOperator_apply_of_constCoeff_ne_zero`: for
  `L > 1` and `ρ ≥ 0`, at every real added mass and terminal field at which the scalar part of
  the density of the tower is nonzero.

The integrability of `‖ψ‖²`, `‖Φ‖²` and `(ψ, ∇^*∇ψ)` against `det B mup` (QED3_supplement.tex
l.4571-4575, through the block `B^+`) is not here.

## References

* QED3_supplement.tex: Proposition 6.2, proof, Step 1 (l.5139-5184); Theorem 5.16, proof, Step 6
  (l.4559-4575).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

open Extraction

section Weighted

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The continuous representative of `det B · 𝒟`**: `b_k det B - b_k² 𝓡 adj(B) 𝓡^*` is
jointly continuous in the terminal field and the link fluctuations, at every depth and every
real mass, with no invertibility. -/
theorem continuous_det_smul_towerCoarseOperator_rep (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ) :
    Continuous fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) × TowerFluct (Fin 3) L N k ↦
      ((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ) •
          ((towerBlockedOperator L γ w ρ k N q αχ m p.1 p.2).det •
            (1 : Matrix ((Fin 3 → ZMod N) × s) ((Fin 3 → ZMod N) × s) ℂ)) -
        ((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ) ^ 2 •
          (blockAverageUnits (s := s)
            (fun v : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
              towerBlockMap L k N v.1)
            (fun v ↦ towerSitePhase L k N q αχ p.1 p.2 v.1) *
            (towerBlockedOperator L γ w ρ k N q αχ m p.1 p.2).adjugate *
          blockLiftUnits (s := s)
            (fun v : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
              towerBlockMap L k N v.1)
            (fun v ↦ towerSitePhase L k N q αχ p.1 p.2 v.1)) := by
  have hB := continuous_towerBlockedOperator L γ w ρ k N q αχ m
  obtain ⟨hQ, hQ'⟩ := continuousOn_blockAverageUnits_blockLiftUnits (s := s) (n := 2)
    (S := Set.univ) (towerBlockMap L k N)
    (ψ := fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) × TowerFluct (Fin 3) L N k ↦
      towerSitePhase L k N q αχ p.1 p.2)
    (fun x ↦ (continuous_coe_towerSitePhase L k N q αχ x).continuousOn)
  exact ((hB.matrix_det.smul continuous_const).const_smul
    (((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ))).sub
    ((((continuousOn_univ.1 hQ).matrix_mul hB.matrix_adjugate).matrix_mul
      (continuousOn_univ.1 hQ')).const_smul (((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ) ^ 2))

/-- **Where `det B` is a unit, `det B · 𝒟 = b_k det B - b_k² 𝓡 adj(B) 𝓡^*`**
(QED3_supplement.tex l.4444-4447, `𝒟 = b - b² 𝓡 B⁻¹ 𝓡^*`): at every depth, real mass, terminal
field and fluctuation. -/
theorem det_smul_towerCoarseOperator_eq (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (hB : IsUnit (towerBlockedOperator L γ w ρ k N q αχ m A ζ).det) :
    (towerBlockedOperator L γ w ρ k N q αχ m A ζ).det •
        towerCoarseOperator L γ w ρ k N q αχ m A ζ =
      ((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ) •
          ((towerBlockedOperator L γ w ρ k N q αχ m A ζ).det •
            (1 : Matrix ((Fin 3 → ZMod N) × s) ((Fin 3 → ZMod N) × s) ℂ)) -
        ((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ) ^ 2 •
          (blockAverageUnits (s := s)
            (fun v : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
              towerBlockMap L k N v.1)
            (fun v ↦ towerSitePhase L k N q αχ A ζ v.1) *
            (towerBlockedOperator L γ w ρ k N q αχ m A ζ).adjugate *
          blockLiftUnits (s := s)
            (fun v : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
              towerBlockMap L k N v.1)
            (fun v ↦ towerSitePhase L k N q αχ A ζ v.1)) := by
  have hadj : (towerBlockedOperator L γ w ρ k N q αχ m A ζ).adjugate =
      (towerBlockedOperator L γ w ρ k N q αχ m A ζ).det •
        (towerBlockedOperator L γ w ρ k N q αχ m A ζ)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hB, one_smul]
  rw [hadj, towerCoarseOperator_eq, ChamberDirac.terminalCoarseMaps_eq,
    ← towerBlockedOperator_eq, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
    smul_comm _ (((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ)),
    smul_comm _ (((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ) ^ 2)]

/-- **Every entry of `det B · 𝒟` is integrable on the box** (QED3_supplement.tex l.5144,
l.5176-5178: the mean `𝖤^{A'} 𝒟` under the measure proportional to `det B mup`): at every
depth, real mass, terminal field and radii at which `det B(A, E z)` is a unit for almost every
`z` of the box, for every spin family, weights and `ρ`. -/
theorem integrableOn_det_mul_towerCoarseOperator_apply {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (qb : Fin k → ℝ)
    (hae : ∀ᵐ z ∂((Measure.pi fun _ ↦ gaussianReal 0 1).restrict
        (towerBox (Fin 3) L (κ := κb) k N qb)),
      IsUnit (towerBlockedOperator L γ w ρ k N q αχ m A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩)).det)
    (a c : (Fin 3 → ZMod N) × s) :
    IntegrableOn (fun z : TowerBasisIndex (Fin 3) L κb N k → ℝ ↦
      (towerBlockedOperator L γ w ρ k N q αχ m A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩)).det *
        towerCoarseOperator L γ w ρ k N q αχ m A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩) a c)
      (towerBox (Fin 3) L (κ := κb) k N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hfl : Continuous fun z : TowerBasisIndex (Fin 3) L κb N k → ℝ ↦
      ((A, fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩) :
        (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) × TowerFluct (Fin 3) L N k) :=
    continuous_const.prodMk (continuous_pi fun i ↦ continuous_pi fun l ↦
      (continuous_apply (⟨i, l⟩ : TowerFluctCoord (Fin 3) L N k)).comp
        (continuous_towerFluctOfBasis bE k N))
  have hF := ((continuous_det_smul_towerCoarseOperator_rep L γ w ρ k N q αχ m).comp
    hfl).matrix_elem a c
  have hK : IsCompact (towerBox (Fin 3) L (κ := κb) k N qb) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine Integrable.congr (hF.continuousOn.integrableOn_compact hK) (hae.mono fun z hz ↦ ?_)
  have h := congrFun (congrFun (det_smul_towerCoarseOperator_eq L γ w ρ k N q αχ m A _ hz) a) c
  exact h.symm

end Weighted

section Tuned

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ)

/-- **`det B · 𝒟` is integrable on the box wherever the scalar part of the density is nonzero**
(QED3_supplement.tex l.5144, l.5162, l.5176-5178): for `L > 1` and `ρ ≥ 0`, at every real added
mass and terminal field at which `𝓕(A; 0) ≠ 0`, every entry of `det B · 𝒟` at the lattice mass
`μ + m` is integrable on the box; so the mean of `𝒟` under the normalised measure proportional
to `det B mup` is a Bochner integral. -/
theorem integrableOn_det_mul_towerCoarseOperator_apply_of_constCoeff_ne_zero (hL : 1 < L)
    (hρ : 0 ≤ ρ) (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hF : constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0)
    (a c : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) :
    IntegrableOn (fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦
      (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det *
        towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩) a c)
      (towerBox (Fin 3) L (κ := κb) (j + 1) N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
  integrableOn_det_mul_towerCoarseOperator_apply L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE
    (j + 1) N q αχ (μ + m) A qb
    (ae_isUnit_det_towerBlockedOperator_of_constCoeff_ne_zero L bE ρ q αχ μ εv hL hρ m j N qb A
      hF) a c

end Tuned

/-- WITNESS (the hypothesis of the weighted integrability): at a positive lattice mass `det B`
is a unit everywhere, so every entry of `det B · 𝒟` is integrable on the box. -/
example (L : ℕ) [NeZero L] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L)
    (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m) (j N : ℕ) [NeZero N]
    (qb : Fin (j + 1) → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (a c : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) :
    IntegrableOn (fun z : TowerBasisIndex (Fin 3) L κ N (j + 1) → ℝ ↦
      (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ m A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L b (j + 1) N z ⟨i, l⟩)).det *
        towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ m A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L b (j + 1) N z ⟨i, l⟩) a c)
      (towerBox (Fin 3) L (κ := κ) (j + 1) N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
  integrableOn_det_mul_towerCoarseOperator_apply L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ b
    (j + 1) N q αχ m A qb (Filter.Eventually.of_forall fun _ ↦
      (isUnit_det_towerBlockedOperator_and_towerCoarseOperator_chamberGamma_standard L hρ hL
        (k := j + 1) (Nat.succ_le_succ (Nat.zero_le j)) N q αχ hm A _).1) a c

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.continuous_det_smul_towerCoarseOperator_rep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.continuous_det_smul_towerCoarseOperator_rep

/-- info:
'AbelianGauge.det_smul_towerCoarseOperator_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.det_smul_towerCoarseOperator_eq

/-- info:
'AbelianGauge.integrableOn_det_mul_towerCoarseOperator_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.integrableOn_det_mul_towerCoarseOperator_apply

/-- info:
'AbelianGauge.integrableOn_det_mul_towerCoarseOperator_apply_of_constCoeff_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.integrableOn_det_mul_towerCoarseOperator_apply_of_constCoeff_ne_zero
