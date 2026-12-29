/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerLevelIntegration
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepPhaseContinuous
public import GibbsMeasure.Model.AbelianGauge.Renormalization.BlockedOperatorContinuous
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianFormContinuous

/-!
# The operators of the photon tower are continuous in the terminal field and the fluctuation

The site phases, the fine link field, the blocked operator `B` and the coarse operator `𝒟` of
the photon tower depend continuously on the pair (terminal field, link fluctuations): the tower
field is linear in the pair, the phases of every averaging map are exponentials of linear
functionals of the terminal field of its level, and `𝒟` is a rational function of the phases
whose denominator is `det B`. This file owns, for every depth `k`:

* `AbelianGauge.continuous_coe_towerStepPhase`: the phases of the top averaging map are
  continuous in the terminal field;
* `AbelianGauge.continuous_towerSubData`, `AbelianGauge.continuous_towerField_uncurry`,
  `AbelianGauge.continuous_coe_towerSitePhase`,
  `AbelianGauge.continuous_towerSeamLinkField_apply`: the data of the sub-tower, the tower
  field, the site phases and the fine link field are jointly continuous;
* `AbelianGauge.continuous_towerBlockedOperator`,
  `AbelianGauge.continuous_det_towerBlockedOperator`: `B` and `det B` are jointly continuous,
  at every real mass;
* `AbelianGauge.continuousOn_towerCoarseOperator`: `𝒟` is jointly continuous on `{det B ≠ 0}`;
  `AbelianGauge.continuous_towerCoarseOperator_of_pos`: everywhere at a positive lattice mass;
* `AbelianGauge.continuousOn_det_smul_exp_gaussianFormEven_towerCoarseOperator`: the integrand
  of the mixture, `det B · exp(-⟨Ψ̄, 𝒟 Ψ⟩)` in the even Grassmann algebra, is jointly continuous
  on `{det B ≠ 0}`; `…_of_pos`: everywhere at a positive lattice mass;
  `…_towerFluctOfBasis`: the same in the basis coordinates of the fluctuation, the variables of
  the box integral.

The last statement is the continuity that the integral over the box of the tower uses
(`LatticeGauge.Abelian.setIntegral_towerBox_succ_of_continuousOn`): in the pair, so that it
holds along `z₀ ↦ A^min(A) + Sq E₀ z₀`, the terminal field of the sub-tower.

## References

* QED3_supplement.tex: Theorem 5.16 (a) and its proof, Steps 1–6 (l.4493–4576).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ExteriorAlgebra LatticeGauge LatticeGauge.Abelian
  AffineSignedPerm CubicalCell

namespace AbelianGauge

section Phases

variable (L : ℕ) [NeZero L]

/-- **The phases of the top averaging map of a tower are continuous in the terminal field**
(`towerStepPhase`: the block phases of the step divided by its outgoing phases). -/
theorem continuous_coe_towerStepPhase (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (y : Fin 3 → ZMod (L * N)) :
    Continuous fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      ((towerStepPhase L k N q αχ A y : ℂˣ) : ℂ) := by
  have hs : Continuous fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      (towerCurlScale L (Fin 3) (k + 1))⁻¹ • A := continuous_const_smul _
  have h1 : Continuous fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      ((chamberStepBlockPhase L k N (q * towerCurlScale L (Fin 3) k)
        ((towerCurlScale L (Fin 3) k)⁻¹ • αχ) ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) 0 y :
          ℂˣ) : ℂ) :=
    (continuous_coe_chamberStepBlockPhase L k N _ _ 0 y).comp hs
  have h2 : Continuous fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      ((chamberStepOutgoingPhase L k N (q * towerCurlScale L (Fin 3) k)
        ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) (torusBlockIndex L N y) : ℂˣ) : ℂ) :=
    (continuous_coe_chamberStepOutgoingPhase L k N _ _).comp hs
  have h3 : Continuous fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      (((chamberStepOutgoingPhase L k N (q * towerCurlScale L (Fin 3) k)
        ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) (torusBlockIndex L N y) : ℂˣ) : ℂ))⁻¹ :=
    h2.inv₀ fun A ↦ Units.ne_zero _
  simp only [towerStepPhase, Units.val_mul, Units.val_inv_eq_inv_val]
  exact h1.mul h3

/-- **The data of the sub-tower are continuous**: the terminal field `A^min(A) + Sq ζ₀` and the
remaining fluctuations of the tower of `k` steps above `(ℤ/L N)³`, as a function of the terminal
field and the fluctuations of the tower of `k + 1` steps above `(ℤ/N)³`. -/
theorem continuous_towerSubData (k N : ℕ) [NeZero N] :
    Continuous fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
        TowerFluct (Fin 3) L N (k + 1) ↦
      ((blockMinimizer L N k p.1 + sliceSqrt (Fin 3) L N k *ᵥ p.2.head, p.2.tail) :
        (LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℝ) × TowerFluct (Fin 3) L (L * N) k) := by
  have h1 : Continuous fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
      TowerFluct (Fin 3) L N (k + 1) ↦ blockMinimizer L N k p.1 :=
    (LinearMap.continuous_of_finiteDimensional (blockMinimizer L N k)).comp continuous_fst
  have h2 : Continuous fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
      TowerFluct (Fin 3) L N (k + 1) ↦ sliceSqrt (Fin 3) L N k *ᵥ p.2.head :=
    continuous_const.matrix_mulVec ((continuous_apply (0 : Fin (k + 1))).comp continuous_snd)
  have h3 : Continuous fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
      TowerFluct (Fin 3) L N (k + 1) ↦ p.2.tail :=
    continuous_pi fun i ↦ (LinearMap.continuous_of_finiteDimensional
      (linkTransport (ι := Fin 3) (towerSize_succ' (L := L) (N := N) (i + 1))).toLinearMap).comp
        ((continuous_apply i.succ).comp continuous_snd)
  exact (h1.add h2).prodMk h3

/-- **The tower field is jointly continuous** in the terminal field and the link fluctuations. -/
theorem continuous_towerField_uncurry : ∀ (k N : ℕ) [NeZero N],
    Continuous fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) × TowerFluct (Fin 3) L N k ↦
      towerField (Fin 3) L k N p.1 p.2
  | 0, N, _ => by
    simp only [towerField_zero_levels]
    exact continuous_fst
  | k + 1, N, _ => by
    simp only [towerField_succ]
    exact (LinearMap.continuous_of_finiteDimensional
      (linkTransport (ι := Fin 3) (towerSize_succ' (L := L) (N := N) k).symm).toLinearMap).comp
        ((continuous_towerField_uncurry k (L * N)).comp (continuous_towerSubData L k N))

/-- **The site phases of the tower are jointly continuous** in the terminal field and the link
fluctuations (QED3_supplement.tex l.4493–4500, the phases of `𝓡 = R_{k-1} ⋯ R_0`): by the
recursion from the top step, each factor is the phase of an averaging map at the terminal field
of its level. -/
theorem continuous_coe_towerSitePhase : ∀ (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (x : Fin 3 → ZMod (towerSize L N k)),
    Continuous fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) × TowerFluct (Fin 3) L N k ↦
      ((towerSitePhase L k N q αχ p.1 p.2 x : ℂˣ) : ℂ)
  | 0, N, _, q, αχ, x => by
    simp only [towerSitePhase_zero]
    exact continuous_const
  | k + 1, N, _, q, αχ, x => by
    have h1 : Continuous fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
        TowerFluct (Fin 3) L N (k + 1) ↦
        ((towerStepPhase L k N q αχ p.1 (towerBlockMap L k (L * N)
          (siteCast (towerSize_succ' k) x)) : ℂˣ) : ℂ) :=
      (continuous_coe_towerStepPhase L k N q αχ _).comp continuous_fst
    have h2 : Continuous fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
        TowerFluct (Fin 3) L N (k + 1) ↦
        ((towerSitePhase L k (L * N) q αχ
          (blockMinimizer L N k p.1 + sliceSqrt (Fin 3) L N k *ᵥ p.2.head) p.2.tail
          (siteCast (towerSize_succ' k) x) : ℂˣ) : ℂ) :=
      (continuous_coe_towerSitePhase k (L * N) q αχ _).comp (continuous_towerSubData L k N)
    simp only [towerSitePhase_succ, Units.val_mul]
    exact h1.mul h2

/-- **The fine link field of the tower is jointly continuous** in the terminal field and the
link fluctuations, link by link. It does not vanish (it is an exponential). -/
theorem continuous_towerSeamLinkField_apply (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (l : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1) :
    Continuous fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) × TowerFluct (Fin 3) L N k ↦
      towerSeamLinkField L k N q αχ p.1 p.2 l := by
  have hf : Continuous fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
      TowerFluct (Fin 3) L N k ↦
      (fun l' ↦ (towerField (Fin 3) L k N p.1 p.2 l' : ℂ)) +
        chamberSeamField (towerSize L N k) αχ :=
    (continuous_pi fun l' ↦ Complex.continuous_ofReal.comp
      ((continuous_apply l').comp (continuous_towerField_uncurry L k N))).add continuous_const
  exact (continuous_linkPhaseC_apply q l).comp hf

end Phases

section Operators

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The blocked operator of the tower is jointly continuous** in the terminal field and the
link fluctuations, at every depth and every real mass. -/
theorem continuous_towerBlockedOperator (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ) :
    Continuous fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) × TowerFluct (Fin 3) L N k ↦
      towerBlockedOperator L γ w ρ k N q αχ m p.1 p.2 :=
  continuousOn_univ.1 (continuousOn_blockedOperatorC (ZMod.torusCast (towerSize L N k)) γ w ρ
    (towerBlockMap L k N) _ _ _
    (fun l ↦ (continuous_towerSeamLinkField_apply L k N q αχ l).continuousOn)
    (fun _ _ _ ↦ Complex.exp_ne_zero _)
    (fun x ↦ (continuous_coe_towerSitePhase L k N q αχ x).continuousOn))

/-- **The determinant of the blocked operator of the tower is jointly continuous** in the
terminal field and the link fluctuations, at every depth and every real mass. -/
theorem continuous_det_towerBlockedOperator (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ) :
    Continuous fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) × TowerFluct (Fin 3) L N k ↦
      (towerBlockedOperator L γ w ρ k N q αχ m p.1 p.2).det :=
  (continuous_towerBlockedOperator L γ w ρ k N q αχ m).matrix_det

/-- **The coarse operator of the tower is jointly continuous where `det B ≠ 0`**
(QED3_supplement.tex l.4444–4447, l.5161: `𝒟` is defined off `{det B = 0}`): in the terminal
field and the link fluctuations, at every depth and every real mass. -/
theorem continuousOn_towerCoarseOperator (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ) :
    ContinuousOn (fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
        TowerFluct (Fin 3) L N k ↦ towerCoarseOperator L γ w ρ k N q αχ m p.1 p.2)
      {p | (towerBlockedOperator L γ w ρ k N q αχ m p.1 p.2).det ≠ 0} :=
  continuousOn_coarseOperatorC (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
    _ _ _ (fun l ↦ (continuous_towerSeamLinkField_apply L k N q αχ l).continuousOn)
    (fun _ _ _ ↦ Complex.exp_ne_zero _)
    (fun x ↦ (continuous_coe_towerSitePhase L k N q αχ x).continuousOn) (fun _ hp ↦ hp)

/-- **The coarse operator of the tower is jointly continuous at a positive lattice mass**: for
a Hermitian spin family, nonnegative balanced weights, `ρ ≥ 0`, `L > 1`, `k ≥ 1` and `m > 0`,
in the terminal field and the link fluctuations. -/
theorem continuous_towerCoarseOperator_of_pos (hγ : ∀ ν, (γ ν).IsHermitian)
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ)
    (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m) :
    Continuous fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) × TowerFluct (Fin 3) L N k ↦
      towerCoarseOperator L γ w ρ k N q αχ m p.1 p.2 :=
  continuousOn_univ.1 ((continuousOn_towerCoarseOperator L γ w ρ k N q αχ m).mono fun p _ ↦
    (isUnit_det_towerBlockedOperator_and_towerCoarseOperator L γ w ρ hγ hw0 hwb hρ hL hk N q αχ
      hm p.1 p.2).1.ne_zero)

/-- **The integrand of the mixture is jointly continuous where `det B ≠ 0`**
(QED3_supplement.tex l.4460–4465, l.4549–4557: the weight `det B` times
`exp(-⟨Ψ̄, 𝒟 Ψ⟩)`): as a map into the even Grassmann algebra, in the terminal field and the
link fluctuations, at every depth and every real mass. -/
theorem continuousOn_det_smul_exp_gaussianFormEven_towerCoarseOperator (k N : ℕ) [NeZero N]
    [LinearOrder ((Fin 3 → ZMod N) × s)] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (m : ℝ) :
    ContinuousOn (fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
        TowerFluct (Fin 3) L N k ↦
        (towerBlockedOperator L γ w ρ k N q αχ m p.1 p.2).det •
          NormedSpace.exp (WeightedEven.gaussianFormEven 1
            (towerCoarseOperator L γ w ρ k N q αχ m p.1 p.2)))
      {p | (towerBlockedOperator L γ w ρ k N q αχ m p.1 p.2).det ≠ 0} := by
  have hG : ContinuousOn (fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
      TowerFluct (Fin 3) L N k ↦ WeightedEven.gaussianFormEven 1
        (towerCoarseOperator L γ w ρ k N q αχ m p.1 p.2))
      {p | (towerBlockedOperator L γ w ρ k N q αχ m p.1 p.2).det ≠ 0} :=
    (WeightedEven.continuous_gaussianFormEven (κ := (Fin 3 → ZMod N) × s) 1).comp_continuousOn
      (continuousOn_towerCoarseOperator L γ w ρ k N q αχ m)
  have hE : ContinuousOn (fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
      TowerFluct (Fin 3) L N k ↦ NormedSpace.exp (WeightedEven.gaussianFormEven 1
        (towerCoarseOperator L γ w ρ k N q αχ m p.1 p.2)))
      {p | (towerBlockedOperator L γ w ρ k N q αχ m p.1 p.2).det ≠ 0} := fun p hp ↦
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).continuousAt.comp_continuousWithinAt (hG p hp)
  exact (continuous_det_towerBlockedOperator L γ w ρ k N q αχ m).continuousOn.smul hE

/-- **The integrand of the mixture is jointly continuous at a positive lattice mass**: for a
Hermitian spin family, nonnegative balanced weights, `ρ ≥ 0`, `L > 1`, `k ≥ 1` and `m > 0`,
`(A, ζ) ↦ det B(A, ζ) · exp(-⟨Ψ̄, 𝒟(A, ζ) Ψ⟩)` is continuous. -/
theorem continuous_det_smul_exp_gaussianFormEven_towerCoarseOperator_of_pos
    (hγ : ∀ ν, (γ ν).IsHermitian) (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) [NeZero N] [LinearOrder ((Fin 3 → ZMod N) × s)] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m) :
    Continuous fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) × TowerFluct (Fin 3) L N k ↦
      (towerBlockedOperator L γ w ρ k N q αχ m p.1 p.2).det •
        NormedSpace.exp (WeightedEven.gaussianFormEven 1
          (towerCoarseOperator L γ w ρ k N q αχ m p.1 p.2)) :=
  continuousOn_univ.1
    ((continuousOn_det_smul_exp_gaussianFormEven_towerCoarseOperator L γ w ρ k N q αχ m).mono
      fun p _ ↦ (isUnit_det_towerBlockedOperator_and_towerCoarseOperator L γ w ρ hγ hw0 hwb hρ
        hL hk N q αχ hm p.1 p.2).1.ne_zero)

/-- **The integrand of the mixture in the basis coordinates of the fluctuation is jointly
continuous at a positive lattice mass**: with the hypotheses of
`continuous_det_smul_exp_gaussianFormEven_towerCoarseOperator_of_pos`, for every orthonormal
basis of the block kernel, `(A, z) ↦ det B(A, E z) · exp(-⟨Ψ̄, 𝒟(A, E z) Ψ⟩)` is continuous in
the terminal field and the basis coordinates `z` - the variables of the integral over the box
of the tower. -/
theorem continuous_det_smul_exp_gaussianFormEven_towerCoarseOperator_towerFluctOfBasis
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hγ : ∀ ν, (γ ν).IsHermitian) (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) [NeZero N] [LinearOrder ((Fin 3 → ZMod N) × s)] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m) :
    Continuous fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
        (TowerBasisIndex (Fin 3) L κb N k → ℝ) ↦
      (towerBlockedOperator L γ w ρ k N q αχ m p.1
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N p.2 ⟨i, l⟩)).det •
        NormedSpace.exp (WeightedEven.gaussianFormEven 1
          (towerCoarseOperator L γ w ρ k N q αχ m p.1
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N p.2 ⟨i, l⟩))) := by
  have hfl : Continuous fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
      (TowerBasisIndex (Fin 3) L κb N k → ℝ) ↦
      ((p.1, fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N p.2 ⟨i, l⟩) :
        (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) × TowerFluct (Fin 3) L N k) :=
    continuous_fst.prodMk (continuous_pi fun i ↦ continuous_pi fun l ↦
      (continuous_apply (⟨i, l⟩ : TowerFluctCoord (Fin 3) L N k)).comp
        ((continuous_towerFluctOfBasis bE k N).comp continuous_snd))
  have h := (continuous_det_smul_exp_gaussianFormEven_towerCoarseOperator_of_pos L γ w ρ hγ
    hw0 hwb hρ hL hk N q αχ hm).comp hfl
  exact h

end Operators

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.continuous_coe_towerStepPhase'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.continuous_coe_towerStepPhase

/-- info:
'AbelianGauge.continuous_coe_towerSitePhase'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.continuous_coe_towerSitePhase

/-- info:
'AbelianGauge.continuous_towerSeamLinkField_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.continuous_towerSeamLinkField_apply

/-- info:
'AbelianGauge.continuous_det_towerBlockedOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.continuous_det_towerBlockedOperator

/-- info:
'AbelianGauge.continuousOn_towerCoarseOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.continuousOn_towerCoarseOperator

/-- info:
'AbelianGauge.continuous_towerCoarseOperator_of_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.continuous_towerCoarseOperator_of_pos

/-- info:
'AbelianGauge.continuousOn_det_smul_exp_gaussianFormEven_towerCoarseOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.continuousOn_det_smul_exp_gaussianFormEven_towerCoarseOperator

/-- info:
'AbelianGauge.continuous_det_smul_exp_gaussianFormEven_towerCoarseOperator_towerFluctOfBasis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.continuous_det_smul_exp_gaussianFormEven_towerCoarseOperator_towerFluctOfBasis
