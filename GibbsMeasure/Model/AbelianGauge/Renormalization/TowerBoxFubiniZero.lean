/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerBoxFubini

/-!
# The Fubini step over the box of a tower of one level

The case `k = 0` of the Fubini step over the box of the photon tower
(`LatticeGauge.Abelian.setIntegral_towerBox_succ`), with the inner integral evaluated: below the
top step of a tower of ONE level above `(ℤ/N)^ι` there is the tower of zero levels above
`(ℤ/L N)^ι`, whose basis coordinates are a family on an empty index type, so that its box is
everything and its standard Gaussian is a probability measure on one point. This is the
mechanism of the carrier's `AbelianGauge.towerFineDensity_zero` (the box of zero levels) for an
integrand with values in a real Banach space.

* `LatticeGauge.Abelian.setIntegral_towerBox_one`,
  `LatticeGauge.Abelian.setIntegral_towerBox_one_of_continuousOn`: for `f` integrable (or
  continuous) on the box of one level, `∫_{Box_1} f = ∫_{Box_0} f (z₀ ⊔ z')`, `Box_0` the box of
  the top step with the radius `q 0`, for any (hence the only) family `z'` of coordinates below
  the top;
* `LatticeGauge.Abelian.towerFluctOfBasis_sumElim_one`: the link fluctuations of the tower of
  one level at `z₀ ⊔ z'` are `TowerFluct.cons (E₀ z₀) 0`.

## References

* [TP1] *Terminal measure and pressure* (`TPM1.tex` of the paper host), §3.1 and the proof of
  Theorem B (eq:term-iterated-density).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ]

/-- **The box of the tower of one level is the box of its top step**: for an integrand `f` with
values in a real Banach space, integrable on the box of one level above `(ℤ/N)^ι` for the
standard Gaussian, the integral over the box is the integral over the box of the top level
(radius `q 0`) of `f` at the point with the top coordinates `z₀`; there is no coordinate below
the top (`z'` is any, hence the only, family of coordinates of the tower of zero levels above
`(ℤ/L N)^ι`). The case `k = 0` of `setIntegral_towerBox_succ`, the inner integral evaluated. -/
theorem setIntegral_towerBox_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (N : ℕ) [NeZero N] (qb : Fin (0 + 1) → ℝ)
    {f : (TowerBasisIndex ι L κ N (0 + 1) → ℝ) → E}
    (hf : IntegrableOn f (towerBox ι L (κ := κ) (0 + 1) N qb)
      (Measure.pi fun _ ↦ gaussianReal 0 1))
    (z' : TowerBasisIndex ι L κ (L * N) 0 → ℝ) :
    ∫ z in towerBox ι L (κ := κ) (0 + 1) N qb, f z ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫ z₀ in Set.univ.pi fun _ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N ↦
          Set.Icc (-qb 0) (qb 0),
        f (fun c ↦ Sum.elim z₀ z' ((towerBasisIndexSuccEquiv ι L κ 0 N).symm c))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hbox : towerBox ι L (κ := κ) 0 (L * N) (Fin.tail qb) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Set.mem_univ_pi.2 fun c ↦ Fin.elim0 c.1
  have hz : ∀ y : TowerBasisIndex ι L κ (L * N) 0 → ℝ, y = z' := fun y ↦
    funext fun d ↦ Fin.elim0 d.1
  rw [setIntegral_towerBox_succ 0 N qb hf]
  refine congrArg (MeasureTheory.integral _) (funext fun z₀ ↦ ?_)
  have hc : (fun y : TowerBasisIndex ι L κ (L * N) 0 → ℝ ↦
      f (fun c ↦ Sum.elim z₀ y ((towerBasisIndexSuccEquiv ι L κ 0 N).symm c))) =
      fun _ ↦ f (fun c ↦ Sum.elim z₀ z' ((towerBasisIndexSuccEquiv ι L κ 0 N).symm c)) :=
    funext fun y ↦ by rw [hz y]
  rw [hc, hbox, Measure.restrict_univ, integral_const]
  simp

/-- **The box of the tower of one level, for a continuous integrand**: the conclusion of
`setIntegral_towerBox_one` for `f` continuous on the (compact) box. -/
theorem setIntegral_towerBox_one_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (N : ℕ) [NeZero N] (qb : Fin (0 + 1) → ℝ)
    {f : (TowerBasisIndex ι L κ N (0 + 1) → ℝ) → E}
    (hf : ContinuousOn f (towerBox ι L (κ := κ) (0 + 1) N qb))
    (z' : TowerBasisIndex ι L κ (L * N) 0 → ℝ) :
    ∫ z in towerBox ι L (κ := κ) (0 + 1) N qb, f z ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫ z₀ in Set.univ.pi fun _ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N ↦
          Set.Icc (-qb 0) (qb 0),
        f (fun c ↦ Sum.elim z₀ z' ((towerBasisIndexSuccEquiv ι L κ 0 N).symm c))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) :=
  setIntegral_towerBox_one N qb
    (hf.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)) z'

variable (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))

/-- **The link fluctuations of the tower of one level**: at the point with the top coordinates
`z₀` they are the top slice `E₀ z₀` and nothing below it,
`E (z₀ ⊔ z') = TowerFluct.cons (E₀ z₀) 0`. -/
theorem towerFluctOfBasis_sumElim_one (N : ℕ) [NeZero N]
    (z₀ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℝ)
    (z' : TowerBasisIndex ι L κ (L * N) 0 → ℝ) :
    (fun i l ↦ towerFluctOfBasis ι L b (0 + 1) N
        (fun c ↦ Sum.elim z₀ z' ((towerBasisIndexSuccEquiv ι L κ 0 N).symm c)) ⟨i, l⟩ :
        TowerFluct ι L N (0 + 1)) = TowerFluct.cons (sliceBasis N b *ᵥ z₀) 0 := by
  funext i
  induction i using Fin.cases with
  | zero => exact head_towerFluctOfBasis_sumElim b 0 N z₀ z'
  | succ i' => exact i'.elim0

end LatticeGauge.Abelian

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Abelian.setIntegral_towerBox_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.setIntegral_towerBox_one

/-- info:
'LatticeGauge.Abelian.setIntegral_towerBox_one_of_continuousOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.setIntegral_towerBox_one_of_continuousOn

/-- info:
'LatticeGauge.Abelian.towerFluctOfBasis_sumElim_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.towerFluctOfBasis_sumElim_one
