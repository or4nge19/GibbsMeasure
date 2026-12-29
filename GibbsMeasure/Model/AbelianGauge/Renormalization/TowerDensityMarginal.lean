/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityContinuous
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroNormaliser
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalIterate

/-!
# The Berezin integral of the density of several steps by the block marginals

The first route of the cross-check of the constant of the mixture, which uses neither the
constant of the mixture nor the weight identity nor the coarse operator: the carrier's block
marginal (`berezin_val_stepTransform_one`: at `c_k = 1` and `b_L = 1 / L` the Berezin integral
of a block transformation is the box integral of the Berezin integrals of its family), applied
at every step of the nested definition, is the recursion of the carrier's iterated box density
(`towerFineDensity_succ`), and at the bottom the Berezin integral of the level-zero density is
the fine weight times the ratio of the two reference determinants
(`berezin_chamberLevelZeroDensity_eq_mul_fineWeight_of_pos`). Hence, for a real vacuum energy,
`ρ ≥ 0`, `L > 1`, `μ > 0` and `μ + m > 0`,
`∫ dΨ 𝓕_{j+1}(A) = (det 𝒟_M[1] / det 𝒟_M[A_χ]) Y_{j+1}(A)`, `Y` the carrier's
`towerFineDensity` at the lattice mass `μ + m`, the reference mass `M = ρ/2 Σ w + μ` and the
external field the seam field `A_χ` of the fine torus. The mixture enters only through the
continuity of the density in the terminal field (`continuous_towerDensity`), which makes the
families integrable.

* `AbelianGauge.det_chamberDiracC_div_det_eq_of_eq`: the reference ratio at two spellings of
  one side;
* `AbelianGauge.berezin_val_chamberLevelZeroDensity_eq_mul_towerFineDensity_zero`: the bottom of
  the tower, against the box density of zero levels;
* `AbelianGauge.berezin_val_towerDensity_eq_mul_towerFineDensity_of_heq`,
  `AbelianGauge.berezin_val_towerDensity_eq_mul_towerFineDensity`: the Berezin integral of the
  density of `j + 1` steps.

## References

* QED3_supplement.tex: Theorem 5.16, proof, Steps 4 and 5 (l.4536–4557).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

open Extraction

/-- **The ratio of the two reference determinants at two spellings of one side.** -/
theorem det_chamberDiracC_div_det_eq_of_eq {T T' : ℕ} [NeZero T] [NeZero T'] (h : T = T')
    (ρ μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
        (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
          (linkPhaseC q (chamberSeamField T αχ))).det =
      (chamberDiracC (n := 2) (ZMod.torusCast T') chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
        (chamberDiracC (n := 2) (ZMod.torusCast T') chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
          (linkPhaseC q (chamberSeamField T' αχ))).det := by
  subst h
  rfl

/-- **The bottom of the tower against the box density of zero levels** (the Berezin integral
of `𝓕_0` of QED3_supplement.tex l.4541 as a fine weight): for `ρ ≥ 0` and `μ > 0`, the Berezin
integral of the level-zero density with no external family, at the zero external connection, is
`det 𝒟_M[1] / det 𝒟_M[A_χ]` times the carrier's box density of zero levels at the field `B`,
with the external field `a`, any relabelling of the seam field `A_χ`, `M = ρ/2 Σ w + μ`, the
lattice mass `μ + m`. -/
theorem berezin_val_chamberLevelZeroDensity_eq_mul_towerFineDensity_zero {ρ μ : ℝ}
    (hρ : 0 ≤ ρ) (hμ : 0 < μ) (L : ℕ) [NeZero L] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (T : ℕ) [NeZero T]
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))] (qb : Fin 0 → ℝ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℝ)
    (a : LatticeLink (Fin 3 → ZMod (towerSize L T 0)) (Fin 3) → ℂ)
    (ha : HEq a (chamberSeamField T αχ)) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) :
    berezin (Pi.basisFun ℂ ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ μ T q αχ εv m
          (∅ : Finset (Finset Unit)) (fun _ _ ↦ 0) B 0)) =
      (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
            (linkPhaseC q (chamberSeamField T αχ))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE 0 T qb εv q
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) m a B := by
  rw [towerFineDensity_zero chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE T qb εv q _ m a B,
    eq_of_heq ha, berezin_chamberLevelZeroDensity_eq_mul_fineWeight_of_pos ρ μ hρ hμ T q αχ εv m]
  simp only [Finset.sum_empty, Complex.exp_zero, one_mul, add_zero]
  ring

section Marginal

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ m : ℝ)

/-- **The Berezin integral of the density of `j + 1` steps by the block marginals, for any
relabelling of the seam field**: the statement of
`berezin_val_towerDensity_eq_mul_towerFineDensity` with the external field `a` of the box
density any field heterogeneously equal to the seam field `A_χ` of the fine torus (the form in
which the recursion of the box density composes). -/
theorem berezin_val_towerDensity_eq_mul_towerFineDensity_of_heq (hL : 1 < L) (hρ : 0 ≤ ρ)
    (hμ : 0 < μ) (hm : 0 < μ + m) (εv : ℝ) (j : ℕ) :
    ∀ (N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
      (a : LatticeLink (Fin 3 → ZMod (towerSize L N (j + 1))) (Fin 3) → ℂ),
      HEq a (chamberSeamField (towerSize L N (j + 1)) αχ) →
      ∀ A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ,
        berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ (εv : ℂ) m j N qb A)) =
          (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
              (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
                (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ))).det *
            towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1) N qb εv q
              (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) m a A := by
  have hs : ∀ {T T' : ℕ}, T = T' →
      HEq (chamberSeamField T αχ) (chamberSeamField T' αχ) := by
    intro T T' h
    subst h
    rfl
  induction j with
  | zero =>
    intro N _ qb a ha A
    have hfield : Continuous fun z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
        linkTransport (rfl : towerSize L N 1 = towerSize L N 1)
          (towerField (Fin 3) L 1 N A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)) := by
      have h : (fun z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
          linkTransport (rfl : towerSize L N 1 = towerSize L N 1)
            (towerField (Fin 3) L 1 N A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0))) =
          fun z ↦ blockMinimizer L N 0 A + sliceSqrt (Fin 3) L N 0 *ᵥ (sliceBasis N bE *ᵥ z) :=
        funext fun z ↦ (linkTransport_self _ _).trans (towerField_one_cons L N A _)
      rw [h]
      exact continuous_const.add
        (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec continuous_id))
    have hF : IntegrableOn
        (fun z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
          chamberLevelZeroDensity ρ μ (towerSize L N 1) q αχ (εv : ℂ) m
            (∅ : Finset (Finset Unit)) (fun _ _ ↦ 0)
            (linkTransport (rfl : towerSize L N 1 = towerSize L N 1)
              (towerField (Fin 3) L 1 N A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0))) 0)
        (Set.univ.pi fun _ ↦ Set.Icc (-qb 0) (qb 0))
        (Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
          gaussianReal 0 1) :=
      ((continuous_chamberLevelZeroDensity ρ μ _ q αχ (εv : ℂ) m (∅ : Finset (Finset Unit))
        (fun _ _ ↦ 0) 0).comp' hfield).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    rw [towerDensity_zero, towerStepDensity]
    refine (berezin_val_stepTransform_one _ _ _ L _ hF).trans ?_
    rw [towerFineDensity_succ, ← integral_const_mul]
    refine congrArg (MeasureTheory.integral _) (funext fun z ↦ ?_)
    rw [linkTransport_self, towerField_one_cons]
    refine berezin_val_chamberLevelZeroDensity_eq_mul_towerFineDensity_zero hρ hμ L bE _
      (Fin.tail qb) q αχ εv m _ ?_ _
    exact (heq_eqRec_complexLinkField (towerSize_succ' (L := L) (N := N) 0) a).trans ha
  | succ j ih =>
    intro N _ qb a ha A
    have hF : IntegrableOn
        (fun z₀ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
          towerDensity L bE ρ q αχ μ (εv : ℂ) m j (L * N) (Fin.tail qb)
            (blockMinimizer L N (j + 1) A + sliceSqrt (Fin 3) L N (j + 1) *ᵥ
              (sliceBasis N bE *ᵥ z₀)))
        (Set.univ.pi fun _ ↦ Set.Icc (-qb 0) (qb 0))
        (Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
          gaussianReal 0 1) :=
      ((continuous_towerDensity L bE ρ q αχ μ (εv : ℂ) m hL hρ hm j (L * N)
        (Fin.tail qb)).comp (continuous_const.add (continuous_const.matrix_mulVec
          (continuous_const.matrix_mulVec continuous_id)))).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    rw [towerDensity_succ]
    refine (berezin_val_stepTransform_one _ _ _ L _ hF).trans ?_
    rw [towerFineDensity_succ, ← integral_const_mul,
      det_chamberDiracC_div_det_eq_of_eq (towerSize_succ' (L := L) (N := N) (j + 1)) ρ μ q αχ]
    refine congrArg (MeasureTheory.integral _) (funext fun z₀ ↦ ?_)
    refine ih (L * N) (Fin.tail qb) _ ?_ _
    exact (heq_eqRec_complexLinkField (towerSize_succ' (L := L) (N := N) (j + 1)) a).trans
      (ha.trans (hs (towerSize_succ' (L := L) (N := N) (j + 1))))

/-- **The Berezin integral of the density of `j + 1` steps by the block marginals**
(QED3_supplement.tex l.4536–4557, the integration over `Ψ` of `𝓕_{k⋆}` through the block
marginals (13.20) of the source): for a real vacuum energy, `ρ ≥ 0`, `L > 1`, a positive
reference mass `μ` and a positive lattice mass `μ + m`, at every depth, radii and terminal field,
`∫ dΨ 𝓕_{j+1}(A) = (det 𝒟_M[1] / det 𝒟_M[A_χ]) Y_{j+1}(A)`: `Y` the carrier's iterated box
density `towerFineDensity` of the `j + 1` levels at the lattice mass `μ + m`, the reference mass
`M = ρ/2 Σ w + μ` and the external field `A_χ` (the seam field of the fine torus), the ratio
taken on the fine torus. The proof does not use the constant of the mixture, the weight
identity or the coarse operator. -/
theorem berezin_val_towerDensity_eq_mul_towerFineDensity (hL : 1 < L) (hρ : 0 ≤ ρ)
    (hμ : 0 < μ) (hm : 0 < μ + m) (εv : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ (εv : ℂ) m j N qb A)) =
      (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
            (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1) N qb εv q
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) m
          (chamberSeamField (towerSize L N (j + 1)) αχ) A :=
  berezin_val_towerDensity_eq_mul_towerFineDensity_of_heq L bE ρ q αχ μ m hL hρ hμ hm εv j N qb
    _ HEq.rfl A

end Marginal

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.det_chamberDiracC_div_det_eq_of_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.det_chamberDiracC_div_det_eq_of_eq

/-- info:
'AbelianGauge.berezin_val_chamberLevelZeroDensity_eq_mul_towerFineDensity_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.berezin_val_chamberLevelZeroDensity_eq_mul_towerFineDensity_zero

/-- info:
'AbelianGauge.berezin_val_towerDensity_eq_mul_towerFineDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.berezin_val_towerDensity_eq_mul_towerFineDensity

/-- info:
'AbelianGauge.berezin_val_towerDensity_eq_mul_towerFineDensity_of_heq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.berezin_val_towerDensity_eq_mul_towerFineDensity_of_heq
