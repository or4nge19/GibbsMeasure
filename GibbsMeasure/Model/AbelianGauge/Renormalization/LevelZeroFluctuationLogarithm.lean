/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionHolomorphy

/-!
# The level-zero connected logarithm `E_0^#` and the level-zero scaled correction `E_0^*`

QED3.tex 31a47c5 at `k = 0`. The connected logarithm of the fluctuation integral
(eq:rgnl-log-activity) is the generic `fluctuationActivity` at the level-zero data:

* the local terms are the level-zero finite activity `F(Y)` (`levelZeroFiniteActivity`,
  eq:rgnl-finite-activity at `k = 0`) at the photon field `Z(s'; z)` of the box coordinates
  (`weakenedBasisFluctuation` at `k = 0`), as continuous functions of `z ∈ Box`
  (`WeightedEven.liftContinuous`);
* the fluctuation Gaussian is the level-zero one, l.10990–10992: "The identity measure in `W` has
  mode measure `1/48`, and its two-point kernel is `48` times the identity matrix of the modes":
  `fluctuationActivity`'s `ν` is the weight of the form `∑ₜ νₜ W̄ₜ Wₜ`
  (`gaussianPartialIntegral ν x = ∏ₜ νₜ⁻¹ ∫ exp (-∑ₜ νₜ W̄ₜ Wₜ) x`, two-point kernel `νₜ⁻¹`), so
  `νₜ = 1/48` on every chamber mode, and the weight of the generators `W` is `w_W = √48`
  (l.11399), the weighted integration bound `‖νₜ⁻¹‖ = 48 ≤ w_W²` being an equality;
* the box laws are the normalized `boxGaussian p₀` (eq:rg-step-box-normalization).

At `k ≥ 1` the same object at the chamber local terms and the unit Gaussian (`νₜ = 1`, `w_W = 1`)
is `chamberFluctuationLogarithm`; the two differ in the local terms (no input activity, no `Ψ`,
the fluctuation generators on the chamber spinors) and in `ν`, not in the logarithm.

## Main definitions

* `levelZeroFluctuationLogarithm`: `E_0^#(X; 𝒜, 𝒞)`.
* `levelZeroScaledCorrection`: `E_0^*(Y; 𝒜, 𝒞) = ∑_{X̄^L = Y} S_L E_0^#(X; 𝒜_L + A_χ, 𝒞_L)`
  (eq:rgnl-scaled-correction at `k = 0`; the connection scaling `connectionScale L 1 (M K')`, the
  leg scaling `S_L = chamberLegScaling`, the fermion boundary character `A_χ` as at `k ≥ 1`).

## Main results

* `isAnalyticOn_levelZeroFluctuationLogarithm_of_differentiableOn`,
  `isAnalyticOn_levelZeroFluctuationLogarithm`: `E_0^#` is holomorphic in the connection pair on
  an open set `U` (reductions, NOT the source statement, to the bound `hFb` of the local terms, the
  lift identity `hFv` and the holomorphy `hFd` of the local terms, resp. the analyticity `hCov` of
  the entries of `Γ_0` at the parameters with coordinates `0` or `1`; Divergences NLM1-8.1-M′).
* `exists_isAnalyticOn_levelZeroFluctuationLogarithm_splitGaugeDomain`: the same on
  `U = R̃_0^- × 𝔛_0` at the source's level-zero objects (`p = torusCast`, the `L`-blocks, `ℓ = L`,
  `τ = τ₁`), with `hCov` and `hFv` discharged (`exists_analyticOnNhd_levelZeroCovariance_interior`,
  `val_liftContinuous_levelZeroFiniteActivity`); still a reduction to `hFb`.
* `firstVertex_mem_even`, `continuous_repr_firstVertex`, `continuous_repr_levelZeroFirstFamily`,
  `continuous_repr_levelZeroFiniteActivity`, `levelZeroFiniteActivity_mem_even`,
  `val_liftContinuous_levelZeroFiniteActivity`: `F(z, Y)` at level zero is even and continuous in
  the box coordinates, so its continuous even lift is `F` (the premise `hFv`).
* `levelZeroFirstFamily_congr`, `dependsOn_levelZeroFiniteActivity_weakenedBasisFluctuation`,
  `dependsOn_levelZeroFiniteActivity_box`: the box-coordinate clause of prop:rgnl-finite-locality
  at `k = 0` (l.11587–11588): `F(Y)` reads the box coordinates only over `Y` (the premise `hdep` of
  `liftContinuous_mem_fieldLocal`).
* `isAnalyticOn_levelZeroScaledCorrection`,
  `isAnalyticOn_levelZeroScaledCorrection_connectionDomain`: the holomorphy clause of
  `E_0^* ∈ K_1^{x,ℂ}` (prop:rgnl-scaled-correction at `k = 0`), on every set the scaling and the
  seam map into `U`, and on the level-`1` connection domain with `U = R̃_0^- × 𝔛_0`
  (`connectionScale_add_seam_mem_splitGaugeDomain_prod` at `k = 0`); the same reduction.
* `activityNorm_reblockFamily_levelZeroFluctuationLogarithm_le`,
  `activityNorm_levelZeroScaledCorrection_le`: the norm clause `‖E_0^*‖_1^x ≤ e^{1/4-6ε}` of
  prop:rgnl-scaled-correction at `k = 0` (for the reblocked `E_0^#` at any scale map and leg map,
  then at `E_0^*` with the printed weights, constants and level-zero Gaussian), with the locality
  of the local terms proved (`levelZeroFiniteActivity_mem_localSubalgebra`,
  `dependsOn_levelZeroFiniteActivity_box`); a reduction to `hFb` (eq:rgnl-F-bound at `k = 0`);
  `weightedCoeffNorm_ι_chamberLegScaling_le` (the leg map at `k = 0`, `L ≥ 4`); witnesses of the
  constants `levelZeroScaled_rate_le`, `eventually_levelZeroScaled_smallCharge`.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5), l.10972–11053,
  l.11376–11408, l.11516–11590, l.12505–12545.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra ExteriorAlgebra.WeightedEven LatticeGauge
  LatticeGauge.Abelian CubicalCell Parametrix AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace MeasureTheory

section LevelZeroLift

/-- **The first vertex is even** (QED3.tex 31a47c5 eq:rg-step-first-vertex, l.10998–11007: every
term of `𝒱_0` is a product of two generators). Home: next to `firstVertex` (`DensityStep`). -/
theorem firstVertex_mem_even {n : ℕ} {X : Type*} [AddCommGroup X] {s : Type*} [DecidableEq s]
    [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {G : Type*} [LinearOrder G]
    (ψ ψb χ χb : (X × SignedPerm (Fin (n + 1))) × s → G) (ν : ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (S : Finset (X × SignedPerm (Fin (n + 1)))) :
    firstVertex p γ w ρ ψ ψb χ χb ν z S ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ)) := by
  unfold firstVertex
  refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun x _ ↦ Subalgebra.sum_mem _ fun α _ ↦
    Subalgebra.sum_mem _ fun β' _ ↦ Subalgebra.add_mem _ (Subalgebra.smul_mem _ ?_ _)
      (Subalgebra.smul_mem _ ?_ _)) _
  · rw [mul_add]
    exact Subalgebra.add_mem _ (ι_mul_ι_mem_even _ _) (ι_mul_ι_mem_even _ _)
  · rw [add_mul]
    exact Subalgebra.add_mem _ (ι_mul_ι_mem_even _ _) (ι_mul_ι_mem_even _ _)

/-- **The coefficients of the first vertex depend continuously on the link field**: along a family
`z e` of link fields over a topological space whose last-bond phases are continuous, every
coefficient of `𝒱₀(z e, S)` is continuous (the continuous form of
`differentiableOn_repr_firstVertex`; an affine combination of the phases). Home: `DensityStep`. -/
theorem continuous_repr_firstVertex {n : ℕ} {X : Type*} [AddCommGroup X] {s : Type*}
    [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {G : Type*} [LinearOrder G] [Finite G]
    (ψ ψb χ χb : (X × SignedPerm (Fin (n + 1))) × s → G) {D : Type*} [TopologicalSpace D]
    {z : D → CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ x, Continuous fun e ↦ bondPhaseC p (z e) x (Fin.last (n + 1))) (ν : ℂ)
    (S : Finset (X × SignedPerm (Fin (n + 1)))) (T : Finset G) :
    Continuous fun e ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr
      (firstVertex p γ w ρ ψ ψb χ χb ν (z e) S) T := by
  have := Fintype.ofFinite G
  simp only [firstVertex, map_smul, map_sum, map_add, Finsupp.smul_apply,
    Finsupp.finsetSum_apply, Finsupp.add_apply, smul_eq_mul]
  refine continuous_const.mul (continuous_finsetSum _ fun x _ ↦
    continuous_finsetSum _ fun α _ ↦ continuous_finsetSum _ fun β' _ ↦ ?_)
  exact ((continuous_const.mul ((hz x).sub continuous_const)).mul continuous_const).add
    ((continuous_const.mul ((hz _).sub continuous_const)).mul continuous_const)

variable {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
  {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ) (L : ℕ)

omit [NeZero K] [NeZero K'] in
/-- **The level-zero first families have continuous coefficients** in a topological parameter `e`
when the photon field `Z(e; s')` does (the first vertex at the nowhere-zero link field
`e^{iqZ(e; s')}`, `continuous_repr_firstVertex`, `continuousOn_bondPhaseC`). -/
theorem continuous_repr_levelZeroFirstFamily [LinearOrder (ActivityLeg N sc s)] {D : Type*}
    [TopologicalSpace D] {Zf : D → ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ} (hZ : ∀ σ' l, Continuous fun e ↦ Zf e σ' l)
    (i : Fin 3) (X : Finset (Fin 3 → ZMod K))
    (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ)
    (S : Finset (ActivityLeg N sc s ×ₗ Fin 2)) :
    Continuous fun e ↦ (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2)).ExteriorAlgebra.repr
      (levelZeroFirstFamily γ w ρ p q (Zf e) i X σ) S := by
  have hz : ∀ l : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1, Continuous fun e ↦
      expLinkC q (fun c ↦ Zf e (fun i ↦ σ (.inl i)) (LatticeLink.equivCubicalCell.symm c)) l :=
    fun l ↦ (continuous_const.mul (hZ _ _)).cexp
  fin_cases i
  · by_cases hX : X.card = 1
    · simp only [levelZeroFirstFamily, Fin.zero_eta, Matrix.cons_val_zero, hX, ↓reduceIte]
      exact continuous_repr_firstVertex p γ w ρ _ _ _ _ (fun x ↦ continuousOn_univ.1
        (continuousOn_bondPhaseC p (fun l ↦ (hz l).continuousOn)
          (fun e _ l ↦ expLinkC_ne_zero q _ l) x _)) _ _ S
    · simpa [levelZeroFirstFamily, hX] using continuous_const
  · simpa [levelZeroFirstFamily] using continuous_const
  · simpa [levelZeroFirstFamily] using continuous_const

/-- **`F(Y)` at level zero has continuous coefficients** in a topological parameter `e` of the
photon field (`continuous_repr_finiteActivity` with the first families of
`continuous_repr_levelZeroFirstFamily` carried to the old generators). -/
theorem continuous_repr_levelZeroFiniteActivity [LinearOrder (ActivityLeg N sc s)] {I : Type*}
    [Finite I] [LinearOrder I]
    (bF : Module.Basis I ℂ (((ChamberSite N × s) ×ₗ Fin 2 → ℂ) ×
      (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))) (m' : ℂ) {D : Type*} [TopologicalSpace D]
    {Zf : D → ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ} (hZ : ∀ σ' l, Continuous fun e ↦ Zf e σ' l)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) (S : Finset I) :
    Continuous fun e ↦ bF.ExteriorAlgebra.repr
      (levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m' (Zf e) 𝒳 ζ Y) S := by
  have hG : ∀ (i : Fin 3), ∀ X' ∈ 𝒳, ∀ y : ((((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕
      (Fin 3 → ZMod K)) → ℂ), (∀ c, y c = 0 ∨ y c = 1) → ∀ S', Continuous fun e ↦
        bF.ExteriorAlgebra.repr (ExteriorAlgebra.map
          (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))
          (levelZeroFirstFamily γ w ρ p q (Zf e) i X' y)) S' := fun i X' _ y _ S' ↦ by
    simp only [← AlgHom.toLinearMap_apply]
    exact ExteriorAlgebra.continuous_repr_linearMap_apply (Pi.basisFun ℂ _) bF
      (ExteriorAlgebra.map (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
        (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))).toLinearMap
      (g := fun e ↦ levelZeroFirstFamily γ w ρ p q (Zf e) i X' y)
      (fun T ↦ continuous_repr_levelZeroFirstFamily γ w ρ p q hZ i X' y T) S'
  have key := continuous_repr_finiteActivity bF 𝒳
    (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
    (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
    (G := fun e i X t ↦ ExteriorAlgebra.map
      (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))
      (levelZeroFirstFamily γ w ρ p q (Zf e) i X t)) hG 𝒳 (fun X ↦ X) (fun X P ↦ X ∪ P)
    (fun s'' ↦ (fluctuationShift (pairMap
      (levelZeroFluctuationField γ w ρ p β ℓ m Γ bL τ q α L (ζ.1 + ζ.2) s'')
      (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ.1 + ζ.2) s''))).toLinearMap)
    (fun X ↦ ExteriorAlgebra.map
      (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))
      (localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)) Y S
  exact key

/-- **`F(Y)` at level zero is even** (the first vertex and the mass form are even, the
localizations are signed sums of their values, and the shift is an exterior map). -/
theorem levelZeroFiniteActivity_mem_even [LinearOrder (ActivityLeg N sc s)] (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ Y ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (((ChamberSite N × s) ×ₗ Fin 2 → ℂ) ×
        (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))) := by
  have hfam : ∀ i X σ, levelZeroFirstFamily γ w ρ p q Zf i X σ ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)) := by
    intro i X σ
    fin_cases i
    · simp only [levelZeroFirstFamily, Fin.zero_eta, Matrix.cons_val_zero]
      split_ifs
      · exact firstVertex_mem_even _ _ _ _ _ _ _ _ _ _ _
      · exact Subalgebra.zero_mem _
    · simp [levelZeroFirstFamily]
    · simp [levelZeroFirstFamily]
  have hE₃ : ∀ X, firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
      (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
      (fun i X t ↦ ExteriorAlgebra.map (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) _)
        (levelZeroFirstFamily γ w ρ p q Zf i X t)) X ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (((ChamberSite N × s) ×ₗ Fin 2 → ℂ) ×
        (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))) := fun X ↦ by
    unfold firstActivity Localization.localize Localization.interpolate mixedFwdDiff
    refine Subalgebra.sum_mem _ fun i _ ↦ ?_
    rw [LinearMap.id_apply]
    exact Subalgebra.sum_mem _ fun X' _ ↦ Subalgebra.sum_mem _ fun P _ ↦
      Subalgebra.sum_mem _ fun t _ ↦ zsmul_mem (map_mem_even _ (hfam _ _ _)) _
  have hI : ∀ X, ExteriorAlgebra.map (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) _)
      (localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X) ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (((ChamberSite N × s) ×ₗ Fin 2 → ℂ) ×
        (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))) := fun X ↦ by
    refine map_mem_even _ ?_
    rw [localInteraction]
    refine Subalgebra.sub_mem _ (Subalgebra.zero_mem _) ?_
    split_ifs
    · refine Subalgebra.smul_mem _ ?_ m'
      rw [diagBilin]
      exact Subalgebra.sum_mem _ fun x _ ↦ Subalgebra.sum_mem _ fun β _ ↦
        Subalgebra.sum_mem _ fun β' _ ↦ Subalgebra.smul_mem _ (ι_mul_ι_mem_even _ _) _
    · exact Subalgebra.zero_mem _
  unfold levelZeroFiniteActivity finiteActivity Localization.localize Localization.interpolate
    mixedFwdDiff
  refine Subalgebra.sum_mem _ fun X' _ ↦ Subalgebra.sum_mem _ fun P _ ↦
    Subalgebra.sum_mem _ fun t _ ↦ zsmul_mem ?_ _
  simp only [secondFamily, fluctuationShift, AlgHom.toLinearMap_apply]
  exact Subalgebra.add_mem _ (map_mem_even _ (hE₃ X'))
    (Subalgebra.sub_mem _ (map_mem_even _ (hI X')) (hI X'))

omit [NeZero K] [NeZero K'] in
/-- **The level-zero first families read the photon field only at the photon parameters**:
`G_i(σ, X)` sees `Zf` only through `Zf(σ ∘ inl)` (the `k = 0` form of
`weakenedFirstFamily_congr`). -/
theorem levelZeroFirstFamily_congr [LinearOrder (ActivityLeg N sc s)]
    {Zf Zf' : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ} (i : Fin 3) (X : Finset (Fin 3 → ZMod K))
    {σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ}
    (h : Zf (fun j ↦ σ (.inl j)) = Zf' (fun j ↦ σ (.inl j))) :
    levelZeroFirstFamily (sc := sc) γ w ρ p q Zf i X σ =
      levelZeroFirstFamily (sc := sc) γ w ρ p q Zf' i X σ := by
  fin_cases i <;> simp only [levelZeroFirstFamily, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, h]

end LevelZeroLift

section LevelZeroLogarithm

variable {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*} [DecidableEq B]
  (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ)

/-- **`48⁻¹ ≠ 0`**: the level-zero mode weight `νₜ = 1/48` of the fluctuation Gaussian (QED3.tex
31a47c5 l.10990–10995: mode measure `1/48`, two-point kernel `48 · 1`) is a unit. -/
theorem inv_fortyEight_ne_zero : (48⁻¹ : ℂ) ≠ 0 := by norm_num

/-- **The level-zero connected logarithm** `E_0^#(X; 𝒜, 𝒞)` (data; [NL1, eq:rgnl-log-activity]
at `k = 0`, QED3.tex 31a47c5): `fluctuationActivity` at the local terms `F(Y)`, `Y ∈ 𝒴`, the
level-zero finite activity `levelZeroFiniteActivity` at the photon field
`Z(s'; z) = weakenedBasisFluctuation 1 … 0 b z` of the box coordinates `z ∈ ∏ [-p₀, p₀]` (as
continuous functions of `z`, `WeightedEven.liftContinuous`), the level-zero fluctuation Gaussian
`νₜ = 1/48` on the chamber modes `t ∈ ChamberSite × s` (l.10990–10995), the weight `w_W = √48` of
the generators `W` (l.11399), the weights `wl` of the activity legs, and the normalized box laws
`boxGaussian p₀`. -/
def levelZeroFluctuationLogarithm [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) :
    ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℂ) :=
  fluctuationActivity (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2)) wl
    (Real.sqrt 48)
    (Ω := fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      Set.Icc (-p₀) p₀) (fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
    (fun _ ↦ ProbabilityTheory.boxGaussian p₀) (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K))
    (fun ζ Y ↦ WeightedEven.liftContinuous _ _ fun z ↦
      levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
        (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y) Λ X ζ

/-- **The continuous even lift of the level-zero `F` is `F`** (the premise `hFv` of
`isAnalyticOn_levelZeroFluctuationLogarithm` at every connection pair; the box-coordinate continuity
of NLM1's `F(z, Y)` at `k = 0`): the photon field `Z(s'; z)` of the box coordinates is continuous
in `z`, so the coefficients of `F(z, Y)` are (`continuous_repr_levelZeroFiniteActivity`), and `F` is
even (`levelZeroFiniteActivity_mem_even`), hence its continuous even lift has value `F(z, Y)` at
every box point (`WeightedEven.val_liftContinuous`). -/
theorem val_liftContinuous_levelZeroFiniteActivity
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ)
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K))
    (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀) :
    val (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))).reindex toLex)
      (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
      (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
          NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
        levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
        (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y) z) =
      levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
        (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y := by
  refine val_liftContinuous (fun S ↦ ?_)
    (fun z ↦ levelZeroFiniteActivity_mem_even γ w ρ p β ℓ m Γ bL τ q α L m' _ 𝒳 ζ Y) z
  refine continuous_repr_levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L _ m'
    (Zf := fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀ ↦ weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ))
    (fun σ' l ↦ ?_) 𝒳 ζ Y S
  simp only [weakenedBasisFluctuation, mulVec, dotProduct]
  exact continuous_finsetSum _ fun Υ _ ↦ continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_apply Υ)))

/-- **The level-zero `F(Y)` reads the box coordinates only over its polymer** ([NL1,
prop:rgnl-finite-locality] at `k = 0`, QED3.tex 31a47c5 l.11581–11588: `F(Y)` depends "on `ζ`
only through the coordinates `ζ(Υ)` with `supp Υ ⊂ Y`", NLM1's `ζ` being the box coordinates `z`
here; the `k = 0` form of `dependsOn_chamberFiniteActivity_weakenedBasisFluctuation`): on the
`M`-cubes `(ℤ/K)³` of the localization (`M K = L (M K')`; at the source's `K = L K'` this is
`mul_left_comm`), `F(Y)` at the weakened photon field `Z(σ'; z)` (`weakenedBasisFluctuation` at
`k = 0`) depends on `z` only through the `z(Υ)` whose sites lie in `M`-cubes of `Y`. Only the first
families read the photon field (`levelZeroFirstFamily_congr`), and in each term of either
localization the active root parameters have their cells in `Y'(X, P) ⊆ Y`
(`dependsOn_weakenedBasisFluctuation`). -/
theorem dependsOn_levelZeroFiniteActivity_weakenedBasisFluctuation
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) (hL : Odd L) (hn : M * K = L * (M * K'))
    {κb : Type*} [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    DependsOn (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ ↦
      levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L m'
        (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b z) 𝒳 ζ Y)
      {Υ | ∀ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M K x ∈ Y} := by
  intro z z' hzz
  unfold levelZeroFiniteActivity
  refine finiteActivity_congr fun X₂ _ P₂ _ hX₂ ↦ firstActivity_congr
    fun i X₁ _ P₁ _ hX₁ σ hσ ↦ ?_
  have hsub : ∀ ⦃r⦄, σ r ≠ 0 → Polymer.weakeningCells L r ⊆ Y := by
    intro r hr u hu
    rw [← hX₂, ← hX₁]
    refine mem_union_left _ ?_
    by_cases hr₀ : r ∈ ({r | Polymer.weakeningCells L r ⊆ X₁} : Finset _)
    · exact mem_union_left _ ((mem_filter.1 hr₀).2 hu)
    · have hrP : r ∈ P₁ := by
        by_contra hrP
        exact hr (hσ r fun h ↦ (mem_union.1 h).elim hr₀ hrP)
      exact mem_union_right _ (mem_biUnion.2 ⟨r, hrP, hu⟩)
  have hZ : weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b z (fun j ↦ σ (.inl j)) =
      weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b z' (fun j ↦ σ (.inl j)) :=
    dependsOn_weakenedBasisFluctuation hL rfl hn (NeZero.pos M) 0 b (Y := Y)
      (fun c hc u hu ↦ hsub (r := .inl (.inr c)) hc (mem_filter.2 ⟨mem_univ _, hu⟩)) hzz
  exact congrArg _ (levelZeroFirstFamily_congr γ w ρ p q i X₁ hZ)

/-- **The locality in the box coordinates in the form of the assembly at `k = 0`** (the premise
`hdep` of `liftContinuous_mem_fieldLocal` for the level-zero local terms; the `k = 0` form of
`dependsOn_chamberFiniteActivity_box`): for a label `lblk Υ` that is the `M`-cube of a site of `Υ`
(`exists_lblk`), the level-zero `F(Y)` as a function of the box coordinates `z ∈ ∏ [-p₀, p₀]`
depends only on the `z(Υ)` with `lblk Υ ∈ Y`. -/
theorem dependsOn_levelZeroFiniteActivity_box
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) (hL : Odd L) (hn : M * K = L * (M * K'))
    {κb : Type*} [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Fin 3 → ZMod K)
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M K x = lblk Υ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    DependsOn (fun z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀) ↦
      levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L m'
        (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y)
      (lblk ⁻¹' (Y : Set (Fin 3 → ZMod K))) := fun z z' hzz ↦
  dependsOn_levelZeroFiniteActivity_weakenedBasisFluctuation γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 hL
    hn b ζ Y fun Υ hΥ ↦ by
      obtain ⟨x, hx, hxl⟩ := hlblk Υ
      have := hzz Υ (by rw [Set.mem_preimage, ← hxl]; exact hΥ x hx)
      rw [this]

/-- **`E_0^#` is holomorphic in the connection pair, given holomorphic local terms** (reduction of
the analyticity of the kernels of `E_0^#` used for the holomorphy clause of
[NL1, prop:rgnl-scaled-correction] at `k = 0`, QED3.tex 31a47c5 l.12579, to three premises on an
open set `U` of connection pairs, NOT the source statement; Divergences NLM1-8.1-M′): if on `U`

* `hFb`: the local terms `F(z, Y; ζ)` obey the bound eq:rgnl-F-bound at every box point,
* `hFv`: the continuous even lift of `F(·, Y; ζ)` has the values of `F`,
* `hFd`: the coefficients of `F(z, Y; ·)` are holomorphic on `U` for every box point,

under `κ ≥ 7κ₀ + 7` and `c_S e^{1/4-5ε} ≤ 1`, every coefficient of `E_0^#(X; ζ)` is holomorphic on
`U`: the local terms are holomorphic into the Banach algebra of continuous functions of the box
coordinates (`WeightedEven.differentiableOn_liftContinuous`) and the connected logarithm is
(`differentiableOn_repr_fluctuationActivity`, the weighted integration bound
`‖νₜ⁻¹‖ = 48 = w_W²`). `hFd` is `differentiableOn_repr_levelZeroFiniteActivity_of_analyticOnNhd`
(`isAnalyticOn_levelZeroFluctuationLogarithm`) and, at the source's level-zero data on
`R̃_0^- × 𝔛_0`, `exists_differentiableOn_repr_levelZeroFiniteActivity_splitGaugeDomain`
(`exists_isAnalyticOn_levelZeroFluctuationLogarithm_splitGaugeDomain`). -/
theorem isAnalyticOn_levelZeroFluctuationLogarithm_of_differentiableOn
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    {𝒴 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected)
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))} (hU : IsOpen U)
    {κ e ε : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 < e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hFb : ∀ ζ ∈ U, ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size K Y))
    (hFv : ∀ ζ ∈ U, ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      val (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
          levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y) z) =
        levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y)
    (hFd : ∀ Y ∈ 𝒴,
      ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀) S,
      DifferentiableOn ℂ (fun ζ ↦ (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ
          Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ
            Fin 2))).reindex toLex).ExteriorAlgebra.repr
        (levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y) S) U)
    {Λ : Finset (Finset (Fin 3 → ZMod K))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected) :
    IsAnalyticOn U fun X ζ ↦ levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl
      𝒴 Λ X ζ := by
  have hν : ∀ t : ChamberSite (L ^ 0 * (L * (M * K'))) × s,
      ‖((((fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero :
        ChamberSite (L ^ 0 * (L * (M * K'))) × s → ℂˣ) t)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.sqrt 48 ^ 2 := fun t ↦ by
    rw [Real.sq_sqrt (by norm_num)]
    simp
  have hc0 : 0 ≤ count₀ := by rw [count₀]; positivity
  have ht : 0 ≤ e ^ (1 / 4 - 5 * ε) := Real.rpow_nonneg he.le _
  have hH0 : 0 ≤ 36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) := by
    rw [sizeConst]
    positivity
  have hH : ∀ Y, 0 ≤ 36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
      Real.exp (-(κ - 2 * decay₀ - 2) * size K Y) := fun Y ↦ by positivity
  have hκ₀0 : 0 ≤ decay₀ := by
    rw [decay₀]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  obtain ⟨h1, h2, h3⟩ := cluster_smallness_of_smallCharge (c_X := sizeConst) (κ₀ := decay₀)
    (K₀ := count₀) rfl rfl rfl hκ ht rfl hcS
  intro X S
  exact differentiableOn_repr_fluctuationActivity _ wl (Real.sqrt 48)
    (fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
    (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.boxGaussian p₀) (Real.sqrt_nonneg _) hν
    (sup := (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K)))
    (V := fun ζ Y ↦ liftContinuous _ _ fun z ↦
      levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
        (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y)
    (fun t ↦ h𝒴 t.1 t.2) Subtype.val_injective hU
    (fun t ↦ differentiableOn_liftContinuous hU
      (fun ζ hζ ↦ ⟨_, Filter.eventually_of_mem (hU.mem_nhds hζ) fun ζ' hζ' z ↦
        hFb ζ' hζ' t.1 t.2 z⟩)
      (fun ζ hζ z ↦ hFv ζ hζ t.1 t.2 z) (fun z S ↦ hFd t.1 t.2 z S))
    (c_X := sizeConst) (κ₀ := decay₀) (K₀ := count₀) rfl rfl rfl hH0
    (fun ζ hζ t ↦ norm_liftContinuous_le (hH t.1) (hFb ζ hζ t.1 t.2))
    (by linarith only [hκ, hκ₀0]) h1 h2 h3 hΛ X S

/-- **`E_0^#` is holomorphic in the connection pair** (reduction of the analyticity of the kernels
of `E_0^#` used for the holomorphy clause of [NL1, prop:rgnl-scaled-correction] at `k = 0`,
QED3.tex 31a47c5 l.12579, to three premises on an open set `U` of connection pairs, NOT the source
statement; Divergences NLM1-8.1-M′): if on `U`

* `hFb`: the local terms `F(z, Y; ζ)` obey the bound eq:rgnl-F-bound at every box point,
* `hFv`: the continuous even lift of `F(·, Y; ζ)` has the values of `F`,
* `hCov`: the entries of `Γ_0(t)` at the link field `e^{iqA'}` and the phases `e^{iqτA'}` are
  analytic on a set `W` of cell connections containing those of `𝒜 + 𝒞`, `ζ ∈ U`, for the
  parameters `t` with coordinates `0` or `1` (at the source's level-zero data near local pure
  gauges: `exists_analyticOnNhd_levelZeroCovariance_interior`),

under `κ ≥ 7κ₀ + 7` and `c_S e^{1/4-5ε} ≤ 1`, every coefficient of `E_0^#(X; ζ)` is holomorphic on
`U`: `F(z, Y; ·)` is holomorphic for every box point
(`differentiableOn_repr_levelZeroFiniteActivity_of_analyticOnNhd`), and
`isAnalyticOn_levelZeroFluctuationLogarithm_of_differentiableOn`. -/
theorem isAnalyticOn_levelZeroFluctuationLogarithm
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    {𝒴 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected)
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))} (hU : IsOpen U)
    {κ e ε : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 < e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hFb : ∀ ζ ∈ U, ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size K Y))
    (hFv : ∀ ζ ∈ U, ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      val (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
          levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y) z) =
        levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y)
    {W : Set (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ)}
    (hCov : ∀ t : (Fin 3 → ZMod K) → ℂ, (∀ c, t c = 0 ∨ t c = 1) →
      ∀ y y' : ChamberSite (L ^ 0 * (L * (M * K'))) × s, AnalyticOnNhd ℂ (fun A' ↦
        levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A')
          (expPhaseC q τ A') cubeNeighbours t y y') W)
    (hUW : ∀ ζ ∈ U, (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) ∈ W)
    {Λ : Finset (Finset (Fin 3 → ZMod K))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected) :
    IsAnalyticOn U fun X ζ ↦ levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl
      𝒴 Λ X ζ := by
  exact isAnalyticOn_levelZeroFluctuationLogarithm_of_differentiableOn γ w ρ p β ℓ m Γ bL τ q α m'
    𝒳 b p₀ wl h𝒴 hU hκ he hcS hFb hFv (fun Y _ z S ↦
      differentiableOn_repr_levelZeroFiniteActivity_of_analyticOnNhd γ w ρ p β ℓ m Γ bL τ q α L _
        m' _ 𝒳 hCov hUW Y S) hΛ

end LevelZeroLogarithm

section LevelZeroLogarithmDomain

open EuclideanSpace

variable {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s]

/-- **`E_0^#` is holomorphic on `R̃_0^- × 𝔛_0` at the source's level-zero data** (reduction of the
analyticity of the kernels of `E_0^#` used for the holomorphy clause of
[NL1, prop:rgnl-scaled-correction] at `k = 0`, QED3.tex 31a47c5 l.12579, to the premise `hFb`
(eq:rgnl-F-bound at `k = 0` at every box point of `U = R̃_0^- × 𝔛_0`), NOT the source statement;
Divergences NLM1-8.1-M′): on the torus
`(ℤ/L M K')³` (written `L^0 L M K'`) with the link field `e^{i q A}`, the `L`-blocks, the phases
`e^{i q τ₁ A}` of `P_L` and the block side `ℓ = L`, at the constants `G₀`, `C_V`, `C_C` of
`exists_differentiableOn_repr_levelZeroFiniteActivity_splitGaugeDomain` (uniform in `γ₅`), under
its conditions (`2⁵ C_C G₀ ≤ s_c`, reference bounds `θ₀`, `θ₁` with `2 |q| 3 L θ₁ ≤ 1` and
`C_V |q| 3 L (θ₀ + 2 θ₁) G₀ ≤ 1/2`, `R ≥ 3 s_c / 2 + 3 L + 2`) and those of
`isAnalyticOn_levelZeroFluctuationLogarithm_of_differentiableOn` (`κ ≥ 7κ₀ + 7`,
`c_S e^{1/4-5ε} ≤ 1`), every coefficient of `E_0^#(X; ζ)` is holomorphic on `R̃_0^- × 𝔛_0`. The
premises `hCov` and `hFv` of `isAnalyticOn_levelZeroFluctuationLogarithm` are discharged here (the
analyticity of `Γ_0` near local pure gauges, `exists_analyticOnNhd_levelZeroCovariance_interior`;
the lift identity, `val_liftContinuous_levelZeroFiniteActivity`). -/
theorem exists_isAnalyticOn_levelZeroFluctuationLogarithm_splitGaugeDomain
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hL : Odd L) {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) →
      ∀ m : ℝ, 0 ≤ m → sc * K = L ^ 0 * (L * (M * K')) → L ∣ sc → Odd (sc / L) →
      3 * sc + L ≤ L ^ 0 * (L * (M * K')) → 4 * L < sc → (2 : ℝ) ^ 5 * CC * G₀ ≤ sc →
      ∀ (q e ε θ R θ₀ θ₁ κ : ℝ), 0 < e → 1 < contourRadius₁ e ε → 0 ≤ θ →
      3 * sc / 2 + 3 * L + 2 ≤ R → e ^ (-3 / 4 + ε) ≤ θ₀ →
      e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ →
      2 * |q| * (3 * L * θ₁) ≤ 1 → CV * (|q| * (3 * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      7 * decay₀ + 7 ≤ κ →
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1 →
      ∀ (α : ℝ) [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
        [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
        (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
        (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
        (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
        [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
          (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
        {𝒴 : Finset (Finset (Fin 3 → ZMod K))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod K)).induce (Y : Set (Fin 3 → ZMod K))).Connected) →
      (∀ ζ ∈ splitGaugeDomain (L ^ 0) (L * (M * K')) M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
          ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)), ∀ Y ∈ 𝒴,
        ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
          Set.Icc (-p₀) p₀),
        weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ
            Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ
              Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
          (levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α L m'
            (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y) ≤
          36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
            Real.exp (-(κ - 2 * decay₀ - 2) * size K Y)) →
      ∀ {Λ : Finset (Finset (Fin 3 → ZMod K))}, (∀ Y, Y ∈ Λ ↔
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (Y : Set (Fin 3 → ZMod K))).Connected) →
      IsAnalyticOn (splitGaugeDomain (L ^ 0) (L * (M * K')) M R θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) fun X ζ ↦
        levelZeroFluctuationLogarithm γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α m' 𝒳 b
          p₀ wl 𝒴 Λ X ζ := by
  obtain ⟨G₀, hG₀, CV, hCV, CC, hCC, H⟩ :=
    exists_differentiableOn_repr_levelZeroFiniteActivity_splitGaugeDomain γ w ρ hγ hγγ hρ hw0 L hL
      hbL
  refine ⟨G₀, hG₀, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti m hm hNK hdvd hodd hN3 hsc hMc q e ε θ R
    θ₀ θ₁ κ he hr₁ hθ hR hθ₀n hθ₁n hqθ hsmall hκ hcS α _ _ m' 𝒳 κb _ b p₀ _ wl _ _ 𝒴 h𝒴 hFb Λ
    hΛ ↦ ?_⟩
  exact isAnalyticOn_levelZeroFluctuationLogarithm_of_differentiableOn γ w ρ _ _ L m Γ bL _ q α m'
    𝒳 b p₀ wl h𝒴 ((Extraction.isOpen_splitGaugeDomain hθ).prod Extraction.isOpen_differenceDomain)
    hκ he hcS hFb (fun ζ _ Y _ z ↦ val_liftContinuous_levelZeroFiniteActivity γ w ρ _ _ L m Γ bL _
      q α m' 𝒳 b p₀ wl ζ Y z) (fun Y _ z S ↦ H Γ hΓ hΓΓ hanti (M * K') m hm sc K hNK hdvd hodd hN3
      hsc hMc q e ε θ R θ₀ θ₁ M he hr₁ hθ (NeZero.pos M) hR hθ₀n hθ₁n hqθ hsmall α _ m' _ 𝒳 Y S) hΛ

end LevelZeroLogarithmDomain

/-- **The leg map of the level-zero scaled correction on the generators** ([NL1,
prop:rgnl-scaled-correction], proof, QED3.tex 31a47c5 l.12548–12554, at `k = 0`, where the old
generators are the activity legs; the premise `hf` of
`activityNorm_reblockFamily_fluctuationActivity_le`; home: next to
`weightedCoeffNorm_ι_chamberLegScaling`, `NormalizedContraction`): `S_L` maps each generator of
weight `h_k/4` to weight at most that, measured at `h_{k+1}` (`e_{k+1} = L^{1/2} e`), once `L ≥ 4`:
ordinary legs gain `L^{-9/8} ≤ 1/4`, pair legs `L^{-1-α-1/8+ε/2} ≤ 1/4` (eq:rg-degree-scaling). -/
theorem weightedCoeffNorm_ι_chamberLegScaling_le {T T' sc sc' : ℕ} {s : Type*} [Fintype s]
    [NeZero T] [NeZero T'] [LinearOrder (ActivityLeg T sc s)] [LinearOrder (ActivityLeg T' sc' s)]
    (hT : T = T') (hsc : sc ≤ sc') {L e α ε : ℝ} (hL : 4 ≤ L) (he : 0 < e) (hα : 0 ≤ α)
    (hε : ε ≤ 1 / 4) (g : ActivityLeg T sc s ×ₗ Fin 2) :
    weightedCoeffNorm (Pi.basisFun ℂ _) (fun j : ActivityLeg T' sc' s ×ₗ Fin 2 ↦
        activityLegWeight ((L ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ)) ((L ^ (1 / 2 : ℝ) * e) ^
          (-1 / 4 + ε)) (ofLex j).1)
        (ι ℂ (chamberLegScaling hT hsc L α (Pi.basisFun ℂ _ g))) ≤
      activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1 := by
  have hq : ∀ x : ℝ, x ≤ -1 → L ^ x ≤ 1 / 4 := fun x hx ↦
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hx).trans (by
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ (by norm_num) hL)
  rw [weightedCoeffNorm_ι_chamberLegScaling hT hsc (by linarith : (0 : ℝ) < L) he]
  obtain ⟨⟨ξ | ζ, b⟩, rfl⟩ := toLex.surjective g
  · simp only [ofLex_toLex, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte, activityLegWeight,
      Sum.elim_inl]
    have h := Real.rpow_nonneg he.le (-1 / 4 : ℝ)
    nlinarith [hq (-9 / 8) (by norm_num)]
  · simp only [ofLex_toLex, Sum.isRight_inr, ↓reduceIte, activityLegWeight, Sum.elim_inr]
    have h := Real.rpow_nonneg he.le (-1 / 4 + ε)
    nlinarith [hq (-1 - α - 1 / 8 + ε / 2) (by linarith)]

section LevelZeroScaled

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The level-zero scaled correction** `E_0^*(Y; 𝒜, 𝒞)` (data; [NL1, eq:rgnl-scaled-correction]
at `k = 0`, QED3.tex 31a47c5 l.12509–12515): the reblocking (`reblockFamily`, classes
`X ↦ X.image (torusCoarse L K')`) of `E_0^#` along RN1's leg map `S_L` (`chamberLegScaling`,
eq:rg-leg-scaling; at `k = 0` the old generators are the activity legs, there are no unit labels)
at the scaled connections `ζ_L = connectionScale L 1 (M K') ζ` (eq:rg-connection-scaling), with
the chamber spinor `s = Fin 2 ⊕ Fin 2`, the pair range `s_c = M` and the polymers on `(ℤ/L K')³`.
As at `k ≥ 1` (`chamberScaledCorrection`) the fermion boundary character enters as the seam
translation `𝒜_L ↦ 𝒜_L + A_χ` of the pair at which `E_0^#` is read (QED3.tex 31a47c5 l.948–949;
at `k = 0` there is no incoming activity to read back). -/
def levelZeroScaledCorrection
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ)
    [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) :
    Finset (Fin 3 → ZMod K') → (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ) :=
  reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
    (chamberLegScaling (show L ^ 0 * (L * (M * K')) = L * L ^ 0 * (M * K') by ring)
      (show L ^ 0 * M ≤ L * L ^ 0 * M by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
    (connectionScale L (L ^ 0) (M * K')) fun X ζ ↦
      levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ X
        (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)

/-- **`E_0^*` is holomorphic where `E_0^#` is** (the step of the holomorphy clause of `E_0^*`,
QED3.tex 31a47c5 l.12579 at `k = 0`, from `E_0^#` to its reblocking): if `E_0^#` is analytic on
`U` and the connection scaling followed by `𝒜 ↦ 𝒜 + A_χ` maps `dom'` into `U`, every coefficient
of `E_0^*(Y; ·)` is holomorphic on `dom'` (`IsAnalyticOn.comp_add_fst`,
`isAnalyticOn_reblockFamily`, `differentiable_connectionScale`). -/
theorem isAnalyticOn_levelZeroScaledCorrection_of_isAnalyticOn
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ)
    [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))}
    (hE : IsAnalyticOn U fun X ζ ↦ levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀
      wl 𝒴 Λ X ζ)
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))}
    (hscale : ∀ ζ ∈ dom', ((connectionScale L (L ^ 0) (M * K') ζ).1 +
      (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), (connectionScale L (L ^ 0) (M * K') ζ).2) ∈
        U) :
    IsAnalyticOn dom'
      (levelZeroScaledCorrection γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 b p₀ wl 𝒴 Λ 𝒳') := by
  have hE' := hE.comp_add_fst (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K')))
    αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
  have hs : Set.MapsTo (connectionScale L (L ^ 0) (M * K')) dom'
      {p : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) |
        (p.1 + (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), p.2) ∈ U} := hscale
  unfold levelZeroScaledCorrection
  exact isAnalyticOn_reblockFamily _ _ _
    (differentiable_connectionScale L (L ^ 0) (M * K')).differentiableOn hs hE'

/-- **The holomorphy and continuity clauses of `E_0^* ∈ K_1^{x,ℂ}` at the source domains**
(the first and third conditions of `holomorphicActivitySpace` for prop:rgnl-scaled-correction at
`k = 0`, QED3.tex 31a47c5 l.12524–12530 with the requirement l.8612–8613; reduction to the
holomorphy `hE` of `E_0^#` on `R̃_0^- × 𝔛_0`, which at the source's level-zero objects is
`exists_isAnalyticOn_levelZeroFluctuationLogarithm_splitGaugeDomain` under its premise `hFb`
(owed at `k = 0`, Divergences NLM1-8.1-M′); NOT the source statement): at every fermion
boundary character `α_χ`, for `L ≥ 3`, `K' ≥ 13`, `ε ≤ 1`, `0 ≤ θ` and
`e^ε ≤ 1 - L^{-7/8+ε/2}`, the restriction of `E_0^*` to the level-`1` connection domain (charge
`L^{1/2} e`, radius `L M`) is analytic on its interior and has continuous coefficients
(`connectionScale_add_seam_mem_splitGaugeDomain_prod` at `k = 0`, `isOpen_connectionDomain`). -/
theorem isAnalyticOn_levelZeroScaledCorrection_connectionDomain
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ)
    [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    {e ε θ : ℝ}
    (hE : IsAnalyticOn (splitGaugeDomain (L ^ 0) (L * (M * K')) M ((L : ℝ) * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) fun X ζ ↦
      levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ X ζ)
    (hL3 : 3 ≤ L) (hK' : 13 ≤ K') (he : 0 < e) (hε1 : ε ≤ 1) (hθ : 0 ≤ θ)
    (hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2))
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))}
    (hdom' : dom' = connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε))) :
    IsAnalyticOn (interior dom') (extendFamily dom' (restrictFamily dom'
      (levelZeroScaledCorrection γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 b p₀ wl 𝒴 Λ 𝒳'))) ∧
    ∀ X S, Continuous fun ζ : dom' ↦ (Pi.basisFun ℂ (ActivityLeg (L * L ^ 0 * (M * K'))
      (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (restrictFamily dom' (levelZeroScaledCorrection γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 b p₀ wl 𝒴
          Λ 𝒳') X ζ) S := by
  have h := isAnalyticOn_levelZeroScaledCorrection_of_isAnalyticOn γ w ρ p β ℓ m Γ bL τ q α αχ m'
    𝒳 b p₀ wl 𝒴 Λ 𝒳' hE (dom' := dom') fun ζ hζ ↦
      connectionScale_add_seam_mem_splitGaugeDomain_prod (k := 0) hL3 hK' he hε1 hθ hc αχ
        (hdom' ▸ hζ)
  have ho : IsOpen dom' := by
    rw [hdom']
    exact isOpen_connectionDomain hθ
  exact ⟨h.isAnalyticOn_interior_extendFamily_restrictFamily ho, h.continuous_repr_restrictFamily⟩

/-- **The reblocked `E_0^#` is bounded at every scale map** (reduction of the norm clause of
[NL1, prop:rgnl-scaled-correction] at `k = 0` to eq:rgnl-F-bound at `k = 0` at the scaled pairs,
any leg map `f` and data; the `k = 0` form of
`activityNorm_reblockFamily_chamberFluctuationLogarithm_le`; NOT the source statement, the premise
`hFb` is owed, Divergences NLM1-8.1-M′): on the `M`-cubes `(ℤ/L K_c)³` (`s_c L K_c = L M K'`,
`M L K_c = L M K'`, `L` odd), if at every `ζ ∈ dom'` the local terms `F(z, Y; ζ_L)` obey
`36 c_X² K₀² e^{1/4-5ε} e^{-(κ-2κ₀-2) d_M(Y)}` (`hFb`), `f` does not inflate the generators, and
`κ ≥ 7κ₀ + 7`, `L(κ - 6κ₀ - 4) - 1 ≥ κ`, `c_S e^{1/4-5ε} ≤ 1`, `c_S L³ e^ε ≤ 1`, then the
reblocking `∑_{X̄^L = LY} f E_0^#(X; ζ_L)` has norm at most `e^{1/4-6ε}` on `dom'`. The locality
premises are proved (`levelZeroFiniteActivity_mem_localSubalgebra`,
`dependsOn_levelZeroFiniteActivity_box`); the level-zero Gaussian has `‖ν⁻¹‖ = 48 = w_W²`. -/
theorem activityNorm_reblockFamily_levelZeroFluctuationLogarithm_le {sc Kc : ℕ} [NeZero Kc]
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*} [DecidableEq B]
    (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
    (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ)) (q α : ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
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
    {κ e ε : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 < e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hFb : ∀ ζ ∈ dom', ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ
          Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ
            Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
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
    activityNorm w' κ (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
      scale (fun X ζ ↦ levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ
        X ζ)) ≤
      ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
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
  exact activityNorm_reblockFamily_fluctuationActivity_le wl (Real.sqrt 48)
    (fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
    (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.boxGaussian p₀) scale (Real.sqrt_nonneg _) hν
    (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) × s ↦ cubeIndex sc (L * Kc) v.1.1) lblk
    (sup := (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod (L * Kc))))
    (V := fun ζ Y ↦ liftContinuous _ _ fun z ↦
      levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
        (weakenedBasisFluctuation (L ^ 0) L M (L * Kc) M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y)
    (fun t ↦ h𝒴 t.1 t.2) Subtype.val_injective
    (fun ζ _ t ↦ liftContinuous_mem_fieldLocal _ wl (Real.sqrt 48) _ lblk t.1
      (fun _ ↦ levelZeroFiniteActivity_mem_localSubalgebra γ w ρ p β ℓ m Γ bL τ q α L hsK hsc m'
        _ 𝒳 _ t.1)
      (dependsOn_levelZeroFiniteActivity_box (sc := sc) γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 hL hMK b p₀
        lblk hlblk (scale ζ) t.1)) hκ he hcS
    (fun ζ hζ t ↦ norm_liftContinuous_le (hH t.1) (hFb ζ hζ t.1 t.2)) hΛ h𝒳' f hw' hf hLκ hcSL

/-- **Reduction of the norm clause of [NL1, prop:rgnl-scaled-correction] at `k = 0` to
eq:rgnl-F-bound at `k = 0`** (QED3.tex 31a47c5 l.12526–12530 at `k = 0`, `E_0 = 0`, NOT the
source statement; the premise `hFb` is owed, Divergences NLM1-8.1-M′): if at every connection pair
`ζ ∈ dom'` the level-zero local terms `F(z, Y)` at the scaled pair `(𝒜_L + A_χ, 𝒞_L)` obey
`‖F(z, Y)‖_{(h_0/4; w_W)} ≤ 36 c_X² K₀² e^{1/4-5ε} e^{-(κ-2κ₀-2) d_M(Y)}` at every box point
(`hFb`), then `‖E_0^*‖_1^x ≤ e^{1/4-6ε}` on `dom'`, measured at the printed level-`1` weights
`h_1 = ((L^{1/2} e)^{-1/4}, (L^{1/2} e)^{-1/4+ε})`, under the printed conditions `L ≥ 4`,
`κ ≥ 7κ₀ + 7`, `L(κ - 6κ₀ - 4) - 1 ≥ κ`, `c_S e^{1/4-5ε} ≤ 1`, `c_S L³ e^ε ≤ 1` (l.12555–12573).
The level-zero data are the source's: the fluctuation Gaussian `ν = 1/48`, `w_W = √48`
(`‖ν⁻¹‖ = 48 = w_W²`), the old weights `h_0/4` (`hwl`). The locality premise of the cluster
logarithm is proved, not assumed: the fluctuation generators of `F(Y)` lie over `Y`
(`levelZeroFiniteActivity_mem_localSubalgebra`) and `F(Y)` reads the box coordinates over `Y`
only (`dependsOn_levelZeroFiniteActivity_box`, labels `lblk`, witness `exists_lblk`); the leg
scaling does not inflate the generators (`weightedCoeffNorm_ι_chamberLegScaling_le`). Witnesses
of the constants: `levelZeroScaled_rate_le`, `eventually_levelZeroScaled_smallCharge`. -/
theorem activityNorm_levelZeroScaledCorrection_le
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ)
    [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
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
    {κ e ε : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 < e) (hα : 0 ≤ α) (hε : ε ≤ 1 / 4)
    (hwl : ∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1)
    (hcSL : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * L ^ 3 * e ^ ε ≤ 1)
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))}
    (hFb : ∀ ζ ∈ dom', ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
            (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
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
      (levelZeroScaledCorrection γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 b p₀ wl 𝒴 Λ 𝒳') ≤
      ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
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
  have hB := activityNorm_reblockFamily_levelZeroFluctuationLogarithm_le (sc := L ^ 0 * M)
    (Kc := K') γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl h𝒴 hΛ h𝒳'
    (fun ζ ↦ ((connectionScale L (L ^ 0) (M * K') ζ).1 +
      (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), (connectionScale L (L ^ 0) (M * K') ζ).2))
    (by ring) hsc hL (by ring) lblk hlblk hκ he hcS hFb _ hw' hf hLκ hcSL
  unfold levelZeroScaledCorrection
  unfold reblockFamily at hB ⊢
  beta_reduce at hB ⊢
  exact hB

/-- **The rate condition of the norm reduction is satisfiable** (witness of `hκ`, `hLκ` of
`activityNorm_levelZeroScaledCorrection_le`): for `L ≥ 7` the rate `κ = 7κ₀ + 7` obeys
`κ ≤ L(κ - 6κ₀ - 4) - 1`. -/
theorem levelZeroScaled_rate_le {L : ℝ} (hL : 7 ≤ L) :
    7 * decay₀ + 7 ≤ L * ((7 * decay₀ + 7) - 6 * decay₀ - 4) - 1 := by
  have h0 := decay₀_nonneg
  nlinarith [mul_nonneg (sub_nonneg.2 hL) (by linarith : (0 : ℝ) ≤ decay₀ + 3)]

/-- **The small-charge conditions of the norm reduction hold below a charge ceiling** (witness of
`hcS`, `hcSL` of `activityNorm_levelZeroScaledCorrection_le`): for every rate `κ`, block factor
`L` and `0 < ε ≤ 1/200`, both `c_S e^{1/4-5ε} ≤ 1` and `c_S L³ e^ε ≤ 1` hold for every small
positive charge `e`. -/
theorem eventually_levelZeroScaled_smallCharge (κ L : ℝ) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 200) :
    ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1 ∧
        10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * L ^ 3 * e ^ ε ≤ 1 :=
  (eventually_mul_rpow_le _ one_pos (by linarith)).and (eventually_mul_rpow_le _ one_pos hε0)

end LevelZeroScaled

end AbelianGauge
