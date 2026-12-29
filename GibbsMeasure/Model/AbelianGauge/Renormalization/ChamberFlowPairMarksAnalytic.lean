/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStopConstants
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairMarksContinuous
public import GibbsMeasure.Mathlib.Analysis.Analytic.Integral

/-!
# The terminal ratio at the marks is analytic in the marks

QED3.tex 31a47c5 prop:interacting-factor: the normalized terminal ratio
`R_tm(t; θ, A) = Y_*^x(A + c_θ; 𝒞(t)) / Y_*^x(A + c_θ; 0)` "is nonzero, continuous in
`(t, θ, A)` on `𝔻(t_x^+) × ℝ³ × {A ∈ V_t(T_*^0) : χ_*(A) = 1}`, and analytic in `t`"
(l.18095–18104). Here: the fine weight is entire in its connection, the iterated box density is
entire in the external field, and at the stop of the tuned trajectory `R_tm` is continuous on
the print's set, with a zero-mark denominator of positive real part, and analytic in the marks.

In `AbelianGauge`:

* `differentiable_fineWeight`.
* `analyticOnNhd_towerFineDensity`.
* `exists_constants_continuousOn_chamberTerminalDensity_add_twist_div_marks`.
* `exists_constants_analyticOnNhd_chamberTerminalDensity_add_twist_div_marks`.

## References

* QED3.tex 31a47c5: l.14085–14089, l.14142–14147, l.18088–18106, l.18136–18139.
-/

@[expose] public section

section FineWeightAnalytic

open Matrix Finset MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian
  AffineSignedPerm CubicalCell

namespace AbelianGauge

/-- **The fine weight is entire in its complex connection** (QED3.tex 31a47c5
eq:term-fine-weight l.14085–14089): the entries of `D^ch[qB] + m` are affine in the link phases
`e^{i q B_b}` and their inverses, so `B ↦ w_N(B)` is complex differentiable. -/
theorem differentiable_fineWeight {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X]
    [Fintype X] {s : Type*} [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) (εv q M m : ℝ) :
    Differentiable ℂ (fineWeight p γ w ρ εv q M m) := by
  have hlink : ∀ b : CubicalCell X (Fin (n + 1)) 1,
      Differentiable ℂ fun B : LatticeLink X (Fin (n + 1)) → ℂ ↦ linkPhaseC q B b := by
    intro b
    unfold linkPhaseC
    exact ((differentiable_apply _).const_mul _).cexp
  have hbond : ∀ x i, Differentiable ℂ fun B : LatticeLink X (Fin (n + 1)) → ℂ ↦
      bondPhaseC p (linkPhaseC q B) x i := by
    intro x i
    unfold bondPhaseC
    split_ifs
    · exact hlink _
    · exact (hlink _).inv fun B ↦ Complex.exp_ne_zero _
    · exact differentiable_const _
  have he : ∀ a c, Differentiable ℂ fun B : LatticeLink X (Fin (n + 1)) → ℂ ↦
      chamberDiracC p γ w ρ (M + m) (linkPhaseC q B) a c := by
    intro a c
    simp only [chamberDiracC_apply]
    refine (differentiable_const _).sub (Differentiable.fun_sum fun i _ ↦ ?_)
    split_ifs
    · exact (hbond _ _).mul (differentiable_const _)
    · exact differentiable_const _
  have hdet : Differentiable ℂ fun B : LatticeLink X (Fin (n + 1)) → ℂ ↦
      (chamberDiracC p γ w ρ (M + m) (linkPhaseC q B)).det := by
    classical
    simp only [Matrix.det_apply]
    refine Differentiable.fun_sum fun σ _ ↦ ?_
    have hp : ∀ t : Finset ((X × SignedPerm (Fin (n + 1))) × s),
        Differentiable ℂ fun B : LatticeLink X (Fin (n + 1)) → ℂ ↦
          ∏ i ∈ t, chamberDiracC p γ w ρ (M + m) (linkPhaseC q B) (σ i) i := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | @insert i t hi ih =>
        simp only [Finset.prod_insert hi]
        exact (he (σ i) i).mul ih
    exact (hp Finset.univ).const_smul _
  change Differentiable ℂ fun B ↦ fineWeight p γ w ρ εv q M m B
  simp only [fineWeight, div_eq_mul_inv]
  exact ((differentiable_const _).mul hdet).mul_const _

/-- **The iterated box density is entire in the complex external field** (QED3.tex 31a47c5
thm:term-density, the right side of eq:term-iterated-density l.14142–14147, as a function of
`a`): the integrand `w_N(A_0^↓(A, ζ) + a)` is entire in `a` (`differentiable_fineWeight`) and
bounded on compact sets of `a` uniformly on the compact box, so the integral is analytic
(`analyticOnNhd_integral_of_locally_dominated`). -/
theorem analyticOnNhd_towerFineDensity {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
    {L : ℕ} [NeZero L] (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin (n + 1)) L))
    (k N : ℕ) [NeZero N] (qb : Fin k → ℝ) (εv q M m : ℝ)
    (A : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) :
    AnalyticOnNhd ℂ (fun a : LatticeLink (Fin (n + 1) → ZMod (towerSize L N k)) (Fin (n + 1)) →
        ℂ ↦ towerFineDensity L γ w ρ b k N qb εv q M m a A) Set.univ := by
  have hf : Continuous fun x : (LatticeLink (Fin (n + 1) → ZMod (towerSize L N k))
        (Fin (n + 1)) → ℂ) × (TowerBasisIndex (Fin (n + 1)) L κ N k → ℝ) ↦
      fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
        ((fun l ↦ (towerFieldOfBasis (Fin (n + 1)) L b k N A x.2 l : ℂ)) + x.1) :=
    (continuous_fineWeight _ γ w ρ εv q M m).comp ((continuous_pi fun l ↦
      Complex.continuous_ofReal.comp ((continuous_apply l).comp
        ((continuous_towerFieldOfBasis_uncurry b k N).comp
          (continuous_const.prodMk continuous_snd)))).add continuous_fst)
  have hbox : IsCompact (towerBox (Fin (n + 1)) L (κ := κ) k N qb) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hW := differentiable_fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
  unfold towerFineDensity
  refine analyticOnNhd_integral_of_locally_dominated isOpen_univ
    (fun a _ ↦ (hf.comp ((continuous_const (y := a)).prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦
      (hW.comp ((differentiable_const _).add differentiable_id)).differentiableOn) ?_
  intro a₀ _
  obtain ⟨C, hC⟩ := ((isCompact_closedBall a₀ 1).prod hbox).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨1, one_pos, fun _ ↦ C, integrable_const C, ?_⟩
  refine (ae_restrict_iff' hbox.isClosed.measurableSet).2 (Filter.Eventually.of_forall ?_)
  intro z hz a ha
  exact hC (a, z) ⟨Metric.ball_subset_closedBall ha, hz⟩


end AbelianGauge

end FineWeightAnalytic

section MarksAnalytic

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ContDiff

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- REDUCTION on the remaining numerical premises of
`exists_constants_forall_re_towerFineDensity_pos_of_tunedFlowStop` (named first, all standing;
its external families `𝔓_i`, absent from its conclusion, are taken zero) and on the data and
probe hypotheses of `continuousOn_chamberTerminalDensity_add_twist_div_marks`. WEAKER THAN THE
PRINT, said first: of the clauses of eq:interacting-terminal-ratio (l.18102–18106) only the
continuity; `ρ = 1/2`; `{χ_*(A) = 1}` read as `A ∈ terminalSmall P` with `dirMean A = 0`; the
marks on a finite set `F` of cells; the items of the statements composed.

**The terminal ratio at the marks is continuous on the print's set** (QED3.tex 31a47c5
eq:interacting-terminal-ratio l.18095–18103): with `𝒮`, `M₀`, `c_δ` bound before `L`, at the
stop level `j + 1 = k_*`, `(t, θ, A) ↦ Y_*^x(A + c_θ; 𝒞(t)) / Y_*^x(A + c_θ; 0)` is continuous
on `𝔻(t_x^+) × ℝ³ × {A}`, with no condition on the denominator: the condition of
`continuousOn_chamberTerminalDensity_add_twist_div_marks` is discharged by the positive real
part of the zero-mark density
(`exists_constants_forall_re_towerFineDensity_pos_of_tunedFlowStop`, l.18136–18139). -/
theorem exists_constants_continuousOn_chamberTerminalDensity_add_twist_div_marks {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ (pc : ℕ) (η e B rβ h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z v : ProbeSpace)
        (F : Finset (Fin 3 → ℕ)),
      towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) = L * pc →
      0 < η → η ≤ 1 → 0 < e → 0 < B → 0 ≤ rβ → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) →
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ rβ) →
      (∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B) →
      (∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) →
      η * (L : ℝ) ^ (j + 1) ≤ h →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ rβ + 2 →
        ∀ μ, (pc : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8) →
      (∀ u ∈ F, ∀ μ, u μ < 2 * L) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ e * √h →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ (K' : ℕ) [NeZero K'] (cκ cfl : ℝ)
        (wt : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt g)],
      2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) * terminalCalibConst CP γP CF γF *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      (L ^ (j + 1) * L ^ m) * K' = L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      L ^ (j + 1) ∣ L ^ (j + 1) * L ^ m →
      Odd (L ^ (j + 1) * L ^ m / L ^ (j + 1)) →
      3 * (L ^ (j + 1) * L ^ m) + L ^ (j + 1) ≤ L ^ (j + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      4 * L ^ (j + 1) < L ^ (j + 1) * L ^ m →
      M₀ * ((L ^ (j + 1) : ℕ) : ℝ) ≤ ((L ^ (j + 1) * L ^ m : ℕ) : ℝ) →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ → 0 ≤ cfl →
      8 * terminalCalibConst CP γP CF γF ^ 2 * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + ((L : ℝ) ^ (j + 1) * depthMass L mbar K)⁻¹) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ + 5 * cfl + 6) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ y, ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1)) with y ∈ Z,
        Real.exp (-κd * size (L * chamberFlowSide L m T K (j + 1)) Z) ≤ cκ) →
      (∀ g, wt g = (terminalCalibConst CP γP CF γF)⁻¹ *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-(1 / 4) + ε)) →
      ContinuousOn (fun s : ((Fin 3 → ℕ) → ℂ) × (Fin 3 → ℝ) ×
          (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) ↦
      chamberTerminalDensity (1 / 2) ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) 0 0
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm (1 / 2) L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ (chamberFlowPairActivity (1 / 2) L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep (1 / 2) L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (s.2.2 +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ s.2.1 l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            (fun l' : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u ∈ F, s.1 u * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
              (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)) /
      chamberTerminalDensity (1 / 2) ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) 0 0
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm (1 / 2) L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ (chamberFlowPairActivity (1 / 2) L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep (1 / 2) L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (s.2.2 +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ s.2.1 l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) 0)
      {s | (∀ u ∈ F, ‖s.1 u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε)) ∧
        s.2.2 ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P ∧
        dirMean s.2.2 = 0} := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_constants_forall_re_towerFineDensity_pos_of_tunedFlowStop hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  refine ((H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).and
    (continuousOn_chamberTerminalDensity_add_twist_div_marks (ρ := 1 / 2) (by norm_num)
      (by norm_num) L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0)).mono
    fun m hm p ↦ ?_
  obtain ⟨HP, HC⟩ := hm
  obtain ⟨ē₁, hē₁, H1⟩ := HP p
  obtain ⟨ē₂, hē₂, H2⟩ := HC p
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, ?_⟩
  intro CP γP hCP hγP hLan CF γF hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop j hj pc η e B rβ h β z v F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm hF hesh P hP0
    hPle K' _ cκ cfl wt _ hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl h8 h4b he18 hpol hwt
  have hpos := H1 hCP hγP hLan hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    (hstop.trans (min_le_left _ _)) (fun _ _ _ ↦ 0) (fun _ _ ↦ rfl) j hj P hP0 hPle K' cκ cfl wt
    hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl h8 h4b he18 hpol hwt
  exact (H2 r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    (hstop.trans (min_le_right _ _)) j hj pc η e B rβ h β z v F hpc hη hη1 he hB hrβ hβ hβz hB₁
    hB₂ hah hadm hF hesh P hP0 hPle).mono fun s hs ↦
      ⟨hs.1, hs.2.1, hs.2.2, Complex.ne_zero_of_re_pos (hpos s.2.1 s.2.2 hs.2.1 hs.2.2)⟩

/-- REDUCTION on the remaining numerical premises of
`exists_constants_forall_re_towerFineDensity_pos_of_tunedFlowStop` (named first, all standing;
its external families `𝔓_i`, absent from its conclusion, are taken zero) and on the data and
probe hypotheses of
`exists_chargeCeiling_chamberTerminalDensity_add_twist_div_eq_towerFineDensity_div_marks`.
WEAKER THAN THE PRINT, said first: of the clauses of eq:interacting-terminal-ratio
(l.18102–18106) only the analyticity in `t`; NOT stated: that `R_tm` is nonzero at `t ≠ 0` and
its logarithm `𝒢` (both rest on the complex-mark factor bound eq:interacting-factor-bound,
l.18088–18093); `ρ = 1/2`; the marks on a finite set `F` of cells, indexed by `F`; the items of
the statements composed.

**The terminal ratio at the marks is analytic in the marks** (QED3.tex 31a47c5
eq:interacting-terminal-ratio l.18095–18104): with `𝒮`, `M₀`, `c_δ` bound before `L`, at the
stop level `j + 1 = k_*`, for every `θ` and every mean-zero real `A` with `|curl A| ≤ P`,
`t ↦ Y_*^x(A + c_θ; 𝒞(t)) / Y_*^x(A + c_θ; 0)` is analytic on the open polydisc. Proof: on the
polydisc it is the quotient of the tower fine densities
(`exists_chargeCeiling_chamberTerminalDensity_add_twist_div_eq_towerFineDensity_div_marks`); the
numerator is the entire `analyticOnNhd_towerFineDensity` composed with the affine field of the
marks, the denominator a constant of positive real part
(`exists_constants_forall_re_towerFineDensity_pos_of_tunedFlowStop`, l.18136–18139). -/
theorem exists_constants_analyticOnNhd_chamberTerminalDensity_add_twist_div_marks {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ (pc : ℕ) (η e B rβ h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z v : ProbeSpace)
        (F : Finset (Fin 3 → ℕ)),
      towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) = L * pc →
      0 < η → η ≤ 1 → 0 < e → 0 < B → 0 ≤ rβ → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) →
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ rβ) →
      (∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B) →
      (∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) →
      η * (L : ℝ) ^ (j + 1) ≤ h →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ rβ + 2 →
        ∀ μ, (pc : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8) →
      (∀ u ∈ F, ∀ μ, u μ < 2 * L) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ e * √h →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ (K' : ℕ) [NeZero K'] (cκ cfl : ℝ)
        (wt : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt g)],
      2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) * terminalCalibConst CP γP CF γF *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      (L ^ (j + 1) * L ^ m) * K' = L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      L ^ (j + 1) ∣ L ^ (j + 1) * L ^ m →
      Odd (L ^ (j + 1) * L ^ m / L ^ (j + 1)) →
      3 * (L ^ (j + 1) * L ^ m) + L ^ (j + 1) ≤ L ^ (j + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      4 * L ^ (j + 1) < L ^ (j + 1) * L ^ m →
      M₀ * ((L ^ (j + 1) : ℕ) : ℝ) ≤ ((L ^ (j + 1) * L ^ m : ℕ) : ℝ) →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ → 0 ≤ cfl →
      8 * terminalCalibConst CP γP CF γF ^ 2 * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + ((L : ℝ) ^ (j + 1) * depthMass L mbar K)⁻¹) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ + 5 * cfl + 6) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ y, ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1)) with y ∈ Z,
        Real.exp (-κd * size (L * chamberFlowSide L m T K (j + 1)) Z) ≤ cκ) →
      (∀ g, wt g = (terminalCalibConst CP γP CF γF)⁻¹ *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-(1 / 4) + ε)) →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      AnalyticOnNhd ℂ (fun t : F → ℂ ↦
      chamberTerminalDensity (1 / 2) ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) 0 0
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm (1 / 2) L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ (chamberFlowPairActivity (1 / 2) L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep (1 / 2) L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            (fun l' : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u ∈ F, (if hu : u ∈ F then t ⟨u, hu⟩ else 0) * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
              (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)) /
      chamberTerminalDensity (1 / 2) ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) 0 0
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm (1 / 2) L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ (chamberFlowPairActivity (1 / 2) L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep (1 / 2) L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) 0)
      {t : F → ℂ | ∀ u, ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε)} := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_constants_forall_re_towerFineDensity_pos_of_tunedFlowStop hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  refine ((H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).and
    (exists_chargeCeiling_chamberTerminalDensity_add_twist_div_eq_towerFineDensity_div_marks
      (ρ := 1 / 2) (by norm_num) (by norm_num) L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar
      hα p0)).mono fun m hm p ↦ ?_
  obtain ⟨HP, HF⟩ := hm
  obtain ⟨ē₁, hē₁, H1⟩ := HP p
  obtain ⟨ē₃, hē₃, H3⟩ := HF p
  refine ⟨min ē₁ ē₃, lt_min hē₁ hē₃, ?_⟩
  intro CP γP hCP hγP hLan CF γF hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop j hj pc η e B rβ h β z v F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm hF hesh P hP0
    hPle K' _ cκ cfl wt _ hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl h8 h4b he18 hpol hwt
    θ A hA hmean
  have hpos := H1 hCP hγP hLan hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    (hstop.trans (min_le_left _ _)) (fun _ _ _ ↦ 0) (fun _ _ ↦ rfl) j hj P hP0 hPle K' cκ cfl wt
    hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl h8 h4b he18 hpol hwt θ A hA hmean
  have H3' := H3 r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    (hstop.trans (min_le_right _ _)) j hj pc η e B rβ h β z v F hpc hη hη1 he hB hrβ hβ hβz hB₁
    hB₂ hah hadm hF hesh
  have hext : ∀ u, Differentiable ℂ fun t : F → ℂ ↦ (if hu : u ∈ F then t ⟨u, hu⟩ else 0) := by
    intro u
    by_cases hu : u ∈ F
    · simp only [dite_eq_left hu]
      exact differentiable_apply _
    · simp only [dite_eq_right hu]
      exact differentiable_const _
  have hlin : Differentiable ℂ fun t : F → ℂ ↦
      (fun l : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
        ∑ u ∈ F, (if hu : u ∈ F then t ⟨u, hu⟩ else 0) * ((e⁻¹ * periodizedSource
          (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
          (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
        chamberSeamField
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) := by
    refine Differentiable.add (differentiable_pi.2 fun l ↦ ?_) (differentiable_const _)
    exact Differentiable.fun_sum fun u _ ↦ (hext u).mul_const _
  have hTw := analyticOnNhd_towerFineDensity chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) bE
    (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
    (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
    (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).2
    (Real.exp (-depthLogCharge L vK K))
    (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
    (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).1
    (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
      (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))))
  refine AnalyticOnNhd.congr ?_ (fun t _ ↦ ((hTw _ (Set.mem_univ _)).comp
    (hlin.analyticAt_of_finiteDimensional t)).div analyticAt_const
    (Complex.ne_zero_of_re_pos hpos)) ?_
  · rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun u ↦ isOpen_lt
      ((continuous_norm.comp (continuous_apply u)).mul continuous_const) continuous_const
  · intro t ht
    exact (H3' (fun u ↦ if hu : u ∈ F then t ⟨u, hu⟩ else 0)
      (fun u hu ↦ by simpa only [dite_eq_left hu] using ht ⟨u, hu⟩) P hP0 hPle θ A hA hmean).symm

end AbelianGauge

end MarksAnalytic
