/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepContinuous
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEvenAnalytic

/-!
# The evaluated interaction of the step is holomorphic in the connection data

QED3.tex 31a47c5 eq:rg-step-interaction-action (l.10636–10646) at the two-field domain of
prop:interacting-factor: "The inclusion `R̃_* + 𝔛_* ⊂ G̃_*` makes all these maps analytic; the
activity kernels are analytic in `(A, C)`" (l.18057–18059). On every set of connection pairs
`(𝒜, 𝒞)` where the fine block operator at `𝒜 + 𝒞 + A_χ` is invertible and the activity
coefficients are complex differentiable, the coefficients of `I_k^x[m, 𝓔](𝒜, 𝒞)` are complex
differentiable; along a complex differentiable curve of pairs into such a set the interaction is
an analytic map into the even Grassmann algebra (the interaction `V` of the terminal ratio,
RRM1 Propositions 6.1 and 7.1, `AffineSignedPerm.exists_log_terminalDensity_ratio`).

* `AbelianGauge.differentiableOn_chamberPairQuotient_apply`: the entries of the chamber Hölder
  quotients are holomorphic in the pair.
* `AbelianGauge.differentiableOn_repr_chamberStepInteraction`: the coefficients of the evaluated
  interaction are holomorphic in the pair (the holomorphic twin of
  `continuousOn_repr_chamberStepInteraction`).
* `AbelianGauge.analyticOnNhd_chamberStepInteraction_of_curve`: along a holomorphic curve the
  interaction is analytic as a map into `WeightedEven`.
* `AbelianGauge.exists_analyticOnNhd_chamberStepInteraction_probe`: along one probe line
  `t ↦ (𝒜, t ĉ)` for an activity holomorphic on a set of pairs.

## References

* QED3.tex 31a47c5: eq:rg-step-interaction-action l.10636–10646, l.18050–18062.
* RRM1: *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`),
  Propositions 6.1 and 7.1.
-/

@[expose] public section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian EuclideanSpace ZMod

namespace AbelianGauge

open AffineSignedPerm Extraction

section Chamber

variable (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ)
  [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]

omit [NeZero L] [NeZero N] [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] in
/-- **The entries of the chamber Hölder quotients are holomorphic in the connection pair**, at
the total connection `𝒜 + 𝒞 + c` and at its negative (`Matrix.holderQuotient_apply_of_scalar`;
the transports are entire, `differentiableOn_pairTransport_holderPair`). -/
theorem differentiableOn_chamberPairQuotient_apply (q α : ℝ)
    (c : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (U : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)))
    (i : HolderPair T sc × (Fin 2 ⊕ Fin 2)) (j : ChamberSite T × (Fin 2 ⊕ Fin 2)) :
    DifferentiableOn ℂ (fun y ↦ chamberPairQuotient L k sc q α (y.1 + y.2 + c) i j) U ∧
      DifferentiableOn ℂ (fun y ↦ chamberPairQuotient L k sc q α (-(y.1 + y.2 + c)) i j) U := by
  have hU := differentiableOn_pairTransport_holderPair sc q c U
  simp only [chamberPairQuotient, Matrix.holderQuotient_apply_of_scalar, div_eq_mul_inv]
  constructor
  · apply DifferentiableOn.mul_const
    apply DifferentiableOn.sub_const
    split_ifs
    · exact hU.1 i.1
    · exact differentiableOn_const _
  · apply DifferentiableOn.mul_const
    apply DifferentiableOn.sub_const
    split_ifs
    · exact hU.2 i.1
    · exact differentiableOn_const _

/-- **The coefficients of the evaluated interaction of the step are holomorphic in the connection
pair** (QED3.tex 31a47c5 eq:rg-step-interaction-action l.10636–10646, l.18057–18059): on every
set `U` of pairs `(𝒜, 𝒞)` where `F_∞(𝒜 + 𝒞 + A_χ)` is invertible and the activity coefficients
are complex differentiable, the coefficients of `I_k^x[m, 𝓔](𝒜, 𝒞)` (`chamberStepInteraction`)
are complex differentiable: the field maps `H_k`, `H̄_k` (`analyticOnNhd_meanFieldC_apply`), the
Hölder quotients (`differentiableOn_chamberPairQuotient_apply`) and the substitution
(`differentiableOn_repr_stepInteraction_of_matrix`). -/
theorem differentiableOn_repr_chamberStepInteraction (hT : T = L ^ k * N)
    (cube : ChamberSite T → Cb) (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ)
    (Pol : Finset (Finset Cb))
    {𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    {U : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))}
    (h𝓔 : ∀ X S, DifferentiableOn ℂ
      (fun y ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (𝓔 X (y.1, y.2)) S) U)
    (hF : ∀ y ∈ U, (blockedOperatorC (n := 2) (torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (y.1 + y.2 + chamberSeamField T αχ))
      (chamberSitePhase L k q (y.1 + y.2 + chamberSeamField T αχ))).det ≠ 0)
    (S : Finset (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) :
    DifferentiableOn ℂ (fun y ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 y.1 y.2) S) U := by
  have hδ : ∀ i j, DifferentiableOn ℂ (fun y : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ↦
        chamberPairQuotient L k sc q α (y.1 + y.2 + chamberSeamField T αχ) i j) U :=
    fun i j ↦
      (differentiableOn_chamberPairQuotient_apply L k sc q α (chamberSeamField T αχ) U i j).1
  have hδb : ∀ i j, DifferentiableOn ℂ (fun y : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ↦
        chamberPairQuotient L k sc q α (-(y.1 + y.2 + chamberSeamField T αχ)) i j) U :=
    fun i j ↦
      (differentiableOn_chamberPairQuotient_apply L k sc q α (chamberSeamField T αχ) U i j).2
  have hz := analyticOnNhd_linkPhaseC_pair q (chamberSeamField T αχ) U
  have hψ := analyticOnNhd_chamberSitePhase_pair L k q (chamberSeamField T αχ) U
  have hz0 : ∀ y ∈ U, ∀ l, linkPhaseC q (y.1 + y.2 + chamberSeamField T αχ) l ≠ 0 :=
    fun _ _ _ ↦ Complex.exp_ne_zero _
  have key := differentiableOn_repr_stepInteraction_of_matrix (torusCast T) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk sum_smul_bondDirection_standard cube
    (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
    (δ := fun (y : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)) ↦
      chamberPairQuotient L k sc q α (y.1 + y.2 + chamberSeamField T αχ))
    (δb := fun (y : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)) ↦
      chamberPairQuotient L k sc q α (-(y.1 + y.2 + chamberSeamField T αχ)))
    (z := fun (y : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)) ↦
      linkPhaseC q (y.1 + y.2 + chamberSeamField T αχ))
    (ψ := fun (y : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)) ↦
      chamberSitePhase L k q (y.1 + y.2 + chamberSeamField T αχ)) m Pol
    (𝓔 := fun (y : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)) X ↦ 𝓔 X (y.1, y.2))
    hz hz0 hψ hF hδ hδb h𝓔 S
  exact key

/-- **Along a holomorphic curve of connection pairs the evaluated interaction is analytic** (the
interaction `V` of RRM1 Propositions 6.1 and 7.1 at the step data, QED3.tex 31a47c5
l.18057–18062): for an open set `U ⊆ ℂ`, a curve `f` complex differentiable on `U` with values in
a set `V` of pairs where the fine block operator is invertible and the activity coefficients are
complex differentiable, and an even activity, there is an analytic map `W` into the even Grassmann
algebra of weight one with `W(t) = I_k^x[m, 𝓔](f(t))` (the premises `hVal`, `hV` of
`exists_oneCellFreeLog_and_oneCellError_of_activityBound_flowStop`)
(`differentiableOn_repr_chamberStepInteraction`,
`ExteriorAlgebra.WeightedEven.analyticOnNhd_of_repr`). -/
theorem analyticOnNhd_chamberStepInteraction_of_curve (hT : T = L ^ k * N)
    (cube : ChamberSite T → Cb) (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ)
    (Pol : Finset (Finset Cb))
    {𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔e : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    {V : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))}
    (h𝓔 : ∀ X S, DifferentiableOn ℂ
      (fun y ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (𝓔 X (y.1, y.2)) S) V)
    (hF : ∀ y ∈ V, (blockedOperatorC (n := 2) (torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (y.1 + y.2 + chamberSeamField T αχ))
      (chamberSitePhase L k q (y.1 + y.2 + chamberSeamField T αχ))).det ≠ 0)
    {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)}
    (hf : DifferentiableOn ℂ f U) (hfV : Set.MapsTo f U V) :
    ∃ W : ℂ → WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1,
      (∀ t, WeightedEven.val _ 1 (W t) =
        chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 (f t).1 (f t).2) ∧
      AnalyticOnNhd ℂ W U := by
  refine ⟨fun t ↦ ⟨chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 (f t).1 (f t).2,
    chamberStepInteraction_mem_even ρ μk L k N sc hT cube q α αχ m Pol h𝓔e (f t).1 (f t).2⟩,
    fun t ↦ rfl, ?_⟩
  exact WeightedEven.analyticOnNhd_of_repr _ _ fun S ↦
    ((differentiableOn_repr_chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol h𝓔 hF
      S).comp hf hfV).analyticOnNhd hU

end Chamber

/-- **The interaction along one probe is analytic** (the interaction `V` of RRM1 Propositions 6.1
and 7.1 along the line `t ↦ (𝒜, t ĉ)`, QED3.tex 31a47c5 l.18057–18062): for an even activity
whose coefficients are complex differentiable on a set `D` of connection pairs
(`Extraction.IsAnalyticOn`), a field `𝒜` and a probe `ĉ` with `(𝒜, t ĉ) ∈ D` and the fine block
operator at `𝒜 + t ĉ + A_χ` invertible for `|t| < τ`, the interaction `I_k^x[m, 𝓔](𝒜, t ĉ)` is an
analytic `WeightedEven`-valued map on that disc (`analyticOnNhd_chamberStepInteraction_of_curve`
along the line, with the set of pairs `D ∩ {F_k invertible}`). -/
theorem exists_analyticOnNhd_chamberStepInteraction_probe (ρ μk : ℝ) (L : ℕ) [NeZero L]
    (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ)
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) (Pol : Finset (Finset Cb))
    {𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔e : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    {D : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))} (h𝓔 : Extraction.IsAnalyticOn D 𝓔)
    (𝒜 : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (ĉ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    {τ : ℝ} (hmem : ∀ t ∈ Metric.ball (0 : ℂ) τ, (𝒜, fun l ↦ t * (ĉ l : ℂ)) ∈ D)
    (hdet : ∀ t ∈ Metric.ball (0 : ℂ) τ, (blockedOperatorC (n := 2) (ZMod.torusCast T)
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (𝒜 + (fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField T αχ))
      (chamberSitePhase L k q (𝒜 + (fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField T αχ))).det ≠ 0) :
    ∃ W : ℂ → WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1,
      (∀ t, WeightedEven.val _ 1 (W t) =
        chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 𝒜 (fun l ↦ t * (ĉ l : ℂ))) ∧
      AnalyticOnNhd ℂ W (Metric.ball 0 τ) := by
  let V : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)) := D ∩ {y | (blockedOperatorC (n := 2)
        (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μk (linkPhaseC q (y.1 + y.2 + chamberSeamField T αχ))
        (chamberSitePhase L k q (y.1 + y.2 + chamberSeamField T αχ))).det ≠ 0}
  have h𝓔V : ∀ X S, DifferentiableOn ℂ
      (fun y : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ↦
        (Pi.basisFun ℂ _).ExteriorAlgebra.repr (𝓔 X (y.1, y.2)) S) V := fun X S ↦ by
    simpa only [Prod.mk.eta] using (h𝓔 X S).mono Set.inter_subset_left
  have hF : ∀ y ∈ V, (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (y.1 + y.2 + chamberSeamField T αχ))
      (chamberSitePhase L k q (y.1 + y.2 + chamberSeamField T αχ))).det ≠ 0 :=
    fun _ hy ↦ hy.2
  let f : ℂ → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) := fun t ↦ (𝒜, fun l ↦ t * (ĉ l : ℂ))
  have hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) τ) :=
    (differentiableOn_const _).prodMk
      (differentiable_pi.2 fun l ↦ differentiable_id.mul_const _).differentiableOn
  have hfV : Set.MapsTo f (Metric.ball (0 : ℂ) τ) V := fun t ht ↦ ⟨hmem t ht, hdet t ht⟩
  obtain ⟨W, hW, hWa⟩ := analyticOnNhd_chamberStepInteraction_of_curve ρ μk L k N sc hT cube q α
    αχ m Pol h𝓔e h𝓔V hF Metric.isOpen_ball hf hfV
  exact ⟨W, hW, hWa⟩

end AbelianGauge

/-- info: 'AbelianGauge.differentiableOn_chamberPairQuotient_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.differentiableOn_chamberPairQuotient_apply

/-- info: 'AbelianGauge.differentiableOn_repr_chamberStepInteraction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.differentiableOn_repr_chamberStepInteraction

/-- info: 'AbelianGauge.analyticOnNhd_chamberStepInteraction_of_curve' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_chamberStepInteraction_of_curve

/-- info: 'AbelianGauge.exists_analyticOnNhd_chamberStepInteraction_probe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_analyticOnNhd_chamberStepInteraction_probe
