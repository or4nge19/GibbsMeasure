/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepIntegrable

/-!
# Toward the chamber instance of the holomorphy of the step's input density

Ingredients of the chamber instance of `ChamberStepIntegrable` (QED3.tex 31a47c5
eq:rg-step-interaction-action l.10636–10646; l.10705, l.12845–12847). The instance itself (the
coefficients of `chamberStepInteraction` holomorphic in the pair `(𝒜, 𝒞)`) is owed: its proof
from these lemmas exceeds the elaboration budget in one declaration and has to be split further.

* `chamberStepInteraction_eq_stepInteraction`: the evaluated interaction of the step is the generic
  `stepInteraction` at the chamber data (definitional).
* `differentiableOn_evalMatrix_apply`, `differentiableOn_repr_stepInteraction_of_matrix`: the
  generic interaction is holomorphic for holomorphic Hölder matrices.
* `differentiableOn_pairTransport_holderPair`: the transports of the chamber Hölder pairs are
  holomorphic in the pair `(𝒜, 𝒞)`.

## References

* QED3.tex 31a47c5: eq:rg-step-interaction-action l.10636–10646, l.10705, l.12845–12847.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian EuclideanSpace ZMod

namespace AbelianGauge

open AffineSignedPerm Extraction

section GenericMatrix

open AffineSignedPerm

/-- The entries of an evaluation matrix `evalMatrix H δ` are holomorphic where those of `H` and
`δ` are. -/
theorem differentiableOn_evalMatrix_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {V C Q : Type*} [Fintype C] {H : E → Matrix C V ℂ} {δ : E → Matrix Q C ℂ}
    (hH : ∀ i j, DifferentiableOn ℂ (fun e ↦ H e i j) U)
    (hδ : ∀ i j, DifferentiableOn ℂ (fun e ↦ δ e i j) U) (j : V) (i : C ⊕ Q) :
    DifferentiableOn ℂ (fun e ↦ evalMatrix (H e) (δ e) j i) U := by
  rcases i with a | q
  · simpa only [evalMatrix_apply_inl] using hH a j
  · simp only [evalMatrix_apply_inr]
    exact DifferentiableOn.fun_sum fun c _ ↦ (hδ q c).mul (hH c j)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
  {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) [LinearOrder (B × s)]
  {Q Cb : Type*} [Fintype Q] [Fintype Cb] [DecidableEq Cb]
  [LinearOrder (((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s))]

/-- **The coefficients of the evaluated interaction are holomorphic in the connection data**, for
holomorphic Hölder matrices `δ`, `δ̄` (the form of `differentiableOn_repr_stepInteraction` with
the Hölder matrices as data). -/
theorem differentiableOn_repr_stepInteraction_of_matrix
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (cube : X × SignedPerm (Fin (n + 1)) → Cb) (ν : ℝ)
    {δ δb : E → Matrix (Q × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : E → X → ℂˣ} (m : ℂ)
    (Pol : Finset (Finset Cb))
    {𝓔 : E → Finset Cb →
      ExteriorAlgebra ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ)}
    (hz : ∀ l, AnalyticOnNhd ℂ (fun e ↦ z e l) U) (hz0 : ∀ e ∈ U, ∀ l, z e l ≠ 0)
    (hψ : ∀ v, AnalyticOnNhd ℂ (fun e ↦ (ψ e v : ℂ)) U)
    (hF : ∀ e ∈ U, (blockedOperatorC p γ w ρ β η b μ (z e) (ψ e)).det ≠ 0)
    (hδ : ∀ i j, DifferentiableOn ℂ (fun e ↦ δ e i j) U)
    (hδb : ∀ i j, DifferentiableOn ℂ (fun e ↦ δb e i j) U)
    (h𝓔 : ∀ Y S, DifferentiableOn ℂ (fun e ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (𝓔 e Y) S) U)
    (S : Finset ((B × s) ×ₗ Fin 2)) :
    DifferentiableOn ℂ (fun e ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (stepInteraction p γ w ρ β η b μ cube ν (δ e) (δb e) (z e) (ψ e) m Pol (𝓔 e)) S) U := by
  have hH := analyticOnNhd_meanFieldC_apply p γ w ρ β η b μ hz hz0 hψ hF
  have hHb : ∀ a c, AnalyticOnNhd ℂ
      (fun e ↦ barMeanFieldC p γ w ρ β η b μ (z e) (ψ e) a c) U := by
    intro a c
    simp only [barMeanFieldC_eq_meanFieldC p γ w ρ β η b μ _ _ hw]
    refine analyticOnNhd_meanFieldC_apply p _ w ρ β η b μ (fun l e he ↦ ?_)
      (fun e he l ↦ ?_) (fun v e he ↦ ?_) (fun e he ↦ ?_) a c
    · exact (hz l e he).inv (hz0 e he l)
    · exact inv_ne_zero (hz0 e he l)
    · simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
      exact (hψ v e he).inv (Units.ne_zero _)
    · rw [← transpose_blockedOperatorC p γ w ρ β η b μ _ _ hw, det_transpose]
      exact hF e he
  unfold stepInteraction
  refine (map_mem_coeffDifferentiableOn
    (b := Pi.basisFun ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2))
    (b' := Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) (U := U) (fun i j ↦ ?_) (fun S' ↦ ?_)) S
  · simpa only [Pi.basisFun_repr] using differentiableOn_pairMap_apply
      (fun a i ↦ differentiableOn_evalMatrix_apply (fun i j ↦ (hH i j).differentiableOn) hδ a i)
      (fun a i ↦ differentiableOn_evalMatrix_apply (fun i j ↦ (hHb i j).differentiableOn) hδb a i)
      (Pi.basisFun ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2) i) j
  · simp only [map_add, map_sum, Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
    exact (differentiableOn_const _).add (DifferentiableOn.fun_sum fun Y _ ↦ h𝓔 Y S')

end GenericMatrix

section Chamber

variable (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ)
  [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]

omit [NeZero L] [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))] in
/-- **The evaluated interaction of the step is the generic one at the chamber data**
(definitional; `chamberStepInteraction`). -/
theorem chamberStepInteraction_eq_stepInteraction (hT : T = L ^ k * N)
    (cube : ChamberSite T → Cb) (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ)
    (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (𝒜 C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 𝒜 C =
      stepInteraction (n := 2) (torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μk cube (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (chamberPairQuotient L k sc q α (𝒜 + C + chamberSeamField T αχ))
        (chamberPairQuotient L k sc q α (-(𝒜 + C + chamberSeamField T αχ)))
        (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
        (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)) m Pol
        fun X ↦ 𝓔 X (𝒜, C) :=
  rfl

omit [NeZero N] [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] in
/-- **The transports of the chamber Hölder pairs are holomorphic in the connection pair**, for the
total connection `𝒜 + 𝒞 + c` and its negative (`analyticOnNhd_pairTransport_pair`). -/
theorem differentiableOn_pairTransport_holderPair (q : ℝ)
    (c : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (U : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))) :
    (∀ x : HolderPair T sc, DifferentiableOn ℂ
      (fun y ↦ pairTransport q (y.1 + y.2 + c) x.1.1.1 x.1.2.1) U) ∧
    ∀ x : HolderPair T sc, DifferentiableOn ℂ
      (fun y ↦ pairTransport q (-(y.1 + y.2 + c)) x.1.1.1 x.1.2.1) U :=
  ⟨fun x ↦ (analyticOnNhd_pairTransport_pair q c U x.1.1.1 x.1.2.1).1.differentiableOn,
    fun x ↦ (analyticOnNhd_pairTransport_pair q c U x.1.1.1 x.1.2.1).2.differentiableOn⟩

end Chamber

end AbelianGauge
