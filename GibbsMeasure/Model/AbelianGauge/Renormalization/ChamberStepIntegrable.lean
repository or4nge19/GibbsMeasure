/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepDeterminantQuotient
public import GibbsMeasure.Model.AbelianGauge.Renormalization.MeanFieldDifference
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensityAnalytic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.BarMeanFieldRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionTranspose
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SharpRows
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEvenAnalytic
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffDifferentiable
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ShiftDifference
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockCyclic

/-!
# The input density of the step is holomorphic in the connection data

The integrability of the photon-box integrand of the step (QED3.tex 31a47c5 l.10705: "exponentials,
continuous in `ζ ∈ Box_k` and hence integrable"; l.12845–12847: "the analytic density coefficients
are continuous there and thus integrable") rests on the holomorphy of the input density in the
connection data wherever the fine block operator `F_∞` is invertible and the activities are
holomorphic. This file proves that holomorphy for the generic objects and the entire dependence of
the chamber phases on the connection pair `(𝒜, 𝒞)`; the instance at the step's photon box is owed.

* `analyticAt_cexp_linear_comp`: `y ↦ e^{i q ℓ(g y)}` is analytic for a linear functional `ℓ` on a
  finite-dimensional space and an analytic `g`.
* `analyticAt_pair_add_const`, `analyticOnNhd_linkPhaseC_pair`,
  `analyticOnNhd_chamberSitePhase_pair`, `analyticOnNhd_pairTransport_pair`: the link phases, the
  block phases and the pair transports of the total connection `𝒜 + 𝒞 + A_χ` (or of its negative)
  are entire in `(𝒜, 𝒞)`.
* `differentiableOn_inputDensityAt`: the input density
  `(det D_k(z₀, ψ₀))⁻¹ e^{c} exp (-⟨Ψ̄, D_k(z, ψ) Ψ⟩ + V)`, as a map into the Banach algebra
  `WeightedEven`, is holomorphic wherever `F_∞(z, ψ)` is invertible, for holomorphic link phases
  `z`, block phases `ψ` and interaction `V`.
* `differentiableOn_repr_stepInteraction`: the coefficients of the evaluated interaction
  `I_k^x[m, 𝓔]` are holomorphic there when the transports of the Hölder quotients and the
  coefficients of the activities are.

## References

* QED3.tex 31a47c5: eq:rg-step-interaction-action l.10636–10646, l.10705, l.12845–12847.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian EuclideanSpace ZMod

namespace AbelianGauge

open AffineSignedPerm Extraction

/-- **An exponential of a linear functional is analytic**: for a linear functional `ℓ` on a
finite-dimensional space and `g` analytic at `x`, `y ↦ e^{i q ℓ(g y)}` is analytic at `x`. -/
theorem analyticAt_cexp_linear_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (q : ℝ) (ℓ : F →ₗ[ℂ] ℂ)
    {g : E → F} {x : E} (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y ↦ Complex.exp (Complex.I * q * ℓ (g y))) x :=
  analyticAt_cexp.comp (analyticAt_const.mul ((ℓ.toContinuousLinearMap.analyticAt (g x)).comp hg))

section Pair

variable {T : ℕ} [NeZero T]

/-- The total connection of a pair, `(𝒜, 𝒞) ↦ 𝒜 + 𝒞 + c`, is analytic. -/
theorem analyticAt_pair_add_const (c : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (x : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)) :
    AnalyticAt ℂ (fun y : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ↦ y.1 + y.2 + c) x :=
  (analyticAt_fst.add analyticAt_snd).add analyticAt_const

/-- **The link phases of the total connection are entire** in the pair `(𝒜, 𝒞)`. -/
theorem analyticOnNhd_linkPhaseC_pair (q : ℝ) (c : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (S : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)))
    (l : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1) :
    AnalyticOnNhd ℂ (fun y ↦ linkPhaseC q (y.1 + y.2 + c) l) S := fun x _ ↦
  analyticAt_cexp_linear_comp q
    (LinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ℂ)
      (LatticeLink.equivCubicalCell.symm l))
    (analyticAt_pair_add_const c x)

/-- **The block phases of the total connection are entire** in the pair `(𝒜, 𝒞)`. -/
theorem analyticOnNhd_chamberSitePhase_pair (L : ℕ) [NeZero L] (k : ℕ) (q : ℝ)
    (c : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (S : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)))
    (v : Fin 3 → ZMod T) :
    AnalyticOnNhd ℂ (fun y ↦ (chamberSitePhase L k q (y.1 + y.2 + c) v : ℂ)) S := fun x _ ↦
  analyticAt_cexp_linear_comp q
    ((LinearMap.proj (R := ℂ) (φ := fun _ : (Fin 3 → ZMod T) × SignedPerm (Fin 3) ↦ ℂ)
      (v, 1)) ∘ₗ nestedPhaseMap (torusCast T) L k torusLift ∘ₗ
      LinearMap.funLeft ℂ ℂ LatticeLink.equivCubicalCell.symm)
    (analyticAt_pair_add_const c x)

/-- **The pair transports of the total connection and of its negative are entire** in the pair
`(𝒜, 𝒞)`. -/
theorem analyticOnNhd_pairTransport_pair (q : ℝ) (c : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (S : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)))
    (a a' : Fin 3 → ZMod T) :
    AnalyticOnNhd ℂ (fun y ↦ pairTransport q (y.1 + y.2 + c) a a') S ∧
      AnalyticOnNhd ℂ (fun y ↦ pairTransport q (-(y.1 + y.2 + c)) a a') S :=
  ⟨fun x _ ↦ analyticAt_cexp_linear_comp q
      (contourSumₗ (Pi.single · (1 : ZMod T)) a (torusOffset a a')).complexExtend
      (analyticAt_pair_add_const c x),
    fun x _ ↦ analyticAt_cexp_linear_comp q
      (contourSumₗ (Pi.single · (1 : ZMod T)) a (torusOffset a a')).complexExtend
      (analyticAt_pair_add_const c x).neg⟩

end Pair

section Generic

open AffineSignedPerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
  {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) [LinearOrder (B × s)]

/-- **The input density is holomorphic in the connection data** wherever the fine block operator
is invertible, for a holomorphic interaction `V` (the Gaussian form of the coarse operator,
`analyticOnNhd_coarseOperatorC_apply`, and the exponential of the Banach algebra). -/
theorem differentiableOn_inputDensityAt (εv : ℂ) (ℓ : ℕ) (ext : ℂ)
    (z₀ : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ₀ : X → ℂˣ)
    {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : E → X → ℂˣ}
    {V : E → WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1}
    (hz : ∀ l, AnalyticOnNhd ℂ (fun e ↦ z e l) U) (hz0 : ∀ e ∈ U, ∀ l, z e l ≠ 0)
    (hψ : ∀ v, AnalyticOnNhd ℂ (fun e ↦ (ψ e v : ℂ)) U)
    (hF : ∀ e ∈ U, (blockedOperatorC p γ w ρ β η b μ (z e) (ψ e)).det ≠ 0)
    (hV : DifferentiableOn ℂ V U) :
    DifferentiableOn ℂ
      (fun e ↦ inputDensityAt p γ w ρ β η b μ εv ℓ ext z₀ ψ₀ (z e) (ψ e) (V e)) U := by
  have hD : ∀ a c, DifferentiableOn ℂ
      (fun e ↦ coarseOperatorC p γ w ρ β η b μ (z e) (ψ e) a c) U := fun a c ↦
    (analyticOnNhd_coarseOperatorC_apply p γ w ρ β η b μ hz hz0 hψ hF a c).differentiableOn
  let G : ((B × s) → (B × s) → ℂ) →ₗ[ℂ] WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1 :=
    { toFun := fun f ↦ WeightedEven.gaussianFormEven 1 (Matrix.of f)
      map_add' := fun f g ↦ WeightedEven.val_injective _ _ (by
        simp only [_root_.map_add (WeightedEven.val (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1),
          WeightedEven.val_gaussianFormEven]
        exact gaussianForm_add (Matrix.of f) (Matrix.of g))
      map_smul' := fun c f ↦ WeightedEven.val_injective _ _ (by
        simp only [_root_.map_smul (WeightedEven.val (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1),
          WeightedEven.val_gaussianFormEven, RingHom.id_apply]
        exact gaussianForm_smul c (Matrix.of f)) }
  have hG : DifferentiableOn ℂ
      (fun e ↦ G fun a c ↦ coarseOperatorC p γ w ρ β η b μ (z e) (ψ e) a c) U :=
    G.toContinuousLinearMap.differentiable.comp_differentiableOn
      (differentiableOn_pi.2 fun a ↦ differentiableOn_pi.2 fun c ↦ hD a c)
  have hE : DifferentiableOn ℂ (fun e ↦ NormedSpace.exp
      ((G fun a c ↦ coarseOperatorC p γ w ρ β η b μ (z e) (ψ e) a c) + V e)) U :=
    fun e he ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp_differentiableWithinAt
      e ((hG.add hV) e he)
  exact hE.const_smul (((coarseOperatorC p γ w ρ β η b μ z₀ ψ₀).det)⁻¹ *
    Complex.exp (-(εv * (ℓ : ℂ) ^ 3) + ext))

variable {Q Cb : Type*} [Fintype Q] [Fintype Cb] [DecidableEq Cb]
  [LinearOrder (((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s))]

/-- **The coefficients of the evaluated interaction are holomorphic in the connection data**
(QED3.tex 31a47c5 eq:rg-step-interaction-action l.10636–10646): where the fine block operator is
invertible, the transports of the Hölder quotients and the coefficients of the activities are
holomorphic, so are the coefficients of `I_k^x[m, 𝓔]`: the field maps `H_k`, `H̄_k`
(`analyticOnNhd_meanFieldC_apply`; `H̄_k(γ) = H_k(-γᵀ)` at the reversed connection,
`barMeanFieldC_eq_meanFieldC`), the evaluation matrices and the substitution
(`map_mem_coeffDifferentiableOn`). -/
theorem differentiableOn_repr_stepInteraction (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (cube : X × SignedPerm (Fin (n + 1)) → Cb) (ν : ℝ)
    {fst snd : Q → X × SignedPerm (Fin (n + 1))} {D : Q → ℝ} {Ut Utb : E → Q → ℂ}
    {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : E → X → ℂˣ} (m : ℂ)
    (Pol : Finset (Finset Cb))
    {𝓔 : E → Finset Cb →
      ExteriorAlgebra ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ)}
    (hz : ∀ l, AnalyticOnNhd ℂ (fun e ↦ z e l) U) (hz0 : ∀ e ∈ U, ∀ l, z e l ≠ 0)
    (hψ : ∀ v, AnalyticOnNhd ℂ (fun e ↦ (ψ e v : ℂ)) U)
    (hF : ∀ e ∈ U, (blockedOperatorC p γ w ρ β η b μ (z e) (ψ e)).det ≠ 0)
    (hU : ∀ q, DifferentiableOn ℂ (fun e ↦ Ut e q) U)
    (hUb : ∀ q, DifferentiableOn ℂ (fun e ↦ Utb e q) U)
    (h𝓔 : ∀ Y S, DifferentiableOn ℂ (fun e ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (𝓔 e Y) S) U)
    (S : Finset ((B × s) ×ₗ Fin 2)) :
    DifferentiableOn ℂ (fun e ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (stepInteraction p γ w ρ β η b μ cube ν
        (Matrix.holderQuotient (s := s) fst snd D (Ut e))
        (Matrix.holderQuotient (s := s) fst snd D (Utb e)) (z e) (ψ e) m Pol (𝓔 e)) S) U := by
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
      (fun a i ↦ differentiableOn_evalMatrix_holderQuotient_apply hU
        (fun i j ↦ (hH i j).differentiableOn) a i)
      (fun a i ↦ differentiableOn_evalMatrix_holderQuotient_apply hUb
        (fun i j ↦ (hHb i j).differentiableOn) a i)
      (Pi.basisFun ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2) i) j
  · simp only [map_add, map_sum, Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
    exact (differentiableOn_const _).add (DifferentiableOn.fun_sum fun Y _ ↦ h𝓔 Y S')

end Generic

end AbelianGauge
