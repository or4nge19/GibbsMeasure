/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerOperatorContinuous
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepIntegrable

/-!
# The determinant of the blocked operator of the photon tower is real-analytic

The site phases and the fine link field of the photon tower are exponentials of `i` times real
affine functionals of the pair (terminal field, link fluctuations), and the blocked operator `B`
is a polynomial in the link phases, their inverses, the block phases and their inverses. Hence
`det B` is a real-analytic function of the pair, at every depth and every real mass: a finite sum
of exponentials of `i` times real affine functionals. It is neither a polynomial nor periodic.
This file owns, parallel to `TowerOperatorContinuous`:

* `AffineSignedPerm.analyticOnNhd_blockedOperatorC_apply`,
  `AffineSignedPerm.analyticOnNhd_real_det_blockedOperatorC`: the entries of the blocked operator
  are analytic in analytic connection data, and its determinant is real-analytic in real-analytic
  data (a holomorphic function of the phases composed with the data);
* `AbelianGauge.analyticOnNhd_coe_chamberStepBlockPhase`,
  `AbelianGauge.analyticOnNhd_coe_chamberStepOutgoingPhase`,
  `AbelianGauge.analyticOnNhd_coe_towerStepPhase`, `AbelianGauge.analyticOnNhd_towerSubData`,
  `AbelianGauge.analyticOnNhd_towerField_uncurry`, `AbelianGauge.analyticOnNhd_coe_towerSitePhase`,
  `AbelianGauge.analyticOnNhd_towerSeamLinkField_apply`: the data of the tower;
* `AbelianGauge.analyticOnNhd_det_towerBlockedOperator`,
  `AbelianGauge.analyticOnNhd_det_towerBlockedOperator_towerFluctOfBasis`: `det B` is
  real-analytic in the pair, and in the basis coordinates of the fluctuation at a fixed
  terminal field.

## References

* QED3_supplement.tex: Theorem 5.16, proof, Steps 1-6 (l.4493-4576; the analyticity of
  `det B` in `ζ` is asserted in Step 6, l.4569); Proposition 6.2, proof, Step 1 (i)
  (l.5160-5162: the set `{det B = 0}`).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ExteriorAlgebra LatticeGauge LatticeGauge.Abelian
  AffineSignedPerm CubicalCell EuclideanSpace

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ)

/-- **The entries of the blocked operator are analytic in the connection data**: where the link
phases are analytic and do not vanish and the block phases are analytic. No invertibility is
needed. -/
theorem analyticOnNhd_blockedOperatorC_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {S : Set E} {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : E → X → ℂˣ}
    (hz : ∀ l, AnalyticOnNhd ℂ (fun x ↦ z x l) S) (hz0 : ∀ x ∈ S, ∀ l, z x l ≠ 0)
    (hψ : ∀ v, AnalyticOnNhd ℂ (fun x ↦ (ψ x v : ℂ)) S)
    (i j : (X × SignedPerm (Fin (n + 1))) × s) :
    AnalyticOnNhd ℂ (fun x ↦ blockedOperatorC p γ w ρ β η b μ (z x) (ψ x) i j) S := by
  obtain ⟨hQ, hQ'⟩ := analyticOnNhd_blockAverageUnits_blockLiftUnits (s := s) (n := n) β hψ
  have hR := analyticOnNhd_chamberDiracC_sum_apply p γ w ρ η μ hz hz0
  simp only [blockedOperatorC, ChamberDirac.terminalFineMaps, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact (hR i j).add (analyticOnNhd_const.mul (analyticOnNhd_mul_apply hQ' hQ i j))

/-- **The determinant of the blocked operator is analytic in the connection data**: where the
link phases are analytic and do not vanish and the block phases are analytic. -/
theorem analyticOnNhd_det_blockedOperatorC {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {S : Set E} {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : E → X → ℂˣ}
    (hz : ∀ l, AnalyticOnNhd ℂ (fun x ↦ z x l) S) (hz0 : ∀ x ∈ S, ∀ l, z x l ≠ 0)
    (hψ : ∀ v, AnalyticOnNhd ℂ (fun x ↦ (ψ x v : ℂ)) S) :
    AnalyticOnNhd ℂ (fun x ↦ (blockedOperatorC p γ w ρ β η b μ (z x) (ψ x)).det) S :=
  Matrix.analyticOnNhd_det (analyticOnNhd_blockedOperatorC_apply p γ w ρ β η b μ hz hz0 hψ)

omit [AddCommGroup X] [DecidableEq X] [Fintype X] in
/-- A family of units on `α × (X → ℂ)` whose values are the second coordinates wherever these do
not vanish. -/
theorem exists_units_coe_eq_snd_apply (α : Type*) :
    ∃ Ψ : α × (X → ℂ) → X → ℂˣ, ∀ e v, e.2 v ≠ 0 → ((Ψ e v : ℂˣ) : ℂ) = e.2 v :=
  ⟨fun e v ↦ if h : e.2 v = 0 then 1 else Units.mk0 (e.2 v) h, fun e v he ↦ by simp [he]⟩

/-- **The determinant of the blocked operator is real-analytic in real-analytic connection
data**: for a real normed parameter space, link phases real-analytic and nonvanishing on `S`
and block phases real-analytic on `S`. The determinant is a holomorphic function of the phases
on the set where none vanishes, composed with the data. -/
theorem analyticOnNhd_real_det_blockedOperatorC {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {S : Set Θ} {z : Θ → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : Θ → X → ℂˣ}
    (hz : ∀ l, AnalyticOnNhd ℝ (fun θ ↦ z θ l) S) (hz0 : ∀ θ ∈ S, ∀ l, z θ l ≠ 0)
    (hψ : ∀ v, AnalyticOnNhd ℝ (fun θ ↦ (ψ θ v : ℂ)) S) :
    AnalyticOnNhd ℝ (fun θ ↦ (blockedOperatorC p γ w ρ β η b μ (z θ) (ψ θ)).det) S := by
  refine (exists_units_coe_eq_snd_apply (X := X) (CubicalCell X (Fin (n + 1)) 1 → ℂ)).elim
    fun Ψ hΨ ↦ ?_
  have hz' : ∀ l, AnalyticOnNhd ℂ
      (fun e : (CubicalCell X (Fin (n + 1)) 1 → ℂ) × (X → ℂ) ↦ e.1 l)
      {e | (∀ l, e.1 l ≠ 0) ∧ ∀ v, e.2 v ≠ 0} := fun l ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : CubicalCell X (Fin (n + 1)) 1 ↦ ℂ) l ∘L
      ContinuousLinearMap.fst ℂ (CubicalCell X (Fin (n + 1)) 1 → ℂ) (X → ℂ)).analyticOnNhd _
  have hψ' : ∀ v, AnalyticOnNhd ℂ
      (fun e : (CubicalCell X (Fin (n + 1)) 1 → ℂ) × (X → ℂ) ↦ ((Ψ e v : ℂˣ) : ℂ))
      {e | (∀ l, e.1 l ≠ 0) ∧ ∀ v, e.2 v ≠ 0} := fun v e he ↦
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : X ↦ ℂ) v ∘L
      ContinuousLinearMap.snd ℂ (CubicalCell X (Fin (n + 1)) 1 → ℂ) (X → ℂ)).analyticAt e).congr
      ((((continuous_apply v).comp continuous_snd).continuousAt.eventually_ne (he.2 v)).mono
        fun e' he' ↦ (hΨ e' v he').symm)
  have hz0' : ∀ e ∈ {e : (CubicalCell X (Fin (n + 1)) 1 → ℂ) × (X → ℂ) |
      (∀ l, e.1 l ≠ 0) ∧ ∀ v, e.2 v ≠ 0}, ∀ l, e.1 l ≠ 0 := fun e he l ↦ he.1 l
  have hG := (analyticOnNhd_det_blockedOperatorC p γ w ρ β η b μ hz' hz0' hψ').restrictScalars
    (𝕜 := ℝ)
  have hg : AnalyticOnNhd ℝ (fun θ ↦ ((z θ, fun v ↦ ((ψ θ v : ℂˣ) : ℂ)) :
      (CubicalCell X (Fin (n + 1)) 1 → ℂ) × (X → ℂ))) S :=
    (AnalyticOnNhd.pi (f := fun l θ ↦ z θ l) hz).prod
      (AnalyticOnNhd.pi (f := fun v θ ↦ ((ψ θ v : ℂˣ) : ℂ)) hψ)
  have hmaps : Set.MapsTo (fun θ ↦ ((z θ, fun v ↦ ((ψ θ v : ℂˣ) : ℂ)) :
      (CubicalCell X (Fin (n + 1)) 1 → ℂ) × (X → ℂ))) S
      {e | (∀ l, e.1 l ≠ 0) ∧ ∀ v, e.2 v ≠ 0} := fun θ hθ ↦
    ⟨fun l ↦ hz0 θ hθ l, fun v ↦ (ψ θ v).ne_zero⟩
  have hcomp := hG.comp hg hmaps
  have hΨeq : ∀ θ, Ψ (z θ, fun v ↦ ((ψ θ v : ℂˣ) : ℂ)) = ψ θ := fun θ ↦
    funext fun v ↦ Units.ext (hΨ _ v (ψ θ v).ne_zero)
  have hfun : (fun θ ↦ (blockedOperatorC p γ w ρ β η b μ (z θ) (ψ θ)).det) =
      (fun e : (CubicalCell X (Fin (n + 1)) 1 → ℂ) × (X → ℂ) ↦
        (blockedOperatorC p γ w ρ β η b μ e.1 (Ψ e)).det) ∘
        fun θ ↦ ((z θ, fun v ↦ ((ψ θ v : ℂˣ) : ℂ)) :
          (CubicalCell X (Fin (n + 1)) 1 → ℂ) × (X → ℂ)) :=
    funext fun θ ↦ by simp only [Function.comp_apply, hΨeq]
  rw [hfun]
  exact hcomp

end AffineSignedPerm

namespace AbelianGauge

/-- **An exponential of a complex-linear functional of real-analytic data is real-analytic**:
for a complex-linear functional `ℓ` on a finite-dimensional complex space `F` and `g`
real-analytic on `S` with values in `F`, `y ↦ e^{i q ℓ(g y)}` is real-analytic on `S`. -/
theorem analyticOnNhd_real_cexp_linear_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] (q : ℝ) (ℓ : F →ₗ[ℂ] ℂ) {g : E → F}
    {S : Set E} (hg : AnalyticOnNhd ℝ g S) :
    AnalyticOnNhd ℝ (fun y ↦ Complex.exp (Complex.I * q * ℓ (g y))) S := fun x hx ↦
  ((analyticAt_cexp_linear_comp q ℓ (analyticAt_id (z := g x))).restrictScalars (𝕜 := ℝ)).comp
    (hg x hx)

/-- **The complexification of a real-linear map into real functions, plus a constant, is
real-analytic.** -/
theorem analyticOnNhd_ofReal_linearMap_add {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] (ℓ : E →ₗ[ℝ] I → ℝ) (c : I → ℂ) (S : Set E) :
    AnalyticOnNhd ℝ (fun x ↦ (fun i ↦ ((ℓ x i : ℝ) : ℂ)) + c) S :=
  (AnalyticOnNhd.pi (f := fun i x ↦ ((ℓ x i : ℝ) : ℂ)) fun i ↦
    (Complex.ofRealCLM ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i ∘L
      LinearMap.toContinuousLinearMap ℓ).analyticOnNhd S).add analyticOnNhd_const

section Step

variable (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]

/-- **The block phases of a step are real-analytic in the terminal field**: the exponential of
`i e_k` times a real affine functional of `A'`. -/
theorem analyticOnNhd_coe_chamberStepBlockPhase (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ) (y : Fin 3 → ZMod (L * N)) :
    AnalyticOnNhd ℝ (fun A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      ((chamberStepBlockPhase L k N q αχ A' C' y : ℂˣ) : ℂ)) Set.univ := by
  have hB := (analyticOnNhd_ofReal_linearMap_add
    ((linkTransport (ι := Fin 3) (towerSize_eq (L := L) (N := L * N) k)).toLinearMap ∘ₗ
      lineLandauMinimizer L (L * N) k ∘ₗ ((L : ℝ) ^ (1 / 2 : ℝ) • blockMinimizer L N k))
    (Extraction.connectionScale L (L ^ k) N (C', 0)).1 Set.univ).add
      (analyticOnNhd_const (v := chamberSeamField (L ^ k * (L * N)) αχ))
  simp only [chamberStepBlockPhase, chamberBlockPhase, coe_expPhaseC]
  exact analyticOnNhd_real_cexp_linear_comp q
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 → ZMod (L * N) ↦ ℂ) y ∘ₗ
      coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N) ∘ₗ
      LinearMap.funLeft ℂ ℂ LatticeLink.equivCubicalCell.symm) hB

/-- **The outgoing phases of a step are real-analytic in the terminal field.** -/
theorem analyticOnNhd_coe_chamberStepOutgoingPhase (q : ℝ) (y : Fin 3 → ZMod N) :
    AnalyticOnNhd ℝ (fun A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      ((chamberStepOutgoingPhase L k N q A' y : ℂˣ) : ℂ)) Set.univ := by
  have hω : ∀ x, AnalyticOnNhd ℝ (fun A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      siteTransport (towerSize_eq k) (chamberBackgroundGauge L N k A') x) Set.univ := fun x ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 → ZMod (L ^ k * (L * N)) ↦ ℝ) x ∘L
      LinearMap.toContinuousLinearMap
        ((siteTransport (ι := Fin 3) (towerSize_eq (L := L) (N := L * N) k)).toLinearMap ∘ₗ
          chamberBackgroundGauge L N k)).analyticOnNhd _
  simp only [chamberStepOutgoingPhase, chamberOutgoingPhase, Circle.toUnits_apply,
    Units.val_mk0, Circle.coe_exp]
  exact (analyticOnNhd_cexp.restrictScalars (𝕜 := ℝ)).comp
    (((Complex.ofRealCLM.analyticOnNhd Set.univ).comp
      (analyticOnNhd_const.mul (hω _)) (Set.mapsTo_univ _ _)).mul analyticOnNhd_const)
    (Set.mapsTo_univ _ _)

end Step

section Phases

variable (L : ℕ) [NeZero L]

/-- **The phases of the top averaging map of a tower are real-analytic in the terminal
field.** -/
theorem analyticOnNhd_coe_towerStepPhase (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (y : Fin 3 → ZMod (L * N)) :
    AnalyticOnNhd ℝ (fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      ((towerStepPhase L k N q αχ A y : ℂˣ) : ℂ)) Set.univ := by
  have hs : AnalyticOnNhd ℝ (fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      (towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) Set.univ :=
    analyticOnNhd_const.smul analyticOnNhd_id
  have h1 : AnalyticOnNhd ℝ (fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      ((chamberStepBlockPhase L k N (q * towerCurlScale L (Fin 3) k)
        ((towerCurlScale L (Fin 3) k)⁻¹ • αχ) ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) 0 y :
          ℂˣ) : ℂ)) Set.univ :=
    (analyticOnNhd_coe_chamberStepBlockPhase L k N _ _ 0 y).comp hs (Set.mapsTo_univ _ _)
  have h2 : AnalyticOnNhd ℝ (fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      ((chamberStepOutgoingPhase L k N (q * towerCurlScale L (Fin 3) k)
        ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) (torusBlockIndex L N y) : ℂˣ) : ℂ))
      Set.univ :=
    (analyticOnNhd_coe_chamberStepOutgoingPhase L k N _ _).comp hs (Set.mapsTo_univ _ _)
  have h3 : AnalyticOnNhd ℝ (fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      (((chamberStepOutgoingPhase L k N (q * towerCurlScale L (Fin 3) k)
        ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) (torusBlockIndex L N y) : ℂˣ) : ℂ))⁻¹)
      Set.univ :=
    h2.inv fun A _ ↦ Units.ne_zero _
  simp only [towerStepPhase, Units.val_mul, Units.val_inv_eq_inv_val]
  exact h1.mul h3

/-- **The data of the sub-tower are real-analytic** (they are affine) in the terminal field and
the fluctuations. -/
theorem analyticOnNhd_towerSubData (k N : ℕ) [NeZero N] :
    AnalyticOnNhd ℝ (fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
        TowerFluct (Fin 3) L N (k + 1) ↦
      ((blockMinimizer L N k p.1 + sliceSqrt (Fin 3) L N k *ᵥ p.2.head, p.2.tail) :
        (LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℝ) × TowerFluct (Fin 3) L (L * N) k))
      Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
      TowerFluct (Fin 3) L N (k + 1) ↦ blockMinimizer L N k p.1) Set.univ :=
    (LinearMap.toContinuousLinearMap (blockMinimizer L N k) ∘L
      ContinuousLinearMap.fst ℝ (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
        (TowerFluct (Fin 3) L N (k + 1))).analyticOnNhd Set.univ
  have h2 : AnalyticOnNhd ℝ (fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
      TowerFluct (Fin 3) L N (k + 1) ↦ sliceSqrt (Fin 3) L N k *ᵥ p.2.head) Set.univ :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (sliceSqrt (Fin 3) L N k)) ∘L
      ContinuousLinearMap.proj (R := ℝ)
        (φ := fun i : Fin (k + 1) ↦
          LatticeLink (Fin 3 → ZMod (towerSize L N ((i : ℕ) + 1))) (Fin 3) → ℝ)
        (0 : Fin (k + 1)) ∘L
      ContinuousLinearMap.snd ℝ (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
        (TowerFluct (Fin 3) L N (k + 1))).analyticOnNhd Set.univ
  have h3 : AnalyticOnNhd ℝ (fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
      TowerFluct (Fin 3) L N (k + 1) ↦ p.2.tail) Set.univ :=
    AnalyticOnNhd.pi (f := fun (i : Fin k) (p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
        TowerFluct (Fin 3) L N (k + 1)) ↦ p.2.tail i) fun i ↦
      (LinearMap.toContinuousLinearMap (linkTransport (ι := Fin 3)
          (towerSize_succ' (L := L) (N := N) (i + 1))).toLinearMap ∘L
        ContinuousLinearMap.proj (R := ℝ)
          (φ := fun j : Fin (k + 1) ↦
            LatticeLink (Fin 3 → ZMod (towerSize L N ((j : ℕ) + 1))) (Fin 3) → ℝ)
          i.succ ∘L
        ContinuousLinearMap.snd ℝ (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
          (TowerFluct (Fin 3) L N (k + 1))).analyticOnNhd Set.univ
  exact (h1.add h2).prod h3

/-- **The tower field is real-analytic** (it is linear) in the terminal field and the link
fluctuations. -/
theorem analyticOnNhd_towerField_uncurry : ∀ (k N : ℕ) [NeZero N],
    AnalyticOnNhd ℝ (fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
        TowerFluct (Fin 3) L N k ↦ towerField (Fin 3) L k N p.1 p.2) Set.univ
  | 0, N, _ => by
    simp only [towerField_zero_levels]
    exact analyticOnNhd_fst
  | k + 1, N, _ => by
    simp only [towerField_succ]
    exact ((LinearMap.toContinuousLinearMap (linkTransport (ι := Fin 3)
      (towerSize_succ' (L := L) (N := N) k).symm).toLinearMap).analyticOnNhd Set.univ).comp
        ((analyticOnNhd_towerField_uncurry k (L * N)).comp (analyticOnNhd_towerSubData L k N)
          (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)

/-- **The site phases of the tower are real-analytic** in the terminal field and the link
fluctuations. -/
theorem analyticOnNhd_coe_towerSitePhase : ∀ (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (x : Fin 3 → ZMod (towerSize L N k)),
    AnalyticOnNhd ℝ (fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
        TowerFluct (Fin 3) L N k ↦ ((towerSitePhase L k N q αχ p.1 p.2 x : ℂˣ) : ℂ)) Set.univ
  | 0, N, _, q, αχ, x => by
    simp only [towerSitePhase_zero]
    exact analyticOnNhd_const
  | k + 1, N, _, q, αχ, x => by
    have h1 : AnalyticOnNhd ℝ (fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
        TowerFluct (Fin 3) L N (k + 1) ↦
        ((towerStepPhase L k N q αχ p.1 (towerBlockMap L k (L * N)
          (siteCast (towerSize_succ' k) x)) : ℂˣ) : ℂ)) Set.univ :=
      (analyticOnNhd_coe_towerStepPhase L k N q αχ _).comp analyticOnNhd_fst
        (Set.mapsTo_univ _ _)
    have h2 : AnalyticOnNhd ℝ (fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
        TowerFluct (Fin 3) L N (k + 1) ↦
        ((towerSitePhase L k (L * N) q αχ
          (blockMinimizer L N k p.1 + sliceSqrt (Fin 3) L N k *ᵥ p.2.head) p.2.tail
          (siteCast (towerSize_succ' k) x) : ℂˣ) : ℂ)) Set.univ :=
      (analyticOnNhd_coe_towerSitePhase k (L * N) q αχ _).comp (analyticOnNhd_towerSubData L k N)
        (Set.mapsTo_univ _ _)
    simp only [towerSitePhase_succ, Units.val_mul]
    exact h1.mul h2

/-- **The fine link field of the tower is real-analytic** in the terminal field and the link
fluctuations, link by link. -/
theorem analyticOnNhd_towerSeamLinkField_apply (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (l : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1) :
    AnalyticOnNhd ℝ (fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
        TowerFluct (Fin 3) L N k ↦ towerSeamLinkField L k N q αχ p.1 p.2 l) Set.univ := by
  have hf : AnalyticOnNhd ℝ (fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
      TowerFluct (Fin 3) L N k ↦
      (fun l' ↦ (towerField (Fin 3) L k N p.1 p.2 l' : ℂ)) +
        chamberSeamField (towerSize L N k) αχ) Set.univ :=
    (AnalyticOnNhd.pi (f := fun l' (p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
        TowerFluct (Fin 3) L N k) ↦ (towerField (Fin 3) L k N p.1 p.2 l' : ℂ)) fun l' ↦
      (Complex.ofRealCLM.analyticOnNhd Set.univ).comp
        (((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦ ℝ)
            l').analyticOnNhd Set.univ).comp
          (analyticOnNhd_towerField_uncurry L k N) (Set.mapsTo_univ _ _))
        (Set.mapsTo_univ _ _)).add analyticOnNhd_const
  exact analyticOnNhd_real_cexp_linear_comp q
    (LinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦ ℂ)
      (LatticeLink.equivCubicalCell.symm l)) hf

end Phases

section Operators

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The determinant of the blocked operator of the tower is real-analytic** in the terminal
field and the link fluctuations, at every depth and every real mass. -/
theorem analyticOnNhd_det_towerBlockedOperator (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ) :
    AnalyticOnNhd ℝ (fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ×
        TowerFluct (Fin 3) L N k ↦ (towerBlockedOperator L γ w ρ k N q αχ m p.1 p.2).det)
      Set.univ :=
  analyticOnNhd_real_det_blockedOperatorC (ZMod.torusCast (towerSize L N k)) γ w ρ
    (towerBlockMap L k N) _ _ _
    (fun l ↦ analyticOnNhd_towerSeamLinkField_apply L k N q αχ l)
    (fun _ _ _ ↦ Complex.exp_ne_zero _)
    (fun x ↦ analyticOnNhd_coe_towerSitePhase L k N q αχ x)

/-- **The link fluctuations are real-analytic** (they are linear) **in their basis
coordinates**, as a family indexed by the levels of the tower. -/
theorem analyticOnNhd_towerFluctOfBasis_curry {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N] :
    AnalyticOnNhd ℝ (fun z : TowerBasisIndex (Fin 3) L κb N k → ℝ ↦
      ((fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩) : TowerFluct (Fin 3) L N k))
      Set.univ :=
  AnalyticOnNhd.pi
    (f := fun (i : Fin k) (z : TowerBasisIndex (Fin 3) L κb N k → ℝ)
      (l : LatticeLink (Fin 3 → ZMod (towerSize L N ((i : ℕ) + 1))) (Fin 3)) ↦
      towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩) fun i ↦
    AnalyticOnNhd.pi
      (f := fun (l : LatticeLink (Fin 3 → ZMod (towerSize L N ((i : ℕ) + 1))) (Fin 3))
        (z : TowerBasisIndex (Fin 3) L κb N k → ℝ) ↦
        towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩) fun l ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TowerFluctCoord (Fin 3) L N k ↦ ℝ)
          ⟨i, l⟩ ∘L
        LinearMap.toContinuousLinearMap (towerFluctOfBasisₗ (Fin 3) L bE k N)).analyticOnNhd
          Set.univ

/-- **The determinant of the blocked operator of the tower is real-analytic in the basis
coordinates of the fluctuation**, at every terminal field, depth and real mass: the function
whose zero set is the singular set `{det B = 0}` of QED3_supplement.tex l.5161 ("The function
`det B` is real analytic in `ζ`", Theorem 5.16, proof, Step 6, l.4569). -/
theorem analyticOnNhd_det_towerBlockedOperator_towerFluctOfBasis {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    AnalyticOnNhd ℝ (fun z : TowerBasisIndex (Fin 3) L κb N k → ℝ ↦
      (towerBlockedOperator L γ w ρ k N q αχ m A
        (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩)).det) Set.univ := by
  have hfl : AnalyticOnNhd ℝ (fun z : TowerBasisIndex (Fin 3) L κb N k → ℝ ↦
      ((A, fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩) :
        (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) × TowerFluct (Fin 3) L N k)) Set.univ :=
    analyticOnNhd_const.prod (analyticOnNhd_towerFluctOfBasis_curry L bE k N)
  have h := (analyticOnNhd_det_towerBlockedOperator L γ w ρ k N q αχ m).comp hfl
    (Set.mapsTo_univ _ _)
  exact h

end Operators

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AffineSignedPerm.analyticOnNhd_blockedOperatorC_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.analyticOnNhd_blockedOperatorC_apply

/-- info:
'AffineSignedPerm.analyticOnNhd_real_det_blockedOperatorC'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.analyticOnNhd_real_det_blockedOperatorC

/-- info:
'AbelianGauge.analyticOnNhd_real_cexp_linear_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_real_cexp_linear_comp

/-- info:
'AbelianGauge.analyticOnNhd_ofReal_linearMap_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_ofReal_linearMap_add

/-- info:
'AbelianGauge.analyticOnNhd_coe_chamberStepBlockPhase'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_coe_chamberStepBlockPhase

/-- info:
'AbelianGauge.analyticOnNhd_coe_chamberStepOutgoingPhase'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_coe_chamberStepOutgoingPhase

/-- info:
'AbelianGauge.analyticOnNhd_coe_towerStepPhase'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_coe_towerStepPhase

/-- info:
'AbelianGauge.analyticOnNhd_towerSubData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_towerSubData

/-- info:
'AbelianGauge.analyticOnNhd_towerField_uncurry'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_towerField_uncurry

/-- info:
'AbelianGauge.analyticOnNhd_coe_towerSitePhase'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_coe_towerSitePhase

/-- info:
'AbelianGauge.analyticOnNhd_towerSeamLinkField_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_towerSeamLinkField_apply

/-- info:
'AbelianGauge.analyticOnNhd_det_towerBlockedOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_det_towerBlockedOperator

/-- info:
'AbelianGauge.analyticOnNhd_det_towerBlockedOperator_towerFluctOfBasis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_det_towerBlockedOperator_towerFluctOfBasis

/-- info:
'AffineSignedPerm.analyticOnNhd_det_blockedOperatorC'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.analyticOnNhd_det_blockedOperatorC

/-- info:
'AffineSignedPerm.exists_units_coe_eq_snd_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.exists_units_coe_eq_snd_apply

/-- info:
'AbelianGauge.analyticOnNhd_towerFluctOfBasis_curry'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_towerFluctOfBasis_curry
