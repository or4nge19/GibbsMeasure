/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CoarsePlaquette
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import GibbsMeasure.Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# The linearised block average at a background field

The linearisation of the double-contour block average (`blockAverage`, T. Bałaban, CMP 109
(1987), (0.4)) at a background `W` in a direction `Y : link → selfAdjoint A`, right-trivialised by
the argument (T. Bałaban, CMP 98 (1985), (139), second member; the companion account's form of it
at a background with small plaquettes), in sup norm.

* `twistField W Y`: the field `l ↦ exp (i Y(l)) W(l)`; `twistField_zero`.
* `pathHolonomyDeriv W e Y x w`: the linearised transport `h_w(Y) = ∑_k ± Ad(W(w|_{<k})) Y(l_k)`;
  `hasDerivAt_pathHolonomy_twistField`: `d/dt U_{exp(itY)W}(w)|₀ = i h_w(Y) U_W(w)`;
  `norm_pathHolonomyDeriv_le`: `‖h_w(Y)‖ ≤ |w| sup ‖Y‖`.
* `exists_log_fderiv`, `exists_exp_fderiv`: the local logarithm near `1` and the exponential near
  `0` have derivatives within `C ‖a - 1‖`, resp. `C ‖z‖`, of the identity
  (`AnalyticAt.exists_norm_fderiv_sub_le`).
* `linearisedBlockAverage`: the flat linearisation `∑ₜ wₜ h_{loop t}(Y) + h_c(Y)`.
* `hasDerivAt_argSelfAdjoint_blockAverage_twistField`: the exact derivative of
  `t ↦ arg (M(exp (i t Y) W) M(W)⁻¹)` at `0` when the loops are near `1`.
* `exists_hasDerivAt_argSelfAdjoint_blockAverage_twistField`: that derivative is within
  `C a₀ sup ‖Y‖` of `linearisedBlockAverage` when the plaquettes of `W` are within `a₀ < ρ` of
  `1`, with `C` and `ρ` depending on `A`, `d` and `L` (existential: from the analyticity of the
  local logarithm and of `exp`, not explicit).
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

section Twist

/-- The adjoint action `a ↦ u a u⋆` of a unitary, as a real continuous linear map. -/
noncomputable def unitaryConj (u : unitary A) : A →L[ℝ] A :=
  { (Unitary.conjStarAlgAut ℂ A u).toAlgEquiv.toLinearMap.restrictScalars ℝ with
    cont := (continuous_const.mul continuous_id).mul continuous_const }

theorem unitaryConj_apply (u : unitary A) (a : A) : unitaryConj u a = u * a * star (u : A) :=
  rfl

/-- Unitary conjugation is the conjugation action `ConjAct.smulOneHom` of the unitary group, the
transport of the operators generic in the background group (`covariantGrad`). -/
theorem smulOneHom_smul_eq_unitaryConj (u : unitary A) (a : A) :
    ConjAct.smulOneHom A u • a = unitaryConj u a :=
  ConjAct.smulOneHom_unitary_smul u a

/-- Inverse transport in the native adjoint representation is inverse unitary conjugation. -/
theorem inv_conjStarAlgAut_smul (u : unitary A) (a : A) :
    ((Unitary.conjStarAlgAut ℂ A u).toAlgEquiv.toLinearEquiv)⁻¹ • a =
      unitaryConj u⁻¹ a := by
  change (Unitary.conjStarAlgAut ℂ A u).symm a = _
  rw [Unitary.conjStarAlgAut_symm, Unitary.star_eq_inv]
  rfl

theorem norm_unitaryConj_apply (u : unitary A) (a : A) : ‖unitaryConj u a‖ = ‖a‖ := by
  rw [unitaryConj_apply, mul_assoc, CStarRing.norm_coe_unitary_mul,
    show star (u : A) = ((star u : unitary A) : A) from rfl, CStarRing.norm_mul_coe_unitary]

theorem isSelfAdjoint_unitaryConj (u : unitary A) {a : A} (ha : IsSelfAdjoint a) :
    IsSelfAdjoint (unitaryConj u a) := by
  rw [unitaryConj_apply]
  exact ha.conjugate _

/-- The adjoint action is `ℂ`-linear. -/
theorem unitaryConj_smul_complex (u : unitary A) (c : ℂ) (z : A) :
    unitaryConj u (c • z) = c • unitaryConj u z := by
  simp only [unitaryConj_apply, smul_mul_assoc, mul_smul_comm]

theorem unitaryConj_I_smul (u : unitary A) (z : A) :
    unitaryConj u (I • z) = I • unitaryConj u z :=
  unitaryConj_smul_complex u I z

variable (W : LatticeLink X ι → unitary A)

/-- **The field `W` twisted by a Lie algebra field** `Y`: `l ↦ exp (i Y(l)) W(l)`. -/
noncomputable def twistField (Y : LatticeLink X ι → selfAdjoint A) : LatticeLink X ι → unitary A :=
  fun l ↦ selfAdjoint.expUnitary (Y l) * W l

@[simp]
theorem twistField_zero : twistField W 0 = W := by
  ext1 l
  simp [twistField, selfAdjoint.expUnitary_zero]

/-- The inverse of a unitary exponential is the exponential of the opposite. -/
theorem expUnitary_inv (y : selfAdjoint A) :
    (selfAdjoint.expUnitary y)⁻¹ = selfAdjoint.expUnitary (-y) := by
  rw [inv_eq_iff_mul_eq_one, ← Commute.expUnitary_add (Commute.refl (y : A)).neg_right,
    add_neg_cancel, selfAdjoint.expUnitary_zero]

/-- The derivative of `t ↦ exp (t z)` at `0` is `z`. -/
theorem hasDerivAt_exp_smul_zero (z : A) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • z)) z 0 := by
  simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) z 0

variable [AddGroup X] (e : ι → X)

/-- The linearisation of the transport along one step in the direction `Y`: `Y(l)` forward,
`-Ad(W(l)⁻¹) Y(l)` backward. -/
noncomputable def stepTransportDeriv (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (s : ι × Bool) : A :=
  if s.2 then (Y ⟨x, s.1⟩ : A) else -unitaryConj (W ⟨x - e s.1, s.1⟩)⁻¹ (Y ⟨x - e s.1, s.1⟩)

/-- **The linearised parallel transport** along a word in the direction `Y`: the right-trivialised
derivative of the transport of `exp (i t Y) W` at `t = 0`,
`h_w(Y) = ∑_k ± Ad(W(w|_{<k})) Y(link k)` (`hasDerivAt_pathHolonomy_twistField`). -/
noncomputable def pathHolonomyDeriv (Y : LatticeLink X ι → selfAdjoint A) : X →
    List (ι × Bool) → A
  | _, [] => 0
  | x, s :: w => stepTransportDeriv W e Y x s +
      unitaryConj (stepTransport e W x s) (pathHolonomyDeriv Y (stepTarget e x s) w)

/-- **The derivative of a step transport of the twisted field**: `t ↦ i k(Y) U(s)`. -/
theorem hasDerivAt_stepTransport_twistField (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (s : ι × Bool) :
    HasDerivAt (fun t : ℝ ↦ ((stepTransport e (twistField W (t • Y)) x s : unitary A) : A))
      ((I • stepTransportDeriv W e Y x s) * ((stepTransport e W x s : unitary A) : A)) 0 := by
  obtain ⟨μ, _ | _⟩ := s
  · -- backward: `(exp (i t Y) W)⁻¹ = W⁻¹ exp (-i t Y)`
    have hf : (fun t : ℝ ↦ ((stepTransport e (twistField W (t • Y)) x (μ, false) :
        unitary A) : A)) = fun t ↦ (((W ⟨x - e μ, μ⟩)⁻¹ : unitary A) : A) *
          NormedSpace.exp (t • ((-I) • ((Y ⟨x - e μ, μ⟩ : selfAdjoint A) : A))) := by
      funext t
      simp only [stepTransport, twistField, Bool.false_eq_true, ↓reduceIte, mul_inv_rev,
        expUnitary_inv, Submonoid.coe_mul, selfAdjoint.expUnitary_coe, Pi.smul_apply]
      congr 2
      simp only [selfAdjoint.val_smul, NegMemClass.coe_neg, smul_neg, neg_smul]
      rw [smul_comm t I]
    rw [hf]
    refine ((hasDerivAt_exp_smul_zero _).const_mul _).congr_deriv ?_
    simp only [stepTransportDeriv, Bool.false_eq_true, ↓reduceIte, stepTransport,
      unitaryConj_apply]
    rw [← Unitary.star_eq_inv, Unitary.coe_star, star_star]
    have hws : (W ⟨x - e μ, μ⟩ : A) * star (W ⟨x - e μ, μ⟩ : A) = 1 :=
      Unitary.mul_star_self_of_mem (W ⟨x - e μ, μ⟩).2
    simp only [smul_neg, neg_smul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, mul_assoc,
      hws, mul_one]
  · -- forward: `exp (i t Y) W`
    have hf : (fun t : ℝ ↦ ((stepTransport e (twistField W (t • Y)) x (μ, true) :
        unitary A) : A)) = fun t ↦ NormedSpace.exp (t • (I • ((Y ⟨x, μ⟩ : selfAdjoint A) : A))) *
          (W ⟨x, μ⟩ : A) := by
      funext t
      simp only [stepTransport, twistField, ↓reduceIte, Submonoid.coe_mul,
        selfAdjoint.expUnitary_coe, Pi.smul_apply]
      congr 2
      rw [smul_comm t I]
      rfl
    rw [hf]
    exact (hasDerivAt_exp_smul_zero _).mul_const _

/-- **The derivative of the parallel transport of the twisted field**: `t ↦ i h_w(Y) U(w)`. -/
theorem hasDerivAt_pathHolonomy_twistField (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) :
    HasDerivAt (fun t : ℝ ↦ ((pathHolonomy e (twistField W (t • Y)) x w : unitary A) : A))
      ((I • pathHolonomyDeriv W e Y x w) * ((pathHolonomy e W x w : unitary A) : A)) 0 := by
  induction w generalizing x with
  | nil => simpa [pathHolonomyDeriv] using hasDerivAt_const (0 : ℝ) (1 : A)
  | cons s w ih =>
    have hf : (fun t : ℝ ↦ ((pathHolonomy e (twistField W (t • Y)) x (s :: w) :
        unitary A) : A)) = fun t ↦ ((stepTransport e (twistField W (t • Y)) x s : unitary A) : A) *
          ((pathHolonomy e (twistField W (t • Y)) (stepTarget e x s) w : unitary A) : A) := by
      funext t
      rw [pathHolonomy_cons, Submonoid.coe_mul]
    rw [hf]
    refine ((hasDerivAt_stepTransport_twistField W e Y x s).mul (ih _)).congr_deriv ?_
    have key (z : A) : star ((stepTransport e W x s : unitary A) : A) *
        (((stepTransport e W x s : unitary A) : A) * z) = z := by
      rw [← mul_assoc, Unitary.coe_star_mul_self, one_mul]
    simp only [zero_smul, twistField_zero, pathHolonomyDeriv, pathHolonomy_cons,
      Submonoid.coe_mul, unitaryConj_apply, smul_add, add_mul, smul_mul_assoc, mul_smul_comm,
      mul_assoc, key]

/-- The linearised transport has norm at most the length of the word times the sup of `Y`. -/
theorem norm_pathHolonomyDeriv_le (Y : LatticeLink X ι → selfAdjoint A) {η : ℝ}
    (hY : ∀ l, ‖Y l‖ ≤ η) (x : X) (w : List (ι × Bool)) :
    ‖pathHolonomyDeriv W e Y x w‖ ≤ w.length * η := by
  induction w generalizing x with
  | nil => simp [pathHolonomyDeriv]
  | cons s w ih =>
    have hs : ‖stepTransportDeriv W e Y x s‖ ≤ η := by
      unfold stepTransportDeriv
      split_ifs
      · exact hY _
      · rw [norm_neg, norm_unitaryConj_apply]
        exact hY _
    calc ‖pathHolonomyDeriv W e Y x (s :: w)‖
        ≤ ‖stepTransportDeriv W e Y x s‖ +
            ‖unitaryConj (stepTransport e W x s) (pathHolonomyDeriv W e Y (stepTarget e x s) w)‖ :=
          norm_add_le _ _
      _ ≤ η + w.length * η := by
          rw [norm_unitaryConj_apply]
          exact add_le_add hs (ih _)
      _ = (s :: w).length * η := by
          simp only [List.length_cons]
          push_cast
          ring

end Twist


/-! ### The local logarithm and the exponential near the identity -/

section Analytic

omit [CStarAlgebra A] in
/-- **An analytic map has a locally Lipschitz derivative**: near `x₀` it is analytic and its
derivative is within `C ‖y - x₀‖` of the derivative at `x₀`. -/
theorem _root_.AnalyticAt.exists_norm_fderiv_sub_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}
    {x₀ : E} (hf : AnalyticAt ℝ f x₀) :
    ∃ C ρ : ℝ, 0 < ρ ∧ ∀ y, ‖y - x₀‖ < ρ →
      AnalyticAt ℝ f y ∧ ‖fderiv ℝ f y - fderiv ℝ f x₀‖ ≤ C * ‖y - x₀‖ := by
  obtain ⟨C, hC⟩ := hf.fderiv.differentiableAt.hasFDerivAt.isBigO_sub.bound
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 (hC.and hf.eventually_analyticAt)
  exact ⟨C, ρ, hρ, fun y hy ↦ ⟨(h (by rwa [dist_eq_norm])).2, (h (by rwa [dist_eq_norm])).1⟩⟩

/-- **The local logarithm near `1` and its derivative**: an analytic `ℓ` near `1`, with
`arg u = -i ℓ(u)` for the unitaries within `r` of `1`, derivative the identity at `1`, and
derivative within `C ‖a - 1‖` of the identity at `a`. -/
theorem exists_log_fderiv : ∃ (ℓ : A → A) (r C : ℝ), 0 < r ∧
    (∀ a : A, ‖a - 1‖ < r →
      AnalyticAt ℝ ℓ a ∧ ‖fderiv ℝ ℓ a - ContinuousLinearMap.id ℝ A‖ ≤ C * ‖a - 1‖) ∧
    fderiv ℝ ℓ 1 = ContinuousLinearMap.id ℝ A ∧
    ∀ u : unitary A, ‖(u : A) - 1‖ < r → (Unitary.argSelfAdjoint u : A) = -(I • ℓ u) := by
  obtain ⟨ℓ, r₀, hr₀, han, hexp, harg⟩ := Unitary.exists_argSelfAdjoint_eq_log (A := A)
  have han1 : AnalyticAt ℝ ℓ 1 := (han 1 (by simpa using hr₀)).restrictScalars
  -- the derivative at `1` is the identity, from `ℓ (exp x) = x` near `0`
  have hid : fderiv ℝ ℓ 1 = ContinuousLinearMap.id ℝ A := by
    have h₁ : HasFDerivAt ℓ (fderiv ℝ ℓ 1) (NormedSpace.exp (0 : A)) := by
      rw [NormedSpace.exp_zero]
      exact han1.differentiableAt.hasFDerivAt
    have h₂ := h₁.comp (0 : A) (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A))
    have h₃ : HasFDerivAt (ℓ ∘ NormedSpace.exp) (ContinuousLinearMap.id ℝ A) (0 : A) := by
      refine (hasFDerivAt_id (0 : A)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : A) hr₀] with x hx
      exact hexp x (by simpa using hx)
    have := h₂.unique h₃
    rwa [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id] at this
  obtain ⟨C, ρ, hρ, h⟩ := han1.exists_norm_fderiv_sub_le
  refine ⟨ℓ, min r₀ ρ, C, lt_min hr₀ hρ, fun a ha ↦ ?_, hid, fun u hu ↦
    harg u (hu.trans_le (min_le_left _ _))⟩
  obtain ⟨h₁, h₂⟩ := h a (ha.trans_le (min_le_right _ _))
  exact ⟨h₁, hid ▸ h₂⟩

/-- **The derivative of the exponential near `0`** is within `C ‖z‖` of the identity. -/
theorem exists_exp_fderiv : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ z : A, ‖z‖ < ρ →
    ‖fderiv ℝ (NormedSpace.exp : A → A) z - ContinuousLinearMap.id ℝ A‖ ≤ C * ‖z‖ := by
  obtain ⟨C, ρ, hρ, h⟩ := (NormedSpace.exp_analytic (𝕂 := ℝ) (𝔸 := A) 0).exists_norm_fderiv_sub_le
  refine ⟨C, ρ, hρ, fun z hz ↦ ?_⟩
  have h₀ : fderiv ℝ (NormedSpace.exp : A → A) 0 = ContinuousLinearMap.id ℝ A :=
    (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)).fderiv
  simpa [h₀] using (h z (by simpa using hz)).2

/-- **The derivative of the argument along a curve of unitaries near `1`**, through the local
logarithm: `d/dt arg (G t) = -i ℓ'(G 0) G'`. -/
theorem hasDerivAt_argSelfAdjoint_comp {ℓ : A → A} {r C : ℝ}
    (hℓ : ∀ a : A, ‖a - 1‖ < r →
      AnalyticAt ℝ ℓ a ∧ ‖fderiv ℝ ℓ a - ContinuousLinearMap.id ℝ A‖ ≤ C * ‖a - 1‖)
    (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < r → (Unitary.argSelfAdjoint u : A) = -(I • ℓ u))
    {G : ℝ → unitary A} {G' : A} (hG : HasDerivAt (fun t ↦ (G t : A)) G' 0)
    (h0 : ‖(G 0 : A) - 1‖ < r) :
    HasDerivAt (fun t ↦ (Unitary.argSelfAdjoint (G t) : A)) (-(I • fderiv ℝ ℓ (G 0) G')) 0 := by
  have han := (hℓ _ h0).1.differentiableAt.hasFDerivAt
  have h := ((han.comp_hasDerivAt (0 : ℝ) hG).const_smul I).neg
  refine h.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun t ↦ ‖(G t : A) - 1‖) 0 :=
    (hG.continuousAt.sub continuousAt_const).norm
  filter_upwards [hc.eventually (gt_mem_nhds h0)] with t ht
  exact harg (G t) ht

end Analytic

/-! ### The linearised double-contour average -/

section Linearised

variable [Fintype ι] [LinearOrder ι] [AddCommGroup X] (e : ι → X)
  (W : LatticeLink X ι → unitary A)

/-- **The flat linearised block average** in the direction `Y` at the background `W`: the
weighted sum `∑ₜ wₜ h_{loop t}(Y)` of the linearised transports around the loops of the
double-contour average plus the linearised straight transport `h_c(Y)`. At a background with
plaquettes within `a₀` of `1` it is the derivative of the block average up to `C a₀ ‖Y‖`
(`exists_hasDerivAt_argSelfAdjoint_blockAverage_twistField`). -/
noncomputable def linearisedBlockAverage (L : ℕ) (y : X) (μ : ι)
    (Y : LatticeLink X ι → selfAdjoint A) : A :=
  ∑ t ∈ loopIndex L, loopWeight L t • pathHolonomyDeriv W e Y y (blockLoopWord L μ t.2.1 t.2.2) +
    pathHolonomyDeriv W e Y y (List.replicate L (μ, true))

/-- **The derivative of the double-contour average of the twisted field**, right-trivialised by
the argument, when every loop of the background is within `r` of `1`: with `uₜ` the loops, `Dℓₜ`
the derivative of the local logarithm at `uₜ`, `Y₀` the generator and `U(c)` the straight
transport, it is `-i (D exp(i Y₀) (∑ₜ wₜ Dℓₜ(i hₜ uₜ)) U(c) + e^{i Y₀} i h_c U(c)) M(W)⋆`. -/
theorem hasDerivAt_argSelfAdjoint_blockAverage_twistField {ℓ : A → A} {r Cℓ : ℝ}
    (hℓ : ∀ a : A, ‖a - 1‖ < r →
      AnalyticAt ℝ ℓ a ∧ ‖fderiv ℝ ℓ a - ContinuousLinearMap.id ℝ A‖ ≤ Cℓ * ‖a - 1‖)
    (hℓ1 : fderiv ℝ ℓ 1 = ContinuousLinearMap.id ℝ A)
    (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < r → (Unitary.argSelfAdjoint u : A) = -(I • ℓ u))
    (hr : 0 < r) (L : ℕ) (y : X) (μ : ι) (Y : LatticeLink X ι → selfAdjoint A)
    (hloops : ∀ t ∈ loopIndex L,
      ‖((pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A) - 1‖ < r) :
    HasDerivAt (fun τ : ℝ ↦ (Unitary.argSelfAdjoint
        (blockAverage e L (twistField W (τ • Y)) y μ * (blockAverage e L W y μ)⁻¹) : A))
      (-(I • ((fderiv ℝ NormedSpace.exp (I • blockAverageGenerator e L W y μ)
          (∑ t ∈ loopIndex L, loopWeight L t •
            fderiv ℝ ℓ ((pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A)
              ((I • pathHolonomyDeriv W e Y y (blockLoopWord L μ t.2.1 t.2.2)) *
                ((pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A))) *
          ((pathHolonomy e W y (List.replicate L (μ, true)) : unitary A) : A) +
          NormedSpace.exp (I • blockAverageGenerator e L W y μ) *
            ((I • pathHolonomyDeriv W e Y y (List.replicate L (μ, true))) *
              ((pathHolonomy e W y (List.replicate L (μ, true)) : unitary A) : A))) *
          star ((blockAverage e L W y μ : unitary A) : A)))) 0 := by
  -- the arguments of the loops
  have hloop (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) (ht : t ∈ loopIndex L) :
      HasDerivAt (fun τ : ℝ ↦ (Unitary.argSelfAdjoint
          (pathHolonomy e (twistField W (τ • Y)) y (blockLoopWord L μ t.2.1 t.2.2)) : A))
        (-(I • fderiv ℝ ℓ ((pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A)
          ((I • pathHolonomyDeriv W e Y y (blockLoopWord L μ t.2.1 t.2.2)) *
            ((pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A)))) 0 := by
    have h := hasDerivAt_argSelfAdjoint_comp hℓ harg
      (G := fun τ : ℝ ↦ pathHolonomy e (twistField W (τ • Y)) y (blockLoopWord L μ t.2.1 t.2.2))
      (hasDerivAt_pathHolonomy_twistField W e Y y _) (by simpa using hloops t ht)
    simpa using h
  -- the generator
  have hgen : HasDerivAt (fun τ : ℝ ↦ blockAverageGenerator e L (twistField W (τ • Y)) y μ)
      (∑ t ∈ loopIndex L, loopWeight L t • -(I • fderiv ℝ ℓ
        ((pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A)
          ((I • pathHolonomyDeriv W e Y y (blockLoopWord L μ t.2.1 t.2.2)) *
            ((pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A)))) 0 := by
    have hf : (fun τ : ℝ ↦ blockAverageGenerator e L (twistField W (τ • Y)) y μ) = fun τ ↦
        ∑ t ∈ loopIndex L, loopWeight L t • (Unitary.argSelfAdjoint
          (pathHolonomy e (twistField W (τ • Y)) y (blockLoopWord L μ t.2.1 t.2.2)) : A) :=
      funext fun τ ↦ blockAverageGenerator_eq_sum e L _ y μ
    rw [hf]
    exact HasDerivAt.fun_sum fun t ht ↦ (hloop t ht).const_smul _
  -- the block average
  have hgen0 : blockAverageGenerator e L (twistField W ((0 : ℝ) • Y)) y μ =
      blockAverageGenerator e L W y μ := by
    simp
  have hE := ((NormedSpace.exp_analytic (𝕂 := ℝ)
    (I • blockAverageGenerator e L (twistField W ((0 : ℝ) • Y)) y μ)).differentiableAt
      |>.hasFDerivAt).comp_hasDerivAt (0 : ℝ) (hgen.const_smul I)
  have hP := hasDerivAt_pathHolonomy_twistField W e Y y (List.replicate L (μ, true))
  have hF : HasDerivAt
      (fun τ : ℝ ↦ ((blockAverage e L (twistField W (τ • Y)) y μ : unitary A) : A)) _ 0 :=
    (hE.mul hP).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
      simp only [Pi.mul_apply, Function.comp_apply, Pi.smul_apply, blockAverage,
        Submonoid.coe_mul, selfAdjoint.expUnitary_coe])
  -- the right-trivialisation and the argument
  have hG := hF.mul_const (star ((blockAverage e L W y μ : unitary A) : A))
  have hfG : (fun τ : ℝ ↦ ((blockAverage e L (twistField W (τ • Y)) y μ : unitary A) : A) *
      star ((blockAverage e L W y μ : unitary A) : A)) = fun τ : ℝ ↦
        ((blockAverage e L (twistField W (τ • Y)) y μ * (blockAverage e L W y μ)⁻¹ :
          unitary A) : A) := by
    funext τ
    rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
  rw [hfG] at hG
  have h1 : blockAverage e L (twistField W ((0 : ℝ) • Y)) y μ * (blockAverage e L W y μ)⁻¹ = 1 := by
    simp
  have h := hasDerivAt_argSelfAdjoint_comp hℓ harg hG (by rw [h1]; simpa using hr)
  rw [h1, OneMemClass.coe_one, hℓ1] at h
  refine h.congr_deriv ?_
  simp only [ContinuousLinearMap.id_apply, zero_smul, twistField_zero, Finset.smul_sum,
    smul_neg, smul_comm I (loopWeight L _), smul_smul, I_mul_I, neg_one_smul, neg_neg,
    Function.comp_apply, Pi.smul_apply]

omit [Fintype ι] [LinearOrder ι] [AddCommGroup X] in
/-- The loop of the double-contour average has `|Γ| + |Γ'| + 2 L` steps. -/
theorem length_blockLoopWord (L : ℕ) (μ : ι) (Γ Γ' : List (ι × Bool)) :
    (blockLoopWord L μ Γ Γ').length = Γ.length + L + Γ'.length + L := by
  simp [blockLoopWord, FreeGroup.invRev_length]
  omega

/-- **The linearised double-contour average at a background with small loops** (T. Bałaban,
CMP 98 (1985), (139), second member, in the form of the companion account; our constant): there
are `C ≥ 0` and `ρ > 0` (depending on `A`, `d` and `L`) such that at every background `W`, on every
coarse link `(y, μ)` whose loops of the double-contour average are within `b < ρ` of `1`, in every
direction `Y` with `‖Y(l)‖ ≤ η`, the right-trivialised derivative `q` of the block average of
`exp (i t Y) W` at `t = 0` exists and is within `C b η` of the parallel-transported abelian
linearisation `linearisedBlockAverage`. Only the loops from `y` are read: no hypothesis on the
rest of the field. -/
theorem exists_hasDerivAt_argSelfAdjoint_blockAverage_twistField_of_loop {L : ℕ} (hL : 0 < L) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ (W : LatticeLink X ι → unitary A) {b : ℝ}, 0 ≤ b → b < ρ →
      ∀ (y : X) (μ : ι), (∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ b) →
      ∀ (Y : LatticeLink X ι → selfAdjoint A) {η : ℝ}, (∀ l, ‖Y l‖ ≤ η) →
        ∃ q : A, HasDerivAt (fun τ : ℝ ↦ (Unitary.argSelfAdjoint
            (blockAverage e L (twistField W (τ • Y)) y μ * (blockAverage e L W y μ)⁻¹) : A))
            q 0 ∧
          ‖q - linearisedBlockAverage e W L y μ Y‖ ≤ C * b * η := by
  obtain ⟨ℓ, r, Cℓ, hr, hℓ, hℓ1, harg⟩ := exists_log_fderiv (A := A)
  obtain ⟨Ce, ρe, hρe, hexpD⟩ := exists_exp_fderiv (A := A)
  set m : ℝ := 2 * (((Fintype.card ι + 1) * L : ℕ) : ℝ) with hm
  set K₁ : ℝ := (|Cℓ| + 1) * m with hK₁
  have hm0 : 0 ≤ m := by positivity
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hC0 : 0 ≤ (|Ce| + 1) * (π / 2) * (m + K₁) + K₁ + π * L := by
    have : 0 ≤ (|Ce| + 1) * (π / 2) := by positivity
    have : 0 ≤ (|Ce| + 1) * (π / 2) * (m + K₁) := mul_nonneg this (add_nonneg hm0 hK₁0)
    positivity
  refine ⟨(|Ce| + 1) * (π / 2) * (m + K₁) + K₁ + π * L, min 1 (min (r / 2) (ρe / 2)), hC0,
    by positivity, fun W a₀ ha₀ ha₀ρ y μ hloop1 Y η hY ↦ ?_⟩
  have ha₁ : a₀ ≤ 1 := ha₀ρ.le.trans (min_le_left _ _)
  have hC₁a : a₀ < r := by
    have := ha₀ρ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hga : π / 2 * a₀ < ρe := by
    have h3 := ha₀ρ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : π / 2 * a₀ ≤ 2 * a₀ :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) ha₀
    linarith
  have hη : 0 ≤ η := (norm_nonneg _).trans (hY ⟨y, μ⟩)
  have hlen (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) (ht : t ∈ loopIndex L) :
      ((blockLoopWord L μ t.2.1 t.2.2).length : ℝ) ≤ m := by
    obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    have h₁ := length_le_of_mem_contourFamily hn hΓ
    have h₂ := length_le_of_mem_contourFamily hn hΓ'
    have h₃ : t.2.1.length + L + t.2.2.length + L ≤ 2 * ((Fintype.card ι + 1) * L) := by
      nlinarith
    rw [length_blockLoopWord, hm]
    exact_mod_cast h₃
  -- the derivative
  refine ⟨_, hasDerivAt_argSelfAdjoint_blockAverage_twistField e W hℓ hℓ1 harg hr L y μ Y
    fun t ht ↦ (hloop1 t ht).trans_lt hC₁a, ?_⟩
  -- notation
  set gen₀ := blockAverageGenerator e L W y μ with hgen₀
  have hgen₀sa : gen₀ ∈ selfAdjoint A := blockAverageGenerator_mem_selfAdjoint e L W y μ
  set E : unitary A := selfAdjoint.expUnitary ⟨gen₀, hgen₀sa⟩ with hE
  have hE₀ : (E : A) = NormedSpace.exp (I • gen₀) := selfAdjoint.expUnitary_coe _
  set Pu : unitary A := pathHolonomy e W y (List.replicate L (μ, true)) with hPu
  set D := fderiv ℝ (NormedSpace.exp : A → A) (I • gen₀) with hD
  set V : A := ∑ t ∈ loopIndex L, loopWeight L t •
    fderiv ℝ ℓ ((pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A)
      ((I • pathHolonomyDeriv W e Y y (blockLoopWord L μ t.2.1 t.2.2)) *
        ((pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A)) with hV
  set hsum : A := ∑ t ∈ loopIndex L, loopWeight L t •
    pathHolonomyDeriv W e Y y (blockLoopWord L μ t.2.1 t.2.2) with hhsum
  set hP : A := pathHolonomyDeriv W e Y y (List.replicate L (μ, true)) with hhP
  have hF₀ : ((blockAverage e L W y μ : unitary A) : A) = (E : A) * Pu := by
    rw [blockAverage, Submonoid.coe_mul]
  -- the derivative, rewritten
  have hq : -(I • ((D V * (Pu : A) + NormedSpace.exp (I • gen₀) * ((I • hP) * Pu)) *
      star ((blockAverage e L W y μ : unitary A) : A))) =
        -(I • (D V * ((star E : unitary A) : A))) + (E : A) * hP * ((star E : unitary A) : A) := by
    rw [hF₀, ← hE₀, star_mul]
    have hPP : (Pu : A) * star (Pu : A) = 1 := Unitary.mul_star_self_of_mem Pu.2
    have hk (z : A) : (Pu : A) * (star (Pu : A) * z) = z := by rw [← mul_assoc, hPP, one_mul]
    simp only [add_mul, mul_assoc, hk, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      I_mul_I, neg_one_smul, neg_add, neg_neg, Unitary.coe_star]
  rw [hq]
  have hflat : linearisedBlockAverage e W L y μ Y = -(I • (I • hsum)) + hP := by
    rw [linearisedBlockAverage, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  rw [hflat]
  -- the norms
  have hgen : ‖gen₀‖ ≤ π / 2 * a₀ := norm_blockAverageGenerator_le_of_loop hL y μ hloop1
  have hE1 : ‖(E : A) - 1‖ ≤ π / 2 * a₀ :=
    (Unitary.norm_expUnitary_sub_one_le _).trans hgen
  have hEs1 : ‖((star E : unitary A) : A) - 1‖ ≤ π / 2 * a₀ := by
    rw [Unitary.coe_star, ← star_one, ← star_sub, norm_star]
    exact hE1
  have hht (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) (ht : t ∈ loopIndex L) :
      ‖pathHolonomyDeriv W e Y y (blockLoopWord L μ t.2.1 t.2.2)‖ ≤ m * η :=
    (norm_pathHolonomyDeriv_le W e Y hY y _).trans (mul_le_mul_of_nonneg_right (hlen t ht) hη)
  have hhP : ‖hP‖ ≤ L * η := by
    have := norm_pathHolonomyDeriv_le W e Y hY y (List.replicate L (μ, true))
    simpa using this
  have hw (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) : 0 ≤ loopWeight L t :=
    (loopWeight_pos hL t).le
  -- `V` is within `K₁ a₀ η` of `i ∑ wₜ hₜ`
  have hVV : ‖V - I • hsum‖ ≤ K₁ * a₀ * η := by
    rw [hV, hhsum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ t ∈ loopIndex L, ‖loopWeight L t • fderiv ℝ ℓ
          ((pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A)
            ((I • pathHolonomyDeriv W e Y y (blockLoopWord L μ t.2.1 t.2.2)) *
              ((pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A)) -
          I • loopWeight L t • pathHolonomyDeriv W e Y y (blockLoopWord L μ t.2.1 t.2.2)‖
        ≤ ∑ t ∈ loopIndex L, loopWeight L t * (K₁ * a₀ * η) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          set u : unitary A := pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2)
          set h := pathHolonomyDeriv W e Y y (blockLoopWord L μ t.2.1 t.2.2)
          have hu := hloop1 t ht
          have hdl := (hℓ (u : A) (hu.trans_lt hC₁a)).2
          rw [smul_comm I (loopWeight L t), ← smul_sub, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (hw t)]
          refine mul_le_mul_of_nonneg_left ?_ (hw t)
          have h₁ : fderiv ℝ ℓ (u : A) ((I • h) * u) - I • h =
              (fderiv ℝ ℓ (u : A) - ContinuousLinearMap.id ℝ A) ((I • h) * u) +
                (I • h) * ((u : A) - 1) := by
            simp [mul_sub]
          have hnh : ‖(I • h) * (u : A)‖ = ‖h‖ := by
            rw [CStarRing.norm_mul_coe_unitary, norm_smul, norm_I, one_mul]
          calc ‖fderiv ℝ ℓ (u : A) ((I • h) * u) - I • h‖
              ≤ ‖fderiv ℝ ℓ (u : A) - ContinuousLinearMap.id ℝ A‖ * ‖(I • h) * (u : A)‖ +
                  ‖I • h‖ * ‖(u : A) - 1‖ := by
                rw [h₁]
                exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
                  (norm_mul_le _ _))
            _ ≤ (|Cℓ| * a₀) * (m * η) + (m * η) * a₀ := by
                rw [hnh, norm_smul, norm_I, one_mul]
                have hh := hht t ht
                have hCl : ‖fderiv ℝ ℓ (u : A) - ContinuousLinearMap.id ℝ A‖ ≤
                    |Cℓ| * a₀ :=
                  hdl.trans (by gcongr; exact le_abs_self _)
                gcongr
            _ = K₁ * a₀ * η := by rw [hK₁]; ring
      _ = K₁ * a₀ * η := by rw [← Finset.sum_mul, sum_loopWeight hL, one_mul]
  have hIs : ‖I • hsum‖ ≤ m * η := by
    rw [norm_smul, norm_I, one_mul, hhsum]
    calc ‖∑ t ∈ loopIndex L, loopWeight L t •
          pathHolonomyDeriv W e Y y (blockLoopWord L μ t.2.1 t.2.2)‖
        ≤ ∑ t ∈ loopIndex L, loopWeight L t * (m * η) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw t)]
          exact mul_le_mul_of_nonneg_left (hht t ht) (hw t)
      _ = m * η := by rw [← Finset.sum_mul, sum_loopWeight hL, one_mul]
  have hVn : ‖V‖ ≤ (m + K₁) * η := by
    have : ‖V‖ ≤ ‖I • hsum‖ + ‖V - I • hsum‖ := norm_le_norm_add_norm_sub' _ _
    have hKa : K₁ * a₀ * η ≤ K₁ * η := by
      have := mul_le_mul_of_nonneg_left ha₁ hK₁0
      nlinarith
    nlinarith
  have hDV : ‖D V - V‖ ≤ |Ce| * (π / 2 * a₀) * ‖V‖ := by
    have h₁ : D V - V = (D - ContinuousLinearMap.id ℝ A) V := by simp
    rw [h₁]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (hexpD _ ?_).trans ?_
    · rw [norm_smul, norm_I, one_mul]
      exact hgen.trans_lt hga
    · rw [norm_smul, norm_I, one_mul]
      calc Ce * ‖gen₀‖ ≤ |Ce| * ‖gen₀‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
        _ ≤ |Ce| * (π / 2 * a₀) := mul_le_mul_of_nonneg_left hgen (abs_nonneg _)
  -- the decomposition of the difference
  set s' : A := ((star E : unitary A) : A) with hs'
  have hsplit : -(I • (D V * s')) + (E : A) * hP * s' - (-(I • (I • hsum)) + hP) =
      -(I • ((D V - V) * s' + V * (s' - 1) + (V - I • hsum))) +
        (((E : A) - 1) * hP * s' + hP * (s' - 1)) := by
    simp only [sub_mul, mul_sub, mul_one, one_mul, smul_add, smul_sub, neg_add, neg_sub]
    abel
  rw [hsplit]
  set g₀ := π / 2 * a₀ with hg₀
  have hg₀0 : 0 ≤ g₀ := by positivity
  have h₁ : ‖(D V - V) * s'‖ ≤ |Ce| * g₀ * ‖V‖ := by
    rw [hs', CStarRing.norm_mul_coe_unitary]
    exact hDV
  have h₂ : ‖V * (s' - 1)‖ ≤ ‖V‖ * g₀ := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [hs']
    exact hEs1
  have h₃ : ‖((E : A) - 1) * hP * s'‖ ≤ g₀ * (L * η) := by
    rw [hs', CStarRing.norm_mul_coe_unitary]
    exact (norm_mul_le _ _).trans (mul_le_mul hE1 hhP (norm_nonneg _) hg₀0)
  have h₄ : ‖hP * (s' - 1)‖ ≤ L * η * g₀ := by
    refine (norm_mul_le _ _).trans (mul_le_mul hhP ?_ (norm_nonneg _) (by positivity))
    rw [hs']
    exact hEs1
  have hsum' : ‖-(I • ((D V - V) * s' + V * (s' - 1) + (V - I • hsum))) +
      (((E : A) - 1) * hP * s' + hP * (s' - 1))‖ ≤
        (|Ce| * g₀ * ‖V‖ + ‖V‖ * g₀ + K₁ * a₀ * η) + (g₀ * (L * η) + L * η * g₀) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg, norm_smul, norm_I, one_mul]
      exact (norm_add₃_le).trans (add_le_add (add_le_add h₁ h₂) hVV)
    · exact (norm_add_le _ _).trans (add_le_add h₃ h₄)
  refine hsum'.trans ?_
  have hVb : (|Ce| * g₀ + g₀) * ‖V‖ ≤ (|Ce| + 1) * g₀ * ((m + K₁) * η) := by
    calc (|Ce| * g₀ + g₀) * ‖V‖ = (|Ce| + 1) * g₀ * ‖V‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hVn (by positivity)
  have hfin : (|Ce| + 1) * g₀ * ((m + K₁) * η) + K₁ * a₀ * η + 2 * (g₀ * (L * η)) =
      ((|Ce| + 1) * (π / 2) * (m + K₁) + K₁ + π * L) * a₀ * η := by
    rw [hg₀]
    ring
  calc (|Ce| * g₀ * ‖V‖ + ‖V‖ * g₀ + K₁ * a₀ * η) + (g₀ * (L * η) + L * η * g₀)
      = (|Ce| * g₀ + g₀) * ‖V‖ + K₁ * a₀ * η + 2 * (g₀ * (L * η)) := by ring
    _ ≤ (|Ce| + 1) * g₀ * ((m + K₁) * η) + K₁ * a₀ * η + 2 * (g₀ * (L * η)) := by
      gcongr
    _ = _ := hfin

/-- **The linearised double-contour average at a background field** (T. Bałaban, CMP 98 (1985),
(139), second member, in the form of the companion account; our constant): there are `C` and
`ρ > 0` (depending on `A`, `d` and `L`) such that at every background `W` with plaquette
holonomies within `a₀ < ρ` of `1`, on every coarse link and in every direction `Y` with
`‖Y(l)‖ ≤ η`, the right-trivialised derivative `q` of the block average of `exp (i t Y) W` at
`t = 0` exists and is within `C a₀ η` of the parallel-transported abelian linearisation
`linearisedBlockAverage` (so it equals it at a flat background, `a₀ = 0`). The loops are within
`((d + 1) L)² a₀` of `1` (`norm_pathHolonomy_blockLoopWord_sub_one_le`), so this is
`exists_hasDerivAt_argSelfAdjoint_blockAverage_twistField_of_loop`. -/
theorem exists_hasDerivAt_argSelfAdjoint_blockAverage_twistField {L : ℕ} (hL : 0 < L) :
    ∃ C ρ : ℝ, 0 < ρ ∧ ∀ (W : LatticeLink X ι → unitary A) {a₀ : ℝ}, 0 ≤ a₀ → a₀ < ρ →
      (∀ p : LatticePlaquette X ι, ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ a₀) →
      ∀ (y : X) (μ : ι) (Y : LatticeLink X ι → selfAdjoint A) {η : ℝ}, (∀ l, ‖Y l‖ ≤ η) →
        ∃ q : A, HasDerivAt (fun τ : ℝ ↦ (Unitary.argSelfAdjoint
            (blockAverage e L (twistField W (τ • Y)) y μ * (blockAverage e L W y μ)⁻¹) : A))
            q 0 ∧
          ‖q - linearisedBlockAverage e W L y μ Y‖ ≤ C * a₀ * η := by
  obtain ⟨C, ρ, -, hρ, H⟩ :=
    exists_hasDerivAt_argSelfAdjoint_blockAverage_twistField_of_loop (A := A) e hL
  set C₁ : ℝ := (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨C * C₁, ρ / (C₁ + 1), div_pos hρ (by positivity),
    fun W a₀ ha₀ ha₀ρ hW y μ Y η hY ↦ ?_⟩
  have hb : C₁ * a₀ < ρ := by
    rw [lt_div_iff₀ (by positivity)] at ha₀ρ
    nlinarith
  have hloop : ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
        C₁ * a₀ := fun t ht ↦ by
    obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    refine (norm_pathHolonomy_blockLoopWord_sub_one_le hW ha₀ hΓ hΓ' y).trans ?_
    have hlen : ((t.2.1.length + L : ℕ) : ℝ) ≤ ((Fintype.card ι + 1) * L : ℕ) := by
      have := length_le_of_mem_contourFamily hn hΓ
      exact_mod_cast (by nlinarith : t.2.1.length + L ≤ (Fintype.card ι + 1) * L)
    rw [hC₁]
    gcongr
    exact_mod_cast hlen
  obtain ⟨q, hq, hqb⟩ := H W (mul_nonneg hC₁0 ha₀) hb y μ hloop Y hY
  exact ⟨q, hq, hqb.trans_eq (by ring)⟩

end Linearised

end LatticeGauge
